/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.Core.ObjUnit
public import VerifiedLibraries.Libcxx.Proofs.Pure.HashMemory
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.HashAtoms

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Generated.MurmurCityHash64Decomp

/-!
# ProofLib V5 Tier 1 Core Proof for `std::__1::__murmur2_or_cityhash<size_t, 64>`

Internal Tier 1 (`Mem2RegPlan.empty` + `BufReaches`) proof of LLVM 22 `libc++`
`std::__1::__murmur2_or_cityhash<size_t, 64>::operator()(const void*, size_t) const`
(`269` insns, `0` allocas, `0` relocs) against `VerifiedLibraries.Libcxx.Pure.cityHash64`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Hash

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure
open VerifiedLibraries.Libcxx.Generated.MurmurCityHash64Decomp

/-! ## 1. Memory & BitVec Helpers -/

private theorem bufCell_read_w64_addr (base addr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (off : Nat)
    (hAddr : addr = base + BitVec.ofNat 64 off)
    (hBound : bs.length ≤ 2 ^ 64) (hRange : off + 8 ≤ bs.length) :
    (BufCell.init base dq bs).read addr .w64 = some (.int .w64 (loadLE64 bs off)) := by
  rw [hAddr]
  exact BufCell.read_init_w64 base dq bs off hBound hRange

private theorem bufCell_read_w64_zero (base : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8))
    (hBound : bs.length ≤ 2 ^ 64) (hRange : 8 ≤ bs.length) :
    (BufCell.init base dq bs).read base .w64 = some (.int .w64 (loadLE64 bs 0)) :=
  bufCell_read_w64_addr base base dq bs 0 (by bv_omega) hBound (by omega)

private theorem bufCell_read_w32_addr (base addr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (off : Nat)
    (hAddr : addr = base + BitVec.ofNat 64 off)
    (hBound : bs.length ≤ 2 ^ 64) (hRange : off + 4 ≤ bs.length) :
    (BufCell.init base dq bs).read addr .w32 = some (.int .w32 (loadLE32 bs off)) := by
  rw [hAddr]
  exact BufCell.read_init_w32 base dq bs off hBound hRange

private theorem bufCell_read_w32_zero (base : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8))
    (hBound : bs.length ≤ 2 ^ 64) (hRange : 4 ≤ bs.length) :
    (BufCell.init base dq bs).read base .w32 = some (.int .w32 (loadLE32 bs 0)) :=
  bufCell_read_w32_addr base base dq bs 0 (by bv_omega) hBound (by omega)

private theorem bufCell_read_w8_addr (base addr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (off : Nat)
    (hAddr : addr = base + BitVec.ofNat 64 off)
    (hBound : bs.length ≤ 2 ^ 64) (hLt : off < bs.length) :
    (BufCell.init base dq bs).read addr .w8 = some (.int .w8 (bs.getD off 0#8)) := by
  rw [hAddr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLt, Option.getD_some]
  exact BufCell.read_init_w8 base dq bs off hBound hLt

private theorem bufCell_read_w8_zero (base : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8))
    (hBound : bs.length ≤ 2 ^ 64) (hLt : 0 < bs.length) :
    (BufCell.init base dq bs).read base .w8 = some (.int .w8 (bs.getD 0 0#8)) :=
  bufCell_read_w8_addr base base dq bs 0 (by bv_omega) hBound hLt

private theorem ptr_add_neg_nat (ptr : BitVec 64) {n k : Nat} (c : BitVec 64)
    (hc : c + BitVec.ofNat 64 k = 0#64) (hk : k ≤ n) :
    ptr + BitVec.ofNat 64 n + c = ptr + BitVec.ofNat 64 (n - k) := by
  have h1 : BitVec.ofNat 64 n = BitVec.ofNat 64 (n - k) + BitVec.ofNat 64 k := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [h1]; bv_omega

private theorem ptr_add_neg_add_nat (ptr : BitVec 64) {n k j : Nat} (c : BitVec 64)
    (hc : c + BitVec.ofNat 64 k = 0#64) (hk : k ≤ n) (hj : j ≤ k) :
    ptr + BitVec.ofNat 64 n + c + BitVec.ofNat 64 j = ptr + BitVec.ofNat 64 (n - (k - j)) := by
  have h1 : ptr + BitVec.ofNat 64 n + c = ptr + BitVec.ofNat 64 (n - k) :=
    ptr_add_neg_nat ptr c hc hk
  rw [h1]
  have h2 : n - (k - j) = (n - k) + j := by omega
  rw [h2, BitVec.ofNat_add]; bv_omega

private theorem bv64_ult_ofNat_left {k n : Nat} (hk : k < 2 ^ 64) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 k).ult (BitVec.ofNat 64 n) = decide (k < n) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hn]

private theorem bv64_eq_zero_ofNat {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == 0#64) = decide (n = 0) := by
  by_cases h : n = 0
  · subst h; simp
  · have hne : BitVec.ofNat 64 n ≠ 0#64 := by
      intro heq; have := congrArg BitVec.toNat heq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this; exact h this
    simp [beq_eq_false_iff_ne.mpr hne, h]

private theorem bv64_or_lsl8_eq_add (a b : BitVec 8) :
    a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 8) = a.zeroExtend 64 + (b.zeroExtend 64 <<< 8) := by
  bv_solve

private theorem bv64_or_lsl2_eq_add {n : Nat} (hn : n < 4) (c : BitVec 8) :
    BitVec.ofNat 64 n ||| (c.zeroExtend 64 <<< 2) =
      BitVec.ofNat 64 n + (c.zeroExtend 64 <<< 2) := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> bv_solve

private theorem bv64_xor_shift_reassoc (v a : BitVec 64) :
    (v ^^^ (a >>> 47)) ^^^ a = v ^^^ (a ^^^ (a >>> 47)) := by
  bv_solve

private theorem hashLen16_eq_reassoc (u v : BitVec 64) :
    let a := (u ^^^ v) * cityMul
    shiftMix ((v ^^^ (a >>> 47) ^^^ a) * cityMul) * cityMul = hashLen16 u v := by
  dsimp only [hashLen16, shiftMix]
  rw [bv64_xor_shift_reassoc]

private theorem hashLen16_eq_comm_reassoc (u v : BitVec 64) :
    let a := (v ^^^ u) * cityMul
    shiftMix ((v ^^^ (a >>> 47) ^^^ a) * cityMul) * cityMul = hashLen16 u v := by
  dsimp only [hashLen16, shiftMix]
  rw [BitVec.xor_comm v u, bv64_xor_shift_reassoc]

private abbrev murmurFn : PromotedFn := promoteFn murmurCityHash64_l2 Mem2RegPlan.empty

private abbrev murmurStop (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    StepOutcome → BufMem → Prop :=
  fun out m' => (∃ nrs, out = .ret [.int .w64 (cityHash64 bs)] nrs) ∧ m' = [.init ptr dq bs]

/-! ## 2. Shared Tail & Per-Branch `BufReaches` Lemmas -/

private theorem murmur_blk_tail8
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (x mul : BitVec 64) (hEq : shiftMix x * mul = cityHash64 bs) :
    BufReaches murmurFn symAddr ab tls (murmurStop ptr dq bs)
      8 [.int .w64 x, .int .w64 mul] [] [.init ptr dq bs] := by
  buf_enter
  buf_pure
  exact ⟨⟨[], by rw [← hEq]; rfl⟩, rfl⟩

private theorem murmur_blk_tail7
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (x mul : BitVec 64) (hEq : shiftMix (x * mul) * mul = cityHash64 bs) :
    BufReaches murmurFn symAddr ab tls (murmurStop ptr dq bs)
      7 [.int .w64 x, .int .w64 mul] [] [.init ptr dq bs] := by
  buf_enter
  buf_pure
  exact murmur_blk_tail8 symAddr ab tls ptr dq bs (x * mul) mul hEq

private theorem murmur_blk_len0
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hLen : bs.length = 0) :
    BufReaches murmurFn symAddr ab tls (murmurStop ptr dq bs)
      12 [.int .w64 cityK2] [] [.init ptr dq bs] := by
  buf_enter
  buf_pure
  exact ⟨⟨[], by rw [cityHash64_eq_len0 hLen]⟩, rfl⟩

private theorem murmur_blk_len1to3
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hLo : 0 < bs.length) (hHi : bs.length < 4) :
    BufReaches murmurFn symAddr ab tls (murmurStop ptr dq bs)
      16 [.int .w64 cityK2, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 bs.length)] []
      [.init ptr dq bs] := by
  buf_enter
  buf_pure
  buf_load 0
  · exact bufCell_read_w8_zero ptr dq bs (by omega) hLo
  buf_pure
  buf_load 0
  · exact bufCell_read_w8_addr ptr _ dq bs (bs.length - 1)
      (ptr_add_neg_nat ptr _ (by decide) (by omega)) (by omega) (by omega)
  buf_pure
  buf_load 0
  · refine bufCell_read_w8_addr ptr _ dq bs (bs.length / 2) ?_ (by omega) (by omega)
    have : bs.length = 1 ∨ bs.length = 2 ∨ bs.length = 3 := by omega
    rcases this with h | h | h <;> simp [h] <;> bv_omega
  buf_pure 8
  buf_pure 8
  buf_pure 8
  buf_pure
  refine ⟨⟨[], ?_⟩, rfl⟩
  rw [cityHash64_eq_len1to3 hLo hHi]
  rw [bv64_or_lsl8_eq_add, bv64_or_lsl2_eq_add hHi]
  have hK3 : (14504361325974414679#64 : BitVec 64) = cityK3 := rfl
  rw [hK3, BitVec.xor_comm ((BitVec.ofNat 64 bs.length + _) * cityK3)]
  rfl

private theorem murmur_blk_len4to8
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hLo : 4 ≤ bs.length) (hHi : bs.length ≤ 8) :
    BufReaches murmurFn symAddr ab tls (murmurStop ptr dq bs)
      14 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 bs.length)] []
      [.init ptr dq bs] := by
  buf_enter
  buf_load 0
  · exact bufCell_read_w32_zero ptr dq bs (by omega) hLo
  buf_pure
  buf_load 0
  · exact bufCell_read_w32_addr ptr _ dq bs (bs.length - 4)
      (ptr_add_neg_nat ptr _ (by decide) hLo) (by omega) (by omega)
  buf_pure 8
  buf_pure 8
  buf_pure 8
  buf_pure
  refine murmur_blk_tail7 symAddr ab tls ptr dq bs _ _ ?_
  rw [cityHash64_eq_len4to8 hLo hHi]
  exact hashLen16_eq_reassoc _ _

private theorem murmur_blk_len9to16
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hLo : 8 < bs.length) (hHi : bs.length ≤ 16) :
    BufReaches murmurFn symAddr ab tls (murmurStop ptr dq bs)
      3 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 bs.length)] []
      [.init ptr dq bs] := by
  buf_enter
  buf_pure
  buf_load 0
  · exact bufCell_read_w64_zero ptr dq bs (by omega) (by omega)
  buf_pure
  buf_load 0
  · exact bufCell_read_w64_addr ptr _ dq bs (bs.length - 8)
      (ptr_add_neg_nat ptr _ (by decide) (by omega)) (by omega) (by omega)
  buf_pure 8
  buf_pure 8
  buf_pure 8
  buf_pure
  refine ⟨⟨[], ?_⟩, rfl⟩
  rw [cityHash64_eq_len9to16 hLo hHi]
  have hMod : (BitVec.ofNat 64 bs.length).toNat % 64 = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hRot : (loadLE64 bs (bs.length - 8) + BitVec.ofNat 64 bs.length).rotateRight
      ((BitVec.ofNat 64 bs.length).toNat % 64) =
      rotr64 (loadLE64 bs (bs.length - 8) + BitVec.ofNat 64 bs.length) bs.length := by
    rw [hMod, rotr64_eq_rotateRight _ _ (by omega)]
  rw [hRot]
  have hM : (11376068507788127593#64 : BitVec 64) = cityMul := rfl
  simp only [hM]
  generalize loadLE64 bs 0 = a
  generalize loadLE64 bs (bs.length - 8) = b
  have hCore := hashLen16_eq_comm_reassoc a (rotr64 (b + BitVec.ofNat 64 bs.length) bs.length)
  dsimp only [shiftMix] at hCore
  rw [hCore]

private theorem murmur_blk_len17to32
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hLo : 16 < bs.length) (hHi : bs.length ≤ 32) :
    BufReaches murmurFn symAddr ab tls (murmurStop ptr dq bs)
      6 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 bs.length)] []
      [.init ptr dq bs] := by
  buf_enter
  buf_pure
  buf_load 0
  · exact bufCell_read_w64_zero ptr dq bs (by omega) (by omega)
  buf_pure
  buf_load 0
  · exact bufCell_read_w64_addr ptr _ dq bs 8 (by bv_omega) (by omega) (by omega)
  buf_pure
  buf_load 0
  · exact bufCell_read_w64_addr ptr _ dq bs (bs.length - 16)
      (ptr_add_neg_nat ptr _ (by decide) (by omega)) (by omega) (by omega)
  buf_pure
  buf_load 0
  · exact bufCell_read_w64_addr ptr _ dq bs (bs.length - 8)
      (ptr_add_neg_add_nat ptr (k := 16) (j := 8) _ (by decide) (by omega) (by omega))
      (by omega) (by omega)
  buf_pure 16
  buf_pure 16
  buf_pure 16
  buf_pure 16
  buf_pure
  refine murmur_blk_tail7 symAddr ab tls ptr dq bs _ _ ?_
  rw [cityHash64_eq_len17to32 hLo hHi]
  dsimp only [cityHashLen17to32]
  generalize loadLE64 bs 0 = w0
  generalize loadLE64 bs 8 = w8
  generalize loadLE64 bs (bs.length - 16) = wL16
  generalize loadLE64 bs (bs.length - 8) = wL8
  have hK0 : (14097894508562428199#64 : BitVec 64) = cityK0 := rfl
  have hK1 : (13011662864482103923#64 : BitVec 64) = cityK1 := rfl
  have hK2 : (11160318154034397263#64 : BitVec 64) = cityK2 := rfl
  have hK3 : (14504361325974414679#64 : BitVec 64) = cityK3 := rfl
  have hM : (11376068507788127593#64 : BitVec 64) = cityMul := rfl
  simp only [hK0, hK1, hK2, hK3, hM]
  have hr43 : ∀ x : BitVec 64, x.rotateRight 43 = rotr64 x 43 := fun x => (rotr64_eq_rotateRight x 43 (by omega)).symm
  have hr20 : ∀ x : BitVec 64, x.rotateRight 20 = rotr64 x 20 := fun x => (rotr64_eq_rotateRight x 20 (by omega)).symm
  have hr30 : ∀ x : BitVec 64, x.rotateRight 30 = rotr64 x 30 := fun x => (rotr64_eq_rotateRight x 30 (by omega)).symm
  rw [hr43, hr20, hr30]
  have hu : rotr64 (wL8 * cityK2) 30 + rotr64 (w0 * cityK1 - w8) 43 + wL16 * cityK0 =
      rotr64 (w0 * cityK1 - w8) 43 + rotr64 (wL8 * cityK2) 30 + wL16 * cityK0 := by bv_omega
  have hv : w0 * cityK1 + (BitVec.ofNat 64 bs.length + rotr64 (w8 ^^^ cityK3) 20) - wL8 * cityK2 =
      w0 * cityK1 + rotr64 (w8 ^^^ cityK3) 20 - wL8 * cityK2 + BitVec.ofNat 64 bs.length := by bv_omega
  rw [hu, hv]
  exact hashLen16_eq_reassoc _ _

private theorem murmur_blk_len33to64
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hLo : 32 < bs.length) (hHi : bs.length ≤ 64) :
    BufReaches murmurFn symAddr ab tls (murmurStop ptr dq bs)
      5 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 (ptr + BitVec.ofNat 64 bs.length)] []
      [.init ptr dq bs] := by
  buf_enter
  buf_pure
  buf_load 0
  · exact bufCell_read_w64_addr ptr _ dq bs (bs.length - 16)
      (ptr_add_neg_nat ptr _ (by decide) (by omega)) (by omega) (by omega)
  buf_pure
  buf_load 0
  · exact bufCell_read_w64_addr ptr _ dq bs (bs.length - 8)
      (ptr_add_neg_add_nat ptr (k := 16) (j := 8) _ (by decide) (by omega) (by omega))
      (by omega) (by omega)
  buf_pure
  buf_load 0
  · exact bufCell_read_w64_zero ptr dq bs (by omega) (by omega)
  buf_pure
  buf_load 0
  · exact bufCell_read_w64_addr ptr _ dq bs 8 (by bv_omega) (by omega) (by omega)
  buf_pure
  buf_load 0
  · exact bufCell_read_w64_addr ptr _ dq bs (bs.length - 32)
      (ptr_add_neg_nat ptr _ (by decide) (by omega)) (by omega) (by omega)
  buf_pure
  buf_load 0
  · exact bufCell_read_w64_addr ptr _ dq bs (bs.length - 24)
      (ptr_add_neg_add_nat ptr (k := 32) (j := 8) _ (by decide) (by omega) (by omega))
      (by omega) (by omega)
  buf_pure
  buf_load 0
  · exact bufCell_read_w64_addr ptr _ dq bs 16 (by bv_omega) (by omega) (by omega)
  buf_pure
  buf_load 0
  · exact bufCell_read_w64_addr ptr _ dq bs 24 (by bv_omega) (by omega) (by omega)
  buf_pure 16
  buf_pure 16
  buf_pure 16
  buf_pure 16
  buf_pure
  refine murmur_blk_tail8 symAddr ab tls ptr dq bs _ _ ?_
  rw [cityHash64_eq_len33to64 hLo hHi]
  dsimp only [cityHashLen33to64]
  generalize loadLE64 bs 0 = w0
  generalize loadLE64 bs 8 = w8
  generalize loadLE64 bs 16 = w16
  generalize loadLE64 bs 24 = w24
  generalize loadLE64 bs (bs.length - 32) = wL32
  generalize loadLE64 bs (bs.length - 24) = wL24
  generalize loadLE64 bs (bs.length - 16) = wL16
  generalize loadLE64 bs (bs.length - 8) = wL8
  have hK0 : (14097894508562428199#64 : BitVec 64) = cityK0 := rfl
  have hK2 : (11160318154034397263#64 : BitVec 64) = cityK2 := rfl
  simp only [hK0, hK2]
  have hr7 : ∀ x : BitVec 64, x.rotateRight 7 = rotr64 x 7 := fun x => (rotr64_eq_rotateRight x 7 (by omega)).symm
  have hr31 : ∀ x : BitVec 64, x.rotateRight 31 = rotr64 x 31 := fun x => (rotr64_eq_rotateRight x 31 (by omega)).symm
  have hr37 : ∀ x : BitVec 64, x.rotateRight 37 = rotr64 x 37 := fun x => (rotr64_eq_rotateRight x 37 (by omega)).symm
  have hr52 : ∀ x : BitVec 64, x.rotateRight 52 = rotr64 x 52 := fun x => (rotr64_eq_rotateRight x 52 (by omega)).symm
  simp only [hr7, hr31, hr37, hr52]
  have ha0 : wL16 + BitVec.ofNat 64 bs.length = BitVec.ofNat 64 bs.length + wL16 := by bv_omega
  have ha3 : wL32 + w16 = w16 + wL32 := by bv_omega
  have hz1 : wL8 + w24 = w24 + wL8 := by bv_omega
  simp only [ha0, ha3, hz1]
  have ha4 : wL24 + (w16 + wL32) = (w16 + wL32) + wL24 := by bv_omega
  have hb1 : (w24 + wL8) + (w16 + wL32) = (w16 + wL32) + (w24 + wL8) := by bv_omega
  simp only [ha4, hb1]
  generalize w0 + (BitVec.ofNat 64 bs.length + wL16) * cityK0 = a0
  generalize w16 + wL32 = a3
  generalize w24 + wL8 = z1
  have hvs : rotr64 (a0 + w8) 7 + rotr64 a0 37 + rotr64 (a0 + w24) 52 + rotr64 (a0 + w8 + w16) 31 =
      rotr64 (a0 + w24) 52 + rotr64 (a0 + w8 + w16) 31 + (rotr64 a0 37 + rotr64 (a0 + w8) 7) := by
    bv_omega
  have hvfws : a0 + w8 + w16 + (w24 + rotr64 a3 37 + rotr64 (a3 + wL24) 7 +
        rotr64 (a3 + z1) 52 + rotr64 (a3 + wL24 + wL16) 31) =
      (a0 + w8 + w16 + w24) + (rotr64 (a3 + z1) 52 + rotr64 (a3 + wL24 + wL16) 31 +
        (rotr64 a3 37 + rotr64 (a3 + wL24) 7)) := by
    bv_omega
  rw [hvs, hvfws]
  generalize rotr64 (a0 + w24) 52 + rotr64 (a0 + w8 + w16) 31 + (rotr64 a0 37 + rotr64 (a0 + w8) 7) = vs
  generalize (a0 + w8 + w16 + w24) + (rotr64 (a3 + z1) 52 + rotr64 (a3 + wL24 + wL16) 31 +
        (rotr64 a3 37 + rotr64 (a3 + wL24) 7)) = vfws
  generalize a3 + wL24 + wL16 + z1 + vs = wfvs
  rw [BitVec.add_comm (wfvs * cityK0) (vfws * cityK2)]
  change shiftMix (vs + shiftMix (vfws * cityK2 + wfvs * cityK0) * cityK0) * cityK2 = _
  rw [BitVec.add_comm vs _]

private theorem bv64_and_not63_eq {len : Nat} (hLo : 64 < len) (hLt : len < 2 ^ 64) :
    (BitVec.ofNat 64 len - 1#64) &&& 18446744073709551552#64 =
      BitVec.ofNat 64 (64 * ((len - 1) / 64)) := by
  have hSub : BitVec.ofNat 64 len - 1#64 = BitVec.ofNat 64 (len - 1) := by
    have : len = (len - 1) + 1 := by omega
    rw [this, BitVec.ofNat_add]; bv_omega
  rw [hSub]
  apply BitVec.eq_of_toNat_eq
  have h1 : (len - 1) < 2 ^ 64 := by omega
  have h2 : 64 * ((len - 1) / 64) < 2 ^ 64 := by omega
  have hAnd : ∀ x : BitVec 64, (x &&& 18446744073709551552#64).toNat = 64 * (x.toNat / 64) := by
    intro x
    have hEq : x &&& 18446744073709551552#64 = (x >>> 6) <<< 6 := by bv_solve
    rw [hEq]
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq]
    have hx : x.toNat < 2 ^ 64 := x.isLt
    have hmul : x.toNat / 2 ^ 6 * 2 ^ 6 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hmul]
    omega
  rw [hAnd]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]

private theorem ptr_pos32_neg (ptr : BitVec 64) (pos : Nat) {k : Nat} (c : BitVec 64)
    (hc : c + BitVec.ofNat 64 k = 0#64) (hk : k ≤ 32) :
    ptr + BitVec.ofNat 64 (pos + 32) + c = ptr + BitVec.ofNat 64 (pos + (32 - k)) := by
  have h1 : BitVec.ofNat 64 (pos + 32) = BitVec.ofNat 64 (pos + (32 - k)) + BitVec.ofNat 64 k := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [h1]; bv_omega

private theorem ptr_pos32_neg_add (ptr : BitVec 64) (pos : Nat) {k j : Nat} (c : BitVec 64)
    (hc : c + BitVec.ofNat 64 k = 0#64) (hk : k ≤ 32) :
    ptr + BitVec.ofNat 64 (pos + 32) + c + BitVec.ofNat 64 j =
      ptr + BitVec.ofNat 64 (pos + (32 - k + j)) := by
  rw [ptr_pos32_neg ptr pos c hc hk]
  have h1 : pos + (32 - k + j) = (pos + (32 - k)) + j := by omega
  rw [h1, BitVec.ofNat_add]; bv_omega

private theorem ptr_pos32_add (ptr : BitVec 64) (pos j : Nat) :
    ptr + BitVec.ofNat 64 (pos + 32) + BitVec.ofNat 64 j =
      ptr + BitVec.ofNat 64 (pos + (32 + j)) := by
  have h1 : pos + (32 + j) = (pos + 32) + j := by omega
  rw [h1, BitVec.ofNat_add]; bv_omega

private theorem bv64_add_ac1 (a b c : BitVec 64) : a + (b + c) = c + (a + b) := by bv_omega
private theorem bv64_add_ac2 (a b c d : BitVec 64) : a + b + (c + d) = a + b + c + d := by bv_omega
private theorem bv64_add_ac3 (a b c d : BitVec 64) : a + b + c + d = a + c + b + d := by bv_omega
private theorem bv64_add_ac4 (a b c : BitVec 64) : a + b + c = c + b + a := by bv_omega
private theorem bv64_add_ac5 (a b c d : BitVec 64) : a + (b + c) + d = a + b + c + d := by bv_omega
private theorem bv64_add_ac6 (a b c d : BitVec 64) : a + b + c + d = d + b + a + c := by bv_omega

private theorem murmur_blk_epilogue
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (xf yf zf v0f v1f w0f w1f : BitVec 64)
    (hEq : hashLen16 (hashLen16 v0f w0f + shiftMix yf * cityK1 + zf)
        (hashLen16 v1f w1f + xf) = cityHash64 bs) :
    BufReaches murmurFn symAddr ab tls (murmurStop ptr dq bs)
      11
      [.int .w64 cityK1, .int .w64 cityMul,
       .int .w64 yf, .int .w64 xf,
       .int .w64 w1f, .int .w64 v0f, .int .w64 w0f, .int .w64 zf, .int .w64 v1f]
      [] [.init ptr dq bs] := by
  buf_enter
  buf_pure 16
  buf_pure 16
  buf_pure 16
  buf_pure
  buf_enter
  buf_pure
  refine ⟨⟨[], ?_⟩, rfl⟩
  rw [← hEq]
  have h1 := hashLen16_eq_comm_reassoc v0f w0f
  have h2 := hashLen16_eq_comm_reassoc v1f w1f
  dsimp only [shiftMix] at h1 h2 ⊢
  rw [h1, h2]
  rw [bv64_add_ac4 zf ((yf ^^^ yf >>> 47) * cityK1) (hashLen16 v0f w0f)]
  rw [BitVec.add_comm xf (hashLen16 v1f w1f)]
  have h3 := hashLen16_eq_comm_reassoc
    (hashLen16 v0f w0f + (yf ^^^ yf >>> 47) * cityK1 + zf)
    (hashLen16 v1f w1f + xf)
  dsimp only [shiftMix] at h3
  rw [h3]

private theorem bv64_add_ac7 (a b c : BitVec 64) : a + b + c = c + a + b := by bv_omega
private theorem bv64_neg_add64 (a : BitVec 64) : 0#64 - (a + 64#64) + 64#64 = 0#64 - a := by bv_omega

private theorem bv64_neg_mul64_add64 (steps : Nat) :
    0#64 - BitVec.ofNat 64 (64 * (steps + 1)) + 64#64 = 0#64 - BitVec.ofNat 64 (64 * steps) := by
  have h : 64 * (steps + 1) = 64 * steps + 64 := by omega
  rw [h, BitVec.ofNat_add]
  exact bv64_neg_add64 _

private theorem bv64_neg_mul64_ne_zero {k : Nat} (hkPos : 0 < k) (hkLt : 64 * k < 2 ^ 64) :
    (0#64 - BitVec.ofNat 64 (64 * k) != 0#64) = true := by
  have hne : 0#64 - BitVec.ofNat 64 (64 * k) ≠ 0#64 := by
    intro heq
    have h0 : BitVec.ofNat 64 (64 * k) = 0#64 := by bv_omega
    have := congrArg BitVec.toNat h0
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkLt] at this
    omega
  exact bne_iff_ne.mpr hne

private theorem weakHashLen32_ir_eq (w x y z a b : BitVec 64) :
    (w + a + (x + y) + z = (weakHashLen32WithSeeds w x y z a b).1) ∧
    ((w + a + (x + y)).rotateRight 44 + (w + a) + (b + (w + a) + z).rotateRight 21 =
      (weakHashLen32WithSeeds w x y z a b).2) := by
  have hr44 : ∀ t : BitVec 64, t.rotateRight 44 = rotr64 t 44 :=
    fun t => (rotr64_eq_rotateRight t 44 (by omega)).symm
  have hr21 : ∀ t : BitVec 64, t.rotateRight 21 = rotr64 t 21 :=
    fun t => (rotr64_eq_rotateRight t 21 (by omega)).symm
  dsimp only [weakHashLen32WithSeeds]
  rw [hr44, hr21, BitVec.add_comm w a, bv64_add_ac2 a w x y]
  exact ⟨rfl, bv64_add_ac7 _ (a + w) _⟩

private theorem murmur_loop_step_alg (x y z v0 v1 w0 w1 m0 m8 m16 m24 m32 m40 m48 m56 : BitVec 64) :
    let x1 := rotr64 (x + y + v0 + m8) 37 * cityK1
    let y1 := rotr64 (y + v1 + m48) 42 * cityK1
    let x2 := x1 ^^^ w1
    let y2 := y1 + v0 + m40
    let z1 := rotr64 (z + w0) 33 * cityK1
    let v' := weakHashLen32WithSeeds m0 m8 m16 m24 (v1 * cityK1) (x2 + w0)
    let w' := weakHashLen32WithSeeds m32 m40 m48 m56 (z1 + w1) (y2 + m16)
    (m40 + v0 + (y + v1 + m48).rotateRight 42 * cityK1 = y2) ∧
    ((z + w0).rotateRight 33 * cityK1 = z1) ∧
    ((((z + w0).rotateRight 33 * cityK1 + (w1 + m32) + (m40 + m48)).rotateRight 44 +
      ((z + w0).rotateRight 33 * cityK1 + (w1 + m32)) +
      (m40 + v0 + (y + v1 + m48).rotateRight 42 * cityK1 +
        (m16 + ((z + w0).rotateRight 33 * cityK1 + (w1 + m32))) + m56).rotateRight 21) = w'.2) ∧
    (m0 + v1 * cityK1 + (m8 + m16) + m24 = v'.1) ∧
    ((z + w0).rotateRight 33 * cityK1 + (w1 + m32) + (m40 + m48) + m56 = w'.1) ∧
    ((x + v0 + y + m8).rotateRight 37 * cityK1 ^^^ w1 = x2) ∧
    (((m0 + v1 * cityK1 + (m8 + m16)).rotateRight 44 + (m0 + v1 * cityK1) +
      (m0 + v1 * cityK1 + w0 + m24 + ((x + v0 + y + m8).rotateRight 37 * cityK1 ^^^ w1)).rotateRight 21) = v'.2) := by
  intro x1 y1 x2 y2 z1 v' w'
  have hr33 : ∀ t : BitVec 64, t.rotateRight 33 = rotr64 t 33 :=
    fun t => (rotr64_eq_rotateRight t 33 (by omega)).symm
  have hr37 : ∀ t : BitVec 64, t.rotateRight 37 = rotr64 t 37 :=
    fun t => (rotr64_eq_rotateRight t 37 (by omega)).symm
  have hr42 : ∀ t : BitVec 64, t.rotateRight 42 = rotr64 t 42 :=
    fun t => (rotr64_eq_rotateRight t 42 (by omega)).symm
  have hx1 : (x + v0 + y + m8).rotateRight 37 * cityK1 = x1 := by
    dsimp only [x1]; rw [hr37, bv64_add_ac3 x v0 y m8]
  have hy2 : m40 + v0 + (y + v1 + m48).rotateRight 42 * cityK1 = y2 := by
    dsimp only [y2, y1]; rw [hr42, bv64_add_ac4]
  have hz1 : (z + w0).rotateRight 33 * cityK1 = z1 := by dsimp only [z1]; rw [hr33]
  have hvw := weakHashLen32_ir_eq m0 m8 m16 m24 (v1 * cityK1) (x2 + w0)
  have hww := weakHashLen32_ir_eq m32 m40 m48 m56 (z1 + w1) (y2 + m16)
  refine ⟨hy2, hz1, ?_, hvw.1, ?_, by rw [hx1], ?_⟩
  · rw [hz1, hy2, bv64_add_ac1 z1 w1 m32, bv64_add_ac5 y2 m16 (m32 + (z1 + w1)) m56]; exact hww.2
  · rw [hz1, bv64_add_ac1 z1 w1 m32]; exact hww.1
  · rw [hx1, bv64_add_ac6 (m0 + v1 * cityK1) w0 m24 x2]; exact hvw.2

private theorem bufReaches_args_eq {pfn : PromotedFn} {symAddr : SymId → BitVec 64}
    {ab : AllocaId → BitVec 64} {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop}
    {b : BlockId} {vs₁ vs₂ : List Val} {rs : RegEnv} {m : BufMem}
    (h : vs₁ = vs₂) (hR : BufReaches pfn symAddr ab tls Stop b vs₂ rs m) :
    BufReaches pfn symAddr ab tls Stop b vs₁ rs m := h ▸ hR

private theorem murmur_blk_loop_step
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hLenLt : bs.length < 2 ^ 64)
    (steps pos : Nat) (hRange : pos + 64 * (steps + 1) < bs.length)
    (x y z v0 v1 w0 w1 : BitVec 64)
    (hCont :
      let x1 := rotr64 (x + y + v0 + loadLE64 bs (pos + 8)) 37 * cityK1
      let y1 := rotr64 (y + v1 + loadLE64 bs (pos + 48)) 42 * cityK1
      let x2 := x1 ^^^ w1
      let y2 := y1 + v0 + loadLE64 bs (pos + 40)
      let z1 := rotr64 (z + w0) 33 * cityK1
      let v' := weakHashLen32WithSeeds (loadLE64 bs pos) (loadLE64 bs (pos + 8))
        (loadLE64 bs (pos + 16)) (loadLE64 bs (pos + 24)) (v1 * cityK1) (x2 + w0)
      let w' := weakHashLen32WithSeeds (loadLE64 bs (pos + 32)) (loadLE64 bs (pos + 40))
        (loadLE64 bs (pos + 48)) (loadLE64 bs (pos + 56)) (z1 + w1) (y2 + loadLE64 bs (pos + 16))
      if steps = 0 then
        BufReaches murmurFn symAddr ab tls (murmurStop ptr dq bs)
          11
          [.int .w64 cityK1, .int .w64 cityMul,
           .int .w64 y2, .int .w64 z1,
           .int .w64 w'.2, .int .w64 v'.1, .int .w64 w'.1, .int .w64 x2, .int .w64 v'.2]
          [] [.init ptr dq bs]
      else
        BufReaches murmurFn symAddr ab tls (murmurStop ptr dq bs)
          10
          [.int .w64 (ptr + BitVec.ofNat 64 (pos + 64 + 32)),
           .int .w64 cityK1, .int .w64 cityMul,
           .int .w64 y2, .int .w64 z1,
           .int .w64 (0#64 - BitVec.ofNat 64 (64 * steps)),
           .int .w64 w'.2, .int .w64 v'.1, .int .w64 w'.1, .int .w64 x2, .int .w64 v'.2]
          [] [.init ptr dq bs]) :
    BufReaches murmurFn symAddr ab tls (murmurStop ptr dq bs)
      10
      [.int .w64 (ptr + BitVec.ofNat 64 (pos + 32)),
       .int .w64 cityK1, .int .w64 cityMul,
       .int .w64 y, .int .w64 x,
       .int .w64 (0#64 - BitVec.ofNat 64 (64 * (steps + 1))),
       .int .w64 w1, .int .w64 v0, .int .w64 w0, .int .w64 z, .int .w64 v1]
      [] [.init ptr dq bs] := by
  buf_enter; buf_pure
  buf_load 0
  · exact bufCell_read_w64_addr ptr _ dq bs pos
      (by simpa using ptr_pos32_neg ptr pos (k := 32) _ (by decide) (by omega)) (by omega) (by omega)
  buf_pure; buf_load 0
  · exact bufCell_read_w64_addr ptr _ dq bs (pos + 8)
      (ptr_pos32_neg_add ptr pos (k := 32) (j := 8) _ (by decide) (by omega)) (by omega) (by omega)
  buf_pure; buf_load 0
  · exact bufCell_read_w64_addr ptr _ dq bs (pos + 48) (ptr_pos32_add ptr pos 16) (by omega) (by omega)
  buf_pure; buf_load 0
  · exact bufCell_read_w64_addr ptr _ dq bs (pos + 56) (ptr_pos32_add ptr pos 24) (by omega) (by omega)
  buf_pure; buf_load 0
  · exact bufCell_read_w64_addr ptr _ dq bs (pos + 32) rfl (by omega) (by omega)
  buf_pure; buf_load 0
  · exact bufCell_read_w64_addr ptr _ dq bs (pos + 40) (ptr_pos32_add ptr pos 8) (by omega) (by omega)
  buf_pure; buf_load 0
  · exact bufCell_read_w64_addr ptr _ dq bs (pos + 16)
      (ptr_pos32_neg ptr pos (k := 16) _ (by decide) (by omega)) (by omega) (by omega)
  buf_pure; buf_load 0
  · exact bufCell_read_w64_addr ptr _ dq bs (pos + 24)
      (ptr_pos32_neg_add ptr pos (k := 16) (j := 8) _ (by decide) (by omega)) (by omega) (by omega)
  buf_pure 16; buf_pure 16; buf_pure
  buf_branch
  · rename_i hT
    rw [bv64_neg_mul64_add64 steps] at hT
    by_cases hs : steps = 0
    · subst hs; simp at hT
    · simp only [hs, ↓reduceIte] at hCont
      refine bufReaches_args_eq ?_ hCont
      have hPtr : ptr + BitVec.ofNat 64 (pos + 32) + 64#64 = ptr + BitVec.ofNat 64 (pos + 64 + 32) := by
        have : pos + 64 + 32 = (pos + 32) + 64 := by omega
        rw [this, BitVec.ofNat_add]; bv_omega
      have hAlg := murmur_loop_step_alg x y z v0 v1 w0 w1
        (loadLE64 bs pos) (loadLE64 bs (pos + 8)) (loadLE64 bs (pos + 16)) (loadLE64 bs (pos + 24))
        (loadLE64 bs (pos + 32)) (loadLE64 bs (pos + 40)) (loadLE64 bs (pos + 48)) (loadLE64 bs (pos + 56))
      simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true]
      exact ⟨hPtr, hAlg.1, hAlg.2.1, bv64_neg_mul64_add64 steps,
        hAlg.2.2.1, hAlg.2.2.2.1, hAlg.2.2.2.2.1, hAlg.2.2.2.2.2.1, hAlg.2.2.2.2.2.2⟩
  · rename_i hF
    rw [bv64_neg_mul64_add64 steps] at hF
    by_cases hs : steps = 0
    · simp only [hs, ↓reduceIte] at hCont
      refine bufReaches_args_eq ?_ hCont
      have hAlg := murmur_loop_step_alg x y z v0 v1 w0 w1
        (loadLE64 bs pos) (loadLE64 bs (pos + 8)) (loadLE64 bs (pos + 16)) (loadLE64 bs (pos + 24))
        (loadLE64 bs (pos + 32)) (loadLE64 bs (pos + 40)) (loadLE64 bs (pos + 48)) (loadLE64 bs (pos + 56))
      simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true]
      exact ⟨hAlg.1, hAlg.2.1, hAlg.2.2.1, hAlg.2.2.2.1, hAlg.2.2.2.2.1,
        hAlg.2.2.2.2.2.1, hAlg.2.2.2.2.2.2⟩
    · exact absurd (bv64_neg_mul64_ne_zero (k := steps) (by omega) (by omega)) hF

private theorem prod2_proj {α : Type} (v w : BitVec 64 × BitVec 64)
    (f : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → α) :
    (let (a, b) := v; let (c, d) := w; f a b c d) = f v.1 v.2 w.1 w.2 := by
  cases v; cases w; rfl

private theorem cityHashLoopStep_eq_proj (bs : List (BitVec 8)) (pos : Nat)
    (x y z v0 v1 w0 w1 : BitVec 64) :
    cityHashLoopStep bs pos x y z v0 v1 w0 w1 =
      let x1 := rotr64 (x + y + v0 + loadLE64 bs (pos + 8)) 37 * cityK1
      let y1 := rotr64 (y + v1 + loadLE64 bs (pos + 48)) 42 * cityK1
      let x2 := x1 ^^^ w1
      let y2 := y1 + v0 + loadLE64 bs (pos + 40)
      let z1 := rotr64 (z + w0) 33 * cityK1
      let v' := weakHashLen32At bs pos (v1 * cityK1) (x2 + w0)
      let w' := weakHashLen32At bs (pos + 32) (z1 + w1) (y2 + loadLE64 bs (pos + 16))
      (z1, y2, x2, v'.1, v'.2, w'.1, w'.2) :=
  let x1 := rotr64 (x + y + v0 + loadLE64 bs (pos + 8)) 37 * cityK1
  let y1 := rotr64 (y + v1 + loadLE64 bs (pos + 48)) 42 * cityK1
  let x2 := x1 ^^^ w1
  let y2 := y1 + v0 + loadLE64 bs (pos + 40)
  let z1 := rotr64 (z + w0) 33 * cityK1
  prod2_proj (weakHashLen32At bs pos (v1 * cityK1) (x2 + w0))
    (weakHashLen32At bs (pos + 32) (z1 + w1) (y2 + loadLE64 bs (pos + 16)))
    (fun a b c d => (z1, y2, x2, a, b, c, d))

private theorem cityHashLenGt64_eq_proj (bs : List (BitVec 8)) :
    cityHashLenGt64 bs =
      let len := bs.length
      let len64 : BitVec 64 := BitVec.ofNat 64 len
      let x0 := loadLE64 bs (len - 40)
      let y0 := loadLE64 bs (len - 16) + loadLE64 bs (len - 56)
      let z0 := hashLen16 (loadLE64 bs (len - 48) + len64) (loadLE64 bs (len - 24))
      let v := weakHashLen32At bs (len - 64) len64 z0
      let w := weakHashLen32At bs (len - 32) (y0 + cityK1) x0
      let x1 := x0 * cityK1 + loadLE64 bs 0
      let steps := (len - 1) / 64
      let (xf, yf, zf, v0f, v1f, w0f, w1f) := cityHashLoop bs 0 steps x1 y0 z0 v.1 v.2 w.1 w.2
      hashLen16
        (hashLen16 v0f w0f + shiftMix yf * cityK1 + zf)
        (hashLen16 v1f w1f + xf) :=
  let len := bs.length
  let len64 : BitVec 64 := BitVec.ofNat 64 len
  let x0 := loadLE64 bs (len - 40)
  let y0 := loadLE64 bs (len - 16) + loadLE64 bs (len - 56)
  let z0 := hashLen16 (loadLE64 bs (len - 48) + len64) (loadLE64 bs (len - 24))
  let x1 := x0 * cityK1 + loadLE64 bs 0
  let steps := (len - 1) / 64
  prod2_proj (weakHashLen32At bs (len - 64) len64 z0)
    (weakHashLen32At bs (len - 32) (y0 + cityK1) x0)
    (fun v0 v1 w0 w1 =>
      let (xf, yf, zf, v0f, v1f, w0f, w1f) := cityHashLoop bs 0 steps x1 y0 z0 v0 v1 w0 w1
      hashLen16 (hashLen16 v0f w0f + shiftMix yf * cityK1 + zf) (hashLen16 v1f w1f + xf))

private theorem murmur_blk_loop
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hLenLt : bs.length < 2 ^ 64)
    (steps pos : Nat) (hRange : pos + 64 * (steps + 1) < bs.length)
    (x y z v0 v1 w0 w1 : BitVec 64)
    (hEq :
      let (xf, yf, zf, v0f, v1f, w0f, w1f) :=
        cityHashLoop bs pos (steps + 1) x y z v0 v1 w0 w1
      hashLen16 (hashLen16 v0f w0f + shiftMix yf * cityK1 + zf)
        (hashLen16 v1f w1f + xf) = cityHash64 bs) :
    BufReaches murmurFn symAddr ab tls (murmurStop ptr dq bs)
      10
      [.int .w64 (ptr + BitVec.ofNat 64 (pos + 32)),
       .int .w64 cityK1, .int .w64 cityMul,
       .int .w64 y, .int .w64 x,
       .int .w64 (0#64 - BitVec.ofNat 64 (64 * (steps + 1))),
       .int .w64 w1, .int .w64 v0, .int .w64 w0, .int .w64 z, .int .w64 v1]
      [] [.init ptr dq bs] := by
  induction steps generalizing pos x y z v0 v1 w0 w1 with
  | zero =>
    refine murmur_blk_loop_step symAddr ab tls ptr dq bs hLenLt 0 pos hRange x y z v0 v1 w0 w1 ?_
    rw [cityHashLoop_succ, cityHashLoopStep_eq_proj] at hEq
    dsimp only [weakHashLen32At, cityHashLoop_zero] at hEq
    exact murmur_blk_epilogue symAddr ab tls ptr dq bs _ _ _ _ _ _ _ hEq
  | succ steps' ih =>
    refine murmur_blk_loop_step symAddr ab tls ptr dq bs hLenLt (steps' + 1) pos hRange x y z v0 v1 w0 w1 ?_
    rw [cityHashLoop_succ, cityHashLoopStep_eq_proj] at hEq
    dsimp only [weakHashLen32At] at hEq
    exact ih (pos + 64) (by omega) _ _ _ _ _ _ _ hEq

private theorem bv64_add_ac8 (a b c d : BitVec 64) : a + b + (c + d) = c + (b + a + d) := by bv_omega
private theorem bv64_add_ac9 (a b c : BitVec 64) : a + (b + c) = b + a + c := by bv_omega

private theorem murmur_gt64_init_list_eq
    (ptr len64 negRem m0 mL64 mL56 mL48 mL40 mL32 mL24 mL16 mL8 : BitVec 64) :
    let y0 := mL16 + mL56
    let z0 := hashLen16 (mL48 + len64) mL24
    let v := weakHashLen32WithSeeds mL64 mL56 mL48 mL40 len64 z0
    let w := weakHashLen32WithSeeds mL32 mL24 mL16 mL8 (y0 + cityK1) mL40
    let zIr :=
      (((mL24 ^^^ ((mL24 ^^^ (mL48 + len64)) * 11376068507788127593#64) >>> 47 ^^^
          (mL24 ^^^ (mL48 + len64)) * 11376068507788127593#64) * 11376068507788127593#64 ^^^
        ((mL24 ^^^ ((mL24 ^^^ (mL48 + len64)) * 11376068507788127593#64) >>> 47 ^^^
          (mL24 ^^^ (mL48 + len64)) * 11376068507788127593#64) * 11376068507788127593#64) >>> 47) *
        11376068507788127593#64)
    [Val.int .w64 (ptr + 32#64),
     Val.int .w64 13011662864482103923#64,
     Val.int .w64 11376068507788127593#64,
     Val.int .w64 (mL56 + mL16),
     Val.int .w64 (m0 + mL40 * 13011662864482103923#64),
     Val.int .w64 negRem,
     Val.int .w64 ((mL56 + mL16 + (mL32 + 13011662864482103923#64) + (mL24 + mL16)).rotateRight 44 +
       (mL56 + mL16 + (mL32 + 13011662864482103923#64)) +
       (mL56 + mL16 + (mL32 + 13011662864482103923#64) + (mL40 + mL8)).rotateRight 21),
     Val.int .w64 (mL64 + len64 + (mL56 + mL48) + mL40),
     Val.int .w64 (mL56 + mL16 + (mL32 + 13011662864482103923#64) + (mL24 + mL16) + mL8),
     Val.int .w64 zIr,
     Val.int .w64 ((mL64 + len64 + (mL56 + mL48)).rotateRight 44 + (mL64 + len64) +
       (mL40 + (mL64 + len64) + zIr).rotateRight 21)] =
    [Val.int .w64 (ptr + BitVec.ofNat 64 (0 + 32)),
     Val.int .w64 cityK1,
     Val.int .w64 cityMul,
     Val.int .w64 y0,
     Val.int .w64 (mL40 * cityK1 + m0),
     Val.int .w64 negRem,
     Val.int .w64 w.2,
     Val.int .w64 v.1,
     Val.int .w64 w.1,
     Val.int .w64 z0,
     Val.int .w64 v.2] := by
  intro y0 z0 v w zIr
  have hK1 : (13011662864482103923#64 : BitVec 64) = cityK1 := rfl
  have hM : (11376068507788127593#64 : BitVec 64) = cityMul := rfl
  have hz0 : zIr = z0 := by
    have h := hashLen16_eq_comm_reassoc (mL48 + len64) mL24
    dsimp only [shiftMix] at h
    exact h
  have hvw := weakHashLen32_ir_eq mL64 mL56 mL48 mL40 len64 z0
  have hww := weakHashLen32_ir_eq mL32 mL24 mL16 mL8 (y0 + cityK1) mL40
  have hy0 : mL56 + mL16 + (mL32 + cityK1) = mL32 + (y0 + cityK1) :=
    bv64_add_ac8 mL56 mL16 mL32 cityK1
  simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true, hK1]
  refine ⟨hM, BitVec.add_comm mL56 mL16, BitVec.add_comm m0 _, ?_, hvw.1, ?_, hz0, ?_⟩
  · rw [hy0, bv64_add_ac9 (mL32 + (y0 + cityK1)) mL40 mL8]; exact hww.2
  · rw [hy0]; exact hww.1
  · rw [hz0, bv64_add_ac4 mL40 (mL64 + len64) z0]; exact hvw.2

private theorem murmur_blk_lenGt64
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hLo : 64 < bs.length) (hLenLt : bs.length < 2 ^ 64) :
    BufReaches murmurFn symAddr ab tls (murmurStop ptr dq bs)
      9 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 (ptr + BitVec.ofNat 64 bs.length)] []
      [.init ptr dq bs] := by
  buf_enter
  buf_pure
  buf_load 0
  · exact bufCell_read_w64_addr ptr _ dq bs (bs.length - 56)
      (ptr_add_neg_nat ptr _ (by decide) (by omega)) (by omega) (by omega)
  buf_pure
  buf_load 0
  · exact bufCell_read_w64_addr ptr _ dq bs (bs.length - 48)
      (ptr_add_neg_add_nat ptr (k := 56) (j := 8) _ (by decide) (by omega) (by omega))
      (by omega) (by omega)
  buf_pure
  buf_load 0
  · exact bufCell_read_w64_addr ptr _ dq bs (bs.length - 32)
      (ptr_add_neg_nat ptr _ (by decide) (by omega)) (by omega) (by omega)
  buf_pure
  buf_load 0
  · exact bufCell_read_w64_addr ptr _ dq bs (bs.length - 24)
      (ptr_add_neg_add_nat ptr (k := 32) (j := 8) _ (by decide) (by omega) (by omega))
      (by omega) (by omega)
  buf_pure
  buf_load 0
  · exact bufCell_read_w64_addr ptr _ dq bs (bs.length - 16)
      (ptr_add_neg_nat ptr _ (by decide) (by omega)) (by omega) (by omega)
  buf_pure
  buf_load 0
  · exact bufCell_read_w64_addr ptr _ dq bs (bs.length - 8)
      (ptr_add_neg_add_nat ptr (k := 16) (j := 8) _ (by decide) (by omega) (by omega))
      (by omega) (by omega)
  buf_pure
  buf_load 0
  · exact bufCell_read_w64_addr ptr _ dq bs (bs.length - 64)
      (ptr_add_neg_nat ptr _ (by decide) (by omega)) (by omega) (by omega)
  buf_pure
  buf_load 0
  · exact bufCell_read_w64_addr ptr _ dq bs (bs.length - 40)
      (ptr_add_neg_nat ptr _ (by decide) (by omega)) (by omega) (by omega)
  buf_pure
  buf_load 0
  · exact bufCell_read_w64_zero ptr dq bs (by omega) (by omega)
  buf_pure 16
  buf_pure 16
  buf_pure 16
  buf_pure
  let steps' := (bs.length - 1) / 64 - 1
  have hStepsEq : (bs.length - 1) / 64 = steps' + 1 := by omega
  have hLoop := murmur_blk_loop symAddr ab tls ptr dq bs hLenLt steps' 0 (by omega)
    (loadLE64 bs (bs.length - 40) * cityK1 + loadLE64 bs 0)
    (loadLE64 bs (bs.length - 16) + loadLE64 bs (bs.length - 56))
    (hashLen16 (loadLE64 bs (bs.length - 48) + BitVec.ofNat 64 bs.length) (loadLE64 bs (bs.length - 24)))
    (weakHashLen32At bs (bs.length - 64) (BitVec.ofNat 64 bs.length)
      (hashLen16 (loadLE64 bs (bs.length - 48) + BitVec.ofNat 64 bs.length) (loadLE64 bs (bs.length - 24)))).1
    (weakHashLen32At bs (bs.length - 64) (BitVec.ofNat 64 bs.length)
      (hashLen16 (loadLE64 bs (bs.length - 48) + BitVec.ofNat 64 bs.length) (loadLE64 bs (bs.length - 24)))).2
    (weakHashLen32At bs (bs.length - 32)
      (loadLE64 bs (bs.length - 16) + loadLE64 bs (bs.length - 56) + cityK1)
      (loadLE64 bs (bs.length - 40))).1
    (weakHashLen32At bs (bs.length - 32)
      (loadLE64 bs (bs.length - 16) + loadLE64 bs (bs.length - 56) + cityK1)
      (loadLE64 bs (bs.length - 40))).2
    (by rw [← hStepsEq, cityHash64_eq_lenGt64 hLo, cityHashLenGt64_eq_proj])
  refine bufReaches_args_eq ?_ hLoop
  have hCnt : 0#64 - (BitVec.ofNat 64 bs.length - 1#64 &&& 18446744073709551552#64) =
      0#64 - BitVec.ofNat 64 (64 * (steps' + 1)) := by
    rw [bv64_and_not63_eq hLo hLenLt, hStepsEq]
  have hOff1 : bs.length - 64 + 8 = bs.length - 56 := by omega
  have hOff2 : bs.length - 64 + 16 = bs.length - 48 := by omega
  have hOff3 : bs.length - 64 + 24 = bs.length - 40 := by omega
  have hOff4 : bs.length - 32 + 8 = bs.length - 24 := by omega
  have hOff5 : bs.length - 32 + 16 = bs.length - 16 := by omega
  have hOff6 : bs.length - 32 + 24 = bs.length - 8 := by omega
  dsimp only [weakHashLen32At]
  rw [hCnt, hOff1, hOff2, hOff3, hOff4, hOff5, hOff6]
  exact murmur_gt64_init_list_eq ptr (BitVec.ofNat 64 bs.length)
    (0#64 - BitVec.ofNat 64 (64 * (steps' + 1)))
    (loadLE64 bs 0) (loadLE64 bs (bs.length - 64)) (loadLE64 bs (bs.length - 56))
    (loadLE64 bs (bs.length - 48)) (loadLE64 bs (bs.length - 40)) (loadLE64 bs (bs.length - 32))
    (loadLE64 bs (bs.length - 24)) (loadLE64 bs (bs.length - 16)) (loadLE64 bs (bs.length - 8))

/-! ## 3. Top-Level `BufReaches` & Canonical `AbiCallOk` Export -/

private theorem murmurCityHash64_bufReaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (thisPtr ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hLenLt : bs.length < 2 ^ 64) :
    BufReaches murmurFn symAddr ab tls (murmurStop ptr dq bs)
      0 [.int .w64 thisPtr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 bs.length)] []
      [.init ptr dq bs] := by
  buf_enter; buf_pure; buf_branch
  · rename_i hGt32
    rw [bv64_ult_ofNat_left (k := 32) (by omega) hLenLt] at hGt32
    have h32 : 32 < bs.length := of_decide_eq_true hGt32
    buf_enter; buf_pure; buf_branch
    · rename_i hGt64
      rw [bv64_ult_ofNat_left (k := 64) (by omega) hLenLt] at hGt64
      exact murmur_blk_lenGt64 symAddr ab tls ptr dq bs (of_decide_eq_true hGt64) hLenLt
    · rename_i hLe64
      rw [bv64_ult_ofNat_left (k := 64) (by omega) hLenLt] at hLe64
      have h64 : bs.length ≤ 64 := by
        by_cases h : bs.length ≤ 64
        · exact h
        · exact absurd (decide_eq_true (by omega)) hLe64
      exact murmur_blk_len33to64 symAddr ab tls ptr dq bs h32 h64
  · rename_i hLe32
    rw [bv64_ult_ofNat_left (k := 32) (by omega) hLenLt] at hLe32
    have h32 : bs.length ≤ 32 := by
      by_cases h : bs.length ≤ 32
      · exact h
      · exact absurd (decide_eq_true (by omega)) hLe32
    buf_enter; buf_pure; buf_branch
    · rename_i hGt16
      rw [bv64_ult_ofNat_left (k := 16) (by omega) hLenLt] at hGt16
      exact murmur_blk_len17to32 symAddr ab tls ptr dq bs (of_decide_eq_true hGt16) h32
    · rename_i hLe16
      rw [bv64_ult_ofNat_left (k := 16) (by omega) hLenLt] at hLe16
      have h16 : bs.length ≤ 16 := by
        by_cases h : bs.length ≤ 16
        · exact h
        · exact absurd (decide_eq_true (by omega)) hLe16
      buf_enter; buf_pure; buf_branch
      · rename_i hLt9
        rw [bv64_ult_ofNat_left (k := bs.length) hLenLt (by omega)] at hLt9
        have h9 : bs.length < 9 := of_decide_eq_true hLt9
        buf_enter; buf_pure; buf_branch
        · rename_i hLt4
          rw [bv64_ult_ofNat_left (k := bs.length) hLenLt (by omega)] at hLt4
          have h4 : bs.length < 4 := of_decide_eq_true hLt4
          buf_enter; buf_pure; buf_branch
          · rename_i hEq0
            rw [bv64_eq_zero_ofNat hLenLt] at hEq0
            exact murmur_blk_len0 symAddr ab tls ptr dq bs (of_decide_eq_true hEq0)
          · rename_i hNe0
            rw [bv64_eq_zero_ofNat hLenLt] at hNe0
            have hPos : 0 < bs.length := by
              by_cases h : 0 < bs.length
              · exact h
              · exact absurd (decide_eq_true (by omega)) hNe0
            exact murmur_blk_len1to3 symAddr ab tls ptr dq bs hPos h4
        · rename_i hGe4
          rw [bv64_ult_ofNat_left (k := bs.length) hLenLt (by omega)] at hGe4
          have h4 : 4 ≤ bs.length := by
            by_cases h : 4 ≤ bs.length
            · exact h
            · exact absurd (decide_eq_true (by omega)) hGe4
          exact murmur_blk_len4to8 symAddr ab tls ptr dq bs h4 (by omega)
      · rename_i hGe9
        rw [bv64_ult_ofNat_left (k := bs.length) hLenLt (by omega)] at hGe9
        have h9 : 8 < bs.length := by
          by_cases h : 8 < bs.length
          · exact h
          · exact absurd (decide_eq_true (by omega)) hGe9
        exact murmur_blk_len9to16 symAddr ab tls ptr dq bs h9 h16

private theorem ptsTo_length_lt_u64 (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    ptsTo ptr dq bs ⊢ ⌜bs.length < 2 ^ 64⌝ := by
  cases bs with
  | nil => exact Entails.trans (affine_elim _) (pure_intro (by decide))
  | cons b tl =>
    refine Entails.trans (ptsTo_va_bound (by simp : b :: tl ≠ [])) (pure_elim fun hva => pure_intro ?_)
    have hlim : USER_VA_LIMIT ≤ 2 ^ 48 := by decide
    omega

public section

/-- Canonical-atom ProofLib V5 Tier 1 `AbiCallOk` theorem for
    `std::__1::__murmur2_or_cityhash<size_t, 64>::operator()(const void*, size_t) const`. -/
theorem murmurCityHash64_canon_abiCallOk
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (thisPtr ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hCode : ctx ⊢ CodeAtomLoaded murmurCityHash64CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded murmurCityHash64CanonAtom pl) :
    AbiCallOk onExit (pl.atomAddr murmurCityHash64CanonAtom.id) ctx
      { stackNeed := 0
        pre := fun rb =>
          ⌜rb.x0 = thisPtr ∧ rb.x1 = ptr ∧ rb.x2 = BitVec.ofNat 64 bs.length⌝ ∗
          ptsTo ptr dq bs
        post := fun _ rb' =>
          ⌜rb'.x0 = cityHash64 bs⌝ ∗
          ptsTo ptr dq bs } .sysv := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64)
  have hLower := murmurCityHash64_lowerSound onExit pl ctx envCtx hCode hVen
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr_cc
    (checkMem2Reg_empty murmurCityHash64_l2) rfl (by dsimp only []; decide) hLower
    (fun xs => match xs with
      | [a0, a1, a2] => ⌜a0 = thisPtr ∧ a1 = ptr ∧ a2 = BitVec.ofNat 64 bs.length⌝ ∗ ptsTo ptr dq bs
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => ⌜r0 = cityHash64 bs⌝ ∗ ptsTo ptr dq bs
      | _ => ⌜False⌝)
    (fun rb => Entails.refl _)
    (fun _ _ => Entails.refl _)
    (fun xs ab hLen => ?_)
  match xs with
  | [a0, a1, a2] =>
    refine pure_sepConj_elim_left fun ⟨h0, h1, h2⟩ => ?_
    subst a0; subst a1; subst a2
    by_cases hLt : bs.length < 2 ^ 64
    · refine bufWitness_intro (m₀ := [.init ptr dq bs]) (m₁ := [.init ptr dq bs])
        (F := emp) (rets := [.int .w64 (cityHash64 bs)])
        (murmurCityHash64_bufReaches envCtx.symAddr ab 0#64 thisPtr ptr dq bs hLt)
        (by simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
        (by
          simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]
          refine pure_sepConj_intro_left rfl ?_
          sep_perm)
    · exact Entails.trans (ptsTo_length_lt_u64 ptr dq bs) (pure_elim fun h => absurd h hLt)

end

end VerifiedLibraries.Libcxx.Hash
