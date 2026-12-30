/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortDefs
public import VerifiedLibraries.RustStd.Generated.Sort.DriftQuicksortU64Decomp
import VerifiedLibraries.RustStd.Proofs.Sort.DriftQuicksortU64Small
import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortV5Helpers
import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortV5Helpers

/-!
# Pivot Selection & Stable Partition Proofs for Rust 1.98.1 `stable::quicksort::<u64>`

Proves the pivot selection, normal (`< piv`) stable partition, equal-ancestor (`≤ piv`) stable
partition, and scratch reverse-copy loops (`B8..B45`) of `driftQuicksortU64_l2`:
- `part_b9_inline_median3`: call-free inline 3-element median (`B9 → B11`) for `33 ≤ len ≤ 63`.
- `part_b14_partition_lt` / `part_b24_revcopy`: call-free 2-pass stable `< piv` partition
  (`B14..B22 → B23`) and reverse copy (`B24..B25 → B26`).
- `part_b31_partition_le` / `part_b41_revcopy`: call-free 2-pass stable `≤ piv` partition
  (`B31..B39 → B40`) and reverse copy (`B41..B42 → B43`).
- Public Tier-0 drivers: `driftQuicksortU64_eq_anc_part_wp` (`B30`),
  `driftQuicksortU64_normal_part_wp` (`B13`), and `driftQuicksortU64_partition_step_wp` (`B8`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open Arm64 AtomSep AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure.Driftsort
open VerifiedLibraries.RustStd.Generated.Sort.DriftQuicksortU64Decomp

/-! ## 1. Pure `BitVec 64` & `SortPartBuf` Helpers -/

private theorem bufReaches_bind {pfn : PromotedFn} {symAddr : SymId → BitVec 64}
    {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop₁ Stop₂ : StepOutcome → BufMem → Prop} {b : BlockId} {vs : List Val}
    {rs : RegEnv} {m : BufMem}
    (h1 : BufReaches pfn symAddr ab tls Stop₁ b vs rs m)
    (hRet : ∀ vals nrs m₁, Stop₁ (.ret vals nrs) m₁ → Stop₂ (.ret vals nrs) m₁)
    (hJump : ∀ nb nvs nrs m₁, Stop₁ (.jump nb nvs nrs) m₁ →
      BufReaches pfn symAddr ab tls Stop₂ nb nvs nrs m₁) :
    BufReaches pfn symAddr ab tls Stop₂ b vs rs m := by
  induction h1 with
  | done b₁ vs₁ rs₁ m₁ hS => exact hJump b₁ vs₁ rs₁ m₁ hS
  | stepMid b₁ vs₁ rs₁ m₁ Mid hStep hR _ ih =>
      exact BufReaches.stepMid b₁ vs₁ rs₁ m₁ Mid hStep
        (fun vals nrs m₂ hM => hRet vals nrs m₂ (hR vals nrs m₂ hM)) ih

private theorem bv64_add_ofNat_mul8_step (base : BitVec 64) (i k : Nat) :
    (base + BitVec.ofNat 64 (8 * i)) + BitVec.ofNat 64 (8 * k) =
      base + BitVec.ofNat 64 (8 * (i + k)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

private theorem bv64_sub_mul8_step (base : BitVec 64) (n k : Nat) (hk : k ≤ n) :
    (base + BitVec.ofNat 64 (8 * n)) - BitVec.ofNat 64 (8 * k) =
      base + BitVec.ofNat 64 (8 * (n - k)) := by
  have h1 : 8 * n = 8 * (n - k) + 8 * k := by omega
  rw [h1, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_eq_add_neg, BitVec.add_assoc,
      ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.add_zero]

private theorem bv64_part_right_addr (scratchPtr : BitVec 64) (len left right k : Nat)
    (hk : 1 ≤ k) (hSum : left + right + k ≤ len) :
    (scratchPtr + BitVec.ofNat 64 (8 * (len - (left + right)))) - BitVec.ofNat 64 (8 * k) +
      BitVec.ofNat 64 (8 * left) =
      scratchPtr + BitVec.ofNat 64 (8 * (len - k - right)) := by
  rw [bv64_sub_mul8_step scratchPtr (len - (left + right)) k (by omega)]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 1; congr 1; omega

private theorem bv64_cinc_ofNat (c : Bool) (l : Nat) :
    (if c = true then BitVec.ofNat 64 l + 1#64 else BitVec.ofNat 64 l) =
      BitVec.ofNat 64 (if c then l + 1 else l) := by
  cases c <;> simp [BitVec.ofNat_add]

private theorem bv64_ofNat_sub_one (n : Nat) (hPos : 1 ≤ n) (hLt : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hLt, Nat.mod_eq_of_lt (show 1 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show n - 1 < 2 ^ 64 by omega)]
  omega

private theorem bv64_ult_addr_lt {base : BitVec 64} {i j : Nat}
    (hNoWrap : base.toNat + 8 * max i j < 2 ^ 64) :
    (base + BitVec.ofNat 64 (8 * i)).ult (base + BitVec.ofNat 64 (8 * j)) = decide (i < j) := by
  have hi : base.toNat + 8 * i < 2 ^ 64 := by omega
  have hj : base.toNat + 8 * j < 2 ^ 64 := by omega
  have h1 : (base + BitVec.ofNat 64 (8 * i)).toNat = base.toNat + 8 * i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega), Nat.mod_eq_of_lt hi]
  have h2 : (base + BitVec.ofNat 64 (8 * j)).toNat = base.toNat + 8 * j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 8 * j < 2 ^ 64 by omega), Nat.mod_eq_of_lt hj]
  simp only [BitVec.ult, h1, h2]
  by_cases h : i < j <;> simp [h] <;> omega

private theorem bv64_uge_addr_ge {base : BitVec 64} {i j : Nat}
    (hNoWrap : base.toNat + 8 * max i j < 2 ^ 64) :
    (base + BitVec.ofNat 64 (8 * j)).ule (base + BitVec.ofNat 64 (8 * i)) = decide (j ≤ i) := by
  have hi : base.toNat + 8 * i < 2 ^ 64 := by omega
  have hj : base.toNat + 8 * j < 2 ^ 64 := by omega
  have h1 : (base + BitVec.ofNat 64 (8 * i)).toNat = base.toNat + 8 * i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega), Nat.mod_eq_of_lt hi]
  have h2 : (base + BitVec.ofNat 64 (8 * j)).toNat = base.toNat + 8 * j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 8 * j < 2 ^ 64 by omega), Nat.mod_eq_of_lt hj]
  simp only [BitVec.ule, h1, h2]
  by_cases h : j ≤ i <;> simp [h] <;> omega

private theorem bufCell_write_part_step_k
    (scratchPtr : BitVec 64) (sc : List (BitVec 64))
    (len baseSum left right k : Nat) (goLeft : Bool) (v : BitVec 64)
    (hScLen : sc.length = len) (hk : 1 ≤ k)
    (hRel : left + right + 1 = baseSum + k) (hSum : left + right < len)
    (hBound : 8 * len ≤ 2 ^ 64) :
    (BufCell.init scratchPtr .full (u64ListBytes sc)).write
      ((if goLeft = true then scratchPtr
        else (scratchPtr + BitVec.ofNat 64 (8 * (len - baseSum))) - BitVec.ofNat 64 (8 * k)) +
        (BitVec.ofNat 64 left <<< 3)) .w64 (.int .w64 v) =
      some [.init scratchPtr .full (u64ListBytes
        (sc.set (if goLeft then left else len - 1 - right) v))] := by
  have hShl : BitVec.ofNat 64 left <<< 3 = BitVec.ofNat 64 (8 * left) := bv64_ofNat_shl3 (by omega)
  cases goLeft
  · simp only [Bool.false_eq_true, ↓reduceIte, hShl]
    refine bufCell_write_u64List_addr scratchPtr _ sc (i := len - 1 - right) v ?_ (by omega) (by omega)
    rw [bv64_sub_mul8_step scratchPtr (len - baseSum) k (by omega)]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 1; congr 1; omega
  · simp only [↓reduceIte, hShl]
    exact bufCell_write_u64List_addr scratchPtr _ sc (i := left) v rfl (by omega) (by omega)

private theorem sortPartBuf_get_right {α : Type} {scBuf leftWs rightWs : List α} {len j : Nat}
    (h : SortPartBuf scBuf len leftWs rightWs) (hj : j < rightWs.length) :
    scBuf[len - 1 - j]'(by rcases h with ⟨h1, h2, _, _⟩; omega) = rightWs[j] := by
  rcases h with ⟨hSc, hSum, _, hDrop⟩
  have hIdx : rightWs.length - 1 - j < rightWs.reverse.length := by simp; omega
  have hEq : ((scBuf.drop (len - rightWs.length)).take rightWs.length)[rightWs.length - 1 - j]'(by
      rw [hDrop]; exact hIdx) = rightWs.reverse[rightWs.length - 1 - j]'hIdx := by
    congr 1
  rw [List.getElem_take, List.getElem_drop, List.getElem_reverse] at hEq
  have h1 : len - rightWs.length + (rightWs.length - 1 - j) = len - 1 - j := by omega
  have h2 : rightWs.length - 1 - (rightWs.length - 1 - j) = j := by omega
  simpa [h1, h2] using hEq

private theorem bv64_sub3_csel (n : Nat) (hn : n < 2 ^ 64) :
    (if (BitVec.ofNat 64 n).ult 3#64 = true then 0#64 else BitVec.ofNat 64 n - 3#64) =
      BitVec.ofNat 64 (n - 3) := by
  by_cases h : n < 3
  · have hU : (BitVec.ofNat 64 n).ult 3#64 = true := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; exact decide_eq_true h
    have hSub : n - 3 = 0 := by omega
    simp [hU, hSub]
  · have hU : (BitVec.ofNat 64 n).ult 3#64 = false := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; exact decide_eq_false h
    simp only [hU, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (show 3 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show n - 3 < 2 ^ 64 by omega)]
    omega

/-! ## 2. Inline Median-of-3 (`B9 → B11`) for `33 ≤ len ≤ 63` -/

private theorem part_b9_inline_median3
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ptr scratchPtr : BitVec 64) (xs : List (BitVec 64))
    (limit anc fp : BitVec 64)
    (hLenLo : 33 ≤ xs.length) (hLenHi : xs.length < 64) :
    let step := xs.length / 8
    BufReaches (promoteFn driftQuicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls
      (fun out m' =>
        ∃ pivIdx : Nat, pivIdx < xs.length ∧
          out = .jump 11
            [.int .w64 (ptr + BitVec.ofNat 64 (8 * pivIdx)),
             .int .w64 scratchPtr,
             .int .w64 ptr,
             .int .w64 (scratchPtr - 8#64),
             .int .w64 limit,
             .int .w64 (BitVec.ofNat 64 xs.length),
             .int .w64 anc,
             .int .w64 fp] [] ∧
          m' = [.init ptr .full (u64ListBytes xs)])
      9
      [.int .w64 (ptr + BitVec.ofNat 64 (8 * (4 * step))),
       .int .w64 (ptr + BitVec.ofNat 64 (8 * (7 * step))),
       .int .w64 scratchPtr,
       .int .w64 ptr,
       .int .w64 (scratchPtr - 8#64),
       .int .w64 limit,
       .int .w64 (BitVec.ofNat 64 xs.length),
       .int .w64 anc,
       .int .w64 fp]
      []
      [.init ptr .full (u64ListBytes xs)] := by
  intro step
  have hStepDef : step = xs.length / 8 := rfl
  have hBound : 8 * xs.length ≤ 2 ^ 64 := by omega
  buf_enter
  buf_load 0
  · exact bufCell_read_u64List_addr ptr _ .full xs (i := 0) (by simp) (by omega) hBound
  buf_load 0
  · exact bufCell_read_u64List_addr ptr _ .full xs (i := 4 * step) rfl (by omega) hBound
  buf_load 0
  · exact bufCell_read_u64List_addr ptr _ .full xs (i := 7 * step) rfl (by omega) hBound
  buf_pure 8
  buf_pure 8
  buf_pure 8
  buf_br
  apply BufReaches.done
  have h00 : ((0#32 ^^^ 0#32) != 0#32) = false := by decide
  have h01 : ((0#32 ^^^ 1#32) != 0#32) = true := by decide
  have h10 : ((1#32 ^^^ 0#32) != 0#32) = true := by decide
  have h11 : ((1#32 ^^^ 1#32) != 0#32) = false := by decide
  by_cases h1 : xs[4 * step].ule xs[0] = true <;>
  by_cases h2 : xs[7 * step].ule xs[0] = true <;>
  by_cases h3 : xs[7 * step].ule xs[4 * step] = true <;>
  simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, h00, h01, h10, h11]
  · exact ⟨4 * step, by omega, rfl, trivial⟩
  · exact ⟨7 * step, by omega, rfl, trivial⟩
  · exact ⟨0, by omega, by simp, trivial⟩
  · exact ⟨0, by omega, by simp, trivial⟩
  · exact ⟨0, by omega, by simp, trivial⟩
  · exact ⟨0, by omega, by simp, trivial⟩
  · exact ⟨7 * step, by omega, rfl, trivial⟩
  · exact ⟨4 * step, by omega, rfl, trivial⟩

/-! ## 3. Normal Partition (`< piv` Left, `≥ piv` Right): `B14..B22 → B23` -/

private theorem part_b17_unroll4_lt
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ptr scratchPtr : BitVec 64) (xs : List (BitVec 64))
    (pivIdx stopIdx : Nat) (limitDec anc fp : BitVec 64)
    (hStopLe : stopIdx ≤ xs.length) (hPivLt : pivIdx < xs.length)
    (hPtrNoWrap : ptr.toNat + 8 * xs.length < 2 ^ 64)
    (hBound : 8 * xs.length ≤ 2 ^ 64)
    (i0 : Nat) (hi0 : i0 < stopIdx - 3)
    (sc0 : List (BitVec 64)) (leftWs0 rightWs0 : List (BitVec 64))
    (hSc0Len : sc0.length = xs.length)
    (hSum0 : leftWs0.length + rightWs0.length = i0)
    (hPart0 : SortPartBuf sc0 xs.length leftWs0 rightWs0)
    (hLeftEq0 : leftWs0 = sortFilterLt BitVec.toNat xs[pivIdx].toNat (xs.take i0))
    (hRightEq0 : rightWs0 = sortFilterGe BitVec.toNat xs[pivIdx].toNat (xs.take i0)) :
    let len := xs.length
    let piv := xs[pivIdx]
    let end4 := stopIdx - 3
    BufReaches (promoteFn driftQuicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls
      (fun out m' =>
        ∃ (i' : Nat) (sc' leftWs' rightWs' : List (BitVec 64)),
          end4 ≤ i' ∧ i' ≤ stopIdx ∧
          sc'.length = len ∧
          leftWs'.length + rightWs'.length = i' ∧
          SortPartBuf sc' len leftWs' rightWs' ∧
          leftWs' = sortFilterLt BitVec.toNat piv.toNat (xs.take i') ∧
          rightWs' = sortFilterGe BitVec.toNat piv.toNat (xs.take i') ∧
          out = .jump 18
            [.int .w64 (ptr + BitVec.ofNat 64 (8 * i')),
             .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * (len - i'))),
             .int .w64 (BitVec.ofNat 64 stopIdx),
             .int .w64 scratchPtr,
             .int .w64 ptr,
             .int .w64 (BitVec.ofNat 64 leftWs'.length),
             .int .w64 (scratchPtr - 8#64),
             .int .w64 (BitVec.ofNat 64 pivIdx),
             .int .w64 limitDec,
             .int .w64 (BitVec.ofNat 64 len),
             .int .w64 anc,
             .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * len)),
             .int .w64 (BitVec.ofNat 64 (8 * pivIdx)),
             .int .w64 fp] [] ∧
          m' = [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc')])
      17
      [.int .w64 (ptr + BitVec.ofNat 64 (8 * i0)),
       .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * (len - i0))),
       .int .w64 (BitVec.ofNat 64 stopIdx),
       .int .w64 (ptr + BitVec.ofNat 64 (8 * end4)),
       .int .w64 piv,
       .int .w64 scratchPtr,
       .int .w64 ptr,
       .int .w64 (BitVec.ofNat 64 leftWs0.length),
       .int .w64 (scratchPtr - 8#64),
       .int .w64 (BitVec.ofNat 64 pivIdx),
       .int .w64 limitDec,
       .int .w64 (BitVec.ofNat 64 len),
       .int .w64 anc,
       .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * len)),
       .int .w64 (BitVec.ofNat 64 (8 * pivIdx)),
       .int .w64 fp]
      []
      [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc0)] := by
  intro len piv end4
  have hLenDef : len = xs.length := rfl
  have hPivDef : piv = xs[pivIdx] := rfl
  have hEnd4Def : end4 = stopIdx - 3 := rfl
  refine BufReaches.loop_nat 17
    (fun rem args rs m =>
      rs = [] ∧
      ∃ (i : Nat) (sc leftWs rightWs : List (BitVec 64)),
        rem = end4 - i ∧ i < end4 ∧
        sc.length = len ∧
        leftWs.length + rightWs.length = i ∧
        SortPartBuf sc len leftWs rightWs ∧
        leftWs = sortFilterLt BitVec.toNat piv.toNat (xs.take i) ∧
        rightWs = sortFilterGe BitVec.toNat piv.toNat (xs.take i) ∧
        args =
          [.int .w64 (ptr + BitVec.ofNat 64 (8 * i)),
           .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * (len - i))),
           .int .w64 (BitVec.ofNat 64 stopIdx),
           .int .w64 (ptr + BitVec.ofNat 64 (8 * end4)),
           .int .w64 piv,
           .int .w64 scratchPtr,
           .int .w64 ptr,
           .int .w64 (BitVec.ofNat 64 leftWs.length),
           .int .w64 (scratchPtr - 8#64),
           .int .w64 (BitVec.ofNat 64 pivIdx),
           .int .w64 limitDec,
           .int .w64 (BitVec.ofNat 64 len),
           .int .w64 anc,
           .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * len)),
           .int .w64 (BitVec.ofNat 64 (8 * pivIdx)),
           .int .w64 fp] ∧
        m = [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc)])
    _ ?_ (end4 - i0) _ _ _ ⟨rfl, i0, sc0, leftWs0, rightWs0, rfl, hi0, hSc0Len, hSum0, hPart0, hLeftEq0, hRightEq0, rfl, rfl⟩
  rintro rem _ _ _ ih ⟨rfl, i, sc, leftWs, rightWs, hRem, hiLt, hScLen, hSum, hPart, hLeftEq, hRightEq, rfl, rfl⟩
  let v0 := xs[i]'(by omega)
  let v1 := xs[i + 1]'(by omega)
  let v2 := xs[i + 2]'(by omega)
  let v3 := xs[i + 3]'(by omega)
  let c0 : Bool := decide (v0.toNat < piv.toNat)
  let c1 : Bool := decide (v1.toNat < piv.toNat)
  let c2 : Bool := decide (v2.toNat < piv.toNat)
  let c3 : Bool := decide (v3.toNat < piv.toNat)
  let sc1 := sc.set (if c0 then leftWs.length else len - 1 - rightWs.length) v0
  let l1 := if c0 then leftWs ++ [v0] else leftWs
  let r1 := if c0 then rightWs else rightWs ++ [v0]
  let sc2 := sc1.set (if c1 then l1.length else len - 1 - r1.length) v1
  let l2 := if c1 then l1 ++ [v1] else l1
  let r2 := if c1 then r1 else r1 ++ [v1]
  let sc3 := sc2.set (if c2 then l2.length else len - 1 - r2.length) v2
  let l3 := if c2 then l2 ++ [v2] else l2
  let r3 := if c2 then r2 else r2 ++ [v2]
  let sc4 := sc3.set (if c3 then l3.length else len - 1 - r3.length) v3
  let l4 := if c3 then l3 ++ [v3] else l3
  let r4 := if c3 then r3 else r3 ++ [v3]
  have hP1 : SortPartBuf sc1 len l1 r1 := SortPartBuf.step hPart (by omega) c0 v0
  have hP2 : SortPartBuf sc2 len l2 r2 := SortPartBuf.step hP1 (by dsimp only [l1, r1]; cases c0 <;> simp <;> omega) c1 v1
  have hP3 : SortPartBuf sc3 len l3 r3 := SortPartBuf.step hP2
    (by dsimp only [l2, r2, l1, r1]; cases c0 <;> cases c1 <;> simp <;> omega) c2 v2
  have hP4 : SortPartBuf sc4 len l4 r4 := SortPartBuf.step hP3
    (by dsimp only [l3, r3, l2, r2, l1, r1]; cases c0 <;> cases c1 <;> cases c2 <;> simp <;> omega) c3 v3
  have hL1Len : l1.length = if c0 then leftWs.length + 1 else leftWs.length := by
    dsimp only [l1]; cases c0 <;> simp
  have hR1Len : r1.length = if c0 then rightWs.length else rightWs.length + 1 := by
    dsimp only [r1]; cases c0 <;> simp
  have hL2Len : l2.length = if c1 then l1.length + 1 else l1.length := by
    dsimp only [l2]; cases c1 <;> simp
  have hR2Len : r2.length = if c1 then r1.length else r1.length + 1 := by
    dsimp only [r2]; cases c1 <;> simp
  have hL3Len : l3.length = if c2 then l2.length + 1 else l2.length := by
    dsimp only [l3]; cases c2 <;> simp
  have hR3Len : r3.length = if c2 then r2.length else r2.length + 1 := by
    dsimp only [r3]; cases c2 <;> simp
  have hL4Len : l4.length = if c3 then l3.length + 1 else l3.length := by
    dsimp only [l4]; cases c3 <;> simp
  have hR4Len : r4.length = if c3 then r3.length else r3.length + 1 := by
    dsimp only [r4]; cases c3 <;> simp
  have hSum4 : l4.length + r4.length = i + 4 := by
    rw [hL4Len, hR4Len, hL3Len, hR3Len, hL2Len, hR2Len, hL1Len, hR1Len]
    cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> simp <;> omega
  have hUlt : ∀ x : BitVec 64, x.ult piv = decide (x.toNat < piv.toNat) := fun x => by simp [BitVec.ult]
  have hCincRev : ∀ (x : BitVec 64) (l : Nat),
      (if piv.ule x = true then BitVec.ofNat 64 l else BitVec.ofNat 64 l + 1#64) =
        BitVec.ofNat 64 (if decide (x.toNat < piv.toNat) then l + 1 else l) := fun x l => by
    simp only [BitVec.ule]
    by_cases h : x.toNat < piv.toNat
    · have h' : ¬ piv.toNat ≤ x.toNat := by omega
      simp [h, h', BitVec.ofNat_add]
    · have h' : piv.toNat ≤ x.toNat := by omega
      simp [h, h']
  buf_enter
  buf_load 0
  · exact bufCell_read_u64List_addr ptr _ .full xs (i := i) rfl (by omega) hBound
  buf_pure 2
  buf_load 0
  · exact bufCell_read_u64List_addr ptr _ .full xs (i := i + 1) (bv64_add_ofNat_mul8_step ptr i 1) (by omega) hBound
  buf_pure 8
  buf_pure 8
  buf_pure 5
  buf_store 1
  · have hW := bufCell_write_part_step_k scratchPtr sc len i leftWs.length rightWs.length 1 c0 v0
      hScLen (by omega) (by omega) (by omega) hBound
    simpa only [c0, v0, hUlt] using hW
  buf_pure 2
  buf_load 0
  · exact bufCell_read_u64List_addr ptr _ .full xs (i := i + 2) (bv64_add_ofNat_mul8_step ptr i 2) (by omega) hBound
  buf_pure 2
  buf_load 0
  · exact bufCell_read_u64List_addr ptr _ .full xs (i := i + 3)
      (bv64_add_ofNat_mul8_step ptr i 3) (by omega) hBound
  buf_pure 8
  buf_pure 3
  buf_store 1
  · have hW := bufCell_write_part_step_k scratchPtr sc1 len i l1.length r1.length 2 c1 v1
      (by simp [sc1, hScLen]) (by omega) (by rw [hL1Len, hR1Len]; cases c0 <;> simp <;> omega)
      (by rw [hL1Len, hR1Len]; cases c0 <;> simp <;> omega) hBound
    simpa only [sc1, c1, c0, v0, v1, hL1Len, hUlt, hCincRev] using hW
  buf_pure 8
  buf_store 1
  · have hW := bufCell_write_part_step_k scratchPtr sc2 len i l2.length r2.length 3 c2 v2
      (by simp [sc2, sc1, hScLen]) (by omega)
      (by rw [hL2Len, hR2Len, hL1Len, hR1Len]; cases c0 <;> cases c1 <;> simp <;> omega)
      (by rw [hL2Len, hR2Len, hL1Len, hR1Len]; cases c0 <;> cases c1 <;> simp <;> omega) hBound
    simpa only [sc2, sc1, c2, c1, c0, v0, v1, v2, hL2Len, hL1Len, hUlt, hCincRev] using hW
  buf_pure 8
  buf_pure 5
  buf_store 1
  · have hW := bufCell_write_part_step_k scratchPtr sc3 len i l3.length r3.length 4 c3 v3
      (by simp [sc3, sc2, sc1, hScLen]) (by omega)
      (by rw [hL3Len, hR3Len, hL2Len, hR2Len, hL1Len, hR1Len]; cases c0 <;> cases c1 <;> cases c2 <;> simp <;> omega)
      (by rw [hL3Len, hR3Len, hL2Len, hR2Len, hL1Len, hR1Len]; cases c0 <;> cases c1 <;> cases c2 <;> simp <;> omega) hBound
    simpa only [sc3, sc2, sc1, c3, c2, c1, c0, v0, v1, v2, v3, hL3Len, hL2Len, hL1Len, hUlt, hCincRev] using hW
  buf_pure 1
  have hSc4Eq :
      ((((sc.set (if decide (xs[i].toNat < piv.toNat) = true then leftWs.length else len - 1 - rightWs.length) xs[i]).set
          (if decide (xs[i + 1].toNat < piv.toNat) = true then
            if decide (xs[i].toNat < piv.toNat) = true then leftWs.length + 1 else leftWs.length
          else len - 1 - r1.length) xs[i + 1]).set
        (if decide (xs[i + 2].toNat < piv.toNat) = true then
          if decide (xs[i + 1].toNat < piv.toNat) = true then
            (if decide (xs[i].toNat < piv.toNat) = true then leftWs.length + 1 else leftWs.length) + 1
          else if decide (xs[i].toNat < piv.toNat) = true then leftWs.length + 1 else leftWs.length
        else len - 1 - r2.length) xs[i + 2]).set
      (if decide (xs[i + 3].toNat < piv.toNat) = true then
        if decide (xs[i + 2].toNat < piv.toNat) = true then
          (if decide (xs[i + 1].toNat < piv.toNat) = true then
            (if decide (xs[i].toNat < piv.toNat) = true then leftWs.length + 1 else leftWs.length) + 1
          else if decide (xs[i].toNat < piv.toNat) = true then leftWs.length + 1 else leftWs.length) + 1
        else if decide (xs[i + 1].toNat < piv.toNat) = true then
          (if decide (xs[i].toNat < piv.toNat) = true then leftWs.length + 1 else leftWs.length) + 1
        else if decide (xs[i].toNat < piv.toNat) = true then leftWs.length + 1 else leftWs.length
      else len - 1 - r3.length) xs[i + 3]) = sc4 := by
    simp only [sc4, sc3, sc2, sc1, hL3Len, hL2Len, hL1Len, c0, c1, c2, c3, v0, v1, v2, v3]
  have hCur4 : (ptr + BitVec.ofNat 64 (8 * i)) + 32#64 = ptr + BitVec.ofNat 64 (8 * (i + 4)) :=
    bv64_add_ofNat_mul8_step ptr i 4
  have hRBase4 : (scratchPtr + BitVec.ofNat 64 (8 * (len - i))) - 32#64 =
      scratchPtr + BitVec.ofNat 64 (8 * (len - (i + 4))) := by
    have h := bv64_sub_mul8_step scratchPtr (len - i) 4 (by omega)
    simpa [Nat.sub_sub] using h
  have hL4Bv :
      (if piv.ule v3 = true then
        if piv.ule v2 = true then
          if piv.ule v1 = true then
            if piv.ule v0 = true then BitVec.ofNat 64 leftWs.length else BitVec.ofNat 64 leftWs.length + 1#64
          else (if piv.ule v0 = true then BitVec.ofNat 64 leftWs.length else BitVec.ofNat 64 leftWs.length + 1#64) + 1#64
        else (if piv.ule v1 = true then
            if piv.ule v0 = true then BitVec.ofNat 64 leftWs.length else BitVec.ofNat 64 leftWs.length + 1#64
          else (if piv.ule v0 = true then BitVec.ofNat 64 leftWs.length else BitVec.ofNat 64 leftWs.length + 1#64) + 1#64) + 1#64
      else (if piv.ule v2 = true then
          if piv.ule v1 = true then
            if piv.ule v0 = true then BitVec.ofNat 64 leftWs.length else BitVec.ofNat 64 leftWs.length + 1#64
          else (if piv.ule v0 = true then BitVec.ofNat 64 leftWs.length else BitVec.ofNat 64 leftWs.length + 1#64) + 1#64
        else (if piv.ule v1 = true then
            if piv.ule v0 = true then BitVec.ofNat 64 leftWs.length else BitVec.ofNat 64 leftWs.length + 1#64
          else (if piv.ule v0 = true then BitVec.ofNat 64 leftWs.length else BitVec.ofNat 64 leftWs.length + 1#64) + 1#64) + 1#64) + 1#64) =
      BitVec.ofNat 64 l4.length := by
    simp only [hCincRev, hL4Len, hL3Len, hL2Len, hL1Len, c0, c1, c2, c3, v0, v1, v2, v3]
  have hL4Filt : l4 = sortFilterLt BitVec.toNat piv.toNat (xs.take (i + 4)) := by
    rw [sortFilterLt_take_succ (by omega), sortFilterLt_take_succ (by omega),
        sortFilterLt_take_succ (by omega), sortFilterLt_take_succ (by omega)]
    simp only [l4, l3, l2, l1, hLeftEq, c0, c1, c2, c3, v0, v1, v2, v3]
  have hR4Filt : r4 = sortFilterGe BitVec.toNat piv.toNat (xs.take (i + 4)) := by
    rw [sortFilterGe_take_succ (by omega), sortFilterGe_take_succ (by omega),
        sortFilterGe_take_succ (by omega), sortFilterGe_take_succ (by omega)]
    simp only [r4, r3, r2, r1, hRightEq, c0, c1, c2, c3, v0, v1, v2, v3]
  buf_branch
  · rename_i hCond
    rw [hCur4, bv64_ult_addr_lt (by omega)] at hCond
    have hi4Lt : i + 4 < end4 := of_decide_eq_true hCond
    refine ih (end4 - (i + 4)) (by omega) _ _ _ ⟨rfl, i + 4, sc4, l4, r4, rfl, hi4Lt,
      by simp [sc4, sc3, sc2, sc1, hScLen], hSum4, hP4, hL4Filt, hR4Filt, ?_, ?_⟩
    · rw [hCur4, hRBase4, hL4Bv]
    · simp only [hSc4Eq]
  · rename_i hCond
    rw [hCur4, bv64_ult_addr_lt (by omega)] at hCond
    have hi4Ge : end4 ≤ i + 4 := by
      have := of_decide_eq_false (Bool.eq_false_iff.mpr hCond); omega
    apply BufReaches.done
    refine ⟨i + 4, sc4, l4, r4, hi4Ge, by omega, by simp [sc4, sc3, sc2, sc1, hScLen], hSum4,
      hP4, hL4Filt, hR4Filt, ?_, ?_⟩
    · rw [hCur4, hRBase4, hL4Bv]
    · simp only [hSc4Eq]

private theorem part_b20_scalar_lt
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ptr scratchPtr : BitVec 64) (xs : List (BitVec 64))
    (pivIdx stopIdx : Nat) (limitDec anc fp : BitVec 64)
    (hStopLe : stopIdx ≤ xs.length) (hPivLt : pivIdx < xs.length)
    (hPtrNoWrap : ptr.toNat + 8 * xs.length < 2 ^ 64)
    (hBound : 8 * xs.length ≤ 2 ^ 64)
    (i0 : Nat) (hi0 : i0 < stopIdx)
    (sc0 : List (BitVec 64)) (leftWs0 rightWs0 : List (BitVec 64))
    (hSc0Len : sc0.length = xs.length)
    (hSum0 : leftWs0.length + rightWs0.length = i0)
    (hPart0 : SortPartBuf sc0 xs.length leftWs0 rightWs0)
    (hLeftEq0 : leftWs0 = sortFilterLt BitVec.toNat xs[pivIdx].toNat (xs.take i0))
    (hRightEq0 : rightWs0 = sortFilterGe BitVec.toNat xs[pivIdx].toNat (xs.take i0)) :
    let len := xs.length
    let piv := xs[pivIdx]
    BufReaches (promoteFn driftQuicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls
      (fun out m' =>
        ∃ (sc' leftWs' rightWs' : List (BitVec 64)),
          sc'.length = len ∧
          leftWs'.length + rightWs'.length = stopIdx ∧
          SortPartBuf sc' len leftWs' rightWs' ∧
          leftWs' = sortFilterLt BitVec.toNat piv.toNat (xs.take stopIdx) ∧
          rightWs' = sortFilterGe BitVec.toNat piv.toNat (xs.take stopIdx) ∧
          out = .jump 21
            [.int .w64 (ptr + BitVec.ofNat 64 (8 * stopIdx)),
             .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * (len - stopIdx))),
             .int .w64 (BitVec.ofNat 64 stopIdx),
             .int .w64 scratchPtr,
             .int .w64 ptr,
             .int .w64 (BitVec.ofNat 64 leftWs'.length),
             .int .w64 (scratchPtr - 8#64),
             .int .w64 (BitVec.ofNat 64 pivIdx),
             .int .w64 limitDec,
             .int .w64 (BitVec.ofNat 64 len),
             .int .w64 anc,
             .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * len)),
             .int .w64 (BitVec.ofNat 64 (8 * pivIdx)),
             .int .w64 fp] [] ∧
          m' = [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc')])
      20
      [.int .w64 (ptr + BitVec.ofNat 64 (8 * i0)),
       .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * (len - i0))),
       .int .w64 (BitVec.ofNat 64 stopIdx),
       .int .w64 (ptr + BitVec.ofNat 64 (8 * stopIdx)),
       .int .w64 piv,
       .int .w64 scratchPtr,
       .int .w64 ptr,
       .int .w64 (BitVec.ofNat 64 leftWs0.length),
       .int .w64 (scratchPtr - 8#64),
       .int .w64 (BitVec.ofNat 64 pivIdx),
       .int .w64 limitDec,
       .int .w64 (BitVec.ofNat 64 len),
       .int .w64 anc,
       .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * len)),
       .int .w64 (BitVec.ofNat 64 (8 * pivIdx)),
       .int .w64 fp]
      []
      [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc0)] := by
  intro len piv
  have hLenDef : len = xs.length := rfl
  have hPivDef : piv = xs[pivIdx] := rfl
  refine BufReaches.loop_nat 20
    (fun rem args rs m =>
      rs = [] ∧
      ∃ (i : Nat) (sc leftWs rightWs : List (BitVec 64)),
        rem = stopIdx - i ∧ i < stopIdx ∧
        sc.length = len ∧
        leftWs.length + rightWs.length = i ∧
        SortPartBuf sc len leftWs rightWs ∧
        leftWs = sortFilterLt BitVec.toNat piv.toNat (xs.take i) ∧
        rightWs = sortFilterGe BitVec.toNat piv.toNat (xs.take i) ∧
        args =
          [.int .w64 (ptr + BitVec.ofNat 64 (8 * i)),
           .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * (len - i))),
           .int .w64 (BitVec.ofNat 64 stopIdx),
           .int .w64 (ptr + BitVec.ofNat 64 (8 * stopIdx)),
           .int .w64 piv,
           .int .w64 scratchPtr,
           .int .w64 ptr,
           .int .w64 (BitVec.ofNat 64 leftWs.length),
           .int .w64 (scratchPtr - 8#64),
           .int .w64 (BitVec.ofNat 64 pivIdx),
           .int .w64 limitDec,
           .int .w64 (BitVec.ofNat 64 len),
           .int .w64 anc,
           .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * len)),
           .int .w64 (BitVec.ofNat 64 (8 * pivIdx)),
           .int .w64 fp] ∧
        m = [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc)])
    _ ?_ (stopIdx - i0) _ _ _ ⟨rfl, i0, sc0, leftWs0, rightWs0, rfl, hi0, hSc0Len, hSum0, hPart0, hLeftEq0, hRightEq0, rfl, rfl⟩
  rintro rem _ _ _ ih ⟨rfl, i, sc, leftWs, rightWs, hRem, hiLt, hScLen, hSum, hPart, hLeftEq, hRightEq, rfl, rfl⟩
  let v := xs[i]'(by omega)
  let c : Bool := decide (v.toNat < piv.toNat)
  let sc1 := sc.set (if c then leftWs.length else len - 1 - rightWs.length) v
  let l1 := if c then leftWs ++ [v] else leftWs
  let r1 := if c then rightWs else rightWs ++ [v]
  have hP1 : SortPartBuf sc1 len l1 r1 := SortPartBuf.step hPart (by omega) c v
  have hL1Len : l1.length = if c then leftWs.length + 1 else leftWs.length := by
    dsimp only [l1]; cases c <;> simp
  have hR1Len : r1.length = if c then rightWs.length else rightWs.length + 1 := by
    dsimp only [r1]; cases c <;> simp
  have hSum1 : l1.length + r1.length = i + 1 := by
    rw [hL1Len, hR1Len]; cases c <;> simp <;> omega
  have hUlt : v.ult piv = c := by simp [c, BitVec.ult]
  buf_enter
  buf_pure 2
  buf_load 0
  · exact bufCell_read_u64List_addr ptr _ .full xs (i := i) rfl (by omega) hBound
  buf_pure 8
  buf_store 1
  · have hW := bufCell_write_part_step_k scratchPtr sc len i leftWs.length rightWs.length 1 c v
      hScLen (by omega) (by omega) (by omega) hBound
    simpa only [v, hUlt] using hW
  buf_pure 4
  have hCur1 : (ptr + BitVec.ofNat 64 (8 * i)) + 8#64 = ptr + BitVec.ofNat 64 (8 * (i + 1)) :=
    bv64_add_ofNat_mul8_step ptr i 1
  have hRBase1 : (scratchPtr + BitVec.ofNat 64 (8 * (len - i))) - 8#64 =
      scratchPtr + BitVec.ofNat 64 (8 * (len - (i + 1))) := by
    have h := bv64_sub_mul8_step scratchPtr (len - i) 1 (by omega)
    simpa [Nat.sub_sub] using h
  have hL1Bv : (if piv.ule v = true then BitVec.ofNat 64 leftWs.length else BitVec.ofNat 64 leftWs.length + 1#64) =
      BitVec.ofNat 64 l1.length := by
    rw [hL1Len]
    simp only [c, BitVec.ule]
    by_cases h : v.toNat < piv.toNat
    · have h' : ¬ piv.toNat ≤ v.toNat := by omega
      simp [h, h', BitVec.ofNat_add]
    · have h' : piv.toNat ≤ v.toNat := by omega
      simp [h, h']
  have hL1Filt : l1 = sortFilterLt BitVec.toNat piv.toNat (xs.take (i + 1)) := by
    rw [sortFilterLt_take_succ (by omega)]; simp only [l1, hLeftEq, c, v]
  have hR1Filt : r1 = sortFilterGe BitVec.toNat piv.toNat (xs.take (i + 1)) := by
    rw [sortFilterGe_take_succ (by omega)]; simp only [r1, hRightEq, c, v]
  buf_branch
  · rename_i hCond
    rw [hCur1, bv64_ult_addr_lt (by omega)] at hCond
    have hi1Lt : i + 1 < stopIdx := of_decide_eq_true hCond
    refine ih (stopIdx - (i + 1)) (by omega) _ _ _ ⟨rfl, i + 1, sc1, l1, r1, rfl, hi1Lt,
      by simp [sc1, hScLen], hSum1, hP1, hL1Filt, hR1Filt, ?_, rfl⟩
    rw [hCur1, hRBase1, hL1Bv]
  · rename_i hCond
    rw [hCur1, bv64_ult_addr_lt (by omega)] at hCond
    have hi1Eq : i + 1 = stopIdx := by
      have := of_decide_eq_false (Bool.eq_false_iff.mpr hCond); omega
    apply BufReaches.done
    subst hi1Eq
    refine ⟨sc1, l1, r1, by simp [sc1, hScLen], hSum1, hP1, hL1Filt, hR1Filt, ?_, rfl⟩
    rw [hCur1, hRBase1, hL1Bv]

/-- Single pass `B15 → B18 → B21` processing `xs[i0 .. stopIdx)` for the normal `< piv` partition. -/
private theorem part_b15_pass_lt
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ptr scratchPtr : BitVec 64) (xs : List (BitVec 64))
    (pivIdx stopIdx i0 : Nat) (limitDec anc fp : BitVec 64)
    (hLe : i0 ≤ stopIdx) (hStopLe : stopIdx ≤ xs.length) (hPivLt : pivIdx < xs.length)
    (hPtrNoWrap : ptr.toNat + 8 * xs.length < 2 ^ 64)
    (hBound : 8 * xs.length ≤ 2 ^ 64)
    (sc0 : List (BitVec 64)) (leftWs0 rightWs0 : List (BitVec 64))
    (hSc0Len : sc0.length = xs.length)
    (hSum0 : leftWs0.length + rightWs0.length = i0)
    (hPart0 : SortPartBuf sc0 xs.length leftWs0 rightWs0)
    (hLeftEq0 : leftWs0 = sortFilterLt BitVec.toNat xs[pivIdx].toNat (xs.take i0))
    (hRightEq0 : rightWs0 = sortFilterGe BitVec.toNat xs[pivIdx].toNat (xs.take i0)) :
    let len := xs.length
    let piv := xs[pivIdx]
    BufReaches (promoteFn driftQuicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls
      (fun out m' =>
        ∃ (sc' leftWs' rightWs' : List (BitVec 64)),
          sc'.length = len ∧
          leftWs'.length + rightWs'.length = stopIdx ∧
          SortPartBuf sc' len leftWs' rightWs' ∧
          leftWs' = sortFilterLt BitVec.toNat piv.toNat (xs.take stopIdx) ∧
          rightWs' = sortFilterGe BitVec.toNat piv.toNat (xs.take stopIdx) ∧
          out = .jump 21
            [.int .w64 (ptr + BitVec.ofNat 64 (8 * stopIdx)),
             .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * (len - stopIdx))),
             .int .w64 (BitVec.ofNat 64 stopIdx),
             .int .w64 scratchPtr,
             .int .w64 ptr,
             .int .w64 (BitVec.ofNat 64 leftWs'.length),
             .int .w64 (scratchPtr - 8#64),
             .int .w64 (BitVec.ofNat 64 pivIdx),
             .int .w64 limitDec,
             .int .w64 (BitVec.ofNat 64 len),
             .int .w64 anc,
             .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * len)),
             .int .w64 (BitVec.ofNat 64 (8 * pivIdx)),
             .int .w64 fp] [] ∧
          m' = [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc')])
      15
      [.int .w64 (ptr + BitVec.ofNat 64 (8 * i0)),
       .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * (len - i0))),
       .int .w64 (BitVec.ofNat 64 stopIdx),
       .int .w64 scratchPtr,
       .int .w64 ptr,
       .int .w64 (BitVec.ofNat 64 leftWs0.length),
       .int .w64 (scratchPtr - 8#64),
       .int .w64 (BitVec.ofNat 64 pivIdx),
       .int .w64 limitDec,
       .int .w64 (BitVec.ofNat 64 len),
       .int .w64 anc,
       .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * len)),
       .int .w64 (BitVec.ofNat 64 (8 * pivIdx)),
       .int .w64 fp]
      []
      [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc0)] := by
  intro len piv
  have hLenDef : len = xs.length := rfl
  have hPivDef : piv = xs[pivIdx] := rfl
  have hB18 : ∀ (i1 : Nat) (sc1 leftWs1 rightWs1 : List (BitVec 64)),
      i1 ≤ stopIdx → sc1.length = len →
      leftWs1.length + rightWs1.length = i1 →
      SortPartBuf sc1 len leftWs1 rightWs1 →
      leftWs1 = sortFilterLt BitVec.toNat piv.toNat (xs.take i1) →
      rightWs1 = sortFilterGe BitVec.toNat piv.toNat (xs.take i1) →
      BufReaches (promoteFn driftQuicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls
        (fun out m' =>
          ∃ (sc' leftWs' rightWs' : List (BitVec 64)),
            sc'.length = len ∧
            leftWs'.length + rightWs'.length = stopIdx ∧
            SortPartBuf sc' len leftWs' rightWs' ∧
            leftWs' = sortFilterLt BitVec.toNat piv.toNat (xs.take stopIdx) ∧
            rightWs' = sortFilterGe BitVec.toNat piv.toNat (xs.take stopIdx) ∧
            out = .jump 21
              [.int .w64 (ptr + BitVec.ofNat 64 (8 * stopIdx)),
               .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * (len - stopIdx))),
               .int .w64 (BitVec.ofNat 64 stopIdx),
               .int .w64 scratchPtr,
               .int .w64 ptr,
               .int .w64 (BitVec.ofNat 64 leftWs'.length),
               .int .w64 (scratchPtr - 8#64),
               .int .w64 (BitVec.ofNat 64 pivIdx),
               .int .w64 limitDec,
               .int .w64 (BitVec.ofNat 64 len),
               .int .w64 anc,
               .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * len)),
               .int .w64 (BitVec.ofNat 64 (8 * pivIdx)),
               .int .w64 fp] [] ∧
            m' = [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc')])
        18
        [.int .w64 (ptr + BitVec.ofNat 64 (8 * i1)),
         .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * (len - i1))),
         .int .w64 (BitVec.ofNat 64 stopIdx),
         .int .w64 scratchPtr,
         .int .w64 ptr,
         .int .w64 (BitVec.ofNat 64 leftWs1.length),
         .int .w64 (scratchPtr - 8#64),
         .int .w64 (BitVec.ofNat 64 pivIdx),
         .int .w64 limitDec,
         .int .w64 (BitVec.ofNat 64 len),
         .int .w64 anc,
         .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * len)),
         .int .w64 (BitVec.ofNat 64 (8 * pivIdx)),
         .int .w64 fp]
        []
        [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc1)] := by
    intro i1 sc1 leftWs1 rightWs1 hi1Le hSc1Len hSum1 hPart1 hL1 hR1
    buf_enter
    buf_pure 4
    buf_branch
    · rename_i hCond
      rw [bv64_ofNat_shl3 (by omega), bv64_uge_addr_ge (by omega)] at hCond
      have hi1Eq : i1 = stopIdx := by have := of_decide_eq_true hCond; omega
      subst hi1Eq
      apply BufReaches.done
      exact ⟨sc1, leftWs1, rightWs1, hSc1Len, hSum1, hPart1, hL1, hR1, rfl, rfl⟩
    · rename_i hCond
      rw [bv64_ofNat_shl3 (by omega), bv64_uge_addr_ge (by omega)] at hCond
      have hi1Lt : i1 < stopIdx := by
        have := of_decide_eq_false (Bool.eq_false_iff.mpr hCond); omega
      rw [bv64_ofNat_shl3 (by omega)]
      buf_enter
      buf_pure 1
      buf_load 0
      · exact bufCell_read_u64List_addr ptr _ .full xs (i := pivIdx) rfl hPivLt hBound
      buf_br
      exact part_b20_scalar_lt symAddr ab tls ptr scratchPtr xs pivIdx stopIdx limitDec anc fp
        hStopLe hPivLt hPtrNoWrap hBound i1 hi1Lt sc1 leftWs1 rightWs1 hSc1Len hSum1 hPart1 hL1 hR1
  buf_enter
  buf_pure 9
  have hSub3 := bv64_sub3_csel stopIdx (by omega)
  have hShlEnd4 : BitVec.ofNat 64 (stopIdx - 3) <<< 3 = BitVec.ofNat 64 (8 * (stopIdx - 3)) :=
    bv64_ofNat_shl3 (by omega)
  rw [hSub3, hShlEnd4]
  buf_branch
  · rename_i _
    exact hB18 i0 sc0 leftWs0 rightWs0 hLe hSc0Len hSum0 hPart0 hLeftEq0 hRightEq0
  · rename_i hCond
    rw [bv64_uge_addr_ge (by omega)] at hCond
    have hi0Lt : i0 < stopIdx - 3 := by
      have := of_decide_eq_false (Bool.eq_false_iff.mpr hCond); omega
    buf_enter
    buf_pure 1
    buf_load 0
    · exact bufCell_read_u64List_addr ptr _ .full xs (i := pivIdx) rfl hPivLt hBound
    buf_br
    refine bufReaches_bind (part_b17_unroll4_lt symAddr ab tls ptr scratchPtr xs pivIdx stopIdx
      limitDec anc fp hStopLe hPivLt hPtrNoWrap hBound i0 hi0Lt sc0 leftWs0 rightWs0
      hSc0Len hSum0 hPart0 hLeftEq0 hRightEq0)
      (fun _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, hOut, _⟩ => by cases hOut) ?_
    rintro nb nvs nrs m' ⟨i1, sc1, l1, r1, _, hi1Le, hSc1Len, hSum1, hPart1, hL1, hR1, hOut, hM'⟩
    cases hOut; subst hM'
    exact hB18 i1 sc1 l1 r1 hi1Le hSc1Len hSum1 hPart1 hL1 hR1

/-- Full 2-pass normal stable partition `B14..B22 → B23`. -/
private theorem part_b14_partition_lt
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ptr scratchPtr : BitVec 64) (xs sc0 : List (BitVec 64))
    (pivIdx : Nat) (limitDec anc fp : BitVec 64)
    (hPivLt : pivIdx < xs.length) (hSc0Len : sc0.length = xs.length)
    (hPtrNoWrap : ptr.toNat + 8 * xs.length < 2 ^ 64)
    (hBound : 8 * xs.length ≤ 2 ^ 64) :
    let len := xs.length
    let piv := xs[pivIdx]
    let leftWs := sortFilterLt BitVec.toNat piv.toNat xs
    let rightWs := sortFilterGe BitVec.toNat piv.toNat xs
    BufReaches (promoteFn driftQuicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls
      (fun out m' =>
        ∃ sc' : List (BitVec 64),
          sc'.length = len ∧
          SortPartBuf sc' len leftWs rightWs ∧
          out = .jump 23
            [.int .w64 scratchPtr,
             .int .w64 ptr,
             .int .w64 (BitVec.ofNat 64 leftWs.length),
             .int .w64 (scratchPtr - 8#64),
             .int .w64 (BitVec.ofNat 64 pivIdx),
             .int .w64 limitDec,
             .int .w64 (BitVec.ofNat 64 len),
             .int .w64 anc,
             .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * len)),
             .int .w64 (BitVec.ofNat 64 (8 * pivIdx)),
             .int .w64 fp] [] ∧
          m' = [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc')])
      14
      [.int .w64 scratchPtr,
       .int .w64 ptr,
       .int .w64 (scratchPtr - 8#64),
       .int .w64 (BitVec.ofNat 64 pivIdx),
       .int .w64 limitDec,
       .int .w64 (BitVec.ofNat 64 len),
       .int .w64 anc,
       .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * len)),
       .int .w64 (BitVec.ofNat 64 (8 * pivIdx)),
       .int .w64 fp]
      []
      [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc0)] := by
  intro len piv leftWs rightWs
  have hLenDef : len = xs.length := rfl
  have hPivDef : piv = xs[pivIdx] := rfl
  buf_enter
  buf_pure 7
  buf_br
  have hPass1 := part_b15_pass_lt symAddr ab tls ptr scratchPtr xs pivIdx pivIdx 0
    limitDec anc fp (Nat.zero_le _) (by omega) hPivLt hPtrNoWrap hBound sc0 [] []
    hSc0Len rfl (SortPartBuf.init (by omega)) (by simp [sortFilterLt]) (by simp [sortFilterGe])
  simp only [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, List.length_nil] at hPass1
  refine bufReaches_bind hPass1
    (fun _ _ _ ⟨_, _, _, _, _, _, _, _, hOut, _⟩ => by cases hOut) ?_
  rintro nb nvs nrs m' ⟨sc1, l1, r1, hSc1Len, hSum1, hPart1, hL1, hR1, hOut, hM'⟩
  cases hOut; subst hM'
  -- B21 after Pass 1: `pivIdx == len` is false -> B22
  buf_enter
  buf_pure 1
  buf_branch
  · rename_i hCond1
    exfalso
    have hEq : pivIdx = xs.length := by
      have h := congrArg BitVec.toNat (of_decide_eq_true hCond1)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show pivIdx < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show xs.length < 2 ^ 64 by omega)] at h
      exact h
    omega
  · -- B22: push `xs[pivIdx]` to right, set `stopIdx := len`, loop back to B15 for Pass 2
    rename_i _
    buf_enter
    buf_pure 4
    buf_load 0
    · exact bufCell_read_u64List_addr ptr _ .full xs (i := pivIdx) rfl hPivLt hBound
    buf_pure 3
    buf_store 1
    · have hShl : BitVec.ofNat 64 l1.length <<< 3 = BitVec.ofNat 64 (8 * l1.length) :=
        bv64_ofNat_shl3 (by omega)
      rw [hShl]
      have hAddr : scratchPtr + BitVec.ofNat 64 (8 * (xs.length - pivIdx)) - 8#64 + BitVec.ofNat 64 (8 * l1.length) =
          scratchPtr + BitVec.ofNat 64 (8 * (len - 1 - r1.length)) := by
        rw [← hLenDef, ← hSum1]
        exact bv64_part_right_addr scratchPtr len l1.length r1.length 1 (by omega) (by omega)
      exact bufCell_write_u64List_addr scratchPtr _ sc1 (i := len - 1 - r1.length) piv
        hAddr (by omega) (by omega)
    buf_pure 2
    buf_br
    let sc2 := sc1.set (len - 1 - r1.length) piv
    let r2 := r1 ++ [piv]
    have hP2 : SortPartBuf sc2 len l1 r2 := SortPartBuf.pushRight hPart1 (by omega) piv
    have hL2 : l1 = sortFilterLt BitVec.toNat piv.toNat (xs.take (pivIdx + 1)) := by
      rw [sortFilterLt_take_succ hPivLt]; simp [hL1, piv]
    have hR2 : r2 = sortFilterGe BitVec.toNat piv.toNat (xs.take (pivIdx + 1)) := by
      rw [sortFilterGe_take_succ hPivLt]; simp [r2, hR1, piv]
    have hCurNext : (ptr + BitVec.ofNat 64 (8 * pivIdx)) + 8#64 = ptr + BitVec.ofNat 64 (8 * (pivIdx + 1)) :=
      bv64_add_ofNat_mul8_step ptr pivIdx 1
    have hRBaseNext : (scratchPtr + BitVec.ofNat 64 (8 * (len - pivIdx))) - 8#64 =
        scratchPtr + BitVec.ofNat 64 (8 * (len - (pivIdx + 1))) := by
      have h := bv64_sub_mul8_step scratchPtr (len - pivIdx) 1 (by omega)
      simpa [Nat.sub_sub] using h
    rw [hCurNext, hRBaseNext]
    -- Pass 2: `[pivIdx + 1 .. len)`
    refine bufReaches_bind (part_b15_pass_lt symAddr ab tls ptr scratchPtr xs pivIdx len (pivIdx + 1)
      limitDec anc fp (by omega) (Nat.le_refl _) hPivLt hPtrNoWrap hBound sc2 l1 r2
      (by simp [sc2, hSc1Len]) (by simp [r2]; omega) hP2 hL2 hR2)
      (fun _ _ _ ⟨_, _, _, _, _, _, _, _, hOut, _⟩ => by cases hOut) ?_
    rintro nb nvs nrs m' ⟨sc3, l3, r3, hSc3Len, hSum3, hPart3, hL3, hR3, hOut, hM'⟩
    cases hOut; subst hM'
    buf_enter
    buf_pure 1
    buf_branch
    · rename_i _
      apply BufReaches.done
      rw [List.take_of_length_le (Nat.le_refl _)] at hL3 hR3
      subst hL3; subst hR3
      exact ⟨sc3, hSc3Len, hPart3, rfl, rfl⟩
    · rename_i hCond2
      exfalso; exact hCond2 (by simp [hLenDef])

/-! ## 4. Reverse Copy (`B24..B25 → B26`) for Normal Partition -/

private theorem part_b24_revcopy
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ptr scratchPtr : BitVec 64) (xs sc leftWs rightWs : List (BitVec 64))
    (pivIdx : Nat) (limitDec anc fp : BitVec 64)
    (hXsLen : xs.length = leftWs.length + rightWs.length)
    (hXsLeft : xs.take leftWs.length = leftWs)
    (hScLen : sc.length = xs.length)
    (hPart : SortPartBuf sc xs.length leftWs rightWs)
    (hRightPos : 1 ≤ rightWs.length)
    (hBound : 8 * xs.length < 2 ^ 64) :
    let len := xs.length
    let left := leftWs.length
    BufReaches (promoteFn driftQuicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls
      (fun out m' =>
        out = .jump 26
          [.int .w64 (ptr + BitVec.ofNat 64 (8 * left)),
           .int .w64 (BitVec.ofNat 64 rightWs.length),
           .int .w64 scratchPtr,
           .int .w64 ptr,
           .int .w64 (BitVec.ofNat 64 left),
           .int .w64 (BitVec.ofNat 64 pivIdx),
           .int .w64 limitDec,
           .int .w64 (BitVec.ofNat 64 len),
           .int .w64 anc,
           .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * len)),
           .int .w64 (BitVec.ofNat 64 (8 * pivIdx)),
           .int .w64 fp] [] ∧
        m' = [.init ptr .full (u64ListBytes (leftWs ++ rightWs)),
              .init scratchPtr .full (u64ListBytes sc)])
      24
      [.int .w64 (ptr + BitVec.ofNat 64 (8 * left)),
       .int .w64 (BitVec.ofNat 64 rightWs.length),
       .int .w64 scratchPtr,
       .int .w64 ptr,
       .int .w64 (BitVec.ofNat 64 left),
       .int .w64 (scratchPtr - 8#64),
       .int .w64 (BitVec.ofNat 64 pivIdx),
       .int .w64 limitDec,
       .int .w64 (BitVec.ofNat 64 len),
       .int .w64 anc,
       .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * len)),
       .int .w64 (BitVec.ofNat 64 (8 * pivIdx)),
       .int .w64 fp]
      []
      [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc)] := by
  intro len left
  have hLenDef : len = xs.length := rfl
  have hLeftDef : left = leftWs.length := rfl
  buf_enter
  buf_pure 7
  buf_br
  have hSrc0 : (scratchPtr - 8#64) + (BitVec.ofNat 64 len <<< 3) =
      scratchPtr + BitVec.ofNat 64 (8 * (len - 1)) := by
    rw [bv64_ofNat_shl3 (by omega), BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-8#64),
        ← BitVec.add_assoc, ← BitVec.sub_eq_add_neg]
    exact bv64_sub_mul8_step scratchPtr len 1 (by rw [hLenDef]; omega)
  rw [hSrc0]
  refine BufReaches.loop_nat 25
    (fun rem args rs m =>
      rs = [] ∧
      ∃ (k : Nat) (cur : List (BitVec 64)),
        rem = rightWs.length - k ∧ 0 < rem ∧ k < rightWs.length ∧
        cur.length = len ∧
        cur.take (left + k) = leftWs ++ rightWs.take k ∧
        args =
          [.int .w64 (ptr + BitVec.ofNat 64 (8 * left)),
           .int .w64 (BitVec.ofNat 64 rightWs.length),
           .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * (len - 1 - k))),
           .int .w64 (BitVec.ofNat 64 (rightWs.length - k)),
           .int .w64 (ptr + BitVec.ofNat 64 (8 * (left + k))),
           .int .w64 scratchPtr,
           .int .w64 ptr,
           .int .w64 (BitVec.ofNat 64 left),
           .int .w64 (BitVec.ofNat 64 pivIdx),
           .int .w64 limitDec,
           .int .w64 (BitVec.ofNat 64 len),
           .int .w64 anc,
           .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * len)),
           .int .w64 (BitVec.ofNat 64 (8 * pivIdx)),
           .int .w64 fp] ∧
        m = [.init ptr .full (u64ListBytes cur), .init scratchPtr .full (u64ListBytes sc)])
    _ ?_ rightWs.length _ _ _ ⟨rfl, 0, xs, by omega, by omega, by omega, rfl, by simpa using hXsLeft, by simp, rfl⟩
  rintro rem _ _ _ ih ⟨rfl, k, cur, hRem, hRemPos, hkLt, hCurLen, hCurTake, rfl, rfl⟩
  let v := rightWs[k]'hkLt
  have hScAt : sc[len - 1 - k]'(by omega) = v := sortPartBuf_get_right hPart hkLt
  buf_enter
  buf_pure 2
  buf_load 1
  · have hR := bufCell_read_u64List_addr scratchPtr _ .full sc (i := len - 1 - k) rfl (by omega) (by omega)
    rwa [hScAt] at hR
  buf_pure 5
  buf_store 0
  · exact bufCell_write_u64List_addr ptr _ cur (i := left + k) v rfl (by omega) (by omega)
  buf_pure 1
  have hCurNext : (ptr + BitVec.ofNat 64 (8 * (left + k))) + 8#64 =
      ptr + BitVec.ofNat 64 (8 * (left + (k + 1))) :=
    bv64_add_ofNat_mul8_step ptr (left + k) 1
  have hRemSub : BitVec.ofNat 64 (rightWs.length - k) - 1#64 =
      BitVec.ofNat 64 (rightWs.length - (k + 1)) := by
    have h := bv64_ofNat_sub_one (rightWs.length - k) (by omega) (by omega)
    simpa [Nat.sub_sub] using h
  have hCur1Take : (cur.set (left + k) v).take (left + (k + 1)) = leftWs ++ rightWs.take (k + 1) := by
    have h1 : left + (k + 1) = (left + k) + 1 := by omega
    rw [h1, List.take_succ_eq_append_getElem (by simp [hCurLen]; omega)]
    rw [List.getElem_set_self]
    have h2 : (cur.set (left + k) v).take (left + k) = cur.take (left + k) := by
      refine List.ext_getElem (by simp [hCurLen]) fun j hj _ => ?_
      simp [List.getElem_set_ne (show left + k ≠ j by simp [hCurLen] at hj; omega)]
    rw [h2, hCurTake, List.take_succ_eq_append_getElem hkLt, List.append_assoc]
  buf_branch
  · rename_i hCond
    have hk1Lt : k + 1 < rightWs.length := by
      have hNe : BitVec.ofNat 64 (rightWs.length - k) ≠ 1#64 := bne_iff_ne.mp hCond
      by_cases h : k + 1 < rightWs.length
      · exact h
      · exfalso; apply hNe
        have hEq1 : rightWs.length - k = 1 := by omega
        rw [hEq1]
    have hSrcNext : (scratchPtr + BitVec.ofNat 64 (8 * (len - 1 - k))) + 0xfffffffffffffff8#64 =
        scratchPtr + BitVec.ofNat 64 (8 * (len - 1 - (k + 1))) := by
      have hNeg : (0xfffffffffffffff8#64 : BitVec 64) = -8#64 := by decide
      rw [hNeg, ← BitVec.sub_eq_add_neg]
      have h := bv64_sub_mul8_step scratchPtr (len - 1 - k) 1 (by omega)
      simpa [Nat.sub_sub, Nat.add_assoc] using h
    refine ih (rightWs.length - (k + 1)) (by omega) _ _ _ ⟨rfl, k + 1, cur.set (left + k) v, rfl,
      by omega, hk1Lt, by simp [hCurLen], hCur1Take, ?_, rfl⟩
    rw [hSrcNext, hRemSub, hCurNext]
  · rename_i hCond
    have hk1Eq : k + 1 = rightWs.length := by
      have hEq : BitVec.ofNat 64 (rightWs.length - k) = 1#64 :=
        bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hCond)
      have hToNat := congrArg BitVec.toNat hEq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show rightWs.length - k < 2 ^ 64 by omega)] at hToNat
      omega
    have hFinal : cur.set (left + k) v = leftWs ++ rightWs := by
      have hT := hCur1Take
      rw [hk1Eq, List.take_of_length_le (Nat.le_refl _)] at hT
      have hEqLen : left + rightWs.length = (cur.set (left + k) v).length := by simp [hCurLen]; omega
      rwa [hEqLen, List.take_of_length_le (Nat.le_refl _)] at hT
    apply BufReaches.done
    rw [hFinal]
    exact ⟨rfl, rfl⟩

/-! ## 5. Equal-Ancestor Partition (`≤ piv` Left, `> piv` Right): `B31..B39 → B40` -/

private theorem part_b34_unroll4_le
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ptr scratchPtr : BitVec 64) (xs : List (BitVec 64))
    (pivIdx stopIdx : Nat) (limitDec fp : BitVec 64)
    (hStopLe : stopIdx ≤ xs.length) (hPivLt : pivIdx < xs.length)
    (hPtrNoWrap : ptr.toNat + 8 * xs.length < 2 ^ 64)
    (hBound : 8 * xs.length ≤ 2 ^ 64)
    (i0 : Nat) (hi0 : i0 < stopIdx - 3)
    (sc0 : List (BitVec 64)) (leftWs0 rightWs0 : List (BitVec 64))
    (hSc0Len : sc0.length = xs.length)
    (hSum0 : leftWs0.length + rightWs0.length = i0)
    (hPart0 : SortPartBuf sc0 xs.length leftWs0 rightWs0)
    (hLeftEq0 : leftWs0 = sortFilterLe BitVec.toNat xs[pivIdx].toNat (xs.take i0))
    (hRightEq0 : rightWs0 = sortFilterGt BitVec.toNat xs[pivIdx].toNat (xs.take i0)) :
    let len := xs.length
    let piv := xs[pivIdx]
    let end4 := stopIdx - 3
    BufReaches (promoteFn driftQuicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls
      (fun out m' =>
        ∃ (i' : Nat) (sc' leftWs' rightWs' : List (BitVec 64)),
          end4 ≤ i' ∧ i' ≤ stopIdx ∧
          sc'.length = len ∧
          leftWs'.length + rightWs'.length = i' ∧
          SortPartBuf sc' len leftWs' rightWs' ∧
          leftWs' = sortFilterLe BitVec.toNat piv.toNat (xs.take i') ∧
          rightWs' = sortFilterGt BitVec.toNat piv.toNat (xs.take i') ∧
          out = .jump 35
            [.int .w64 (ptr + BitVec.ofNat 64 (8 * i')),
             .int .w64 scratchPtr,
             .int .w64 ptr,
             .int .w64 (BitVec.ofNat 64 stopIdx),
             .int .w64 limitDec,
             .int .w64 (BitVec.ofNat 64 len),
             .int .w64 (BitVec.ofNat 64 leftWs'.length),
             .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * (len - i'))),
             .int .w64 (BitVec.ofNat 64 (8 * pivIdx)),
             .int .w64 fp] [] ∧
          m' = [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc')])
      34
      [.int .w64 (ptr + BitVec.ofNat 64 (8 * i0)),
       .int .w64 (ptr + BitVec.ofNat 64 (8 * end4)),
       .int .w64 piv,
       .int .w64 scratchPtr,
       .int .w64 ptr,
       .int .w64 (BitVec.ofNat 64 stopIdx),
       .int .w64 limitDec,
       .int .w64 (BitVec.ofNat 64 len),
       .int .w64 (BitVec.ofNat 64 leftWs0.length),
       .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * (len - i0))),
       .int .w64 (BitVec.ofNat 64 (8 * pivIdx)),
       .int .w64 fp]
      []
      [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc0)] := by
  intro len piv end4
  have hLenDef : len = xs.length := rfl
  have hPivDef : piv = xs[pivIdx] := rfl
  have hEnd4Def : end4 = stopIdx - 3 := rfl
  refine BufReaches.loop_nat 34
    (fun rem args rs m =>
      rs = [] ∧
      ∃ (i : Nat) (sc leftWs rightWs : List (BitVec 64)),
        rem = end4 - i ∧ i < end4 ∧
        sc.length = len ∧
        leftWs.length + rightWs.length = i ∧
        SortPartBuf sc len leftWs rightWs ∧
        leftWs = sortFilterLe BitVec.toNat piv.toNat (xs.take i) ∧
        rightWs = sortFilterGt BitVec.toNat piv.toNat (xs.take i) ∧
        args =
          [.int .w64 (ptr + BitVec.ofNat 64 (8 * i)),
           .int .w64 (ptr + BitVec.ofNat 64 (8 * end4)),
           .int .w64 piv,
           .int .w64 scratchPtr,
           .int .w64 ptr,
           .int .w64 (BitVec.ofNat 64 stopIdx),
           .int .w64 limitDec,
           .int .w64 (BitVec.ofNat 64 len),
           .int .w64 (BitVec.ofNat 64 leftWs.length),
           .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * (len - i))),
           .int .w64 (BitVec.ofNat 64 (8 * pivIdx)),
           .int .w64 fp] ∧
        m = [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc)])
    _ ?_ (end4 - i0) _ _ _ ⟨rfl, i0, sc0, leftWs0, rightWs0, rfl, hi0, hSc0Len, hSum0, hPart0, hLeftEq0, hRightEq0, rfl, rfl⟩
  rintro rem _ _ _ ih ⟨rfl, i, sc, leftWs, rightWs, hRem, hiLt, hScLen, hSum, hPart, hLeftEq, hRightEq, rfl, rfl⟩
  let v0 := xs[i]'(by omega)
  let v1 := xs[i + 1]'(by omega)
  let v2 := xs[i + 2]'(by omega)
  let v3 := xs[i + 3]'(by omega)
  let c0 : Bool := decide (v0.toNat ≤ piv.toNat)
  let c1 : Bool := decide (v1.toNat ≤ piv.toNat)
  let c2 : Bool := decide (v2.toNat ≤ piv.toNat)
  let c3 : Bool := decide (v3.toNat ≤ piv.toNat)
  let sc1 := sc.set (if c0 then leftWs.length else len - 1 - rightWs.length) v0
  let l1 := if c0 then leftWs ++ [v0] else leftWs
  let r1 := if c0 then rightWs else rightWs ++ [v0]
  let sc2 := sc1.set (if c1 then l1.length else len - 1 - r1.length) v1
  let l2 := if c1 then l1 ++ [v1] else l1
  let r2 := if c1 then r1 else r1 ++ [v1]
  let sc3 := sc2.set (if c2 then l2.length else len - 1 - r2.length) v2
  let l3 := if c2 then l2 ++ [v2] else l2
  let r3 := if c2 then r2 else r2 ++ [v2]
  let sc4 := sc3.set (if c3 then l3.length else len - 1 - r3.length) v3
  let l4 := if c3 then l3 ++ [v3] else l3
  let r4 := if c3 then r3 else r3 ++ [v3]
  have hP1 : SortPartBuf sc1 len l1 r1 := SortPartBuf.step hPart (by omega) c0 v0
  have hP2 : SortPartBuf sc2 len l2 r2 := SortPartBuf.step hP1 (by dsimp only [l1, r1]; cases c0 <;> simp <;> omega) c1 v1
  have hP3 : SortPartBuf sc3 len l3 r3 := SortPartBuf.step hP2
    (by dsimp only [l2, r2, l1, r1]; cases c0 <;> cases c1 <;> simp <;> omega) c2 v2
  have hP4 : SortPartBuf sc4 len l4 r4 := SortPartBuf.step hP3
    (by dsimp only [l3, r3, l2, r2, l1, r1]; cases c0 <;> cases c1 <;> cases c2 <;> simp <;> omega) c3 v3
  have hL1Len : l1.length = if c0 then leftWs.length + 1 else leftWs.length := by
    dsimp only [l1]; cases c0 <;> simp
  have hR1Len : r1.length = if c0 then rightWs.length else rightWs.length + 1 := by
    dsimp only [r1]; cases c0 <;> simp
  have hL2Len : l2.length = if c1 then l1.length + 1 else l1.length := by
    dsimp only [l2]; cases c1 <;> simp
  have hR2Len : r2.length = if c1 then r1.length else r1.length + 1 := by
    dsimp only [r2]; cases c1 <;> simp
  have hL3Len : l3.length = if c2 then l2.length + 1 else l2.length := by
    dsimp only [l3]; cases c2 <;> simp
  have hR3Len : r3.length = if c2 then r2.length else r2.length + 1 := by
    dsimp only [r3]; cases c2 <;> simp
  have hL4Len : l4.length = if c3 then l3.length + 1 else l3.length := by
    dsimp only [l4]; cases c3 <;> simp
  have hR4Len : r4.length = if c3 then r3.length else r3.length + 1 := by
    dsimp only [r4]; cases c3 <;> simp
  have hSum4 : l4.length + r4.length = i + 4 := by
    rw [hL4Len, hR4Len, hL3Len, hR3Len, hL2Len, hR2Len, hL1Len, hR1Len]
    cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> simp <;> omega
  have hUle : ∀ x : BitVec 64, x.ule piv = decide (x.toNat ≤ piv.toNat) := fun x => by simp [BitVec.ule]
  have hCincRev : ∀ (x : BitVec 64) (l : Nat),
      (if piv.ult x = true then BitVec.ofNat 64 l else BitVec.ofNat 64 l + 1#64) =
        BitVec.ofNat 64 (if decide (x.toNat ≤ piv.toNat) then l + 1 else l) := fun x l => by
    simp only [BitVec.ult]
    by_cases h : x.toNat ≤ piv.toNat
    · have h' : ¬ piv.toNat < x.toNat := by omega
      simp [h, h', BitVec.ofNat_add]
    · have h' : piv.toNat < x.toNat := by omega
      simp [h, h']
  buf_enter
  buf_load 0
  · exact bufCell_read_u64List_addr ptr _ .full xs (i := i) rfl (by omega) hBound
  buf_pure 2
  buf_load 0
  · exact bufCell_read_u64List_addr ptr _ .full xs (i := i + 1) (bv64_add_ofNat_mul8_step ptr i 1) (by omega) hBound
  buf_pure 8
  buf_pure 8
  buf_pure 5
  buf_store 1
  · have hW := bufCell_write_part_step_k scratchPtr sc len i leftWs.length rightWs.length 1 c0 v0
      hScLen (by omega) (by omega) (by omega) hBound
    simpa only [c0, v0, hUle] using hW
  buf_pure 2
  buf_load 0
  · exact bufCell_read_u64List_addr ptr _ .full xs (i := i + 2) (bv64_add_ofNat_mul8_step ptr i 2) (by omega) hBound
  buf_pure 2
  buf_load 0
  · exact bufCell_read_u64List_addr ptr _ .full xs (i := i + 3)
      (bv64_add_ofNat_mul8_step ptr i 3) (by omega) hBound
  buf_pure 8
  buf_pure 3
  buf_store 1
  · have hW := bufCell_write_part_step_k scratchPtr sc1 len i l1.length r1.length 2 c1 v1
      (by simp [sc1, hScLen]) (by omega) (by rw [hL1Len, hR1Len]; cases c0 <;> simp <;> omega)
      (by rw [hL1Len, hR1Len]; cases c0 <;> simp <;> omega) hBound
    simpa only [sc1, c1, c0, v0, v1, hL1Len, hUle, hCincRev] using hW
  buf_pure 8
  buf_store 1
  · have hW := bufCell_write_part_step_k scratchPtr sc2 len i l2.length r2.length 3 c2 v2
      (by simp [sc2, sc1, hScLen]) (by omega)
      (by rw [hL2Len, hR2Len, hL1Len, hR1Len]; cases c0 <;> cases c1 <;> simp <;> omega)
      (by rw [hL2Len, hR2Len, hL1Len, hR1Len]; cases c0 <;> cases c1 <;> simp <;> omega) hBound
    simpa only [sc2, sc1, c2, c1, c0, v0, v1, v2, hL2Len, hL1Len, hUle, hCincRev] using hW
  buf_pure 8
  buf_pure 5
  buf_store 1
  · have hW := bufCell_write_part_step_k scratchPtr sc3 len i l3.length r3.length 4 c3 v3
      (by simp [sc3, sc2, sc1, hScLen]) (by omega)
      (by rw [hL3Len, hR3Len, hL2Len, hR2Len, hL1Len, hR1Len]; cases c0 <;> cases c1 <;> cases c2 <;> simp <;> omega)
      (by rw [hL3Len, hR3Len, hL2Len, hR2Len, hL1Len, hR1Len]; cases c0 <;> cases c1 <;> cases c2 <;> simp <;> omega) hBound
    simpa only [sc3, sc2, sc1, c3, c2, c1, c0, v0, v1, v2, v3, hL3Len, hL2Len, hL1Len, hUle, hCincRev] using hW
  buf_pure 1
  have hSc4Eq :
      ((((sc.set (if decide (xs[i].toNat ≤ piv.toNat) = true then leftWs.length else len - 1 - rightWs.length) xs[i]).set
          (if decide (xs[i + 1].toNat ≤ piv.toNat) = true then
            if decide (xs[i].toNat ≤ piv.toNat) = true then leftWs.length + 1 else leftWs.length
          else len - 1 - r1.length) xs[i + 1]).set
        (if decide (xs[i + 2].toNat ≤ piv.toNat) = true then
          if decide (xs[i + 1].toNat ≤ piv.toNat) = true then
            (if decide (xs[i].toNat ≤ piv.toNat) = true then leftWs.length + 1 else leftWs.length) + 1
          else if decide (xs[i].toNat ≤ piv.toNat) = true then leftWs.length + 1 else leftWs.length
        else len - 1 - r2.length) xs[i + 2]).set
      (if decide (xs[i + 3].toNat ≤ piv.toNat) = true then
        if decide (xs[i + 2].toNat ≤ piv.toNat) = true then
          (if decide (xs[i + 1].toNat ≤ piv.toNat) = true then
            (if decide (xs[i].toNat ≤ piv.toNat) = true then leftWs.length + 1 else leftWs.length) + 1
          else if decide (xs[i].toNat ≤ piv.toNat) = true then leftWs.length + 1 else leftWs.length) + 1
        else if decide (xs[i + 1].toNat ≤ piv.toNat) = true then
          (if decide (xs[i].toNat ≤ piv.toNat) = true then leftWs.length + 1 else leftWs.length) + 1
        else if decide (xs[i].toNat ≤ piv.toNat) = true then leftWs.length + 1 else leftWs.length
      else len - 1 - r3.length) xs[i + 3]) = sc4 := by
    simp only [sc4, sc3, sc2, sc1, hL3Len, hL2Len, hL1Len, c0, c1, c2, c3, v0, v1, v2, v3]
  have hCur4 : (ptr + BitVec.ofNat 64 (8 * i)) + 32#64 = ptr + BitVec.ofNat 64 (8 * (i + 4)) :=
    bv64_add_ofNat_mul8_step ptr i 4
  have hRBase4 : (scratchPtr + BitVec.ofNat 64 (8 * (len - i))) - 32#64 =
      scratchPtr + BitVec.ofNat 64 (8 * (len - (i + 4))) := by
    have h := bv64_sub_mul8_step scratchPtr (len - i) 4 (by omega)
    simpa [Nat.sub_sub] using h
  have hL4Bv :
      (if piv.ult v3 = true then
        if piv.ult v2 = true then
          if piv.ult v1 = true then
            if piv.ult v0 = true then BitVec.ofNat 64 leftWs.length else BitVec.ofNat 64 leftWs.length + 1#64
          else (if piv.ult v0 = true then BitVec.ofNat 64 leftWs.length else BitVec.ofNat 64 leftWs.length + 1#64) + 1#64
        else (if piv.ult v1 = true then
            if piv.ult v0 = true then BitVec.ofNat 64 leftWs.length else BitVec.ofNat 64 leftWs.length + 1#64
          else (if piv.ult v0 = true then BitVec.ofNat 64 leftWs.length else BitVec.ofNat 64 leftWs.length + 1#64) + 1#64) + 1#64
      else (if piv.ult v2 = true then
          if piv.ult v1 = true then
            if piv.ult v0 = true then BitVec.ofNat 64 leftWs.length else BitVec.ofNat 64 leftWs.length + 1#64
          else (if piv.ult v0 = true then BitVec.ofNat 64 leftWs.length else BitVec.ofNat 64 leftWs.length + 1#64) + 1#64
        else (if piv.ult v1 = true then
            if piv.ult v0 = true then BitVec.ofNat 64 leftWs.length else BitVec.ofNat 64 leftWs.length + 1#64
          else (if piv.ult v0 = true then BitVec.ofNat 64 leftWs.length else BitVec.ofNat 64 leftWs.length + 1#64) + 1#64) + 1#64) + 1#64) =
      BitVec.ofNat 64 l4.length := by
    simp only [hCincRev, hL4Len, hL3Len, hL2Len, hL1Len, c0, c1, c2, c3, v0, v1, v2, v3]
  have hL4Filt : l4 = sortFilterLe BitVec.toNat piv.toNat (xs.take (i + 4)) := by
    rw [sortFilterLe_take_succ (by omega), sortFilterLe_take_succ (by omega),
        sortFilterLe_take_succ (by omega), sortFilterLe_take_succ (by omega)]
    simp only [l4, l3, l2, l1, hLeftEq, c0, c1, c2, c3, v0, v1, v2, v3]
  have hR4Filt : r4 = sortFilterGt BitVec.toNat piv.toNat (xs.take (i + 4)) := by
    rw [sortFilterGt_take_succ (by omega), sortFilterGt_take_succ (by omega),
        sortFilterGt_take_succ (by omega), sortFilterGt_take_succ (by omega)]
    simp only [r4, r3, r2, r1, hRightEq, c0, c1, c2, c3, v0, v1, v2, v3]
  buf_branch
  · rename_i hCond
    rw [hCur4, bv64_ult_addr_lt (by omega)] at hCond
    have hi4Lt : i + 4 < end4 := of_decide_eq_true hCond
    refine ih (end4 - (i + 4)) (by omega) _ _ _ ⟨rfl, i + 4, sc4, l4, r4, rfl, hi4Lt,
      by simp [sc4, sc3, sc2, sc1, hScLen], hSum4, hP4, hL4Filt, hR4Filt, ?_, ?_⟩
    · rw [hCur4, hRBase4, hL4Bv]
    · simp only [hSc4Eq]
  · rename_i hCond
    rw [hCur4, bv64_ult_addr_lt (by omega)] at hCond
    have hi4Ge : end4 ≤ i + 4 := by
      have := of_decide_eq_false (Bool.eq_false_iff.mpr hCond); omega
    apply BufReaches.done
    refine ⟨i + 4, sc4, l4, r4, hi4Ge, by omega, by simp [sc4, sc3, sc2, sc1, hScLen], hSum4,
      hP4, hL4Filt, hR4Filt, ?_, ?_⟩
    · rw [hCur4, hRBase4, hL4Bv]
    · simp only [hSc4Eq]

private theorem part_b37_scalar_le
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ptr scratchPtr : BitVec 64) (xs : List (BitVec 64))
    (pivIdx stopIdx : Nat) (limitDec fp : BitVec 64)
    (hStopLe : stopIdx ≤ xs.length) (hPivLt : pivIdx < xs.length)
    (hPtrNoWrap : ptr.toNat + 8 * xs.length < 2 ^ 64)
    (hBound : 8 * xs.length ≤ 2 ^ 64)
    (i0 : Nat) (hi0 : i0 < stopIdx)
    (sc0 : List (BitVec 64)) (leftWs0 rightWs0 : List (BitVec 64))
    (hSc0Len : sc0.length = xs.length)
    (hSum0 : leftWs0.length + rightWs0.length = i0)
    (hPart0 : SortPartBuf sc0 xs.length leftWs0 rightWs0)
    (hLeftEq0 : leftWs0 = sortFilterLe BitVec.toNat xs[pivIdx].toNat (xs.take i0))
    (hRightEq0 : rightWs0 = sortFilterGt BitVec.toNat xs[pivIdx].toNat (xs.take i0)) :
    let len := xs.length
    let piv := xs[pivIdx]
    BufReaches (promoteFn driftQuicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls
      (fun out m' =>
        ∃ (sc' leftWs' rightWs' : List (BitVec 64)),
          sc'.length = len ∧
          leftWs'.length + rightWs'.length = stopIdx ∧
          SortPartBuf sc' len leftWs' rightWs' ∧
          leftWs' = sortFilterLe BitVec.toNat piv.toNat (xs.take stopIdx) ∧
          rightWs' = sortFilterGt BitVec.toNat piv.toNat (xs.take stopIdx) ∧
          out = .jump 38
            [.int .w64 (ptr + BitVec.ofNat 64 (8 * stopIdx)),
             .int .w64 scratchPtr,
             .int .w64 ptr,
             .int .w64 (BitVec.ofNat 64 stopIdx),
             .int .w64 limitDec,
             .int .w64 (BitVec.ofNat 64 len),
             .int .w64 (BitVec.ofNat 64 leftWs'.length),
             .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * (len - stopIdx))),
             .int .w64 (BitVec.ofNat 64 (8 * pivIdx)),
             .int .w64 fp] [] ∧
          m' = [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc')])
      37
      [.int .w64 (ptr + BitVec.ofNat 64 (8 * i0)),
       .int .w64 (ptr + BitVec.ofNat 64 (8 * stopIdx)),
       .int .w64 piv,
       .int .w64 scratchPtr,
       .int .w64 ptr,
       .int .w64 (BitVec.ofNat 64 stopIdx),
       .int .w64 limitDec,
       .int .w64 (BitVec.ofNat 64 len),
       .int .w64 (BitVec.ofNat 64 leftWs0.length),
       .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * (len - i0))),
       .int .w64 (BitVec.ofNat 64 (8 * pivIdx)),
       .int .w64 fp]
      []
      [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc0)] := by
  intro len piv
  have hLenDef : len = xs.length := rfl
  have hPivDef : piv = xs[pivIdx] := rfl
  refine BufReaches.loop_nat 37
    (fun rem args rs m =>
      rs = [] ∧
      ∃ (i : Nat) (sc leftWs rightWs : List (BitVec 64)),
        rem = stopIdx - i ∧ i < stopIdx ∧
        sc.length = len ∧
        leftWs.length + rightWs.length = i ∧
        SortPartBuf sc len leftWs rightWs ∧
        leftWs = sortFilterLe BitVec.toNat piv.toNat (xs.take i) ∧
        rightWs = sortFilterGt BitVec.toNat piv.toNat (xs.take i) ∧
        args =
          [.int .w64 (ptr + BitVec.ofNat 64 (8 * i)),
           .int .w64 (ptr + BitVec.ofNat 64 (8 * stopIdx)),
           .int .w64 piv,
           .int .w64 scratchPtr,
           .int .w64 ptr,
           .int .w64 (BitVec.ofNat 64 stopIdx),
           .int .w64 limitDec,
           .int .w64 (BitVec.ofNat 64 len),
           .int .w64 (BitVec.ofNat 64 leftWs.length),
           .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * (len - i))),
           .int .w64 (BitVec.ofNat 64 (8 * pivIdx)),
           .int .w64 fp] ∧
        m = [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc)])
    _ ?_ (stopIdx - i0) _ _ _ ⟨rfl, i0, sc0, leftWs0, rightWs0, rfl, hi0, hSc0Len, hSum0, hPart0, hLeftEq0, hRightEq0, rfl, rfl⟩
  rintro rem _ _ _ ih ⟨rfl, i, sc, leftWs, rightWs, hRem, hiLt, hScLen, hSum, hPart, hLeftEq, hRightEq, rfl, rfl⟩
  let v := xs[i]'(by omega)
  let c : Bool := decide (v.toNat ≤ piv.toNat)
  let sc1 := sc.set (if c then leftWs.length else len - 1 - rightWs.length) v
  let l1 := if c then leftWs ++ [v] else leftWs
  let r1 := if c then rightWs else rightWs ++ [v]
  have hP1 : SortPartBuf sc1 len l1 r1 := SortPartBuf.step hPart (by omega) c v
  have hL1Len : l1.length = if c then leftWs.length + 1 else leftWs.length := by
    dsimp only [l1]; cases c <;> simp
  have hR1Len : r1.length = if c then rightWs.length else rightWs.length + 1 := by
    dsimp only [r1]; cases c <;> simp
  have hSum1 : l1.length + r1.length = i + 1 := by
    rw [hL1Len, hR1Len]; cases c <;> simp <;> omega
  have hUle : v.ule piv = c := by simp [c, BitVec.ule]
  have hCincRev : (if piv.ult v = true then BitVec.ofNat 64 leftWs.length else BitVec.ofNat 64 leftWs.length + 1#64) =
      BitVec.ofNat 64 l1.length := by
    rw [hL1Len]
    simp only [c, BitVec.ult]; by_cases h : v.toNat ≤ piv.toNat
    · have h' : ¬ piv.toNat < v.toNat := by omega
      simp [h, h', BitVec.ofNat_add]
    · have h' : piv.toNat < v.toNat := by omega
      simp [h, h']
  buf_enter
  buf_pure 2
  buf_load 0
  · exact bufCell_read_u64List_addr ptr _ .full xs (i := i) rfl (by omega) hBound
  buf_pure 8
  buf_store 1
  · have hW := bufCell_write_part_step_k scratchPtr sc len i leftWs.length rightWs.length 1 c v
      hScLen (by omega) (by omega) (by omega) hBound
    simpa only [v, hUle] using hW
  buf_pure 5
  have hCur1 : (ptr + BitVec.ofNat 64 (8 * i)) + 8#64 = ptr + BitVec.ofNat 64 (8 * (i + 1)) :=
    bv64_add_ofNat_mul8_step ptr i 1
  have hRBase1 : (scratchPtr + BitVec.ofNat 64 (8 * (len - i))) - 8#64 =
      scratchPtr + BitVec.ofNat 64 (8 * (len - (i + 1))) := by
    have h := bv64_sub_mul8_step scratchPtr (len - i) 1 (by omega)
    simpa [Nat.sub_sub] using h
  have hL1Filt : l1 = sortFilterLe BitVec.toNat piv.toNat (xs.take (i + 1)) := by
    rw [sortFilterLe_take_succ (by omega)]; simp only [l1, hLeftEq, c, v]
  have hR1Filt : r1 = sortFilterGt BitVec.toNat piv.toNat (xs.take (i + 1)) := by
    rw [sortFilterGt_take_succ (by omega)]; simp only [r1, hRightEq, c, v]
  buf_branch
  · rename_i hCond
    rw [hCur1, bv64_ult_addr_lt (by omega)] at hCond
    have hi1Lt : i + 1 < stopIdx := of_decide_eq_true hCond
    refine ih (stopIdx - (i + 1)) (by omega) _ _ _ ⟨rfl, i + 1, sc1, l1, r1, rfl, hi1Lt,
      by simp [sc1, hScLen], hSum1, hP1, hL1Filt, hR1Filt, ?_, rfl⟩
    rw [hCur1, hRBase1, hCincRev]
  · rename_i hCond
    rw [hCur1, bv64_ult_addr_lt (by omega)] at hCond
    have hi1Eq : i + 1 = stopIdx := by
      have := of_decide_eq_false (Bool.eq_false_iff.mpr hCond); omega
    apply BufReaches.done
    subst hi1Eq
    refine ⟨sc1, l1, r1, by simp [sc1, hScLen], hSum1, hP1, hL1Filt, hR1Filt, ?_, rfl⟩
    rw [hCur1, hRBase1, hCincRev]

private theorem part_b32_pass_le
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ptr scratchPtr : BitVec 64) (xs : List (BitVec 64))
    (pivIdx stopIdx i0 : Nat) (limitDec fp : BitVec 64)
    (hLe : i0 ≤ stopIdx) (hStopLe : stopIdx ≤ xs.length) (hPivLt : pivIdx < xs.length)
    (hPtrNoWrap : ptr.toNat + 8 * xs.length < 2 ^ 64)
    (hBound : 8 * xs.length ≤ 2 ^ 64)
    (sc0 : List (BitVec 64)) (leftWs0 rightWs0 : List (BitVec 64))
    (hSc0Len : sc0.length = xs.length)
    (hSum0 : leftWs0.length + rightWs0.length = i0)
    (hPart0 : SortPartBuf sc0 xs.length leftWs0 rightWs0)
    (hLeftEq0 : leftWs0 = sortFilterLe BitVec.toNat xs[pivIdx].toNat (xs.take i0))
    (hRightEq0 : rightWs0 = sortFilterGt BitVec.toNat xs[pivIdx].toNat (xs.take i0)) :
    let len := xs.length
    let piv := xs[pivIdx]
    BufReaches (promoteFn driftQuicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls
      (fun out m' =>
        ∃ (sc' leftWs' rightWs' : List (BitVec 64)),
          sc'.length = len ∧
          leftWs'.length + rightWs'.length = stopIdx ∧
          SortPartBuf sc' len leftWs' rightWs' ∧
          leftWs' = sortFilterLe BitVec.toNat piv.toNat (xs.take stopIdx) ∧
          rightWs' = sortFilterGt BitVec.toNat piv.toNat (xs.take stopIdx) ∧
          out = .jump 38
            [.int .w64 (ptr + BitVec.ofNat 64 (8 * stopIdx)),
             .int .w64 scratchPtr,
             .int .w64 ptr,
             .int .w64 (BitVec.ofNat 64 stopIdx),
             .int .w64 limitDec,
             .int .w64 (BitVec.ofNat 64 len),
             .int .w64 (BitVec.ofNat 64 leftWs'.length),
             .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * (len - stopIdx))),
             .int .w64 (BitVec.ofNat 64 (8 * pivIdx)),
             .int .w64 fp] [] ∧
          m' = [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc')])
      32
      [.int .w64 (ptr + BitVec.ofNat 64 (8 * i0)),
       .int .w64 scratchPtr,
       .int .w64 ptr,
       .int .w64 (BitVec.ofNat 64 stopIdx),
       .int .w64 limitDec,
       .int .w64 (BitVec.ofNat 64 len),
       .int .w64 (BitVec.ofNat 64 leftWs0.length),
       .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * (len - i0))),
       .int .w64 (BitVec.ofNat 64 (8 * pivIdx)),
       .int .w64 fp]
      []
      [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc0)] := by
  intro len piv
  have hLenDef : len = xs.length := rfl
  have hPivDef : piv = xs[pivIdx] := rfl
  have hB35 : ∀ (i1 : Nat) (sc1 leftWs1 rightWs1 : List (BitVec 64)),
      i1 ≤ stopIdx → sc1.length = len →
      leftWs1.length + rightWs1.length = i1 →
      SortPartBuf sc1 len leftWs1 rightWs1 →
      leftWs1 = sortFilterLe BitVec.toNat piv.toNat (xs.take i1) →
      rightWs1 = sortFilterGt BitVec.toNat piv.toNat (xs.take i1) →
      BufReaches (promoteFn driftQuicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls
        (fun out m' =>
          ∃ (sc' leftWs' rightWs' : List (BitVec 64)),
            sc'.length = len ∧
            leftWs'.length + rightWs'.length = stopIdx ∧
            SortPartBuf sc' len leftWs' rightWs' ∧
            leftWs' = sortFilterLe BitVec.toNat piv.toNat (xs.take stopIdx) ∧
            rightWs' = sortFilterGt BitVec.toNat piv.toNat (xs.take stopIdx) ∧
            out = .jump 38
              [.int .w64 (ptr + BitVec.ofNat 64 (8 * stopIdx)),
               .int .w64 scratchPtr,
               .int .w64 ptr,
               .int .w64 (BitVec.ofNat 64 stopIdx),
               .int .w64 limitDec,
               .int .w64 (BitVec.ofNat 64 len),
               .int .w64 (BitVec.ofNat 64 leftWs'.length),
               .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * (len - stopIdx))),
               .int .w64 (BitVec.ofNat 64 (8 * pivIdx)),
               .int .w64 fp] [] ∧
            m' = [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc')])
        35
        [.int .w64 (ptr + BitVec.ofNat 64 (8 * i1)),
         .int .w64 scratchPtr,
         .int .w64 ptr,
         .int .w64 (BitVec.ofNat 64 stopIdx),
         .int .w64 limitDec,
         .int .w64 (BitVec.ofNat 64 len),
         .int .w64 (BitVec.ofNat 64 leftWs1.length),
         .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * (len - i1))),
         .int .w64 (BitVec.ofNat 64 (8 * pivIdx)),
         .int .w64 fp]
        []
        [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc1)] := by
    intro i1 sc1 leftWs1 rightWs1 hi1Le hSc1Len hSum1 hPart1 hL1 hR1
    buf_enter
    buf_pure 4
    buf_branch
    · rename_i hCond
      rw [bv64_ofNat_shl3 (by omega), bv64_uge_addr_ge (by omega)] at hCond
      have hi1Eq : i1 = stopIdx := by have := of_decide_eq_true hCond; omega
      subst hi1Eq
      apply BufReaches.done
      exact ⟨sc1, leftWs1, rightWs1, hSc1Len, hSum1, hPart1, hL1, hR1, rfl, rfl⟩
    · rename_i hCond
      rw [bv64_ofNat_shl3 (by omega), bv64_uge_addr_ge (by omega)] at hCond
      have hi1Lt : i1 < stopIdx := by
        have := of_decide_eq_false (Bool.eq_false_iff.mpr hCond); omega
      rw [bv64_ofNat_shl3 (by omega)]
      buf_enter
      buf_pure 1
      buf_load 0
      · exact bufCell_read_u64List_addr ptr _ .full xs (i := pivIdx) rfl hPivLt hBound
      buf_br
      exact part_b37_scalar_le symAddr ab tls ptr scratchPtr xs pivIdx stopIdx limitDec fp
        hStopLe hPivLt hPtrNoWrap hBound i1 hi1Lt sc1 leftWs1 rightWs1 hSc1Len hSum1 hPart1 hL1 hR1
  buf_enter
  buf_pure 9
  have hSub3 := bv64_sub3_csel stopIdx (by omega)
  have hShlEnd4 : BitVec.ofNat 64 (stopIdx - 3) <<< 3 = BitVec.ofNat 64 (8 * (stopIdx - 3)) :=
    bv64_ofNat_shl3 (by omega)
  rw [hSub3, hShlEnd4]
  buf_branch
  · rename_i _
    exact hB35 i0 sc0 leftWs0 rightWs0 hLe hSc0Len hSum0 hPart0 hLeftEq0 hRightEq0
  · rename_i hCond
    rw [bv64_uge_addr_ge (by omega)] at hCond
    have hi0Lt : i0 < stopIdx - 3 := by
      have := of_decide_eq_false (Bool.eq_false_iff.mpr hCond); omega
    buf_enter
    buf_pure 1
    buf_load 0
    · exact bufCell_read_u64List_addr ptr _ .full xs (i := pivIdx) rfl hPivLt hBound
    buf_br
    refine bufReaches_bind (part_b34_unroll4_le symAddr ab tls ptr scratchPtr xs pivIdx stopIdx
      limitDec fp hStopLe hPivLt hPtrNoWrap hBound i0 hi0Lt sc0 leftWs0 rightWs0
      hSc0Len hSum0 hPart0 hLeftEq0 hRightEq0)
      (fun _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, hOut, _⟩ => by cases hOut) ?_
    rintro nb nvs nrs m' ⟨i1, sc1, l1, r1, _, hi1Le, hSc1Len, hSum1, hPart1, hL1, hR1, hOut, hM'⟩
    cases hOut; subst hM'
    exact hB35 i1 sc1 l1 r1 hi1Le hSc1Len hSum1 hPart1 hL1 hR1

/-- Full 2-pass equal-ancestor stable partition `B31..B39 → B40`. -/
private theorem part_b31_partition_le
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ptr scratchPtr : BitVec 64) (xs sc0 : List (BitVec 64))
    (pivIdx : Nat) (limitDec fp : BitVec 64)
    (hPivLt : pivIdx < xs.length) (hSc0Len : sc0.length = xs.length)
    (hPtrNoWrap : ptr.toNat + 8 * xs.length < 2 ^ 64)
    (hBound : 8 * xs.length ≤ 2 ^ 64) :
    let len := xs.length
    let piv := xs[pivIdx]
    let leftWs := sortFilterLe BitVec.toNat piv.toNat xs
    let rightWs := sortFilterGt BitVec.toNat piv.toNat xs
    BufReaches (promoteFn driftQuicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls
      (fun out m' =>
        ∃ sc' : List (BitVec 64),
          sc'.length = len ∧
          SortPartBuf sc' len leftWs rightWs ∧
          out = .jump 40
            [.int .w64 scratchPtr,
             .int .w64 ptr,
             .int .w64 limitDec,
             .int .w64 (BitVec.ofNat 64 len),
             .int .w64 (BitVec.ofNat 64 leftWs.length),
             .int .w64 fp] [] ∧
          m' = [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc')])
      31
      [.int .w64 scratchPtr,
       .int .w64 ptr,
       .int .w64 (BitVec.ofNat 64 pivIdx),
       .int .w64 limitDec,
       .int .w64 (BitVec.ofNat 64 len),
       .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * len)),
       .int .w64 (BitVec.ofNat 64 (8 * pivIdx)),
       .int .w64 fp]
      []
      [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc0)] := by
  intro len piv leftWs rightWs
  have hLenDef : len = xs.length := rfl
  have hPivDef : piv = xs[pivIdx] := rfl
  buf_enter
  buf_pure 3
  buf_br
  have hPass1 := part_b32_pass_le symAddr ab tls ptr scratchPtr xs pivIdx pivIdx 0
    limitDec fp (Nat.zero_le _) (by omega) hPivLt hPtrNoWrap hBound sc0 [] []
    hSc0Len rfl (SortPartBuf.init (by omega)) (by simp [sortFilterLe]) (by simp [sortFilterGt])
  simp only [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, List.length_nil] at hPass1
  refine bufReaches_bind hPass1
    (fun _ _ _ ⟨_, _, _, _, _, _, _, _, hOut, _⟩ => by cases hOut) ?_
  rintro nb nvs nrs m' ⟨sc1, l1, r1, hSc1Len, hSum1, hPart1, hL1, hR1, hOut, hM'⟩
  cases hOut; subst hM'
  buf_enter
  buf_pure 1
  buf_branch
  · rename_i hCond1
    exfalso
    have hEq : pivIdx = xs.length := by
      have h := congrArg BitVec.toNat (of_decide_eq_true hCond1)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show pivIdx < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show xs.length < 2 ^ 64 by omega)] at h
      exact h
    omega
  · -- B39: push `xs[pivIdx]` to LEFT (`l1.length`), set `stopIdx := len`, loop back to B32
    rename_i _
    buf_enter
    buf_pure 2
    buf_load 0
    · exact bufCell_read_u64List_addr ptr _ .full xs (i := pivIdx) rfl hPivLt hBound
    buf_pure 5
    buf_store 1
    · have hShl : BitVec.ofNat 64 l1.length <<< 3 = BitVec.ofNat 64 (8 * l1.length) :=
        bv64_ofNat_shl3 (by omega)
      rw [hShl]
      exact bufCell_write_u64List_addr scratchPtr _ sc1 (i := l1.length) piv rfl (by omega) (by omega)
    buf_pure 4
    buf_br
    let sc2 := sc1.set l1.length piv
    let l2 := l1 ++ [piv]
    have hP2 : SortPartBuf sc2 len l2 r1 := SortPartBuf.pushLeft hPart1 (by omega) piv
    have hL2 : l2 = sortFilterLe BitVec.toNat piv.toNat (xs.take (pivIdx + 1)) := by
      rw [sortFilterLe_take_succ hPivLt]; simp [l2, hL1, piv]
    have hR2 : r1 = sortFilterGt BitVec.toNat piv.toNat (xs.take (pivIdx + 1)) := by
      rw [sortFilterGt_take_succ hPivLt]; simp [hR1, piv]
    have hCurNext : (ptr + BitVec.ofNat 64 (8 * pivIdx)) + 8#64 = ptr + BitVec.ofNat 64 (8 * (pivIdx + 1)) :=
      bv64_add_ofNat_mul8_step ptr pivIdx 1
    have hRBaseNext : (scratchPtr + BitVec.ofNat 64 (8 * (len - pivIdx))) - 8#64 =
        scratchPtr + BitVec.ofNat 64 (8 * (len - (pivIdx + 1))) := by
      have h := bv64_sub_mul8_step scratchPtr (len - pivIdx) 1 (by omega)
      simpa [Nat.sub_sub] using h
    have hL2LenBv : BitVec.ofNat 64 l1.length + 1#64 = BitVec.ofNat 64 l2.length := by
      simp [l2, BitVec.ofNat_add]
    rw [hCurNext, hRBaseNext, hL2LenBv]
    refine bufReaches_bind (part_b32_pass_le symAddr ab tls ptr scratchPtr xs pivIdx len (pivIdx + 1)
      limitDec fp (by omega) (Nat.le_refl _) hPivLt hPtrNoWrap hBound sc2 l2 r1
      (by simp [sc2, hSc1Len]) (by simp [l2]; omega) hP2 hL2 hR2)
      (fun _ _ _ ⟨_, _, _, _, _, _, _, _, hOut, _⟩ => by cases hOut) ?_
    rintro nb nvs nrs m' ⟨sc3, l3, r3, hSc3Len, hSum3, hPart3, hL3, hR3, hOut, hM'⟩
    cases hOut; subst hM'
    buf_enter
    buf_pure 1
    buf_branch
    · rename_i _
      apply BufReaches.done
      rw [List.take_of_length_le (Nat.le_refl _)] at hL3 hR3
      subst hL3; subst hR3
      exact ⟨sc3, hSc3Len, hPart3, rfl, rfl⟩
    · rename_i hCond2
      exfalso; exact hCond2 (by simp [hLenDef])

/-! ## 6. Reverse Copy (`B41..B42 → B43`) for Equal-Ancestor Partition -/

private theorem part_b41_revcopy
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (ptr scratchPtr : BitVec 64) (xs sc leftWs rightWs : List (BitVec 64))
    (limitDec fp : BitVec 64)
    (hXsLen : xs.length = leftWs.length + rightWs.length)
    (hXsLeft : xs.take leftWs.length = leftWs)
    (hScLen : sc.length = xs.length)
    (hPart : SortPartBuf sc xs.length leftWs rightWs)
    (hRightPos : 1 ≤ rightWs.length)
    (hBound : 8 * xs.length < 2 ^ 64) :
    let len := xs.length
    let left := leftWs.length
    BufReaches (promoteFn driftQuicksortU64_l2 Mem2RegPlan.empty) symAddr ab tls
      (fun out m' =>
        out = .jump 43
          [.int .w64 scratchPtr,
           .int .w64 (ptr + BitVec.ofNat 64 (8 * left)),
           .int .w64 (BitVec.ofNat 64 rightWs.length),
           .int .w64 limitDec,
           .int .w64 (BitVec.ofNat 64 len),
           .int .w64 (BitVec.ofNat 64 left),
           .int .w64 fp] [] ∧
        m' = [.init ptr .full (u64ListBytes (leftWs ++ rightWs)),
              .init scratchPtr .full (u64ListBytes sc)])
      41
      [.int .w64 scratchPtr,
       .int .w64 ptr,
       .int .w64 (BitVec.ofNat 64 rightWs.length),
       .int .w64 limitDec,
       .int .w64 (BitVec.ofNat 64 len),
       .int .w64 (BitVec.ofNat 64 left),
       .int .w64 fp]
      []
      [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc)] := by
  intro len left
  have hLenDef : len = xs.length := rfl
  have hLeftDef : left = leftWs.length := rfl
  buf_enter
  buf_pure 7
  buf_br
  rw [bv64_ofNat_shl3 (by omega)]
  refine BufReaches.loop_nat 42
    (fun rem args rs m =>
      rs = [] ∧
      ∃ (k : Nat) (cur : List (BitVec 64)),
        rem = rightWs.length - k ∧ 0 < rem ∧ k < rightWs.length ∧
        cur.length = len ∧
        cur.take (left + k) = leftWs ++ rightWs.take k ∧
        args =
          [.int .w64 (BitVec.ofNat 64 (len - k)),
           .int .w64 (ptr + BitVec.ofNat 64 (8 * (left + k))),
           .int .w64 (scratchPtr - 8#64),
           .int .w64 scratchPtr,
           .int .w64 (ptr + BitVec.ofNat 64 (8 * left)),
           .int .w64 (BitVec.ofNat 64 rightWs.length),
           .int .w64 limitDec,
           .int .w64 (BitVec.ofNat 64 len),
           .int .w64 (BitVec.ofNat 64 left),
           .int .w64 fp] ∧
        m = [.init ptr .full (u64ListBytes cur), .init scratchPtr .full (u64ListBytes sc)])
    _ ?_ rightWs.length _ _ _ ⟨rfl, 0, xs, by omega, by omega, by omega, rfl, by simpa using hXsLeft, by simp, rfl⟩
  rintro rem _ _ _ ih ⟨rfl, k, cur, hRem, hRemPos, hkLt, hCurLen, hCurTake, rfl, rfl⟩
  let v := rightWs[k]'hkLt
  have hScAt : sc[len - 1 - k]'(by omega) = v := sortPartBuf_get_right hPart hkLt
  buf_enter
  buf_pure 3
  buf_load 1
  · have hAddr : (scratchPtr - 8#64) + (BitVec.ofNat 64 (len - k) <<< 3) =
        scratchPtr + BitVec.ofNat 64 (8 * (len - 1 - k)) := by
      rw [bv64_ofNat_shl3 (by omega), BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-8#64),
          ← BitVec.add_assoc, ← BitVec.sub_eq_add_neg]
      have h := bv64_sub_mul8_step scratchPtr (len - k) 1 (by omega)
      simpa [Nat.sub_sub, Nat.add_comm] using h
    have hR := bufCell_read_u64List_addr scratchPtr _ .full sc (i := len - 1 - k) hAddr (by omega) (by omega)
    rwa [hScAt] at hR
  buf_pure 5
  buf_store 0
  · exact bufCell_write_u64List_addr ptr _ cur (i := left + k) v rfl (by omega) (by omega)
  buf_pure 1
  have hIdxSub : BitVec.ofNat 64 (len - k) - 1#64 = BitVec.ofNat 64 (len - (k + 1)) := by
    have h := bv64_ofNat_sub_one (len - k) (by omega) (by omega)
    simpa [Nat.sub_sub] using h
  have hCurNext : (ptr + BitVec.ofNat 64 (8 * (left + k))) + 8#64 =
      ptr + BitVec.ofNat 64 (8 * (left + (k + 1))) :=
    bv64_add_ofNat_mul8_step ptr (left + k) 1
  have hCur1Take : (cur.set (left + k) v).take (left + (k + 1)) = leftWs ++ rightWs.take (k + 1) := by
    have h1 : left + (k + 1) = (left + k) + 1 := by omega
    rw [h1, List.take_succ_eq_append_getElem (by simp [hCurLen]; omega)]
    rw [List.getElem_set_self]
    have h2 : (cur.set (left + k) v).take (left + k) = cur.take (left + k) := by
      refine List.ext_getElem (by simp [hCurLen]) fun j hj _ => ?_
      simp [List.getElem_set_ne (show left + k ≠ j by simp [hCurLen] at hj; omega)]
    rw [h2, hCurTake, List.take_succ_eq_append_getElem hkLt, List.append_assoc]
  buf_branch
  · rename_i hCond
    rw [hIdxSub] at hCond
    have hk1Lt : k + 1 < rightWs.length := by
      have hNe : BitVec.ofNat 64 left ≠ BitVec.ofNat 64 (len - (k + 1)) := bne_iff_ne.mp hCond
      by_cases h : k + 1 < rightWs.length
      · exact h
      · exfalso; apply hNe; congr 1; omega
    refine ih (rightWs.length - (k + 1)) (by omega) _ _ _ ⟨rfl, k + 1, cur.set (left + k) v, rfl,
      by omega, hk1Lt, by simp [hCurLen], hCur1Take, ?_, rfl⟩
    rw [hIdxSub, hCurNext]
  · rename_i hCond
    rw [hIdxSub] at hCond
    have hk1Eq : k + 1 = rightWs.length := by
      have hEq : BitVec.ofNat 64 left = BitVec.ofNat 64 (len - (k + 1)) :=
        bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hCond)
      have hToNat := congrArg BitVec.toNat hEq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show left < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show len - (k + 1) < 2 ^ 64 by omega)] at hToNat
      omega
    have hFinal : cur.set (left + k) v = leftWs ++ rightWs := by
      have hT := hCur1Take
      rw [hk1Eq, List.take_of_length_le (Nat.le_refl _)] at hT
      have hEqLen : left + rightWs.length = (cur.set (left + k) v).length := by simp [hCurLen]; omega
      rwa [hEqLen, List.take_of_length_le (Nat.le_refl _)] at hT
    apply BufReaches.done
    rw [hFinal]
    exact ⟨rfl, rfl⟩

/-! ## 7. Public Tier-0 Partition Drivers (`B30`, `B13`, `B8`) -/

private theorem bv64_shr3_mul8 {n : Nat} (hBound : 8 * n < 2 ^ 64) :
    BitVec.ofNat 64 (8 * n) >>> 3 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hBound, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bv64_zext32_sub1 {n : Nat} (hPos : 1 ≤ n) (hLt : n < 2 ^ 32) :
    ((BitVec.ofNat 64 n).truncate 32 - 1#32).zeroExtend 64 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate, BitVec.zeroExtend]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt hLt, Nat.mod_eq_of_lt (show 1 < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show n - 1 < 2 ^ 64 by omega)]
  omega

private theorem bv64_fp_sub8 (base : BitVec 64) :
    (base + 32#64) + 0xfffffffffffffff8#64 = base + 24#64 := by
  have hNeg : (0xfffffffffffffff8#64 : BitVec 64) = -8#64 := by decide
  rw [hNeg, BitVec.add_assoc]
  have h24 : (32#64 : BitVec 64) + (-8#64) = 24#64 := by decide
  rw [h24]

private theorem ptsToU64_to_uninit (addr : BitVec 64) (v : BitVec 64) :
    ptsToU64 addr .full v ⊢ |==> ptsToUninit addr 8 := by
  have h := ptsTo_u64List_to_uninit addr [v]
  simpa [u64ListBytes, ptsToU64] using h

private theorem elimBupd_wpOps_of_load
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {d : Nat} {ab : AllocaId → BitVec 64} {k : List Val → SepProp} :
    ∀ (ops : List Op) (env : List Val), opsAbsorbsUninitLoad ops = true →
      AtomSep.IPM.ElimBupd
        (wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit ops env k)
  | [], _, h => by simp [opsAbsorbsUninitLoad] at h
  | op :: rest, env, h => by
      cases op with
      | pure pop args =>
          exact @ProofLib.Core.V5.instElimBupdWpOpsPure SepProp
            (progArchN arm64V4Arch .erased P ext cfg onExit d) ext cfg ab onExit pop args rest env k
            (elimBupd_wpOps_of_load rest _ h)
      | load w a =>
          exact @ProofLib.Core.V5.instElimBupdWpOpsLoad SepProp
            (progArchN arm64V4Arch .erased P ext cfg onExit d) ext cfg ab onExit w a rest env k
      | call sym cc args =>
          exact @ProofLib.Core.V5.instElimBupdWpOpsProgCallN SepProp arm64V4Arch P ext cfg ab onExit d
            sym cc args rest env k inferInstance
      | _ => simp [opsAbsorbsUninitLoad] at h

private theorem elimBupd_wpOps_pure
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {d : Nat} {ab : AllocaId → BitVec 64} {k : List Val → SepProp}
    (hk : ∀ env, AtomSep.IPM.ElimBupd (k env)) :
    ∀ (ops : List Op) (env : List Val), (ops.all fun | .pure _ _ => true | _ => false) = true →
      AtomSep.IPM.ElimBupd
        (wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit ops env k)
  | [], env, _ => hk env
  | op :: rest, env, h => by
      cases op with
      | pure pop args =>
          simp only [List.all_cons, Bool.true_and] at h
          exact @ProofLib.Core.V5.instElimBupdWpOpsPure SepProp
            (progArchN arm64V4Arch .erased P ext cfg onExit d) ext cfg ab onExit pop args rest env k
            (elimBupd_wpOps_pure hk rest _ h)
      | _ => simp at h

private theorem wpBlockTerm_bupd_of_load
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {d : Nat} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp} {blkId : BlockId} {args : List Val}
    (hOk : (match fn.blocks[blkId]? with
            | some blk => opsAbsorbsUninitLoad blk.ops
            | none => false) = true) :
    (|==> wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg fn ab
      post tailPost onExit blkId args) ⊢
    wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg fn ab
      post tailPost onExit blkId args := by
  have hStepEq := wpBlockTerm_eq_step (progArchN arm64V4Arch .erased P ext cfg onExit d)
    .erased ext cfg fn ab post tailPost onExit blkId args
  cases hBlk : fn.blocks[blkId]? with
  | none => simp [hBlk] at hOk
  | some blk =>
      simp only [hBlk] at hOk
      rw [hStepEq]
      dsimp only [wpBlockStep]
      rw [hBlk]
      dsimp only
      rw [(progArchN arm64V4Arch .erased P ext cfg onExit d).emitLeak_erased,
          (progArchN arm64V4Arch .erased P ext cfg onExit d).logic.emp_sepConj]
      exact (elimBupd_wpOps_of_load blk.ops args.reverse hOk).elim_bupd

private theorem wpBlockTerm_bupd_of_pure_term
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {d : Nat} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp} {blkId : BlockId} {args : List Val}
    {blk : V4Block} (hBlk : fn.blocks[blkId]? = some blk)
    (hPure : (blk.ops.all fun | .pure _ _ => true | _ => false) = true)
    (hTerm : ∀ env, AtomSep.IPM.ElimBupd
      (wpTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext blkId
        (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
          fn ab post tailPost onExit) post tailPost blk.term env)) :
    (|==> wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg fn ab
      post tailPost onExit blkId args) ⊢
    wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg fn ab
      post tailPost onExit blkId args := by
  rw [wpBlockTerm_eq_step (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
    fn ab post tailPost onExit blkId args]
  dsimp only [wpBlockStep]
  rw [hBlk]
  dsimp only
  rw [(progArchN arm64V4Arch .erased P ext cfg onExit d).emitLeak_erased,
      (progArchN arm64V4Arch .erased P ext cfg onExit d).logic.emp_sepConj]
  exact (elimBupd_wpOps_pure hTerm blk.ops args.reverse hPure).elim_bupd

private theorem wpBlockTerm_bupd_b7
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {d : Nat} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp} {args : List Val} :
    (|==> wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
      driftQuicksortU64_l2 ab post tailPost onExit 7 args) ⊢
    wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
      driftQuicksortU64_l2 ab post tailPost onExit 7 args := by
  have h46 : ∀ a, AtomSep.IPM.ElimBupd (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d)
      .erased ext cfg driftQuicksortU64_l2 ab post tailPost onExit 46 a) :=
    fun _ => ⟨wpBlockTerm_bupd_of_load (by decide)⟩
  have h10 : ∀ a, AtomSep.IPM.ElimBupd (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d)
      .erased ext cfg driftQuicksortU64_l2 ab post tailPost onExit 10 a) :=
    fun _ => ⟨wpBlockTerm_bupd_of_load (by decide)⟩
  have h9 : ∀ a, AtomSep.IPM.ElimBupd (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d)
      .erased ext cfg driftQuicksortU64_l2 ab post tailPost onExit 9 a) :=
    fun _ => ⟨wpBlockTerm_bupd_of_load (by decide)⟩
  have h8 : ∀ a, AtomSep.IPM.ElimBupd (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d)
      .erased ext cfg driftQuicksortU64_l2 ab post tailPost onExit 8 a) := fun a =>
    ⟨wpBlockTerm_bupd_of_pure_term (blk := driftQuicksortU64_l2.blocks[8]'(by decide)) rfl (by decide)
      fun env => @ProofLib.Core.V5.instElimBupdWpTermCondBr SepProp _ _ _ _ _ _ _ _ _ _ _ env (h10 _) (h9 _)⟩
  exact wpBlockTerm_bupd_of_pure_term (blk := driftQuicksortU64_l2.blocks[7]'(by decide)) rfl (by decide)
    fun env => @ProofLib.Core.V5.instElimBupdWpTermCondBr SepProp _ _ _ _ _ _ _ _ _ _ _ env (h46 _) (h8 _)

private theorem wpBlockTerm_bupd_b1
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {d : Nat} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp} {args : List Val}
    (hPostBupd : ∀ vs, (|==> post vs) ⊢ post vs) :
    (|==> wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
      driftQuicksortU64_l2 ab post tailPost onExit 1 args) ⊢
    wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
      driftQuicksortU64_l2 ab post tailPost onExit 1 args := by
  have h76 : ∀ a, AtomSep.IPM.ElimBupd (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d)
      .erased ext cfg driftQuicksortU64_l2 ab post tailPost onExit 76 a) := fun a =>
    ⟨wpBlockTerm_bupd_of_pure_term (blk := driftQuicksortU64_l2.blocks[76]'(by decide)) rfl (by decide)
      fun _ => ⟨hPostBupd _⟩⟩
  have h2 : ∀ a, AtomSep.IPM.ElimBupd (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d)
      .erased ext cfg driftQuicksortU64_l2 ab post tailPost onExit 2 a) :=
    fun _ => ⟨wpBlockTerm_bupd_of_load (by decide)⟩
  exact wpBlockTerm_bupd_of_pure_term (blk := driftQuicksortU64_l2.blocks[1]'(by decide)) rfl (by decide)
    fun env => @ProofLib.Core.V5.instElimBupdWpTermCondBr SepProp _ _ _ _ _ _ _ _ _ _ _ env (h76 _) (h2 _)

private theorem driftQuicksortU64_eq_anc_part_wp_mat
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {d memcpyStack : Nat} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    (ptr scratchPtr cmpPtr : BitVec 64) (xs sc0 : List (BitVec 64))
    (pivIdx scLen limitDecNat : Nat) (pivVal : BitVec 64) (R : SepProp)
    (hLenPos : 1 ≤ xs.length) (hLenLt : xs.length < 2 ^ 30)
    (hPivLt : pivIdx < xs.length) (hSc0Len : sc0.length = xs.length)
    (hScCap : max xs.length 48 ≤ scLen) (hScBound : 8 * scLen ≤ 2 ^ 63)
    (hPtrNoWrap : ptr.toNat + 8 * xs.length < 2 ^ 64)
    (hScNoWrap : scratchPtr.toNat + 8 * xs.length < 2 ^ 64)
    (hAllGe : ∀ x ∈ xs, xs[pivIdx].toNat ≤ x.toNat)
    (hP2 : P.fns 2 = none) (hP3 : P.fns 3 = none)
    (hSort8 : ∀ ys, ext.calls 2 15 (V4CallSpec.ofCallSpecExact 15 3 0 (sort8StableU64Spec .full ys)))
    (hMemcpy : ∀ dstBs srcBs : List (BitVec 8),
      ext.calls 3 15 (V4CallSpec.ofCallSpecExact 15 3 0 (ipnsortMemcpySpec .full dstBs srcBs memcpyStack)))
    (hPostBupd : ∀ vs, (|==> post vs) ⊢ post vs)
    (hLoop : ∀ (ptr' : BitVec 64) (ys : List (BitVec 64)) (anc' : AncPivot 64) (ancPtr' : BitVec 64) (F' : SepProp),
      33 ≤ ys.length → ys.length < xs.length →
      (∀ zs : List (BitVec 64), StableSortedByKey BitVec.toNat ys zs →
        (|==> (ptsTo ptr' .full (u64ListBytes zs) ∗ ptsToUninit scratchPtr (8 * scLen) ∗
          ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
          ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
          ptsToUninit (ab 0 + 24#64) 8 ∗ ancPivotU64Res anc' ys ancPtr' ∗ F')) ⊢ post []) →
      (ptsTo ptr' .full (u64ListBytes ys) ∗ ptsToUninit scratchPtr (8 * scLen) ∗
        ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
        ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
        ptsToUninit (ab 0 + 24#64) 8 ∗ ancPivotU64Res anc' ys ancPtr' ∗ F') ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        driftQuicksortU64_l2 ab post tailPost onExit 7
        [.int .w64 scratchPtr, .int .w64 ptr', .int .w64 (BitVec.ofNat 64 limitDecNat),
         .int .w64 (BitVec.ofNat 64 ys.length), .int .w64 ancPtr', .int .w64 (ab 0 + 32#64)])
    (hRet : ∀ ys : List (BitVec 64), StableSortedByKey BitVec.toNat xs ys →
      (|==> (ptsTo ptr .full (u64ListBytes ys) ∗ ptsToUninit scratchPtr (8 * scLen) ∗
        ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
        ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
        ptsToUninit (ab 0 + 24#64) 8 ∗ R)) ⊢ post []) :
    (ptsTo ptr .full (u64ListBytes xs) ∗
     ptsTo scratchPtr .full (u64ListBytes sc0) ∗
     ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * xs.length)) (8 * (scLen - xs.length)) ∗
     ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
     ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
     ptsToU64 (ab 0 + 24#64) .full pivVal ∗ R) ⊢
    wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
      driftQuicksortU64_l2 ab post tailPost onExit 30
      [.int .w64 scratchPtr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 pivIdx),
       .int .w64 (BitVec.ofNat 64 limitDecNat), .int .w64 (BitVec.ofNat 64 xs.length),
       .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * xs.length)),
       .int .w64 (BitVec.ofNat 64 (8 * pivIdx)), .int .w64 (ab 0 + 32#64)] := by
  have hBound : 8 * xs.length ≤ 2 ^ 64 := by omega
  have hBoundLt : 8 * xs.length < 2 ^ 64 := by omega
  -- B30: load scratchCap from ab 0 + 16#64, check scLen < xs.length (false) -> B31
  prog_steps_block
  have hNotLt : (BitVec.ofNat 64 scLen).ult (BitVec.ofNat 64 xs.length) = false := by
    simp only [BitVec.ult, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show scLen < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show xs.length < 2 ^ 64 by omega)]
    exact decide_eq_false (by omega)
  simp only [hNotLt, Bool.false_eq_true, ↓reduceIte]
  -- B31..B39 -> B40 via part_b31_partition_le
  have hPart := part_b31_partition_le ext.symAddr ab cfg.tlsBase ptr scratchPtr xs sc0 pivIdx
    (BitVec.ofNat 64 limitDecNat) (ab 0 + 32#64) hPivLt hSc0Len hPtrNoWrap hBound
  refine Entails.trans
    (show _ ⊢ interpBufMem arm64V4Arch.logic
        [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc0)] ∗
        (ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * xs.length)) (8 * (scLen - xs.length)) ∗
         ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
         ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
         ptsToU64 (ab 0 + 24#64) .full pivVal ∗ R) by
      rw [interpBufMem_two_init]; sep_perm)
    (wpBlockTerm_of_bufReaches_empty hPart ?_ (fun _ _ _ ⟨_, _, _, hOut, _⟩ => by cases hOut))
  rintro nb nvs nrs m' ⟨sc1, hSc1Len, hPart1, hOut, hM'⟩
  cases hOut; subst hM'
  rw [interpBufMem_two_init]
  let piv := xs[pivIdx]'hPivLt
  let leftWs := sortFilterLe BitVec.toNat piv.toNat xs
  let rightWs := sortFilterGt BitVec.toNat piv.toNat xs
  have hSumLen : leftWs.length + rightWs.length = xs.length := sortFilterLe_gt_len piv.toNat xs
  have hLeftPos : 1 ≤ leftWs.length :=
    sortFilterLe_pos_of_mem (List.getElem_mem hPivLt) (Nat.le_refl _)
  -- B40: memcpy(ptr, scratchPtr, 8 * leftWs.length)
  prog_steps_block
  have hLeftDef : sortFilterLe BitVec.toNat xs[pivIdx].toNat xs = leftWs := rfl
  have hShlLeft : BitVec.ofNat 64 (sortFilterLe BitVec.toNat xs[pivIdx].toNat xs).length <<< 3 =
      BitVec.ofNat 64 (8 * leftWs.length) := by
    rw [hLeftDef]; exact bv64_ofNat_shl3 (by omega)
  have hTakeSc : sc1.take leftWs.length = leftWs := hPart1.2.2.1
  rw [u64Array_split_at ptr .full xs leftWs.length (by omega) hBound,
      u64Array_split_at scratchPtr .full sc1 leftWs.length (by omega) (by omega), hTakeSc, hShlLeft, hLeftDef]
  prog_ext_call! (hMemcpy (u64ListBytes (xs.take leftWs.length)) (u64ListBytes leftWs)) => _
  · dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [u64ListBytes_length, List.length_take, Nat.min_eq_left (by omega),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · rw [u64ListBytes_length, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  ·
    -- Reassemble ptr (leftWs ++ xs.drop leftWs.length) and scratchPtr (sc1)
    let xsMid := leftWs ++ xs.drop leftWs.length
    have hXsMidLen : xsMid.length = xs.length := by
      simp [xsMid, List.length_drop]; omega
    have hXsMidTake : xsMid.take leftWs.length = leftWs := by
      simp [xsMid]
    have hPtrJoin :
        (ptsTo ptr .full (u64ListBytes leftWs) ∗
         ptsTo (ptr + BitVec.ofNat 64 (8 * leftWs.length)) .full (u64ListBytes (xs.drop leftWs.length))) =
        ptsTo ptr .full (u64ListBytes xsMid) := by
      have h := u64Array_split_at ptr .full xsMid leftWs.length (by omega) (by omega)
      have hDrop : xsMid.drop leftWs.length = xs.drop leftWs.length := by simp [xsMid]
      rw [hXsMidTake, hDrop] at h
      exact h.symm
    have hScJoin :
        (ptsTo scratchPtr .full (u64ListBytes leftWs) ∗
         ptsTo (scratchPtr + BitVec.ofNat 64 (8 * leftWs.length)) .full (u64ListBytes (sc1.drop leftWs.length))) =
        ptsTo scratchPtr .full (u64ListBytes sc1) := by
      have h := u64Array_split_at scratchPtr .full sc1 leftWs.length (by omega) (by omega)
      rw [hTakeSc] at h
      exact h.symm
    -- Finish B40 ops and branch `xs.length == leftWs.length`
    prog_steps
    by_cases hAllLeft : xs.length = leftWs.length
    · have hCond : (BitVec.ofNat 64 xs.length == BitVec.ofNat 64 leftWs.length) = true := by
        rw [hAllLeft]; simp
      simp only [hCond, ↓reduceIte]
      -- B76: ret!
      prog_steps_block
      have hRightNil : rightWs = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hLeftEqXs : leftWs = xs := sortFilterLe_eq_self_of_gt_nil hRightNil
      have hXsMidEq : xsMid = leftWs := by
        simp [xsMid, List.drop_eq_nil_of_le (by omega : xs.length ≤ leftWs.length)]
      have hSorted : StableSortedByKey BitVec.toNat xs leftWs := by
        have h := StableSortedByKey.of_partition_le (key := BitVec.toNat) (xs := xs) (rs := [])
          piv.toNat hAllGe (by
            change StableSortedByKey BitVec.toNat rightWs []
            rw [hRightNil]; exact StableSortedByKey.nil)
        simpa [leftWs, sortFilterLe] using h
      refine Entails.trans ?_ (hRet leftWs hSorted)
      have hReclaimSc :
          (ptsTo scratchPtr .full (u64ListBytes sc1) ∗
           ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * xs.length)) (8 * (scLen - xs.length))) ⊢
          |==> ptsToUninit scratchPtr (8 * scLen) := by
        refine Entails.trans (sepConj_mono (ptsTo_u64List_to_uninit scratchPtr sc1) (Entails.refl _)) ?_
        rw [hSc1Len]
        refine Entails.trans (bupd_frame_r _ _) ?_
        refine bupd_mono ?_
        have hM := ptsToUninit_merge_ent scratchPtr (8 * xs.length) (8 * scLen) (by omega) (by omega)
        simpa [Nat.mul_sub] using hM
      have hReclaimPiv := ptsToU64_to_uninit (ab 0 + 24#64) pivVal
      refine Entails.trans
        (show _ ⊢ (ptsTo scratchPtr .full (u64ListBytes sc1) ∗
            ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * xs.length)) (8 * (scLen - xs.length))) ∗
           ptsToU64 (ab 0 + 24#64) .full pivVal ∗
           (ptsTo ptr .full (u64ListBytes xsMid) ∗
            ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
            ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗ R) by
          rw [← hPtrJoin, ← hScJoin]; sep_perm) ?_
      rw [hXsMidEq]
      refine Entails.trans (sepConj_mono hReclaimSc (sepConj_mono hReclaimPiv (Entails.refl _))) ?_
      refine Entails.trans (sepConj_mono (Entails.refl _) (bupd_frame_r _ _)) ?_
      refine Entails.trans (bupd_frame_r _ _) ?_
      refine Entails.trans (bupd_mono (bupd_frame_l _ _)) ?_
      refine Entails.trans (Entails.of_eq (bupd_trans _)) (bupd_mono (by sep_perm))
    · have hCond : (BitVec.ofNat 64 xs.length == BitVec.ofNat 64 leftWs.length) = false := by
        rw [beq_eq_false_iff_ne]
        intro hEq
        have hToNat := congrArg BitVec.toNat hEq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show xs.length < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show leftWs.length < 2 ^ 64 by omega)] at hToNat
        omega
      simp only [hCond, Bool.false_eq_true, ↓reduceIte]
      have hRightPos : 1 ≤ rightWs.length := by omega
      have hSubRight : BitVec.ofNat 64 xs.length - BitVec.ofNat 64 leftWs.length =
          BitVec.ofNat 64 rightWs.length := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (show xs.length < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show leftWs.length < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show rightWs.length < 2 ^ 64 by omega)]
        omega
      rw [hSubRight]
      -- B41..B42 -> B43 via part_b41_revcopy
      have hRev := part_b41_revcopy ext.symAddr ab cfg.tlsBase ptr scratchPtr xsMid sc1 leftWs rightWs
        (BitVec.ofNat 64 limitDecNat) (ab 0 + 32#64) (by omega) hXsMidTake (by omega)
        (by simpa [hXsMidLen] using hPart1) hRightPos (by omega)
      simp only [hXsMidLen] at hRev
      refine Entails.trans
        (show _ ⊢ interpBufMem arm64V4Arch.logic
            [.init ptr .full (u64ListBytes xsMid), .init scratchPtr .full (u64ListBytes sc1)] ∗
            (ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * xs.length)) (8 * (scLen - xs.length)) ∗
             ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
             ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
             ptsToU64 (ab 0 + 24#64) .full pivVal ∗ R) by
          rw [interpBufMem_two_init, ← hPtrJoin, ← hScJoin]; sep_perm)
        (wpBlockTerm_of_bufReaches_empty hRev ?_ (fun _ _ _ ⟨hOut, _⟩ => by cases hOut))
      rintro nb nvs nrs m' ⟨hOut, hM'⟩
      cases hOut; subst hM'
      rw [interpBufMem_two_init]
      -- B43: check xs.length < leftWs.length (false) -> B44
      prog_steps_block
      have hNotLt2 : (BitVec.ofNat 64 xs.length).ult (BitVec.ofNat 64 leftWs.length) = false := by
        simp only [BitVec.ult, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show xs.length < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show leftWs.length < 2 ^ 64 by omega)]
        exact decide_eq_false (by omega)
      simp only [hNotLt2, Bool.false_eq_true, ↓reduceIte]
      -- Split ptr into leftWs and rightWs, step B44, then absorb |==> at B7 or B1!
      have hPtrSplit :
          ptsTo ptr .full (u64ListBytes (leftWs ++ rightWs)) =
          (ptsTo ptr .full (u64ListBytes leftWs) ∗
           ptsTo (ptr + BitVec.ofNat 64 (8 * leftWs.length)) .full (u64ListBytes rightWs)) := by
        have h := u64Array_split_at ptr .full (leftWs ++ rightWs) leftWs.length (by simp) (by simp; omega)
        simpa using h
      have hReclaimSc :
          (ptsTo scratchPtr .full (u64ListBytes sc1) ∗
           ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * xs.length)) (8 * (scLen - xs.length))) ⊢
          |==> ptsToUninit scratchPtr (8 * scLen) := by
        refine Entails.trans (sepConj_mono (ptsTo_u64List_to_uninit scratchPtr sc1) (Entails.refl _)) ?_
        rw [hSc1Len]
        refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
        have hM := ptsToUninit_merge_ent scratchPtr (8 * xs.length) (8 * scLen) (by omega) (by omega)
        simpa [Nat.mul_sub] using hM
      have hReclaimPiv := ptsToU64_to_uninit (ab 0 + 24#64) pivVal
      have hReclaimBoth :
          ((ptsTo ptr .full (u64ListBytes (leftWs ++ rightWs)) ∗ ptsTo scratchPtr .full (u64ListBytes sc1)) ∗
           ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * xs.length)) (8 * (scLen - xs.length)) ∗
           ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
           ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
           ptsToU64 (ab 0 + 24#64) .full pivVal ∗ R) ⊢
          |==> (ptsTo (ptr + BitVec.ofNat 64 (8 * leftWs.length)) .full (u64ListBytes rightWs) ∗
            ptsToUninit scratchPtr (8 * scLen) ∗
            ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
            ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
            ptsToUninit (ab 0 + 24#64) 8 ∗
            ptsTo ptr .full (u64ListBytes leftWs) ∗ R) := by
        refine Entails.trans
          (show _ ⊢ (ptsTo scratchPtr .full (u64ListBytes sc1) ∗
              ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * xs.length)) (8 * (scLen - xs.length))) ∗
             ptsToU64 (ab 0 + 24#64) .full pivVal ∗
             (ptsTo (ptr + BitVec.ofNat 64 (8 * leftWs.length)) .full (u64ListBytes rightWs) ∗
              ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
              ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
              ptsTo ptr .full (u64ListBytes leftWs) ∗ R) by
            rw [hPtrSplit]; sep_perm) ?_
        refine Entails.trans (sepConj_mono hReclaimSc (sepConj_mono hReclaimPiv (Entails.refl _))) ?_
        refine Entails.trans (sepConj_mono (Entails.refl _) (bupd_frame_r _ _)) ?_
        refine Entails.trans (bupd_frame_r _ _) ?_
        refine Entails.trans (bupd_mono (bupd_frame_l _ _)) ?_
        refine Entails.trans (Entails.of_eq (bupd_trans _)) (bupd_mono (by sep_perm))
      -- Step B44: branch rightWs.length ≥ 33 -> B6 -> B7 vs B45 -> B1
      prog_steps_block
      by_cases hBig : 33 ≤ rightWs.length
      · have hCond : (33#64).ule (BitVec.ofNat 64 rightWs.length) = true := by
          simp only [BitVec.ule, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show rightWs.length < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show 33 < 2 ^ 64 by omega)]
          exact decide_eq_true hBig
        simp only [hCond, ↓reduceIte]
        -- B6 -> B7, then absorb |==> at B7!
        prog_steps_block
        refine Entails.trans hReclaimBoth (Entails.trans (bupd_mono ?_) wpBlockTerm_bupd_b7)
        refine Entails.trans ?_
          (hLoop (ptr + BitVec.ofNat 64 (8 * leftWs.length)) rightWs none 0#64
            (ptsTo ptr .full (u64ListBytes leftWs) ∗ R) hBig (by omega) ?_)
        · simp only [ancPivotU64Res]
          refine Entails.trans ?_ (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
            (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
              (sepConj_mono (Entails.refl _) (pure_sepConj_intro_left trivial (Entails.refl _)))))))
          sep_perm
        · intro rightSorted hRightSorted
          have hFullSorted : StableSortedByKey BitVec.toNat xs (leftWs ++ rightSorted) := by
            have h := StableSortedByKey.of_partition_le (key := BitVec.toNat) (xs := xs) (rs := rightSorted)
              piv.toNat hAllGe (by simpa [rightWs, sortFilterGt] using hRightSorted)
            simpa [leftWs, sortFilterLe] using h
          refine Entails.trans ?_ (hRet (leftWs ++ rightSorted) hFullSorted)
          refine bupd_mono ?_
          have hRLen : rightSorted.length = rightWs.length := hRightSorted.1.length_eq
          have hJoin :
              (ptsTo ptr .full (u64ListBytes leftWs) ∗
               ptsTo (ptr + BitVec.ofNat 64 (8 * leftWs.length)) .full (u64ListBytes rightSorted)) =
              ptsTo ptr .full (u64ListBytes (leftWs ++ rightSorted)) := by
            have h := u64Array_split_at ptr .full (leftWs ++ rightSorted) leftWs.length (by simp) (by simp; omega)
            simpa using h.symm
          rw [← hJoin]
          simp only [ancPivotU64Res]
          refine Entails.trans (show _ ⊢ ⌜True⌝ ∗
              (ptsTo ptr .full (u64ListBytes leftWs) ∗
               ptsTo (ptr + BitVec.ofNat 64 (8 * leftWs.length)) .full (u64ListBytes rightSorted) ∗
               ptsToUninit scratchPtr (8 * scLen) ∗
               ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
               ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
               ptsToUninit (ab 0 + 24#64) 8 ∗ R) by sep_perm)
            (pure_sepConj_elim_left fun _ => by sep_perm)
      · have hSmall : rightWs.length ≤ 32 := by omega
        have hCond : (33#64).ule (BitVec.ofNat 64 rightWs.length) = false := by
          simp only [BitVec.ule, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show rightWs.length < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show 33 < 2 ^ 64 by omega)]
          exact decide_eq_false (by omega)
        simp only [hCond, Bool.false_eq_true, ↓reduceIte]
        -- B45 -> B1, then absorb |==> at B1!
        prog_steps_block
        refine Entails.trans hReclaimBoth (Entails.trans (bupd_mono ?_) (wpBlockTerm_bupd_b1 hPostBupd))
        refine Entails.trans (by sep_perm)
          (driftQuicksortU64_small_sort_wp (ptr + BitVec.ofNat 64 (8 * leftWs.length)) scratchPtr
            rightWs scLen (ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
              ptsToUninit (ab 0 + 24#64) 8 ∗ ptsTo ptr .full (u64ListBytes leftWs) ∗ R)
            hSmall (fun _ => by omega) hScBound hP2 hSort8 ?_)
        intro rightSorted hRightSorted
        have hFullSorted : StableSortedByKey BitVec.toNat xs (leftWs ++ rightSorted) := by
          have h := StableSortedByKey.of_partition_le (key := BitVec.toNat) (xs := xs) (rs := rightSorted)
            piv.toNat hAllGe (by simpa [rightWs, sortFilterGt] using hRightSorted)
          simpa [leftWs, sortFilterLe] using h
        refine Entails.trans ?_ (hRet (leftWs ++ rightSorted) hFullSorted)
        refine bupd_mono ?_
        have hRLen : rightSorted.length = rightWs.length := hRightSorted.1.length_eq
        have hJoin :
            (ptsTo ptr .full (u64ListBytes leftWs) ∗
             ptsTo (ptr + BitVec.ofNat 64 (8 * leftWs.length)) .full (u64ListBytes rightSorted)) =
            ptsTo ptr .full (u64ListBytes (leftWs ++ rightSorted)) := by
          have h := u64Array_split_at ptr .full (leftWs ++ rightSorted) leftWs.length (by simp) (by simp; omega)
          simpa using h.symm
        rw [← hJoin]; sep_perm

private theorem driftQuicksortU64_normal_part_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {d memcpyStack : Nat} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    (ptr scratchPtr cmpPtr : BitVec 64) (xs : List (BitVec 64))
    (anc : AncPivot 64) (ancPtr : BitVec 64)
    (pivIdx scLen limitDecNat : Nat) (R : SepProp)
    (hLenPos : 1 ≤ xs.length) (hLenLt : xs.length < 2 ^ 30)
    (hPivLt : pivIdx < xs.length)
    (hLimitDecLt : limitDecNat < 2 ^ 32)
    (hScCap : max xs.length 48 ≤ scLen) (hScBound : 8 * scLen ≤ 2 ^ 63)
    (hP2 : P.fns 2 = none) (hP3 : P.fns 3 = none)
    (hSort8 : ∀ ys, ext.calls 2 15 (V4CallSpec.ofCallSpecExact 15 3 0 (sort8StableU64Spec .full ys)))
    (hMemcpy : ∀ dstBs srcBs : List (BitVec 8),
      ext.calls 3 15 (V4CallSpec.ofCallSpecExact 15 3 0 (ipnsortMemcpySpec .full dstBs srcBs memcpyStack)))
    (hRecCall : ∀ (ptrR : BitVec 64) (rightWs : List (BitVec 64)) (piv : BitVec 64),
      rightWs.length < xs.length →
      (∀ x ∈ rightWs, piv.toNat ≤ x.toNat) →
      (ptsTo ptrR .full (u64ListBytes rightWs) ∗
       ptsToUninit scratchPtr (8 * scLen) ∗
       ptsToU64 (ab 0 + 24#64) .full piv) ⊢
      wpProgCallN arm64V4Arch .erased P ext cfg onExit d 0 35
        [.int .w64 ptrR, .int .w64 (BitVec.ofNat 64 rightWs.length),
         .int .w64 scratchPtr, .int .w64 (BitVec.ofNat 64 scLen),
         .int .w64 (BitVec.ofNat 64 limitDecNat), .int .w64 (ab 0 + 24#64), .int .w64 cmpPtr]
        (fun rets =>
          ⌜rets = []⌝ ∗
          ∃ₛ rightSorted : List (BitVec 64),
            ⌜StableSortedByKey BitVec.toNat rightWs rightSorted⌝ ∗
            ptsTo ptrR .full (u64ListBytes rightSorted) ∗
            ptsToUninit scratchPtr (8 * scLen) ∗
            ptsToU64 (ab 0 + 24#64) .full piv))
    (hPostBupd : ∀ vs, (|==> post vs) ⊢ post vs)
    (hLoop : ∀ (ptr' : BitVec 64) (ys : List (BitVec 64)) (anc' : AncPivot 64) (ancPtr' : BitVec 64) (F' : SepProp),
      33 ≤ ys.length → ys.length < xs.length →
      (∀ zs : List (BitVec 64), StableSortedByKey BitVec.toNat ys zs →
        (|==> (ptsTo ptr' .full (u64ListBytes zs) ∗ ptsToUninit scratchPtr (8 * scLen) ∗
          ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
          ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
          ptsToUninit (ab 0 + 24#64) 8 ∗ ancPivotU64Res anc' ys ancPtr' ∗ F')) ⊢ post []) →
      (ptsTo ptr' .full (u64ListBytes ys) ∗ ptsToUninit scratchPtr (8 * scLen) ∗
        ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
        ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
        ptsToUninit (ab 0 + 24#64) 8 ∗ ancPivotU64Res anc' ys ancPtr' ∗ F') ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        driftQuicksortU64_l2 ab post tailPost onExit 7
        [.int .w64 scratchPtr, .int .w64 ptr', .int .w64 (BitVec.ofNat 64 limitDecNat),
         .int .w64 (BitVec.ofNat 64 ys.length), .int .w64 ancPtr', .int .w64 (ab 0 + 32#64)])
    (hRet : ∀ ys : List (BitVec 64), StableSortedByKey BitVec.toNat xs ys →
      (|==> (ptsTo ptr .full (u64ListBytes ys) ∗ ptsToUninit scratchPtr (8 * scLen) ∗
        ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
        ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
        ptsToUninit (ab 0 + 24#64) 8 ∗ ancPivotU64Res anc xs ancPtr ∗ R)) ⊢ post []) :
    (ptsTo ptr .full (u64ListBytes xs) ∗
     ptsToUninit scratchPtr (8 * scLen) ∗
     ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
     ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
     ptsToU64 (ab 0 + 24#64) .full (xs[pivIdx]'hPivLt) ∗
     ancPivotU64Res anc xs ancPtr ∗ R) ⊢
    wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
      driftQuicksortU64_l2 ab post tailPost onExit 13
      [.int .w64 scratchPtr, .int .w64 ptr, .int .w64 (scratchPtr - 8#64),
       .int .w64 (BitVec.ofNat 64 pivIdx), .int .w64 (BitVec.ofNat 64 limitDecNat),
       .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 ancPtr,
       .int .w64 (scratchPtr + BitVec.ofNat 64 (8 * xs.length)),
       .int .w64 (BitVec.ofNat 64 (8 * pivIdx)), .int .w64 (ab 0 + 32#64)] := by
  have hBound : 8 * xs.length ≤ 2 ^ 64 := by omega
  have hBoundLt : 8 * xs.length < 2 ^ 64 := by omega
  have hXsNe : xs ≠ [] := by intro h; subst h; simp at hLenPos
  -- Extract VA bounds for ptr and scratchPtr
  refine Entails.trans (sepConj_mono (ptsTo_u64List_extract_va_bound ptr .full xs hXsNe)
    (sepConj_mono (ptsToUninit_extract_va_bound scratchPtr (8 * scLen) (by omega)) (Entails.refl _))) ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hPtrVa => ?_
  refine Entails.trans (show _ ⊢ ⌜scratchPtr.toNat + 8 * scLen ≤ USER_VA_LIMIT⌝ ∗
      (ptsTo ptr .full (u64ListBytes xs) ∗ ptsToUninit scratchPtr (8 * scLen) ∗
       ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗ ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
       ptsToU64 (ab 0 + 24#64) .full (xs[pivIdx]'hPivLt) ∗ ancPivotU64Res anc xs ancPtr ∗ R) by sep_perm)
    (pure_sepConj_elim_left fun hScVa => ?_)
  have hPtrNoWrap : ptr.toNat + 8 * xs.length < 2 ^ 64 := by unfold USER_VA_LIMIT at hPtrVa; omega
  have hScNoWrap : scratchPtr.toNat + 8 * xs.length < 2 ^ 64 := by unfold USER_VA_LIMIT at hScVa; omega
  -- Split scratchPtr at 8 * xs.length and materialize sc0 at B13 (which starts with pure; load!)
  have hScSplit : ptsToUninit scratchPtr (8 * scLen) ⊢
      ptsToUninit scratchPtr (8 * xs.length) ∗
      ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * xs.length)) (8 * (scLen - xs.length)) := by
    have h := ptsToUninit_split_ent scratchPtr (8 * xs.length) (8 * scLen) (by omega) (by omega)
    simpa [Nat.mul_sub] using h
  refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono hScSplit (Entails.refl _))) ?_
  refine Entails.trans (show _ ⊢ ptsToUninit scratchPtr (8 * xs.length) ∗
      (ptsTo ptr .full (u64ListBytes xs) ∗
       ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * xs.length)) (8 * (scLen - xs.length)) ∗
       ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
       ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
       ptsToU64 (ab 0 + 24#64) .full (xs[pivIdx]'hPivLt) ∗
       ancPivotU64Res anc xs ancPtr ∗ R) by sep_perm)
    (wpBlockTerm_elimUninit_u64List (by decide) fun sc0 hSc0Len => ?_)
  -- B13: load scratchCap from ab 0 + 16#64, check scLen < xs.length (false) -> B14
  prog_steps_block
  have hNotLt : (BitVec.ofNat 64 scLen).ult (BitVec.ofNat 64 xs.length) = false := by
    simp only [BitVec.ult, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show scLen < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show xs.length < 2 ^ 64 by omega)]
    exact decide_eq_false (by omega)
  simp only [hNotLt, Bool.false_eq_true, ↓reduceIte]
  -- B14..B22 -> B23 via part_b14_partition_lt
  have hPart := part_b14_partition_lt ext.symAddr ab cfg.tlsBase ptr scratchPtr xs sc0 pivIdx
    (BitVec.ofNat 64 limitDecNat) ancPtr (ab 0 + 32#64) hPivLt hSc0Len hPtrNoWrap hBound
  refine Entails.trans
    (show _ ⊢ interpBufMem arm64V4Arch.logic
        [.init ptr .full (u64ListBytes xs), .init scratchPtr .full (u64ListBytes sc0)] ∗
        (ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * xs.length)) (8 * (scLen - xs.length)) ∗
         ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
         ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
         ptsToU64 (ab 0 + 24#64) .full (xs[pivIdx]'hPivLt) ∗
         ancPivotU64Res anc xs ancPtr ∗ R) by
      rw [interpBufMem_two_init]; sep_perm)
    (wpBlockTerm_of_bufReaches_empty hPart ?_ (fun _ _ _ ⟨_, _, _, hOut, _⟩ => by cases hOut))
  rintro nb nvs nrs m' ⟨sc1, hSc1Len, hPart1, hOut, hM'⟩
  cases hOut; subst hM'
  rw [interpBufMem_two_init]
  let piv := xs[pivIdx]'hPivLt
  let leftWs := sortFilterLt BitVec.toNat piv.toNat xs
  let rightWs := sortFilterGe BitVec.toNat piv.toNat xs
  have hSumLen : leftWs.length + rightWs.length = xs.length := sortFilterLt_ge_len piv.toNat xs
  have hRightPos : 1 ≤ rightWs.length :=
    sortFilterGe_pos_of_mem (List.getElem_mem hPivLt) (Nat.le_refl _)
  -- B23: memcpy(ptr, scratchPtr, 8 * leftWs.length)
  prog_steps_block
  have hLeftDef : sortFilterLt BitVec.toNat xs[pivIdx].toNat xs = leftWs := rfl
  have hShlLeft : BitVec.ofNat 64 (sortFilterLt BitVec.toNat xs[pivIdx].toNat xs).length <<< 3 =
      BitVec.ofNat 64 (8 * leftWs.length) := by
    rw [hLeftDef]; exact bv64_ofNat_shl3 (by omega)
  have hTakeSc : sc1.take leftWs.length = leftWs := hPart1.2.2.1
  rw [u64Array_split_at ptr .full xs leftWs.length (by omega) hBound,
      u64Array_split_at scratchPtr .full sc1 leftWs.length (by omega) (by omega), hTakeSc, hShlLeft, hLeftDef]
  prog_ext_call! (hMemcpy (u64ListBytes (xs.take leftWs.length)) (u64ListBytes leftWs)) => _
  · dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [u64ListBytes_length, List.length_take, Nat.min_eq_left (by omega),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · rw [u64ListBytes_length, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  ·
    let xsMid := leftWs ++ xs.drop leftWs.length
    have hXsMidLen : xsMid.length = xs.length := by
      simp [xsMid, List.length_drop]; omega
    have hXsMidTake : xsMid.take leftWs.length = leftWs := by simp [xsMid]
    have hPtrJoin :
        (ptsTo ptr .full (u64ListBytes leftWs) ∗
         ptsTo (ptr + BitVec.ofNat 64 (8 * leftWs.length)) .full (u64ListBytes (xs.drop leftWs.length))) =
        ptsTo ptr .full (u64ListBytes xsMid) := by
      have h := u64Array_split_at ptr .full xsMid leftWs.length (by omega) (by omega)
      have hDrop : xsMid.drop leftWs.length = xs.drop leftWs.length := by simp [xsMid]
      rw [hXsMidTake, hDrop] at h; exact h.symm
    have hScJoin :
        (ptsTo scratchPtr .full (u64ListBytes leftWs) ∗
         ptsTo (scratchPtr + BitVec.ofNat 64 (8 * leftWs.length)) .full (u64ListBytes (sc1.drop leftWs.length))) =
        ptsTo scratchPtr .full (u64ListBytes sc1) := by
      have h := u64Array_split_at scratchPtr .full sc1 leftWs.length (by omega) (by omega)
      rw [hTakeSc] at h; exact h.symm
    prog_steps
    -- xs.length == leftWs.length is ALWAYS false since 1 ≤ rightWs.length!
    have hNotAllLeft : (BitVec.ofNat 64 xs.length == BitVec.ofNat 64 leftWs.length) = false := by
      rw [beq_eq_false_iff_ne]
      intro hEq
      have hToNat := congrArg BitVec.toNat hEq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show xs.length < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show leftWs.length < 2 ^ 64 by omega)] at hToNat
      omega
    simp only [hNotAllLeft, Bool.false_eq_true, ↓reduceIte]
    have hSubRight : BitVec.ofNat 64 xs.length - BitVec.ofNat 64 leftWs.length =
        BitVec.ofNat 64 rightWs.length := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show xs.length < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show leftWs.length < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show rightWs.length < 2 ^ 64 by omega)]
      omega
    rw [hShlLeft, hSubRight]
    -- B24..B25 -> B26 via part_b24_revcopy
    have hRev := part_b24_revcopy ext.symAddr ab cfg.tlsBase ptr scratchPtr xsMid sc1 leftWs rightWs
      pivIdx (BitVec.ofNat 64 limitDecNat) ancPtr (ab 0 + 32#64) (by omega) hXsMidTake (by omega)
      (by simpa [hXsMidLen] using hPart1) hRightPos (by omega)
    simp only [hXsMidLen] at hRev
    refine Entails.trans
      (show _ ⊢ interpBufMem arm64V4Arch.logic
          [.init ptr .full (u64ListBytes xsMid), .init scratchPtr .full (u64ListBytes sc1)] ∗
          (ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * xs.length)) (8 * (scLen - xs.length)) ∗
           ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
           ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
           ptsToU64 (ab 0 + 24#64) .full piv ∗
           ancPivotU64Res anc xs ancPtr ∗ R) by
        rw [interpBufMem_two_init, ← hPtrJoin, ← hScJoin]; sep_perm)
      (wpBlockTerm_of_bufReaches_empty hRev ?_ (fun _ _ _ ⟨hOut, _⟩ => by cases hOut))
    rintro nb nvs nrs m' ⟨hOut, hM'⟩
    cases hOut; subst hM'
    rw [interpBufMem_two_init]
    -- B26: branch leftWs.length == 0
    prog_steps_block
    by_cases hLeftZero : leftWs.length = 0
    · have hCond : (BitVec.ofNat 64 leftWs.length == 0#64) = true := by
        rw [hLeftZero]; rfl
      simp only [hCond, ↓reduceIte]
      -- Delegate to eq_anc_part_wp_mat with ALREADY materialized sc1!
      obtain ⟨hLNil, hREq, hAllGe⟩ := sortFilterLt_nil_imp_ge_eq hLeftZero
      have hAppEq : leftWs ++ rightWs = xs := by
        change sortFilterLt BitVec.toNat piv.toNat xs ++ sortFilterGe BitVec.toNat piv.toNat xs = xs
        rw [hLNil, hREq, List.nil_append]
      rw [hAppEq]
      refine Entails.trans (by sep_perm)
        (driftQuicksortU64_eq_anc_part_wp_mat ptr scratchPtr cmpPtr xs sc1 pivIdx scLen limitDecNat piv
          (ancPivotU64Res anc xs ancPtr ∗ R)
          hLenPos hLenLt hPivLt hSc1Len hScCap hScBound hPtrNoWrap hScNoWrap hAllGe
          hP2 hP3 hSort8 hMemcpy hPostBupd hLoop ?_)
      intro ys hSorted
      refine Entails.trans ?_ (hRet ys hSorted)
      refine bupd_mono (by sep_perm)
    · have hLeftPos : 1 ≤ leftWs.length := by omega
      have hCond : (BitVec.ofNat 64 leftWs.length == 0#64) = false := by
        rw [beq_eq_false_iff_ne]
        intro hEq
        have hToNat := congrArg BitVec.toNat hEq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show leftWs.length < 2 ^ 64 by omega)] at hToNat
        omega
      simp only [hCond, Bool.false_eq_true, ↓reduceIte]
      -- B27: check xs.length < leftWs.length (false) -> B28
      prog_steps_block
      have hNotLt2 : (BitVec.ofNat 64 xs.length).ult (BitVec.ofNat 64 leftWs.length) = false := by
        simp only [BitVec.ult, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show xs.length < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show leftWs.length < 2 ^ 64 by omega)]
        exact decide_eq_false (by omega)
      simp only [hNotLt2, Bool.false_eq_true, ↓reduceIte]
      -- B28: reclaim sc1 -> ptsToUninit scratchPtr (8 * scLen), load cmp + scratchCap, call quicksort(rightWs)
      refine Entails.trans ?_ (wpBlockTerm_bupd_of_load (by decide))
      have hReclaimSc :
          (ptsTo scratchPtr .full (u64ListBytes sc1) ∗
           ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * xs.length)) (8 * (scLen - xs.length))) ⊢
          |==> ptsToUninit scratchPtr (8 * scLen) := by
        refine Entails.trans (sepConj_mono (ptsTo_u64List_to_uninit scratchPtr sc1) (Entails.refl _)) ?_
        rw [hSc1Len]
        refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
        have hM := ptsToUninit_merge_ent scratchPtr (8 * xs.length) (8 * scLen) (by omega) (by omega)
        simpa [Nat.mul_sub] using hM
      refine Entails.trans
        (show _ ⊢ (ptsTo scratchPtr .full (u64ListBytes sc1) ∗
            ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * xs.length)) (8 * (scLen - xs.length))) ∗
           (ptsTo ptr .full (u64ListBytes (leftWs ++ rightWs)) ∗
            ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
            ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
            ptsToU64 (ab 0 + 24#64) .full piv ∗
            ancPivotU64Res anc xs ancPtr ∗ R) by sep_perm) ?_
      refine Entails.trans (sepConj_mono hReclaimSc (Entails.refl _)) ?_
      refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
      -- Step B28 loads (cmp, scratchCap)
      prog_steps_block
      -- Split ptr into leftWs and rightWs, call recursive quicksort on rightWs
      have hPtrSplit :
          ptsTo ptr .full (u64ListBytes (leftWs ++ rightWs)) =
          (ptsTo ptr .full (u64ListBytes leftWs) ∗
           ptsTo (ptr + BitVec.ofNat 64 (8 * leftWs.length)) .full (u64ListBytes rightWs)) := by
        have h := u64Array_split_at ptr .full (leftWs ++ rightWs) leftWs.length (by simp) (by simp; omega)
        simpa using h
      have hRightGe : ∀ x ∈ rightWs, piv.toNat ≤ x.toNat := by
        intro x hx
        simp only [rightWs, sortFilterGe, List.mem_filter, decide_eq_true_eq] at hx
        exact hx.2
      have hRec := hRecCall (ptr + BitVec.ofNat 64 (8 * leftWs.length)) rightWs piv (by omega) hRightGe
      have hLimZext : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 limitDecNat)) =
          BitVec.ofNat 64 limitDecNat := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.truncate, BitVec.zeroExtend]
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show limitDecNat < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt hLimitDecLt]
      rw [hLimZext]
      refine wpProgOps_call_depth_lemma (A := arm64V4Arch)
        (F := ptsTo ptr .full (u64ListBytes leftWs) ∗
              ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
              ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
              ancPivotU64Res anc xs ancPtr ∗ R) hRec (by rw [hPtrSplit]; change _ ⊢ _ ∗ _; sep_perm) ?_
      intro rets
      change (_ ∗ _) ⊢ _
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hRets => ?_
      subst hRets
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun rightSorted => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hRightSorted => ?_
      -- Reclaim piv slot ab 0 + 24#64 -> ptsToUninit (ab 0 + 24#64) 8 before continuing B28
      prog_steps
      by_cases hLeftBig : 33 ≤ leftWs.length
      · have hCondL : (33#64).ule (BitVec.ofNat 64 leftWs.length) = true := by
          simp only [BitVec.ule, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show leftWs.length < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show 33 < 2 ^ 64 by omega)]
          exact decide_eq_true hLeftBig
        simp only [hCondL, ↓reduceIte]
        -- Absorb |==> at B7 via wpBlockTerm_bupd_b7
        refine Entails.trans ?_ wpBlockTerm_bupd_b7
        refine Entails.trans (show _ ⊢ ptsToU64 (ab 0 + 24#64) .full piv ∗ _ by sep_perm) ?_
        refine Entails.trans (sepConj_mono (ptsToU64_to_uninit (ab 0 + 24#64) piv) (Entails.refl _)) ?_
        refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
        -- Transport ancPivotU64Res from xs to leftWs (since leftWs ⊆ xs!)
        have hAncToLeft : ancPivotU64Res anc xs ancPtr ⊢
            ancPivotU64Res anc leftWs ancPtr ∗
            (ancPivotU64Res anc leftWs ancPtr -∗ ancPivotU64Res anc xs ancPtr) := by
          cases anc with
          | none =>
              simp only [ancPivotU64Res]
              exact Entails.trans (Entails.of_eq (sepConj_emp _).symm)
                (sepConj_mono (Entails.refl _) (sepImp_intro (Entails.of_eq (emp_sepConj _))))
          | some a =>
              rcases a with ⟨p, dq, av⟩
              simp only [ancPivotU64Res]
              refine pure_sepConj_elim_left fun ⟨hp1, hp2, hall⟩ => ?_
              have hSub : ∀ x ∈ leftWs, av.toNat ≤ x.toNat := fun x hx =>
                hall x (List.mem_filter.mp hx).1
              refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
              refine sepConj_mono (pure_sepConj_intro_left ⟨hp1, hp2, hSub⟩ (Entails.refl _)) ?_
              refine sepImp_intro ?_
              refine Entails.trans (Entails.of_eq (emp_sepConj _)) ?_
              refine pure_sepConj_elim_left fun _ => ?_
              exact pure_sepConj_intro_left ⟨hp1, hp2, hall⟩ (Entails.refl _)
        refine Entails.trans (show _ ⊢ ancPivotU64Res anc xs ancPtr ∗ _ by sep_perm) ?_
        refine Entails.trans (sepConj_mono hAncToLeft (Entails.refl _)) ?_
        refine Entails.trans (by sep_perm)
          (hLoop ptr leftWs anc ancPtr
            ((ancPivotU64Res anc leftWs ancPtr -∗ ancPivotU64Res anc xs ancPtr) ∗
             ptsTo (ptr + BitVec.ofNat 64 (8 * leftWs.length)) .full (u64ListBytes rightSorted) ∗ R)
            hLeftBig (by omega) ?_)
        intro leftSorted hLeftSorted
        have hFullSorted : StableSortedByKey BitVec.toNat xs (leftSorted ++ rightSorted) :=
          StableSortedByKey.of_partition_lt (key := BitVec.toNat) (xs := xs) piv.toNat
            (by simpa [leftWs, sortFilterLt] using hLeftSorted)
            (by simpa [rightWs, sortFilterGe] using hRightSorted)
        refine Entails.trans ?_ (hRet (leftSorted ++ rightSorted) hFullSorted)
        refine bupd_mono ?_
        have hLLen : leftSorted.length = leftWs.length := hLeftSorted.1.length_eq
        have hRLen : rightSorted.length = rightWs.length := hRightSorted.1.length_eq
        have hJoin :
            (ptsTo ptr .full (u64ListBytes leftSorted) ∗
             ptsTo (ptr + BitVec.ofNat 64 (8 * leftWs.length)) .full (u64ListBytes rightSorted)) =
            ptsTo ptr .full (u64ListBytes (leftSorted ++ rightSorted)) := by
          have h := u64Array_split_at ptr .full (leftSorted ++ rightSorted) leftSorted.length
            (by simp) (by simp; omega)
          rw [hLLen] at h
          simpa [List.take_left', List.drop_left', hLLen] using h.symm
        refine Entails.trans
          (show _ ⊢ (ptsTo ptr .full (u64ListBytes leftSorted) ∗
              ptsTo (ptr + BitVec.ofNat 64 (8 * leftWs.length)) .full (u64ListBytes rightSorted)) ∗
             ((ancPivotU64Res anc leftWs ancPtr -∗ ancPivotU64Res anc xs ancPtr) ∗
              ancPivotU64Res anc leftWs ancPtr) ∗
             ptsToUninit scratchPtr (8 * scLen) ∗
             ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
             ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
             ptsToUninit (ab 0 + 24#64) 8 ∗ R by sep_perm) ?_
        rw [hJoin]
        refine Entails.trans (sepConj_mono (Entails.refl _)
          (sepConj_mono (sepImp_elim (Entails.refl _)) (Entails.refl _))) ?_
        sep_perm
      · have hLeftSmall : leftWs.length ≤ 32 := by omega
        have hCondL : (33#64).ule (BitVec.ofNat 64 leftWs.length) = false := by
          simp only [BitVec.ule, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show leftWs.length < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show 33 < 2 ^ 64 by omega)]
          exact decide_eq_false (by omega)
        simp only [hCondL, Bool.false_eq_true, ↓reduceIte]
        -- B29 -> B1 -> driftQuicksortU64_small_sort_wp
        prog_steps_block
        refine Entails.trans (by sep_perm)
          (driftQuicksortU64_small_sort_wp ptr scratchPtr leftWs scLen
            (ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
             ptsToU64 (ab 0 + 24#64) .full piv ∗
             ancPivotU64Res anc xs ancPtr ∗
             ptsTo (ptr + BitVec.ofNat 64 (8 * leftWs.length)) .full (u64ListBytes rightSorted) ∗ R)
            hLeftSmall (fun _ => by omega) hScBound hP2 hSort8 ?_)
        intro leftSorted hLeftSorted
        have hFullSorted : StableSortedByKey BitVec.toNat xs (leftSorted ++ rightSorted) :=
          StableSortedByKey.of_partition_lt (key := BitVec.toNat) (xs := xs) piv.toNat
            (by simpa [leftWs, sortFilterLt] using hLeftSorted)
            (by simpa [rightWs, sortFilterGe] using hRightSorted)
        refine Entails.trans ?_ (hRet (leftSorted ++ rightSorted) hFullSorted)
        have hLLen : leftSorted.length = leftWs.length := hLeftSorted.1.length_eq
        have hRLen : rightSorted.length = rightWs.length := hRightSorted.1.length_eq
        have hJoin :
            (ptsTo ptr .full (u64ListBytes leftSorted) ∗
             ptsTo (ptr + BitVec.ofNat 64 (8 * leftWs.length)) .full (u64ListBytes rightSorted)) =
            ptsTo ptr .full (u64ListBytes (leftSorted ++ rightSorted)) := by
          have h := u64Array_split_at ptr .full (leftSorted ++ rightSorted) leftSorted.length
            (by simp) (by simp; omega)
          rw [hLLen] at h
          simpa [List.take_left', List.drop_left', hLLen] using h.symm
        refine Entails.trans (bupd_mono (show _ ⊢ ptsToU64 (ab 0 + 24#64) .full piv ∗
            (ptsTo ptr .full (u64ListBytes leftSorted) ∗
             ptsTo (ptr + BitVec.ofNat 64 (8 * leftWs.length)) .full (u64ListBytes rightSorted)) ∗
            ptsToUninit scratchPtr (8 * scLen) ∗
            ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
            ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
            ancPivotU64Res anc xs ancPtr ∗ R by sep_perm)) ?_
        rw [hJoin]
        refine Entails.trans (bupd_mono (sepConj_mono (ptsToU64_to_uninit (ab 0 + 24#64) piv) (Entails.refl _))) ?_
        refine Entails.trans (bupd_mono (bupd_frame_r _ _)) ?_
        refine Entails.trans (Entails.of_eq (bupd_trans _)) (bupd_mono (by sep_perm))

/-- Tier-0 V5 specification for one partition iteration starting at `B8` (`33 ≤ xs.length`,
    `1 ≤ limit`): selects a pivot via `median3_rec` (`len ≥ 64`) or inline 3-element median
    (`33 ≤ len ≤ 63`), stores the pivot on the stack, dispatches equal-ancestor (`≤ piv`) or
    normal (`< piv`) 2-pass stable partition + reverse copy, recursively calls `quicksort` on the
    right half when needed, and tail-loops to `B7` (or inlines `small_sort` at `B1`) on the
    remaining strictly shorter half. -/
public theorem driftQuicksortU64_partition_step_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {d median3Stack memcpyStack : Nat} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    (ptr scratchPtr cmpPtr : BitVec 64) (xs : List (BitVec 64))
    (anc : AncPivot 64) (ancPtr : BitVec 64)
    (scLen limit : Nat) (R : SepProp)
    (hLenLo : 33 ≤ xs.length) (hLenLt : xs.length < 2 ^ 30)
    (hLimitPos : 1 ≤ limit) (hLimitLt : limit < 2 ^ 32)
    (hScCap : max xs.length 48 ≤ scLen) (hScBound : 8 * scLen ≤ 2 ^ 63)
    (hP1 : P.fns 1 = none) (hP2 : P.fns 2 = none) (hP3 : P.fns 3 = none)
    (hMedian3 : ∀ (base : BitVec 64) (ys : List (BitVec 64)) (iA iB iC n : Nat),
      n ≤ xs.length / 8 →
      ext.calls 1 21 (V4CallSpec.ofCallSpecExact 21 4 1 (median3RecU64Spec .full base ys iA iB iC n median3Stack)))
    (hSort8 : ∀ ys, ext.calls 2 15 (V4CallSpec.ofCallSpecExact 15 3 0 (sort8StableU64Spec .full ys)))
    (hMemcpy : ∀ dstBs srcBs : List (BitVec 8),
      ext.calls 3 15 (V4CallSpec.ofCallSpecExact 15 3 0 (ipnsortMemcpySpec .full dstBs srcBs memcpyStack)))
    (hRecCall : ∀ (ptrR : BitVec 64) (rightWs : List (BitVec 64)) (piv : BitVec 64),
      rightWs.length < xs.length →
      (∀ x ∈ rightWs, piv.toNat ≤ x.toNat) →
      (ptsTo ptrR .full (u64ListBytes rightWs) ∗
       ptsToUninit scratchPtr (8 * scLen) ∗
       ptsToU64 (ab 0 + 24#64) .full piv) ⊢
      wpProgCallN arm64V4Arch .erased P ext cfg onExit d 0 35
        [.int .w64 ptrR, .int .w64 (BitVec.ofNat 64 rightWs.length),
         .int .w64 scratchPtr, .int .w64 (BitVec.ofNat 64 scLen),
         .int .w64 (BitVec.ofNat 64 (limit - 1)), .int .w64 (ab 0 + 24#64), .int .w64 cmpPtr]
        (fun rets =>
          ⌜rets = []⌝ ∗
          ∃ₛ rightSorted : List (BitVec 64),
            ⌜StableSortedByKey BitVec.toNat rightWs rightSorted⌝ ∗
            ptsTo ptrR .full (u64ListBytes rightSorted) ∗
            ptsToUninit scratchPtr (8 * scLen) ∗
            ptsToU64 (ab 0 + 24#64) .full piv))
    (hPostBupd : ∀ vs, (|==> post vs) ⊢ post vs)
    (hLoop : ∀ (ptr' : BitVec 64) (ys : List (BitVec 64)) (anc' : AncPivot 64) (ancPtr' : BitVec 64) (F' : SepProp),
      33 ≤ ys.length → ys.length < xs.length →
      (∀ zs : List (BitVec 64), StableSortedByKey BitVec.toNat ys zs →
        (|==> (ptsTo ptr' .full (u64ListBytes zs) ∗ ptsToUninit scratchPtr (8 * scLen) ∗
          ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
          ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
          ptsToUninit (ab 0 + 24#64) 8 ∗ ancPivotU64Res anc' ys ancPtr' ∗ F')) ⊢ post []) →
      (ptsTo ptr' .full (u64ListBytes ys) ∗ ptsToUninit scratchPtr (8 * scLen) ∗
        ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
        ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
        ptsToUninit (ab 0 + 24#64) 8 ∗ ancPivotU64Res anc' ys ancPtr' ∗ F') ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        driftQuicksortU64_l2 ab post tailPost onExit 7
        [.int .w64 scratchPtr, .int .w64 ptr', .int .w64 (BitVec.ofNat 64 (limit - 1)),
         .int .w64 (BitVec.ofNat 64 ys.length), .int .w64 ancPtr', .int .w64 (ab 0 + 32#64)])
    (hRet : ∀ ys : List (BitVec 64), StableSortedByKey BitVec.toNat xs ys →
      (|==> (ptsTo ptr .full (u64ListBytes ys) ∗ ptsToUninit scratchPtr (8 * scLen) ∗
        ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
        ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
        ptsToUninit (ab 0 + 24#64) 8 ∗ ancPivotU64Res anc xs ancPtr ∗ R)) ⊢ post []) :
    (ptsTo ptr .full (u64ListBytes xs) ∗
     ptsToUninit scratchPtr (8 * scLen) ∗
     ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
     ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
     ptsToUninit (ab 0 + 24#64) 8 ∗
     ancPivotU64Res anc xs ancPtr ∗ R) ⊢
    wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
      driftQuicksortU64_l2 ab post tailPost onExit 8
      [.int .w64 scratchPtr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 limit),
       .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 ancPtr, .int .w64 (ab 0 + 32#64)] := by
  have hBound : 8 * xs.length ≤ 2 ^ 64 := by omega
  have hXsNe : xs ≠ [] := by intro h; subst h; simp at hLenLo
  -- Common continuation from B11 given any pivIdx < xs.length
  have hFromB11 : ∀ (pivIdx : Nat), pivIdx < xs.length →
      (ptsTo ptr .full (u64ListBytes xs) ∗
       ptsToUninit scratchPtr (8 * scLen) ∗
       ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
       ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
       ptsToUninit (ab 0 + 24#64) 8 ∗
       ancPivotU64Res anc xs ancPtr ∗ R) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        driftQuicksortU64_l2 ab post tailPost onExit 11
        [.int .w64 (ptr + BitVec.ofNat 64 (8 * pivIdx)), .int .w64 scratchPtr, .int .w64 ptr,
         .int .w64 (scratchPtr - 8#64), .int .w64 (BitVec.ofNat 64 limit),
         .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 ancPtr, .int .w64 (ab 0 + 32#64)] := by
    intro pivIdx hPivLt
    let piv := xs[pivIdx]'hPivLt
    have hSubPtr : (ptr + BitVec.ofNat 64 (8 * pivIdx)) - ptr = BitVec.ofNat 64 (8 * pivIdx) := by
      rw [BitVec.add_comm, BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg,
          BitVec.sub_self, BitVec.add_zero]
    have hShrPiv : BitVec.ofNat 64 (8 * pivIdx) >>> 3 = BitVec.ofNat 64 pivIdx :=
      bv64_shr3_mul8 (by omega)
    have hShlLen : BitVec.ofNat 64 xs.length <<< 3 = BitVec.ofNat 64 (8 * xs.length) :=
      bv64_ofNat_shl3 (by omega)
    have hLimDec := bv64_zext32_sub1 hLimitPos hLimitLt
    have hFpSub8 := bv64_fp_sub8 (ab 0)
    -- B11: load piv from ptr + 8*pivIdx, store piv to ab 0 + 24#64, branch ancPtr == 0
    rw [u64Array_split3 ptr .full xs pivIdx hPivLt hBound]
    prog_steps_block
    rw [← u64Array_split3 ptr .full xs pivIdx hPivLt hBound, hSubPtr, hShrPiv, hShlLen, hLimDec]
    have hEncPiv : Val.encodeLE MemW.w64 (Val.int W.w64 (xs[pivIdx]'hPivLt)) = Arm64.leBytes64 (xs[pivIdx]'hPivLt) := rfl
    rw [hEncPiv]
    cases anc with
    | none =>
        simp only [ancPivotU64Res]
        refine Entails.trans (show _ ⊢ ⌜ancPtr = 0#64⌝ ∗
            (ptsTo (ab 0 + 24#64) .full (Arm64.leBytes64 (xs[pivIdx]'hPivLt)) ∗
             ptsTo ptr .full (u64ListBytes xs) ∗ ptsToUninit scratchPtr (8 * scLen) ∗
             ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
             ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗ R) by sep_perm)
          (pure_sepConj_elim_left fun hAncZero => ?_)
        subst hAncZero
        simp only [beq_self_eq_true, ↓reduceIte]
        refine Entails.trans ?_
          (driftQuicksortU64_normal_part_wp ptr scratchPtr cmpPtr xs none 0#64 pivIdx scLen (limit - 1) R
            (by omega) hLenLt hPivLt (by omega) hScCap hScBound hP2 hP3 hSort8 hMemcpy hRecCall
            hPostBupd hLoop hRet)
        simp only [ancPivotU64Res, ptsToU64]
        refine Entails.trans ?_ (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
          (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
            (pure_sepConj_intro_left trivial (Entails.refl _)))))))
        sep_perm
    | some a =>
        rcases a with ⟨ancP, ancDq, ancV⟩
        simp only [ancPivotU64Res]
        refine Entails.trans (show _ ⊢ ⌜ancPtr = ancP ∧ ancP ≠ 0#64 ∧ ∀ x ∈ xs, ancV.toNat ≤ x.toNat⌝ ∗
            (ptsTo (ab 0 + 24#64) .full (Arm64.leBytes64 (xs[pivIdx]'hPivLt)) ∗
             ptsTo ptr .full (u64ListBytes xs) ∗ ptsToUninit scratchPtr (8 * scLen) ∗
             ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
             ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
             ptsTo ancP ancDq (Arm64.leBytes64 ancV) ∗ R) by sep_perm)
          (pure_sepConj_elim_left fun ⟨hAncEq, hAncNe, hAncAll⟩ => ?_)
        rw [hAncEq]
        have hNotZero : (ancP == 0#64) = false := beq_eq_false_iff_ne.mpr hAncNe
        simp only [hNotZero, Bool.false_eq_true, ↓reduceIte]
        -- B12: load ancV from ancP, branch ancV ≥ piv
        prog_steps_block
        by_cases hAncGePiv : (xs[pivIdx]'hPivLt).toNat ≤ ancV.toNat
        · have hCondLe : (xs[pivIdx]'hPivLt).ule ancV = true := by
            simp only [BitVec.ule]; exact decide_eq_true hAncGePiv
          simp only [hCondLe, ↓reduceIte]
          -- All elements in xs are ≥ ancV ≥ piv! Materialize sc0 at B30 and call eq_anc_part_wp_mat!
          have hAllGe : ∀ x ∈ xs, (xs[pivIdx]'hPivLt).toNat ≤ x.toNat := fun x hx =>
            Nat.le_trans hAncGePiv (hAncAll x hx)
          refine Entails.trans (show _ ⊢ ptsTo ptr .full (u64ListBytes xs) ∗ ptsToUninit scratchPtr (8 * scLen) ∗
              (ptsTo (ab 0 + 24#64) .full (Arm64.leBytes64 (xs[pivIdx]'hPivLt)) ∗
               ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
               ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
               ptsTo ancP ancDq (Arm64.leBytes64 ancV) ∗ R) by sep_perm) ?_
          refine Entails.trans (sepConj_mono (ptsTo_u64List_extract_va_bound ptr .full xs hXsNe)
            (sepConj_mono (ptsToUninit_extract_va_bound scratchPtr (8 * scLen) (by omega)) (Entails.refl _))) ?_
          rw [sepConj_assoc]
          refine pure_sepConj_elim_left fun hPtrVa => ?_
          refine Entails.trans (show _ ⊢ ⌜scratchPtr.toNat + 8 * scLen ≤ USER_VA_LIMIT⌝ ∗
              (ptsTo ptr .full (u64ListBytes xs) ∗ ptsToUninit scratchPtr (8 * scLen) ∗
               ptsTo (ab 0 + 24#64) .full (Arm64.leBytes64 (xs[pivIdx]'hPivLt)) ∗
               ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
               ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
               ptsTo ancP ancDq (Arm64.leBytes64 ancV) ∗ R) by sep_perm)
            (pure_sepConj_elim_left fun hScVa => ?_)
          have hPtrNoWrap : ptr.toNat + 8 * xs.length < 2 ^ 64 := by unfold USER_VA_LIMIT at hPtrVa; omega
          have hScNoWrap : scratchPtr.toNat + 8 * xs.length < 2 ^ 64 := by unfold USER_VA_LIMIT at hScVa; omega
          have hScSplit : ptsToUninit scratchPtr (8 * scLen) ⊢
              ptsToUninit scratchPtr (8 * xs.length) ∗
              ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * xs.length)) (8 * (scLen - xs.length)) := by
            have h := ptsToUninit_split_ent scratchPtr (8 * xs.length) (8 * scLen) (by omega) (by omega)
            simpa [Nat.mul_sub] using h
          refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono hScSplit (Entails.refl _))) ?_
          refine Entails.trans (show _ ⊢ ptsToUninit scratchPtr (8 * xs.length) ∗
              (ptsTo ptr .full (u64ListBytes xs) ∗
               ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * xs.length)) (8 * (scLen - xs.length)) ∗
               ptsTo (ab 0 + 24#64) .full (Arm64.leBytes64 (xs[pivIdx]'hPivLt)) ∗
               ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
               ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
               ptsTo ancP ancDq (Arm64.leBytes64 ancV) ∗ R) by sep_perm)
            (wpBlockTerm_elimUninit_u64List (by decide) fun sc0 hSc0Len => ?_)
          refine Entails.trans (show _ ⊢ ptsTo ptr .full (u64ListBytes xs) ∗
              ptsTo scratchPtr .full (u64ListBytes sc0) ∗
              ptsToUninit (scratchPtr + BitVec.ofNat 64 (8 * xs.length)) (8 * (scLen - xs.length)) ∗
              ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
              ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
              ptsToU64 (ab 0 + 24#64) .full piv ∗
              (ptsTo ancP ancDq (Arm64.leBytes64 ancV) ∗ R) by simp only [ptsToU64, piv]; sep_perm)
            (driftQuicksortU64_eq_anc_part_wp_mat ptr scratchPtr cmpPtr xs sc0 pivIdx scLen (limit - 1) piv
              (ptsTo ancP ancDq (Arm64.leBytes64 ancV) ∗ R)
              (by omega) hLenLt hPivLt hSc0Len hScCap hScBound hPtrNoWrap hScNoWrap hAllGe
              hP2 hP3 hSort8 hMemcpy hPostBupd hLoop ?_)
          intro ys hSorted
          refine Entails.trans ?_ (hRet ys hSorted)
          refine bupd_mono ?_
          simp only [ancPivotU64Res]
          refine Entails.trans ?_ (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
            (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
              (sepConj_mono (pure_sepConj_intro_left ⟨hAncEq, hAncNe, hAncAll⟩ (Entails.refl _)) (Entails.refl _)))))))
          sep_perm
        · have hCondLe : (xs[pivIdx]'hPivLt).ule ancV = false := by
            simp only [BitVec.ule]; exact decide_eq_false hAncGePiv
          simp only [hCondLe, Bool.false_eq_true, ↓reduceIte]
          refine Entails.trans ?_
            (driftQuicksortU64_normal_part_wp ptr scratchPtr cmpPtr xs (some (ancP, ancDq, ancV)) ancP
              pivIdx scLen (limit - 1) R (by omega) hLenLt hPivLt (by omega) hScCap hScBound
              hP2 hP3 hSort8 hMemcpy hRecCall hPostBupd hLoop (by rw [hAncEq] at hRet; exact hRet))
          simp only [ancPivotU64Res, ptsToU64]
          refine Entails.trans ?_ (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
            (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
              (sepConj_mono (pure_sepConj_intro_left ⟨trivial, hAncNe, hAncAll⟩ (Entails.refl _)) (Entails.refl _)))))))
          sep_perm
  -- B8: compute step = len >>> 3, p1 = ptr + 32*step, p2 = ptr + 56*step, branch len ≥ 64
  prog_steps_block
  let step := xs.length / 8
  have hStepShr : BitVec.ofNat 64 xs.length >>> 3 = BitVec.ofNat 64 step := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [Nat.shiftRight_eq_div_pow]; omega
  have hShl5 : BitVec.ofNat 64 step <<< 5 = BitVec.ofNat 64 (8 * (4 * step)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [Nat.shiftLeft_eq]; omega
  have hMul56 : BitVec.ofNat 64 step * 56#64 = BitVec.ofNat 64 (8 * (7 * step)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (show 56 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hStepShr, hShl5, hMul56]
  by_cases hGe64 : 64 ≤ xs.length
  · have hCond : (64#64).ule (BitVec.ofNat 64 xs.length) = true := by
      simp only [BitVec.ule, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show xs.length < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 64 < 2 ^ 64 by omega)]
      exact decide_eq_true hGe64
    simp only [hCond, ↓reduceIte]
    -- B10: call median3_rec(ptr, ptr + 8*(4*step), ptr + 8*(7*step), step)
    prog_steps_block
    prog_ext_call! (hMedian3 ptr xs 0 (4 * step) (7 * step) step (Nat.le_refl _)) => pivRet
    · exact ⟨by simp, rfl, rfl, rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun pivIdx => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hPivLt, hRetEq⟩ => ?_
    rw [hRetEq]
    dsimp only [wpOps, wpTerm, envGetList, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, Option.getD]
    exact Entails.trans (by sep_perm) (hFromB11 pivIdx hPivLt)
  · have hLt64 : xs.length < 64 := by omega
    have hCond : (64#64).ule (BitVec.ofNat 64 xs.length) = false := by
      simp only [BitVec.ule, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show xs.length < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 64 < 2 ^ 64 by omega)]
      exact decide_eq_false (by omega)
    simp only [hCond, Bool.false_eq_true, ↓reduceIte]
    -- B9 -> B11 via part_b9_inline_median3
    have hB9 := part_b9_inline_median3 ext.symAddr ab cfg.tlsBase ptr scratchPtr xs
      (BitVec.ofNat 64 limit) ancPtr (ab 0 + 32#64) hLenLo hLt64
    have hInterpOne : interpBufMem arm64V4Arch.logic [.init ptr .full (u64ListBytes xs)] =
        ptsTo ptr .full (u64ListBytes xs) := by
      change (ptsTo ptr .full (u64ListBytes xs) ∗ emp) = _
      exact sepConj_emp _
    refine Entails.trans
      (show _ ⊢ interpBufMem arm64V4Arch.logic [.init ptr .full (u64ListBytes xs)] ∗
          (ptsToUninit scratchPtr (8 * scLen) ∗
           ptsToU64 (ab 0 + 8#64) .full cmpPtr ∗
           ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 scLen) ∗
           ptsToUninit (ab 0 + 24#64) 8 ∗
           ancPivotU64Res anc xs ancPtr ∗ R) by
        rw [hInterpOne]; sep_perm)
      (wpBlockTerm_of_bufReaches_empty hB9 ?_ (fun _ _ _ ⟨_, _, hOut, _⟩ => by cases hOut))
    rintro nb nvs nrs m' ⟨pivIdx, hPivLt, hOut, hM'⟩
    cases hOut; subst hM'
    rw [hInterpOne]
    exact Entails.trans (by sep_perm) (hFromB11 pivIdx hPivLt)

end VerifiedLibraries.RustStd.Sort
