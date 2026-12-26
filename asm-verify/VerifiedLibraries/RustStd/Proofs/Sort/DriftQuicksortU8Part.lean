/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortDefs
public import VerifiedLibraries.RustStd.Generated.Sort.DriftQuicksortU8Decomp
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortV5Helpers
import VerifiedLibraries.RustStd.Proofs.Sort.DriftQuicksortU8Small

/-!
# Pivot Selection & Stable Partition Proofs for `core::slice::sort::stable::quicksort::quicksort::<u8>`

Proves the three main building blocks of the outer quicksort loop in `driftQuicksortU8_l2`:
1. `driftQuicksortU8_choose_pivot_wp` (`blk 8 → blk 11`): inline median-of-3 (`len < 64`, `blk 9`)
   and external `median3_rec<u8>` (`len ≥ 64`, `blk 10`).
2. `driftQuicksortU8_normal_part_wp` (`blk 13 → blk 27`): 2-phase stable `< pivVal` vs `≥ pivVal`
   partition into scratch (`blk 13..23`), `memcpy` left half back (`blk 24`), and reverse-copy
   right half back (`blk 25..26`).
3. `driftQuicksortU8_eq_anc_part_wp` (`blk 31 → blk 78 | blk 46`): 2-phase stable `≤ pivVal` vs
   `> pivVal` partition into scratch (`blk 31..41`), `memcpy` left half back (`blk 42`), and
   reverse-copy right half back (`blk 43..45`) when `rightLen > 0` (or direct return to `blk 78`
   when `rightLen = 0`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure VerifiedLibraries.RustStd.Pure.Driftsort
open VerifiedLibraries.RustStd.Generated.Sort.DriftQuicksortU8Decomp

/-! ## 1. Pure & Call Helpers -/

private abbrev dq8PartPfn : PromotedFn := promoteFn driftQuicksortU8_l2 Mem2RegPlan.empty

private theorem bv8_zext32_toNat (a : BitVec 8) :
    (BitVec.setWidth 32 a).toNat = a.toNat := by
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide))

private theorem bv8_zext64_toNat (a : BitVec 8) :
    (BitVec.setWidth 64 a).toNat = a.toNat := by
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide))

private theorem bv8_zext32_lt_iff (a b : BitVec 8) :
    BitVec.setWidth 32 a < BitVec.setWidth 32 b ↔ a.toNat < b.toNat := by
  rw [BitVec.lt_def, bv8_zext32_toNat, bv8_zext32_toNat]

private theorem bv8_zext32_le_iff (a b : BitVec 8) :
    BitVec.setWidth 32 a ≤ BitVec.setWidth 32 b ↔ a.toNat ≤ b.toNat := by
  rw [BitVec.le_def, bv8_zext32_toNat, bv8_zext32_toNat]

private theorem bv8_zext64_trunc32 (a : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 a) = BitVec.zeroExtend 32 a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, bv8_zext64_toNat, bv8_zext32_toNat]
  exact Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide))

private theorem bv64_add_ofNat_add (base : BitVec 64) (a b : Nat) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]

private theorem bv64_add_ofNat_sub (base : BitVec 64) {a b : Nat} (h : b ≤ a) :
    base + BitVec.ofNat 64 a - BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a - b) := by
  have h1 : BitVec.ofNat 64 a = BitVec.ofNat 64 (a - b) + BitVec.ofNat 64 b := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [h1, ← BitVec.add_assoc, BitVec.add_sub_cancel]

private theorem bv64_sub1_add_ofNat (base : BitVec 64) {n : Nat} (hn : 1 ≤ n) :
    (base - 1#64) + BitVec.ofNat 64 n = base + BitVec.ofNat 64 (n - 1) := by
  have h1 : BitVec.ofNat 64 n = 1#64 + BitVec.ofNat 64 (n - 1) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [h1, ← BitVec.add_assoc, BitVec.sub_add_cancel]

private theorem bv64_add_neg1 (base : BitVec 64) {i : Nat} (hi : 1 ≤ i) :
    (base + BitVec.ofNat 64 i) + 0xffffffffffffffff#64 = base + BitVec.ofNat 64 (i - 1) := by
  have h1 : BitVec.ofNat 64 i = BitVec.ofNat 64 (i - 1) + 1#64 := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [h1, BitVec.add_assoc, BitVec.add_assoc]
  have h0 : (1#64 : BitVec 64) + 0xffffffffffffffff#64 = 0#64 := by decide
  rw [h0, BitVec.add_zero]

private theorem bv64_ptr_add_lt_iff {base : BitVec 64} {a b lim : Nat}
    (ha : a ≤ lim) (hb : b ≤ lim) (hVa : base.toNat + lim < 2 ^ 64) :
    (base + BitVec.ofNat 64 a) < (base + BitVec.ofNat 64 b) ↔ a < b := by
  rw [BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bv64_ptr_add_le_iff {base : BitVec 64} {a b lim : Nat}
    (ha : a ≤ lim) (hb : b ≤ lim) (hVa : base.toNat + lim < 2 ^ 64) :
    (base + BitVec.ofNat 64 a) ≤ (base + BitVec.ofNat 64 b) ↔ a ≤ b := by
  rw [BitVec.le_def, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bv64_lshr3_ofNat (n : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n) >>> 3 = BitVec.ofNat 64 (n / 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]
  exact Nat.shiftRight_eq_div_pow n 3

private theorem bv64_shl2_ofNat (n : Nat) (hn : 4 * n < 2 ^ 64) :
    (BitVec.ofNat 64 n) <<< 2 = BitVec.ofNat 64 (4 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt hn]
  rw [Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt hn]

private theorem bv64_shl3_ofNat (n : Nat) (hn : 8 * n < 2 ^ 64) :
    (BitVec.ofNat 64 n) <<< 3 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt hn]
  rw [Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt hn]

private theorem bv64_sub_add_shl3 (ptr : BitVec 64) (s : Nat) (hs : 8 * s < 2 ^ 64) :
    (ptr - BitVec.ofNat 64 s) + (BitVec.ofNat 64 s <<< 3) = ptr + BitVec.ofNat 64 (7 * s) := by
  rw [bv64_shl3_ofNat s hs]
  have h1 : BitVec.ofNat 64 (8 * s) = BitVec.ofNat 64 s + BitVec.ofNat 64 (7 * s) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [h1, ← BitVec.add_assoc, BitVec.sub_add_cancel]

/-- Bitvector ring identity for the `blk 19`/`blk 37` end pointer computation:
    `(ptr + i + ptr) + (endIdx - (ptr + i)) = ptr + endIdx`. -/
private theorem bv64_end_ptr_ring (ptr a b : BitVec 64) :
    ((ptr + a) + ptr) + (b - (ptr + a)) = ptr + b := by
  bv_omega

/-- Address computation for `SortPartBuf.step`:
    selecting `scPtr` vs `scPtr + (len - i - 1)` and adding `leftLen` produces
    `scPtr + (if goLeft then leftLen else len - 1 - rightLen)` whenever `leftLen + rightLen = i`. -/
private theorem sortPartBuf_write_addr (scPtr : BitVec 64) (len i leftLen rightLen : Nat)
    (goLeft : Bool) (hSum : leftLen + rightLen = i) (hi : i < len) :
    (if goLeft = true then scPtr else scPtr + BitVec.ofNat 64 (len - i) - 1#64) +
      BitVec.ofNat 64 leftLen =
      scPtr + BitVec.ofNat 64 (if goLeft = true then leftLen else len - 1 - rightLen) := by
  cases goLeft with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [bv64_add_ofNat_sub scPtr (by omega : 1 ≤ len - i), bv64_add_ofNat_add]
    congr 2; omega

/-- Address computation for the `t`-th unrolled step (`t ∈ {1,2,3,4}`):
    `(scPtr + (len - i) - t) + leftLen = scPtr + (len - 1 - rightLen)` when `leftLen + rightLen = i + (t - 1)`. -/
private theorem sortPartBuf_write_addr_off (scPtr : BitVec 64) (len i t leftLen rightLen : Nat)
    (goLeft : Bool) (ht : 1 ≤ t) (hSum : leftLen + rightLen = i + (t - 1)) (hi : i + t ≤ len) :
    (if goLeft = true then scPtr else scPtr + BitVec.ofNat 64 (len - i) - BitVec.ofNat 64 t) +
      BitVec.ofNat 64 leftLen =
      scPtr + BitVec.ofNat 64 (if goLeft = true then leftLen else len - 1 - rightLen) := by
  cases goLeft with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [bv64_add_ofNat_sub scPtr (by omega : t ≤ len - i), bv64_add_ofNat_add]
    congr 2; omega

private theorem sortPartBuf_get_rev {sc leftWs rightWs : List (BitVec 8)} {len k : Nat}
    (hPart : SortPartBuf sc len leftWs rightWs) (hk : k < rightWs.length) :
    sc[len - 1 - k]'(by rcases hPart with ⟨h1, h2, _, _⟩; omega) = rightWs[k]'hk := by
  rcases hPart with ⟨hScLen, hSum, _, hDrop⟩
  have hIdx : rightWs.length - 1 - k < ((sc.drop (len - rightWs.length)).take rightWs.length).length := by
    rw [List.length_take, List.length_drop]; omega
  have hEq : ((sc.drop (len - rightWs.length)).take rightWs.length)[rightWs.length - 1 - k]'hIdx =
      rightWs.reverse[rightWs.length - 1 - k]'(by simp; omega) := by
    simp only [hDrop]
  simp only [List.getElem_take, List.getElem_drop, List.getElem_reverse] at hEq
  have h1 : len - rightWs.length + (rightWs.length - 1 - k) = len - 1 - k := by omega
  have h2 : rightWs.length - 1 - (rightWs.length - 1 - k) = k := by omega
  simpa only [h1, h2] using hEq

/-- Direct O(1) stepping lemma for external `median3_rec<u8>` (`sym = 1, cc = 21`). -/
private theorem dq8_median3_call {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {d : Nat} {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    {ptr : BitVec 64} {xs : List (BitVec 8)} {iA iB iC n medStack : Nat} {F : SepProp}
    (hP1 : P.fns 1 = none)
    (hMed3 : ext.calls 1 21 (V4CallSpec.ofCallSpecExact 21 4 1
      (median3RecU8Spec .full ptr xs iA iB iC n medStack)))
    (hArgs : envGetList env argVars =
      [.int .w64 (ptr + BitVec.ofNat 64 iA), .int .w64 (ptr + BitVec.ofNat 64 iB),
       .int .w64 (ptr + BitVec.ofNat 64 iC), .int .w64 (BitVec.ofNat 64 n)])
    (hiA : iA < xs.length) (hiB : iB < xs.length) (hiC : iC < xs.length)
    (hiAn : iA + n ≤ xs.length) (hiBn : iB + n ≤ xs.length) (hiCn : iC + n ≤ xs.length)
    (hLen : xs.length < 2 ^ 60)
    (hCont : ∀ pivIdx : Nat, pivIdx < xs.length →
      (ptsTo ptr .full (u8ListBytes xs) ∗ F) ⊢
        wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit
          rest (.int .w64 (ptr + BitVec.ofNat 64 pivIdx) :: env) k) :
    (ptsTo ptr .full (u8ListBytes xs) ∗ F) ⊢
      wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit
        (.call 1 21 argVars :: rest) env k := by
  dsimp only [wpOps, wpOp]
  rw [hArgs]
  let sp := V4CallSpec.ofCallSpecExact 21 4 1 (median3RecU8Spec .full ptr xs iA iB iC n medStack)
  refine Entails.trans ?_ (arm64V4Arch.logic.sepExistsT_intro _ sp)
  have hCall : ∀ args : List Val, sp.pre args ⊢
      wpProgCallN arm64V4Arch .erased P ext cfg onExit d 1 21 args (sp.post args) := fun args =>
    wpProgCallN_ext (A := arm64V4Arch) hP1 hMed3 (F := emp)
      (by change sp.pre args ⊢ sp.pre args ∗ emp; rw [sepConj_emp]; exact Entails.rfl)
      (fun _ => by change sp.post args _ ∗ emp ⊢ sp.post args _; rw [sepConj_emp]; exact Entails.rfl)
  refine Entails.trans (by sep_perm : _ ⊢ emp ∗ ptsTo ptr .full (u8ListBytes xs) ∗ F) ?_
  refine sepConj_mono (pure_intro hCall) (sepConj_mono ?_ ?_)
  · dsimp only [sp, V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, median3RecU8Spec,
      CallSpec.fn4, CallSpec.a64, List.map, matchGprList]
    refine Entails.trans (by sep_perm : _ ⊢ emp ∗ ptsTo ptr .full (u8ListBytes xs)) ?_
    exact sepConj_mono (pure_intro ⟨rfl, rfl, rfl, rfl, hiA, hiB, hiC, hiAn, hiBn, hiCn, hLen⟩) Entails.rfl
  · refine arm64V4Arch.logic.sepForallT_intro fun rets => sepImp_intro ?_
    cases rets with
    | nil =>
      dsimp only [sp, V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, median3RecU8Spec,
        CallSpec.fn4, CallSpec.a64, List.map, matchGprList]
      refine Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ F) (pure_sepConj_elim_left False.elim)
    | cons v tl =>
      cases v with
      | int w retVal =>
        cases w with
        | w64 =>
          cases tl with
          | nil =>
            dsimp only [sp, V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, median3RecU8Spec,
              CallSpec.fn4, CallSpec.a64, List.map, matchGprList, List.reverse]
            refine Entails.trans (by sep_perm : _ ⊢
              (∃ₛ pivIdx : Nat, ⌜pivIdx < xs.length ∧ retVal = ptr + BitVec.ofNat 64 pivIdx⌝ ∗
                ptsTo ptr .full (u8ListBytes xs)) ∗ F) ?_
            rw [sepExists_sepConj_left]
            refine sepExists_elim fun pivIdx => ?_
            refine Entails.trans (by sep_perm : _ ⊢
              ⌜pivIdx < xs.length ∧ retVal = ptr + BitVec.ofNat 64 pivIdx⌝ ∗
              (ptsTo ptr .full (u8ListBytes xs) ∗ F)) ?_
            refine pure_sepConj_elim_left fun ⟨hLt, hEq⟩ => ?_
            subst hEq
            exact hCont pivIdx hLt
          | cons _ _ =>
            dsimp only [sp, V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, median3RecU8Spec,
              CallSpec.fn4, CallSpec.a64, List.map, matchGprList]
            refine Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ F) (pure_sepConj_elim_left False.elim)
        | w8 | w16 | w32 =>
          dsimp only [sp, V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, median3RecU8Spec,
            CallSpec.fn4, CallSpec.a64, List.map, matchGprList]
          refine Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ F) (pure_sepConj_elim_left False.elim)
      | bool _ | v128 _ =>
        dsimp only [sp, V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, median3RecU8Spec,
          CallSpec.fn4, CallSpec.a64, List.map, matchGprList]
        refine Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ F) (pure_sepConj_elim_left False.elim)

/-- Direct O(1) stepping lemma for external `memcpy(dst, src, n)` (`sym = 3, cc = 15`). -/
private theorem dq8_memcpy_call {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {d : Nat} {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    {dst src : BitVec 64} {dstBs srcBs : List (BitVec 8)} {n mcs : Nat} {F : SepProp}
    (hP3 : P.fns 3 = none)
    (hMemcpy : ext.calls 3 15 (V4CallSpec.ofCallSpecExact 15 3 0
      (ipnsortMemcpySpec .full dstBs srcBs mcs)))
    (hArgs : envGetList env argVars = [.int .w64 dst, .int .w64 src, .int .w64 (BitVec.ofNat 64 n)])
    (hDstLen : dstBs.length = n) (hSrcLen : srcBs.length = n) (hn : n < 2 ^ 64)
    (hCont : (ptsTo dst .full srcBs ∗ ptsTo src .full srcBs ∗ F) ⊢
      wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit
        rest env k) :
    (ptsTo dst .full dstBs ∗ ptsTo src .full srcBs ∗ F) ⊢
      wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit
        (.call 3 15 argVars :: rest) env k := by
  have hBounds : (ptsTo dst .full dstBs ∗ ptsTo src .full srcBs ∗ F) ⊢
      ⌜dst.toNat + n ≤ 2 ^ 64 ∧ src.toNat + n ≤ 2 ^ 64⌝ ∗
        (ptsTo dst .full dstBs ∗ ptsTo src .full srcBs ∗ F) := by
    by_cases hn0 : n = 0
    · refine Entails.trans (by sep_perm : _ ⊢ emp ∗ (ptsTo dst .full dstBs ∗ ptsTo src .full srcBs ∗ F)) ?_
      exact sepConj_mono (pure_intro ⟨by have := dst.isLt; omega, by have := src.isLt; omega⟩) Entails.rfl
    · have hDstNe : dstBs ≠ [] := by intro h; simp [h] at hDstLen; omega
      have hSrcNe : srcBs ≠ [] := by intro h; simp [h] at hSrcLen; omega
      refine Entails.trans (sepConj_mono (assert_pure_left (ptsTo_va_bound hDstNe))
        (sepConj_mono (assert_pure_left (ptsTo_va_bound hSrcNe)) Entails.rfl)) ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜dst.toNat + dstBs.length ≤ USER_VA_LIMIT⌝ ∗
        (⌜src.toNat + srcBs.length ≤ USER_VA_LIMIT⌝ ∗
          (ptsTo dst .full dstBs ∗ ptsTo src .full srcBs ∗ F))) ?_
      refine pure_sepConj_elim_left fun h1 => pure_sepConj_elim_left fun h2 => ?_
      unfold USER_VA_LIMIT at h1 h2
      refine Entails.trans (by sep_perm : _ ⊢ emp ∗ (ptsTo dst .full dstBs ∗ ptsTo src .full srcBs ∗ F)) ?_
      exact sepConj_mono (pure_intro ⟨by omega, by omega⟩) Entails.rfl
  refine Entails.trans hBounds (pure_sepConj_elim_left fun ⟨hDstVa, hSrcVa⟩ => ?_)
  dsimp only [wpOps, wpOp]
  rw [hArgs]
  let sp := V4CallSpec.ofCallSpecExact 15 3 0 (ipnsortMemcpySpec .full dstBs srcBs mcs)
  refine Entails.trans ?_ (arm64V4Arch.logic.sepExistsT_intro _ sp)
  have hCall : ∀ args : List Val, sp.pre args ⊢
      wpProgCallN arm64V4Arch .erased P ext cfg onExit d 3 15 args (sp.post args) := fun args =>
    wpProgCallN_ext (A := arm64V4Arch) hP3 hMemcpy (F := emp)
      (by change sp.pre args ⊢ sp.pre args ∗ emp; rw [sepConj_emp]; exact Entails.rfl)
      (fun _ => by change sp.post args _ ∗ emp ⊢ sp.post args _; rw [sepConj_emp]; exact Entails.rfl)
  refine Entails.trans (by sep_perm : _ ⊢
    emp ∗ (ptsTo dst .full dstBs ∗ ptsTo src .full srcBs) ∗ F) ?_
  refine sepConj_mono (pure_intro hCall) (sepConj_mono ?_ ?_)
  · dsimp only [sp, V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, ipnsortMemcpySpec,
      CallSpec.fn3_void, CallSpec.fn3, CallSpec.a64, List.map, matchGprList]
    have hToNat : (BitVec.ofNat 64 n).toNat = n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
    refine Entails.trans (by sep_perm : _ ⊢ emp ∗ (ptsTo dst .full dstBs ∗ ptsTo src .full srcBs)) ?_
    exact sepConj_mono (pure_intro ⟨by rw [hDstLen, hToNat], by rw [hSrcLen, hToNat],
      by rw [hToNat]; exact hDstVa, by rw [hToNat]; exact hSrcVa⟩) Entails.rfl
  · refine arm64V4Arch.logic.sepForallT_intro fun rets => sepImp_intro ?_
    cases rets with
    | cons _ _ =>
      dsimp only [sp, V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, ipnsortMemcpySpec,
        CallSpec.fn3_void, CallSpec.fn3, CallSpec.a64, List.map, matchGprList]
      refine Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ F) (pure_sepConj_elim_left False.elim)
    | nil =>
      dsimp only [sp, V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, ipnsortMemcpySpec,
        CallSpec.fn3_void, CallSpec.fn3, CallSpec.a64, List.map, matchGprList, List.reverse]
      refine Entails.trans (by sep_perm : _ ⊢ ptsTo dst .full srcBs ∗ ptsTo src .full srcBs ∗ F) ?_
      exact hCont

/-! ## 2. Pivot Selection (`blk 8 → blk 11`) -/

/-- Pure `BufReaches` proof for inline median-of-3 (`blk 9 → blk 11`, `33 ≤ len < 64`). -/
private theorem dq8_median3_inline_buf
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (scPtr ptr scCap scPtrM1 lim64 anc cmp fp : BitVec 64) (xs : List (BitVec 8))
    (hLenLo : 33 ≤ xs.length) (hLenHi : xs.length < 64) :
    let s := xs.length / 8
    BufReaches dq8PartPfn symAddr ab tls
      (fun out m' => ∃ pivIdx : Nat,
        pivIdx < xs.length ∧
        out = .jump 11 [.int .w64 (ptr + BitVec.ofNat 64 pivIdx),
          .int .w64 scPtr, .int .w64 ptr, .int .w64 scCap, .int .w64 scPtrM1,
          .int .w64 lim64, .int .w64 (BitVec.ofNat 64 xs.length),
          .int .w64 anc, .int .w64 cmp, .int .w64 fp] [] ∧
        m' = [BufCell.init ptr .full (u8ListBytes xs)])
      9 [.int .w64 (ptr + BitVec.ofNat 64 (4 * s)), .int .w64 (ptr + BitVec.ofNat 64 (7 * s)),
         .int .w64 scPtr, .int .w64 ptr, .int .w64 scCap, .int .w64 scPtrM1,
         .int .w64 lim64, .int .w64 (BitVec.ofNat 64 xs.length),
         .int .w64 anc, .int .w64 cmp, .int .w64 fp] []
      [BufCell.init ptr .full (u8ListBytes xs)] := by
  intro s
  buf_enter
  buf_load 0; · exact bufCell_read_u8List_addr ptr ptr .full xs (i := 0) (by simp) (by omega) (by omega)
  buf_load 0; · exact bufCell_read_u8List_addr ptr _ .full xs rfl (by omega) (by omega)
  buf_load 0; · exact bufCell_read_u8List_addr ptr _ .full xs rfl (by omega) (by omega)
  buf_pure 8; buf_pure 8; buf_pure 10; buf_br
  -- Result of nested `if`s is one of `ptr` (= `ptr + 0`), `ptr + 4*s`, or `ptr + 7*s`.
  have hRes : ∀ (b1 b2 b3 : Bool), ∃ pivIdx : Nat, pivIdx < xs.length ∧
      (if (((if b1 = true then 0#32 else 1#32) ^^^ (if b2 = true then 0#32 else 1#32)) != 0#32) = true
       then ptr
       else if (((if b1 = true then 0#32 else 1#32) ^^^ (if b3 = true then 0#32 else 1#32)) != 0#32) = true
       then ptr + BitVec.ofNat 64 (7 * s)
       else ptr + BitVec.ofNat 64 (4 * s)) = ptr + BitVec.ofNat 64 pivIdx := fun b1 b2 b3 => by
    cases b1 <;> cases b2 <;> cases b3 <;>
      simp only [↓reduceIte, Bool.false_eq_true,
        show (0#32 ^^^ 0#32 != 0#32) = false from rfl,
        show (0#32 ^^^ 1#32 != 0#32) = true from rfl,
        show (1#32 ^^^ 0#32 != 0#32) = true from rfl,
        show (1#32 ^^^ 1#32 != 0#32) = false from rfl] <;>
      first
      | exact ⟨0, by omega, (BitVec.add_zero ptr).symm⟩
      | exact ⟨7 * s, by omega, rfl⟩
      | exact ⟨4 * s, by omega, rfl⟩
  rcases hRes ((BitVec.zeroExtend 32 xs[4 * s]).ule (BitVec.zeroExtend 32 xs[0]))
    ((BitVec.zeroExtend 32 xs[7 * s]).ule (BitVec.zeroExtend 32 xs[0]))
    ((BitVec.zeroExtend 32 xs[7 * s]).ule (BitVec.zeroExtend 32 xs[4 * s])) with ⟨pivIdx, hLt, hEq⟩
  rw [hEq]
  exact BufReachesAux.done _ _ _ _ ⟨pivIdx, hLt, rfl, rfl⟩

/-- Tier-0 `wpBlockTerm` proof for pivot selection (`blk 8 → blk 11`). -/
public theorem driftQuicksortU8_choose_pivot_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {d : Nat} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (hP1 : P.fns 1 = none) (medStack : Nat)
    (scPtr ptr scCap scPtrM1 lim64 anc cmp fp : BitVec 64)
    (xs : List (BitVec 8)) (F : SepProp)
    (hMed3 : ext.calls 1 21 (V4CallSpec.ofCallSpecExact 21 4 1
      (median3RecU8Spec .full ptr xs 0 (4 * (xs.length / 8)) (7 * (xs.length / 8)) (xs.length / 8) medStack)))
    (hLenLo : 33 ≤ xs.length) (hLenHi : xs.length < 2 ^ 30)
    (hCont : ∀ pivIdx : Nat, pivIdx < xs.length →
      (ptsTo ptr .full (u8ListBytes xs) ∗ F) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
          driftQuicksortU8_l2 ab post tailPost onExit
          11 [.int .w64 (ptr + BitVec.ofNat 64 pivIdx),
              .int .w64 scPtr, .int .w64 ptr, .int .w64 scCap, .int .w64 scPtrM1,
              .int .w64 lim64, .int .w64 (BitVec.ofNat 64 xs.length),
              .int .w64 anc, .int .w64 cmp, .int .w64 fp]) :
    (ptsTo ptr .full (u8ListBytes xs) ∗ F) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        driftQuicksortU8_l2 ab post tailPost onExit
        8 [.int .w64 scPtr, .int .w64 ptr, .int .w64 scCap, .int .w64 scPtrM1,
           .int .w64 lim64, .int .w64 (BitVec.ofNat 64 xs.length),
           .int .w64 anc, .int .w64 cmp, .int .w64 fp] := by
  let s := xs.length / 8
  have hS : BitVec.ofNat 64 xs.length >>> 3 = BitVec.ofNat 64 s := bv64_lshr3_ofNat xs.length (by omega)
  have hS4 : BitVec.ofNat 64 s <<< 2 = BitVec.ofNat 64 (4 * s) := bv64_shl2_ofNat s (by omega)
  have hS7 : (ptr - BitVec.ofNat 64 s) + (BitVec.ofNat 64 s <<< 3) = ptr + BitVec.ofNat 64 (7 * s) :=
    bv64_sub_add_shl3 ptr s (by omega)
  prog_steps
  rw [hS, hS4, hS7]
  split
  · -- `len ≥ 64`: `blk 10` calls `median3_rec<u8>`
    rename_i hGe64
    have hGe64Nat : 64 ≤ xs.length := by
      simp only [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat] at hGe64
      rw [Nat.mod_eq_of_lt (by omega)] at hGe64; omega
    prog_steps
    refine dq8_median3_call hP1 hMed3
      (by simp [envGetList, envGet, s]) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) fun pivIdx hPivLt => ?_
    dsimp only [wpOps, wpTerm, envGetList, envGet]
    exact hCont pivIdx hPivLt
  · -- `33 ≤ len < 64`: `blk 9` inline median-of-3
    rename_i hLt64
    have hLt64Nat : xs.length < 64 := by
      simp only [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat] at hLt64
      rw [Nat.mod_eq_of_lt (by omega)] at hLt64; omega
    have hWp := dq8_wpBlockTerm_of_bufReaches_empty (P := P) (ext := ext) (cfg := cfg)
      (onExit := onExit) (d := d) (post := post) (tailPost := tailPost) (F := F)
      (dq8_median3_inline_buf ext.symAddr ab cfg.tlsBase scPtr ptr scCap scPtrM1 lim64 anc cmp fp xs
        hLenLo hLt64Nat)
      (fun nb nvs nrs m' ⟨pivIdx, hPivLt, hOut, hm'⟩ => by
        cases hOut; subst hm'
        change ((ptsTo ptr .full (u8ListBytes xs) ∗ emp) ∗ F) ⊢ _
        refine Entails.trans (by sep_perm : _ ⊢ ptsTo ptr .full (u8ListBytes xs) ∗ F) ?_
        exact hCont pivIdx hPivLt)
      (fun _ _ _ ⟨_, _, hOut, _⟩ => by cases hOut)
    change ((ptsTo ptr .full (u8ListBytes xs) ∗ emp) ∗ F) ⊢ _ at hWp
    refine Entails.trans (by sep_perm : _ ⊢ (ptsTo ptr .full (u8ListBytes xs) ∗ emp) ∗ F) ?_
    exact hWp

/-! ## 3. Normal Partition (`< pivVal` vs `≥ pivVal`: `blk 13 → blk 27`) -/

/-- Single phase of the `< pivVal` vs `≥ pivVal` stable partition (`blk 15 → blk 22`):
    scans indices `[i0 .. endIdx)` (using 4x-unrolled `blk 17` + 1x remainder `blk 20`). -/
private theorem dq8_normal_phase_buf
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (scPtr ptr scCap scPtrM1 lim64 anc cmp fp : BitVec 64)
    (xs sc0 : List (BitVec 8)) (pivIdx i0 endIdx : Nat)
    (hPivLt : pivIdx < xs.length) (hi0 : i0 ≤ endIdx) (hEndLe : endIdx ≤ xs.length)
    (hLenBound : xs.length < 2 ^ 30) (hPtrVa : ptr.toNat + xs.length < 2 ^ 64)
    (hScLen : sc0.length = xs.length)
    (hPart0 : SortPartBuf sc0 xs.length
      (sortFilterLt BitVec.toNat xs[pivIdx].toNat (xs.take i0))
      (sortFilterGe BitVec.toNat xs[pivIdx].toNat (xs.take i0))) :
    let pivVal := xs[pivIdx]
    let left0 := (sortFilterLt BitVec.toNat pivVal.toNat (xs.take i0)).length
    BufReaches dq8PartPfn symAddr ab tls
      (fun out m' => ∃ sc1 : List (BitVec 8),
        sc1.length = xs.length ∧
        SortPartBuf sc1 xs.length
          (sortFilterLt BitVec.toNat pivVal.toNat (xs.take endIdx))
          (sortFilterGe BitVec.toNat pivVal.toNat (xs.take endIdx)) ∧
        out = .jump 22
          [.int .w64 (scPtr + BitVec.ofNat 64 (xs.length - endIdx)),
           .int .w64 (ptr + BitVec.ofNat 64 endIdx),
           .int .w64 (BitVec.ofNat 64 endIdx),
           .int .w64 scPtr, .int .w64 ptr,
           .int .w64 (BitVec.ofNat 64 (sortFilterLt BitVec.toNat pivVal.toNat (xs.take endIdx)).length),
           .int .w64 scCap, .int .w64 scPtrM1, .int .w64 lim64,
           .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 anc, .int .w64 cmp,
           .int .w64 (BitVec.ofNat 64 pivIdx), .int .w64 fp] [] ∧
        m' = [BufCell.init ptr .full (u8ListBytes xs),
              BufCell.init scPtr .full (u8ListBytes sc1)])
      15 [.int .w64 (scPtr + BitVec.ofNat 64 (xs.length - i0)),
          .int .w64 (ptr + BitVec.ofNat 64 i0),
          .int .w64 (BitVec.ofNat 64 endIdx),
          .int .w64 scPtr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 left0),
          .int .w64 scCap, .int .w64 scPtrM1, .int .w64 lim64,
          .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 anc, .int .w64 cmp,
          .int .w64 (BitVec.ofNat 64 pivIdx), .int .w64 fp] []
      [BufCell.init ptr .full (u8ListBytes xs),
       BufCell.init scPtr .full (u8ListBytes sc0)] := by
  intro pivVal left0
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    ∃ sc1 : List (BitVec 8),
      sc1.length = xs.length ∧
      SortPartBuf sc1 xs.length
        (sortFilterLt BitVec.toNat pivVal.toNat (xs.take endIdx))
        (sortFilterGe BitVec.toNat pivVal.toNat (xs.take endIdx)) ∧
      out = .jump 22
        [.int .w64 (scPtr + BitVec.ofNat 64 (xs.length - endIdx)),
         .int .w64 (ptr + BitVec.ofNat 64 endIdx),
         .int .w64 (BitVec.ofNat 64 endIdx),
         .int .w64 scPtr, .int .w64 ptr,
         .int .w64 (BitVec.ofNat 64 (sortFilterLt BitVec.toNat pivVal.toNat (xs.take endIdx)).length),
         .int .w64 scCap, .int .w64 scPtrM1, .int .w64 lim64,
         .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 anc, .int .w64 cmp,
         .int .w64 (BitVec.ofNat 64 pivIdx), .int .w64 fp] [] ∧
      m' = [BufCell.init ptr .full (u8ListBytes xs), BufCell.init scPtr .full (u8ListBytes sc1)]
  show BufReaches dq8PartPfn symAddr ab tls Stop _ _ _ _
  -- Helper: from `blk 18` (remainder loop `[i .. endIdx)`) to `Stop`
  have hFrom18 : ∀ (i : Nat) (sc : List (BitVec 8)),
      i ≤ endIdx → sc.length = xs.length →
      SortPartBuf sc xs.length
        (sortFilterLt BitVec.toNat pivVal.toNat (xs.take i))
        (sortFilterGe BitVec.toNat pivVal.toNat (xs.take i)) →
      BufReaches dq8PartPfn symAddr ab tls Stop
        18 [.int .w64 (scPtr + BitVec.ofNat 64 (xs.length - i)),
            .int .w64 (ptr + BitVec.ofNat 64 i),
            .int .w64 (BitVec.ofNat 64 endIdx),
            .int .w64 scPtr, .int .w64 ptr,
            .int .w64 (BitVec.ofNat 64 (sortFilterLt BitVec.toNat pivVal.toNat (xs.take i)).length),
            .int .w64 scCap, .int .w64 scPtrM1, .int .w64 lim64,
            .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 anc, .int .w64 cmp,
            .int .w64 (BitVec.ofNat 64 pivIdx), .int .w64 fp] []
        [BufCell.init ptr .full (u8ListBytes xs), BufCell.init scPtr .full (u8ListBytes sc)] := by
    intro i sc hiEnd hScL hPart
    buf_enter; buf_pure 2; buf_branch
    · rename_i hGe
      have hEq : i = endIdx := by
        rw [BitVec.ule_iff_le, bv64_ptr_add_le_iff (by omega) (by omega) hPtrVa] at hGe; omega
      subst hEq
      exact BufReachesAux.done _ _ _ _ ⟨sc, hScL, hPart, rfl, rfl⟩
    · rename_i hLt
      have hiLt : i < endIdx := by
        rw [BitVec.ule_iff_le, bv64_ptr_add_le_iff (by omega) (by omega) hPtrVa] at hLt; omega
      buf_enter; buf_pure 3
      buf_load 0; · exact bufCell_read_u8List_addr ptr _ .full xs rfl hPivLt (by omega)
      buf_pure 3; buf_br
      have hEndRing : ((ptr + BitVec.ofNat 64 i) + ptr) +
          (BitVec.ofNat 64 endIdx - (ptr + BitVec.ofNat 64 i)) = ptr + BitVec.ofNat 64 endIdx :=
        bv64_end_ptr_ring ptr (BitVec.ofNat 64 i) (BitVec.ofNat 64 endIdx)
      have hCnt : (ptr + BitVec.ofNat 64 endIdx) - (ptr + BitVec.ofNat 64 i) =
          BitVec.ofNat 64 (endIdx - i) := by
        have h1 : BitVec.ofNat 64 endIdx = BitVec.ofNat 64 i + BitVec.ofNat 64 (endIdx - i) := by
          apply BitVec.eq_of_toNat_eq; simp; omega
        rw [h1]; bv_omega
      rw [hEndRing, hCnt]
      have hRemLoop : ∀ (rem j : Nat) (scCur : List (BitVec 8)),
          rem = endIdx - j → j < endIdx → scCur.length = xs.length →
          SortPartBuf scCur xs.length
            (sortFilterLt BitVec.toNat pivVal.toNat (xs.take j))
            (sortFilterGe BitVec.toNat pivVal.toNat (xs.take j)) →
          BufReaches dq8PartPfn symAddr ab tls Stop
            20 [.int .w64 (scPtr + BitVec.ofNat 64 (xs.length - j)),
                .int .w64 (ptr + BitVec.ofNat 64 j),
                .int .w64 (BitVec.ofNat 64 endIdx),
                .int .w64 (ptr + BitVec.ofNat 64 endIdx),
                .int .w64 (BitVec.zeroExtend 64 pivVal),
                .int .w64 (BitVec.ofNat 64 rem),
                .int .w64 scPtr, .int .w64 ptr,
                .int .w64 (BitVec.ofNat 64 (sortFilterLt BitVec.toNat pivVal.toNat (xs.take j)).length),
                .int .w64 scCap, .int .w64 scPtrM1, .int .w64 lim64,
                .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 anc, .int .w64 cmp,
                .int .w64 (BitVec.ofNat 64 pivIdx), .int .w64 fp] []
            [BufCell.init ptr .full (u8ListBytes xs), BufCell.init scPtr .full (u8ListBytes scCur)] := by
        intro rem; induction rem with
        | zero => intro j _ hrem hj; omega
        | succ rem' ihR =>
          intro j scCur hrem hj hScCL hPartC
          have hjXs : j < xs.length := by omega
          let L := sortFilterLt BitVec.toNat pivVal.toNat (xs.take j)
          let R := sortFilterGe BitVec.toNat pivVal.toNat (xs.take j)
          have hLR : L.length + R.length = j := by
            simpa [L, R, List.length_take, Nat.min_eq_left (by omega : j ≤ xs.length)] using
              sortFilterLt_ge_len (key := BitVec.toNat) pivVal.toNat (xs.take j)
          buf_enter; buf_pure 2
          buf_load 0; · exact bufCell_read_u8List_addr ptr _ .full xs rfl hjXs (by omega)
          buf_pure 8
          let goL : Bool := decide (xs[j].toNat < pivVal.toNat)
          have hCmp : (BitVec.zeroExtend 32 xs[j]).ult (BitVec.zeroExtend 32 pivVal) = goL := by
            apply Bool.eq_iff_iff.mpr; simp [goL, BitVec.ult_iff_lt, bv8_zext32_lt_iff]
          have hNotGe : (BitVec.zeroExtend 32 pivVal).ule (BitVec.zeroExtend 32 xs[j]) = !goL := by
            apply Bool.eq_iff_iff.mpr; simp [goL, BitVec.ule_iff_le, bv8_zext32_le_iff]
          have hWAddr : (if (BitVec.zeroExtend 32 xs[j]).ult (BitVec.zeroExtend 32 pivVal) = true
              then scPtr else scPtr + BitVec.ofNat 64 (xs.length - j) - 1#64) +
              BitVec.ofNat 64 L.length =
              scPtr + BitVec.ofNat 64 (if goL = true then L.length else xs.length - 1 - R.length) := by
            rw [hCmp]; exact sortPartBuf_write_addr scPtr xs.length j L.length R.length goL hLR hjXs
          buf_store 1
          · exact bufCell_write_u8List_addr scPtr _ scCur xs[j]
              (by rw [bv8_zext64_trunc32]; exact hWAddr) (by cases goL <;> simp <;> omega) (by omega)
          buf_pure 6
          have hStep := hPartC.step (by simpa [L, R] using show L.length + R.length < xs.length by omega) goL xs[j]
          have hTakeL : sortFilterLt BitVec.toNat pivVal.toNat (xs.take (j + 1)) =
              if goL = true then L ++ [xs[j]] else L := by
            simpa [L, goL] using sortFilterLt_take_succ (key := BitVec.toNat) (ws := xs) (pk := pivVal.toNat) hjXs
          have hTakeR : sortFilterGe BitVec.toNat pivVal.toNat (xs.take (j + 1)) =
              if goL = true then R else R ++ [xs[j]] := by
            simpa [R, goL] using sortFilterGe_take_succ (key := BitVec.toNat) (ws := xs) (pk := pivVal.toNat) hjXs
          rw [← hTakeL, ← hTakeR] at hStep
          have hNextL : (if (BitVec.zeroExtend 32 pivVal).ule (BitVec.zeroExtend 32 xs[j]) = true
              then BitVec.ofNat 64 L.length else BitVec.ofNat 64 L.length + 1#64) =
              BitVec.ofNat 64 (sortFilterLt BitVec.toNat pivVal.toNat (xs.take (j + 1))).length := by
            rw [hNotGe, hTakeL]; cases goL <;> simp
            apply BitVec.eq_of_toNat_eq; simp
          have hNextSc : scPtr + BitVec.ofNat 64 (xs.length - j) - 1#64 =
              scPtr + BitVec.ofNat 64 (xs.length - (j + 1)) := by
            rw [bv64_add_ofNat_sub scPtr (by omega : 1 ≤ xs.length - j)]
            rfl
          have hNextPtr : ptr + BitVec.ofNat 64 j + 1#64 = ptr + BitVec.ofNat 64 (j + 1) :=
            bv64_add_ofNat_add ptr j 1
          have hRemSub : BitVec.ofNat 64 (rem' + 1) - 1#64 = BitVec.ofNat 64 rem' := by
            apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub_of_le]
            · simp [Nat.mod_eq_of_lt (by omega : rem' + 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : rem' < 2 ^ 64)]
            · simp [BitVec.le_def, Nat.mod_eq_of_lt (by omega : rem' + 1 < 2 ^ 64)]
          buf_branch
          · rename_i hNe
            have hRemPos : rem' ≠ 0 := by
              intro h0; subst h0; simp only [bne_iff_ne, ne_eq] at hNe; exact hNe (by decide)
            rw [hNextSc, hNextPtr, bv8_zext64_trunc32, hNextL, hRemSub]
            exact ihR (j + 1) _ (by omega) (by omega) (by simp [hScCL]) hStep
          · rename_i hEq1
            have hRem0 : rem' = 0 := by
              simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hEq1
              have h1 := congrArg BitVec.toNat hEq1
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem' + 1 < 2 ^ 64)] at h1; omega
            have hjEnd : j + 1 = endIdx := by omega
            buf_enter; buf_pure 2; buf_br
            rw [hNextSc, bv8_zext64_trunc32, hNextL, hjEnd]
            exact BufReachesAux.done _ _ _ _ ⟨_, by simp [hScCL], by simpa [hjEnd] using hStep, rfl, rfl⟩
      exact hRemLoop (endIdx - i) i sc rfl hiLt hScL hPart
  -- Now step `blk 15`: either jump directly to `blk 18`, or run 4x-unrolled `blk 16 -> blk 17` loop
  buf_enter; buf_pure 7
  let bound := if endIdx < 3 then 0 else endIdx - 3
  have hBoundBv : (if (BitVec.ofNat 64 endIdx).ult 3#64 = true then 0#64
      else BitVec.ofNat 64 endIdx - 3#64) = BitVec.ofNat 64 bound := by
    by_cases h3 : endIdx < 3
    · have hT : (BitVec.ofNat 64 endIdx).ult 3#64 = true := by
        simp [BitVec.ult_iff_lt, BitVec.lt_def, Nat.mod_eq_of_lt (by omega : endIdx < 2 ^ 64), h3]
      simp [bound, h3, hT]
    · have hF : (BitVec.ofNat 64 endIdx).ult 3#64 = false := by
        rw [Bool.eq_false_iff]
        simp [BitVec.ult_iff_lt, BitVec.lt_def, Nat.mod_eq_of_lt (by omega : endIdx < 2 ^ 64)]; omega
      simp only [bound, h3, hF, Bool.false_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub_of_le]
      · simp [Nat.mod_eq_of_lt (by omega : endIdx < 2 ^ 64), Nat.mod_eq_of_lt (by omega : endIdx - 3 < 2 ^ 64)]
      · simp [BitVec.le_def, Nat.mod_eq_of_lt (by omega : endIdx < 2 ^ 64)]; omega
  have hBoundLe : bound ≤ xs.length := by dsimp [bound]; split <;> omega
  rw [hBoundBv]
  buf_branch
  · rename_i hGe
    exact hFrom18 i0 sc0 hi0 hScLen hPart0
  · rename_i hLt
    have hi0LtB : i0 < bound := by
      rw [BitVec.ule_iff_le, bv64_ptr_add_le_iff (by omega) (by omega) hPtrVa] at hLt; omega
    buf_enter; buf_pure 1
    buf_load 0; · exact bufCell_read_u8List_addr ptr _ .full xs rfl hPivLt (by omega)
    buf_pure 1; buf_br
    -- Strong induction on `bound - i` for the 4x-unrolled `blk 17` loop
    have hUnroll : ∀ (fuel i : Nat) (sc : List (BitVec 8)),
        bound - i ≤ fuel → i < bound → sc.length = xs.length →
        SortPartBuf sc xs.length
          (sortFilterLt BitVec.toNat pivVal.toNat (xs.take i))
          (sortFilterGe BitVec.toNat pivVal.toNat (xs.take i)) →
        BufReaches dq8PartPfn symAddr ab tls Stop
          17 [.int .w64 (scPtr + BitVec.ofNat 64 (xs.length - i)),
              .int .w64 (ptr + BitVec.ofNat 64 i),
              .int .w64 (BitVec.ofNat 64 endIdx),
              .int .w64 (ptr + BitVec.ofNat 64 bound),
              .int .w64 (BitVec.zeroExtend 64 pivVal),
              .int .w64 scPtr, .int .w64 ptr,
              .int .w64 (BitVec.ofNat 64 (sortFilterLt BitVec.toNat pivVal.toNat (xs.take i)).length),
              .int .w64 scCap, .int .w64 scPtrM1, .int .w64 lim64,
              .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 anc, .int .w64 cmp,
              .int .w64 (BitVec.ofNat 64 pivIdx), .int .w64 fp] []
          [BufCell.init ptr .full (u8ListBytes xs), BufCell.init scPtr .full (u8ListBytes sc)] := by
      intro fuel; induction fuel with
      | zero => intro i _ hle hlt; omega
      | succ fuel' ihU =>
        intro i sc hfuel hiB hScL hPart
        have hEndGe3 : 3 ≤ endIdx := by
          by_cases h3 : endIdx < 3
          · simp [bound, h3] at hiB
          · omega
        have hi4 : i + 4 ≤ endIdx := by
          have : bound = endIdx - 3 := by simp [bound, show ¬ endIdx < 3 by omega]
          omega
        -- Step 0..3 setup: `L_t`, `R_t`, `go_t`
        let go0 : Bool := decide (xs[i].toNat < pivVal.toNat)
        let go1 : Bool := decide (xs[i + 1].toNat < pivVal.toNat)
        let go2 : Bool := decide (xs[i + 2].toNat < pivVal.toNat)
        let go3 : Bool := decide (xs[i + 3].toNat < pivVal.toNat)
        let L0 := sortFilterLt BitVec.toNat pivVal.toNat (xs.take i)
        let R0 := sortFilterGe BitVec.toNat pivVal.toNat (xs.take i)
        let L1 := sortFilterLt BitVec.toNat pivVal.toNat (xs.take (i + 1))
        let R1 := sortFilterGe BitVec.toNat pivVal.toNat (xs.take (i + 1))
        let L2 := sortFilterLt BitVec.toNat pivVal.toNat (xs.take (i + 2))
        let R2 := sortFilterGe BitVec.toNat pivVal.toNat (xs.take (i + 2))
        let L3 := sortFilterLt BitVec.toNat pivVal.toNat (xs.take (i + 3))
        let R3 := sortFilterGe BitVec.toNat pivVal.toNat (xs.take (i + 3))
        let L4 := sortFilterLt BitVec.toNat pivVal.toNat (xs.take (i + 4))
        let R4 := sortFilterGe BitVec.toNat pivVal.toNat (xs.take (i + 4))
        have hSum0 : L0.length + R0.length = i := by
          simpa [L0, R0, List.length_take, Nat.min_eq_left (by omega : i ≤ xs.length)] using
            sortFilterLt_ge_len (key := BitVec.toNat) pivVal.toNat (xs.take i)
        have hSum1 : L1.length + R1.length = i + 1 := by
          simpa [L1, R1, List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ xs.length)] using
            sortFilterLt_ge_len (key := BitVec.toNat) pivVal.toNat (xs.take (i + 1))
        have hSum2 : L2.length + R2.length = i + 2 := by
          simpa [L2, R2, List.length_take, Nat.min_eq_left (by omega : i + 2 ≤ xs.length)] using
            sortFilterLt_ge_len (key := BitVec.toNat) pivVal.toNat (xs.take (i + 2))
        have hSum3 : L3.length + R3.length = i + 3 := by
          simpa [L3, R3, List.length_take, Nat.min_eq_left (by omega : i + 3 ≤ xs.length)] using
            sortFilterLt_ge_len (key := BitVec.toNat) pivVal.toNat (xs.take (i + 3))
        have hTakeL1 : L1 = if go0 = true then L0 ++ [xs[i]] else L0 := by
          simpa [L0, L1, go0] using sortFilterLt_take_succ (key := BitVec.toNat) (ws := xs) (pk := pivVal.toNat) (by omega : i < xs.length)
        have hTakeR1 : R1 = if go0 = true then R0 else R0 ++ [xs[i]] := by
          simpa [R0, R1, go0] using sortFilterGe_take_succ (key := BitVec.toNat) (ws := xs) (pk := pivVal.toNat) (by omega : i < xs.length)
        have hTakeL2 : L2 = if go1 = true then L1 ++ [xs[i + 1]] else L1 := by
          simpa [L1, L2, go1] using sortFilterLt_take_succ (key := BitVec.toNat) (ws := xs) (pk := pivVal.toNat) (by omega : i + 1 < xs.length)
        have hTakeR2 : R2 = if go1 = true then R1 else R1 ++ [xs[i + 1]] := by
          simpa [R1, R2, go1] using sortFilterGe_take_succ (key := BitVec.toNat) (ws := xs) (pk := pivVal.toNat) (by omega : i + 1 < xs.length)
        have hTakeL3 : L3 = if go2 = true then L2 ++ [xs[i + 2]] else L2 := by
          simpa [L2, L3, go2] using sortFilterLt_take_succ (key := BitVec.toNat) (ws := xs) (pk := pivVal.toNat) (by omega : i + 2 < xs.length)
        have hTakeR3 : R3 = if go2 = true then R2 else R2 ++ [xs[i + 2]] := by
          simpa [R2, R3, go2] using sortFilterGe_take_succ (key := BitVec.toNat) (ws := xs) (pk := pivVal.toNat) (by omega : i + 2 < xs.length)
        have hTakeL4 : L4 = if go3 = true then L3 ++ [xs[i + 3]] else L3 := by
          simpa [L3, L4, go3] using sortFilterLt_take_succ (key := BitVec.toNat) (ws := xs) (pk := pivVal.toNat) (by omega : i + 3 < xs.length)
        have hTakeR4 : R4 = if go3 = true then R3 else R3 ++ [xs[i + 3]] := by
          simpa [R3, R4, go3] using sortFilterGe_take_succ (key := BitVec.toNat) (ws := xs) (pk := pivVal.toNat) (by omega : i + 3 < xs.length)
        have hUlt : ∀ a : BitVec 8, (BitVec.zeroExtend 32 a).ult (BitVec.zeroExtend 32 pivVal) =
            decide (a.toNat < pivVal.toNat) := fun a => by
          apply Bool.eq_iff_iff.mpr; simp [BitVec.ult_iff_lt, bv8_zext32_lt_iff]
        have hUle : ∀ a : BitVec 8, (BitVec.zeroExtend 32 pivVal).ule (BitVec.zeroExtend 32 a) =
            !decide (a.toNat < pivVal.toNat) := fun a => by
          apply Bool.eq_iff_iff.mpr; simp [BitVec.ule_iff_le, bv8_zext32_le_iff]
        have hIncL : ∀ (n : Nat) (b : Bool),
            (if (!b) = true then BitVec.ofNat 64 n else BitVec.ofNat 64 n + 1#64) =
              BitVec.ofNat 64 (if b = true then n + 1 else n) := fun n b => by
          cases b <;> simp; apply BitVec.eq_of_toNat_eq; simp
        have hL1Len : (if decide (xs[i].toNat < pivVal.toNat) = true
            then (sortFilterLt BitVec.toNat pivVal.toNat (xs.take i)).length + 1
            else (sortFilterLt BitVec.toNat pivVal.toNat (xs.take i)).length) = L1.length := by
          rw [hTakeL1]; change (if go0 = true then L0.length + 1 else L0.length) = _; cases go0 <;> simp
        have hL2Len : (if decide (xs[i + 1].toNat < pivVal.toNat) = true then L1.length + 1 else L1.length) = L2.length := by
          rw [hTakeL2]; change (if go1 = true then L1.length + 1 else L1.length) = _; cases go1 <;> simp
        have hL3Len : (if decide (xs[i + 2].toNat < pivVal.toNat) = true then L2.length + 1 else L2.length) = L3.length := by
          rw [hTakeL3]; change (if go2 = true then L2.length + 1 else L2.length) = _; cases go2 <;> simp
        have hL4Len : (if decide (xs[i + 3].toNat < pivVal.toNat) = true then L3.length + 1 else L3.length) = L4.length := by
          rw [hTakeL4]; change (if go3 = true then L3.length + 1 else L3.length) = _; cases go3 <;> simp
        -- Execute `blk 17`: 3 loads, store 0, pure, store 1, load 3, pure, store 2, pure, store 3
        buf_enter
        buf_load 0; · exact bufCell_read_u8List_addr ptr _ .full xs rfl (by omega) (by omega)
        buf_pure 4
        buf_load 0; · exact bufCell_read_u8List_addr ptr _ .full xs (bv64_add_ofNat_add ptr i 1) (by omega) (by omega)
        buf_pure 4
        buf_load 0; · exact bufCell_read_u8List_addr ptr _ .full xs (bv64_add_ofNat_add ptr i 2) (by omega) (by omega)
        buf_pure 6
        -- Store 0 (`xs[i]`)
        have hA0 : (if (BitVec.zeroExtend 32 xs[i]).ult (BitVec.zeroExtend 32 pivVal) = true
            then scPtr else scPtr + BitVec.ofNat 64 (xs.length - i) - 1#64) + BitVec.ofNat 64 L0.length =
            scPtr + BitVec.ofNat 64 (if go0 = true then L0.length else xs.length - 1 - R0.length) := by
          rw [hUlt]; exact sortPartBuf_write_addr scPtr xs.length i L0.length R0.length go0 hSum0 (by omega)
        buf_store 1
        · exact bufCell_write_u8List_addr scPtr _ sc xs[i] (by rw [bv8_zext64_trunc32]; exact hA0)
            (by cases go0 <;> simp <;> omega) (by omega)
        buf_pure 8; buf_pure 9
        -- Normalize `L1.length` in env before Store 1
        simp only [bv8_zext64_trunc32, hUle, hUlt, hIncL, hL1Len]
        have hA1 : (if go1 = true then scPtr else scPtr + BitVec.ofNat 64 (xs.length - i) - 2#64) +
            BitVec.ofNat 64 L1.length =
            scPtr + BitVec.ofNat 64 (if go1 = true then L1.length else xs.length - 1 - R1.length) :=
          sortPartBuf_write_addr_off scPtr xs.length i 2 L1.length R1.length go1 (by omega) hSum1 (by omega)
        buf_store 1
        · exact bufCell_write_u8List_addr scPtr _ _ xs[i + 1] hA1
            (by cases go1 <;> simp [hScL] <;> omega) (by simp [hScL]; omega)
        buf_pure 2
        buf_load 0; · exact bufCell_read_u8List_addr ptr _ .full xs (bv64_add_ofNat_add ptr i 3) (by omega) (by omega)
        buf_pure 7
        simp only [hL2Len]
        have hA2 : (if go2 = true then scPtr else scPtr + BitVec.ofNat 64 (xs.length - i) - 3#64) +
            BitVec.ofNat 64 L2.length =
            scPtr + BitVec.ofNat 64 (if go2 = true then L2.length else xs.length - 1 - R2.length) :=
          sortPartBuf_write_addr_off scPtr xs.length i 3 L2.length R2.length go2 (by omega) hSum2 (by omega)
        buf_store 1
        · exact bufCell_write_u8List_addr scPtr _ _ xs[i + 2] hA2
            (by cases go2 <;> simp [hScL] <;> omega) (by simp [hScL]; omega)
        buf_pure 6; buf_pure 6
        simp only [bv8_zext64_trunc32, hUle, hUlt, hIncL, hL3Len, hL4Len]
        have hA3 : (if go3 = true then scPtr else scPtr + BitVec.ofNat 64 (xs.length - i) - 4#64) +
            BitVec.ofNat 64 L3.length =
            scPtr + BitVec.ofNat 64 (if go3 = true then L3.length else xs.length - 1 - R3.length) :=
          sortPartBuf_write_addr_off scPtr xs.length i 4 L3.length R3.length go3 (by omega) hSum3 (by omega)
        buf_store 1
        · exact bufCell_write_u8List_addr scPtr _ _ xs[i + 3] hA3
            (by cases go3 <;> simp [hScL] <;> omega) (by simp [hScL]; omega)
        buf_pure 1
        have hPart1 := hPart.step (by simpa [L0, R0] using show L0.length + R0.length < xs.length by omega) go0 xs[i]
        rw [← hTakeL1, ← hTakeR1] at hPart1
        have hPart2 := hPart1.step (by omega) go1 xs[i + 1]
        rw [← hTakeL2, ← hTakeR2] at hPart2
        have hPart3 := hPart2.step (by omega) go2 xs[i + 2]
        rw [← hTakeL3, ← hTakeR3] at hPart3
        have hPart4 := hPart3.step (by omega) go3 xs[i + 3]
        rw [← hTakeL4, ← hTakeR4] at hPart4
        have hNextSc : scPtr + BitVec.ofNat 64 (xs.length - i) - 4#64 =
            scPtr + BitVec.ofNat 64 (xs.length - (i + 4)) := by
          rw [bv64_add_ofNat_sub scPtr (by omega : 4 ≤ xs.length - i)]
          rfl
        have hNextPtr : ptr + BitVec.ofNat 64 i + 4#64 = ptr + BitVec.ofNat 64 (i + 4) :=
          bv64_add_ofNat_add ptr i 4
        rw [hNextSc, hNextPtr]
        buf_branch
        · rename_i hStillLt
          have hLtB' : i + 4 < bound := by
            rw [BitVec.ult_iff_lt, bv64_ptr_add_lt_iff (by omega) (by omega) hPtrVa] at hStillLt; exact hStillLt
          exact ihU (i + 4) _ (by omega) hLtB' (by simp [hScL]) hPart4
        · rename_i _
          exact hFrom18 (i + 4) _ (by omega) (by simp [hScL]) hPart4
    exact hUnroll (bound - i0) i0 sc0 (Nat.le_refl _) hi0LtB hScLen hPart0

/-- Full 2-phase `< pivVal` vs `≥ pivVal` stable partition (`blk 13 → blk 24`). -/
private theorem dq8_normal_part_buf
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (scPtr ptr scPtrM1 lim64 anc cmp fp : BitVec 64)
    (xs sc0 : List (BitVec 8)) (scLen pivIdx : Nat)
    (hPivLt : pivIdx < xs.length) (hLenBound : xs.length < 2 ^ 30)
    (hScCap : xs.length ≤ scLen) (hScBound : scLen ≤ 2 ^ 63)
    (hPtrVa : ptr.toNat + xs.length < 2 ^ 64) (hScLen : sc0.length = xs.length) :
    let pivVal := xs[pivIdx]
    BufReaches dq8PartPfn symAddr ab tls
      (fun out m' => ∃ sc1 : List (BitVec 8),
        sc1.length = xs.length ∧
        SortPartBuf sc1 xs.length
          (sortFilterLt BitVec.toNat pivVal.toNat xs)
          (sortFilterGe BitVec.toNat pivVal.toNat xs) ∧
        out = .jump 24
          [.int .w64 scPtr, .int .w64 ptr,
           .int .w64 (BitVec.ofNat 64 (sortFilterLt BitVec.toNat pivVal.toNat xs).length),
           .int .w64 (BitVec.ofNat 64 scLen), .int .w64 scPtrM1, .int .w64 lim64,
           .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 anc, .int .w64 cmp,
           .int .w64 (BitVec.ofNat 64 pivIdx), .int .w64 fp] [] ∧
        m' = [BufCell.init ptr .full (u8ListBytes xs),
              BufCell.init scPtr .full (u8ListBytes sc1)])
      13 [.int .w64 scPtr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 scLen), .int .w64 scPtrM1,
          .int .w64 lim64, .int .w64 (BitVec.ofNat 64 xs.length),
          .int .w64 anc, .int .w64 cmp, .int .w64 (BitVec.ofNat 64 pivIdx), .int .w64 fp] []
      [BufCell.init ptr .full (u8ListBytes xs),
       BufCell.init scPtr .full (u8ListBytes sc0)] := by
  intro pivVal
  buf_enter; buf_pure 1; buf_branch
  · rename_i hBad
    exfalso; simp only [BitVec.ult_iff_lt, BitVec.lt_def, BitVec.toNat_ofNat] at hBad
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hBad; omega
  · rename_i _
    buf_enter; buf_pure 6; buf_br
    -- Phase 1: `i = 0 .. pivIdx`
    have hP1 := dq8_normal_phase_buf symAddr ab tls scPtr ptr (BitVec.ofNat 64 scLen) scPtrM1
      lim64 anc cmp fp xs sc0 pivIdx 0 pivIdx hPivLt (Nat.zero_le _) (by omega)
      hLenBound hPtrVa hScLen (by simpa [sortFilterLt, sortFilterGe] using SortPartBuf.init (by omega : xs.length ≤ sc0.length))
    have hNilLt : (sortFilterLt BitVec.toNat xs[pivIdx].toNat ([] : List (BitVec 8))).length = 0 := rfl
    simp only [Nat.sub_zero, List.take_zero, hNilLt, BitVec.add_zero] at hP1
    refine dq8_bufReaches_bind hP1
      (fun _ _ _ ⟨_, _, _, hOut, _⟩ => by cases hOut)
      (fun nb nvs nrs m1 ⟨sc1, h1Len, hPart1, hOut, hm1⟩ => ?_)
    cases hOut; subst hm1
    -- `blk 22`: `pivIdx ≠ xs.length` → `blk 23` (push pivot right!)
    buf_enter; buf_pure 1; buf_branch
    · rename_i hEq
      exfalso
      simp only [beq_iff_eq] at hEq
      have h1 := congrArg BitVec.toNat hEq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pivIdx < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : xs.length < 2 ^ 64)] at h1; omega
    · rename_i _
      let L1 := sortFilterLt BitVec.toNat pivVal.toNat (xs.take pivIdx)
      let R1 := sortFilterGe BitVec.toNat pivVal.toNat (xs.take pivIdx)
      have hLR1 : L1.length + R1.length = pivIdx := by
        simpa [L1, R1, List.length_take, Nat.min_eq_left (by omega : pivIdx ≤ xs.length)] using
          sortFilterLt_ge_len (key := BitVec.toNat) pivVal.toNat (xs.take pivIdx)
      buf_enter; buf_pure 4
      buf_load 0; · exact bufCell_read_u8List_addr ptr _ .full xs rfl hPivLt (by omega)
      buf_pure 1
      have hPivAddr : (scPtr + BitVec.ofNat 64 (xs.length - pivIdx) - 1#64) + BitVec.ofNat 64 L1.length =
          scPtr + BitVec.ofNat 64 (xs.length - 1 - R1.length) := by
        simpa using sortPartBuf_write_addr scPtr xs.length pivIdx L1.length R1.length false hLR1 hPivLt
      buf_store 1
      · exact bufCell_write_u8List_addr scPtr _ sc1 pivVal hPivAddr (by omega) (by omega)
      buf_pure 2; buf_br
      have hPart1' : SortPartBuf (sc1.set (xs.length - 1 - R1.length) pivVal) xs.length
          (sortFilterLt BitVec.toNat pivVal.toNat (xs.take (pivIdx + 1)))
          (sortFilterGe BitVec.toNat pivVal.toNat (xs.take (pivIdx + 1))) := by
        have hTL : sortFilterLt BitVec.toNat pivVal.toNat (xs.take (pivIdx + 1)) = L1 := by
          have h := sortFilterLt_take_succ (key := BitVec.toNat) (ws := xs) (pk := pivVal.toNat) hPivLt
          simpa [L1, pivVal] using h
        have hTR : sortFilterGe BitVec.toNat pivVal.toNat (xs.take (pivIdx + 1)) = R1 ++ [pivVal] := by
          have h := sortFilterGe_take_succ (key := BitVec.toNat) (ws := xs) (pk := pivVal.toNat) hPivLt
          simpa [R1, pivVal] using h
        rw [hTL, hTR]
        exact hPart1.pushRight (by simpa [L1, R1] using show L1.length + R1.length < xs.length by omega) pivVal
      have hL1Eq : (sortFilterLt BitVec.toNat pivVal.toNat (xs.take pivIdx)).length =
          (sortFilterLt BitVec.toNat pivVal.toNat (xs.take (pivIdx + 1))).length := by
        have h := sortFilterLt_take_succ (key := BitVec.toNat) (ws := xs) (pk := pivVal.toNat) hPivLt
        simpa [pivVal] using congrArg List.length h.symm
      have hNextSc : scPtr + BitVec.ofNat 64 (xs.length - pivIdx) - 1#64 =
          scPtr + BitVec.ofNat 64 (xs.length - (pivIdx + 1)) := by
        rw [bv64_add_ofNat_sub scPtr (by omega : 1 ≤ xs.length - pivIdx)]
        rfl
      have hNextPtr : ptr + BitVec.ofNat 64 pivIdx + 1#64 = ptr + BitVec.ofNat 64 (pivIdx + 1) :=
        bv64_add_ofNat_add ptr pivIdx 1
      rw [hNextSc, hNextPtr, hL1Eq]
      -- Phase 2: `i = pivIdx + 1 .. xs.length`
      have hP2 := dq8_normal_phase_buf symAddr ab tls scPtr ptr (BitVec.ofNat 64 scLen) scPtrM1
        lim64 anc cmp fp xs (sc1.set (xs.length - 1 - R1.length) pivVal)
        pivIdx (pivIdx + 1) xs.length hPivLt (by omega) (Nat.le_refl _)
        hLenBound hPtrVa (by simp [h1Len]) hPart1'
      refine dq8_bufReaches_bind hP2
        (fun _ _ _ ⟨_, _, _, hOut, _⟩ => by cases hOut)
        (fun nb nvs nrs m2 ⟨sc2, h2Len, hPart2, hOut, hm2⟩ => ?_)
      cases hOut; subst hm2
      buf_enter; buf_pure 1; buf_branch
      · rename_i _
        rw [List.take_length] at hPart2
        exact BufReachesAux.done _ _ _ _ ⟨sc2, h2Len, hPart2, by simp [List.take_length, pivVal], rfl⟩
      · rename_i hNe; exfalso; exact hNe (by simp)

/-- Reverse-copy loop (`blk 25 → blk 27`) copying `rightWs` from `sc[len-1..leftLen]`
    to `ptr[leftLen..len)`. -/
private theorem dq8_normal_revcopy_buf
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (scPtr ptr scCap lim64 anc cmp pivIdx64 fp : BitVec 64)
    (leftWs rightWs xs0 sc : List (BitVec 8))
    (hXsLen : xs0.length = leftWs.length + rightWs.length)
    (hXsTake : xs0.take leftWs.length = leftWs)
    (hRightPos : 1 ≤ rightWs.length)
    (hLenBound : leftWs.length + rightWs.length < 2 ^ 30)
    (hScLen : sc.length = leftWs.length + rightWs.length)
    (hPart : SortPartBuf sc (leftWs.length + rightWs.length) leftWs rightWs) :
    let len := leftWs.length + rightWs.length
    BufReaches dq8PartPfn symAddr ab tls
      (fun out m' =>
        out = .jump 27
          [.int .w64 (BitVec.ofNat 64 rightWs.length),
           .int .w64 scPtr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 leftWs.length),
           .int .w64 scCap, .int .w64 (scPtr - 1#64), .int .w64 lim64,
           .int .w64 (BitVec.ofNat 64 len), .int .w64 anc, .int .w64 cmp,
           .int .w64 pivIdx64, .int .w64 fp] [] ∧
        m' = [BufCell.init ptr .full (u8ListBytes (leftWs ++ rightWs)),
              BufCell.init scPtr .full (u8ListBytes sc)])
      25 [.int .w64 (BitVec.ofNat 64 rightWs.length),
          .int .w64 scPtr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 leftWs.length),
          .int .w64 scCap, .int .w64 (scPtr - 1#64), .int .w64 lim64,
          .int .w64 (BitVec.ofNat 64 len), .int .w64 anc, .int .w64 cmp,
          .int .w64 pivIdx64, .int .w64 fp] []
      [BufCell.init ptr .full (u8ListBytes xs0),
       BufCell.init scPtr .full (u8ListBytes sc)] := by
  intro len
  buf_enter; buf_pure 4; buf_br
  rw [bv64_sub1_add_ofNat scPtr (by omega : 1 ≤ len)]
  have hLoop : ∀ (rem k : Nat) (curXs : List (BitVec 8)),
      rem = rightWs.length - k → k < rightWs.length → curXs.length = len →
      curXs.take (leftWs.length + k) = leftWs ++ rightWs.take k →
      BufReaches dq8PartPfn symAddr ab tls
        (fun out m' =>
          out = .jump 27
            [.int .w64 (BitVec.ofNat 64 rightWs.length),
             .int .w64 scPtr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 leftWs.length),
             .int .w64 scCap, .int .w64 (scPtr - 1#64), .int .w64 lim64,
             .int .w64 (BitVec.ofNat 64 len), .int .w64 anc, .int .w64 cmp,
             .int .w64 pivIdx64, .int .w64 fp] [] ∧
          m' = [BufCell.init ptr .full (u8ListBytes (leftWs ++ rightWs)),
                BufCell.init scPtr .full (u8ListBytes sc)])
        26 [.int .w64 (BitVec.ofNat 64 rightWs.length),
            .int .w64 (ptr + BitVec.ofNat 64 (leftWs.length + k)),
            .int .w64 (scPtr + BitVec.ofNat 64 (len - 1 - k)),
            .int .w64 (BitVec.ofNat 64 rem),
            .int .w64 scPtr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 leftWs.length),
            .int .w64 scCap, .int .w64 (scPtr - 1#64), .int .w64 lim64,
            .int .w64 (BitVec.ofNat 64 len), .int .w64 anc, .int .w64 cmp,
            .int .w64 pivIdx64, .int .w64 fp] []
        [BufCell.init ptr .full (u8ListBytes curXs), BufCell.init scPtr .full (u8ListBytes sc)] := by
    intro rem; induction rem with
    | zero => intro k _ hrem hk; omega
    | succ rem' ih =>
      intro k curXs hrem hk hCurL hTake
      buf_enter; buf_pure 2
      buf_load 1; · exact bufCell_read_u8List_addr scPtr _ .full sc rfl (by omega) (by omega)
      buf_pure 4
      buf_store 0; · exact bufCell_write_u8List_addr ptr _ curXs _ rfl (by omega) (by omega)
      buf_pure 1
      have hVal : sc[len - 1 - k]'(by omega) = rightWs[k]'hk := sortPartBuf_get_rev hPart hk
      have hNextTake : (curXs.set (leftWs.length + k) sc[len - 1 - k]).take (leftWs.length + (k + 1)) =
          leftWs ++ rightWs.take (k + 1) := by
        rw [show leftWs.length + (k + 1) = (leftWs.length + k) + 1 by omega,
          drift_list_take_set_eq_append curXs (leftWs.length + k) _ (by omega),
          hTake, hVal, List.take_succ_eq_append_getElem hk, List.append_assoc]
      have hNextPtr : ptr + BitVec.ofNat 64 (leftWs.length + k) + 1#64 =
          ptr + BitVec.ofNat 64 (leftWs.length + (k + 1)) := by
        rw [bv64_add_ofNat_add]
        rfl
      have hRemSub : BitVec.ofNat 64 (rem' + 1) - 1#64 = BitVec.ofNat 64 rem' := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub_of_le]
        · simp [Nat.mod_eq_of_lt (by omega : rem' + 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : rem' < 2 ^ 64)]
        · simp [BitVec.le_def, Nat.mod_eq_of_lt (by omega : rem' + 1 < 2 ^ 64)]
      buf_branch
      · rename_i hNe
        have hRemPos : rem' ≠ 0 := by
          intro h0; subst h0; simp only [bne_iff_ne, ne_eq] at hNe; exact hNe (by decide)
        have hNextSc : (scPtr + BitVec.ofNat 64 (len - 1 - k)) + 0xffffffffffffffff#64 =
            scPtr + BitVec.ofNat 64 (len - 1 - (k + 1)) := by
          rw [bv64_add_neg1 scPtr (by omega)]
          rfl
        rw [hNextPtr, hNextSc, hRemSub]
        exact ih (k + 1) _ (by omega) (by omega) (by simp [hCurL]) hNextTake
      · rename_i hEq1
        have hRem0 : rem' = 0 := by
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hEq1
          have h1 := congrArg BitVec.toNat hEq1
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem' + 1 < 2 ^ 64)] at h1; omega
        have hkEnd : k + 1 = rightWs.length := by omega
        have hEqAll : curXs.set (leftWs.length + k) sc[len - 1 - k] = leftWs ++ rightWs :=
          (List.take_of_length_le (by simp [hCurL, len] :
            (curXs.set (leftWs.length + k) sc[len - 1 - k]).length ≤ leftWs.length + rightWs.length)).symm.trans
            (by simpa [hkEnd] using hNextTake)
        rw [hEqAll]
        exact BufReachesAux.done _ _ _ _ ⟨rfl, rfl⟩
  have h0 := hLoop rightWs.length 0 xs0 (by omega) (by omega) hXsLen (by simpa using hXsTake)
  simpa [Nat.sub_zero, Nat.add_zero] using h0

/-- Tier-0 `wpBlockTerm` proof for the normal `< pivVal` vs `≥ pivVal` partition (`blk 13 → blk 27`).
    Guarantees `ptr` holds `leftWs ++ rightWs` with `1 ≤ rightWs.length` (`rightWs = sortFilterGe`). -/
public theorem driftQuicksortU8_normal_part_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {d : Nat} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (hP3 : P.fns 3 = none) (mcs : Nat)
    (hMemcpy : ∀ (dstBs srcBs : List (BitVec 8)),
      ext.calls 3 15 (V4CallSpec.ofCallSpecExact 15 3 0 (ipnsortMemcpySpec .full dstBs srcBs mcs)))
    (scPtr ptr lim64 anc cmp fp : BitVec 64)
    (xs sc0 : List (BitVec 8)) (scLen pivIdx : Nat) (F : SepProp)
    (hPivLt : pivIdx < xs.length) (hLenBound : xs.length < 2 ^ 30)
    (hScCap : xs.length ≤ scLen) (hScBound : scLen ≤ 2 ^ 63) (hScLen : sc0.length = xs.length)
    (hCont : let leftWs := sortFilterLt BitVec.toNat xs[pivIdx].toNat xs
      let rightWs := sortFilterGe BitVec.toNat xs[pivIdx].toNat xs
      ∀ sc1 : List (BitVec 8), sc1.length = xs.length →
      (ptsTo ptr .full (u8ListBytes (leftWs ++ rightWs)) ∗
       ptsTo scPtr .full (u8ListBytes sc1) ∗ F) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
          driftQuicksortU8_l2 ab post tailPost onExit
          27 [.int .w64 (BitVec.ofNat 64 rightWs.length),
              .int .w64 scPtr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 leftWs.length),
              .int .w64 (BitVec.ofNat 64 scLen), .int .w64 (scPtr - 1#64), .int .w64 lim64,
              .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 anc, .int .w64 cmp,
              .int .w64 (BitVec.ofNat 64 pivIdx), .int .w64 fp]) :
    (ptsTo ptr .full (u8ListBytes xs) ∗ ptsTo scPtr .full (u8ListBytes sc0) ∗ F) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        driftQuicksortU8_l2 ab post tailPost onExit
        13 [.int .w64 scPtr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 scLen),
            .int .w64 (scPtr - 1#64), .int .w64 lim64, .int .w64 (BitVec.ofNat 64 xs.length),
            .int .w64 anc, .int .w64 cmp, .int .w64 (BitVec.ofNat 64 pivIdx), .int .w64 fp] := by
  have hXsNe : u8ListBytes xs ≠ [] := by
    intro h; have hL := congrArg List.length h; rw [u8ListBytes_length, List.length_nil] at hL; omega
  refine Entails.trans (sepConj_mono (assert_pure_left (ptsTo_va_bound hXsNe)) Entails.rfl) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜ptr.toNat + (u8ListBytes xs).length ≤ USER_VA_LIMIT⌝ ∗
    (ptsTo ptr .full (u8ListBytes xs) ∗ ptsTo scPtr .full (u8ListBytes sc0) ∗ F)) ?_
  refine pure_sepConj_elim_left fun hPtrVaLim => ?_
  have hPtrVa : ptr.toNat + xs.length < 2 ^ 64 := by
    rw [u8ListBytes_length] at hPtrVaLim; unfold USER_VA_LIMIT at hPtrVaLim; omega
  let pivVal := xs[pivIdx]
  let leftWs := sortFilterLt BitVec.toNat pivVal.toNat xs
  let rightWs := sortFilterGe BitVec.toNat pivVal.toNat xs
  have hLR : leftWs.length + rightWs.length = xs.length :=
    sortFilterLt_ge_len (key := BitVec.toNat) pivVal.toNat xs
  have hRightPos : 1 ≤ rightWs.length :=
    sortFilterGe_pos_of_mem (List.getElem_mem hPivLt) (Nat.le_refl _)
  have hWp1 := dq8_wpBlockTerm_of_bufReaches_empty (P := P) (ext := ext) (cfg := cfg)
    (onExit := onExit) (d := d) (post := post) (tailPost := tailPost) (F := F)
    (dq8_normal_part_buf ext.symAddr ab cfg.tlsBase scPtr ptr (scPtr - 1#64) lim64 anc cmp fp
      xs sc0 scLen pivIdx hPivLt hLenBound hScCap hScBound hPtrVa hScLen)
    (fun nb nvs nrs m1 ⟨sc1, h1Len, hPart1, hOut, hm1⟩ => by
      cases hOut; subst hm1
      change ((ptsTo ptr .full (u8ListBytes xs) ∗
        (ptsTo scPtr .full (u8ListBytes sc1) ∗ emp)) ∗ F) ⊢ _
      -- `blk 24`: `memcpy(ptr, scPtr, leftWs.length)`
      prog_steps
      have hXsSp : ptsTo ptr .full (u8ListBytes xs) =
          ptsTo ptr .full (u8ListBytes (xs.take leftWs.length)) ∗
          ptsTo (ptr + BitVec.ofNat 64 leftWs.length) .full (u8ListBytes (xs.drop leftWs.length)) :=
        u8Array_split_at ptr .full xs leftWs.length (by omega) (by omega)
      have hScSp : ptsTo scPtr .full (u8ListBytes sc1) =
          ptsTo scPtr .full (u8ListBytes (sc1.take leftWs.length)) ∗
          ptsTo (scPtr + BitVec.ofNat 64 leftWs.length) .full (u8ListBytes (sc1.drop leftWs.length)) :=
        u8Array_split_at scPtr .full sc1 leftWs.length (by omega) (by omega)
      rw [hXsSp, hScSp]
      refine Entails.trans (by sep_perm : _ ⊢
        ptsTo ptr .full (u8ListBytes (xs.take leftWs.length)) ∗
        ptsTo scPtr .full (u8ListBytes (sc1.take leftWs.length)) ∗
        (ptsTo (ptr + BitVec.ofNat 64 leftWs.length) .full (u8ListBytes (xs.drop leftWs.length)) ∗
         ptsTo (scPtr + BitVec.ofNat 64 leftWs.length) .full (u8ListBytes (sc1.drop leftWs.length)) ∗ F)) ?_
      refine dq8_memcpy_call (n := leftWs.length) hP3 (hMemcpy _ _) rfl
        (by rw [u8ListBytes_length, List.length_take]; omega)
        (by rw [u8ListBytes_length, List.length_take]; omega) (by omega) ?_
      -- Reassemble `xsMid := leftWs ++ xs.drop leftWs.length` and `sc1`
      have hScTake : sc1.take leftWs.length = leftWs := hPart1.2.2.1
      rw [hScTake]
      let xsMid := leftWs ++ xs.drop leftWs.length
      have hXsMidLen : xsMid.length = xs.length := by simp [xsMid]; omega
      have hXsMidTake : xsMid.take leftWs.length = leftWs := List.take_left' rfl
      have hRejoinXs : ptsTo ptr .full (u8ListBytes xsMid) =
          ptsTo ptr .full (u8ListBytes leftWs) ∗
          ptsTo (ptr + BitVec.ofNat 64 leftWs.length) .full (u8ListBytes (xs.drop leftWs.length)) := by
        rw [u8ListBytes_append, AtomSep.ptsTo_append (by simp [u8ListBytes_length]; omega)]
        simp [u8ListBytes_length]
      have hRejoinSc : ptsTo scPtr .full (u8ListBytes sc1) =
          ptsTo scPtr .full (u8ListBytes leftWs) ∗
          ptsTo (scPtr + BitVec.ofNat 64 leftWs.length) .full (u8ListBytes (sc1.drop leftWs.length)) := by
        simpa only [hScTake] using hScSp
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo ptr .full (u8ListBytes leftWs) ∗
         ptsTo (ptr + BitVec.ofNat 64 leftWs.length) .full (u8ListBytes (xs.drop leftWs.length))) ∗
        (ptsTo scPtr .full (u8ListBytes leftWs) ∗
         ptsTo (scPtr + BitVec.ofNat 64 leftWs.length) .full (u8ListBytes (sc1.drop leftWs.length))) ∗ F) ?_
      rw [← hRejoinXs, ← hRejoinSc]
      prog_steps
      have hNeLen : ¬ (BitVec.ofNat 64 xs.length ==
          BitVec.ofNat 64 (sortFilterLt BitVec.toNat xs[pivIdx].toNat xs).length) = true := by
        simp only [beq_iff_eq]; intro hEq
        have h1 := congrArg BitVec.toNat hEq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : xs.length < 2 ^ 64),
          Nat.mod_eq_of_lt (by simpa [leftWs, pivVal] using show leftWs.length < 2 ^ 64 by omega)] at h1
        change xs.length = leftWs.length at h1; omega
      simp only [hNeLen, Bool.false_eq_true, ↓reduceIte]
      have hSubR : BitVec.ofNat 64 xs.length -
          BitVec.ofNat 64 (sortFilterLt BitVec.toNat xs[pivIdx].toNat xs).length =
          BitVec.ofNat 64 rightWs.length := by
        change BitVec.ofNat 64 xs.length - BitVec.ofNat 64 leftWs.length = BitVec.ofNat 64 rightWs.length
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub_of_le]
        · simp [Nat.mod_eq_of_lt (by omega : xs.length < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : leftWs.length < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : rightWs.length < 2 ^ 64)]; omega
        · simp [BitVec.le_def, Nat.mod_eq_of_lt (by omega : xs.length < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : leftWs.length < 2 ^ 64)]; omega
      rw [hSubR]
      -- `blk 25 → blk 27`: reverse-copy `rightWs`
      have hWp2 := dq8_wpBlockTerm_of_bufReaches_empty (P := P) (ext := ext) (cfg := cfg)
        (onExit := onExit) (d := d) (post := post) (tailPost := tailPost) (F := F)
        (dq8_normal_revcopy_buf ext.symAddr ab cfg.tlsBase scPtr ptr (BitVec.ofNat 64 scLen)
          lim64 anc cmp (BitVec.ofNat 64 pivIdx) fp leftWs rightWs xsMid sc1
          (by omega) hXsMidTake hRightPos (by omega) (by omega) (by simpa [hLR] using hPart1))
        (fun nb nvs nrs m2 ⟨hOut2, hm2⟩ => by
          cases hOut2; subst hm2
          change ((ptsTo ptr .full (u8ListBytes (leftWs ++ rightWs)) ∗
            (ptsTo scPtr .full (u8ListBytes sc1) ∗ emp)) ∗ F) ⊢ _
          rw [hLR]
          refine Entails.trans (by sep_perm : _ ⊢
            ptsTo ptr .full (u8ListBytes (leftWs ++ rightWs)) ∗
            ptsTo scPtr .full (u8ListBytes sc1) ∗ F) ?_
          exact hCont sc1 h1Len)
        (fun _ _ _ ⟨hOut2, _⟩ => by cases hOut2)
      change ((ptsTo ptr .full (u8ListBytes xsMid) ∗
        (ptsTo scPtr .full (u8ListBytes sc1) ∗ emp)) ∗ F) ⊢ _ at hWp2
      rw [hLR] at hWp2
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo ptr .full (u8ListBytes xsMid) ∗ (ptsTo scPtr .full (u8ListBytes sc1) ∗ emp)) ∗ F) ?_
      exact hWp2)
    (fun _ _ _ ⟨_, _, _, hOut, _⟩ => by cases hOut)
  change ((ptsTo ptr .full (u8ListBytes xs) ∗
    (ptsTo scPtr .full (u8ListBytes sc0) ∗ emp)) ∗ F) ⊢ _ at hWp1
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo ptr .full (u8ListBytes xs) ∗ (ptsTo scPtr .full (u8ListBytes sc0) ∗ emp)) ∗ F) ?_
  exact hWp1

/-! ## 4. Equal-to-Ancestor Partition (`≤ pivVal` vs `> pivVal`: `blk 31 → blk 78 | blk 46`) -/

/-- Single phase of the `≤ pivVal` vs `> pivVal` stable partition (`blk 33 → blk 40`). -/
private theorem dq8_eq_anc_phase_buf
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (scPtr ptr scCap lim64 fp : BitVec 64)
    (xs sc0 : List (BitVec 8)) (pivIdx i0 endIdx : Nat)
    (hPivLt : pivIdx < xs.length) (hi0 : i0 ≤ endIdx) (hEndLe : endIdx ≤ xs.length)
    (hLenBound : xs.length < 2 ^ 30) (hPtrVa : ptr.toNat + xs.length < 2 ^ 64)
    (hScLen : sc0.length = xs.length)
    (hPart0 : SortPartBuf sc0 xs.length
      (sortFilterLe BitVec.toNat xs[pivIdx].toNat (xs.take i0))
      (sortFilterGt BitVec.toNat xs[pivIdx].toNat (xs.take i0))) :
    let pivVal := xs[pivIdx]
    let left0 := (sortFilterLe BitVec.toNat pivVal.toNat (xs.take i0)).length
    BufReaches dq8PartPfn symAddr ab tls
      (fun out m' => ∃ sc1 : List (BitVec 8),
        sc1.length = xs.length ∧
        SortPartBuf sc1 xs.length
          (sortFilterLe BitVec.toNat pivVal.toNat (xs.take endIdx))
          (sortFilterGt BitVec.toNat pivVal.toNat (xs.take endIdx)) ∧
        out = .jump 40
          [.int .w64 (scPtr + BitVec.ofNat 64 (xs.length - endIdx)),
           .int .w64 (ptr + BitVec.ofNat 64 endIdx),
           .int .w64 (BitVec.ofNat 64 endIdx),
           .int .w64 scPtr, .int .w64 ptr, .int .w64 scCap,
           .int .w64 (scPtr - 1#64), .int .w64 lim64,
           .int .w64 (BitVec.ofNat 64 xs.length),
           .int .w64 (BitVec.ofNat 64 (sortFilterLe BitVec.toNat pivVal.toNat (xs.take endIdx)).length),
           .int .w64 (BitVec.ofNat 64 pivIdx), .int .w64 fp] [] ∧
        m' = [BufCell.init ptr .full (u8ListBytes xs),
              BufCell.init scPtr .full (u8ListBytes sc1)])
      33 [.int .w64 (scPtr + BitVec.ofNat 64 (xs.length - i0)),
          .int .w64 (ptr + BitVec.ofNat 64 i0),
          .int .w64 (BitVec.ofNat 64 endIdx),
          .int .w64 scPtr, .int .w64 ptr, .int .w64 scCap,
          .int .w64 (scPtr - 1#64), .int .w64 lim64,
          .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 (BitVec.ofNat 64 left0),
          .int .w64 (BitVec.ofNat 64 pivIdx), .int .w64 fp] []
      [BufCell.init ptr .full (u8ListBytes xs),
       BufCell.init scPtr .full (u8ListBytes sc0)] := by
  intro pivVal left0
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    ∃ sc1 : List (BitVec 8),
      sc1.length = xs.length ∧
      SortPartBuf sc1 xs.length
        (sortFilterLe BitVec.toNat pivVal.toNat (xs.take endIdx))
        (sortFilterGt BitVec.toNat pivVal.toNat (xs.take endIdx)) ∧
      out = .jump 40
        [.int .w64 (scPtr + BitVec.ofNat 64 (xs.length - endIdx)),
         .int .w64 (ptr + BitVec.ofNat 64 endIdx),
         .int .w64 (BitVec.ofNat 64 endIdx),
         .int .w64 scPtr, .int .w64 ptr, .int .w64 scCap,
         .int .w64 (scPtr - 1#64), .int .w64 lim64,
         .int .w64 (BitVec.ofNat 64 xs.length),
         .int .w64 (BitVec.ofNat 64 (sortFilterLe BitVec.toNat pivVal.toNat (xs.take endIdx)).length),
         .int .w64 (BitVec.ofNat 64 pivIdx), .int .w64 fp] [] ∧
      m' = [BufCell.init ptr .full (u8ListBytes xs), BufCell.init scPtr .full (u8ListBytes sc1)]
  show BufReaches dq8PartPfn symAddr ab tls Stop _ _ _ _
  have hFrom36 : ∀ (i : Nat) (sc : List (BitVec 8)),
      i ≤ endIdx → sc.length = xs.length →
      SortPartBuf sc xs.length
        (sortFilterLe BitVec.toNat pivVal.toNat (xs.take i))
        (sortFilterGt BitVec.toNat pivVal.toNat (xs.take i)) →
      BufReaches dq8PartPfn symAddr ab tls Stop
        36 [.int .w64 (scPtr + BitVec.ofNat 64 (xs.length - i)),
            .int .w64 (ptr + BitVec.ofNat 64 i),
            .int .w64 (BitVec.ofNat 64 endIdx),
            .int .w64 scPtr, .int .w64 ptr, .int .w64 scCap,
            .int .w64 (scPtr - 1#64), .int .w64 lim64,
            .int .w64 (BitVec.ofNat 64 xs.length),
            .int .w64 (BitVec.ofNat 64 (sortFilterLe BitVec.toNat pivVal.toNat (xs.take i)).length),
            .int .w64 (BitVec.ofNat 64 pivIdx), .int .w64 fp] []
        [BufCell.init ptr .full (u8ListBytes xs), BufCell.init scPtr .full (u8ListBytes sc)] := by
    intro i sc hiEnd hScL hPart
    buf_enter; buf_pure 2; buf_branch
    · rename_i hGe
      have hEq : i = endIdx := by
        rw [BitVec.ule_iff_le, bv64_ptr_add_le_iff (by omega) (by omega) hPtrVa] at hGe; omega
      subst hEq
      exact BufReachesAux.done _ _ _ _ ⟨sc, hScL, hPart, rfl, rfl⟩
    · rename_i hLt
      have hiLt : i < endIdx := by
        rw [BitVec.ule_iff_le, bv64_ptr_add_le_iff (by omega) (by omega) hPtrVa] at hLt; omega
      buf_enter; buf_pure 3
      buf_load 0; · exact bufCell_read_u8List_addr ptr _ .full xs rfl hPivLt (by omega)
      buf_pure 3; buf_br
      have hEndRing : ((ptr + BitVec.ofNat 64 i) + ptr) +
          (BitVec.ofNat 64 endIdx - (ptr + BitVec.ofNat 64 i)) = ptr + BitVec.ofNat 64 endIdx :=
        bv64_end_ptr_ring ptr (BitVec.ofNat 64 i) (BitVec.ofNat 64 endIdx)
      have hCnt : (ptr + BitVec.ofNat 64 endIdx) - (ptr + BitVec.ofNat 64 i) =
          BitVec.ofNat 64 (endIdx - i) := by
        have h1 : BitVec.ofNat 64 endIdx = BitVec.ofNat 64 i + BitVec.ofNat 64 (endIdx - i) := by
          apply BitVec.eq_of_toNat_eq; simp; omega
        rw [h1]; bv_omega
      rw [hEndRing, hCnt]
      have hRemLoop : ∀ (rem j : Nat) (scCur : List (BitVec 8)),
          rem = endIdx - j → j < endIdx → scCur.length = xs.length →
          SortPartBuf scCur xs.length
            (sortFilterLe BitVec.toNat pivVal.toNat (xs.take j))
            (sortFilterGt BitVec.toNat pivVal.toNat (xs.take j)) →
          BufReaches dq8PartPfn symAddr ab tls Stop
            38 [.int .w64 (scPtr + BitVec.ofNat 64 (xs.length - j)),
                .int .w64 (ptr + BitVec.ofNat 64 j),
                .int .w64 (BitVec.ofNat 64 endIdx),
                .int .w64 (ptr + BitVec.ofNat 64 endIdx),
                .int .w64 (BitVec.zeroExtend 64 pivVal),
                .int .w64 (BitVec.ofNat 64 rem),
                .int .w64 scPtr, .int .w64 ptr, .int .w64 scCap,
                .int .w64 (scPtr - 1#64), .int .w64 lim64,
                .int .w64 (BitVec.ofNat 64 xs.length),
                .int .w64 (BitVec.ofNat 64 (sortFilterLe BitVec.toNat pivVal.toNat (xs.take j)).length),
                .int .w64 (BitVec.ofNat 64 pivIdx), .int .w64 fp] []
            [BufCell.init ptr .full (u8ListBytes xs), BufCell.init scPtr .full (u8ListBytes scCur)] := by
        intro rem; induction rem with
        | zero => intro j _ hrem hj; omega
        | succ rem' ihR =>
          intro j scCur hrem hj hScCL hPartC
          have hjXs : j < xs.length := by omega
          let L := sortFilterLe BitVec.toNat pivVal.toNat (xs.take j)
          let R := sortFilterGt BitVec.toNat pivVal.toNat (xs.take j)
          have hLR : L.length + R.length = j := by
            simpa [L, R, List.length_take, Nat.min_eq_left (by omega : j ≤ xs.length)] using
              sortFilterLe_gt_len (key := BitVec.toNat) pivVal.toNat (xs.take j)
          buf_enter; buf_pure 2
          buf_load 0; · exact bufCell_read_u8List_addr ptr _ .full xs rfl hjXs (by omega)
          buf_pure 7
          let goL : Bool := decide (xs[j].toNat ≤ pivVal.toNat)
          have hUle : (BitVec.zeroExtend 32 xs[j]).ule (BitVec.zeroExtend 32 pivVal) = goL := by
            apply Bool.eq_iff_iff.mpr; simp [goL, BitVec.ule_iff_le, bv8_zext32_le_iff]
          have hUlt : (BitVec.zeroExtend 32 pivVal).ult (BitVec.zeroExtend 32 xs[j]) = !goL := by
            apply Bool.eq_iff_iff.mpr; simp [goL, BitVec.ult_iff_lt, bv8_zext32_lt_iff]
          have hWAddr : (if (BitVec.zeroExtend 32 xs[j]).ule (BitVec.zeroExtend 32 pivVal) = true
              then scPtr else scPtr + BitVec.ofNat 64 (xs.length - j) - 1#64) +
              BitVec.ofNat 64 L.length =
              scPtr + BitVec.ofNat 64 (if goL = true then L.length else xs.length - 1 - R.length) := by
            rw [hUle]; exact sortPartBuf_write_addr scPtr xs.length j L.length R.length goL hLR hjXs
          buf_store 1
          · exact bufCell_write_u8List_addr scPtr _ scCur xs[j]
              (by rw [bv8_zext64_trunc32]; exact hWAddr) (by cases goL <;> simp <;> omega) (by omega)
          buf_pure 7
          have hStep := hPartC.step (by simpa [L, R] using show L.length + R.length < xs.length by omega) goL xs[j]
          have hTakeL : sortFilterLe BitVec.toNat pivVal.toNat (xs.take (j + 1)) =
              if goL = true then L ++ [xs[j]] else L := by
            simpa [L, goL] using sortFilterLe_take_succ (key := BitVec.toNat) (ws := xs) (pk := pivVal.toNat) hjXs
          have hTakeR : sortFilterGt BitVec.toNat pivVal.toNat (xs.take (j + 1)) =
              if goL = true then R else R ++ [xs[j]] := by
            simpa [R, goL] using sortFilterGt_take_succ (key := BitVec.toNat) (ws := xs) (pk := pivVal.toNat) hjXs
          rw [← hTakeL, ← hTakeR] at hStep
          have hNextL : (if (BitVec.zeroExtend 32 pivVal).ult (BitVec.zeroExtend 32 xs[j]) = true
              then BitVec.ofNat 64 L.length else BitVec.ofNat 64 L.length + 1#64) =
              BitVec.ofNat 64 (sortFilterLe BitVec.toNat pivVal.toNat (xs.take (j + 1))).length := by
            rw [hUlt, hTakeL]; cases goL <;> simp
            apply BitVec.eq_of_toNat_eq; simp
          have hNextSc : scPtr + BitVec.ofNat 64 (xs.length - j) - 1#64 =
              scPtr + BitVec.ofNat 64 (xs.length - (j + 1)) := by
            rw [bv64_add_ofNat_sub scPtr (by omega : 1 ≤ xs.length - j)]
            rfl
          have hNextPtr : ptr + BitVec.ofNat 64 j + 1#64 = ptr + BitVec.ofNat 64 (j + 1) :=
            bv64_add_ofNat_add ptr j 1
          have hRemSub : BitVec.ofNat 64 (rem' + 1) - 1#64 = BitVec.ofNat 64 rem' := by
            apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub_of_le]
            · simp [Nat.mod_eq_of_lt (by omega : rem' + 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : rem' < 2 ^ 64)]
            · simp [BitVec.le_def, Nat.mod_eq_of_lt (by omega : rem' + 1 < 2 ^ 64)]
          buf_branch
          · rename_i hNe
            have hRemPos : rem' ≠ 0 := by
              intro h0; subst h0; simp only [bne_iff_ne, ne_eq] at hNe; exact hNe (by decide)
            rw [hNextSc, hNextPtr, bv8_zext64_trunc32, hNextL, hRemSub]
            exact ihR (j + 1) _ (by omega) (by omega) (by simp [hScCL]) hStep
          · rename_i hEq1
            have hRem0 : rem' = 0 := by
              simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hEq1
              have h1 := congrArg BitVec.toNat hEq1
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem' + 1 < 2 ^ 64)] at h1; omega
            have hjEnd : j + 1 = endIdx := by omega
            buf_enter; buf_pure 2; buf_br
            rw [hNextSc, bv8_zext64_trunc32, hNextL, hjEnd]
            exact BufReachesAux.done _ _ _ _ ⟨_, by simp [hScCL], by simpa [hjEnd] using hStep, rfl, rfl⟩
      exact hRemLoop (endIdx - i) i sc rfl hiLt hScL hPart
  buf_enter; buf_pure 7
  let bound := if endIdx < 3 then 0 else endIdx - 3
  have hBoundBv : (if (BitVec.ofNat 64 endIdx).ult 3#64 = true then 0#64
      else BitVec.ofNat 64 endIdx - 3#64) = BitVec.ofNat 64 bound := by
    by_cases h3 : endIdx < 3
    · have hT : (BitVec.ofNat 64 endIdx).ult 3#64 = true := by
        simp [BitVec.ult_iff_lt, BitVec.lt_def, Nat.mod_eq_of_lt (by omega : endIdx < 2 ^ 64), h3]
      simp [bound, h3, hT]
    · have hF : (BitVec.ofNat 64 endIdx).ult 3#64 = false := by
        rw [Bool.eq_false_iff]
        simp [BitVec.ult_iff_lt, BitVec.lt_def, Nat.mod_eq_of_lt (by omega : endIdx < 2 ^ 64)]; omega
      simp only [bound, h3, hF, Bool.false_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub_of_le]
      · simp [Nat.mod_eq_of_lt (by omega : endIdx < 2 ^ 64), Nat.mod_eq_of_lt (by omega : endIdx - 3 < 2 ^ 64)]
      · simp [BitVec.le_def, Nat.mod_eq_of_lt (by omega : endIdx < 2 ^ 64)]; omega
  have hBoundLe : bound ≤ xs.length := by dsimp [bound]; split <;> omega
  rw [hBoundBv]
  buf_branch
  · rename_i _
    exact hFrom36 i0 sc0 hi0 hScLen hPart0
  · rename_i hLt
    have hi0LtB : i0 < bound := by
      rw [BitVec.ule_iff_le, bv64_ptr_add_le_iff (by omega) (by omega) hPtrVa] at hLt; omega
    buf_enter; buf_pure 1
    buf_load 0; · exact bufCell_read_u8List_addr ptr _ .full xs rfl hPivLt (by omega)
    buf_pure 1; buf_br
    have hUnroll : ∀ (fuel i : Nat) (sc : List (BitVec 8)),
        bound - i ≤ fuel → i < bound → sc.length = xs.length →
        SortPartBuf sc xs.length
          (sortFilterLe BitVec.toNat pivVal.toNat (xs.take i))
          (sortFilterGt BitVec.toNat pivVal.toNat (xs.take i)) →
        BufReaches dq8PartPfn symAddr ab tls Stop
          35 [.int .w64 (scPtr + BitVec.ofNat 64 (xs.length - i)),
              .int .w64 (ptr + BitVec.ofNat 64 i),
              .int .w64 (BitVec.ofNat 64 endIdx),
              .int .w64 (ptr + BitVec.ofNat 64 bound),
              .int .w64 (BitVec.zeroExtend 64 pivVal),
              .int .w64 scPtr, .int .w64 ptr, .int .w64 scCap,
              .int .w64 (scPtr - 1#64), .int .w64 lim64,
              .int .w64 (BitVec.ofNat 64 xs.length),
              .int .w64 (BitVec.ofNat 64 (sortFilterLe BitVec.toNat pivVal.toNat (xs.take i)).length),
              .int .w64 (BitVec.ofNat 64 pivIdx), .int .w64 fp] []
          [BufCell.init ptr .full (u8ListBytes xs), BufCell.init scPtr .full (u8ListBytes sc)] := by
      intro fuel; induction fuel with
      | zero => intro i _ hle hlt; omega
      | succ fuel' ihU =>
        intro i sc hfuel hiB hScL hPart
        have hEndGe3 : 3 ≤ endIdx := by
          by_cases h3 : endIdx < 3
          · simp [bound, h3] at hiB
          · omega
        have hi4 : i + 4 ≤ endIdx := by
          have : bound = endIdx - 3 := by simp [bound, show ¬ endIdx < 3 by omega]
          omega
        let go0 : Bool := decide (xs[i].toNat ≤ pivVal.toNat)
        let go1 : Bool := decide (xs[i + 1].toNat ≤ pivVal.toNat)
        let go2 : Bool := decide (xs[i + 2].toNat ≤ pivVal.toNat)
        let go3 : Bool := decide (xs[i + 3].toNat ≤ pivVal.toNat)
        let L0 := sortFilterLe BitVec.toNat pivVal.toNat (xs.take i)
        let R0 := sortFilterGt BitVec.toNat pivVal.toNat (xs.take i)
        let L1 := sortFilterLe BitVec.toNat pivVal.toNat (xs.take (i + 1))
        let R1 := sortFilterGt BitVec.toNat pivVal.toNat (xs.take (i + 1))
        let L2 := sortFilterLe BitVec.toNat pivVal.toNat (xs.take (i + 2))
        let R2 := sortFilterGt BitVec.toNat pivVal.toNat (xs.take (i + 2))
        let L3 := sortFilterLe BitVec.toNat pivVal.toNat (xs.take (i + 3))
        let R3 := sortFilterGt BitVec.toNat pivVal.toNat (xs.take (i + 3))
        let L4 := sortFilterLe BitVec.toNat pivVal.toNat (xs.take (i + 4))
        let R4 := sortFilterGt BitVec.toNat pivVal.toNat (xs.take (i + 4))
        have hSum0 : L0.length + R0.length = i := by
          simpa [L0, R0, List.length_take, Nat.min_eq_left (by omega : i ≤ xs.length)] using
            sortFilterLe_gt_len (key := BitVec.toNat) pivVal.toNat (xs.take i)
        have hSum1 : L1.length + R1.length = i + 1 := by
          simpa [L1, R1, List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ xs.length)] using
            sortFilterLe_gt_len (key := BitVec.toNat) pivVal.toNat (xs.take (i + 1))
        have hSum2 : L2.length + R2.length = i + 2 := by
          simpa [L2, R2, List.length_take, Nat.min_eq_left (by omega : i + 2 ≤ xs.length)] using
            sortFilterLe_gt_len (key := BitVec.toNat) pivVal.toNat (xs.take (i + 2))
        have hSum3 : L3.length + R3.length = i + 3 := by
          simpa [L3, R3, List.length_take, Nat.min_eq_left (by omega : i + 3 ≤ xs.length)] using
            sortFilterLe_gt_len (key := BitVec.toNat) pivVal.toNat (xs.take (i + 3))
        have hTakeL1 : L1 = if go0 = true then L0 ++ [xs[i]] else L0 := by
          simpa [L0, L1, go0] using sortFilterLe_take_succ (key := BitVec.toNat) (ws := xs) (pk := pivVal.toNat) (by omega : i < xs.length)
        have hTakeR1 : R1 = if go0 = true then R0 else R0 ++ [xs[i]] := by
          simpa [R0, R1, go0] using sortFilterGt_take_succ (key := BitVec.toNat) (ws := xs) (pk := pivVal.toNat) (by omega : i < xs.length)
        have hTakeL2 : L2 = if go1 = true then L1 ++ [xs[i + 1]] else L1 := by
          simpa [L1, L2, go1] using sortFilterLe_take_succ (key := BitVec.toNat) (ws := xs) (pk := pivVal.toNat) (by omega : i + 1 < xs.length)
        have hTakeR2 : R2 = if go1 = true then R1 else R1 ++ [xs[i + 1]] := by
          simpa [R1, R2, go1] using sortFilterGt_take_succ (key := BitVec.toNat) (ws := xs) (pk := pivVal.toNat) (by omega : i + 1 < xs.length)
        have hTakeL3 : L3 = if go2 = true then L2 ++ [xs[i + 2]] else L2 := by
          simpa [L2, L3, go2] using sortFilterLe_take_succ (key := BitVec.toNat) (ws := xs) (pk := pivVal.toNat) (by omega : i + 2 < xs.length)
        have hTakeR3 : R3 = if go2 = true then R2 else R2 ++ [xs[i + 2]] := by
          simpa [R2, R3, go2] using sortFilterGt_take_succ (key := BitVec.toNat) (ws := xs) (pk := pivVal.toNat) (by omega : i + 2 < xs.length)
        have hTakeL4 : L4 = if go3 = true then L3 ++ [xs[i + 3]] else L3 := by
          simpa [L3, L4, go3] using sortFilterLe_take_succ (key := BitVec.toNat) (ws := xs) (pk := pivVal.toNat) (by omega : i + 3 < xs.length)
        have hTakeR4 : R4 = if go3 = true then R3 else R3 ++ [xs[i + 3]] := by
          simpa [R3, R4, go3] using sortFilterGt_take_succ (key := BitVec.toNat) (ws := xs) (pk := pivVal.toNat) (by omega : i + 3 < xs.length)
        have hUle : ∀ a : BitVec 8, (BitVec.zeroExtend 32 a).ule (BitVec.zeroExtend 32 pivVal) =
            decide (a.toNat ≤ pivVal.toNat) := fun a => by
          apply Bool.eq_iff_iff.mpr; simp [BitVec.ule_iff_le, bv8_zext32_le_iff]
        have hUlt : ∀ a : BitVec 8, (BitVec.zeroExtend 32 pivVal).ult (BitVec.zeroExtend 32 a) =
            !decide (a.toNat ≤ pivVal.toNat) := fun a => by
          apply Bool.eq_iff_iff.mpr; simp [BitVec.ult_iff_lt, bv8_zext32_lt_iff]
        have hIncL : ∀ (n : Nat) (b : Bool),
            (if (!b) = true then BitVec.ofNat 64 n else BitVec.ofNat 64 n + 1#64) =
              BitVec.ofNat 64 (if b = true then n + 1 else n) := fun n b => by
          cases b <;> simp; apply BitVec.eq_of_toNat_eq; simp
        have hL1Len : (if decide (xs[i].toNat ≤ pivVal.toNat) = true
            then (sortFilterLe BitVec.toNat pivVal.toNat (xs.take i)).length + 1
            else (sortFilterLe BitVec.toNat pivVal.toNat (xs.take i)).length) = L1.length := by
          rw [hTakeL1]; change (if go0 = true then L0.length + 1 else L0.length) = _; cases go0 <;> simp
        have hL2Len : (if decide (xs[i + 1].toNat ≤ pivVal.toNat) = true then L1.length + 1 else L1.length) = L2.length := by
          rw [hTakeL2]; change (if go1 = true then L1.length + 1 else L1.length) = _; cases go1 <;> simp
        have hL3Len : (if decide (xs[i + 2].toNat ≤ pivVal.toNat) = true then L2.length + 1 else L2.length) = L3.length := by
          rw [hTakeL3]; change (if go2 = true then L2.length + 1 else L2.length) = _; cases go2 <;> simp
        have hL4Len : (if decide (xs[i + 3].toNat ≤ pivVal.toNat) = true then L3.length + 1 else L3.length) = L4.length := by
          rw [hTakeL4]; change (if go3 = true then L3.length + 1 else L3.length) = _; cases go3 <;> simp
        buf_enter
        buf_load 0; · exact bufCell_read_u8List_addr ptr _ .full xs rfl (by omega) (by omega)
        buf_pure 4
        buf_load 0; · exact bufCell_read_u8List_addr ptr _ .full xs (bv64_add_ofNat_add ptr i 1) (by omega) (by omega)
        buf_pure 4
        buf_load 0; · exact bufCell_read_u8List_addr ptr _ .full xs (bv64_add_ofNat_add ptr i 2) (by omega) (by omega)
        buf_pure 5
        have hA0 : (if (BitVec.zeroExtend 32 xs[i]).ule (BitVec.zeroExtend 32 pivVal) = true
            then scPtr else scPtr + BitVec.ofNat 64 (xs.length - i) - 1#64) + BitVec.ofNat 64 L0.length =
            scPtr + BitVec.ofNat 64 (if go0 = true then L0.length else xs.length - 1 - R0.length) := by
          rw [hUle]; exact sortPartBuf_write_addr scPtr xs.length i L0.length R0.length go0 hSum0 (by omega)
        buf_store 1
        · exact bufCell_write_u8List_addr scPtr _ sc xs[i] (by rw [bv8_zext64_trunc32]; exact hA0)
            (by cases go0 <;> simp <;> omega) (by omega)
        buf_pure 9; buf_pure 9
        simp only [bv8_zext64_trunc32, hUle, hUlt, hIncL, hL1Len]
        have hA1 : (if go1 = true then scPtr else scPtr + BitVec.ofNat 64 (xs.length - i) - 2#64) +
            BitVec.ofNat 64 L1.length =
            scPtr + BitVec.ofNat 64 (if go1 = true then L1.length else xs.length - 1 - R1.length) :=
          sortPartBuf_write_addr_off scPtr xs.length i 2 L1.length R1.length go1 (by omega) hSum1 (by omega)
        buf_store 1
        · exact bufCell_write_u8List_addr scPtr _ _ xs[i + 1] hA1
            (by cases go1 <;> simp [hScL] <;> omega) (by simp [hScL]; omega)
        buf_pure 2
        buf_load 0; · exact bufCell_read_u8List_addr ptr _ .full xs (bv64_add_ofNat_add ptr i 3) (by omega) (by omega)
        buf_pure 6
        simp only [hL2Len]
        have hA2 : (if go2 = true then scPtr else scPtr + BitVec.ofNat 64 (xs.length - i) - 3#64) +
            BitVec.ofNat 64 L2.length =
            scPtr + BitVec.ofNat 64 (if go2 = true then L2.length else xs.length - 1 - R2.length) :=
          sortPartBuf_write_addr_off scPtr xs.length i 3 L2.length R2.length go2 (by omega) hSum2 (by omega)
        buf_store 1
        · exact bufCell_write_u8List_addr scPtr _ _ xs[i + 2] hA2
            (by cases go2 <;> simp [hScL] <;> omega) (by simp [hScL]; omega)
        buf_pure 7; buf_pure 6
        simp only [bv8_zext64_trunc32, hUle, hUlt, hIncL, hL3Len, hL4Len]
        have hA3 : (if go3 = true then scPtr else scPtr + BitVec.ofNat 64 (xs.length - i) - 4#64) +
            BitVec.ofNat 64 L3.length =
            scPtr + BitVec.ofNat 64 (if go3 = true then L3.length else xs.length - 1 - R3.length) :=
          sortPartBuf_write_addr_off scPtr xs.length i 4 L3.length R3.length go3 (by omega) hSum3 (by omega)
        buf_store 1
        · exact bufCell_write_u8List_addr scPtr _ _ xs[i + 3] hA3
            (by cases go3 <;> simp [hScL] <;> omega) (by simp [hScL]; omega)
        buf_pure 1
        have hPart1 := hPart.step (by simpa [L0, R0] using show L0.length + R0.length < xs.length by omega) go0 xs[i]
        rw [← hTakeL1, ← hTakeR1] at hPart1
        have hPart2 := hPart1.step (by omega) go1 xs[i + 1]
        rw [← hTakeL2, ← hTakeR2] at hPart2
        have hPart3 := hPart2.step (by omega) go2 xs[i + 2]
        rw [← hTakeL3, ← hTakeR3] at hPart3
        have hPart4 := hPart3.step (by omega) go3 xs[i + 3]
        rw [← hTakeL4, ← hTakeR4] at hPart4
        have hNextSc : scPtr + BitVec.ofNat 64 (xs.length - i) - 4#64 =
            scPtr + BitVec.ofNat 64 (xs.length - (i + 4)) := by
          rw [bv64_add_ofNat_sub scPtr (by omega : 4 ≤ xs.length - i)]
          rfl
        have hNextPtr : ptr + BitVec.ofNat 64 i + 4#64 = ptr + BitVec.ofNat 64 (i + 4) :=
          bv64_add_ofNat_add ptr i 4
        rw [hNextSc, hNextPtr]
        buf_branch
        · rename_i hStillLt
          have hLtB' : i + 4 < bound := by
            rw [BitVec.ult_iff_lt, bv64_ptr_add_lt_iff (by omega) (by omega) hPtrVa] at hStillLt; exact hStillLt
          exact ihU (i + 4) _ (by omega) hLtB' (by simp [hScL]) hPart4
        · rename_i _
          exact hFrom36 (i + 4) _ (by omega) (by simp [hScL]) hPart4
    exact hUnroll (bound - i0) i0 sc0 (Nat.le_refl _) hi0LtB hScLen hPart0

/-- Full 2-phase `≤ pivVal` vs `> pivVal` stable partition (`blk 33 → blk 42`). -/
private theorem dq8_eq_anc_part_buf
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (scPtr ptr scCap lim64 fp : BitVec 64)
    (xs sc0 : List (BitVec 8)) (pivIdx : Nat)
    (hPivLt : pivIdx < xs.length) (hLenBound : xs.length < 2 ^ 30)
    (hPtrVa : ptr.toNat + xs.length < 2 ^ 64) (hScLen : sc0.length = xs.length) :
    let pivVal := xs[pivIdx]
    BufReaches dq8PartPfn symAddr ab tls
      (fun out m' => ∃ sc1 : List (BitVec 8),
        sc1.length = xs.length ∧
        SortPartBuf sc1 xs.length
          (sortFilterLe BitVec.toNat pivVal.toNat xs)
          (sortFilterGt BitVec.toNat pivVal.toNat xs) ∧
        out = .jump 42
          [.int .w64 scPtr, .int .w64 ptr, .int .w64 scCap,
           .int .w64 (scPtr - 1#64), .int .w64 lim64,
           .int .w64 (BitVec.ofNat 64 xs.length),
           .int .w64 (BitVec.ofNat 64 (sortFilterLe BitVec.toNat pivVal.toNat xs).length),
           .int .w64 fp] [] ∧
        m' = [BufCell.init ptr .full (u8ListBytes xs),
              BufCell.init scPtr .full (u8ListBytes sc1)])
      33 [.int .w64 (scPtr + BitVec.ofNat 64 xs.length),
          .int .w64 ptr, .int .w64 (BitVec.ofNat 64 pivIdx),
          .int .w64 scPtr, .int .w64 ptr, .int .w64 scCap,
          .int .w64 (scPtr - 1#64), .int .w64 lim64,
          .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 0#64,
          .int .w64 (BitVec.ofNat 64 pivIdx), .int .w64 fp] []
      [BufCell.init ptr .full (u8ListBytes xs),
       BufCell.init scPtr .full (u8ListBytes sc0)] := by
  intro pivVal
  have hP1 := dq8_eq_anc_phase_buf symAddr ab tls scPtr ptr scCap lim64 fp
    xs sc0 pivIdx 0 pivIdx hPivLt (Nat.zero_le _) (by omega)
    hLenBound hPtrVa hScLen (by simpa [sortFilterLe, sortFilterGt] using SortPartBuf.init (by omega : xs.length ≤ sc0.length))
  have hNilLe : (sortFilterLe BitVec.toNat xs[pivIdx].toNat ([] : List (BitVec 8))).length = 0 := rfl
  simp only [Nat.sub_zero, List.take_zero, hNilLe, BitVec.add_zero] at hP1
  refine dq8_bufReaches_bind hP1
    (fun _ _ _ ⟨_, _, _, hOut, _⟩ => by cases hOut)
    (fun nb nvs nrs m1 ⟨sc1, h1Len, hPart1, hOut, hm1⟩ => ?_)
  cases hOut; subst hm1
  buf_enter; buf_pure 1; buf_branch
  · rename_i hEq
    exfalso
    simp only [beq_iff_eq] at hEq
    have h1 := congrArg BitVec.toNat hEq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pivIdx < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : xs.length < 2 ^ 64)] at h1; omega
  · rename_i _
    let L1 := sortFilterLe BitVec.toNat pivVal.toNat (xs.take pivIdx)
    let R1 := sortFilterGt BitVec.toNat pivVal.toNat (xs.take pivIdx)
    have hLR1 : L1.length + R1.length = pivIdx := by
      simpa [L1, R1, List.length_take, Nat.min_eq_left (by omega : pivIdx ≤ xs.length)] using
        sortFilterLe_gt_len (key := BitVec.toNat) pivVal.toNat (xs.take pivIdx)
    buf_enter; buf_pure 2
    buf_load 0; · exact bufCell_read_u8List_addr ptr _ .full xs rfl hPivLt (by omega)
    buf_pure 3
    buf_store 1
    · exact bufCell_write_u8List_addr scPtr _ sc1 pivVal rfl
        (by simpa [L1] using show L1.length < sc1.length by omega) (by omega)
    buf_pure 4; buf_br
    have hPart1' : SortPartBuf (sc1.set L1.length pivVal) xs.length
        (sortFilterLe BitVec.toNat pivVal.toNat (xs.take (pivIdx + 1)))
        (sortFilterGt BitVec.toNat pivVal.toNat (xs.take (pivIdx + 1))) := by
      have hTL : sortFilterLe BitVec.toNat pivVal.toNat (xs.take (pivIdx + 1)) = L1 ++ [pivVal] := by
        have h := sortFilterLe_take_succ (key := BitVec.toNat) (ws := xs) (pk := pivVal.toNat) hPivLt
        simpa [L1, pivVal] using h
      have hTR : sortFilterGt BitVec.toNat pivVal.toNat (xs.take (pivIdx + 1)) = R1 := by
        have h := sortFilterGt_take_succ (key := BitVec.toNat) (ws := xs) (pk := pivVal.toNat) hPivLt
        simpa [R1, pivVal] using h
      rw [hTL, hTR]
      exact hPart1.pushLeft (by simpa [L1, R1] using show L1.length + R1.length < xs.length by omega) pivVal
    have hL1Inc : BitVec.ofNat 64 (sortFilterLe BitVec.toNat pivVal.toNat (xs.take pivIdx)).length + 1#64 =
        BitVec.ofNat 64 (sortFilterLe BitVec.toNat pivVal.toNat (xs.take (pivIdx + 1))).length := by
      have h := sortFilterLe_take_succ (key := BitVec.toNat) (ws := xs) (pk := pivVal.toNat) hPivLt
      have hL : (sortFilterLe BitVec.toNat pivVal.toNat (xs.take (pivIdx + 1))).length = L1.length + 1 := by
        simpa [L1, pivVal] using congrArg List.length h
      rw [hL]; apply BitVec.eq_of_toNat_eq; simp [L1]
    have hNextSc : scPtr + BitVec.ofNat 64 (xs.length - pivIdx) - 1#64 =
        scPtr + BitVec.ofNat 64 (xs.length - (pivIdx + 1)) := by
      rw [bv64_add_ofNat_sub scPtr (by omega : 1 ≤ xs.length - pivIdx)]
      rfl
    have hNextPtr : ptr + BitVec.ofNat 64 pivIdx + 1#64 = ptr + BitVec.ofNat 64 (pivIdx + 1) :=
      bv64_add_ofNat_add ptr pivIdx 1
    rw [hNextSc, hNextPtr, hL1Inc]
    have hP2 := dq8_eq_anc_phase_buf symAddr ab tls scPtr ptr scCap lim64 fp
      xs (sc1.set L1.length pivVal) pivIdx (pivIdx + 1) xs.length hPivLt (by omega) (Nat.le_refl _)
      hLenBound hPtrVa (by simp [h1Len]) hPart1'
    refine dq8_bufReaches_bind hP2
      (fun _ _ _ ⟨_, _, _, hOut, _⟩ => by cases hOut)
      (fun nb nvs nrs m2 ⟨sc2, h2Len, hPart2, hOut, hm2⟩ => ?_)
    cases hOut; subst hm2
    buf_enter; buf_pure 1; buf_branch
    · rename_i _
      rw [List.take_length] at hPart2
      exact BufReachesAux.done _ _ _ _ ⟨sc2, h2Len, hPart2, by simp [List.take_length, pivVal], rfl⟩
    · rename_i hNe; exfalso; exact hNe (by simp)

/-- Reverse-copy loop (`blk 43 → blk 46`) for equal-to-ancestor partition (`rightWs.length ≥ 1`). -/
private theorem dq8_eq_anc_revcopy_buf
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (scPtr ptr scCap lim64 fp : BitVec 64)
    (leftWs rightWs xs0 sc : List (BitVec 8))
    (hXsLen : xs0.length = leftWs.length + rightWs.length)
    (hXsTake : xs0.take leftWs.length = leftWs)
    (hRightPos : 1 ≤ rightWs.length)
    (hLenBound : leftWs.length + rightWs.length < 2 ^ 30)
    (hScLen : sc.length = leftWs.length + rightWs.length)
    (hPart : SortPartBuf sc (leftWs.length + rightWs.length) leftWs rightWs) :
    let len := leftWs.length + rightWs.length
    BufReaches dq8PartPfn symAddr ab tls
      (fun out m' =>
        out = .jump 46
          [.int .w64 scPtr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 rightWs.length),
           .int .w64 scCap, .int .w64 lim64, .int .w64 (BitVec.ofNat 64 leftWs.length),
           .int .w64 fp] [] ∧
        m' = [BufCell.init ptr .full (u8ListBytes (leftWs ++ rightWs)),
              BufCell.init scPtr .full (u8ListBytes sc)])
      43 [.int .w64 scPtr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 rightWs.length),
          .int .w64 scCap, .int .w64 (scPtr - 1#64), .int .w64 lim64,
          .int .w64 (BitVec.ofNat 64 len), .int .w64 (BitVec.ofNat 64 leftWs.length),
          .int .w64 fp] []
      [BufCell.init ptr .full (u8ListBytes xs0),
       BufCell.init scPtr .full (u8ListBytes sc)] := by
  intro len
  buf_enter; buf_pure 4; buf_br
  have hLoop : ∀ (rem k : Nat) (curXs : List (BitVec 8)),
      rem = rightWs.length - k → k < rightWs.length → curXs.length = len →
      curXs.take (leftWs.length + k) = leftWs ++ rightWs.take k →
      BufReaches dq8PartPfn symAddr ab tls
        (fun out m' =>
          out = .jump 46
            [.int .w64 scPtr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 rightWs.length),
             .int .w64 scCap, .int .w64 lim64, .int .w64 (BitVec.ofNat 64 leftWs.length),
             .int .w64 fp] [] ∧
          m' = [BufCell.init ptr .full (u8ListBytes (leftWs ++ rightWs)),
                BufCell.init scPtr .full (u8ListBytes sc)])
        44 [.int .w64 (BitVec.ofNat 64 (len - k)),
            .int .w64 (ptr + BitVec.ofNat 64 k),
            .int .w64 scPtr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 rightWs.length),
            .int .w64 scCap, .int .w64 (scPtr - 1#64), .int .w64 lim64,
            .int .w64 (BitVec.ofNat 64 len), .int .w64 (BitVec.ofNat 64 leftWs.length),
            .int .w64 fp] []
        [BufCell.init ptr .full (u8ListBytes curXs), BufCell.init scPtr .full (u8ListBytes sc)] := by
    intro rem; induction rem with
    | zero => intro k _ hrem hk; omega
    | succ rem' ih =>
      intro k curXs hrem hk hCurL hTake
      buf_enter; buf_pure 1
      have hReadAddr : (scPtr - 1#64) + BitVec.ofNat 64 (len - k) =
          scPtr + BitVec.ofNat 64 (len - 1 - k) := by
        rw [bv64_sub1_add_ofNat scPtr (by omega)]; congr 2; omega
      buf_load 1; · exact bufCell_read_u8List_addr scPtr _ .full sc hReadAddr (by omega) (by omega)
      buf_pure 3
      have hWriteAddr : (ptr + BitVec.ofNat 64 k) + BitVec.ofNat 64 leftWs.length =
          ptr + BitVec.ofNat 64 (leftWs.length + k) := by
        rw [bv64_add_ofNat_add]; congr 2; omega
      buf_store 0; · exact bufCell_write_u8List_addr ptr _ curXs _ hWriteAddr (by omega) (by omega)
      buf_pure 3
      have hVal : sc[len - 1 - k]'(by omega) = rightWs[k]'hk := sortPartBuf_get_rev hPart hk
      have hNextTake : (curXs.set (leftWs.length + k) sc[len - 1 - k]).take (leftWs.length + (k + 1)) =
          leftWs ++ rightWs.take (k + 1) := by
        rw [show leftWs.length + (k + 1) = (leftWs.length + k) + 1 by omega,
          drift_list_take_set_eq_append curXs (leftWs.length + k) _ (by omega),
          hTake, hVal, List.take_succ_eq_append_getElem hk, List.append_assoc]
      have hDec : BitVec.ofNat 64 (len - k) - 1#64 = BitVec.ofNat 64 (len - (k + 1)) := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub_of_le]
        · simp [Nat.mod_eq_of_lt (by omega : len - k < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : len - (k + 1) < 2 ^ 64)]; omega
        · simp [BitVec.le_def, Nat.mod_eq_of_lt (by omega : len - k < 2 ^ 64)]; omega
      have hNextPtr : ptr + BitVec.ofNat 64 k + 1#64 = ptr + BitVec.ofNat 64 (k + 1) :=
        bv64_add_ofNat_add ptr k 1
      rw [hDec, hNextPtr]
      buf_branch
      · rename_i hNe
        have hkNext : k + 1 < rightWs.length := by
          simp only [bne_iff_ne, ne_eq] at hNe
          by_cases hlt : k + 1 < rightWs.length
          · exact hlt
          · exfalso; apply hNe; congr 1; omega
        exact ih (k + 1) _ (by omega) hkNext (by simp [hCurL]) hNextTake
      · rename_i hEq
        have hkEnd : k + 1 = rightWs.length := by
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hEq
          have h1 := congrArg BitVec.toNat hEq
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : leftWs.length < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : len - (k + 1) < 2 ^ 64)] at h1; omega
        have hEqAll : curXs.set (leftWs.length + k) sc[len - 1 - k] = leftWs ++ rightWs :=
          (List.take_of_length_le (by simp [hCurL, len] :
            (curXs.set (leftWs.length + k) sc[len - 1 - k]).length ≤ leftWs.length + rightWs.length)).symm.trans
            (by simpa [hkEnd] using hNextTake)
        rw [hEqAll]
        buf_enter; buf_pure 1; buf_branch
        · rename_i hBad
          exfalso; simp only [BitVec.ult_iff_lt, BitVec.lt_def, BitVec.toNat_ofNat] at hBad
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hBad; omega
        · rename_i _
          exact BufReachesAux.done _ _ _ _ ⟨rfl, rfl⟩
  have h0 := hLoop rightWs.length 0 xs0 (by omega) (by omega) hXsLen (by simpa using hXsTake)
  simpa [Nat.sub_zero, BitVec.add_zero] using h0

/-- Tier-0 `wpBlockTerm` proof for the equal-to-ancestor `≤ pivVal` vs `> pivVal` partition
    (`blk 31 → blk 78` if `rightWs = []`, else `blk 31 → blk 46`).
    Spills `cmp` into `[ab 0 .. ab 0 + 8)` and returns `ptsToU64 (ab 0) .full cmp`. -/
public theorem driftQuicksortU8_eq_anc_part_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {d : Nat} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (hP3 : P.fns 3 = none) (mcs : Nat)
    (hMemcpy : ∀ (dstBs srcBs : List (BitVec 8)),
      ext.calls 3 15 (V4CallSpec.ofCallSpecExact 15 3 0 (ipnsortMemcpySpec .full dstBs srcBs mcs)))
    (scPtr ptr lim64 cmp fp : BitVec 64)
    (xs sc0 : List (BitVec 8)) (scLen pivIdx : Nat) (oldSpill : BitVec 64) (F : SepProp)
    (hPivLt : pivIdx < xs.length) (hLenBound : xs.length < 2 ^ 30)
    (hScCap : xs.length ≤ scLen) (hScBound : scLen ≤ 2 ^ 63) (hScLen : sc0.length = xs.length)
    (hRet : let leftWs := sortFilterLe BitVec.toNat xs[pivIdx].toNat xs
      sortFilterGt BitVec.toNat xs[pivIdx].toNat xs = [] →
      ∀ sc1 : List (BitVec 8), sc1.length = xs.length →
      (ptsTo ptr .full (u8ListBytes leftWs) ∗
       ptsTo scPtr .full (u8ListBytes sc1) ∗
       ptsToU64 (ab 0) .full cmp ∗ F) ⊢ post [])
    (hCont : let leftWs := sortFilterLe BitVec.toNat xs[pivIdx].toNat xs
      let rightWs := sortFilterGt BitVec.toNat xs[pivIdx].toNat xs
      1 ≤ rightWs.length →
      ∀ sc1 : List (BitVec 8), sc1.length = xs.length →
      (ptsTo ptr .full (u8ListBytes (leftWs ++ rightWs)) ∗
       ptsTo scPtr .full (u8ListBytes sc1) ∗
       ptsToU64 (ab 0) .full cmp ∗ F) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
          driftQuicksortU8_l2 ab post tailPost onExit
          46 [.int .w64 scPtr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 rightWs.length),
              .int .w64 (BitVec.ofNat 64 scLen), .int .w64 lim64,
              .int .w64 (BitVec.ofNat 64 leftWs.length), .int .w64 fp]) :
    (ptsTo ptr .full (u8ListBytes xs) ∗
     ptsTo scPtr .full (u8ListBytes sc0) ∗
     ptsToU64 (ab 0) .full oldSpill ∗ F) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        driftQuicksortU8_l2 ab post tailPost onExit
        31 [.int .w64 scPtr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 scLen),
            .int .w64 lim64, .int .w64 (BitVec.ofNat 64 xs.length),
            .int .w64 cmp, .int .w64 (BitVec.ofNat 64 pivIdx), .int .w64 fp] := by
  have hXsNe : u8ListBytes xs ≠ [] := by
    intro h; have hL := congrArg List.length h; rw [u8ListBytes_length, List.length_nil] at hL; omega
  refine Entails.trans (sepConj_mono (assert_pure_left (ptsTo_va_bound hXsNe)) Entails.rfl) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜ptr.toNat + (u8ListBytes xs).length ≤ USER_VA_LIMIT⌝ ∗
    (ptsTo ptr .full (u8ListBytes xs) ∗ ptsTo scPtr .full (u8ListBytes sc0) ∗
     ptsToU64 (ab 0) .full oldSpill ∗ F)) ?_
  refine pure_sepConj_elim_left fun hPtrVaLim => ?_
  have hPtrVa : ptr.toNat + xs.length < 2 ^ 64 := by
    rw [u8ListBytes_length] at hPtrVaLim; unfold USER_VA_LIMIT at hPtrVaLim; omega
  -- `blk 31`: check `scCap < len` (false) → `blk 32`: store `cmp` to `ab 0` → `blk 33`
  have hNBad : ¬ (BitVec.ofNat 64 scLen).ult (BitVec.ofNat 64 xs.length) = true := by
    simp only [BitVec.ult_iff_lt, BitVec.lt_def, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  prog_steps; simp only [hNBad, Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  let pivVal := xs[pivIdx]
  let leftWs := sortFilterLe BitVec.toNat pivVal.toNat xs
  let rightWs := sortFilterGt BitVec.toNat pivVal.toNat xs
  have hLR : leftWs.length + rightWs.length = xs.length :=
    sortFilterLe_gt_len (key := BitVec.toNat) pivVal.toNat xs
  have hWp1 := dq8_wpBlockTerm_of_bufReaches_empty (P := P) (ext := ext) (cfg := cfg)
    (onExit := onExit) (d := d) (post := post) (tailPost := tailPost)
    (F := ptsToU64 (ab 0) .full cmp ∗ F)
    (dq8_eq_anc_part_buf ext.symAddr ab cfg.tlsBase scPtr ptr (BitVec.ofNat 64 scLen) lim64 fp
      xs sc0 pivIdx hPivLt hLenBound hPtrVa hScLen)
    (fun nb nvs nrs m1 ⟨sc1, h1Len, hPart1, hOut, hm1⟩ => by
      cases hOut; subst hm1
      change ((ptsTo ptr .full (u8ListBytes xs) ∗
        (ptsTo scPtr .full (u8ListBytes sc1) ∗ emp)) ∗ (ptsToU64 (ab 0) .full cmp ∗ F)) ⊢ _
      prog_steps
      have hXsSp : ptsTo ptr .full (u8ListBytes xs) =
          ptsTo ptr .full (u8ListBytes (xs.take leftWs.length)) ∗
          ptsTo (ptr + BitVec.ofNat 64 leftWs.length) .full (u8ListBytes (xs.drop leftWs.length)) :=
        u8Array_split_at ptr .full xs leftWs.length (by omega) (by omega)
      have hScSp : ptsTo scPtr .full (u8ListBytes sc1) =
          ptsTo scPtr .full (u8ListBytes (sc1.take leftWs.length)) ∗
          ptsTo (scPtr + BitVec.ofNat 64 leftWs.length) .full (u8ListBytes (sc1.drop leftWs.length)) :=
        u8Array_split_at scPtr .full sc1 leftWs.length (by omega) (by omega)
      rw [hXsSp, hScSp]
      refine Entails.trans (by sep_perm : _ ⊢
        ptsTo ptr .full (u8ListBytes (xs.take leftWs.length)) ∗
        ptsTo scPtr .full (u8ListBytes (sc1.take leftWs.length)) ∗
        (ptsTo (ptr + BitVec.ofNat 64 leftWs.length) .full (u8ListBytes (xs.drop leftWs.length)) ∗
         ptsTo (scPtr + BitVec.ofNat 64 leftWs.length) .full (u8ListBytes (sc1.drop leftWs.length)) ∗
         ptsToU64 (ab 0) .full cmp ∗ F)) ?_
      refine dq8_memcpy_call (n := leftWs.length) hP3 (hMemcpy _ _) rfl
        (by rw [u8ListBytes_length, List.length_take]; omega)
        (by rw [u8ListBytes_length, List.length_take]; omega) (by omega) ?_
      have hScTake : sc1.take leftWs.length = leftWs := hPart1.2.2.1
      rw [hScTake]
      let xsMid := leftWs ++ xs.drop leftWs.length
      have hXsMidLen : xsMid.length = xs.length := by simp [xsMid]; omega
      have hXsMidTake : xsMid.take leftWs.length = leftWs := List.take_left' rfl
      have hRejoinXs : ptsTo ptr .full (u8ListBytes xsMid) =
          ptsTo ptr .full (u8ListBytes leftWs) ∗
          ptsTo (ptr + BitVec.ofNat 64 leftWs.length) .full (u8ListBytes (xs.drop leftWs.length)) := by
        rw [u8ListBytes_append, AtomSep.ptsTo_append (by simp [u8ListBytes_length]; omega)]
        simp [u8ListBytes_length]
      have hRejoinSc : ptsTo scPtr .full (u8ListBytes sc1) =
          ptsTo scPtr .full (u8ListBytes leftWs) ∗
          ptsTo (scPtr + BitVec.ofNat 64 leftWs.length) .full (u8ListBytes (sc1.drop leftWs.length)) := by
        simpa only [hScTake] using hScSp
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo ptr .full (u8ListBytes leftWs) ∗
         ptsTo (ptr + BitVec.ofNat 64 leftWs.length) .full (u8ListBytes (xs.drop leftWs.length))) ∗
        (ptsTo scPtr .full (u8ListBytes leftWs) ∗
         ptsTo (scPtr + BitVec.ofNat 64 leftWs.length) .full (u8ListBytes (sc1.drop leftWs.length))) ∗
        ptsToU64 (ab 0) .full cmp ∗ F) ?_
      rw [← hRejoinXs, ← hRejoinSc]
      prog_steps
      split
      · -- `rightWs.length = 0` → `blk 78` (`ret []`)
        rename_i hEqLen
        have hRNil : rightWs = [] := by
          simp only [beq_iff_eq] at hEqLen
          have h1 := congrArg BitVec.toNat hEqLen
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : xs.length < 2 ^ 64),
            Nat.mod_eq_of_lt (by simpa [leftWs, pivVal] using show leftWs.length < 2 ^ 64 by omega)] at h1
          change xs.length = leftWs.length at h1
          exact List.eq_nil_of_length_eq_zero (by omega)
        have hMidEq : xsMid = leftWs := by
          have hLAll : leftWs.length = xs.length := by
            have : rightWs.length = 0 := by simp [hRNil]
            omega
          simp [xsMid, List.drop_of_length_le (Nat.le_of_eq hLAll.symm)]
        prog_steps
        rw [hMidEq]
        exact hRet hRNil sc1 h1Len
      · -- `rightWs.length ≥ 1` → `blk 43..45 → blk 46`
        rename_i hNeLen
        have hRightPos : 1 ≤ rightWs.length := by
          by_cases h0 : rightWs.length = 0
          · exfalso; apply hNeLen; simp only [beq_iff_eq]
            change BitVec.ofNat 64 xs.length = BitVec.ofNat 64 leftWs.length; congr 1; omega
          · omega
        have hSubR : BitVec.ofNat 64 xs.length -
            BitVec.ofNat 64 (sortFilterLe BitVec.toNat xs[pivIdx].toNat xs).length =
            BitVec.ofNat 64 rightWs.length := by
          change BitVec.ofNat 64 xs.length - BitVec.ofNat 64 leftWs.length = BitVec.ofNat 64 rightWs.length
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub_of_le]
          · simp [Nat.mod_eq_of_lt (by omega : xs.length < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : leftWs.length < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : rightWs.length < 2 ^ 64)]; omega
          · simp [BitVec.le_def, Nat.mod_eq_of_lt (by omega : xs.length < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : leftWs.length < 2 ^ 64)]; omega
        rw [hSubR]
        have hWp2 := dq8_wpBlockTerm_of_bufReaches_empty (P := P) (ext := ext) (cfg := cfg)
          (onExit := onExit) (d := d) (post := post) (tailPost := tailPost)
          (F := ptsToU64 (ab 0) .full cmp ∗ F)
          (dq8_eq_anc_revcopy_buf ext.symAddr ab cfg.tlsBase scPtr ptr (BitVec.ofNat 64 scLen)
            lim64 fp leftWs rightWs xsMid sc1
            (by omega) hXsMidTake hRightPos (by omega) (by omega) (by simpa [hLR] using hPart1))
          (fun nb nvs nrs m2 ⟨hOut2, hm2⟩ => by
            cases hOut2; subst hm2
            change ((ptsTo ptr .full (u8ListBytes (leftWs ++ rightWs)) ∗
              (ptsTo scPtr .full (u8ListBytes sc1) ∗ emp)) ∗ (ptsToU64 (ab 0) .full cmp ∗ F)) ⊢ _
            refine Entails.trans (by sep_perm : _ ⊢
              ptsTo ptr .full (u8ListBytes (leftWs ++ rightWs)) ∗
              ptsTo scPtr .full (u8ListBytes sc1) ∗
              ptsToU64 (ab 0) .full cmp ∗ F) ?_
            exact hCont hRightPos sc1 h1Len)
          (fun _ _ _ ⟨hOut2, _⟩ => by cases hOut2)
        change ((ptsTo ptr .full (u8ListBytes xsMid) ∗
          (ptsTo scPtr .full (u8ListBytes sc1) ∗ emp)) ∗ (ptsToU64 (ab 0) .full cmp ∗ F)) ⊢ _ at hWp2
        rw [hLR] at hWp2
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo ptr .full (u8ListBytes xsMid) ∗ (ptsTo scPtr .full (u8ListBytes sc1) ∗ emp)) ∗
          (ptsToU64 (ab 0) .full cmp ∗ F)) ?_
        exact hWp2)
    (fun _ _ _ ⟨_, _, _, hOut, _⟩ => by cases hOut)
  change ((ptsTo ptr .full (u8ListBytes xs) ∗
    (ptsTo scPtr .full (u8ListBytes sc0) ∗ emp)) ∗ (ptsToU64 (ab 0) .full cmp ∗ F)) ⊢ _ at hWp1
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo ptr .full (u8ListBytes xs) ∗ (ptsTo scPtr .full (u8ListBytes sc0) ∗ emp)) ∗
    (ptsToU64 (ab 0) .full cmp ∗ F)) ?_
  exact hWp1

end VerifiedLibraries.RustStd.Sort
