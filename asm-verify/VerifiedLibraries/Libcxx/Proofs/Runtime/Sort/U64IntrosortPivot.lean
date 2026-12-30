/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.U64IntrosortCommon
import ProofLib.Arm64.Sep.Tactics

set_option autoImplicit false

/-! # `std::__1::__introsort<uint64_t*, true>` — Pivot Selection (`B12`–`B16`)

Proves `wpIntrosort_B12_pivot` on ProofLib V5 Tier 0 (`MidProg`) covering both paths of `B12`:
- `24 ≤ xs.length < 129` (`B16`): branchless median-of-3 on `(0, m, n - 1)`.
- `129 ≤ xs.length` (`B13 → B14 → (B15 → B18 | B17)`): branchless Tukey's ninther on
  `(0, m, n - 1)`, `(1, m - 1, n - 2)`, `(2, m + 1, n - 3)`, median-of-3 on `(m - 1, m, m + 1)`,
  and swap of `(0, m)`.

Both paths preserve `ys.Perm xs` and dispatch on `leftmost` to `B18` (`leftmost = true`) or `B17`
(`leftmost = false`) with identical continuation arguments.
-/

public section

namespace VerifiedLibraries.Libcxx.SortU64

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Generated.StdIntrosortU64Decomp

/-! ## 1. Pure Arithmetic & `cswap2` Helpers -/

private theorem bv64_and1_of_getLsbD_p (v : BitVec 64) :
    (v &&& 1#64) = if v.getLsbD 0 then 1#64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  cases k with
  | zero =>
    cases h0 : v.getLsbD 0 <;>
    · simp only [h0, Bool.false_eq_true, ite_false, ite_true, BitVec.getLsbD_and]
      decide
  | succ m =>
    have hm : (1#64).getLsbD (m + 1) = false := by
      simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]
    cases h0 : v.getLsbD 0 <;> simp [hm]

private theorem bv64_lshr1_shl3_eq_eight_mul_div2 {n : Nat} (hn : 8 * n < 2 ^ 64) :
    ((BitVec.ofNat 64 n >>> 1) <<< 3) = BitVec.ofNat 64 (8 * (n / 2)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 8 * (n / 2) < 2 ^ 64 by omega),
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hlt : n / 2 ^ 1 * 2 ^ 3 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt]
  omega

private theorem bv64_ptr_add_const (first : BitVec 64) (n k : Nat) :
    first + BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 (8 * k) =
      first + BitVec.ofNat 64 (8 * (n + k)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * n + 8 * k = 8 * (n + k) by omega]

private theorem bv64_ptr_add_eight_p (first : BitVec 64) (n : Nat) :
    first + BitVec.ofNat 64 (8 * n) + 8#64 = first + BitVec.ofNat 64 (8 * (n + 1)) :=
  bv64_ptr_add_const first n 1

private theorem min_peephole_p {x y z u : BitVec 64}
    (hu : (cswap2 u64Lt x y).1 = u) (hzy : z ≤ y) :
    (if u.ult z = true then x else z) = (cswap2 u64Lt u z).1 := by
  subst hu
  rw [bv64_ult_eq_u64Lt]
  dsimp [cswap2]
  by_cases hxy : u64Lt y x = true
  · simp only [hxy, ite_true]
    have hyz : u64Lt y z = false := (u64Lt_eq_false_iff_le z y).mpr hzy
    simp only [hyz, Bool.false_eq_true, ite_false]
    rcases Nat.lt_or_eq_of_le (BitVec.le_def.mp hzy) with h | h
    · simp [(u64Lt_eq_true_iff_lt z y).mpr (BitVec.lt_def.mpr h)]
    · have heq : z = y := BitVec.eq_of_toNat_eq h
      subst heq; simp [hyz]
  · have hxy' : u64Lt y x = false := Bool.eq_false_iff.mpr hxy
    simp only [hxy', Bool.false_eq_true, ite_false]
    by_cases hxz : u64Lt x z = true
    · have hzx : u64Lt z x = false :=
        (u64Lt_eq_false_iff_le x z).mpr (BitVec.le_of_lt ((u64Lt_eq_true_iff_lt x z).mp hxz))
      simp [hxz, hzx]
    · have hxz' : u64Lt x z = false := Bool.eq_false_iff.mpr hxz
      have hle := (u64Lt_eq_false_iff_le z x).mp hxz'
      rcases Nat.lt_or_eq_of_le (BitVec.le_def.mp hle) with h | h
      · simp [hxz', (u64Lt_eq_true_iff_lt z x).mpr (BitVec.lt_def.mpr h)]
      · have heq : z = x := BitVec.eq_of_toNat_eq h
        subst heq; simp [hxz']

private theorem cswap2_fst_le_snd_p {x y lo hi : BitVec 64} (h : cswap2 u64Lt x y = (lo, hi)) :
    lo ≤ hi := by
  dsimp [cswap2] at h
  by_cases hlt : u64Lt y x = true
  · simp only [hlt, ite_true, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact BitVec.le_of_lt ((u64Lt_eq_true_iff_lt y x).mp hlt)
  · have hlt' : u64Lt y x = false := Bool.eq_false_iff.mpr hlt
    simp only [hlt', Bool.false_eq_true, ite_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact (u64Lt_eq_false_iff_le x y).mp hlt'

private theorem min_peephole_assoc {x y z u : BitVec 64}
    (hu : (cswap2 u64Lt x y).1 = u) (hz : z ≤ y) :
    (cswap2 u64Lt z x).1 = (cswap2 u64Lt z u).1 := by
  subst hu
  dsimp [cswap2]
  cases h1 : u64Lt y x <;> cases h2 : u64Lt x z <;> cases h3 : u64Lt y z <;>
    simp only [h2, h3, Bool.false_eq_true, ite_true, ite_false] <;>
    simp only [u64Lt, decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2 h3 <;> bv_omega

private theorem max_peephole_p {x y z u : BitVec 64}
    (hu : (cswap2 u64Lt x y).1 = u) (hz : z ≤ y) :
    (if x.ult z = true then z else u) = (cswap2 u64Lt z u).2 := by
  subst hu
  rw [bv64_ult_eq_u64Lt]
  dsimp [cswap2]
  cases h1 : u64Lt y x <;> cases h2 : u64Lt x z <;> cases h3 : u64Lt y z <;>
    simp only [h2, h3, Bool.false_eq_true, ite_true, ite_false] <;>
    simp only [u64Lt, decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2 h3 <;>
    (try rfl) <;> (exfalso; bv_omega)

private theorem sort3_outputs_perm (a b c a1 b1 b2 c1 a2 b3 : BitVec 64)
    (hp1 : cswap2 u64Lt a b = (a1, b1))
    (hp2 : cswap2 u64Lt b1 c = (b2, c1))
    (hp3 : cswap2 u64Lt a1 b2 = (a2, b3)) :
    [a2, b3, c1].Perm [a, b, c] := by
  have h1 := cswap2_perm u64Lt a b; rw [hp1] at h1; dsimp only at h1
  have h2 := cswap2_perm u64Lt b1 c; rw [hp2] at h2; dsimp only at h2
  have h3 := cswap2_perm u64Lt a1 b2; rw [hp3] at h3; dsimp only at h3
  rw [List.perm_iff_count] at h1 h2 h3 ⊢
  intro x
  have c1' := h1 x; have c2' := h2 x; have c3' := h3 x
  simp only [List.count_cons, List.count_nil] at c1' c2' c3' ⊢
  omega

/-- Collapse 5 overwrites on 3 distinct indices `(i, j, k)` (write `k, i, k, j, i`)
    to 3 canonical writes `((xs.set i vi).set j vj).set k vk`. -/
private theorem set5_eq_set3 {xs : List (BitVec 64)} {i j k : Nat}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (z0 x0 vk vj vi : BitVec 64) :
    (((((xs.set k z0).set i x0).set k vk).set j vj).set i vi) =
      (((xs.set i vi).set j vj).set k vk) := by
  apply List.ext_getElem (by simp)
  intro idx h1 h2
  by_cases hi : idx = i
  · subst hi; simp [List.getElem_set_ne hij.symm, List.getElem_set_ne hik.symm]
  · by_cases hj : idx = j
    · subst hj; simp [List.getElem_set_ne hij, List.getElem_set_ne hjk.symm]
    · by_cases hk : idx = k
      · subst hk; simp [List.getElem_set_ne hik, List.getElem_set_ne hjk]
      · simp [List.getElem_set_ne (Ne.symm hi), List.getElem_set_ne (Ne.symm hj),
          List.getElem_set_ne (Ne.symm hk)]

/-! ## 2. Block `B16`: Median-of-3 (`24 ≤ xs.length < 129`) -/

/-- Block `B16`: branchless median-of-3 on `(0, m, n - 1)`, preserving `ys.Perm xs` and
dispatching on `leftmost` to `B18` (`true`) or `B17` (`false`). -/
private theorem wpIntrosort_B16
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last lmVal one ab0 depthState : BitVec 64} {xs : List (BitVec 64)}
    {leftmost : Bool} {m e : Nat}
    (hLen : 24 ≤ xs.length)
    (hm_eq : m = xs.length / 2) (he_eq : e = xs.length - 1)
    (hLast : last = first + BitVec.ofNat 64 (8 * xs.length))
    (hVa : first.toNat + 8 * xs.length ≤ 2 ^ 48)
    (hLm : lmVal.getLsbD 0 = leftmost)
    (hCont : ∀ ys : List (BitVec 64), ys.Perm xs →
      (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
        wpIntrosortBlk ext onExit d ab post (if leftmost then 18 else 17)
          [.int .w64 first, .int .w64 last, .int .w64 lmVal,
           .int .w64 one, .int .w64 ab0, .int .w64 depthState]) :
    (ptsTo first .full (u64ListBytes xs) ∗ F) ⊢
      wpIntrosortBlk ext onExit d ab post 16
        [.int .w64 first, .int .w64 last, .int .w64 lmVal,
         .int .w64 one, .int .w64 ab0,
         .int .w64 (first + BitVec.ofNat 64 (8 * m)),
         .int .w64 depthState,
         .int .w64 (xs[e]'(by omega))] := by
  have h0 : 0 < xs.length := by omega
  have hm0 : m < xs.length := by omega
  have he0 : e < xs.length := by omega
  have h0m : (0 : Nat) ≠ m := by omega
  have h0e : (0 : Nat) ≠ e := by omega
  have hme : m ≠ e := by omega
  have hLastM8 : last + 0xfffffffffffffff8#64 = first + BitVec.ofNat 64 (8 * e) := by
    rw [hLast, he_eq]; exact bv64_ptr_add_neg8 first (by omega)
  have hAnd : lmVal &&& 1#64 = if leftmost then 1#64 else 0#64 := by
    rw [bv64_and1_of_getLsbD_p, hLm]
  prog_enter
  -- Stage 1: cswap(xs[0], xs[e]) -> (a1, c1), store c1 at e, a1 at 0
  refine wpOps_load_u64 (i := 0) (by simp [envGet, Val.as64]) h0 ?_
  prog_pure_n 20
  simp only [bv64_cswap_min', bv64_cswap_max, cswap2_comm_fst (xs[0]'h0) (xs[e]'he0)]
  generalize hp1 : cswap2 u64Lt (xs[0]'h0) (xs[e]'he0) = p1; rcases p1 with ⟨a1, c1⟩
  refine wpOps_store_u64 (i := e) (v := c1)
    (by simp [envGet, Val.as64, hLastM8]) (by simp [envGet]) he0 (by omega) ?_
  refine wpOps_store_u64 (i := 0) (v := a1)
    (by simp [envGet, Val.as64]) (by simp [envGet])
    (by simp; omega) (by simp; omega) ?_
  -- Stage 2: cswap(xs[m], c1) -> (b1, c2), store c2 at e
  prog_pure_n 4
  refine wpOps_load_u64 (i := e)
    (by simp [envGet, Val.as64, hLastM8]) (by simp; omega) ?_
  refine wpOps_load_u64 (i := m)
    (by simp [envGet, Val.as64]) (by simp; omega) ?_
  simp only [List.getElem_set_ne h0e, List.getElem_set_self, List.getElem_set_ne h0m,
    List.getElem_set_ne hme.symm]
  prog_pure_n 20
  simp only [bv64_cswap_min', bv64_cswap_max, cswap2_comm_snd (xs[m]'hm0) c1]
  generalize hp2 : cswap2 u64Lt (xs[m]'hm0) c1 = p2; rcases p2 with ⟨b1, c2⟩
  refine wpOps_store_u64 (i := e) (v := c2)
    (by simp [envGet, Val.as64, hLastM8]) (by simp [envGet])
    (by simp; omega) (by simp; omega) ?_
  -- Stage 3: cswap(a1, b1) -> (a2, b2), store a2 (min) at m, b2 (max/median) at 0
  refine wpOps_load_u64 (i := 0)
    (by simp [envGet, Val.as64]) (by simp; omega) ?_
  refine wpOps_load_u64 (i := m)
    (by simp [envGet, Val.as64]) (by simp; omega) ?_
  simp only [List.getElem_set_ne h0e.symm, List.getElem_set_self, List.getElem_set_ne hme.symm,
    List.getElem_set_ne h0m]
  have ha1_le_c1 : a1 ≤ c1 := cswap2_fst_le_snd_p hp1
  have hb1_eq : (cswap2 u64Lt (xs[m]'hm0) c1).1 = b1 := by rw [hp2]
  prog_pure_n 10
  simp only [min_peephole_p hb1_eq ha1_le_c1, cswap2_comm_fst a1 b1]
  refine wpOps_store_u64 (i := m) (v := (cswap2 u64Lt a1 b1).1)
    (by simp [envGet, Val.as64]) (by simp [envGet])
    (by simp; omega) (by simp; omega) ?_
  refine wpOps_load_u64 (i := 0)
    (by simp [envGet, Val.as64]) (by simp; omega) ?_
  simp only [List.getElem_set_ne h0m.symm, List.getElem_set_ne h0e.symm, List.getElem_set_self]
  prog_pure_n 10
  simp only [bv64_cswap_max]
  refine wpOps_store_u64 (i := 0) (v := (cswap2 u64Lt a1 b1).2)
    (by simp [envGet, Val.as64]) (by simp [envGet])
    (by simp; omega) (by simp; omega) ?_
  generalize hp3 : cswap2 u64Lt a1 b1 = p3; rcases p3 with ⟨a2, b2⟩
  prog_pure_n 10
  prog_term; prog_term
  have hPerm : (((((xs.set e c1).set 0 a1).set e c2).set m a2).set 0 b2).Perm xs := by
    rw [set5_eq_set3 h0m h0e hme]
    have hp2' : cswap2 u64Lt c1 (xs[m]'hm0) = (b1, c2) := by
      rw [Prod.ext_iff, cswap2_comm_fst (xs[m]'hm0) c1, cswap2_comm_snd (xs[m]'hm0) c1]
      exact ⟨congrArg Prod.fst hp2, congrArg Prod.snd hp2⟩
    have h3 : [b2, a2, c2].Perm [xs[0]'h0, xs[m]'hm0, xs[e]'he0] := by
      have h03 := sort3_outputs_perm (xs[0]'h0) (xs[e]'he0) (xs[m]'hm0) a1 c1 b1 c2 a2 b2 hp1 hp2' hp3
      rw [List.perm_iff_count] at h03 ⊢
      intro x; have hx := h03 x; simp only [List.count_cons, List.count_nil] at hx ⊢; omega
    exact set3_perm_of_perm3 h0 hm0 he0 h0m h0e hme h3
  cases leftmost with
  | true =>
    simp only [ite_true] at hAnd hCont ⊢
    rw [ite_true_branch (by simp [hAnd])]
    exact hCont _ hPerm
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hAnd hCont ⊢
    rw [ite_false_branch (by simp [hAnd])]
    exact hCont _ hPerm

/-! ## 3. Blocks `B14` & `B13`: Tukey's Ninther (`129 ≤ xs.length`) -/

/-- Block `B14`: completes register median-of-3 on `(ys[m-1], ys[m], med3)` given
`(p1_lo, p1_hi) = cswap2 u64Lt ys[m] med3` computed at the end of `B13`, writes `(m-1, m, m+1)`,
swaps `(0, m)`, and dispatches on `leftmost`. -/
private theorem wpIntrosort_B14
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last lmVal one ab0 depthState : BitVec 64} {xs ys : List (BitVec 64)}
    {leftmost : Bool} {m : Nat} {med3 p1_lo p1_hi : BitVec 64}
    (hLen : 129 ≤ xs.length) (hLenY : ys.length = xs.length)
    (hm_eq : m = xs.length / 2)
    (hVa : first.toNat + 8 * xs.length ≤ 2 ^ 48)
    (hLm : lmVal.getLsbD 0 = leftmost)
    (hp1 : cswap2 u64Lt (ys[m]'(by omega)) med3 = (p1_lo, p1_hi))
    (hPermLog : (ys.set (m + 1) med3).Perm xs)
    (hCont : ∀ zs : List (BitVec 64), zs.Perm xs →
      (ptsTo first .full (u64ListBytes zs) ∗ F) ⊢
        wpIntrosortBlk ext onExit d ab post (if leftmost then 18 else 17)
          [.int .w64 first, .int .w64 last, .int .w64 lmVal,
           .int .w64 one, .int .w64 ab0, .int .w64 depthState]) :
    (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
      wpIntrosortBlk ext onExit d ab post 14
        [.int .w64 first, .int .w64 last, .int .w64 lmVal,
         .int .w64 one, .int .w64 ab0,
         .int .w64 (first + BitVec.ofNat 64 (8 * m)),
         .int .w64 p1_lo,
         .int .w64 depthState,
         .int .w64 (ys[m - 1]'(by omega)),
         .int .w64 p1_hi] := by
  have hm_ge : 64 ≤ m := by omega
  have h0 : 0 < ys.length := by omega
  have hm_m1 : m - 1 < ys.length := by omega
  have hm0 : m < ys.length := by omega
  have hm_p1 : m + 1 < ys.length := by omega
  have hAnd : lmVal &&& 1#64 = if leftmost then 1#64 else 0#64 := by
    rw [bv64_and1_of_getLsbD_p, hLm]
  have hMidM8 : first + BitVec.ofNat 64 (8 * m) + 0xfffffffffffffff8#64 =
      first + BitVec.ofNat 64 (8 * (m - 1)) :=
    bv64_ptr_add_neg8 first (by omega)
  have hMidP8 : first + BitVec.ofNat 64 (8 * m) + 8#64 =
      first + BitVec.ofNat 64 (8 * (m + 1)) :=
    bv64_ptr_add_eight_p first m
  prog_enter
  -- Stage 2: cswap(ys[m-1], p1_hi) -> (p2_lo, p2_hi)
  prog_pure_n 4
  simp only [bv64_cswap_min', bv64_cswap_max, cswap2_comm_snd (ys[m - 1]'hm_m1) p1_hi]
  generalize hp2 : cswap2 u64Lt (ys[m - 1]'hm_m1) p1_hi = p2; rcases p2 with ⟨p2_lo, p2_hi⟩
  -- Stage 3: cswap(p1_lo, p2_lo) -> (r_lo, r_mid)
  have hp1_le : p1_lo ≤ p1_hi := cswap2_fst_le_snd_p hp1
  have hp2_lo_eq : (cswap2 u64Lt (ys[m - 1]'hm_m1) p1_hi).1 = p2_lo := by rw [hp2]
  prog_pure_n 10
  simp only [bv64_cswap_min', min_peephole_assoc hp2_lo_eq hp1_le, max_peephole_p hp2_lo_eq hp1_le]
  generalize hp3 : cswap2 u64Lt p1_lo p2_lo = p3; rcases p3 with ⟨r_lo, r_mid⟩
  -- Store r_lo at m - 1, r_mid at m, p2_hi at m + 1
  refine wpOps_store_u64 (i := m - 1) (v := r_lo)
    (by simp [envGet, Val.as64, hMidM8]) (by simp [envGet])
    hm_m1 (by omega) ?_
  refine wpOps_store_u64 (i := m) (v := r_mid)
    (by simp [envGet, Val.as64]) (by simp [envGet])
    (by simp; omega) (by simp; omega) ?_
  prog_pure_n 4
  refine wpOps_store_u64 (i := m + 1) (v := p2_hi)
    (by simp [envGet, Val.as64, hMidP8]) (by simp [envGet])
    (by simp; omega) (by simp; omega) ?_
  -- Load ys[0], swap (0, m)
  refine wpOps_load_u64 (i := 0) (by simp [envGet, Val.as64]) (by simp; omega) ?_
  refine wpOps_store_u64 (i := 0) (v := r_mid)
    (by simp [envGet, Val.as64]) (by simp [envGet])
    (by simp; omega) (by simp; omega) ?_
  refine wpOps_store_u64 (i := m)
    (v := (((ys.set (m - 1) r_lo).set m r_mid).set (m + 1) p2_hi)[0]'(by simp; omega))
    (by simp [envGet, Val.as64]) (by simp [envGet])
    (by simp; omega) (by simp; omega) ?_
  prog_pure_n 10
  prog_term; prog_term
  -- Prove final array is a permutation of xs
  have hPermMed : (((ys.set (m - 1) r_lo).set m r_mid).set (m + 1) p2_hi).Perm xs := by
    let ysLog := ys.set (m + 1) med3
    have hEqLog : (((ys.set (m - 1) r_lo).set m r_mid).set (m + 1) p2_hi) =
        (((ysLog.set (m - 1) r_lo).set m r_mid).set (m + 1) p2_hi) := by
      apply List.ext_getElem (by simp [ysLog])
      intro idx h1 h2
      by_cases h_p1 : idx = m + 1
      · subst idx; simp [ysLog]
      · by_cases h_m : idx = m
        · subst idx; simp [ysLog, List.getElem_set_ne (by omega : m + 1 ≠ m)]
        · by_cases h_m1 : idx = m - 1
          · subst idx; simp [ysLog, List.getElem_set_ne (by omega : m + 1 ≠ m - 1),
              List.getElem_set_ne (by omega : m ≠ m - 1)]
          · simp [ysLog, List.getElem_set_ne (Ne.symm h_p1), List.getElem_set_ne (Ne.symm h_m),
              List.getElem_set_ne (Ne.symm h_m1)]
    rw [hEqLog]
    have h3 : [r_lo, r_mid, p2_hi].Perm
        [ysLog[m - 1]'(by simp [ysLog]; omega),
         ysLog[m]'(by simp [ysLog]; omega),
         ysLog[m + 1]'(by simp [ysLog]; omega)] := by
      simp only [ysLog, List.getElem_set_ne (by omega : m + 1 ≠ m - 1),
        List.getElem_set_ne (by omega : m + 1 ≠ m), List.getElem_set_self]
      have hp2' : cswap2 u64Lt p1_hi (ys[m - 1]'hm_m1) = (p2_lo, p2_hi) := by
        rw [Prod.ext_iff, cswap2_comm_fst (ys[m - 1]'hm_m1) p1_hi,
          cswap2_comm_snd (ys[m - 1]'hm_m1) p1_hi]
        exact ⟨congrArg Prod.fst hp2, congrArg Prod.snd hp2⟩
      have h03 := sort3_outputs_perm (ys[m]'hm0) med3 (ys[m - 1]'hm_m1) p1_lo p1_hi p2_lo p2_hi
        r_lo r_mid hp1 hp2' hp3
      rw [List.perm_iff_count] at h03 ⊢
      intro x; have hx := h03 x; simp only [List.count_cons, List.count_nil] at hx ⊢; omega
    exact (set3_perm_of_perm3 (by simp [ysLog]; omega) (by simp [ysLog]; omega)
      (by simp [ysLog]; omega) (by omega) (by omega) (by omega) h3).trans hPermLog
  have hSwapPerm :
      (((((ys.set (m - 1) r_lo).set m r_mid).set (m + 1) p2_hi).set 0 r_mid).set m
        ((((ys.set (m - 1) r_lo).set m r_mid).set (m + 1) p2_hi)[0]'(by simp; omega))).Perm xs := by
    let zs := ((ys.set (m - 1) r_lo).set m r_mid).set (m + 1) p2_hi
    have hEqSwap : (zs.set 0 r_mid).set m (zs[0]'(by simp [zs]; omega)) = listSwap zs 0 m := by
      rw [listSwap_eq_set_set zs (by simp [zs]; omega) (by simp [zs]; omega)]
      have hZm : zs[m]'(by simp [zs]; omega) = r_mid := by
        simp [zs, List.getElem_set_ne (by omega : m + 1 ≠ m)]
      rw [hZm]
    change ((zs.set 0 r_mid).set m (zs[0]'(by simp [zs]; omega))).Perm xs
    rw [hEqSwap]
    exact (listSwap_perm zs 0 m).trans hPermMed
  cases leftmost with
  | true =>
    simp only [ite_true] at hAnd hCont ⊢
    rw [ite_false_branch (by simp [hAnd])]
    -- B15 -> B18
    prog_enter; prog_term; prog_term
    exact hCont _ hSwapPerm
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hAnd hCont ⊢
    rw [ite_true_branch (by simp [hAnd])]
    exact hCont _ hSwapPerm

/-- Block `B13`: three independent `sort3` triples `(m, 0, n-1)`, `(m-1, 1, n-2)`,
`(m+1, 2, n-3)` plus first `cswap(ys[m], med3)`, handing results to `B14`. -/
private theorem wpIntrosort_B13
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last lmVal one ab0 depthState : BitVec 64} {xs : List (BitVec 64)}
    {leftmost : Bool} {m e : Nat}
    (hLen : 129 ≤ xs.length)
    (hm_eq : m = xs.length / 2) (he_eq : e = xs.length - 1)
    (hLast : last = first + BitVec.ofNat 64 (8 * xs.length))
    (hVa : first.toNat + 8 * xs.length ≤ 2 ^ 48)
    (hLm : lmVal.getLsbD 0 = leftmost)
    (hCont : ∀ zs : List (BitVec 64), zs.Perm xs →
      (ptsTo first .full (u64ListBytes zs) ∗ F) ⊢
        wpIntrosortBlk ext onExit d ab post (if leftmost then 18 else 17)
          [.int .w64 first, .int .w64 last, .int .w64 lmVal,
           .int .w64 one, .int .w64 ab0, .int .w64 depthState]) :
    (ptsTo first .full (u64ListBytes xs) ∗ F) ⊢
      wpIntrosortBlk ext onExit d ab post 13
        [.int .w64 first, .int .w64 last, .int .w64 lmVal,
         .int .w64 one, .int .w64 ab0,
         .int .w64 (first + BitVec.ofNat 64 (8 * m)),
         .int .w64 depthState,
         .int .w64 (xs[e]'(by omega))] := by
  have hm_ge : 64 ≤ m := by omega
  have h0 : 0 < xs.length := by omega
  have h1 : 1 < xs.length := by omega
  have h2 : 2 < xs.length := by omega
  have hm_m1 : m - 1 < xs.length := by omega
  have hm0 : m < xs.length := by omega
  have hm_p1 : m + 1 < xs.length := by omega
  have he_m2 : e - 2 < xs.length := by omega
  have he_m1 : e - 1 < xs.length := by omega
  have he0 : e < xs.length := by omega
  have hLastM8 : last + 0xfffffffffffffff8#64 = first + BitVec.ofNat 64 (8 * e) := by
    rw [hLast, he_eq]; exact bv64_ptr_add_neg8 first (by omega)
  have hLastM16 : last + 0xfffffffffffffff0#64 = first + BitVec.ofNat 64 (8 * (e - 1)) := by
    rw [hLast, show e - 1 = xs.length - 2 by omega]; exact bv64_ptr_add_neg16 first (by omega)
  have hLastM24 : last + 0xffffffffffffffe8#64 = first + BitVec.ofNat 64 (8 * (e - 2)) := by
    rw [hLast, show e - 2 = xs.length - 3 by omega]; exact bv64_ptr_add_neg24 first (by omega)
  have hMidM8 : first + BitVec.ofNat 64 (8 * m) + 0xfffffffffffffff8#64 =
      first + BitVec.ofNat 64 (8 * (m - 1)) := bv64_ptr_add_neg8 first (by omega)
  have hMidP8 : first + BitVec.ofNat 64 (8 * m) + 8#64 =
      first + BitVec.ofNat 64 (8 * (m + 1)) := bv64_ptr_add_eight_p first m
  have hFirstP8 : first + 8#64 = first + BitVec.ofNat 64 (8 * 1) := rfl
  have hFirstP16 : first + 16#64 = first + BitVec.ofNat 64 (8 * 2) := rfl
  have hMidM8P8 : first + BitVec.ofNat 64 (8 * m) + 0xfffffffffffffff8#64 + 8#64 =
      first + BitVec.ofNat 64 (8 * m) := by bv_omega
  prog_enter
  -- === Triple 1: sort3 on (m, 0, e), with hoisted load of m - 1 ===
  refine wpOps_load_u64 (i := m) (by simp [envGet, Val.as64]) hm0 ?_
  prog_pure_n 20
  simp only [bv64_cswap_min', bv64_cswap_max, cswap2_comm_fst (xs[m]'hm0) (xs[e]'he0)]
  generalize hp1_1 : cswap2 u64Lt (xs[m]'hm0) (xs[e]'he0) = t1_1; rcases t1_1 with ⟨a1, c1⟩
  refine wpOps_store_u64 (i := e) (v := c1)
    (by simp [envGet, Val.as64, hLastM8]) (by simp [envGet]) he0 (by omega) ?_
  refine wpOps_store_u64 (i := m) (v := a1)
    (by simp [envGet, Val.as64]) (by simp [envGet])
    (by simp; omega) (by simp; omega) ?_
  prog_pure_n 4
  refine wpOps_load_u64 (i := e) (by simp [envGet, Val.as64, hLastM8]) (by simp; omega) ?_
  refine wpOps_load_u64 (i := 0) (by simp [envGet, Val.as64]) (by simp; omega) ?_
  simp only [List.getElem_set_ne (by omega : m ≠ e), List.getElem_set_self,
    List.getElem_set_ne (by omega : m ≠ 0), List.getElem_set_ne (by omega : e ≠ 0)]
  prog_pure_n 20
  simp only [bv64_cswap_min', bv64_cswap_max, cswap2_comm_snd (xs[0]'h0) c1]
  generalize hp1_2 : cswap2 u64Lt (xs[0]'h0) c1 = t1_2; rcases t1_2 with ⟨b1, c2⟩
  refine wpOps_store_u64 (i := e) (v := c2)
    (by simp [envGet, Val.as64, hLastM8]) (by simp [envGet])
    (by simp; omega) (by simp; omega) ?_
  refine wpOps_load_u64 (i := m) (by simp [envGet, Val.as64]) (by simp; omega) ?_
  refine wpOps_load_u64 (i := 0) (by simp [envGet, Val.as64]) (by simp; omega) ?_
  simp only [List.getElem_set_ne (by omega : e ≠ m), List.getElem_set_self,
    List.getElem_set_ne (by omega : e ≠ 0), List.getElem_set_ne (by omega : m ≠ 0)]
  have ha1_le : a1 ≤ c1 := cswap2_fst_le_snd_p hp1_1
  have hb1_eq : (cswap2 u64Lt (xs[0]'h0) c1).1 = b1 := by rw [hp1_2]
  prog_pure_n 10
  simp only [min_peephole_p hb1_eq ha1_le, cswap2_comm_fst a1 b1]
  refine wpOps_store_u64 (i := 0) (v := (cswap2 u64Lt a1 b1).1)
    (by simp [envGet, Val.as64]) (by simp [envGet])
    (by simp; omega) (by simp; omega) ?_
  -- Hoisted load of m - 1 before reload of m & store of b2 at m
  prog_pure_n 4
  refine wpOps_load_u64 (i := m - 1) (by simp [envGet, Val.as64, hMidM8]) (by simp; omega) ?_
  prog_pure_n 4
  refine wpOps_load_u64 (i := m) (by simp [envGet, Val.as64, hMidM8P8]) (by simp; omega) ?_
  simp only [List.getElem_set_ne (by omega : 0 ≠ m), List.getElem_set_ne (by omega : e ≠ m),
    List.getElem_set_self, List.getElem_set_ne (by omega : 0 ≠ m - 1),
    List.getElem_set_ne (by omega : e ≠ m - 1), List.getElem_set_ne (by omega : m ≠ m - 1)]
  prog_pure_n 10
  simp only [bv64_cswap_max]
  refine wpOps_store_u64 (i := m) (v := (cswap2 u64Lt a1 b1).2)
    (by simp [envGet, Val.as64]) (by simp [envGet])
    (by simp; omega) (by simp; omega) ?_
  generalize hp1_3 : cswap2 u64Lt a1 b1 = t1_3; rcases t1_3 with ⟨a2, b2⟩
  have hPerm1 : (((((xs.set e c1).set m a1).set e c2).set 0 a2).set m b2).Perm xs := by
    rw [set5_eq_set3 (by omega) (by omega) (by omega)]
    have hp1_2' : cswap2 u64Lt c1 (xs[0]'h0) = (b1, c2) := by
      rw [Prod.ext_iff, cswap2_comm_fst (xs[0]'h0) c1, cswap2_comm_snd (xs[0]'h0) c1]
      exact ⟨congrArg Prod.fst hp1_2, congrArg Prod.snd hp1_2⟩
    have h3 : [b2, a2, c2].Perm [xs[m]'hm0, xs[0]'h0, xs[e]'he0] := by
      have h03 := sort3_outputs_perm (xs[m]'hm0) (xs[e]'he0) (xs[0]'h0) a1 c1 b1 c2 a2 b2
        hp1_1 hp1_2' hp1_3
      rw [List.perm_iff_count] at h03 ⊢
      intro x; have hx := h03 x; simp only [List.count_cons, List.count_nil] at hx ⊢; omega
    exact set3_perm_of_perm3 hm0 h0 he0 (by omega) (by omega) (by omega) h3
  have hLen1 : (((((xs.set e c1).set m a1).set e c2).set 0 a2).set m b2).length = xs.length := by
    simp
  have hYs1_mm1 : (((((xs.set e c1).set m a1).set e c2).set 0 a2).set m b2)[m - 1]'(by rw [hLen1]; exact hm_m1) =
      xs[m - 1]'hm_m1 := by
    simp [List.getElem_set_ne (by omega : m ≠ m - 1), List.getElem_set_ne (by omega : 0 ≠ m - 1),
      List.getElem_set_ne (by omega : e ≠ m - 1)]
  generalize hys1_eq : (((((xs.set e c1).set m a1).set e c2).set 0 a2).set m b2) = ys1
    at hPerm1 hLen1 hYs1_mm1 ⊢
  -- === Triple 2: sort3 on (m - 1, 1, e - 1) ===
  prog_pure_n 4
  refine wpOps_load_u64 (i := e - 1) (by simp [envGet, Val.as64, hLastM16]) (by rw [hLen1]; exact he_m1) ?_
  rw [← hYs1_mm1]
  prog_pure_n 20
  simp only [bv64_cswap_min', bv64_cswap_max,
    cswap2_comm_fst (ys1[m - 1]'(by rw [hLen1]; exact hm_m1)) (ys1[e - 1]'(by rw [hLen1]; exact he_m1))]
  generalize hp2_1 : cswap2 u64Lt (ys1[m - 1]'(by rw [hLen1]; exact hm_m1))
    (ys1[e - 1]'(by rw [hLen1]; exact he_m1)) = t2_1; rcases t2_1 with ⟨a1, c1⟩
  refine wpOps_store_u64 (i := e - 1) (v := c1)
    (by simp [envGet, Val.as64, hLastM16]) (by simp [envGet])
    (by rw [hLen1]; exact he_m1) (by rw [hLen1]; omega) ?_
  prog_pure_n 4
  refine wpOps_store_u64 (i := m - 1) (v := a1)
    (by simp [envGet, Val.as64, hMidM8]) (by simp [envGet])
    (by simp [hLen1]; exact hm_m1) (by simp [hLen1]; omega) ?_
  prog_pure_n 4
  refine wpOps_load_u64 (i := e - 1) (by simp [envGet, Val.as64, hLastM16]) (by simp [hLen1]; exact he_m1) ?_
  prog_pure_n 4
  refine wpOps_load_u64 (i := 1) (by simp [envGet, Val.as64, hFirstP8]) (by simp [hLen1]; exact h1) ?_
  simp only [List.getElem_set_ne (by omega : m - 1 ≠ e - 1), List.getElem_set_self,
    List.getElem_set_ne (by omega : m - 1 ≠ 1), List.getElem_set_ne (by omega : e - 1 ≠ 1)]
  prog_pure_n 20
  simp only [bv64_cswap_min', bv64_cswap_max, cswap2_comm_snd (ys1[1]'(by rw [hLen1]; exact h1)) c1]
  generalize hp2_2 : cswap2 u64Lt (ys1[1]'(by rw [hLen1]; exact h1)) c1 = t2_2; rcases t2_2 with ⟨b1, c2⟩
  refine wpOps_store_u64 (i := e - 1) (v := c2)
    (by simp [envGet, Val.as64, hLastM16]) (by simp [envGet])
    (by simp [hLen1]; exact he_m1) (by simp [hLen1]; omega) ?_
  prog_pure_n 4
  refine wpOps_load_u64 (i := m - 1) (by simp [envGet, Val.as64, hMidM8]) (by simp [hLen1]; exact hm_m1) ?_
  prog_pure_n 4
  refine wpOps_load_u64 (i := 1) (by simp [envGet, Val.as64, hFirstP8]) (by simp [hLen1]; exact h1) ?_
  simp only [List.getElem_set_ne (by omega : e - 1 ≠ m - 1), List.getElem_set_self,
    List.getElem_set_ne (by omega : e - 1 ≠ 1), List.getElem_set_ne (by omega : m - 1 ≠ 1)]
  have ha1_le : a1 ≤ c1 := cswap2_fst_le_snd_p hp2_1
  have hb1_eq : (cswap2 u64Lt (ys1[1]'(by rw [hLen1]; exact h1)) c1).1 = b1 := by rw [hp2_2]
  prog_pure_n 10
  simp only [min_peephole_p hb1_eq ha1_le, cswap2_comm_fst a1 b1]
  refine wpOps_store_u64 (i := 1) (v := (cswap2 u64Lt a1 b1).1)
    (by simp [envGet, Val.as64, hFirstP8]) (by simp [envGet])
    (by simp [hLen1]; exact h1) (by simp [hLen1]; omega) ?_
  prog_pure_n 4
  refine wpOps_load_u64 (i := m - 1) (by simp [envGet, Val.as64, hMidM8]) (by simp [hLen1]; exact hm_m1) ?_
  simp only [List.getElem_set_ne (by omega : 1 ≠ m - 1),
    List.getElem_set_ne (by omega : e - 1 ≠ m - 1), List.getElem_set_self]
  prog_pure_n 10
  simp only [bv64_cswap_max]
  refine wpOps_store_u64 (i := m - 1) (v := (cswap2 u64Lt a1 b1).2)
    (by simp [envGet, Val.as64, hMidM8]) (by simp [envGet])
    (by simp [hLen1]; exact hm_m1) (by simp [hLen1]; omega) ?_
  generalize hp2_3 : cswap2 u64Lt a1 b1 = t2_3; rcases t2_3 with ⟨a2, b2⟩
  have hPerm2 : (((((ys1.set (e - 1) c1).set (m - 1) a1).set (e - 1) c2).set 1 a2).set (m - 1) b2).Perm xs := by
    rw [set5_eq_set3 (by omega) (by omega) (by omega)]
    have hp2_2' : cswap2 u64Lt c1 (ys1[1]'(by rw [hLen1]; exact h1)) = (b1, c2) := by
      rw [Prod.ext_iff, cswap2_comm_fst (ys1[1]'(by rw [hLen1]; exact h1)) c1,
        cswap2_comm_snd (ys1[1]'(by rw [hLen1]; exact h1)) c1]
      exact ⟨congrArg Prod.fst hp2_2, congrArg Prod.snd hp2_2⟩
    have h3 : [b2, a2, c2].Perm
        [ys1[m - 1]'(by rw [hLen1]; exact hm_m1),
         ys1[1]'(by rw [hLen1]; exact h1),
         ys1[e - 1]'(by rw [hLen1]; exact he_m1)] := by
      have h03 := sort3_outputs_perm (ys1[m - 1]'(by rw [hLen1]; exact hm_m1))
        (ys1[e - 1]'(by rw [hLen1]; exact he_m1)) (ys1[1]'(by rw [hLen1]; exact h1))
        a1 c1 b1 c2 a2 b2 hp2_1 hp2_2' hp2_3
      rw [List.perm_iff_count] at h03 ⊢
      intro x; have hx := h03 x; simp only [List.count_cons, List.count_nil] at hx ⊢; omega
    exact (set3_perm_of_perm3 (by rw [hLen1]; exact hm_m1) (by rw [hLen1]; exact h1)
      (by rw [hLen1]; exact he_m1) (by omega) (by omega) (by omega) h3).trans hPerm1
  have hLen2 : (((((ys1.set (e - 1) c1).set (m - 1) a1).set (e - 1) c2).set 1 a2).set (m - 1) b2).length =
      xs.length := by simp [hLen1]
  generalize hys2_eq : (((((ys1.set (e - 1) c1).set (m - 1) a1).set (e - 1) c2).set 1 a2).set (m - 1) b2) = ys2
    at hPerm2 hLen2 ⊢
  -- === Triple 3: sort3 on (m + 1, 2, e - 2), keeping med3 in register, then cswap(ys[m], med3) ===
  prog_pure_n 4
  refine wpOps_load_u64 (i := m + 1) (by simp [envGet, Val.as64, hMidP8]) (by rw [hLen2]; exact hm_p1) ?_
  prog_pure_n 4
  refine wpOps_load_u64 (i := e - 2) (by simp [envGet, Val.as64, hLastM24]) (by rw [hLen2]; exact he_m2) ?_
  prog_pure_n 20
  simp only [bv64_cswap_min', bv64_cswap_max,
    cswap2_comm_fst (ys2[m + 1]'(by rw [hLen2]; exact hm_p1)) (ys2[e - 2]'(by rw [hLen2]; exact he_m2))]
  generalize hp3_1 : cswap2 u64Lt (ys2[m + 1]'(by rw [hLen2]; exact hm_p1))
    (ys2[e - 2]'(by rw [hLen2]; exact he_m2)) = t3_1; rcases t3_1 with ⟨a1, c1⟩
  refine wpOps_store_u64 (i := e - 2) (v := c1)
    (by simp [envGet, Val.as64, hLastM24]) (by simp [envGet])
    (by rw [hLen2]; exact he_m2) (by rw [hLen2]; omega) ?_
  prog_pure_n 4
  refine wpOps_store_u64 (i := m + 1) (v := a1)
    (by simp [envGet, Val.as64, hMidP8]) (by simp [envGet])
    (by simp [hLen2]; exact hm_p1) (by simp [hLen2]; omega) ?_
  prog_pure_n 4
  refine wpOps_load_u64 (i := e - 2) (by simp [envGet, Val.as64, hLastM24]) (by simp [hLen2]; exact he_m2) ?_
  prog_pure_n 4
  refine wpOps_load_u64 (i := 2) (by simp [envGet, Val.as64, hFirstP16]) (by simp [hLen2]; exact h2) ?_
  simp only [List.getElem_set_ne (by omega : m + 1 ≠ e - 2), List.getElem_set_self,
    List.getElem_set_ne (by omega : m + 1 ≠ 2), List.getElem_set_ne (by omega : e - 2 ≠ 2)]
  prog_pure_n 20
  simp only [bv64_cswap_min', bv64_cswap_max, cswap2_comm_snd (ys2[2]'(by rw [hLen2]; exact h2)) c1]
  generalize hp3_2 : cswap2 u64Lt (ys2[2]'(by rw [hLen2]; exact h2)) c1 = t3_2; rcases t3_2 with ⟨b1, c2⟩
  refine wpOps_store_u64 (i := e - 2) (v := c2)
    (by simp [envGet, Val.as64, hLastM24]) (by simp [envGet])
    (by simp [hLen2]; exact he_m2) (by simp [hLen2]; omega) ?_
  prog_pure_n 4
  refine wpOps_load_u64 (i := m + 1) (by simp [envGet, Val.as64, hMidP8]) (by simp [hLen2]; exact hm_p1) ?_
  prog_pure_n 4
  refine wpOps_load_u64 (i := 2) (by simp [envGet, Val.as64, hFirstP16]) (by simp [hLen2]; exact h2) ?_
  simp only [List.getElem_set_ne (by omega : e - 2 ≠ m + 1), List.getElem_set_self,
    List.getElem_set_ne (by omega : e - 2 ≠ 2), List.getElem_set_ne (by omega : m + 1 ≠ 2)]
  have ha1_le : a1 ≤ c1 := cswap2_fst_le_snd_p hp3_1
  have hb1_eq : (cswap2 u64Lt (ys2[2]'(by rw [hLen2]; exact h2)) c1).1 = b1 := by rw [hp3_2]
  prog_pure_n 10
  simp only [min_peephole_p hb1_eq ha1_le, cswap2_comm_fst a1 b1]
  refine wpOps_store_u64 (i := 2) (v := (cswap2 u64Lt a1 b1).1)
    (by simp [envGet, Val.as64, hFirstP16]) (by simp [envGet])
    (by simp [hLen2]; exact h2) (by simp [hLen2]; omega) ?_
  refine wpOps_load_u64 (i := m) (by simp [envGet, Val.as64]) (by simp [hLen2]; exact hm0) ?_
  prog_pure_n 4
  refine wpOps_load_u64 (i := m + 1) (by simp [envGet, Val.as64, hMidP8]) (by simp [hLen2]; exact hm_p1) ?_
  simp only [List.getElem_set_ne (by omega : 2 ≠ m + 1),
    List.getElem_set_ne (by omega : e - 2 ≠ m + 1), List.getElem_set_self]
  prog_pure_n 4
  simp only [bv64_cswap_max]
  refine wpOps_load_u64 (i := m - 1) (by simp [envGet, Val.as64, hMidM8]) (by simp [hLen2]; exact hm_m1) ?_
  generalize hp3_3 : cswap2 u64Lt a1 b1 = t3_3; rcases t3_3 with ⟨a2, b2⟩
  prog_pure_n 20
  simp only [bv64_cswap_max, bv64_cswap_min]
  prog_term; prog_term
  have hPermLog : (((((ys2.set (e - 2) c1).set (m + 1) a1).set (e - 2) c2).set 2 a2).set (m + 1) b2).Perm xs := by
    rw [set5_eq_set3 (by omega) (by omega) (by omega)]
    have hp3_2' : cswap2 u64Lt c1 (ys2[2]'(by rw [hLen2]; exact h2)) = (b1, c2) := by
      rw [Prod.ext_iff, cswap2_comm_fst (ys2[2]'(by rw [hLen2]; exact h2)) c1,
        cswap2_comm_snd (ys2[2]'(by rw [hLen2]; exact h2)) c1]
      exact ⟨congrArg Prod.fst hp3_2, congrArg Prod.snd hp3_2⟩
    have h3 : [b2, a2, c2].Perm
        [ys2[m + 1]'(by rw [hLen2]; exact hm_p1),
         ys2[2]'(by rw [hLen2]; exact h2),
         ys2[e - 2]'(by rw [hLen2]; exact he_m2)] := by
      have h03 := sort3_outputs_perm (ys2[m + 1]'(by rw [hLen2]; exact hm_p1))
        (ys2[e - 2]'(by rw [hLen2]; exact he_m2)) (ys2[2]'(by rw [hLen2]; exact h2))
        a1 c1 b1 c2 a2 b2 hp3_1 hp3_2' hp3_3
      rw [List.perm_iff_count] at h03 ⊢
      intro x; have hx := h03 x; simp only [List.count_cons, List.count_nil] at hx ⊢; omega
    exact (set3_perm_of_perm3 (by rw [hLen2]; exact hm_p1) (by rw [hLen2]; exact h2)
      (by rw [hLen2]; exact he_m2) (by omega) (by omega) (by omega) h3).trans hPerm2
  let ys3 := (((ys2.set (e - 2) c1).set (m + 1) a1).set (e - 2) c2).set 2 a2
  have hLen3 : ys3.length = xs.length := by simp [ys3, hLen2]
  have hPermLog' : (ys3.set (m + 1) b2).Perm xs := hPermLog
  change (ptsTo first .full (u64ListBytes ys3) ∗ F) ⊢ _
  generalize hp4 : cswap2 u64Lt (ys3[m]'(by rw [hLen3]; exact hm0)) b2 = p4
  rcases p4 with ⟨p1_lo, p1_hi⟩
  exact wpIntrosort_B14 hLen hLen3 hm_eq hVa hLm hp4 hPermLog' hCont

/-! ## 4. Dispatch Entry `B12` -/

/-- Block `B12`: selects median-of-3 (`B16`, `24 ≤ len < 129`) or Tukey's ninther
(`B13 → B14 → (B15 → B18 | B17)`, `129 ≤ len`), preserving `ys.Perm xs` and dispatching on
`leftmost` to `B18` (`true`) or `B17` (`false`). -/
theorem wpIntrosort_B12_pivot
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {F : SepProp}
    {first last lmVal one ab0 depthState : BitVec 64} {xs : List (BitVec 64)}
    {leftmost : Bool}
    (hLen : 24 ≤ xs.length)
    (hLast : last = first + BitVec.ofNat 64 (8 * xs.length))
    (hLm : lmVal.getLsbD 0 = leftmost)
    (hCont : ∀ ys : List (BitVec 64), ys.Perm xs →
      (ptsTo first .full (u64ListBytes ys) ∗ F) ⊢
        wpIntrosortBlk ext onExit d ab post (if leftmost then 18 else 17)
          [.int .w64 first, .int .w64 last, .int .w64 lmVal,
           .int .w64 one, .int .w64 ab0, .int .w64 depthState]) :
    (ptsTo first .full (u64ListBytes xs) ∗ F) ⊢
      wpIntrosortBlk ext onExit d ab post 12
        [.int .w64 first, .int .w64 last, .int .w64 lmVal,
         .int .w64 one, .int .w64 ab0,
         .int .w64 (BitVec.ofNat 64 xs.length),
         .int .w64 depthState] := by
  have hNeNil : xs ≠ [] := by intro h; simp [h] at hLen
  refine Entails.trans
    (sepConj_mono_left _ (ptsTo_u64List_va_bound_full first .full xs hNeNil)) ?_
  refine Entails.trans
    (Q := ⌜first.toNat + 8 * xs.length ≤ 2 ^ 48⌝ ∗ (ptsTo first .full (u64ListBytes xs) ∗ F))
    (by sep_perm) (pure_sepConj_elim_left fun hVa => ?_)
  have hLastM8 : last + 0xfffffffffffffff8#64 = first + BitVec.ofNat 64 (8 * (xs.length - 1)) := by
    rw [hLast]; exact bv64_ptr_add_neg8 first (by omega)
  prog_enter
  prog_pure_n 6
  refine wpOps_load_u64 (i := xs.length - 1)
    (by simp [envGet, Val.as64, hLastM8]) (by omega) ?_
  prog_pure_n 10
  prog_term; prog_term
  have hMid : first + ((BitVec.ofNat 64 xs.length >>> 1) <<< 3) =
      first + BitVec.ofNat 64 (8 * (xs.length / 2)) := by
    rw [bv64_lshr1_shl3_eq_eight_mul_div2 (by omega)]
  by_cases hSmall : xs.length < 129
  · have hUlt : (BitVec.ofNat 64 xs.length).ult 0x81#64 = true := by
      simp only [BitVec.ult, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show xs.length < 2 ^ 64 by omega), decide_eq_true_eq]
      omega
    rw [ite_true_branch hUlt, hMid]
    exact wpIntrosort_B16 hLen rfl rfl hLast hVa hLm hCont
  · have hGe : 129 ≤ xs.length := by omega
    have hUlt : (BitVec.ofNat 64 xs.length).ult 0x81#64 = false := by
      simp only [BitVec.ult, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show xs.length < 2 ^ 64 by omega), decide_eq_false_iff_not]
      omega
    rw [ite_false_branch hUlt, hMid]
    exact wpIntrosort_B13 hGe rfl rfl hLast hVa hLm hCont

end VerifiedLibraries.Libcxx.SortU64

end
