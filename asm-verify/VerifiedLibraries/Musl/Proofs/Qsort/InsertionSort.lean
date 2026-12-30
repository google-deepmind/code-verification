/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Qsort.Swap
import ProofLib.Arm64.V5

/-!
# Musl `qsort` Insertion Sort Regions (`VerifiedLibraries.Musl.Proofs.Qsort.InsertionSort`)

ProofLib V5 (`MidProg` Tier 0, `QsortWpBlk`) continuation-passing correctness proofs for the
two small-slice insertion-sort regions of `qsortBodyFn`:
1. Guarded insertion sort (`BLK 3..13 → BLK 203`): `qsort_insertionSort_guarded_wp`.
2. Unguarded insertion sort (`BLK 198..200`, `BLK 206..212 → BLK 203`):
   `qsort_insertionSort_unguarded_wp`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open AtomSep AsmCore.Process ProofLib.V4 ProofLib.V4.Tactics ProofLib.Core.V5 ProofLib.Arm64.V4
open VerifiedLibraries.Musl.Pure

set_option maxRecDepth 2048

/-! ## Pure & BitVec Helpers -/

private theorem siftLeftInv_of_sortedRange {α : Type} {E : QsortElem α} {cur : List α}
    {a i : Nat} (hs : SortedRange E cur a i) :
    SiftLeftInv E cur a i (i + 1) :=
  ⟨hs, sortedRange_le_one E cur i (i + 1) (by omega),
   fun _ _ _ _ _ _ _ _ => by omega⟩

private theorem slicePerm_sentinel_lt_false {α : Type} {E : QsortElem α}
    {cur0 cur : List α} {a b : Nat}
    (hsp : SlicePerm cur0 cur a b)
    (haPos : 1 ≤ a) (hab : a < b) (hb : b ≤ cur0.length)
    (hGuard : ∀ k (hk : k < cur0.length), a ≤ k → k < b →
      E.le (cur0[a - 1]'(by omega)) (cur0[k]'hk))
    (ha_lt : a < cur.length) (ham1_lt : a - 1 < cur.length) :
    E.lt (cur[a]'ha_lt) (cur[a - 1]'ham1_lt) = false := by
  rcases hsp with ⟨_, hout, hin⟩
  have hcur_am1 : cur[a - 1]'ham1_lt = cur0[a - 1]'(by omega) :=
    hout (a - 1) ham1_lt (by omega) (Or.inl (by omega))
  obtain ⟨m, hm, ham, hmb, hcur_a⟩ := hin a ha_lt (by omega) hab
  rw [hcur_a, hcur_am1]
  exact hGuard m hm ham hmb

private theorem bv64_and_sign32_eq_zero (ret : BitVec 64) :
    ((ret &&& 0x80000000#64) == 0#64) = !(BitVec.truncate 32 ret).slt 0#32 := by
  have h1 : (BitVec.truncate 32 ret).slt 0#32 = ret[31] := by
    rw [← bit31_eq_slt_zero]
    simp [BitVec.getLsbD_eq_getElem]
  rw [h1]
  cases h : ret[31]
  · simp only [Bool.not_false, beq_iff_eq]
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_zero]
    by_cases h31 : i = 31
    · subst h31; simp [h]
    · have hmask : (0x80000000#64)[i] = false := by
        rw [BitVec.getElem_eq_testBit_toNat]
        have hnat : (0x80000000#64).toNat = 2 ^ 31 := by decide
        rw [hnat, Nat.testBit_two_pow]
        simp [Ne.symm h31]
      simp [hmask]
  · simp only [Bool.not_true, beq_eq_false_iff_ne]
    intro heq
    have hbit := congrArg (fun x : BitVec 64 => x[31]) heq
    simp at hbit
    exact absurd hbit (by simp [h])

private theorem bv64_and_sign32_ne_zero (ret : BitVec 64) :
    ((ret &&& 0x80000000#64) != 0#64) = (BitVec.truncate 32 ret).slt 0#32 := by
  simp [bne, bv64_and_sign32_eq_zero]

private theorem bv64_elem_ptr_sub_neg (esPtr : BitVec 64) (s j : Nat) (hj : 1 ≤ j) :
    esPtr + BitVec.ofNat 64 (s * j) + (0#64 - BitVec.ofNat 64 s) =
      esPtr + BitVec.ofNat 64 (s * (j - 1)) := by
  have hsub : esPtr + BitVec.ofNat 64 (s * j) + (0#64 - BitVec.ofNat 64 s) =
      (esPtr + BitVec.ofNat 64 (s * j)) - BitVec.ofNat 64 s := by bv_omega
  rw [hsub, bv64_elem_ptr_sub_step esPtr s j hj]

private theorem bv64_elem_sub_step_nat (s j : Nat) (hj : 1 ≤ j) :
    BitVec.ofNat 64 (s * j) - BitVec.ofNat 64 s = BitVec.ofNat 64 (s * (j - 1)) :=
  bv64_elem_sub_step s j hj

private theorem bv64_ofNat_add_one (n : Nat) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  change BitVec.ofNat 64 n + BitVec.ofNat 64 1 = BitVec.ofNat 64 (n + 1)
  rw [← BitVec.ofNat_add]

private theorem bv64_ofNat_sub_one (n : Nat) (hn : 1 ≤ n) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  have : BitVec.ofNat 64 (n - 1) + 1#64 = BitVec.ofNat 64 n := by
    rw [bv64_ofNat_add_one, Nat.sub_add_cancel hn]
  bv_omega

private theorem bv64_elem_ptr_add_one (esPtr : BitVec 64) (off : Nat) :
    esPtr + BitVec.ofNat 64 off + 1#64 = esPtr + BitVec.ofNat 64 (off + 1) := by
  rw [BitVec.add_assoc, bv64_ofNat_add_one]

private theorem bv64_base_add_k_add_off (esPtr : BitVec 64) (off k : Nat) :
    esPtr + BitVec.ofNat 64 k + BitVec.ofNat 64 off = esPtr + BitVec.ofNat 64 (off + k) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]

private theorem bv64_ofNat_eq_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x == BitVec.ofNat 64 y) = decide (x = y) := by
  by_cases h : x = y
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro heq
    have := congrArg BitVec.toNat heq
    simp [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
    exact h this

private theorem bv64_ofNat_ne_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x != BitVec.ofNat 64 y) = decide (x ≠ y) := by
  simp [bne, bv64_ofNat_eq_iff hx hy]

private theorem bv64_ofNat_ule {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x).ule (BitVec.ofNat 64 y) = decide (x ≤ y) := by
  simp [BitVec.ule, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

private theorem bv64_ofNat_ult {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x).ult (BitVec.ofNat 64 y) = decide (x < y) := by
  simp [BitVec.ult, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

private theorem bv64_ofNat_ne_zero {x : Nat} (hpos : 1 ≤ x) (hlt : x < 2 ^ 64) :
    (BitVec.ofNat 64 x == 0#64) = false := by
  change (BitVec.ofNat 64 x == BitVec.ofNat 64 0) = false
  rw [bv64_ofNat_eq_iff hlt (by omega)]
  simp; omega

private theorem qsort_wpOps_br {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {blkId tgt : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {argVars : List VarId} {env : List Val} {Pre : SepProp}
    (h : Pre ⊢ jump tgt (envGetList env argVars)) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit [] env
      (fun env' => wpTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext blkId jump
        post tailPost (.br tgt argVars) env') :=
  h

private theorem qsort_wpOps_condBr_true {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {blkId tBlk eBlk : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {cond : VarId} {tArgs eArgs : List VarId}
    {env : List Val} {Pre : SepProp}
    (hTrue : (envGet env cond).asBool = true)
    (h : Pre ⊢ jump tBlk (envGetList env tArgs)) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit [] env
      (fun env' => wpTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext blkId jump
        post tailPost (.condBr cond tBlk tArgs eBlk eArgs) env') :=
  wpOps_nil_erased (A := progArch arm64V4Arch .erased P ext cfg onExit)
    (wpTerm_condBr_true_erased (A := progArch arm64V4Arch .erased P ext cfg onExit) hTrue h)

private theorem qsort_wpOps_condBr_false {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {blkId tBlk eBlk : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {cond : VarId} {tArgs eArgs : List VarId}
    {env : List Val} {Pre : SepProp}
    (hFalse : (envGet env cond).asBool = false)
    (h : Pre ⊢ jump eBlk (envGetList env eArgs)) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit [] env
      (fun env' => wpTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext blkId jump
        post tailPost (.condBr cond tBlk tArgs eBlk eArgs) env') :=
  wpOps_nil_erased (A := progArch arm64V4Arch .erased P ext cfg onExit)
    (wpTerm_condBr_false_erased (A := progArch arm64V4Arch .erased P ext cfg onExit) hFalse h)

/-! ## Region 1A: Guarded Insertion Sort (`BLK 3..13 → BLK 203`) -/

private theorem guarded_swap_loop_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes F : SepProp} {rows cur : List α}
    {cfg : Arm64CallCfg} {post : List Val → SepProp}
    {a b i j : Nat}
    (hj_pos : 1 ≤ j) (hj_lt : j < cur.length)
    (hCont :
      (ptsTo esPtr .full (E.rowsBytes (listSwap cur (j - 1) j)) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 12
          [.int .w64 (BitVec.ofNat 64 i),
           .int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (BitVec.ofNat 64 a),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i)),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j)),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (j - 1))),
           .int .w64 (BitVec.ofNat 64 (j - 1)),
           .int .w64 esPtr,
           .int .w64 (BitVec.ofNat 64 b),
           .int .w64 cmpAddr]) :
    ∀ (rem k : Nat), k + rem = E.elemSize → 1 ≤ rem →
      (ptsTo esPtr .full (rowsBytesSwapPrefix E cur (j - 1) j k) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 11
          [.int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j + k)),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (j - 1) + k)),
           .int .w64 (BitVec.ofNat 64 rem),
           .int .w64 (BitVec.ofNat 64 i),
           .int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (BitVec.ofNat 64 a),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i)),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j)),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (j - 1))),
           .int .w64 (BitVec.ofNat 64 (j - 1)),
           .int .w64 esPtr,
           .int .w64 (BitVec.ofNat 64 b),
           .int .w64 cmpAddr] := by
  intro rem
  induction rem with
  | zero => intro _ _ h; omega
  | succ r ih =>
    intro k hk _
    have hk_lt : k < E.elemSize := by omega
    have hjm1_lt : j - 1 < cur.length := by omega
    have hoffJm1 : E.elemSize * (j - 1) + k < (rowsBytesSwapPrefix E cur (j - 1) j k).length := by
      rw [rowsBytesSwapPrefix_length]
      have : E.elemSize * (j - 1) + E.elemSize ≤ E.elemSize * cur.length := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    have hoffJ : E.elemSize * j + k < (rowsBytesSwapPrefix E cur (j - 1) j k).length := by
      rw [rowsBytesSwapPrefix_length]
      have : E.elemSize * j + E.elemSize ≤ E.elemSize * cur.length := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    prog_enter
    refine wpOps_load_rows_u8 (off := E.elemSize * (j - 1) + k)
      (hAddr := rfl) (hLt := hoffJm1) (hPre := Entails.refl _) ?_
    refine wpOps_load_rows_u8 (off := E.elemSize * j + k)
      (hAddr := rfl) (hLt := hoffJ) (hPre := Entails.refl _) ?_
    prog_pure_n 4
    refine wpOps_store_rows_u8 (off := E.elemSize * j + k)
      (b := (rowsBytesSwapPrefix E cur (j - 1) j k)[E.elemSize * (j - 1) + k]'hoffJm1)
      (hAddr := rfl) (hVal := val_encodeLE_w8 _) (hLt := hoffJ) (hPre := Entails.refl _) ?_
    prog_pure_n 2
    refine wpOps_store_rows_u8 (off := E.elemSize * (j - 1) + k)
      (b := (rowsBytesSwapPrefix E cur (j - 1) j k)[E.elemSize * j + k]'hoffJ)
      (hAddr := rfl) (hVal := val_encodeLE_w8 _)
      (hLt := by rw [List.length_set]; exact hoffJm1) (hPre := Entails.refl _) ?_
    rw [ptsTo_swap_byte_step_ji E esPtr cur hjm1_lt hj_lt hk_lt]
    prog_pure_n 1
    have hr_lt : r + 1 < 2 ^ 64 := by have := E.elemSize_lt; omega
    have hcond : (BitVec.ofNat 64 (r + 1) != 1#64) = decide (r + 1 ≠ 1) := by
      change (BitVec.ofNat 64 (r + 1) != BitVec.ofNat 64 1) = decide (r + 1 ≠ 1)
      exact bv64_ofNat_ne_iff hr_lt (by omega)
    cases r with
    | zero =>
      refine qsort_wpOps_condBr_false (by simp [envGet, Val.asBool]) ?_
      simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ]
      have hkp1 : k + 1 = E.elemSize := by omega
      rw [hkp1, rowsBytesSwapPrefix_full]
      exact hCont
    | succ r' =>
      refine qsort_wpOps_condBr_true (by simp [envGet, Val.asBool, hcond]) ?_
      simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ,
        bv64_elem_ptr_add_one, bv64_ofNat_sub_one (r' + 2) (by omega)]
      exact ih (k + 1) (by omega) (by omega)

private theorem guarded_sift_loop_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes F : SepProp} {rows cur0 : List α}
    {cfg : Arm64CallCfg} {post : List Val → SepProp}
    {a b i : Nat}
    (hb : b ≤ cur0.length) (hB64 : b + 1 < 2 ^ 64)
    (hi_lt : i < b)
    (hBnd : esPtr.toNat + E.elemSize * cur0.length ≤ 2 ^ 64)
    (hPerm0 : cur0.Perm rows)
    (hCont : ∀ cur', SlicePerm cur0 cur' a b → SortedRange E cur' a (i + 1) →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 6
          [.int .w64 (BitVec.ofNat 64 i),
           .int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (BitVec.ofNat 64 a),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i)),
           .int .w64 esPtr,
           .int .w64 (BitVec.ofNat 64 b),
           .int .w64 cmpAddr]) :
    ∀ (d j : Nat) (cur : List α),
      j - a = d → a < j → j ≤ i →
      SlicePerm cur0 cur a b →
      SiftLeftInv E cur a j (i + 1) →
      (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 9
          [.int .w64 (BitVec.ofNat 64 i),
           .int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (BitVec.ofNat 64 a),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i)),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j)),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (j - 1))),
           .int .w64 (BitVec.ofNat 64 j),
           .int .w64 esPtr,
           .int .w64 (BitVec.ofNat 64 b),
           .int .w64 cmpAddr] := by
  intro d
  induction d with
  | zero => intro j _ hd haj; omega
  | succ d' ih =>
    intro j cur hd haj hji hsp hsift
    have hLen : cur.length = cur0.length := hsp.1.length_eq
    have hPerm : cur.Perm rows := hsp.1.trans hPerm0
    have hj_lt : j < cur.length := by omega
    have hjm1_lt : j - 1 < cur.length := by omega
    have hBnd' : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64 := by rw [hLen]; exact hBnd
    prog_enter
    prog_pure_n 6
    refine wpOps_qsortCmp E (i := j) (j := j - 1)
      (hTgt := rfl)
      (hArgs := by
        simp [envGetList, envGet, bv64_mul_ofNat_comm, bv64_ofNat_sub_one j (by omega)])
      (hPerm := hPerm) (hi := hj_lt) (hj := hjm1_lt) (hbnd := hBnd')
      (hPre := Entails.refl _) ?_
    intro ret hret
    prog_pure_n 4
    cases hcmp : E.lt (cur[j]'hj_lt) (cur[j - 1]'hjm1_lt)
    · -- cur[j] >= cur[j-1]: stop sifting, jump to BLK 6
      refine qsort_wpOps_condBr_true
        (by simp [envGet, Val.asBool, bv64_and_sign32_eq_zero, hret, hcmp]) ?_
      simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ]
      have hle : E.le (cur[j - 1]'hjm1_lt) (cur[j]'hj_lt) := E.lt_false_imp_ge hcmp
      have hsorted : SortedRange E cur a (i + 1) :=
        hsift.finish (by omega) (by omega) (by omega) (Or.inr hle)
      exact hCont cur hsp hsorted
    · -- cur[j] < cur[j-1]: swap (j-1, j) in BLK 10 -> BLK 11 -> BLK 12
      refine qsort_wpOps_condBr_false
        (by simp [envGet, Val.asBool, bv64_and_sign32_eq_zero, hret, hcmp]) ?_
      simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ,
        bv64_ofNat_sub_one j (by omega)]
      prog_enter
      prog_pure_n 6
      refine qsort_wpOps_br ?_
      simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ]
      have hsp' : SlicePerm cur0 (listSwap cur (j - 1) j) a b :=
        hsp.trans (SlicePerm.of_listSwap (by omega) (by omega) (by omega) (by omega) (by omega))
      have hle : E.le (cur[j]'hj_lt) (cur[j - 1]'hjm1_lt) := E.lt_imp_le hcmp
      have hsift' : SiftLeftInv E (listSwap cur (j - 1) j) a (j - 1) (i + 1) :=
        hsift.step haj (by omega) (by omega) hle
      rw [← rowsBytesSwapPrefix_zero E cur (j - 1) j]
      have h0j : esPtr + BitVec.ofNat 64 (E.elemSize * j) =
          esPtr + BitVec.ofNat 64 (E.elemSize * j + 0) := by simp
      have h0jm1 : esPtr + BitVec.ofNat 64 (E.elemSize * (j - 1)) =
          esPtr + BitVec.ofNat 64 (E.elemSize * (j - 1) + 0) := by simp
      rw [h0j, h0jm1]
      refine guarded_swap_loop_wp E (F := cmpRes ∗ F) (by omega) hj_lt ?_ E.elemSize 0
        (by omega) E.elemSize_pos
      -- Now at BLK 12
      prog_enter
      prog_pure_n 5
      have ha64 : a < 2 ^ 64 := by omega
      have hjm164 : j - 1 < 2 ^ 64 := by omega
      by_cases hgt : a < j - 1
      · refine qsort_wpOps_condBr_true
          (by simp [envGet, Val.asBool, bv64_ofNat_ult ha64 hjm164, hgt]) ?_
        simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ]
        rw [bv64_elem_ptr_sub_neg esPtr E.elemSize j (by omega),
            bv64_elem_ptr_sub_neg esPtr E.elemSize (j - 1) (by omega)]
        exact ih (j - 1) (listSwap cur (j - 1) j) (by omega) hgt (by omega) hsp' hsift'
      · refine qsort_wpOps_condBr_false
          (by simp [envGet, Val.asBool, bv64_ofNat_ult ha64 hjm164, hgt]) ?_
        simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ]
        prog_enter
        refine qsort_wpOps_br ?_
        simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ]
        have hsorted : SortedRange E (listSwap cur (j - 1) j) a (i + 1) :=
          hsift'.finish (by omega) (by omega) (by simp; omega) (Or.inl (by omega))
        exact hCont (listSwap cur (j - 1) j) hsp' hsorted

private theorem guarded_outer_loop_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes F : SepProp} {rows cur0 : List α}
    {cfg : Arm64CallCfg} {post : List Val → SepProp}
    {a b : Nat}
    (hb : b ≤ cur0.length) (hB64 : b + 1 < 2 ^ 64)
    (hBnd : esPtr.toNat + E.elemSize * cur0.length ≤ 2 ^ 64)
    (hPerm0 : cur0.Perm rows)
    (hCont : ∀ (cur' : List α) (S : SepProp),
      SlicePerm cur0 cur' a b → SortedRange E cur' a b →
      (S ⊢ |==> ptsToUninit (sp1 + 0xd8#64) 8) →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗ S ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 203
          [.int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 esPtr, .int .w64 cmpAddr]) :
    ∀ (d i : Nat) (cur : List α),
      b - i = d → a + 1 ≤ i → i < b →
      SlicePerm cur0 cur a b →
      SortedRange E cur a i →
      (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
        ptsToU64 (sp1 + 0xd8#64) .full (esPtr + BitVec.ofNat 64 (E.elemSize * (i - 1))) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 7
          [.int .w64 (BitVec.ofNat 64 i),
           .int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i)),
           .int .w64 (BitVec.ofNat 64 a),
           .int .w64 esPtr,
           .int .w64 (BitVec.ofNat 64 b),
           .int .w64 cmpAddr] := by
  intro d
  induction d with
  | zero => intro i _ hd _ hib; omega
  | succ d' ih =>
    intro i cur hd hai hib hsp hsorted
    -- BLK 7
    prog_enter
    prog_pure_n 3
    refine qsort_wpOps_condBr_false
      (by simp [envGet, Val.asBool, bv64_ofNat_ule (by omega : i < 2 ^ 64) (by omega : a < 2 ^ 64)]; omega) ?_
    simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ]
    -- BLK 8: loads pPrev from sp1 + 0xd8#64, jumps to BLK 9
    prog_enter
    prog_pure_n 1
    prog_load
    prog_pure_n 4
    refine qsort_wpOps_br ?_
    simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ]
    refine guarded_sift_loop_wp E hb hB64 hib hBnd hPerm0
      (F := ptsToU64 (sp1 + 0xd8#64) .full (esPtr + BitVec.ofNat 64 (E.elemSize * (i - 1))) ∗ F)
      ?_ (i - a) i cur rfl (by omega) (by omega) hsp (siftLeftInv_of_sortedRange hsorted)
    -- Now at BLK 6 with cur' sorted on [a, i + 1)
    intro cur' hsp' hsorted'
    prog_enter
    prog_pure_n 1
    prog_load
    prog_pure_n 8
    prog_store
    simp only [bv64_ofNat_add_one, bv64_elem_ptr_add_step]
    have hcond : (BitVec.ofNat 64 (i + 1) == BitVec.ofNat 64 b) = decide (i + 1 = b) :=
      bv64_ofNat_eq_iff (by omega) (by omega)
    by_cases hdone : i + 1 = b
    · refine qsort_wpOps_condBr_true (by simp [envGet, Val.asBool, hdone]) ?_
      simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ]
      rw [hdone] at hsorted'
      refine Entails.trans (by sep_perm)
        (hCont cur' (ptsToU64 (sp1 + 0xd8#64) .full
          (esPtr + BitVec.ofNat 64 (E.elemSize * (i - 1 + 1))))
          hsp' hsorted' (ptsToU64_bupd_uninit _ _))
    · refine qsort_wpOps_condBr_false (by simp [envGet, Val.asBool, hcond, hdone]) ?_
      simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ]
      have him1 : i - 1 + 1 = i := by omega
      rw [him1]
      refine Entails.trans (by sep_perm)
        (ih (i + 1) cur' (by omega) (by omega) (by omega) hsp' hsorted')

/-- Continuation-passing correctness theorem for guarded insertion sort (`BLK 3..13 → BLK 203`)
in `qsortBodyFn`. Preserves arbitrary frame `F` and uses only the single 8-byte scratch slot
`sp1 + 0xd8#64`, transferring to workstack-pop `BLK 203` with `cur'` satisfying
`SlicePerm cur cur' a b ∧ SortedRange E cur' a b`. -/
public theorem qsort_insertionSort_guarded_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes F : SepProp} {rows cur : List α}
    {cfg : Arm64CallCfg} {post : List Val → SepProp}
    {a b : Nat}
    (hPerm : cur.Perm rows)
    (hab : a ≤ b) (hb : b ≤ cur.length) (hB64 : b + 1 < 2 ^ 64)
    (hBnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (hCont : ∀ (cur' : List α) (S : SepProp),
      SlicePerm cur cur' a b → SortedRange E cur' a b →
      (S ⊢ |==> ptsToUninit (sp1 + 0xd8#64) 8) →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗ S ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 203
          [.int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 esPtr, .int .w64 cmpAddr]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗ ptsToUninit (sp1 + 0xd8#64) 8 ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 3
        [.int .w64 (BitVec.ofNat 64 E.elemSize),
         .int .w64 (BitVec.ofNat 64 a),
         .int .w64 esPtr,
         .int .w64 (BitVec.ofNat 64 b),
         .int .w64 cmpAddr] := by
  prog_enter
  prog_pure_n 3
  rw [bv64_ofNat_add_one]
  by_cases hsmall : b ≤ a + 1
  · refine qsort_wpOps_condBr_true
      (by simp [envGet, Val.asBool, bv64_ofNat_ule (by omega : b < 2 ^ 64) (by omega : a + 1 < 2 ^ 64), hsmall]) ?_
    simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ]
    exact hCont cur (ptsToUninit (sp1 + 0xd8#64) 8)
      (SlicePerm.refl cur a b) (sortedRange_le_one E cur a b hsmall) (bupd_intro _)
  · refine qsort_wpOps_condBr_false
      (by simp [envGet, Val.asBool, bv64_ofNat_ule (by omega : b < 2 ^ 64) (by omega : a + 1 < 2 ^ 64), hsmall]) ?_
    simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ]
    -- BLK 4: elemSize == 0 is false
    prog_enter
    prog_pure_n 2
    refine qsort_wpOps_condBr_false
      (by simp [envGet, Val.asBool, bv64_ofNat_ne_zero E.elemSize_pos E.elemSize_lt]) ?_
    simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ]
    -- BLK 5: stores esPtr + elemSize * a at sp1 + 0xd8#64, jumps to BLK 7
    prog_enter
    prog_pure_n 5
    prog_store
    refine qsort_wpOps_br ?_
    simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ,
      bv64_mul_ofNat]
    refine Entails.trans (by sep_perm)
      (guarded_outer_loop_wp E hb hB64 hBnd hPerm hCont (b - (a + 1)) (a + 1) cur
        rfl (by omega) (by omega) (SlicePerm.refl cur a b)
        (sortedRange_le_one E cur a (a + 1) (by omega)))

/-! ## Region 1B: Unguarded Insertion Sort (`BLK 198..200`, `BLK 206..212 → BLK 203`) -/

private theorem unguarded_swap_loop_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes F : SepProp} {rows cur : List α}
    {cfg : Arm64CallCfg} {post : List Val → SepProp}
    {b i jm1 : Nat}
    (hjm1_lt : jm1 + 1 < cur.length)
    (hCont :
      (ptsTo esPtr .full (E.rowsBytes (listSwap cur jm1 (jm1 + 1))) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 211
          [.int .w64 (BitVec.ofNat 64 (E.elemSize * (i - 1))),
           .int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (BitVec.ofNat 64 (E.elemSize * i)),
           .int .w64 (BitVec.ofNat 64 (E.elemSize * (jm1 + 1))),
           .int .w64 (BitVec.ofNat 64 jm1),
           .int .w64 (BitVec.ofNat 64 (E.elemSize * jm1)),
           .int .w64 (BitVec.ofNat 64 i),
           .int .w64 esPtr,
           .int .w64 (BitVec.ofNat 64 b),
           .int .w64 cmpAddr]) :
    ∀ (rem k : Nat), k + rem = E.elemSize → 1 ≤ rem →
      (ptsTo esPtr .full (rowsBytesSwapPrefix E cur jm1 (jm1 + 1) k) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 210
          [.int .w64 (esPtr + BitVec.ofNat 64 k),
           .int .w64 (BitVec.ofNat 64 rem),
           .int .w64 (BitVec.ofNat 64 (E.elemSize * (i - 1))),
           .int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (BitVec.ofNat 64 (E.elemSize * i)),
           .int .w64 (BitVec.ofNat 64 (E.elemSize * (jm1 + 1))),
           .int .w64 (BitVec.ofNat 64 jm1),
           .int .w64 (BitVec.ofNat 64 (E.elemSize * jm1)),
           .int .w64 (BitVec.ofNat 64 i),
           .int .w64 esPtr,
           .int .w64 (BitVec.ofNat 64 b),
           .int .w64 cmpAddr] := by
  intro rem
  induction rem with
  | zero => intro _ _ h; omega
  | succ r ih =>
    intro k hk _
    have hk_lt : k < E.elemSize := by omega
    have hjm1_lt0 : jm1 < cur.length := by omega
    have hoffJm1 : E.elemSize * jm1 + k < (rowsBytesSwapPrefix E cur jm1 (jm1 + 1) k).length := by
      rw [rowsBytesSwapPrefix_length]
      have : E.elemSize * jm1 + E.elemSize ≤ E.elemSize * cur.length := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    have hoffJ : E.elemSize * (jm1 + 1) + k < (rowsBytesSwapPrefix E cur jm1 (jm1 + 1) k).length := by
      rw [rowsBytesSwapPrefix_length]
      have : E.elemSize * (jm1 + 1) + E.elemSize ≤ E.elemSize * cur.length := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    prog_enter
    prog_pure_n 1
    refine wpOps_load_rows_u8 (off := E.elemSize * jm1 + k)
      (hAddr := by simp [envGet, Val.as64, bv64_base_add_k_add_off])
      (hLt := hoffJm1) (hPre := Entails.refl _) ?_
    prog_pure_n 1
    refine wpOps_load_rows_u8 (off := E.elemSize * (jm1 + 1) + k)
      (hAddr := by simp [envGet, Val.as64, bv64_base_add_k_add_off])
      (hLt := hoffJ) (hPre := Entails.refl _) ?_
    prog_pure_n 3
    refine wpOps_store_rows_u8 (off := E.elemSize * (jm1 + 1) + k)
      (b := (rowsBytesSwapPrefix E cur jm1 (jm1 + 1) k)[E.elemSize * jm1 + k]'hoffJm1)
      (hAddr := by simp [envGet, Val.as64, bv64_base_add_k_add_off])
      (hVal := val_encodeLE_w8 _) (hLt := hoffJ) (hPre := Entails.refl _) ?_
    prog_pure_n 1
    refine wpOps_store_rows_u8 (off := E.elemSize * jm1 + k)
      (b := (rowsBytesSwapPrefix E cur jm1 (jm1 + 1) k)[E.elemSize * (jm1 + 1) + k]'hoffJ)
      (hAddr := by simp [envGet, Val.as64, bv64_base_add_k_add_off])
      (hVal := val_encodeLE_w8 _) (hLt := by rw [List.length_set]; exact hoffJm1)
      (hPre := Entails.refl _) ?_
    rw [ptsTo_swap_byte_step_ji E esPtr cur hjm1_lt0 hjm1_lt hk_lt]
    prog_pure_n 3
    have hr_lt : r + 1 < 2 ^ 64 := by have := E.elemSize_lt; omega
    have hcond : (BitVec.ofNat 64 (r + 1) != 1#64) = decide (r + 1 ≠ 1) := by
      change (BitVec.ofNat 64 (r + 1) != BitVec.ofNat 64 1) = decide (r + 1 ≠ 1)
      exact bv64_ofNat_ne_iff hr_lt (by omega)
    cases r with
    | zero =>
      refine qsort_wpOps_condBr_false (by simp [envGet, Val.asBool]) ?_
      simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ]
      have hkp1 : k + 1 = E.elemSize := by omega
      rw [hkp1, rowsBytesSwapPrefix_full]
      exact hCont
    | succ r' =>
      refine qsort_wpOps_condBr_true (by simp [envGet, Val.asBool, hcond]) ?_
      simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ,
        bv64_elem_ptr_add_one, bv64_ofNat_sub_one (r' + 2) (by omega)]
      exact ih (k + 1) (by omega) (by omega)

private theorem unguarded_sift_loop_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes F : SepProp} {rows cur0 : List α}
    {cfg : Arm64CallCfg} {post : List Val → SepProp}
    {a b i : Nat}
    (haPos : 1 ≤ a) (hab : a < b) (hb : b ≤ cur0.length)
    (hi_lt : i < b)
    (hBnd : esPtr.toNat + E.elemSize * cur0.length ≤ 2 ^ 64)
    (hPerm0 : cur0.Perm rows)
    (hGuard : ∀ k (hk : k < cur0.length), a ≤ k → k < b →
      E.le (cur0[a - 1]'(by omega)) (cur0[k]'hk))
    (hCont : ∀ cur', SlicePerm cur0 cur' a b → SortedRange E cur' a (i + 1) →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 206
          [.int .w64 (BitVec.ofNat 64 (E.elemSize * (i - 1))),
           .int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (BitVec.ofNat 64 (E.elemSize * i)),
           .int .w64 (BitVec.ofNat 64 i),
           .int .w64 esPtr,
           .int .w64 (BitVec.ofNat 64 b),
           .int .w64 cmpAddr]) :
    ∀ (d jm1 : Nat) (cur : List α)
      (_hd : jm1 - a = d) (_hajm1 : a ≤ jm1) (hjm1i : jm1 < i)
      (hsp : SlicePerm cur0 cur a b)
      (_hsift : SiftLeftInv E cur a (jm1 + 1) (i + 1))
      (_hle : E.le (cur[jm1 + 1]'(by have := hsp.1.length_eq; omega))
                   (cur[jm1]'(by have := hsp.1.length_eq; omega))),
      (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 209
          [.int .w64 (BitVec.ofNat 64 (E.elemSize * (i - 1))),
           .int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (BitVec.ofNat 64 (E.elemSize * i)),
           .int .w64 (BitVec.ofNat 64 (E.elemSize * (jm1 + 1))),
           .int .w64 (BitVec.ofNat 64 jm1),
           .int .w64 (BitVec.ofNat 64 (E.elemSize * jm1)),
           .int .w64 (BitVec.ofNat 64 i),
           .int .w64 esPtr,
           .int .w64 (BitVec.ofNat 64 b),
           .int .w64 cmpAddr] := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro jm1 cur hd hajm1 hjm1i hsp hsift hle
    have hLen : cur.length = cur0.length := hsp.1.length_eq
    have hjm1_p1_lt : jm1 + 1 < cur.length := by omega
    -- BLK 209 -> BLK 210
    prog_enter
    prog_pure_n 4
    refine qsort_wpOps_br ?_
    simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ]
    rw [← rowsBytesSwapPrefix_zero E cur jm1 (jm1 + 1)]
    have hArgs210 : ∀ rest : List Val,
        (.int .w64 esPtr :: .int .w64 (BitVec.ofNat 64 E.elemSize) :: rest) =
        (.int .w64 (esPtr + BitVec.ofNat 64 0) :: .int .w64 (BitVec.ofNat 64 E.elemSize) :: rest) := by
      intro rest; simp
    rw [hArgs210]
    refine unguarded_swap_loop_wp E (F := cmpRes ∗ F) hjm1_p1_lt ?_ E.elemSize 0
      (by omega) E.elemSize_pos
    -- Now at BLK 211 with cur1 = listSwap cur jm1 (jm1 + 1)
    let cur1 := listSwap cur jm1 (jm1 + 1)
    have hsp1 : SlicePerm cur0 cur1 a b :=
      hsp.trans (SlicePerm.of_listSwap (by omega) (by omega) (by omega) (by omega) (by omega))
    have hLen1 : cur1.length = cur0.length := hsp1.1.length_eq
    have hPerm1 : cur1.Perm rows := hsp1.1.trans hPerm0
    have hBnd1 : esPtr.toNat + E.elemSize * cur1.length ≤ 2 ^ 64 := by rw [hLen1]; exact hBnd
    have hjm1_lt1 : jm1 < cur1.length := by omega
    have hjm2_lt1 : jm1 - 1 < cur1.length := by omega
    have hsift1 : SiftLeftInv E cur1 a jm1 (i + 1) := by
      have := hsift.step (by omega) (by omega) (by omega) hle
      simpa only [Nat.add_sub_cancel] using this
    prog_enter
    prog_pure_n 6
    refine wpOps_qsortCmp E (cur := cur1) (i := jm1) (j := jm1 - 1)
      (hTgt := rfl)
      (hArgs := by
        simp [envGetList, envGet, bv64_mul_ofNat_comm, bv64_ofNat_sub_one jm1 (by omega)])
      (hPerm := hPerm1) (hi := hjm1_lt1) (hj := hjm2_lt1) (hbnd := hBnd1)
      (hPre := Entails.refl _) ?_
    intro ret hret
    prog_pure_n 6
    cases hcmp : E.lt (cur1[jm1]'hjm1_lt1) (cur1[jm1 - 1]'hjm2_lt1)
    · -- cur1[jm1] >= cur1[jm1 - 1]: stop sifting -> BLK 212 -> BLK 206
      refine qsort_wpOps_condBr_false
        (by simp [envGet, Val.asBool, bv64_and_sign32_ne_zero, hret, hcmp]) ?_
      simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ]
      prog_enter
      refine qsort_wpOps_br ?_
      simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ]
      have hle1 : E.le (cur1[jm1 - 1]'hjm2_lt1) (cur1[jm1]'hjm1_lt1) := E.lt_false_imp_ge hcmp
      have hsorted : SortedRange E cur1 a (i + 1) :=
        hsift1.finish (by omega) (by omega) (by omega) (Or.inr hle1)
      exact hCont cur1 hsp1 hsorted
    · -- cur1[jm1] < cur1[jm1 - 1]: sentinel rules out jm1 = a, so continue at jm1 - 1
      have hgt : a < jm1 := by
        by_cases h : a < jm1
        · exact h
        · have heq : jm1 = a := by omega
          subst heq
          have hsent := slicePerm_sentinel_lt_false hsp1 haPos hab hb hGuard hjm1_lt1 hjm2_lt1
          rw [hsent] at hcmp
          cases hcmp
      refine qsort_wpOps_condBr_true
        (by simp [envGet, Val.asBool, bv64_and_sign32_ne_zero, hret, hcmp]) ?_
      simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ,
        bv64_ofNat_sub_one jm1 (by omega),
        bv64_elem_sub_step_nat E.elemSize (jm1 + 1) (by omega),
        bv64_elem_sub_step_nat E.elemSize jm1 (by omega),
        Nat.add_sub_cancel]
      have hle1 : E.le (cur1[jm1]'hjm1_lt1) (cur1[jm1 - 1]'hjm2_lt1) := E.lt_imp_le hcmp
      have hsub : jm1 - 1 + 1 = jm1 := by omega
      have hsift1' : SiftLeftInv E cur1 a (jm1 - 1 + 1) (i + 1) := by rw [hsub]; exact hsift1
      have hle1' : E.le (cur1[jm1 - 1 + 1]'(by omega)) (cur1[jm1 - 1]'hjm2_lt1) := by
        simpa only [hsub] using hle1
      have hRec := ih (jm1 - 1 - a) (by omega) (jm1 - 1) cur1 rfl (by omega) (by omega)
        hsp1 hsift1' hle1'
      simpa only [hsub] using hRec

private theorem unguarded_outer_loop_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes F : SepProp} {rows cur0 : List α}
    {cfg : Arm64CallCfg} {post : List Val → SepProp}
    {a b : Nat}
    (haPos : 1 ≤ a) (hab : a < b) (hb : b ≤ cur0.length) (hB64 : b + 1 < 2 ^ 64)
    (hBnd : esPtr.toNat + E.elemSize * cur0.length ≤ 2 ^ 64)
    (hPerm0 : cur0.Perm rows)
    (hGuard : ∀ k (hk : k < cur0.length), a ≤ k → k < b →
      E.le (cur0[a - 1]'(by omega)) (cur0[k]'hk))
    (hCont : ∀ cur', SlicePerm cur0 cur' a b → SortedRange E cur' a b →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 203
          [.int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 esPtr, .int .w64 cmpAddr]) :
    ∀ (d i : Nat) (cur : List α),
      b - i = d → a + 1 ≤ i → i < b →
      SlicePerm cur0 cur a b →
      SortedRange E cur a i →
      (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 207
          [.int .w64 (BitVec.ofNat 64 (E.elemSize * (i - 1))),
           .int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (BitVec.ofNat 64 (E.elemSize * i)),
           .int .w64 (BitVec.ofNat 64 i),
           .int .w64 (BitVec.ofNat 64 (i - 1)),
           .int .w64 esPtr,
           .int .w64 (BitVec.ofNat 64 b),
           .int .w64 cmpAddr] := by
  intro d
  induction d with
  | zero => intro i _ hd _ hib; omega
  | succ d' ih =>
    intro i cur hd hai hib hsp hsorted
    have hBlk206 : ∀ cur', SlicePerm cur0 cur' a b → SortedRange E cur' a (i + 1) →
        (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗ F) ⊢
          QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 206
            [.int .w64 (BitVec.ofNat 64 (E.elemSize * (i - 1))),
             .int .w64 (BitVec.ofNat 64 E.elemSize),
             .int .w64 (BitVec.ofNat 64 (E.elemSize * i)),
             .int .w64 (BitVec.ofNat 64 i),
             .int .w64 esPtr,
             .int .w64 (BitVec.ofNat 64 b),
             .int .w64 cmpAddr] := by
      intro cur' hsp' hsorted'
      prog_enter
      prog_pure_n 7
      simp only [bv64_ofNat_add_one, bv64_elem_add_step]
      have hcond : (BitVec.ofNat 64 (i + 1) == BitVec.ofNat 64 b) = decide (i + 1 = b) :=
        bv64_ofNat_eq_iff (by omega) (by omega)
      by_cases hdone : i + 1 = b
      · refine qsort_wpOps_condBr_true (by simp [envGet, Val.asBool, hdone]) ?_
        simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ]
        rw [hdone] at hsorted'
        exact hCont cur' hsp' hsorted'
      · refine qsort_wpOps_condBr_false (by simp [envGet, Val.asBool, hcond, hdone]) ?_
        simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ]
        have him1 : i - 1 + 1 = i := by omega
        rw [him1]
        have him2 : i + 1 - 1 = i := by omega
        have := ih (i + 1) cur' (by omega) (by omega) (by omega) hsp' hsorted'
        simpa only [him2] using this
    -- BLK 207: compare cur[i] with cur[i - 1]
    have hLen : cur.length = cur0.length := hsp.1.length_eq
    have hPerm : cur.Perm rows := hsp.1.trans hPerm0
    have hi_lt : i < cur.length := by omega
    have him1_lt : i - 1 < cur.length := by omega
    have hBnd' : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64 := by rw [hLen]; exact hBnd
    prog_enter
    prog_pure_n 6
    refine wpOps_qsortCmp E (i := i) (j := i - 1)
      (hTgt := rfl)
      (hArgs := by simp [envGetList, envGet, bv64_mul_ofNat_comm])
      (hPerm := hPerm) (hi := hi_lt) (hj := him1_lt) (hbnd := hBnd')
      (hPre := Entails.refl _) ?_
    intro ret hret
    prog_pure_n 4
    cases hcmp : E.lt (cur[i]'hi_lt) (cur[i - 1]'him1_lt)
    · -- cur[i] >= cur[i - 1]: already in place -> BLK 206
      refine qsort_wpOps_condBr_true
        (by simp [envGet, Val.asBool, bv64_and_sign32_eq_zero, hret, hcmp]) ?_
      simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ]
      have hle : E.le (cur[i - 1]'him1_lt) (cur[i]'hi_lt) := E.lt_false_imp_ge hcmp
      exact hBlk206 cur hsp (sortedRange_extend_right hai hi_lt hsorted hle)
    · -- cur[i] < cur[i - 1]: enter BLK 208 -> BLK 209 sift loop
      refine qsort_wpOps_condBr_false
        (by simp [envGet, Val.asBool, bv64_and_sign32_eq_zero, hret, hcmp]) ?_
      simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ]
      prog_enter
      prog_pure_n 4
      refine qsort_wpOps_br ?_
      simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ]
      have hle : E.le (cur[i]'hi_lt) (cur[i - 1]'him1_lt) := E.lt_imp_le hcmp
      have hsub : i - 1 + 1 = i := by omega
      have hsift0 : SiftLeftInv E cur a (i - 1 + 1) (i + 1) := by
        rw [hsub]; exact siftLeftInv_of_sortedRange hsorted
      have hle0 : E.le (cur[i - 1 + 1]'(by omega)) (cur[i - 1]'him1_lt) := by
        simpa only [hsub] using hle
      have hSift := unguarded_sift_loop_wp E haPos hab hb hib hBnd hPerm0 hGuard hBlk206
        (i - 1 - a) (i - 1) cur rfl (by omega) (by omega) hsp hsift0 hle0
      simpa only [hsub] using hSift

/-- Continuation-passing correctness theorem for unguarded insertion sort
(`BLK 198..200`, `BLK 206..212 → BLK 203`) in `qsortBodyFn`. Uses zero stack slots, preserves
arbitrary frame `F`, and relies on the lower sentinel `cur[a - 1] ≤ cur[k]` for all `a ≤ k < b`
to terminate the inner sift loop without a lower bounds check. -/
public theorem qsort_insertionSort_unguarded_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes F : SepProp} {rows cur : List α}
    {cfg : Arm64CallCfg} {post : List Val → SepProp}
    {a b : Nat}
    (hPerm : cur.Perm rows)
    (haPos : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ cur.length) (hB64 : b + 1 < 2 ^ 64)
    (hBnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (hGuard : ∀ k (hk : k < cur.length), a ≤ k → k < b →
      E.le (cur[a - 1]'(by omega)) (cur[k]'hk))
    (hCont : ∀ cur', SlicePerm cur cur' a b → SortedRange E cur' a b →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 203
          [.int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 esPtr, .int .w64 cmpAddr]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 198
        [.int .w64 (BitVec.ofNat 64 E.elemSize),
         .int .w64 (BitVec.ofNat 64 a),
         .int .w64 esPtr,
         .int .w64 (BitVec.ofNat 64 b),
         .int .w64 cmpAddr] := by
  prog_enter
  prog_pure_n 3
  rw [bv64_ofNat_add_one]
  by_cases hsmall : b ≤ a + 1
  · refine qsort_wpOps_condBr_true
      (by simp [envGet, Val.asBool, bv64_ofNat_ule (by omega : b < 2 ^ 64) (by omega : a + 1 < 2 ^ 64), hsmall]) ?_
    simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ]
    exact hCont cur (SlicePerm.refl cur a b) (sortedRange_le_one E cur a b hsmall)
  · refine qsort_wpOps_condBr_false
      (by simp [envGet, Val.asBool, bv64_ofNat_ule (by omega : b < 2 ^ 64) (by omega : a + 1 < 2 ^ 64), hsmall]) ?_
    simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ]
    -- BLK 199: elemSize == 0 is false
    prog_enter
    prog_pure_n 2
    refine qsort_wpOps_condBr_false
      (by simp [envGet, Val.asBool, bv64_ofNat_ne_zero E.elemSize_pos E.elemSize_lt]) ?_
    simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ]
    -- BLK 200: computes elemSize * a and elemSize * (a + 1), jumps to BLK 207
    prog_enter
    prog_pure_n 2
    refine qsort_wpOps_br ?_
    simp only [envGetList, List.map, envGet, List.getD_cons_zero, List.getD_cons_succ,
      bv64_mul_ofNat]
    have hsub : a + 1 - 1 = a := by omega
    have := unguarded_outer_loop_wp E haPos (by omega) hb hB64 hBnd hPerm hGuard hCont
      (b - (a + 1)) (a + 1) cur rfl (by omega) (by omega) (SlicePerm.refl cur a b)
      (sortedRange_le_one E cur a (a + 1) (by omega))
    simpa only [hsub] using this

end VerifiedLibraries.Musl
