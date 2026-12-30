/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Qsort.Swap
import VerifiedLibraries.Musl.Generated.QsortBodyV4Shards.Meta
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics

set_option autoImplicit false

/-!
# PDQSort `partitionLeft` Verification (`VerifiedLibraries.Musl.Proofs.Qsort.PartitionLeft`)

ProofLib V5 (Tier 0 `MidProg`) verification of Region 3 (`blocks 108..124`, offsets `+0x758..+0x85c`)
of `qsortBodyFn`: the left-guard check (`a == 0 || cur[a - 1] < cur[pivotIdx]`) and the
`partitionLeft` loop handling duplicate elements equal to the pivot without any `AllDistinct`
assumption.
-/

namespace VerifiedLibraries.Musl

open Arm64 AtomSep ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open AsmCore.Process VerifiedLibraries.Musl.Pure

/-! ### Pure BitVec & Partition Helpers -/

private theorem bv64_and_bit31_eq_ite (ret : BitVec 64) :
    (ret &&& 0x80000000#64) = if ret.getLsbD 31 then 0x80000000#64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h31 : i = 31
  · subst h31
    have hbit : (0x80000000#64 : BitVec 64).getLsbD 31 = true := by decide
    rw [BitVec.getLsbD_and, hbit]
    cases ret.getLsbD 31
    · decide
    · simp
  · have hbit : (0x80000000#64 : BitVec 64).getLsbD i = false := by
      have h0 : (0x80000000#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 31) := by decide
      rw [h0, BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
      simp [hi, Ne.symm h31]
    rw [BitVec.getLsbD_and, hbit]
    cases ret.getLsbD 31 <;> simp [hbit]

private theorem bv64_truncate32_getLsbD_31 (ret : BitVec 64) :
    (BitVec.truncate 32 ret).getLsbD 31 = ret.getLsbD 31 := by
  simp [BitVec.truncate]

private theorem bv64_and_bit31_ne_zero (ret : BitVec 64) :
    ((ret &&& 0x80000000#64) != 0#64) = (BitVec.truncate 32 ret).slt 0#32 := by
  rw [← bit31_eq_slt_zero, bv64_and_bit31_eq_ite, bv64_truncate32_getLsbD_31]
  cases ret.getLsbD 31 <;> decide

private theorem bv64_and_bit31_eq_zero (ret : BitVec 64) :
    ((ret &&& 0x80000000#64) == 0#64) = !(BitVec.truncate 32 ret).slt 0#32 := by
  rw [← bit31_eq_slt_zero, bv64_and_bit31_eq_ite, bv64_truncate32_getLsbD_31]
  cases ret.getLsbD 31 <;> decide

private theorem bv64_elem_ptr_add_neg_step (esPtr : BitVec 64) (s r : Nat) (hr : 1 ≤ r) :
    (esPtr + BitVec.ofNat 64 (s * r)) + (0#64 - BitVec.ofNat 64 s) =
      esPtr + BitVec.ofNat 64 (s * (r - 1)) := by
  have hsub : (esPtr + BitVec.ofNat 64 (s * r)) + (0#64 - BitVec.ofNat 64 s) =
      (esPtr + BitVec.ofNat 64 (s * r)) - BitVec.ofNat 64 s := by bv_omega
  rw [hsub]
  exact bv64_elem_ptr_sub_step esPtr s r hr

private theorem bv64_ofNat_ult_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x).ult (BitVec.ofNat 64 y) = decide (x < y) := by
  simp [BitVec.ult, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

private theorem bv64_ofNat_ule_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x).ule (BitVec.ofNat 64 y) = decide (x ≤ y) := by
  simp [BitVec.ule, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

private theorem bv64_ofNat_eq_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x == BitVec.ofNat 64 y) = decide (x = y) := by
  by_cases h : x = y
  · subst h; simp
  · have hne : BitVec.ofNat 64 x ≠ BitVec.ofNat 64 y := fun heq => by
      have := congrArg BitVec.toNat heq
      simp [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
      exact h this
    simp [hne, h]

private theorem bv64_ofNat_ne_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x != BitVec.ofNat 64 y) = decide (x ≠ y) := by
  simp [bne, bv64_ofNat_eq_iff hx hy]

private theorem bv64_ofNat_sub_one {x : Nat} (hx1 : 1 ≤ x) (hx : x < 2 ^ 64) :
    BitVec.ofNat 64 x - 1#64 = BitVec.ofNat 64 (x - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega : x - 1 < 2 ^ 64)]
  omega

private theorem bv64_ofNat_add_one (x : Nat) :
    BitVec.ofNat 64 x + 1#64 = BitVec.ofNat 64 (x + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, Nat.add_mod]

private theorem elemSize_lt64_of_ge2 {α : Type} (E : QsortElem α) {n : Nat} {esPtr : BitVec 64}
    (hn : 2 ≤ n) (hbnd : esPtr.toNat + E.elemSize * n ≤ 2 ^ 64) :
    E.elemSize < 2 ^ 64 := by
  have h1 : E.elemSize * 2 ≤ E.elemSize * n := Nat.mul_le_mul_left E.elemSize hn
  omega

private theorem partitionLeft_swap_inv {α : Type} {E : QsortElem α} {piv : α}
    {cur : List α} {a b l r : Nat}
    (hal : a ≤ l) (hlr : l + 1 < r) (hrb : r < b) (hb_len : b ≤ cur.length)
    (hpiv : cur[a]'(by omega) = piv)
    (hL : ∀ k (hk : k < cur.length), a ≤ k → k ≤ l → E.le (cur[k]'hk) piv)
    (hR : ∀ k (hk : k < cur.length), r < k → k < b → E.le piv (cur[k]'hk))
    (hcur_r : E.le (cur[r]'(by omega)) piv)
    (hcur_l1 : E.le piv (cur[l + 1]'(by omega))) :
    let cur' := listSwap cur r (l + 1)
    SlicePerm cur cur' a b ∧
    cur'[a]'(by simp [cur']; omega) = piv ∧
    (∀ k (hk : k < cur'.length), a ≤ k → k ≤ l + 1 → E.le (cur'[k]'hk) piv) ∧
    (∀ k (hk : k < cur'.length), r ≤ k → k < b → E.le piv (cur'[k]'hk)) := by
  refine ⟨SlicePerm.of_listSwap (by omega) (by omega) (by omega) (by omega) hb_len, ?_, ?_, ?_⟩
  · rw [listSwap_getElem cur (by omega) (by omega) (by omega)]
    have h1 : a ≠ l + 1 := by omega
    have h2 : a ≠ r := by omega
    simp [h1, h2, hpiv]
  · intro k hk hak hkl1
    have hk' : k < cur.length := by simpa [listSwap_length] using hk
    rw [listSwap_getElem cur (by omega) (by omega) hk']
    by_cases hkl : k = l + 1
    · simp [hkl, hcur_r]
    · have hkr : k ≠ r := by omega
      simp only [hkl, ↓reduceIte, hkr]
      exact hL k hk' hak (by omega)
  · intro k hk hrk hkb
    have hk' : k < cur.length := by simpa [listSwap_length] using hk
    rw [listSwap_getElem cur (by omega) (by omega) hk']
    have hkl : k ≠ l + 1 := by omega
    simp only [hkl, ↓reduceIte]
    by_cases hkr : k = r
    · simp only [hkr, ↓reduceIte]; exact hcur_l1
    · simp only [hkr, ↓reduceIte]; exact hR k hk' (by omega) hkb

/-! ### Fast O(1) V5 Block-Entry & Branch Helpers -/

private theorem qsort_enter_lt {α : Type} {E : QsortElem α}
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes Pre : SepProp} {rows : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp}
    {blkId : BlockId} {args revArgs : List Val} {blk : V4Block}
    (hlt : blkId < 260)
    (hBlk : VerifiedLibraries.Musl.Generated.QsortBodyV4.qsortBody_l2.blocks[blkId]? = some blk)
    (hRev : args.reverse = revArgs)
    (hNext : Pre ⊢ wpOps
      (progArch arm64V4Arch .erased MidProg.empty
        (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows) cfg
        (fun o _ => onExit o))
      .erased
      (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows)
      cfg (fun _ => sp1) (fun o _ => onExit o) blk.ops revArgs
      (fun env' => wpTerm
        (progArch arm64V4Arch .erased MidProg.empty
          (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows) cfg
          (fun o _ => onExit o))
        .erased
        (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows)
        blkId
        (QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post)
        post post blk.term env')) :
    Pre ⊢ QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post blkId args :=
  wpBlockTerm_enter_erased_eq
    (A := progArch arm64V4Arch .erased MidProg.empty
      (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows) cfg
      (fun o _ => onExit o))
    ((qsortBodyFn_block_lt hlt).trans hBlk) hRev hNext

private theorem qsort_br {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {blkId tgt : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {argVars : List VarId} {env : List Val} {Pre : SepProp}
    (h : Pre ⊢ jump tgt (envGetList env argVars)) :
    Pre ⊢ wpTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext blkId
      jump post tailPost (.br tgt argVars) env :=
  ProofLib.V4.Tactics.wpTerm_br_erased (A := progArch arm64V4Arch .erased P ext cfg onExit) h

private theorem qsort_condBr_true {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {blkId tBlk eBlk : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {cond : VarId} {tArgs eArgs : List VarId}
    {env : List Val} {Pre : SepProp}
    (hCond : (envGet env cond).asBool = true) (h : Pre ⊢ jump tBlk (envGetList env tArgs)) :
    Pre ⊢ wpTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext blkId
      jump post tailPost (.condBr cond tBlk tArgs eBlk eArgs) env :=
  ProofLib.V4.Tactics.wpTerm_condBr_true_erased
    (A := progArch arm64V4Arch .erased P ext cfg onExit) hCond h

private theorem qsort_condBr_false {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {blkId tBlk eBlk : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {cond : VarId} {tArgs eArgs : List VarId}
    {env : List Val} {Pre : SepProp}
    (hCond : (envGet env cond).asBool = false) (h : Pre ⊢ jump eBlk (envGetList env eArgs)) :
    Pre ⊢ wpTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext blkId
      jump post tailPost (.condBr cond tBlk tArgs eBlk eArgs) env :=
  ProofLib.V4.Tactics.wpTerm_condBr_false_erased
    (A := progArch arm64V4Arch .erased P ext cfg onExit) hCond h

local macro "qsort_norm_args" : tactic =>
  `(tactic| simp only [envGetList, envGet, List.map, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.asBool])

section PartitionLeftBlocks

variable {α : Type} (E : QsortElem α)
variable {onExit : ProcessOutcome → Prop}
variable {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
variable {cmpRes : SepProp} {rows : List α} {cfg : Arm64CallCfg} {post : List Val → SepProp}

/-! ### Block 112: Byte-Swap Loop for `cur[pivotIdx]` and `cur[a]` -/

private theorem qsort_block112_swap_wp {F : SepProp} {cur : List α} {pivotIdx a k : Nat}
    (hpiv_lt : pivotIdx < cur.length) (ha_lt : a < cur.length)
    (hk_lt : k < E.elemSize) (hsz64 : E.elemSize < 2 ^ 64)
    (hCont :
      (ptsTo esPtr .full (E.rowsBytes (listSwap cur pivotIdx a)) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 113
          [.int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 (BitVec.ofNat 64 a),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
           .int .w64 esPtr, .int .w64 cmpAddr]) :
    (ptsTo esPtr .full (rowsBytesSwapPrefix E cur pivotIdx a k) ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 112
        [.int .w64 (BitVec.ofNat 64 k),
         .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * pivotIdx)),
         .int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 (BitVec.ofNat 64 a),
         .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
         .int .w64 esPtr, .int .w64 cmpAddr] := by
  suffices h : ∀ rem k, k + rem + 1 = E.elemSize →
      (ptsTo esPtr .full (rowsBytesSwapPrefix E cur pivotIdx a k) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 112
          [.int .w64 (BitVec.ofNat 64 k),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * pivotIdx)),
           .int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 (BitVec.ofNat 64 a),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
           .int .w64 esPtr, .int .w64 cmpAddr] from h (E.elemSize - 1 - k) k (by omega)
  intro rem
  refine Nat.strongRecOn rem fun rem ih k hkEq => ?_
  have hk : k < E.elemSize := by omega
  have hI : E.elemSize * pivotIdx + k < (rowsBytesSwapPrefix E cur pivotIdx a k).length := by
    rw [rowsBytesSwapPrefix_length]
    have : E.elemSize * (pivotIdx + 1) ≤ E.elemSize * cur.length := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, Nat.mul_one] at this; omega
  have hJ : E.elemSize * a + k < (rowsBytesSwapPrefix E cur pivotIdx a k).length := by
    rw [rowsBytesSwapPrefix_length]
    have : E.elemSize * (a + 1) ≤ E.elemSize * cur.length := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, Nat.mul_one] at this; omega
  refine qsort_enter_lt (by decide) rfl rfl ?_
  prog_pure_n 1
  refine wpOps_load_rows_u8 (esPtr := esPtr) (bs := rowsBytesSwapPrefix E cur pivotIdx a k)
    (off := E.elemSize * pivotIdx + k) (F := F)
    (by simpa using bv64_elem_byte_addr esPtr E.elemSize pivotIdx k) hI (by sep_perm) ?_
  prog_pure_n 1
  refine wpOps_load_rows_u8 (esPtr := esPtr) (bs := rowsBytesSwapPrefix E cur pivotIdx a k)
    (off := E.elemSize * a + k) (F := F)
    (by simpa using bv64_elem_byte_addr esPtr E.elemSize a k) hJ (by sep_perm) ?_
  prog_pure_n 1
  refine wpOps_store_rows_u8 (esPtr := esPtr) (bs := rowsBytesSwapPrefix E cur pivotIdx a k)
    (off := E.elemSize * a + k)
    (b := (rowsBytesSwapPrefix E cur pivotIdx a k)[E.elemSize * pivotIdx + k]'hI) (F := F)
    (by simpa using bv64_elem_byte_addr esPtr E.elemSize a k) rfl hJ (by sep_perm) ?_
  prog_pure_n 1
  refine wpOps_store_rows_u8 (esPtr := esPtr)
    (bs := (rowsBytesSwapPrefix E cur pivotIdx a k).set (E.elemSize * a + k)
      ((rowsBytesSwapPrefix E cur pivotIdx a k)[E.elemSize * pivotIdx + k]'hI))
    (off := E.elemSize * pivotIdx + k)
    (b := (rowsBytesSwapPrefix E cur pivotIdx a k)[E.elemSize * a + k]'hJ) (F := F)
    (by simpa using bv64_elem_byte_addr esPtr E.elemSize pivotIdx k) rfl
    (by simpa using hI) (by sep_perm) ?_
  have hStep := rowsBytesSwapPrefix_step_ji E cur hpiv_lt ha_lt hk
  dsimp only at hStep
  rw [hStep]
  prog_pure_n 3
  dsimp only [wpOps]
  cases rem with
  | zero =>
    rw [show k + 1 = E.elemSize by omega, rowsBytesSwapPrefix_full]
    refine qsort_condBr_false ?_ ?_
    · qsort_norm_args; rw [bv64_ofNat_add_one, show k + 1 = E.elemSize by omega]; simp
    · qsort_norm_args; exact hCont
  | succ rem' =>
    refine qsort_condBr_true ?_ ?_
    · qsort_norm_args
      rw [bv64_ofNat_add_one, bv64_ofNat_ne_iff hsz64 (by omega)]
      simp [show E.elemSize ≠ k + 1 by omega]
    · qsort_norm_args; rw [bv64_ofNat_add_one]
      exact ih rem' (Nat.lt_succ_self _) (k + 1) (by omega)

/-! ### Block 123: Byte-Swap Loop for `cur[r]` and `cur[l + 1]` -/

private theorem qsort_block123_swap_wp {F : SepProp} {cur : List α} {a l r k : Nat}
    (hr_lt : r < cur.length) (hl1_lt : l + 1 < cur.length)
    (hk_lt : k < E.elemSize) (hsz64 : E.elemSize < 2 ^ 64)
    (hCont :
      (ptsTo esPtr .full (E.rowsBytes (listSwap cur r (l + 1))) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 124
          [.int .w64 (BitVec.ofNat 64 r), .int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
           .int .w64 esPtr, .int .w64 cmpAddr]) :
    (ptsTo esPtr .full (rowsBytesSwapPrefix E cur r (l + 1) k) ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 123
        [.int .w64 (BitVec.ofNat 64 k), .int .w64 (BitVec.ofNat 64 r),
         .int .w64 (BitVec.ofNat 64 E.elemSize),
         .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (l + 1))),
         .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
         .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * r)),
         .int .w64 esPtr, .int .w64 cmpAddr] := by
  suffices h : ∀ rem k, k + rem + 1 = E.elemSize →
      (ptsTo esPtr .full (rowsBytesSwapPrefix E cur r (l + 1) k) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 123
          [.int .w64 (BitVec.ofNat 64 k), .int .w64 (BitVec.ofNat 64 r),
           .int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (l + 1))),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * r)),
           .int .w64 esPtr, .int .w64 cmpAddr] from h (E.elemSize - 1 - k) k (by omega)
  intro rem
  refine Nat.strongRecOn rem fun rem ih k hkEq => ?_
  have hk : k < E.elemSize := by omega
  have hI : E.elemSize * r + k < (rowsBytesSwapPrefix E cur r (l + 1) k).length := by
    rw [rowsBytesSwapPrefix_length]
    have : E.elemSize * (r + 1) ≤ E.elemSize * cur.length := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, Nat.mul_one] at this; omega
  have hJ : E.elemSize * (l + 1) + k < (rowsBytesSwapPrefix E cur r (l + 1) k).length := by
    rw [rowsBytesSwapPrefix_length]
    have : E.elemSize * (l + 1 + 1) ≤ E.elemSize * cur.length := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, Nat.mul_one] at this; omega
  refine qsort_enter_lt (by decide) rfl rfl ?_
  prog_pure_n 1
  refine wpOps_load_rows_u8 (esPtr := esPtr) (bs := rowsBytesSwapPrefix E cur r (l + 1) k)
    (off := E.elemSize * r + k) (F := F)
    (by simpa using bv64_elem_byte_addr esPtr E.elemSize r k) hI (by sep_perm) ?_
  prog_pure_n 1
  refine wpOps_load_rows_u8 (esPtr := esPtr) (bs := rowsBytesSwapPrefix E cur r (l + 1) k)
    (off := E.elemSize * (l + 1) + k) (F := F)
    (by simpa using bv64_elem_byte_addr esPtr E.elemSize (l + 1) k) hJ (by sep_perm) ?_
  prog_pure_n 1
  refine wpOps_store_rows_u8 (esPtr := esPtr) (bs := rowsBytesSwapPrefix E cur r (l + 1) k)
    (off := E.elemSize * (l + 1) + k)
    (b := (rowsBytesSwapPrefix E cur r (l + 1) k)[E.elemSize * r + k]'hI) (F := F)
    (by simpa using bv64_elem_byte_addr esPtr E.elemSize (l + 1) k) rfl hJ (by sep_perm) ?_
  prog_pure_n 1
  refine wpOps_store_rows_u8 (esPtr := esPtr)
    (bs := (rowsBytesSwapPrefix E cur r (l + 1) k).set (E.elemSize * (l + 1) + k)
      ((rowsBytesSwapPrefix E cur r (l + 1) k)[E.elemSize * r + k]'hI))
    (off := E.elemSize * r + k)
    (b := (rowsBytesSwapPrefix E cur r (l + 1) k)[E.elemSize * (l + 1) + k]'hJ) (F := F)
    (by simpa using bv64_elem_byte_addr esPtr E.elemSize r k) rfl
    (by simpa using hI) (by sep_perm) ?_
  have hStep := rowsBytesSwapPrefix_step_ji E cur hr_lt hl1_lt hk
  dsimp only at hStep
  rw [hStep]
  prog_pure_n 3
  dsimp only [wpOps]
  cases rem with
  | zero =>
    rw [show k + 1 = E.elemSize by omega, rowsBytesSwapPrefix_full]
    refine qsort_condBr_false ?_ ?_
    · qsort_norm_args; rw [bv64_ofNat_add_one, show k + 1 = E.elemSize by omega]; simp
    · qsort_norm_args; exact hCont
  | succ rem' =>
    refine qsort_condBr_true ?_ ?_
    · qsort_norm_args
      rw [bv64_ofNat_add_one, bv64_ofNat_ne_iff hsz64 (by omega)]
      simp [show E.elemSize ≠ k + 1 by omega]
    · qsort_norm_args; rw [bv64_ofNat_add_one]
      exact ih rem' (Nat.lt_succ_self _) (k + 1) (by omega)

/-! ### Block 119: Right-Scan Loop (`119 → 120 → {119, 121 → 14, 122 → 123 → 124 → 114}`) -/

private theorem qsort_block119_rightScan_wp {F : SepProp} {cur0 cur : List α}
    {piv : α} {a b l r : Nat}
    (hPerm : cur.Perm rows) (hSp : SlicePerm cur0 cur a b)
    (hal : a ≤ l) (hlr : l < r) (hrb : r < b) (hb_len : b ≤ cur.length)
    (hlen64 : cur.length < 2 ^ 64) (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (hsz64 : E.elemSize < 2 ^ 64)
    (hpiv : cur[a]'(by omega) = piv) (hl1_gt : E.lt piv (cur[l + 1]'(by omega)) = true)
    (hL : ∀ k (hk : k < cur.length), a ≤ k → k ≤ l → E.le (cur[k]'hk) piv)
    (hR : ∀ k (hk : k < cur.length), r < k → k < b → E.le piv (cur[k]'hk))
    (h14 : ∀ (cur' : List α) (pivotEnd : Nat) (vD8' : BitVec 64),
      a ≤ pivotEnd → pivotEnd < b → SlicePerm cur0 cur' a b →
      (∀ k (hk : k < cur'.length), a ≤ k → k ≤ pivotEnd → E.le (cur'[k]'hk) piv) →
      (∀ k (hk : k < cur'.length), pivotEnd < k → k < b → E.le piv (cur'[k]'hk)) →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
        ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗
        ptsToU64 (sp1 + 0xd8#64) .full vD8' ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 14
          [.int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 (BitVec.ofNat 64 pivotEnd),
           .int .w64 esPtr, .int .w64 cmpAddr])
    (h114 : ∀ (cur' : List α) (first' last' : Nat) (vD8' : BitVec 64),
      l < first' → first' < last' → last' ≤ r →
      cur'.Perm rows → (hSp' : SlicePerm cur0 cur' a b) →
      cur'[a]'(by have := hSp'.1.length_eq; have := hSp.1.length_eq; omega) = piv →
      (∀ k (hk : k < cur'.length), a ≤ k → k ≤ first' → E.le (cur'[k]'hk) piv) →
      (∀ k (hk : k < cur'.length), last' ≤ k → k < b → E.le piv (cur'[k]'hk)) →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
        ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗
        ptsToU64 (sp1 + 0xd8#64) .full vD8' ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 114
          [.int .w64 (BitVec.ofNat 64 last'), .int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (BitVec.ofNat 64 first'),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
           .int .w64 esPtr, .int .w64 cmpAddr]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
      ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗
      ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 (l + 1)) ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 119
        [.int .w64 (BitVec.ofNat 64 r), .int .w64 (BitVec.ofNat 64 E.elemSize),
         .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (l + 1))),
         .int .w64 (BitVec.ofNat 64 l), .int .w64 (BitVec.ofNat 64 l),
         .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
         .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * r)),
         .int .w64 esPtr, .int .w64 cmpAddr] := by
  suffices h : ∀ rem r0, l + 1 + rem = r0 → r0 ≤ r →
      (∀ k (hk : k < cur.length), r0 < k → k < b → E.le piv (cur[k]'hk)) →
      (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
        ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗
        ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 (l + 1)) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 119
          [.int .w64 (BitVec.ofNat 64 r0), .int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (l + 1))),
           .int .w64 (BitVec.ofNat 64 l), .int .w64 (BitVec.ofNat 64 l),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * r0)),
           .int .w64 esPtr, .int .w64 cmpAddr] from h (r - (l + 1)) r (by omega) (Nat.le_refl _) hR
  intro rem
  induction rem with
  | zero =>
    intro r0 hr0Eq hr0_le hR0
    have hr0_eq : r0 = l + 1 := by omega
    refine qsort_enter_lt (by decide) rfl rfl ?_
    prog_pure_n 4
    refine wpOps_qsortCmp E (cur := cur) (i := a) (j := r0)
      (F := ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗
            ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 (l + 1)) ∗ F)
      rfl (by qsort_norm_args) hPerm (by omega) (by omega) hbnd (by sep_perm) ?_
    intro ret hret
    rw [hpiv, show cur[r0]'(by omega) = cur[l + 1]'(by omega) by congr 1, hl1_gt] at hret
    prog_pure_n 4; dsimp only [wpOps]
    refine qsort_condBr_false (by qsort_norm_args; rw [bv64_and_bit31_eq_zero, hret]; rfl) ?_
    qsort_norm_args
    refine qsort_enter_lt (by decide) rfl rfl ?_
    prog_pure_n 1; prog_load; prog_pure_n 4; dsimp only [wpOps]
    refine qsort_condBr_false ?_ ?_
    · qsort_norm_args
      rw [bv64_ofNat_sub_one (by omega) (by omega), bv64_ofNat_ult_iff (by omega) (by omega)]
      simp [hr0_eq]
    · qsort_norm_args
      refine qsort_enter_lt (by decide) rfl rfl ?_
      dsimp only [wpOps]
      refine qsort_br ?_
      qsort_norm_args
      have hR_done : ∀ k (hk : k < cur.length), l < k → k < b → E.le piv (cur[k]'hk) := by
        intro k hk hlk hkb
        by_cases hkl1 : k = l + 1
        · subst hkl1; exact E.lt_imp_le hl1_gt
        · exact hR0 k hk (by omega) hkb
      exact h14 cur l (BitVec.ofNat 64 (l + 1)) hal (by omega) hSp hL hR_done
  | succ rem' ih =>
    intro r0 hr0Eq hr0_le hR0
    refine qsort_enter_lt (by decide) rfl rfl ?_
    prog_pure_n 4
    refine wpOps_qsortCmp E (cur := cur) (i := a) (j := r0)
      (F := ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗
            ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 (l + 1)) ∗ F)
      rfl (by qsort_norm_args) hPerm (by omega) (by omega) hbnd (by sep_perm) ?_
    intro ret hret
    rw [hpiv] at hret
    prog_pure_n 4; dsimp only [wpOps]
    cases hcmp : E.lt piv (cur[r0]'(by omega))
    · refine qsort_condBr_true (by qsort_norm_args; rw [bv64_and_bit31_eq_zero, hret, hcmp]; rfl) ?_
      qsort_norm_args
      refine qsort_enter_lt (by decide) rfl rfl ?_
      prog_pure_n 1; dsimp only [wpOps]
      refine qsort_br ?_; qsort_norm_args
      rw [← rowsBytesSwapPrefix_zero E cur r0 (l + 1)]
      refine qsort_block123_swap_wp E (cur := cur) (a := a) (l := l) (r := r0) (k := 0)
        (F := cmpRes ∗
              ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗
              ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 (l + 1)) ∗ F)
        (by omega) (by omega) E.elemSize_pos hsz64 ?_
      refine qsort_enter_lt (by decide) rfl rfl ?_
      prog_pure_n 1; prog_load; dsimp only [wpOps]
      refine qsort_br ?_; qsort_norm_args
      rcases partitionLeft_swap_inv (E := E) (piv := piv) (cur := cur)
        hal (by omega : l + 1 < r0) (by omega : r0 < b) hb_len hpiv hL hR0
        (E.lt_false_imp_ge hcmp) (E.lt_imp_le hl1_gt) with ⟨hSpStep, hpiv', hL', hR'⟩
      exact h114 (listSwap cur r0 (l + 1)) (l + 1) r0 (BitVec.ofNat 64 (l + 1))
        (by omega) (by omega) hr0_le ((listSwap_perm cur r0 (l + 1)).trans hPerm)
        (hSp.trans hSpStep) hpiv' hL' hR'
    · refine qsort_condBr_false (by qsort_norm_args; rw [bv64_and_bit31_eq_zero, hret, hcmp]; rfl) ?_
      qsort_norm_args
      refine qsort_enter_lt (by decide) rfl rfl ?_
      prog_pure_n 1; prog_load; prog_pure_n 4; dsimp only [wpOps]
      refine qsort_condBr_true ?_ ?_
      · qsort_norm_args
        rw [bv64_ofNat_sub_one (by omega) (by omega), bv64_ofNat_ult_iff (by omega) (by omega)]
        simp [show l < r0 - 1 by omega]
      · qsort_norm_args
        rw [bv64_ofNat_sub_one (by omega) (by omega),
            bv64_elem_ptr_add_neg_step esPtr E.elemSize r0 (by omega)]
        have hR_prev : ∀ k (hk : k < cur.length), r0 - 1 < k → k < b → E.le piv (cur[k]'hk) := by
          intro k hk hk_gt hkb
          by_cases hkr0 : k = r0
          · subst hkr0; exact E.lt_imp_le hcmp
          · exact hR0 k hk (by omega) hkb
        exact ih (r0 - 1) (by omega) (by omega) hR_prev

/-! ### Block 115: Left-Scan Loop (`115 → 116 → {115, 117 → 118 → 119}`) -/

private theorem qsort_block115_leftScan_wp {F : SepProp} {cur0 cur : List α}
    {piv : α} {a b first last_hi : Nat} {vD8 : BitVec 64}
    (hPerm : cur.Perm rows) (hSp : SlicePerm cur0 cur a b)
    (haf : a ≤ first) (hfl : first < last_hi) (hlb : last_hi ≤ b) (hb_len : b ≤ cur.length)
    (hlen64 : cur.length < 2 ^ 64) (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (hsz64 : E.elemSize < 2 ^ 64)
    (hpiv : cur[a]'(by omega) = piv)
    (hL : ∀ k (hk : k < cur.length), a ≤ k → k ≤ first → E.le (cur[k]'hk) piv)
    (hR : ∀ k (hk : k < cur.length), last_hi ≤ k → k < b → E.le piv (cur[k]'hk))
    (h14 : ∀ (cur' : List α) (pivotEnd : Nat) (vD8' : BitVec 64),
      a ≤ pivotEnd → pivotEnd < b → SlicePerm cur0 cur' a b →
      (∀ k (hk : k < cur'.length), a ≤ k → k ≤ pivotEnd → E.le (cur'[k]'hk) piv) →
      (∀ k (hk : k < cur'.length), pivotEnd < k → k < b → E.le piv (cur'[k]'hk)) →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
        ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗
        ptsToU64 (sp1 + 0xd8#64) .full vD8' ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 14
          [.int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 (BitVec.ofNat 64 pivotEnd),
           .int .w64 esPtr, .int .w64 cmpAddr])
    (h114 : ∀ (cur' : List α) (first' last' : Nat) (vD8' : BitVec 64),
      first < first' → first' < last' → last' ≤ last_hi - 1 →
      cur'.Perm rows → (hSp' : SlicePerm cur0 cur' a b) →
      cur'[a]'(by have := hSp'.1.length_eq; have := hSp.1.length_eq; omega) = piv →
      (∀ k (hk : k < cur'.length), a ≤ k → k ≤ first' → E.le (cur'[k]'hk) piv) →
      (∀ k (hk : k < cur'.length), last' ≤ k → k < b → E.le piv (cur'[k]'hk)) →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
        ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗
        ptsToU64 (sp1 + 0xd8#64) .full vD8' ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 114
          [.int .w64 (BitVec.ofNat 64 last'), .int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (BitVec.ofNat 64 first'),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
           .int .w64 esPtr, .int .w64 cmpAddr]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
      ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗
      ptsToU64 (sp1 + 0xd8#64) .full vD8 ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 115
        [.int .w64 (BitVec.ofNat 64 first), .int .w64 (BitVec.ofNat 64 (last_hi - 1)),
         .int .w64 (BitVec.ofNat 64 E.elemSize),
         .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * first)),
         .int .w64 (BitVec.ofNat 64 (last_hi - 1)),
         .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
         .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (first + 1))),
         .int .w64 esPtr, .int .w64 cmpAddr] := by
  let r := last_hi - 1
  suffices h : ∀ rem l, l + rem = r → first ≤ l →
      (∀ k (hk : k < cur.length), a ≤ k → k ≤ l → E.le (cur[k]'hk) piv) →
      (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
        ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗
        ptsToU64 (sp1 + 0xd8#64) .full vD8 ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 115
          [.int .w64 (BitVec.ofNat 64 l), .int .w64 (BitVec.ofNat 64 r),
           .int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * l)),
           .int .w64 (BitVec.ofNat 64 r),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (l + 1))),
           .int .w64 esPtr, .int .w64 cmpAddr] from h (r - first) first (by omega) (Nat.le_refl _) hL
  intro rem
  induction rem with
  | zero =>
    intro l hlEq hfl_le hLl
    have hal : a ≤ l := by omega
    have hlr_eq : r = l := by omega
    refine qsort_enter_lt (by decide) rfl rfl ?_
    prog_pure_n 3; dsimp only [wpOps]
    refine qsort_condBr_true (by qsort_norm_args; simp [hlr_eq]) ?_
    qsort_norm_args
    exact h14 cur l vD8 hal (by omega) hSp hLl (fun k hk hlk hkb => hR k hk (by omega) hkb)
  | succ rem' ih =>
    intro l hlEq hfl_le hLl
    have hal : a ≤ l := by omega
    refine qsort_enter_lt (by decide) rfl rfl ?_
    prog_pure_n 3; dsimp only [wpOps]
    refine qsort_condBr_false ?_ ?_
    · qsort_norm_args; rw [bv64_ofNat_eq_iff (by omega) (by omega)]; simp [show r ≠ l by omega]
    · qsort_norm_args
      refine qsort_enter_lt (by decide) rfl rfl ?_
      prog_pure_n 4
      refine wpOps_qsortCmp E (cur := cur) (i := a) (j := l + 1)
        (F := ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗
              ptsToU64 (sp1 + 0xd8#64) .full vD8 ∗ F)
        rfl (by qsort_norm_args) hPerm (by omega) (by omega) hbnd (by sep_perm) ?_
      intro ret hret
      rw [hpiv] at hret
      prog_pure_n 8; dsimp only [wpOps]
      cases hcmp : E.lt piv (cur[l + 1]'(by omega))
      · refine qsort_condBr_true (by qsort_norm_args; rw [bv64_and_bit31_eq_zero, hret, hcmp]; rfl) ?_
        qsort_norm_args
        rw [bv64_ofNat_add_one, bv64_elem_ptr_add_step esPtr E.elemSize l,
            bv64_elem_ptr_add_step esPtr E.elemSize (l + 1)]
        have hL_next : ∀ k (hk : k < cur.length), a ≤ k → k ≤ l + 1 → E.le (cur[k]'hk) piv := by
          intro k hk hak hkl1
          by_cases hk_eq : k = l + 1
          · subst hk_eq; exact E.lt_false_imp_ge hcmp
          · exact hLl k hk hak (by omega)
        exact ih (l + 1) (by omega) (by omega) hL_next
      · refine qsort_condBr_false (by qsort_norm_args; rw [bv64_and_bit31_eq_zero, hret, hcmp]; rfl) ?_
        qsort_norm_args
        rw [bv64_ofNat_add_one, bv64_elem_ptr_add_step esPtr E.elemSize l]
        refine qsort_enter_lt (by decide) rfl rfl ?_
        prog_pure_n 6; prog_store; dsimp only [wpOps]
        refine qsort_condBr_false ?_ ?_
        · qsort_norm_args
          rw [bv64_ofNat_sub_one (by omega) (by omega), show l + 1 - 1 = l by omega,
              bv64_ofNat_ule_iff (by omega) (by omega)]
          simp [show ¬ (r ≤ l) by omega]
        · qsort_norm_args
          rw [bv64_ofNat_sub_one (by omega) (by omega), show l + 1 - 1 = l by omega, bv64_ofNat_add_one]
          refine qsort_enter_lt (by decide) rfl rfl ?_
          prog_pure_n 2; dsimp only [wpOps]
          refine qsort_br ?_; qsort_norm_args
          rw [bv64_mul_ofNat]
          refine Entails.trans (by sep_perm)
            (qsort_block119_rightScan_wp E hPerm hSp hal (by omega) (by omega) hb_len
              hlen64 hbnd hsz64 hpiv hcmp hLl (fun k hk hrk hkb => hR k hk (by omega) hkb) h14
              (fun cur' first' last' vD8' hlf' hfl' hlr' hPerm' hSp' hpiv' hL' hR' =>
                h114 cur' first' last' vD8' (by omega) hfl' hlr' hPerm' hSp' hpiv' hL' hR'))

/-! ### Block 114: Outer `partitionLeft` Loop -/

private theorem qsort_block114_loop_wp {F : SepProp} {cur0 : List α} {piv : α} {a b : Nat}
    (hb_len0 : b ≤ cur0.length) (hlen64 : cur0.length < 2 ^ 64)
    (hbnd : esPtr.toNat + E.elemSize * cur0.length ≤ 2 ^ 64) (hsz64 : E.elemSize < 2 ^ 64)
    (h14 : ∀ (cur' : List α) (pivotEnd : Nat) (vD8' : BitVec 64),
      a ≤ pivotEnd → pivotEnd < b → SlicePerm cur0 cur' a b →
      (∀ k (hk : k < cur'.length), a ≤ k → k ≤ pivotEnd → E.le (cur'[k]'hk) piv) →
      (∀ k (hk : k < cur'.length), pivotEnd < k → k < b → E.le piv (cur'[k]'hk)) →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
        ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗
        ptsToU64 (sp1 + 0xd8#64) .full vD8' ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 14
          [.int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 (BitVec.ofNat 64 pivotEnd),
           .int .w64 esPtr, .int .w64 cmpAddr]) :
    ∀ (span : Nat) (cur : List α) (first last_hi : Nat) (vD8 : BitVec 64),
      last_hi - first ≤ span →
      (haf : a ≤ first) → (hfl : first < last_hi) → (hlb : last_hi ≤ b) →
      cur.Perm rows → (hSp : SlicePerm cur0 cur a b) →
      cur[a]'(by have := hSp.1.length_eq; omega) = piv →
      (∀ k (hk : k < cur.length), a ≤ k → k ≤ first → E.le (cur[k]'hk) piv) →
      (∀ k (hk : k < cur.length), last_hi ≤ k → k < b → E.le piv (cur[k]'hk)) →
      (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
        ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗
        ptsToU64 (sp1 + 0xd8#64) .full vD8 ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 114
          [.int .w64 (BitVec.ofNat 64 last_hi), .int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (BitVec.ofNat 64 first),
           .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * a)),
           .int .w64 esPtr, .int .w64 cmpAddr] := by
  intro span
  induction span with
  | zero => intro _ _ _ _ _ _ hfl; omega
  | succ span' ih =>
    intro cur first last_hi vD8 hspan haf hfl hlb hPerm hSp hpiv hL hR
    have hcur_len : cur.length = cur0.length := hSp.1.length_eq
    have hb_len : b ≤ cur.length := by omega
    have hlen64' : cur.length < 2 ^ 64 := by omega
    have hbnd' : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64 := by rw [hcur_len]; exact hbnd
    refine qsort_enter_lt (by decide) rfl rfl ?_
    prog_pure_n 10; dsimp only [wpOps]
    refine qsort_br ?_; qsort_norm_args
    have hsub : BitVec.ofNat 64 last_hi - 1#64 = BitVec.ofNat 64 (last_hi - 1) :=
      bv64_ofNat_sub_one (by omega) (by omega)
    have hnot_gt : (BitVec.ofNat 64 (last_hi - 1)).ult (BitVec.ofNat 64 first) = false := by
      rw [bv64_ofNat_ult_iff (by omega) (by omega)]; simp [show ¬ (last_hi - 1 < first) by omega]
    have hp1 : esPtr + BitVec.ofNat 64 E.elemSize + BitVec.ofNat 64 E.elemSize * BitVec.ofNat 64 first =
        esPtr + BitVec.ofNat 64 (E.elemSize * (first + 1)) := by
      rw [bv64_mul_ofNat]
      have hcomm : esPtr + BitVec.ofNat 64 E.elemSize + BitVec.ofNat 64 (E.elemSize * first) =
          (esPtr + BitVec.ofNat 64 (E.elemSize * first)) + BitVec.ofNat 64 E.elemSize := by bv_omega
      rw [hcomm, bv64_elem_ptr_add_step]
    rw [hsub, hnot_gt, hp1, bv64_mul_ofNat]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact qsort_block115_leftScan_wp E hPerm hSp haf hfl hlb hb_len hlen64' hbnd' hsz64 hpiv hL hR h14
      (fun cur' first' last' vD8' hff' hfl' hll' hPerm' hSp' hpiv' hL' hR' =>
        ih cur' first' last' vD8' (by omega) (by omega) hfl' (by omega) hPerm' hSp' hpiv' hL' hR')

/-! ### Block 108 Post-Store Dispatch (`108 → {125, 109 → {125, 110..114}}`) -/

private theorem qsort_block108_after_store_wp {F : SepProp} {cur : List α}
    {a b pivotIdx : Nat} {vB0 vD8 : BitVec 64}
    (hPerm : cur.Perm rows)
    (hap : a ≤ pivotIdx) (hpb : pivotIdx < b) (hb_len : b ≤ cur.length)
    (hlen64 : cur.length < 2 ^ 64) (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (h125 :
      (a = 0 ∨ ∃ (ha1 : 1 ≤ a), E.lt (cur[a - 1]'(by omega)) (cur[pivotIdx]'(by omega)) = true) →
      (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
        ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
        ptsToU64 (sp1 + 0xb0#64) .full vB0 ∗
        ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗
        ptsToU64 (sp1 + 0xd8#64) .full vD8 ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 125
          [.int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (BitVec.ofNat 64 (E.elemSize * pivotIdx)),
           .int .w64 (BitVec.ofNat 64 a), .int .w64 esPtr, .int .w64 cmpAddr])
    (h14 : ∀ (cur' : List α) (pivotEnd : Nat) (vD8' : BitVec 64) (ha1 : 1 ≤ a),
      E.lt (cur[a - 1]'(by omega)) (cur[pivotIdx]'(by omega)) = false →
      a ≤ pivotEnd → pivotEnd < b → SlicePerm cur cur' a b →
      (∀ k (hk : k < cur'.length), a ≤ k → k ≤ pivotEnd →
        E.le (cur'[k]'hk) (cur[pivotIdx]'(by omega))) →
      (∀ k (hk : k < cur'.length), pivotEnd < k → k < b →
        E.le (cur[pivotIdx]'(by omega)) (cur'[k]'hk)) →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
        ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
        ptsToU64 (sp1 + 0xb0#64) .full vB0 ∗
        ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗
        ptsToU64 (sp1 + 0xd8#64) .full vD8' ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 14
          [.int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 (BitVec.ofNat 64 pivotEnd),
           .int .w64 esPtr, .int .w64 cmpAddr]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
      ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
      ptsToU64 (sp1 + 0xb0#64) .full vB0 ∗
      ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗
      ptsToU64 (sp1 + 0xd8#64) .full vD8 ∗ F) ⊢
      wpOps
        (progArch arm64V4Arch .erased MidProg.empty
          (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows) cfg
          (fun o _ => onExit o))
        .erased (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows)
        cfg (fun _ => sp1) (fun o _ => onExit o)
        [.pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [7, 0]]
        [.int .w64 (sp1 + 0xc8#64), .int .w64 (0#64 - BitVec.ofNat 64 E.elemSize),
         .int .w64 0#64, .int .w64 (BitVec.ofNat 64 pivotIdx * BitVec.ofNat 64 E.elemSize),
         .int .w64 cmpAddr, .int .w64 esPtr, .int .w64 (BitVec.ofNat 64 a),
         .int .w64 (BitVec.ofNat 64 E.elemSize), .int .w64 (BitVec.ofNat 64 pivotIdx)]
        (fun env' => wpTerm
          (progArch arm64V4Arch .erased MidProg.empty
            (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows) cfg
            (fun o _ => onExit o))
          .erased (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows) 108
          (QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post)
          post post (.condBr 0 125 [9, 5, 8, 7, 6] 109 [9, 5, 8, 7, 6]) env') := by
  prog_pure_n 2; dsimp only [wpOps]
  by_cases ha0 : a = 0
  · refine qsort_condBr_true (by qsort_norm_args; subst ha0; simp) ?_
    qsort_norm_args; rw [bv64_mul_ofNat_comm]
    exact Entails.trans (by sep_perm) (h125 (Or.inl ha0))
  · have ha1 : 1 ≤ a := by omega
    have hsz64 : E.elemSize < 2 ^ 64 := elemSize_lt64_of_ge2 E (by omega) hbnd
    refine qsort_condBr_false (by qsort_norm_args; rw [bv64_ofNat_eq_iff (by omega) (by decide)]; simp [ha0]) ?_
    qsort_norm_args; rw [bv64_mul_ofNat_comm]
    refine qsort_enter_lt (by decide) rfl rfl ?_
    prog_pure_n 6
    have harg0 :
        esPtr + (BitVec.ofNat 64 a - 1#64) * BitVec.ofNat 64 E.elemSize =
          esPtr + BitVec.ofNat 64 (E.elemSize * (a - 1)) := by
      rw [bv64_ofNat_sub_one ha1 (by omega), bv64_mul_ofNat_comm]
    refine wpOps_qsortCmp E (cur := cur) (i := a - 1) (j := pivotIdx)
      (F := ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
            ptsToU64 (sp1 + 0xb0#64) .full vB0 ∗
            ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗
            ptsToU64 (sp1 + 0xd8#64) .full vD8 ∗ F)
      rfl (by qsort_norm_args; rw [harg0]) hPerm (by omega) (by omega) hbnd (by sep_perm) ?_
    intro ret hret
    prog_pure_n 4; dsimp only [wpOps]
    cases hcmp : E.lt (cur[a - 1]'(by omega)) (cur[pivotIdx]'(by omega))
    · refine qsort_condBr_false (by qsort_norm_args; rw [bv64_and_bit31_ne_zero, hret, hcmp]) ?_
      qsort_norm_args
      refine qsort_enter_lt (by decide) rfl rfl ?_
      prog_pure_n 3; prog_load; prog_pure_n 2; dsimp only [wpOps]
      refine qsort_condBr_false ?_ ?_
      · qsort_norm_args
        rw [bv64_ofNat_eq_iff hsz64 (by decide)]
        have hne : E.elemSize ≠ 0 := by have := E.elemSize_pos; omega
        simp [hne]
      · qsort_norm_args; rw [bv64_mul_ofNat_comm]
        refine qsort_enter_lt (by decide) rfl rfl ?_
        prog_pure_n 1; dsimp only [wpOps]
        refine qsort_br ?_; qsort_norm_args
        refine Entails.trans (by rw [← rowsBytesSwapPrefix_zero E cur pivotIdx a]; sep_perm)
          (qsort_block112_swap_wp E (cur := cur) (pivotIdx := pivotIdx) (a := a) (k := 0)
            (F := cmpRes ∗
                  ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
                  ptsToU64 (sp1 + 0xb0#64) .full vB0 ∗
                  ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗
                  ptsToU64 (sp1 + 0xd8#64) .full vD8 ∗ F)
            (by omega) (by omega) E.elemSize_pos hsz64 ?_)
        refine qsort_enter_lt (by decide) rfl rfl ?_
        prog_pure_n 1; prog_load; dsimp only [wpOps]
        refine qsort_br ?_; qsort_norm_args
        let cur1 := listSwap cur pivotIdx a
        let piv := cur[pivotIdx]'(by omega)
        have hSp1 : SlicePerm cur cur1 a b :=
          SlicePerm.of_listSwap hap hpb (Nat.le_refl _) (by omega) hb_len
        have hpiv1 : cur1[a]'(by simp [cur1]; omega) = piv := by
          change (listSwap cur pivotIdx a)[a]'(by simp; omega) = piv
          rw [listSwap_getElem cur (i := pivotIdx) (j := a) (k := a) (by omega) (by omega) (by omega)]
          simp [piv]
        have hL1 : ∀ k (hk : k < cur1.length), a ≤ k → k ≤ a → E.le (cur1[k]'hk) piv := by
          intro k hk h1 h2
          have hka : k = a := by omega
          subst hka; rw [hpiv1]; exact E.le_refl piv
        refine Entails.trans (by sep_perm)
          (qsort_block114_loop_wp E (cur0 := cur) (piv := piv) (a := a) (b := b)
            (F := ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
                  ptsToU64 (sp1 + 0xb0#64) .full vB0 ∗ F)
            hb_len hlen64 hbnd hsz64
            (fun cur' pivotEnd vD8' ha_le h_lt hsp' hlo' hhi' =>
              Entails.trans (by sep_perm)
                (h14 cur' pivotEnd vD8' ha1 hcmp ha_le h_lt hsp' hlo' hhi'))
            (b - a) cur1 a b vD8 (Nat.le_refl _) (Nat.le_refl _) (by omega) (Nat.le_refl _)
            ((listSwap_perm cur pivotIdx a).trans hPerm) hSp1 hpiv1 hL1 (fun _ _ _ _ => by omega))
    · refine qsort_condBr_true (by qsort_norm_args; rw [bv64_and_bit31_ne_zero, hret, hcmp]) ?_
      qsort_norm_args
      exact Entails.trans (by sep_perm) (h125 (Or.inr ⟨ha1, hcmp⟩))

end PartitionLeftBlocks

/-! ### Public Region 3 Theorems (`blocks 108..124`) -/

/--
Region 3 (`blocks 108..124`, `+0x758..+0x85c`) of `qsortBodyFn`: left-guard dispatch and
`partitionLeft` (no `AllDistinct` assumption; supports duplicate elements under `QsortElem`).

- **Entry**: block `108` with `[pivotIdx, E.elemSize, a, esPtr, cmpAddr]` and uninitialized
  scratch slot `sp1 + 0xc8`.
- **Exit 1 (block `125`, `partitionRight`)**: when `a = 0` or `E.lt cur[a - 1] cur[pivotIdx] = true`,
  with `cur` and `vD8` preserved unchanged and `sp1 + 0xc8` holding `-E.elemSize`.
- **Exit 2 (block `14`, PDQ main-loop advance to `[pivotEnd + 1, b)`)**: when `1 ≤ a` and
  `E.lt cur[a - 1] cur[pivotIdx] = false`, with `SlicePerm cur cur' a b`, `a ≤ pivotEnd < b`,
  all elements in `[a, pivotEnd]` `≤ cur[pivotIdx]`, and all elements in `(pivotEnd, b)`
  `≥ cur[pivotIdx]` (ready for `GlobalPartitionInv.advance_left_of_guard`).
-/
public theorem qsort_partitionLeft_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes F : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp}
    {a b pivotIdx : Nat} {vB0 vD8 : BitVec 64}
    (hPerm : cur.Perm rows)
    (hap : a ≤ pivotIdx) (hpb : pivotIdx < b) (hb_len : b ≤ cur.length)
    (hlen64 : cur.length < 2 ^ 64)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (h125 :
      (a = 0 ∨ ∃ (ha1 : 1 ≤ a), E.lt (cur[a - 1]'(by omega)) (cur[pivotIdx]'(by omega)) = true) →
      (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
        ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
        ptsToU64 (sp1 + 0xb0#64) .full vB0 ∗
        ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗
        ptsToU64 (sp1 + 0xd8#64) .full vD8 ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 125
          [.int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (BitVec.ofNat 64 (E.elemSize * pivotIdx)),
           .int .w64 (BitVec.ofNat 64 a),
           .int .w64 esPtr,
           .int .w64 cmpAddr])
    (h14 : ∀ (cur' : List α) (pivotEnd : Nat) (vD8' : BitVec 64) (ha1 : 1 ≤ a),
      E.lt (cur[a - 1]'(by omega)) (cur[pivotIdx]'(by omega)) = false →
      a ≤ pivotEnd → pivotEnd < b → SlicePerm cur cur' a b →
      (∀ k (hk : k < cur'.length), a ≤ k → k ≤ pivotEnd →
        E.le (cur'[k]'hk) (cur[pivotIdx]'(by omega))) →
      (∀ k (hk : k < cur'.length), pivotEnd < k → k < b →
        E.le (cur[pivotIdx]'(by omega)) (cur'[k]'hk)) →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
        ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
        ptsToU64 (sp1 + 0xb0#64) .full vB0 ∗
        ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗
        ptsToU64 (sp1 + 0xd8#64) .full vD8' ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 14
          [.int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (BitVec.ofNat 64 pivotEnd),
           .int .w64 esPtr,
           .int .w64 cmpAddr]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
      ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
      ptsToU64 (sp1 + 0xb0#64) .full vB0 ∗
      ptsToUninit (sp1 + 0xc8#64) 8 ∗
      ptsToU64 (sp1 + 0xd8#64) .full vD8 ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 108
        [.int .w64 (BitVec.ofNat 64 pivotIdx),
         .int .w64 (BitVec.ofNat 64 E.elemSize),
         .int .w64 (BitVec.ofNat 64 a),
         .int .w64 esPtr,
         .int .w64 cmpAddr] := by
  refine qsort_enter_lt (by decide) rfl rfl ?_
  prog_pure_n 4
  prog_store
  exact Entails.trans (by sep_perm)
    (qsort_block108_after_store_wp E hPerm hap hpb hb_len hlen64 hbnd h125 h14)

/-- Variant of `qsort_partitionLeft_wp` when `sp1 + 0xc8` initially holds a `ptsToU64` value. -/
public theorem qsort_partitionLeft_wp_u64 {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes F : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp}
    {a b pivotIdx : Nat} {vB0 vC8 vD8 : BitVec 64}
    (hPerm : cur.Perm rows)
    (hap : a ≤ pivotIdx) (hpb : pivotIdx < b) (hb_len : b ≤ cur.length)
    (hlen64 : cur.length < 2 ^ 64)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (h125 :
      (a = 0 ∨ ∃ (ha1 : 1 ≤ a), E.lt (cur[a - 1]'(by omega)) (cur[pivotIdx]'(by omega)) = true) →
      (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
        ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
        ptsToU64 (sp1 + 0xb0#64) .full vB0 ∗
        ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗
        ptsToU64 (sp1 + 0xd8#64) .full vD8 ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 125
          [.int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (BitVec.ofNat 64 (E.elemSize * pivotIdx)),
           .int .w64 (BitVec.ofNat 64 a),
           .int .w64 esPtr,
           .int .w64 cmpAddr])
    (h14 : ∀ (cur' : List α) (pivotEnd : Nat) (vD8' : BitVec 64) (ha1 : 1 ≤ a),
      E.lt (cur[a - 1]'(by omega)) (cur[pivotIdx]'(by omega)) = false →
      a ≤ pivotEnd → pivotEnd < b → SlicePerm cur cur' a b →
      (∀ k (hk : k < cur'.length), a ≤ k → k ≤ pivotEnd →
        E.le (cur'[k]'hk) (cur[pivotIdx]'(by omega))) →
      (∀ k (hk : k < cur'.length), pivotEnd < k → k < b →
        E.le (cur[pivotIdx]'(by omega)) (cur'[k]'hk)) →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
        ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
        ptsToU64 (sp1 + 0xb0#64) .full vB0 ∗
        ptsToU64 (sp1 + 0xc8#64) .full (0#64 - BitVec.ofNat 64 E.elemSize) ∗
        ptsToU64 (sp1 + 0xd8#64) .full vD8' ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 14
          [.int .w64 (BitVec.ofNat 64 E.elemSize),
           .int .w64 (BitVec.ofNat 64 pivotEnd),
           .int .w64 esPtr,
           .int .w64 cmpAddr]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
      ptsToU64 (sp1 + 0x90#64) .full (BitVec.ofNat 64 b) ∗
      ptsToU64 (sp1 + 0xb0#64) .full vB0 ∗
      ptsToU64 (sp1 + 0xc8#64) .full vC8 ∗
      ptsToU64 (sp1 + 0xd8#64) .full vD8 ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post 108
        [.int .w64 (BitVec.ofNat 64 pivotIdx),
         .int .w64 (BitVec.ofNat 64 E.elemSize),
         .int .w64 (BitVec.ofNat 64 a),
         .int .w64 esPtr,
         .int .w64 cmpAddr] := by
  refine qsort_enter_lt (by decide) rfl rfl ?_
  prog_pure_n 4
  prog_store
  exact Entails.trans (by sep_perm)
    (qsort_block108_after_store_wp E hPerm hap hpb hb_len hlen64 hbnd h125 h14)

end VerifiedLibraries.Musl
