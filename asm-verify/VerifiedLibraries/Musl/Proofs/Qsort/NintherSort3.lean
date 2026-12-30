/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Qsort.Swap
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics

/-!
# Ninther `sort3` Chains for `qsort` (`VerifiedLibraries.Musl.Proofs.Qsort.NintherSort3`)

Shared Ninther arithmetic/stepping helpers and ProofLib V5 Tier 0 (`MidProg`)
continuation-passing proofs for the first two inner `sort3` networks in `qsortBodyFn`
(blocks `19..53`):

- `qsort_ninther_b19_wp`: `sort3(i₁ - 1, i₁, i₁ + 1)` (`B19 → B37`)
- `qsort_ninther_b37_wp`: `sort3(i₂ - 1, i₂, i₂ + 1)` (`B37 → B54`)

Because `qsort` functional correctness only requires preserving `SlicePerm cur cur' a b`
across pivot selection, all swap counts are carried as opaque `BitVec 64` values and every
dead `elemSize == 0` branch is pruned via `E.elemSize_pos`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure VerifiedLibraries.Musl.Generated.QsortBodyV4

/-! ### Pure Arithmetic Helpers for Ninther Indices & Swap Loops -/

public theorem ninther_elemSize_lt_pow64 {α : Type} (E : QsortElem α) {cur : List α} {a b : Nat}
    {esPtr : BitVec 64}
    (hLen25 : 25 ≤ b - a) (hb : b ≤ cur.length)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64) :
    E.elemSize < 2 ^ 64 := by
  have hcur : 25 ≤ cur.length := by omega
  have hmul : E.elemSize * 25 ≤ E.elemSize * cur.length := Nat.mul_le_mul_left E.elemSize hcur
  omega

public theorem ninther_elemSize_bv_ne_zero {α : Type} (E : QsortElem α) {cur : List α} {a b : Nat}
    {esPtr : BitVec 64}
    (hLen25 : 25 ≤ b - a) (hb : b ≤ cur.length)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64) :
    BitVec.ofNat 64 E.elemSize ≠ 0#64 := by
  have hpos := E.elemSize_pos
  have hlt := ninther_elemSize_lt_pow64 E hLen25 hb hbnd
  intro h
  have h0 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h0
  omega

public theorem bv64_ofNat_sub_one {n : Nat} (h1 : 1 ≤ n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
    show n - 1 < 2 ^ 64 by omega, Nat.mod_eq_of_lt]
  omega

public theorem bv64_ofNat_add_one (n : Nat) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, Nat.add_mod]

public theorem bv64_ofNat_add_ofNat (m n : Nat) :
    BitVec.ofNat 64 m + BitVec.ofNat 64 n = BitVec.ofNat 64 (m + n) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

public theorem bv64_ofNat_sub_ofNat {m n : Nat} (hmn : n ≤ m) (hm : m < 2 ^ 64) :
    BitVec.ofNat 64 m - BitVec.ofNat 64 n = BitVec.ofNat 64 (m - n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm,
    show n < 2 ^ 64 by omega, show m - n < 2 ^ 64 by omega, Nat.mod_eq_of_lt]
  omega

public theorem bv64_lshr2_ofNat {n : Nat} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> (2 : Nat) = BitVec.ofNat 64 (n / 4) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    show n / 4 < 2 ^ 64 by omega, Nat.mod_eq_of_lt, Nat.shiftRight_eq_div_pow]

public theorem bv64_shl1_ofNat {n : Nat} (hn : 2 * n < 2 ^ 64) :
    BitVec.ofNat 64 n <<< (1 : Nat) = BitVec.ofNat 64 (2 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    show n < 2 ^ 64 by omega, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt]
  omega

public theorem bv64_elem_addr_step (esPtr : BitVec 64) (s i k : Nat) :
    esPtr + BitVec.ofNat 64 (s * i + k) + 1#64 = esPtr + BitVec.ofNat 64 (s * i + (k + 1)) := by
  rw [BitVec.add_assoc, bv64_ofNat_add_one]
  rfl

public theorem elem_byte_off_lt {s len i k : Nat} (hi : i < len) (hk : k < s) :
    s * i + k < s * len := by
  have h1 : s * i + k < s * (i + 1) := by rw [Nat.mul_succ]; omega
  exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left s hi)

public theorem bv64_sub_one_eq_zero_iff {r : Nat} (hr : 1 ≤ r) (hlt : r < 2 ^ 64) :
    (BitVec.ofNat 64 r - 1#64 == 0#64) = decide (r = 1) := by
  rw [bv64_ofNat_sub_one hr hlt]
  by_cases h1 : r = 1
  · subst h1; decide
  · simp only [h1, decide_false]
    have hne : BitVec.ofNat 64 (r - 1) ≠ 0#64 := by
      intro heq
      have h0 := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, show r - 1 < 2 ^ 64 by omega, Nat.mod_eq_of_lt] at h0
      omega
    exact beq_false_of_ne hne

public theorem bv64_add_one_ne_iff {k s : Nat} (hk : k < s) (hs : s < 2 ^ 64) :
    (BitVec.ofNat 64 s != BitVec.ofNat 64 k + 1#64) = decide (k + 1 < s) := by
  rw [bv64_ofNat_add_one]
  by_cases hlt : k + 1 < s
  · simp only [hlt, decide_true, bne_iff_ne]
    intro heq
    have h0 := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs,
      show k + 1 < 2 ^ 64 by omega, Nat.mod_eq_of_lt] at h0
    omega
  · have heq : k + 1 = s := by omega
    subst heq; simp

public theorem bv64_sub_neg_elem_ptr (esPtr : BitVec 64) (s i : Nat) (hi : 1 ≤ i) :
    esPtr + BitVec.ofNat 64 (s * i) + (0#64 - BitVec.ofNat 64 s) =
      esPtr + BitVec.ofNat 64 (s * (i - 1)) := by
  have hsub : esPtr + BitVec.ofNat 64 (s * i) + (0#64 - BitVec.ofNat 64 s) =
      (esPtr + BitVec.ofNat 64 (s * i)) - BitVec.ofNat 64 s := by
    rw [BitVec.zero_sub, ← BitVec.sub_eq_add_neg]
  rw [hsub, bv64_elem_ptr_sub_step esPtr s i hi]

public theorem bv64_or_zero_left (v : BitVec 64) : (0#64 ||| v) = v := by
  apply BitVec.eq_of_toNat_eq; simp

public theorem bv64_add_mul_comm (esPtr : BitVec 64) (s i : Nat) :
    esPtr + BitVec.ofNat 64 i * BitVec.ofNat 64 s = esPtr + BitVec.ofNat 64 (s * i) := by
  rw [bv64_mul_ofNat_comm]

/-! ### Fast O(1) Block Entry Avoiding `patchExitRet` Reduction -/

public theorem qsortWpBlk_enter {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {Pre : SepProp}
    {blkId : BlockId} {args revArgs : List Val} {blk : V4Block}
    (hk : blkId < 260)
    (hBlk : qsortBody_l2.blocks[blkId]? = some blk)
    (hRev : args.reverse = revArgs)
    (hNext : Pre ⊢
      wpOps (progArch arm64V4Arch .erased MidProg.empty
        (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows) cfg
        (fun o _ => onExit o)) .erased
        (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows) cfg
        (fun _ => sp1) (fun o _ => onExit o) blk.ops revArgs
        (fun env' => wpTerm (progArch arm64V4Arch .erased MidProg.empty
          (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows) cfg
          (fun o _ => onExit o)) .erased
          (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows) blkId
          (QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post)
          post post blk.term env')) :
    Pre ⊢ QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
      blkId args :=
  wpBlockTerm_enter_erased_eq
    (A := progArch arm64V4Arch .erased MidProg.empty
      (qsortBodyEnvCtx E esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows) cfg
      (fun o _ => onExit o))
    ((qsortBodyFn_block_lt hk).trans hBlk) hRev hNext

macro "qsort_enter" : tactic =>
  `(tactic| (refine qsortWpBlk_enter _ (by decide) rfl rfl ?_; dsimp only [V4Block.ops, V4Block.term]))

macro "qsort_steps" : tactic =>
  `(tactic| (repeat (first | prog_pure | prog_load | prog_store)))

public theorem qsort_br {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {blkId tBlk : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {tArgs : List VarId} {env tVs : List Val}
    {Pre : SepProp}
    (hArgs : envGetList env tArgs = tVs)
    (hNext : Pre ⊢ jump tBlk tVs) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit [] env
      (fun env' => wpTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext blkId
        jump post tailPost (.br tBlk tArgs) env') := by
  dsimp only [wpOps]
  exact ProofLib.V4.Tactics.wpTerm_br_erased
    (A := progArch arm64V4Arch .erased P ext cfg onExit) (by rw [hArgs]; exact hNext)

public theorem qsort_condBr_true {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {blkId tBlk eBlk : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {cond : VarId} {tArgs eArgs : List VarId}
    {env tVs : List Val} {Pre : SepProp}
    (hCond : (envGet env cond).asBool = true)
    (hArgs : envGetList env tArgs = tVs)
    (hNext : Pre ⊢ jump tBlk tVs) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit [] env
      (fun env' => wpTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext blkId
        jump post tailPost (.condBr cond tBlk tArgs eBlk eArgs) env') := by
  dsimp only [wpOps]
  exact ProofLib.V4.Tactics.wpTerm_condBr_true_erased
    (A := progArch arm64V4Arch .erased P ext cfg onExit) hCond (by rw [hArgs]; exact hNext)

public theorem qsort_condBr_false {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {blkId tBlk eBlk : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {cond : VarId} {tArgs eArgs : List VarId}
    {env eVs : List Val} {Pre : SepProp}
    (hCond : (envGet env cond).asBool = false)
    (hArgs : envGetList env eArgs = eVs)
    (hNext : Pre ⊢ jump eBlk eVs) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit [] env
      (fun env' => wpTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext blkId
        jump post tailPost (.condBr cond tBlk tArgs eBlk eArgs) env') := by
  dsimp only [wpOps]
  exact ProofLib.V4.Tactics.wpTerm_condBr_false_erased
    (A := progArch arm64V4Arch .erased P ext cfg onExit) hCond (by rw [hArgs]; exact hNext)

public theorem qsort_condBr_split {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {blkId tBlk eBlk : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {cond : VarId} {tArgs eArgs : List VarId}
    {env tVs eVs : List Val} {b : Bool} {Pre : SepProp}
    (hCond : (envGet env cond).asBool = b)
    (hTArgs : envGetList env tArgs = tVs)
    (hEArgs : envGetList env eArgs = eVs)
    (hT : b = true → Pre ⊢ jump tBlk tVs)
    (hE : b = false → Pre ⊢ jump eBlk eVs) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit [] env
      (fun env' => wpTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext blkId
        jump post tailPost (.condBr cond tBlk tArgs eBlk eArgs) env') := by
  cases hb : b with
  | true => exact qsort_condBr_true (hCond.trans hb) hTArgs (hT hb)
  | false => exact qsort_condBr_false (hCond.trans hb) hEArgs (hE hb)

macro "qsort_br_step" : tactic =>
  `(tactic| (
    refine qsort_br rfl ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]))

macro "qsort_cond_false" h:term : tactic =>
  `(tactic| (
    refine qsort_condBr_false ($h) rfl ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]))

macro "qsort_cond_true" h:term : tactic =>
  `(tactic| (
    refine qsort_condBr_true ($h) rfl ?_
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]))

macro "qsort_cond_split" : tactic =>
  `(tactic| (
    refine qsort_condBr_split rfl rfl rfl (fun _ => ?_) (fun _ => ?_) <;>
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]))

/-- Reusable body for any Pattern-A countdown byte-swap loop block (`rem` from `elemSize` down to `1`). -/
macro "qsort_swap_step_a" "(" E:term "," esPtr:term "," cur:term "," i:term "," j:term ","
    hi:term "," hj:term "," r:term "," ih:term "," hCont:term ")" : tactic =>
  `(tactic| (
    let k := ($E).elemSize - ($r + 1)
    have hk : k < ($E).elemSize := by omega
    have hOffJ : ($E).elemSize * ($j) + k < (rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k).length := by
      rw [rowsBytesSwapPrefix_length]; exact elem_byte_off_lt ($hj) hk
    have hOffI : ($E).elemSize * ($i) + k < (rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k).length := by
      rw [rowsBytesSwapPrefix_length]; exact elem_byte_off_lt ($hi) hk
    qsort_enter
    refine wpOps_load_rows_u8 (esPtr := $esPtr) (bs := rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k)
      (off := ($E).elemSize * ($j) + k) rfl hOffJ (by sep_perm) ?_
    refine wpOps_load_rows_u8 (esPtr := $esPtr) (bs := rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k)
      (off := ($E).elemSize * ($i) + k) rfl hOffI (by sep_perm) ?_
    prog_pure_n 4
    refine wpOps_store_rows_u8 (esPtr := $esPtr) (bs := rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k)
      (off := ($E).elemSize * ($i) + k)
      (b := (rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k)[($E).elemSize * ($j) + k]'hOffJ)
      rfl rfl hOffI (by sep_perm) ?_
    prog_pure_n 2
    have hOffJ' : ($E).elemSize * ($j) + k <
        ((rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k).set (($E).elemSize * ($i) + k)
          ((rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k)[($E).elemSize * ($j) + k]'hOffJ)).length := by
      simpa using hOffJ
    refine wpOps_store_rows_u8 (esPtr := $esPtr)
      (bs := (rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k).set (($E).elemSize * ($i) + k)
        ((rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k)[($E).elemSize * ($j) + k]'hOffJ))
      (off := ($E).elemSize * ($j) + k)
      (b := (rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k)[($E).elemSize * ($i) + k]'hOffI)
      rfl rfl hOffJ' (by sep_perm) ?_
    rw [ptsTo_swap_byte_step ($E) ($esPtr) ($cur) ($hi) ($hj) hk]
    prog_pure_n 1
    have hSub : BitVec.ofNat 64 ($r + 1) - 1#64 = BitVec.ofNat 64 ($r) :=
      bv64_ofNat_sub_one (by omega) (by omega)
    rw [hSub]
    by_cases hr0 : ($r) = 0
    · have hk1 : k + 1 = ($E).elemSize := by omega
      rw [hk1, rowsBytesSwapPrefix_full]
      exact qsort_condBr_false (by simp [envGet, Val.asBool, hr0]) rfl ($hCont)
    · have hk1 : k + 1 = ($E).elemSize - ($r) := by omega
      have hne : BitVec.ofNat 64 ($r + 1) ≠ 1#64 := by
        intro heq
        have h0 := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, show ($r) + 1 < 2 ^ 64 by omega, Nat.mod_eq_of_lt] at h0
        omega
      refine qsort_condBr_true (by simp [envGet, Val.asBool, hne]) rfl ?_
      rw [bv64_elem_addr_step, bv64_elem_addr_step, hk1]
      exact ($ih) (by omega) (by omega)))

/-- Reusable body for any Pattern-B ascending-index byte-swap loop block (`k` from `0` to `elemSize`). -/
macro "qsort_swap_step_b" "(" E:term "," esPtr:term "," cur:term "," i:term "," j:term ","
    hi:term "," hj:term "," r:term "," ih:term "," hCont:term ")" : tactic =>
  `(tactic| (
    let k := ($E).elemSize - ($r + 1)
    have hk : k < ($E).elemSize := by omega
    have hOffJ : ($E).elemSize * ($j) + k < (rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k).length := by
      rw [rowsBytesSwapPrefix_length]; exact elem_byte_off_lt ($hj) hk
    have hOffI : ($E).elemSize * ($i) + k < (rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k).length := by
      rw [rowsBytesSwapPrefix_length]; exact elem_byte_off_lt ($hi) hk
    qsort_enter
    prog_pure_n 1
    refine wpOps_load_rows_u8 (esPtr := $esPtr) (bs := rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k)
      (off := ($E).elemSize * ($j) + k) (by simp [envGet, Val.as64, bv64_elem_byte_addr]) hOffJ
      (by sep_perm) ?_
    prog_pure_n 1
    refine wpOps_load_rows_u8 (esPtr := $esPtr) (bs := rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k)
      (off := ($E).elemSize * ($i) + k) (by simp [envGet, Val.as64, bv64_elem_byte_addr]) hOffI
      (by sep_perm) ?_
    prog_pure_n 1
    refine wpOps_store_rows_u8 (esPtr := $esPtr) (bs := rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k)
      (off := ($E).elemSize * ($i) + k)
      (b := (rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k)[($E).elemSize * ($j) + k]'hOffJ)
      (by simp [envGet, Val.as64, bv64_elem_byte_addr]) rfl hOffI (by sep_perm) ?_
    prog_pure_n 1
    have hOffJ' : ($E).elemSize * ($j) + k <
        ((rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k).set (($E).elemSize * ($i) + k)
          ((rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k)[($E).elemSize * ($j) + k]'hOffJ)).length := by
      simpa using hOffJ
    refine wpOps_store_rows_u8 (esPtr := $esPtr)
      (bs := (rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k).set (($E).elemSize * ($i) + k)
        ((rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k)[($E).elemSize * ($j) + k]'hOffJ))
      (off := ($E).elemSize * ($j) + k)
      (b := (rowsBytesSwapPrefix ($E) ($cur) ($i) ($j) k)[($E).elemSize * ($i) + k]'hOffI)
      (by simp [envGet, Val.as64, bv64_elem_byte_addr]) rfl hOffJ' (by sep_perm) ?_
    rw [ptsTo_swap_byte_step ($E) ($esPtr) ($cur) ($hi) ($hj) hk]
    prog_pure_n 3
    rw [bv64_ofNat_add_one]
    by_cases hr0 : ($r) = 0
    · have hk1 : k + 1 = ($E).elemSize := by omega
      rw [hk1, rowsBytesSwapPrefix_full]
      exact qsort_condBr_false (by simp [envGet, Val.asBool]) rfl ($hCont)
    · have hk1 : k + 1 = ($E).elemSize - ($r) := by omega
      have hne : BitVec.ofNat 64 ($E).elemSize ≠ BitVec.ofNat 64 (k + 1) := by
        intro heq
        have h0 := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, show ($E).elemSize < 2 ^ 64 by omega,
          show k + 1 < 2 ^ 64 by omega, Nat.mod_eq_of_lt] at h0
        omega
      refine qsort_condBr_true (by simp [envGet, Val.asBool, hne]) rfl ?_
      rw [hk1]
      exact ($ih) (by omega) (by omega)))

/-! ### Stage 1 (`B19 → B37`): `sort3(i₁ - 1, i₁, i₁ + 1)` -/

private theorem qsort_ninther_b21_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {a b i j : Nat} {v1 v2 v3 v4 v5 v6 v7 : BitVec 64}
    (hLen25 : 25 ≤ b - a) (hb : b ≤ cur.length)
    (hi : i < cur.length) (hj : j < cur.length)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (hCont :
      (ptsTo esPtr .full (E.rowsBytes (listSwap cur i j)) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          22 [.int .w64 v1, .int .w64 v2, .int .w64 v3, .int .w64 v4,
              .int .w64 v5, .int .w64 v6, .int .w64 v7]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
        21 [.int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i)),
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j)),
            .int .w64 (BitVec.ofNat 64 E.elemSize),
            .int .w64 v1, .int .w64 v2, .int .w64 v3, .int .w64 v4,
            .int .w64 v5, .int .w64 v6, .int .w64 v7] := by
  have hsLt : E.elemSize < 2 ^ 64 := ninther_elemSize_lt_pow64 E hLen25 hb hbnd
  have hLoop : ∀ (rem : Nat), 1 ≤ rem → rem ≤ E.elemSize →
      let k := E.elemSize - rem
      (ptsTo esPtr .full (rowsBytesSwapPrefix E cur i j k) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          21 [.int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i + k)),
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j + k)),
              .int .w64 (BitVec.ofNat 64 rem),
              .int .w64 v1, .int .w64 v2, .int .w64 v3, .int .w64 v4,
              .int .w64 v5, .int .w64 v6, .int .w64 v7] := by
    intro rem; induction rem with
    | zero => intro h1; omega
    | succ r ih => intro _ hle; dsimp only; qsort_swap_step_a (E, esPtr, cur, i, j, hi, hj, r, ih, hCont)
  simpa only [Nat.sub_self, Nat.add_zero, rowsBytesSwapPrefix_zero] using
    hLoop E.elemSize E.elemSize_pos (Nat.le_refl _)

private theorem qsort_ninther_b29_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {a b i j : Nat} {v1 v2 v3 v4 v5 v6 v7 v8 : BitVec 64}
    (hLen25 : 25 ≤ b - a) (hb : b ≤ cur.length)
    (hi : i < cur.length) (hj : j < cur.length)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (hCont :
      (ptsTo esPtr .full (E.rowsBytes (listSwap cur i j)) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          30 [.int .w64 v1, .int .w64 v2, .int .w64 v3, .int .w64 v4,
              .int .w64 v5, .int .w64 v6, .int .w64 v7, .int .w64 v8]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
        29 [.int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j)),
            .int .w64 (BitVec.ofNat 64 E.elemSize),
            .int .w64 v1, .int .w64 v2, .int .w64 v3, .int .w64 v4,
            .int .w64 v5, .int .w64 v6, .int .w64 v7,
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i)), .int .w64 v8] := by
  have hsLt : E.elemSize < 2 ^ 64 := ninther_elemSize_lt_pow64 E hLen25 hb hbnd
  have hLoop : ∀ (rem : Nat), 1 ≤ rem → rem ≤ E.elemSize →
      let k := E.elemSize - rem
      (ptsTo esPtr .full (rowsBytesSwapPrefix E cur i j k) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          29 [.int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j + k)),
              .int .w64 (BitVec.ofNat 64 rem),
              .int .w64 v1, .int .w64 v2, .int .w64 v3, .int .w64 v4,
              .int .w64 v5, .int .w64 v6, .int .w64 v7,
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i + k)), .int .w64 v8] := by
    intro rem; induction rem with
    | zero => intro h1; omega
    | succ r ih => intro _ hle; dsimp only; qsort_swap_step_a (E, esPtr, cur, i, j, hi, hj, r, ih, hCont)
  simpa only [Nat.sub_self, Nat.add_zero, rowsBytesSwapPrefix_zero] using
    hLoop E.elemSize E.elemSize_pos (Nat.le_refl _)

private theorem qsort_ninther_b34_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {a b i j : Nat} {v1 v2 v3 v4 v5 v6 : BitVec 64}
    (hLen25 : 25 ≤ b - a) (hb : b ≤ cur.length)
    (hi : i < cur.length) (hj : j < cur.length)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (hCont :
      (ptsTo esPtr .full (E.rowsBytes (listSwap cur i j)) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          35 [.int .w64 v1, .int .w64 v2, .int .w64 v3,
              .int .w64 v4, .int .w64 v5, .int .w64 v6]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
        34 [.int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i)),
            .int .w64 (BitVec.ofNat 64 E.elemSize),
            .int .w64 v1, .int .w64 v2, .int .w64 v3, .int .w64 v4, .int .w64 v5,
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j)), .int .w64 v6] := by
  have hsLt : E.elemSize < 2 ^ 64 := ninther_elemSize_lt_pow64 E hLen25 hb hbnd
  have hLoop : ∀ (rem : Nat), 1 ≤ rem → rem ≤ E.elemSize →
      let k := E.elemSize - rem
      (ptsTo esPtr .full (rowsBytesSwapPrefix E cur i j k) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          34 [.int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i + k)),
              .int .w64 (BitVec.ofNat 64 rem),
              .int .w64 v1, .int .w64 v2, .int .w64 v3, .int .w64 v4, .int .w64 v5,
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j + k)), .int .w64 v6] := by
    intro rem; induction rem with
    | zero => intro h1; omega
    | succ r ih => intro _ hle; dsimp only; qsort_swap_step_a (E, esPtr, cur, i, j, hi, hj, r, ih, hCont)
  simpa only [Nat.sub_self, Nat.add_zero, rowsBytesSwapPrefix_zero] using
    hLoop E.elemSize E.elemSize_pos (Nat.le_refl _)

private theorem qsort_ninther_b33_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {a b : Nat} {swaps p3 : BitVec 64}
    (hLen25 : 25 ≤ b - a) (hb : b ≤ cur.length)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (h37 : ∀ (cur' : List α) (sw' : BitVec 64),
      SlicePerm cur cur' a b →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
       ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          37 [.int .w64 (BitVec.ofNat 64 E.elemSize),
              .int .w64 sw',
              .int .w64 (BitVec.ofNat 64 (E.elemSize * (a + (b - a) / 4))),
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + (b - a) / 4))),
              .int .w64 p3,
              .int .w64 cmpAddr]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
     ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
        33 [.int .w64 (BitVec.ofNat 64 E.elemSize),
            .int .w64 swaps,
            .int .w64 (BitVec.ofNat 64 (E.elemSize * (a + (b - a) / 4))),
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + (b - a) / 4))),
            .int .w64 p3,
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + (b - a) / 4 - 1))),
            .int .w64 cmpAddr] := by
  let i1 := a + (b - a) / 4
  have hi1 : i1 < cur.length := by omega
  have hi1m : i1 - 1 < cur.length := by omega
  qsort_enter; qsort_steps; qsort_br_step
  refine qsort_ninther_b34_wp E hLen25 hb hi1 hi1m hbnd ?_
  qsort_enter; qsort_steps; qsort_br_step
  exact h37 (listSwap cur i1 (i1 - 1)) swaps
    (SlicePerm.of_listSwap (by omega) (by omega) (by omega) (by omega) hb)

private theorem qsort_ninther_b23_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {a b : Nat} {swaps p3 : BitVec 64}
    (hPerm : cur.Perm rows) (hLen25 : 25 ≤ b - a) (hb : b ≤ cur.length)
    (hLen64 : cur.length < 2 ^ 64)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (h37 : ∀ (cur' : List α) (sw' : BitVec 64),
      SlicePerm cur cur' a b →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
       ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          37 [.int .w64 (BitVec.ofNat 64 E.elemSize),
              .int .w64 sw',
              .int .w64 (BitVec.ofNat 64 (E.elemSize * (a + (b - a) / 4))),
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + (b - a) / 4))),
              .int .w64 p3,
              .int .w64 cmpAddr]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
     ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
        23 [.int .w64 swaps,
            .int .w64 (BitVec.ofNat 64 E.elemSize),
            .int .w64 (BitVec.ofNat 64 (a + (b - a) / 4)),
            .int .w64 (BitVec.ofNat 64 (E.elemSize * (a + (b - a) / 4))),
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + (b - a) / 4))),
            .int .w64 p3,
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + (b - a) / 4 - 1))),
            .int .w64 cmpAddr] := by
  have hi1 : a + (b - a) / 4 < cur.length := by omega
  have hi1m : a + (b - a) / 4 - 1 < cur.length := by omega
  have hi1p : a + (b - a) / 4 + 1 < cur.length := by omega
  have hNe0 : BitVec.ofNat 64 E.elemSize ≠ 0#64 := ninther_elemSize_bv_ne_zero E hLen25 hb hbnd
  qsort_enter; qsort_steps
  refine wpOps_qsortCmp E (i := a + (b - a) / 4 + 1) (j := a + (b - a) / 4) (cur := cur)
    rfl (by simp [envGetList, envGet, bv64_ofNat_add_one, bv64_add_mul_comm])
    hPerm hi1p hi1 hbnd (by sep_perm) fun r1 _ => ?_
  qsort_steps; qsort_cond_split
  · -- B27: cmp(i1+1, i1) < 0 -> swap(i1+1, i1) via B28 -> B29 -> B30
    qsort_enter; qsort_steps
    qsort_cond_false (by simp [envGet, Val.asBool, hNe0])
    qsort_enter; qsort_steps; qsort_br_step
    rw [bv64_ofNat_add_one, bv64_add_mul_comm]
    refine qsort_ninther_b29_wp E hLen25 hb (i := a + (b - a) / 4 + 1) (j := a + (b - a) / 4)
      hi1p hi1 hbnd ?_
    let cur1 := listSwap cur (a + (b - a) / 4 + 1) (a + (b - a) / 4)
    have hsp1 : SlicePerm cur cur1 a b :=
      SlicePerm.of_listSwap (by omega) (by omega) (by omega) (by omega) hb
    have hPerm1 : cur1.Perm rows :=
      (listSwap_perm cur (a + (b - a) / 4 + 1) (a + (b - a) / 4)).trans hPerm
    have hb1 : b ≤ cur1.length := by simpa [cur1] using hb
    have hbnd1 : esPtr.toNat + E.elemSize * cur1.length ≤ 2 ^ 64 := by simpa [cur1] using hbnd
    qsort_enter; qsort_steps
    refine wpOps_qsortCmp E (i := a + (b - a) / 4) (j := a + (b - a) / 4 - 1) (cur := cur1)
      rfl (by simp [envGetList, envGet])
      hPerm1 (by simpa [cur1] using hi1) (by simpa [cur1] using hi1m) hbnd1
      (by sep_perm) fun r2 _ => ?_
    qsort_steps; qsort_cond_split
    · exact h37 cur1 (swaps + 1#64) hsp1
    · qsort_enter; qsort_steps; qsort_br_step
      exact qsort_ninther_b33_wp E hLen25 hb1 hbnd1 fun cur2 sw2 hsp2 =>
        h37 cur2 sw2 (hsp1.trans hsp2)
  · -- B24: cmp(i1+1, i1) >= 0 -> cmp(i1, i1-1)
    qsort_enter; qsort_steps
    refine wpOps_qsortCmp E (i := a + (b - a) / 4) (j := a + (b - a) / 4 - 1) (cur := cur)
      rfl (by simp [envGetList, envGet])
      hPerm hi1 hi1m hbnd (by sep_perm) fun r2 _ => ?_
    qsort_steps; qsort_cond_split
    · -- B32 -> B33
      qsort_enter; qsort_steps
      qsort_cond_false (by simp [envGet, Val.asBool, hNe0])
      exact qsort_ninther_b33_wp E hLen25 hb hbnd h37
    · -- B25 -> B37
      qsort_enter; qsort_steps; qsort_br_step
      exact h37 cur swaps (SlicePerm.refl cur a b)

public theorem qsort_ninther_b19_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {a b : Nat} {p3 : BitVec 64}
    (hPerm : cur.Perm rows) (hLen25 : 25 ≤ b - a) (hb : b ≤ cur.length)
    (hLen64 : cur.length < 2 ^ 64)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (h37 : ∀ (cur' : List α) (sw' : BitVec 64),
      SlicePerm cur cur' a b →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
       ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          37 [.int .w64 (BitVec.ofNat 64 E.elemSize),
              .int .w64 sw',
              .int .w64 (BitVec.ofNat 64 (E.elemSize * (a + (b - a) / 4))),
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + (b - a) / 4))),
              .int .w64 p3,
              .int .w64 cmpAddr]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
     ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
        19 [.int .w64 (BitVec.ofNat 64 E.elemSize),
            .int .w64 (BitVec.ofNat 64 (a + (b - a) / 4)),
            .int .w64 p3,
            .int .w64 esPtr,
            .int .w64 cmpAddr] := by
  have hi1 : a + (b - a) / 4 < cur.length := by omega
  have hi1m : a + (b - a) / 4 - 1 < cur.length := by omega
  have hNe0 : BitVec.ofNat 64 E.elemSize ≠ 0#64 := ninther_elemSize_bv_ne_zero E hLen25 hb hbnd
  have hSubI1 : BitVec.ofNat 64 (a + (b - a) / 4) - 1#64 = BitVec.ofNat 64 (a + (b - a) / 4 - 1) :=
    bv64_ofNat_sub_one (by omega) (by omega)
  qsort_enter; qsort_steps
  refine wpOps_qsortCmp E (i := a + (b - a) / 4) (j := a + (b - a) / 4 - 1) (cur := cur)
    rfl (by simp [envGetList, envGet, hSubI1, bv64_mul_ofNat_comm])
    hPerm hi1 hi1m hbnd (by sep_perm) fun r0 _ => ?_
  qsort_steps
  qsort_cond_false (by simp [envGet, Val.asBool, hNe0])
  -- B20
  qsort_enter; qsort_steps; qsort_cond_split
  · rw [bv64_mul_ofNat_comm, hSubI1, bv64_mul_ofNat_comm]
    exact qsort_ninther_b23_wp E hPerm hLen25 hb hLen64 hbnd h37
  · rw [bv64_mul_ofNat_comm, hSubI1, bv64_mul_ofNat_comm]
    refine qsort_ninther_b21_wp E hLen25 hb hi1 hi1m hbnd ?_
    let cur1 := listSwap cur (a + (b - a) / 4) (a + (b - a) / 4 - 1)
    have hsp1 : SlicePerm cur cur1 a b :=
      SlicePerm.of_listSwap (by omega) (by omega) (by omega) (by omega) hb
    have hPerm1 : cur1.Perm rows :=
      (listSwap_perm cur (a + (b - a) / 4) (a + (b - a) / 4 - 1)).trans hPerm
    have hb1 : b ≤ cur1.length := by simpa [cur1] using hb
    have hLen64' : cur1.length < 2 ^ 64 := by simpa [cur1] using hLen64
    have hbnd1 : esPtr.toNat + E.elemSize * cur1.length ≤ 2 ^ 64 := by simpa [cur1] using hbnd
    qsort_enter; qsort_steps; qsort_br_step
    exact qsort_ninther_b23_wp E hPerm1 hLen25 hb1 hLen64' hbnd1 fun cur2 sw2 hsp2 =>
      h37 cur2 sw2 (hsp1.trans hsp2)

/-! ### Stage 2 (`B37 → B54`): `sort3(i₂ - 1, i₂, i₂ + 1)` -/

private theorem qsort_ninther_b40_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {a b i j : Nat} {v1 v2 v3 v4 v5 v6 v7 : BitVec 64}
    (hLen25 : 25 ≤ b - a) (hb : b ≤ cur.length)
    (hi : i < cur.length) (hj : j < cur.length)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (hCont :
      (ptsTo esPtr .full (E.rowsBytes (listSwap cur i j)) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          41 [.int .w64 v1, .int .w64 v2, .int .w64 v3, .int .w64 v4,
              .int .w64 v5, .int .w64 v6, .int .w64 v7]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
        40 [.int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i)),
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j)),
            .int .w64 (BitVec.ofNat 64 E.elemSize),
            .int .w64 v1, .int .w64 v2, .int .w64 v3, .int .w64 v4,
            .int .w64 v5, .int .w64 v6, .int .w64 v7] := by
  have hsLt : E.elemSize < 2 ^ 64 := ninther_elemSize_lt_pow64 E hLen25 hb hbnd
  have hLoop : ∀ (rem : Nat), 1 ≤ rem → rem ≤ E.elemSize →
      let k := E.elemSize - rem
      (ptsTo esPtr .full (rowsBytesSwapPrefix E cur i j k) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          40 [.int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i + k)),
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j + k)),
              .int .w64 (BitVec.ofNat 64 rem),
              .int .w64 v1, .int .w64 v2, .int .w64 v3, .int .w64 v4,
              .int .w64 v5, .int .w64 v6, .int .w64 v7] := by
    intro rem; induction rem with
    | zero => intro h1; omega
    | succ r ih => intro _ hle; dsimp only; qsort_swap_step_a (E, esPtr, cur, i, j, hi, hj, r, ih, hCont)
  simpa only [Nat.sub_self, Nat.add_zero, rowsBytesSwapPrefix_zero] using
    hLoop E.elemSize E.elemSize_pos (Nat.le_refl _)

private theorem qsort_ninther_b46_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {a b i j : Nat} {v1 v2 v3 v4 v5 v6 v7 v8 : BitVec 64}
    (hLen25 : 25 ≤ b - a) (hb : b ≤ cur.length)
    (hi : i < cur.length) (hj : j < cur.length)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (hCont :
      (ptsTo esPtr .full (E.rowsBytes (listSwap cur i j)) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          47 [.int .w64 v1, .int .w64 v2, .int .w64 v3, .int .w64 v4,
              .int .w64 v5, .int .w64 v6, .int .w64 v7, .int .w64 v8]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
        46 [.int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j)),
            .int .w64 (BitVec.ofNat 64 E.elemSize),
            .int .w64 v1, .int .w64 v2, .int .w64 v3, .int .w64 v4,
            .int .w64 v5, .int .w64 v6, .int .w64 v7, .int .w64 v8,
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i))] := by
  have hsLt : E.elemSize < 2 ^ 64 := ninther_elemSize_lt_pow64 E hLen25 hb hbnd
  have hLoop : ∀ (rem : Nat), 1 ≤ rem → rem ≤ E.elemSize →
      let k := E.elemSize - rem
      (ptsTo esPtr .full (rowsBytesSwapPrefix E cur i j k) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          46 [.int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j + k)),
              .int .w64 (BitVec.ofNat 64 rem),
              .int .w64 v1, .int .w64 v2, .int .w64 v3, .int .w64 v4,
              .int .w64 v5, .int .w64 v6, .int .w64 v7, .int .w64 v8,
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i + k))] := by
    intro rem; induction rem with
    | zero => intro h1; omega
    | succ r ih => intro _ hle; dsimp only; qsort_swap_step_a (E, esPtr, cur, i, j, hi, hj, r, ih, hCont)
  simpa only [Nat.sub_self, Nat.add_zero, rowsBytesSwapPrefix_zero] using
    hLoop E.elemSize E.elemSize_pos (Nat.le_refl _)

private theorem qsort_ninther_b51_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {a b i j : Nat} {v1 v2 v3 v4 v5 v6 v7 v8 : BitVec 64}
    (hLen25 : 25 ≤ b - a) (hb : b ≤ cur.length)
    (hi : i < cur.length) (hj : j < cur.length)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (hCont :
      (ptsTo esPtr .full (E.rowsBytes (listSwap cur i j)) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          52 [.int .w64 v1, .int .w64 v2, .int .w64 v3, .int .w64 v4,
              .int .w64 v5, .int .w64 v6, .int .w64 v7, .int .w64 v8]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
        51 [.int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i)),
            .int .w64 (BitVec.ofNat 64 E.elemSize),
            .int .w64 v1, .int .w64 v2, .int .w64 v3, .int .w64 v4,
            .int .w64 v5, .int .w64 v6, .int .w64 v7,
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j)), .int .w64 v8] := by
  have hsLt : E.elemSize < 2 ^ 64 := ninther_elemSize_lt_pow64 E hLen25 hb hbnd
  have hLoop : ∀ (rem : Nat), 1 ≤ rem → rem ≤ E.elemSize →
      let k := E.elemSize - rem
      (ptsTo esPtr .full (rowsBytesSwapPrefix E cur i j k) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          51 [.int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i + k)),
              .int .w64 (BitVec.ofNat 64 rem),
              .int .w64 v1, .int .w64 v2, .int .w64 v3, .int .w64 v4,
              .int .w64 v5, .int .w64 v6, .int .w64 v7,
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j + k)), .int .w64 v8] := by
    intro rem; induction rem with
    | zero => intro h1; omega
    | succ r ih => intro _ hle; dsimp only; qsort_swap_step_a (E, esPtr, cur, i, j, hi, hj, r, ih, hCont)
  simpa only [Nat.sub_self, Nat.add_zero, rowsBytesSwapPrefix_zero] using
    hLoop E.elemSize E.elemSize_pos (Nat.le_refl _)

private theorem qsort_ninther_b50_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {a b : Nat} {p1 p3 : BitVec 64}
    (hLen25 : 25 ≤ b - a) (hb : b ≤ cur.length)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (h54 : ∀ (cur' : List α),
      SlicePerm cur cur' a b →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
       ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          54 [.int .w64 (BitVec.ofNat 64 (E.elemSize * (a + 2 * ((b - a) / 4)))),
              .int .w64 (BitVec.ofNat 64 E.elemSize),
              .int .w64 cmpAddr,
              .int .w64 (BitVec.ofNat 64 a),
              .int .w64 p1,
              .int .w64 p3,
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + 2 * ((b - a) / 4)))),
              .int .w64 (BitVec.ofNat 64 (a + 3 * ((b - a) / 4)))]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
     ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
        50 [.int .w64 (BitVec.ofNat 64 (E.elemSize * (a + 2 * ((b - a) / 4)))),
            .int .w64 (BitVec.ofNat 64 E.elemSize),
            .int .w64 cmpAddr,
            .int .w64 (BitVec.ofNat 64 a),
            .int .w64 p1,
            .int .w64 p3,
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + 2 * ((b - a) / 4)))),
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + 2 * ((b - a) / 4) - 1))),
            .int .w64 (BitVec.ofNat 64 (a + 3 * ((b - a) / 4)))] := by
  let i2 := a + 2 * ((b - a) / 4)
  have hi2 : i2 < cur.length := by omega
  have hi2m : i2 - 1 < cur.length := by omega
  qsort_enter; qsort_steps; qsort_br_step
  refine qsort_ninther_b51_wp E hLen25 hb hi2 hi2m hbnd ?_
  qsort_enter; qsort_steps; qsort_br_step
  exact h54 (listSwap cur i2 (i2 - 1))
    (SlicePerm.of_listSwap (by omega) (by omega) (by omega) (by omega) hb)

private theorem qsort_ninther_b41_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {a b : Nat} {swaps p1 p3 : BitVec 64}
    (hPerm : cur.Perm rows) (hLen25 : 25 ≤ b - a) (hb : b ≤ cur.length)
    (hLen64 : cur.length < 2 ^ 64)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (h54 : ∀ (cur' : List α) (sw' : BitVec 64),
      SlicePerm cur cur' a b →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
       ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
       ptsToU64 (sp1 + 0xa8#64) .full (BitVec.ofNat 64 (a + 3 * ((b - a) / 4))) ∗
       ptsToU64 (sp1 + 0xc0#64) .full sw' ∗
       ptsToU64 (sp1 + 0xc8#64) .full (BitVec.ofNat 64 (a + 2 * ((b - a) / 4))) ∗
       ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
       ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          54 [.int .w64 (BitVec.ofNat 64 (E.elemSize * (a + 2 * ((b - a) / 4)))),
              .int .w64 (BitVec.ofNat 64 E.elemSize),
              .int .w64 cmpAddr,
              .int .w64 (BitVec.ofNat 64 a),
              .int .w64 p1,
              .int .w64 p3,
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + 2 * ((b - a) / 4)))),
              .int .w64 (BitVec.ofNat 64 (a + 3 * ((b - a) / 4)))]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
     ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
     ptsToU64 (sp1 + 0xa8#64) .full (BitVec.ofNat 64 (a + 3 * ((b - a) / 4))) ∗
     ptsToUninit (sp1 + 0xc0#64) 8 ∗
     ptsToU64 (sp1 + 0xc8#64) .full (BitVec.ofNat 64 (a + 2 * ((b - a) / 4))) ∗
     ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
     ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
        41 [.int .w64 (BitVec.ofNat 64 (E.elemSize * (a + 2 * ((b - a) / 4)))),
            .int .w64 (BitVec.ofNat 64 E.elemSize),
            .int .w64 swaps,
            .int .w64 p1,
            .int .w64 p3,
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + 2 * ((b - a) / 4)))),
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + 2 * ((b - a) / 4) - 1)))] := by
  have hi2 : a + 2 * ((b - a) / 4) < cur.length := by omega
  have hi2m : a + 2 * ((b - a) / 4) - 1 < cur.length := by omega
  have hi2p : a + 2 * ((b - a) / 4) + 1 < cur.length := by omega
  have hNe0 : BitVec.ofNat 64 E.elemSize ≠ 0#64 := ninther_elemSize_bv_ne_zero E hLen25 hb hbnd
  qsort_enter; qsort_steps
  refine wpOps_qsortCmp E (i := a + 2 * ((b - a) / 4) + 1) (j := a + 2 * ((b - a) / 4)) (cur := cur)
    rfl (by simp [envGetList, envGet, bv64_ofNat_add_one, bv64_add_mul_comm])
    hPerm hi2p hi2 hbnd (by sep_perm) fun r1 _ => ?_
  qsort_steps; qsort_cond_split
  · -- B44: cmp(i2+1, i2) < 0 -> swap(i2+1, i2) via B45 -> B46 -> B47
    qsort_enter; qsort_steps
    qsort_cond_false (by simp [envGet, Val.asBool, hNe0])
    qsort_enter; qsort_steps; qsort_br_step
    rw [bv64_ofNat_add_one, bv64_add_mul_comm]
    refine Entails.trans (by sep_perm)
      (qsort_ninther_b46_wp E hLen25 hb
        (i := a + 2 * ((b - a) / 4) + 1) (j := a + 2 * ((b - a) / 4)) hi2p hi2 hbnd ?_)
    let cur1 := listSwap cur (a + 2 * ((b - a) / 4) + 1) (a + 2 * ((b - a) / 4))
    have hsp1 : SlicePerm cur cur1 a b :=
      SlicePerm.of_listSwap (by omega) (by omega) (by omega) (by omega) hb
    have hPerm1 : cur1.Perm rows :=
      (listSwap_perm cur (a + 2 * ((b - a) / 4) + 1) (a + 2 * ((b - a) / 4))).trans hPerm
    have hb1 : b ≤ cur1.length := by simpa [cur1] using hb
    have hbnd1 : esPtr.toNat + E.elemSize * cur1.length ≤ 2 ^ 64 := by simpa [cur1] using hbnd
    qsort_enter; qsort_steps
    refine wpOps_qsortCmp E (i := a + 2 * ((b - a) / 4)) (j := a + 2 * ((b - a) / 4) - 1) (cur := cur1)
      rfl (by simp [envGetList, envGet])
      hPerm1 (by simpa [cur1] using hi2) (by simpa [cur1] using hi2m) hbnd1
      (by sep_perm) fun r2 _ => ?_
    qsort_steps; qsort_cond_split
    · refine Entails.trans (by sep_perm) (h54 cur1 (swaps + 1#64) hsp1)
    · -- B48 -> B50 -> B51 -> B52 -> B54
      qsort_enter; qsort_steps; qsort_br_step
      refine Entails.trans (by sep_perm)
        (qsort_ninther_b50_wp E hLen25 hb1 hbnd1 fun cur2 hsp2 => ?_)
      refine Entails.trans (by sep_perm) (h54 cur2 (swaps + 2#64) (hsp1.trans hsp2))
  · -- B42: cmp(i2+1, i2) >= 0 -> cmp(i2, i2-1)
    qsort_enter; qsort_steps
    refine wpOps_qsortCmp E (i := a + 2 * ((b - a) / 4)) (j := a + 2 * ((b - a) / 4) - 1) (cur := cur)
      rfl (by simp [envGetList, envGet])
      hPerm hi2 hi2m hbnd (by sep_perm) fun r2 _ => ?_
    qsort_steps; qsort_cond_split
    · -- B49 -> B50 -> B51 -> B52 -> B54
      qsort_enter; qsort_steps
      qsort_cond_false (by simp [envGet, Val.asBool, hNe0])
      refine Entails.trans (by sep_perm)
        (qsort_ninther_b50_wp E hLen25 hb hbnd fun cur2 hsp2 => ?_)
      refine Entails.trans (by sep_perm) (h54 cur2 (swaps + 1#64) hsp2)
    · -- B43 -> B54
      qsort_enter; qsort_steps; qsort_br_step
      refine Entails.trans (by sep_perm) (h54 cur swaps (SlicePerm.refl cur a b))

public theorem qsort_ninther_b37_wp {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop}
    {esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 : BitVec 64}
    {cmpRes : SepProp} {rows cur : List α} {cfg : Arm64CallCfg}
    {post : List Val → SepProp} {F : SepProp}
    {a b : Nat} {swaps p3 : BitVec 64}
    (hPerm : cur.Perm rows) (hLen25 : 25 ≤ b - a) (hb : b ≤ cur.length)
    (hLen64 : cur.length < 2 ^ 64)
    (hbnd : esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64)
    (h54 : ∀ (cur' : List α) (sw' : BitVec 64),
      SlicePerm cur cur' a b →
      (ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
       ptsToU64 (sp1 + 0x60#64) .full (BitVec.ofNat 64 (E.elemSize * (a + (b - a) / 4))) ∗
       ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
       ptsToU64 (sp1 + 0xa8#64) .full (BitVec.ofNat 64 (a + 3 * ((b - a) / 4))) ∗
       ptsToU64 (sp1 + 0xc0#64) .full sw' ∗
       ptsToU64 (sp1 + 0xc8#64) .full (BitVec.ofNat 64 (a + 2 * ((b - a) / 4))) ∗
       ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
       ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗ F) ⊢
        QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
          54 [.int .w64 (BitVec.ofNat 64 (E.elemSize * (a + 2 * ((b - a) / 4)))),
              .int .w64 (BitVec.ofNat 64 E.elemSize),
              .int .w64 cmpAddr,
              .int .w64 (BitVec.ofNat 64 a),
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + (b - a) / 4))),
              .int .w64 p3,
              .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + 2 * ((b - a) / 4)))),
              .int .w64 (BitVec.ofNat 64 (a + 3 * ((b - a) / 4)))]) :
    (ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
     ptsToUninit (sp1 + 0x60#64) 8 ∗
     ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
     ptsToU64 (sp1 + 0xa8#64) .full (BitVec.ofNat 64 (a + 3 * ((b - a) / 4))) ∗
     ptsToUninit (sp1 + 0xc0#64) 8 ∗
     ptsToU64 (sp1 + 0xc8#64) .full (BitVec.ofNat 64 (a + 2 * ((b - a) / 4))) ∗
     ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
     ptsToU64 (sp1 + 0xd8#64) .full (BitVec.ofNat 64 a) ∗ F) ⊢
      QsortWpBlk E onExit esPtr wrapAddr bpAddr pisAddr cmpAddr sp1 cmpRes rows cfg post
        37 [.int .w64 (BitVec.ofNat 64 E.elemSize),
            .int .w64 swaps,
            .int .w64 (BitVec.ofNat 64 (E.elemSize * (a + (b - a) / 4))),
            .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * (a + (b - a) / 4))),
            .int .w64 p3,
            .int .w64 cmpAddr] := by
  have hi2 : a + 2 * ((b - a) / 4) < cur.length := by omega
  have hi2m : a + 2 * ((b - a) / 4) - 1 < cur.length := by omega
  have hNe0 : BitVec.ofNat 64 E.elemSize ≠ 0#64 := ninther_elemSize_bv_ne_zero E hLen25 hb hbnd
  have hSubI2 : BitVec.ofNat 64 (a + 2 * ((b - a) / 4)) - 1#64 =
      BitVec.ofNat 64 (a + 2 * ((b - a) / 4) - 1) := bv64_ofNat_sub_one (by omega) (by omega)
  qsort_enter; qsort_steps
  refine wpOps_qsortCmp E (i := a + 2 * ((b - a) / 4)) (j := a + 2 * ((b - a) / 4) - 1) (cur := cur)
    rfl (by simp [envGetList, envGet, hSubI2, bv64_mul_ofNat_comm])
    hPerm hi2 hi2m hbnd (by sep_perm) fun r0 _ => ?_
  qsort_steps; qsort_cond_split
  · rw [bv64_mul_ofNat_comm, hSubI2, bv64_mul_ofNat_comm]
    refine Entails.trans (by sep_perm)
      (qsort_ninther_b41_wp E hPerm hLen25 hb hLen64 hbnd fun cur1 sw1 hsp1 => ?_)
    exact Entails.trans (by sep_perm) (h54 cur1 sw1 hsp1)
  · -- B38 -> B39 -> B40 -> B41
    qsort_enter; qsort_steps
    qsort_cond_false (by simp [envGet, Val.asBool, hNe0])
    qsort_enter; qsort_steps; qsort_br_step
    rw [bv64_mul_ofNat_comm, hSubI2, bv64_mul_ofNat_comm]
    refine Entails.trans (by sep_perm) (qsort_ninther_b40_wp E hLen25 hb hi2 hi2m hbnd ?_)
    let cur1 := listSwap cur (a + 2 * ((b - a) / 4)) (a + 2 * ((b - a) / 4) - 1)
    have hsp1 : SlicePerm cur cur1 a b :=
      SlicePerm.of_listSwap (by omega) (by omega) (by omega) (by omega) hb
    have hPerm1 : cur1.Perm rows :=
      (listSwap_perm cur (a + 2 * ((b - a) / 4)) (a + 2 * ((b - a) / 4) - 1)).trans hPerm
    have hb1 : b ≤ cur1.length := by simpa [cur1] using hb
    have hLen64' : cur1.length < 2 ^ 64 := by simpa [cur1] using hLen64
    have hbnd1 : esPtr.toNat + E.elemSize * cur1.length ≤ 2 ^ 64 := by simpa [cur1] using hbnd
    refine Entails.trans (by sep_perm)
      (qsort_ninther_b41_wp E hPerm1 hLen25 hb1 hLen64' hbnd1 fun cur2 sw2 hsp2 => ?_)
    exact Entails.trans (by sep_perm) (h54 cur2 sw2 (hsp1.trans hsp2))

end VerifiedLibraries.Musl
