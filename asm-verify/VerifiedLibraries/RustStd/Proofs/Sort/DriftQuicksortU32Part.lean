/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortDefs
public import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortScalarAtoms
public import VerifiedLibraries.RustStd.Generated.Sort.DriftQuicksortU32Decomp
import VerifiedLibraries.RustStd.Proofs.Sort.DriftQuicksortU32Small
import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortV5Helpers
import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortV5Helpers
import ProofLib.Arm64.Sep.Tactics

/-!
# Pivot Selection and Stable Partition Proofs for `DriftQuicksortU32`

Modular ProofLib V5 (`MidProg` + Tier 1 `BufReaches`) proofs for the three partition-phase
subgraphs of `core::slice::sort::stable::quicksort::quicksort<u32 / char>`:
1. `driftQuicksortU32_choose_pivot_wp` (`BLK 8..10 → BLK 11`): inline median3 (`len < 64`)
   and `median3_rec<u32>` call (`64 ≤ len`).
2. `driftQuicksortU32_normal_part_wp` (`BLK 13..26 → BLK 30` or `BLK 27`): two-pass 4x-unrolled
   branchless `< pivot` stable partition in `scratch`, `memcpy` of left half, and reversing
   copy of right half back into `ptr`.
3. `driftQuicksortU32_eq_anc_part_wp` (`BLK 30..43 → BLK 76` or `BLK 44`): two-pass 4x-unrolled
   branchless `≤ pivot` stable partition in `scratch` (when `ancVal ≥ pivVal` or `leftLen = 0`),
   `memcpy` of `≤` half, early return if all elements equal `pivVal`, else reversing copy of `>`
   half back into `ptr`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Pure.Driftsort
open VerifiedLibraries.RustStd.Generated.Sort.DriftQuicksortU32Decomp

private abbrev dq32Pfn : PromotedFn :=
  promoteFn driftQuicksortU32_l2 Mem2RegPlan.empty

/-! ## Section 0: Pure Arithmetic, `SortPartBuf`, and `ElimUninit` Helpers -/

private theorem dq32_shl2 {k : Nat} (hk : 4 * k < 2 ^ 64) :
    BitVec.ofNat 64 k <<< 2 = BitVec.ofNat 64 (4 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.shiftLeft_eq]
  simp only [Nat.pow_two, show 2 * 2 = 4 from rfl, Nat.mul_comm]

private theorem bv64_ult_ofNat_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem bv64_uge_ofNat_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (!(BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b)) = decide (b ≤ a) := by
  rw [bv64_ult_ofNat_iff ha hb]
  by_cases h : a < b
  · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl

private theorem bv64_add_mul4_off (base : BitVec 64) (i k : Nat) :
    (base + BitVec.ofNat 64 (4 * i)) + BitVec.ofNat 64 (4 * k) =
      base + BitVec.ofNat 64 (4 * (i + k)) := by
  rw [show 4 * (i + k) = 4 * i + 4 * k from by omega, BitVec.ofNat_add]
  bv_omega

private theorem bv64_part_sub_off (scPtr : BitVec 64) (len i k : Nat) (h : i + k ≤ len) :
    (scPtr + BitVec.ofNat 64 (4 * (len - i))) - BitVec.ofNat 64 (4 * k) =
      scPtr + BitVec.ofNat 64 (4 * (len - (i + k))) := by
  have hEq : 4 * (len - i) = 4 * (len - (i + k)) + 4 * k := by omega
  rw [hEq, BitVec.ofNat_add]
  bv_omega

private theorem bv64_part_dst_addr (scPtr : BitVec 64) (len i lc rc : Nat) (goLeft : Bool)
    (hi : lc + rc = i) (hlt : lc + rc < len) (hBound : 4 * len < 2 ^ 64) :
    (if goLeft = true then scPtr
      else scPtr + BitVec.ofNat 64 (4 * (len - i)) - 4#64) +
        (BitVec.ofNat 64 lc <<< 2) =
      scPtr + BitVec.ofNat 64 (4 * (if goLeft then lc else len - 1 - rc)) := by
  subst hi
  rw [dq32_shl2 (by omega)]
  cases goLeft
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 : 4 * (len - (lc + rc)) + 4 * lc = 4 * (len - 1 - rc) + 4 := by omega
    have h2 : BitVec.ofNat 64 (4 * (len - (lc + rc))) + BitVec.ofNat 64 (4 * lc) =
        BitVec.ofNat 64 (4 * (len - 1 - rc)) + 4#64 := by
      rw [← BitVec.ofNat_add, h1, BitVec.ofNat_add]
    bv_omega
  · simp only [↓reduceIte]

private theorem bv64_part_dst_addr_sub (scPtr : BitVec 64) (len i lc rc k : Nat) (goLeft : Bool)
    (hi : lc + rc = i + k) (hlt : lc + rc < len) (hBound : 4 * len < 2 ^ 64) :
    (if goLeft = true then scPtr
      else scPtr + BitVec.ofNat 64 (4 * (len - i)) - BitVec.ofNat 64 (4 * (k + 1))) +
        (BitVec.ofNat 64 lc <<< 2) =
      scPtr + BitVec.ofNat 64 (4 * (if goLeft then lc else len - 1 - rc)) := by
  have hSub : scPtr + BitVec.ofNat 64 (4 * (len - i)) - BitVec.ofNat 64 (4 * (k + 1)) =
      scPtr + BitVec.ofNat 64 (4 * (len - (lc + rc))) - 4#64 := by
    have h1 : 4 * (len - i) = 4 * (len - (lc + rc)) + 4 * k := by omega
    have h2 : 4 * (k + 1) = 4 * k + 4 := by omega
    rw [h1, h2, BitVec.ofNat_add, BitVec.ofNat_add]
    bv_omega
  rw [hSub]
  exact bv64_part_dst_addr scPtr len (lc + rc) lc rc goLeft rfl hlt hBound

private theorem bv64_ptr_ult_iff (base : BitVec 64) (len a b : Nat)
    (hVa : base.toNat + 4 * len ≤ 2 ^ 48) (ha : a ≤ len) (hb : b ≤ len) :
    (base + BitVec.ofNat 64 (4 * a)).ult (base + BitVec.ofNat 64 (4 * b)) = decide (a < b) := by
  simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : 4 * a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 4 * b < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + 4 * a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + 4 * b < 2 ^ 64)]
  by_cases h : a < b
  · rw [decide_eq_true h, decide_eq_true (by omega)]
  · rw [decide_eq_false h, decide_eq_false (by omega)]

private theorem bv64_ptr_ule_iff (base : BitVec 64) (len a b : Nat)
    (hVa : base.toNat + 4 * len ≤ 2 ^ 48) (ha : a ≤ len) (hb : b ≤ len) :
    (base + BitVec.ofNat 64 (4 * a)).ule (base + BitVec.ofNat 64 (4 * b)) = decide (a ≤ b) := by
  simp only [BitVec.ule, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : 4 * a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 4 * b < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + 4 * a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + 4 * b < 2 ^ 64)]
  by_cases h : a ≤ b
  · rw [decide_eq_true h, decide_eq_true (by omega)]
  · rw [decide_eq_false h, decide_eq_false (by omega)]

private theorem bv32_ult_decide (a b : BitVec 32) :
    a.ult b = decide (a.toNat < b.toNat) := rfl

private theorem bv32_ule_decide (a b : BitVec 32) :
    a.ule b = decide (a.toNat ≤ b.toNat) := rfl

private theorem bv64_next_lc_of_ule (lc : Nat) (x p : BitVec 32) :
    (if p.ule x = true then BitVec.ofNat 64 lc else BitVec.ofNat 64 lc + 1#64) =
      BitVec.ofNat 64 (if decide (x.toNat < p.toNat) then lc + 1 else lc) := by
  rw [bv32_ule_decide]
  by_cases h : x.toNat < p.toNat
  · rw [decide_eq_false (by omega), decide_eq_true h]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [BitVec.ofNat_add]
  · rw [decide_eq_true (by omega), decide_eq_false h]
    simp only [↓reduceIte, Bool.false_eq_true]

private theorem bv64_next_lc_of_gt (lc : Nat) (x p : BitVec 32) :
    (if p.ult x = true then BitVec.ofNat 64 lc else BitVec.ofNat 64 lc + 1#64) =
      BitVec.ofNat 64 (if decide (x.toNat ≤ p.toNat) then lc + 1 else lc) := by
  rw [bv32_ult_decide]
  by_cases h : x.toNat ≤ p.toNat
  · rw [decide_eq_false (by omega), decide_eq_true h]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [BitVec.ofNat_add]
  · rw [decide_eq_true (by omega), decide_eq_false h]
    simp only [↓reduceIte, Bool.false_eq_true]

private theorem sortPartBuf_step_lt {xs sc : List (BitVec 32)} {pivVal : BitVec 32} {len i : Nat}
    (hLen : xs.length = len) (hi : i < len)
    (hBuf : SortPartBuf sc len
      (sortFilterLt BitVec.toNat pivVal.toNat (xs.take i))
      (sortFilterGe BitVec.toNat pivVal.toNat (xs.take i))) :
    let g := decide ((xs[i]'(by omega)).toNat < pivVal.toNat)
    let lc := (sortFilterLt BitVec.toNat pivVal.toNat (xs.take i)).length
    let rc := (sortFilterGe BitVec.toNat pivVal.toNat (xs.take i)).length
    SortPartBuf (sc.set (if g then lc else len - 1 - rc) (xs[i]'(by omega))) len
      (sortFilterLt BitVec.toNat pivVal.toNat (xs.take (i + 1)))
      (sortFilterGe BitVec.toNat pivVal.toNat (xs.take (i + 1))) := by
  intro g lc rc
  have hSum : lc + rc = i := by
    have h := sortFilterLt_ge_len (key := BitVec.toNat) pivVal.toNat (xs.take i)
    rw [List.length_take, hLen, Nat.min_eq_left (by omega)] at h
    exact h
  have hSt := hBuf.step (by omega) g (xs[i]'(by omega))
  rw [sortFilterLt_take_succ (by omega : i < xs.length),
    sortFilterGe_take_succ (by omega : i < xs.length)]
  exact hSt

private theorem sortPartBuf_step_le {xs sc : List (BitVec 32)} {pivVal : BitVec 32} {len i : Nat}
    (hLen : xs.length = len) (hi : i < len)
    (hBuf : SortPartBuf sc len
      (sortFilterLe BitVec.toNat pivVal.toNat (xs.take i))
      (sortFilterGt BitVec.toNat pivVal.toNat (xs.take i))) :
    let g := decide ((xs[i]'(by omega)).toNat ≤ pivVal.toNat)
    let lc := (sortFilterLe BitVec.toNat pivVal.toNat (xs.take i)).length
    let rc := (sortFilterGt BitVec.toNat pivVal.toNat (xs.take i)).length
    SortPartBuf (sc.set (if g then lc else len - 1 - rc) (xs[i]'(by omega))) len
      (sortFilterLe BitVec.toNat pivVal.toNat (xs.take (i + 1)))
      (sortFilterGt BitVec.toNat pivVal.toNat (xs.take (i + 1))) := by
  intro g lc rc
  have hSum : lc + rc = i := by
    have h := sortFilterLe_gt_len (key := BitVec.toNat) pivVal.toNat (xs.take i)
    rw [List.length_take, hLen, Nat.min_eq_left (by omega)] at h
    exact h
  have hSt := hBuf.step (by omega) g (xs[i]'(by omega))
  rw [sortFilterLe_take_succ (by omega : i < xs.length),
    sortFilterGt_take_succ (by omega : i < xs.length)]
  exact hSt

private theorem sortPartBuf_right_get {α : Type} {sc leftWs rightWs : List α} {len k : Nat}
    (hBuf : SortPartBuf sc len leftWs rightWs)
    (hScLen : sc.length = len)
    (hSum : leftWs.length + rightWs.length = len)
    (hk : k < rightWs.length) :
    sc[len - 1 - k]'(by omega) = rightWs[k]'hk := by
  rcases hBuf with ⟨_, _, _, hDrop⟩
  have hIdx : rightWs.length - 1 - k < ((sc.drop (len - rightWs.length)).take rightWs.length).length := by
    rw [List.length_take, List.length_drop, hScLen]; omega
  have hEq := congrArg (fun l => l[rightWs.length - 1 - k]?) hDrop
  rw [List.getElem?_eq_getElem hIdx,
    List.getElem?_eq_getElem (by rw [List.length_reverse]; omega)] at hEq
  have hVal := Option.some.inj hEq
  rw [List.getElem_take, List.getElem_drop, List.getElem_reverse] at hVal
  have h1 : len - rightWs.length + (rightWs.length - 1 - k) = len - 1 - k := by omega
  have h2 : rightWs.length - 1 - (rightWs.length - 1 - k) = k := by omega
  simp only [h1, h2] at hVal
  exact hVal

private theorem ptsTo_u32List_split_at (base : BitVec 64) (dq : Dfrac) (xs : List (BitVec 32))
    (k : Nat) (hk : k ≤ xs.length) (hBound : 4 * xs.length ≤ 2 ^ 64) :
    ptsTo base dq (u32ListBytes xs) =
      (ptsTo base dq (u32ListBytes (xs.take k)) ∗
        ptsTo (base + BitVec.ofNat 64 (4 * k)) dq (u32ListBytes (xs.drop k))) := by
  have hSplit : xs = xs.take k ++ xs.drop k := (List.take_append_drop k xs).symm
  rw [show ptsTo base dq (u32ListBytes xs) = ptsTo base dq (u32ListBytes (xs.take k ++ xs.drop k)) by rw [← hSplit]]
  rw [u32ListBytes_append,
    ptsTo_append (by rw [u32ListBytes_length, u32ListBytes_length, List.length_take, List.length_drop]; omega),
    u32ListBytes_length, List.length_take, Nat.min_eq_left hk]

private theorem elimUninit_wpBlockTerm_of_leadingLoad {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {d : Nat} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {b : BlockId} {vs : List Val}
    (hb : b = 13 ∨ b = 30) :
    AtomSep.IPM.ElimUninit
      (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        driftQuicksortU32_l2 ab post tailPost onExit b vs) := by
  rcases hb with rfl | rfl
  · have hEq := wpBlockTerm_eq_step (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased
      ext cfg driftQuicksortU32_l2 ab post tailPost onExit 13 vs
    rw [hEq]
    simp only [wpBlockStep, show driftQuicksortU32_l2.blocks[13]? = some (driftQuicksortU32_l2.blocks[13]'(by decide)) from rfl]
    rw [V4Arch.emitLeak_erased]
    change AtomSep.IPM.ElimUninit (emp ∗ _)
    rw [emp_sepConj]
    exact @instElimUninitArm64MidWpOpsPure _ _ _ _ _ _ _ _ _ _
      (instElimUninitArm64MidWpOpsLoad _ _ _ _ _ _ _ _ _ _)
  · have hEq := wpBlockTerm_eq_step (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased
      ext cfg driftQuicksortU32_l2 ab post tailPost onExit 30 vs
    rw [hEq]
    simp only [wpBlockStep, show driftQuicksortU32_l2.blocks[30]? = some (driftQuicksortU32_l2.blocks[30]'(by decide)) from rfl]
    rw [V4Arch.emitLeak_erased]
    change AtomSep.IPM.ElimUninit (emp ∗ _)
    rw [emp_sepConj]
    exact @instElimUninitArm64MidWpOpsPure _ _ _ _ _ _ _ _ _ _
      (instElimUninitArm64MidWpOpsLoad _ _ _ _ _ _ _ _ _ _)

private theorem elimBupd_wpBlockTerm_of_step {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {d : Nat} {fn : V4Fn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {b : BlockId} {vs : List Val} {blk : V4Block}
    (hBlk : fn.blocks[b]? = some blk)
    (hElim : AtomSep.IPM.ElimBupd
      (wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit
        blk.ops vs.reverse fun env' =>
          wpTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext b
            (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg fn ab
              post tailPost onExit)
            post tailPost blk.term env')) :
    AtomSep.IPM.ElimBupd
      (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg fn ab
        post tailPost onExit b vs) := by
  have hEq := wpBlockTerm_eq_step (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased
    ext cfg fn ab post tailPost onExit b vs
  rw [hEq]
  simp only [wpBlockStep, hBlk]
  rw [V4Arch.emitLeak_erased]
  change AtomSep.IPM.ElimBupd (emp ∗ _)
  rw [emp_sepConj]
  exact hElim

private def dq32OpsLeadingEffect : List Op → Bool
  | .load _ _ :: _ => true
  | .call _ _ _ :: _ => true
  | .pure _ _ :: rest => dq32OpsLeadingEffect rest
  | _ => false

private def dq32OpsAllPure : List Op → Bool
  | [] => true
  | .pure _ _ :: rest => dq32OpsAllPure rest
  | _ => false

private theorem elimBupd_wpOps_of_leadingEffect {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {d : Nat} {ab : AllocaId → BitVec 64} {k : List Val → SepProp}
    (ops : List Op) (env : List Val) (h : dq32OpsLeadingEffect ops = true) :
    AtomSep.IPM.ElimBupd
      (wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit ops env k) := by
  cases ops with
  | nil => cases h
  | cons op rest =>
    cases op with
    | load _ _ => exact instElimBupdArm64MidWpOpsLoad _ _ _ _ _ _ _ _ _ _
    | call _ _ _ => exact instElimBupdWpOpsProgCallN arm64V4Arch P ext cfg ab onExit d _ _ _ rest env k
    | pure _ _ =>
      exact @instElimBupdArm64MidWpOpsPure _ _ _ _ _ _ _ _ _ _
        (elimBupd_wpOps_of_leadingEffect rest _ h)
    | _ => cases h

private theorem elimBupd_wpOps_of_allPure {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {d : Nat} {ab : AllocaId → BitVec 64} {k : List Val → SepProp}
    (hK : ∀ env', AtomSep.IPM.ElimBupd (k env'))
    (ops : List Op) (env : List Val) (h : dq32OpsAllPure ops = true) :
    AtomSep.IPM.ElimBupd
      (wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit ops env k) := by
  cases ops with
  | nil => exact hK env
  | cons op rest =>
    cases op with
    | pure _ _ =>
      exact @instElimBupdArm64MidWpOpsPure _ _ _ _ _ _ _ _ _ _
        (elimBupd_wpOps_of_allPure hK rest _ h)
    | _ => cases h

private theorem dq32_elimBupd_blk_eff {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {d : Nat} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {b : BlockId} {vs : List Val}
    (hb : b = 2 ∨ b = 9 ∨ b = 10 ∨ b = 28 ∨ b = 30 ∨ b = 46) :
    AtomSep.IPM.ElimBupd
      (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        driftQuicksortU32_l2 ab post tailPost onExit b vs) := by
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact elimBupd_wpBlockTerm_of_step (b := 2) (blk := driftQuicksortU32_l2.blocks[2]'(by decide)) rfl
      (elimBupd_wpOps_of_leadingEffect _ _ (by decide))
  · exact elimBupd_wpBlockTerm_of_step (b := 9) (blk := driftQuicksortU32_l2.blocks[9]'(by decide)) rfl
      (elimBupd_wpOps_of_leadingEffect _ _ (by decide))
  · exact elimBupd_wpBlockTerm_of_step (b := 10) (blk := driftQuicksortU32_l2.blocks[10]'(by decide)) rfl
      (elimBupd_wpOps_of_leadingEffect _ _ (by decide))
  · exact elimBupd_wpBlockTerm_of_step (b := 28) (blk := driftQuicksortU32_l2.blocks[28]'(by decide)) rfl
      (elimBupd_wpOps_of_leadingEffect _ _ (by decide))
  · exact elimBupd_wpBlockTerm_of_step (b := 30) (blk := driftQuicksortU32_l2.blocks[30]'(by decide)) rfl
      (elimBupd_wpOps_of_leadingEffect _ _ (by decide))
  · exact elimBupd_wpBlockTerm_of_step (b := 46) (blk := driftQuicksortU32_l2.blocks[46]'(by decide)) rfl
      (elimBupd_wpOps_of_leadingEffect _ _ (by decide))

private theorem dq32_elimBupd_blk44 {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {d : Nat} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    [hPost : ∀ vs, AtomSep.IPM.ElimBupd (post vs)]
    {vs : List Val} :
    AtomSep.IPM.ElimBupd
      (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        driftQuicksortU32_l2 ab post tailPost onExit 44 vs) := by
  have h76 : ∀ a, AtomSep.IPM.ElimBupd
      (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        driftQuicksortU32_l2 ab post tailPost onExit 76 a) := fun a =>
    elimBupd_wpBlockTerm_of_step (b := 76) (blk := driftQuicksortU32_l2.blocks[76]'(by decide)) rfl
      (elimBupd_wpOps_of_allPure (fun env' =>
        @instElimBupdWpTermRet SepProp (progArchN arm64V4Arch .erased P ext cfg onExit d)
          ext 76 _ post tailPost [] env' (hPost (envGetList env' []))) _ _ (by decide))
  have h1 : ∀ a, AtomSep.IPM.ElimBupd
      (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        driftQuicksortU32_l2 ab post tailPost onExit 1 a) := fun a =>
    elimBupd_wpBlockTerm_of_step (b := 1) (blk := driftQuicksortU32_l2.blocks[1]'(by decide)) rfl
      (elimBupd_wpOps_of_allPure (fun _ =>
        @instElimBupdWpTermCondBr _ _ _ _ _ _ _ _ _ _ _ _ _ (h76 _)
          (dq32_elimBupd_blk_eff (Or.inl rfl))) _ _ (by decide))
  have h45 : ∀ a, AtomSep.IPM.ElimBupd
      (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        driftQuicksortU32_l2 ab post tailPost onExit 45 a) := fun a =>
    elimBupd_wpBlockTerm_of_step (b := 45) (blk := driftQuicksortU32_l2.blocks[45]'(by decide)) rfl
      (elimBupd_wpOps_of_allPure (fun _ =>
        @instElimBupdWpTermBr _ _ _ _ _ _ _ _ _ _ (h1 _)) _ _ (by decide))
  have h8 : ∀ a, AtomSep.IPM.ElimBupd
      (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        driftQuicksortU32_l2 ab post tailPost onExit 8 a) := fun a =>
    elimBupd_wpBlockTerm_of_step (b := 8) (blk := driftQuicksortU32_l2.blocks[8]'(by decide)) rfl
      (elimBupd_wpOps_of_allPure (fun _ =>
        @instElimBupdWpTermCondBr _ _ _ _ _ _ _ _ _ _ _ _ _
          (dq32_elimBupd_blk_eff (Or.inr (Or.inr (Or.inl rfl))))
          (dq32_elimBupd_blk_eff (Or.inr (Or.inl rfl)))) _ _ (by decide))
  have h7 : ∀ a, AtomSep.IPM.ElimBupd
      (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        driftQuicksortU32_l2 ab post tailPost onExit 7 a) := fun a =>
    elimBupd_wpBlockTerm_of_step (b := 7) (blk := driftQuicksortU32_l2.blocks[7]'(by decide)) rfl
      (elimBupd_wpOps_of_allPure (fun _ =>
        @instElimBupdWpTermCondBr _ _ _ _ _ _ _ _ _ _ _ _ _
          (dq32_elimBupd_blk_eff (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
          (h8 _)) _ _ (by decide))
  have h6 : ∀ a, AtomSep.IPM.ElimBupd
      (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        driftQuicksortU32_l2 ab post tailPost onExit 6 a) := fun a =>
    elimBupd_wpBlockTerm_of_step (b := 6) (blk := driftQuicksortU32_l2.blocks[6]'(by decide)) rfl
      (elimBupd_wpOps_of_allPure (fun _ =>
        @instElimBupdWpTermBr _ _ _ _ _ _ _ _ _ _ (h7 _)) _ _ (by decide))
  exact elimBupd_wpBlockTerm_of_step (b := 44) (blk := driftQuicksortU32_l2.blocks[44]'(by decide)) rfl
    (elimBupd_wpOps_of_allPure (fun _ =>
      @instElimBupdWpTermCondBr _ _ _ _ _ _ _ _ _ _ _ _ _ (h6 _) (h45 _)) _ _ (by decide))

private theorem dq32_reclaim_sc {Q : SepProp} [AtomSep.IPM.ElimBupd Q]
    {scPtr : BitVec 64} {scFin : List (BitVec 32)} {len scLen : Nat} {P : SepProp}
    (hScFinLen : scFin.length = len) (hLe : len ≤ scLen) (hBound : 4 * scLen ≤ 2 ^ 64)
    (hCont : (ptsToUninit scPtr (4 * scLen) ∗ P) ⊢ Q) :
    (ptsTo scPtr .full (u32ListBytes scFin) ∗
      ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len)) (4 * (scLen - len)) ∗ P) ⊢ Q := by
  have hUn : ptsTo scPtr .full (u32ListBytes scFin) ⊢ |==> ptsToUninit scPtr (4 * len) := by
    have h := ptsTo_u32List_to_uninit scPtr scFin
    rwa [hScFinLen] at h
  apply Entails.trans (sepConj_mono hUn Entails.rfl)
  apply Entails.trans (bupd_frame_r _ _)
  have hEB : (|==> Q) ⊢ Q := @AtomSep.IPM.ElimBupd.elim_bupd SepProp _ Q _
  apply Entails.trans (bupd_mono ?_) hEB
  apply Entails.trans (by
      rw [show 4 * (scLen - len) = 4 * scLen - 4 * len from by omega]; sep_perm :
      (ptsToUninit scPtr (4 * len) ∗
        ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len)) (4 * (scLen - len)) ∗ P) ⊢
      (ptsToUninit scPtr (4 * len) ∗
        ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len)) (4 * scLen - 4 * len)) ∗ P)
  apply Entails.trans (sepConj_mono
    (ptsToUninit_merge_ent scPtr (4 * len) (4 * scLen) (by omega) (by omega)) Entails.rfl)
  exact hCont

/-! ## Section 1: Pivot Selection (`BLK 8..10 → BLK 11`) -/

private theorem inline_median3_buf {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls ptr scPtr scM4 limit anc abEnd : BitVec 64}
    {xs : List (BitVec 32)} {len n : Nat}
    (hLenLo : 33 ≤ len) (hLenHi : len < 64) (hN : n = len / 8)
    (hXsLen : xs.length = len) :
    BufReaches dq32Pfn symAddr ab tls
      (fun out m' =>
        ∃ pivIdx : Nat, pivIdx < len ∧
          out = .jump 11
            [ .int .w64 (ptr + BitVec.ofNat 64 (4 * pivIdx)),
              .int .w64 scPtr, .int .w64 ptr, .int .w64 scM4,
              .int .w64 limit, .int .w64 (BitVec.ofNat 64 len),
              .int .w64 anc, .int .w64 abEnd ] [] ∧
          m' = [BufCell.init ptr .full (u32ListBytes xs)])
      9
      [ .int .w64 (ptr + BitVec.ofNat 64 (4 * (4 * n))),
        .int .w64 (ptr + BitVec.ofNat 64 (4 * (7 * n))),
        .int .w64 scPtr, .int .w64 ptr, .int .w64 scM4,
        .int .w64 limit, .int .w64 (BitVec.ofNat 64 len),
        .int .w64 anc, .int .w64 abEnd ]
      []
      [BufCell.init ptr .full (u32ListBytes xs)] := by
  buf_enter
  buf_load 0
  · exact bufCell_read_u32List_addr ptr ptr .full xs (i := 0) (by bv_omega) (by omega) (by omega)
  buf_load 0
  · exact bufCell_read_u32List_addr ptr _ .full xs (i := 4 * n) rfl (by omega) (by omega)
  buf_load 0
  · exact bufCell_read_u32List_addr ptr _ .full xs (i := 7 * n) rfl (by omega) (by omega)
  buf_pure 20
  buf_br
  apply BufReaches.done
  -- The selected pivot pointer is always one of `{ptr, ptr + 4*(4*n), ptr + 4*(7*n)}`
  cases hc1 : (((if (xs[4 * n]'(by omega)).ule (xs[0]'(by omega)) = true then 0#32 else 1#32) ^^^
      if (xs[7 * n]'(by omega)).ule (xs[0]'(by omega)) = true then 0#32 else 1#32) != 0#32)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hc2 : (((if (xs[4 * n]'(by omega)).ule (xs[0]'(by omega)) = true then 0#32 else 1#32) ^^^
        if (xs[7 * n]'(by omega)).ule (xs[4 * n]'(by omega)) = true then 0#32 else 1#32) != 0#32)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨4 * n, by omega, rfl, trivial⟩
    · simp only [↓reduceIte]; exact ⟨7 * n, by omega, rfl, trivial⟩
  · simp only [↓reduceIte]
    exact ⟨0, by omega, by simp [BitVec.add_zero], trivial⟩

/-- Pivot selection (`BLK 8..10 → BLK 11`) for `33 ≤ xs.length < 2 ^ 30`. -/
public theorem driftQuicksortU32_choose_pivot_wp {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {d med3Stack : Nat} {scPtr ptr limit anc abEnd : BitVec 64} {xs : List (BitVec 32)} {F : SepProp}
    [∀ vs, AtomSep.IPM.ElimBupd (post vs)]
    [∀ vs, AtomSep.IPM.ElimBupd (tailPost vs)]
    (hMed3None : P.fns 1 = none)
    (hMed3 : ∀ (dq : Dfrac) (base : BitVec 64) (sub : List (BitVec 32)) (iA iB iC n : Nat),
      ext.calls 1 21 (V4CallSpec.ofCallSpecExact 21 4 1 (median3RecU32Spec dq base sub iA iB iC n med3Stack)))
    (hLenLo : 33 ≤ xs.length) (hLenHi : xs.length < 2 ^ 30)
    (hCont : ∀ pivIdx : Nat, pivIdx < xs.length →
      (ptsTo ptr .full (u32ListBytes xs) ∗ F) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        driftQuicksortU32_l2 ab post tailPost onExit 11
        [ .int .w64 (ptr + BitVec.ofNat 64 (4 * pivIdx)),
          .int .w64 scPtr, .int .w64 ptr, .int .w64 (scPtr - 4#64),
          .int .w64 limit, .int .w64 (BitVec.ofNat 64 xs.length),
          .int .w64 anc, .int .w64 abEnd ]) :
    (ptsTo ptr .full (u32ListBytes xs) ∗ F) ⊢
    wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
      driftQuicksortU32_l2 ab post tailPost onExit 8
      [ .int .w64 scPtr, .int .w64 ptr, .int .w64 limit,
        .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 anc, .int .w64 abEnd ] := by
  let len := xs.length
  let n := len / 8
  have hXsLen : xs.length = len := rfl
  have hN : n = len / 8 := rfl
  have hLshr3 : BitVec.ofNat 64 len >>> 3 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  have hMul28 : BitVec.ofNat 64 n * 28#64 = BitVec.ofNat 64 (4 * (7 * n)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : n * 28 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 4 * (7 * n) < 2 ^ 64)]
    omega
  have hShl4 : BitVec.ofNat 64 n <<< 4 = BitVec.ofNat 64 (4 * (4 * n)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.shiftLeft_eq]
    have : 2 ^ 4 = 16 := rfl
    rw [this, Nat.mod_eq_of_lt (by omega : n * 16 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 4 * (4 * n) < 2 ^ 64)]
    omega
  prog_steps
  rw [hXsLen, hLshr3, hMul28, hShl4]
  prog_branch
  · next hGe64 =>
    -- BLK 10: call median3_rec<u32>(ptr, ptr + 4*(4*n), ptr + 4*(7*n), n)
    prog_steps
    prog_ext_call (hMed3 .full ptr xs 0 (4 * n) (7 * n) n) with F
    · simp only [V4CallSpec.ofCallSpecExact, median3RecU32Spec, CallSpec.fn4,
        Bridges.mkV4GprSpec, CallSpec.a64, matchGprList, CallSpec.listGetD, AbiVal.as64,
        List.map_cons, List.map_nil]
      refine sepConj_mono (pure_sepConj_intro_left ?_ Entails.rfl) Entails.rfl
      refine ⟨by bv_omega, trivial, trivial, trivial, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega⟩
    intro rets
    cases rets with
    | nil =>
      simp only [V4CallSpec.ofCallSpecExact, median3RecU32Spec, CallSpec.fn4,
        Bridges.mkV4GprSpec, matchGprList]
      exact pure_sepConj_elim_left False.elim
    | cons r rest =>
      cases r with
      | bool _ | v128 _ =>
        simp only [V4CallSpec.ofCallSpecExact, median3RecU32Spec, CallSpec.fn4,
          Bridges.mkV4GprSpec, matchGprList]
        exact pure_sepConj_elim_left False.elim
      | int w rv =>
        cases w with
        | w8 | w16 | w32 =>
          simp only [V4CallSpec.ofCallSpecExact, median3RecU32Spec, CallSpec.fn4,
            Bridges.mkV4GprSpec, matchGprList]
          exact pure_sepConj_elim_left False.elim
        | w64 =>
          cases rest with
          | cons _ _ =>
            simp only [V4CallSpec.ofCallSpecExact, median3RecU32Spec, CallSpec.fn4,
              Bridges.mkV4GprSpec, matchGprList]
            exact pure_sepConj_elim_left False.elim
          | nil =>
            simp only [V4CallSpec.ofCallSpecExact, median3RecU32Spec, CallSpec.fn4,
              Bridges.mkV4GprSpec, CallSpec.a64, matchGprList, CallSpec.listGetD, AbiVal.as64,
              List.map_cons, List.map_nil]
            rw [sepExists_sepConj_left]; apply sepExists_elim; intro pivIdx
            rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro ⟨hPivIdx, hRv⟩
            subst hRv
            simp only [wpOps, wpTerm, envGetList, envGet, List.reverse_cons, List.reverse_nil,
              List.nil_append, List.cons_append, List.map_cons, List.map_nil,
              List.getD_cons_zero, List.getD_cons_succ]
            exact hCont pivIdx hPivIdx
  · next hLt64 =>
    have hLenHi64 : len < 64 := by
      have h : (64#64 : BitVec 64).ule (BitVec.ofNat 64 len) = decide (64 ≤ len) := by
        simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)]
      rw [h] at hLt64
      have : ¬ (64 ≤ len) := fun hc => hLt64 (decide_eq_true hc)
      omega
    have hBuf := inline_median3_buf (symAddr := ext.symAddr) (ab := ab) (tls := cfg.tlsBase)
      (ptr := ptr) (scPtr := scPtr) (scM4 := scPtr - 4#64) (limit := limit) (anc := anc)
      (abEnd := abEnd) hLenLo hLenHi64 hN hXsLen
    have hLift := dq32_wpBlockTerm_of_bufReaches_empty (P := P) (ext := ext) (cfg := cfg)
      (onExit := onExit) (d := d) (fn := driftQuicksortU32_l2) (ab := ab)
      (post := post) (tailPost := tailPost) (F := F)
      hBuf
      (fun nb nvs nrs m' ⟨pivIdx, hPivIdx, hOut, hM⟩ => by
        cases hOut; subst hM
        simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]
        exact hCont pivIdx hPivIdx)
      (fun _ _ _ ⟨_, _, hOut, _⟩ => by cases hOut)
    apply Entails.trans _ hLift
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]
    exact Entails.rfl

/-! ## Section 2: Normal `<` Partition (`BLK 13..26 → BLK 30` or `BLK 27`) -/

set_option maxHeartbeats 800000 in
private theorem normal_part_4x_buf {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls ptr scPtr scM4 limit' anc scEnd abEnd : BitVec 64}
    {xs : List (BitVec 32)} {len pivIdx endIdx : Nat}
    (hLenHi : len < 2 ^ 30) (hXsLen : xs.length = len)
    (hPtrVa : ptr.toNat + 4 * len ≤ 2 ^ 48)
    (hPivIdx : pivIdx < len) (hEndLe : endIdx ≤ len) :
    ∀ (rem : Nat) (i : Nat) (sc : List (BitVec 32)),
      endIdx - i = rem → i + 4 ≤ endIdx →
      sc.length = len →
      SortPartBuf sc len
        (sortFilterLt BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take i))
        (sortFilterGe BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take i)) →
      BufReaches dq32Pfn symAddr ab tls
        (fun out m' =>
          ∃ i' : Nat, ∃ sc' : List (BitVec 32),
            i' ≤ endIdx ∧ endIdx < i' + 4 ∧ sc'.length = len ∧
            SortPartBuf sc' len
              (sortFilterLt BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take i'))
              (sortFilterGe BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take i')) ∧
            out = .jump 18
              [ .int .w64 (ptr + BitVec.ofNat 64 (4 * i')),
                .int .w64 (scPtr + BitVec.ofNat 64 (4 * (len - i'))),
                .int .w64 (BitVec.ofNat 64 endIdx),
                .int .w64 scPtr, .int .w64 ptr,
                .int .w64 (BitVec.ofNat 64 (sortFilterLt BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take i')).length),
                .int .w64 scM4, .int .w64 (BitVec.ofNat 64 pivIdx),
                .int .w64 limit', .int .w64 (BitVec.ofNat 64 len),
                .int .w64 anc, .int .w64 scEnd,
                .int .w64 (BitVec.ofNat 64 (4 * pivIdx)), .int .w64 abEnd ] [] ∧
            m' = [BufCell.init ptr .full (u32ListBytes xs), BufCell.init scPtr .full (u32ListBytes sc')])
        17
        [ .int .w64 (ptr + BitVec.ofNat 64 (4 * i)),
          .int .w64 (scPtr + BitVec.ofNat 64 (4 * (len - i))),
          .int .w64 (BitVec.ofNat 64 endIdx),
          .int .w64 (ptr + BitVec.ofNat 64 (4 * (endIdx - 3))),
          .int .w64 ((xs[pivIdx]'(by omega)).zeroExtend 64),
          .int .w64 scPtr, .int .w64 ptr,
          .int .w64 (BitVec.ofNat 64 (sortFilterLt BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take i)).length),
          .int .w64 scM4, .int .w64 (BitVec.ofNat 64 pivIdx),
          .int .w64 limit', .int .w64 (BitVec.ofNat 64 len),
          .int .w64 anc, .int .w64 scEnd,
          .int .w64 (BitVec.ofNat 64 (4 * pivIdx)), .int .w64 abEnd ]
        []
        [BufCell.init ptr .full (u32ListBytes xs), BufCell.init scPtr .full (u32ListBytes sc)] := by
  let pivVal := xs[pivIdx]'(by omega)
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro i sc hRem hI4 hScLen hBuf
    let l0 := sortFilterLt BitVec.toNat pivVal.toNat (xs.take i)
    let r0 := sortFilterGe BitVec.toNat pivVal.toNat (xs.take i)
    have hSum0 : l0.length + r0.length = i := by
      have h := sortFilterLt_ge_len (key := BitVec.toNat) pivVal.toNat (xs.take i)
      rw [List.length_take, hXsLen, Nat.min_eq_left (by omega)] at h; exact h
    let x0 := xs[i]'(by omega)
    let x1 := xs[i + 1]'(by omega)
    let x2 := xs[i + 2]'(by omega)
    let x3 := xs[i + 3]'(by omega)
    -- Step 0 (x0)
    let g0 := decide (x0.toNat < pivVal.toNat)
    let sc1 := sc.set (if g0 then l0.length else len - 1 - r0.length) x0
    have hBuf1 := sortPartBuf_step_lt hXsLen (by omega : i < len) hBuf
    let l1 := sortFilterLt BitVec.toNat pivVal.toNat (xs.take (i + 1))
    let r1 := sortFilterGe BitVec.toNat pivVal.toNat (xs.take (i + 1))
    have hL1Len : l1.length = if g0 then l0.length + 1 else l0.length := by
      by_cases h0 : x0.toNat < pivVal.toNat <;>
        simp [l1, l0, g0, x0, pivVal, sortFilterLt_take_succ (by omega : i < xs.length), h0]
    have hSum1 : l1.length + r1.length = i + 1 := by
      have h := sortFilterLt_ge_len (key := BitVec.toNat) pivVal.toNat (xs.take (i + 1))
      rw [List.length_take, hXsLen, Nat.min_eq_left (by omega)] at h; exact h
    have hSc1Len : sc1.length = len := by simp [sc1, hScLen]
    -- Step 1 (x1)
    let g1 := decide (x1.toNat < pivVal.toNat)
    let sc2 := sc1.set (if g1 then l1.length else len - 1 - r1.length) x1
    have hBuf2 := sortPartBuf_step_lt hXsLen (by omega : i + 1 < len) hBuf1
    let l2 := sortFilterLt BitVec.toNat pivVal.toNat (xs.take (i + 2))
    let r2 := sortFilterGe BitVec.toNat pivVal.toNat (xs.take (i + 2))
    have hL2Len : l2.length = if g1 then l1.length + 1 else l1.length := by
      by_cases h1 : x1.toNat < pivVal.toNat <;>
        simp [l2, l1, g1, x1, pivVal, sortFilterLt_take_succ (by omega : i + 1 < xs.length), h1]
    have hSum2 : l2.length + r2.length = i + 2 := by
      have h := sortFilterLt_ge_len (key := BitVec.toNat) pivVal.toNat (xs.take (i + 2))
      rw [List.length_take, hXsLen, Nat.min_eq_left (by omega)] at h; exact h
    have hSc2Len : sc2.length = len := by simp [sc2, hSc1Len]
    -- Step 2 (x2)
    let g2 := decide (x2.toNat < pivVal.toNat)
    let sc3 := sc2.set (if g2 then l2.length else len - 1 - r2.length) x2
    have hBuf3 := sortPartBuf_step_lt hXsLen (by omega : i + 2 < len) hBuf2
    let l3 := sortFilterLt BitVec.toNat pivVal.toNat (xs.take (i + 3))
    let r3 := sortFilterGe BitVec.toNat pivVal.toNat (xs.take (i + 3))
    have hL3Len : l3.length = if g2 then l2.length + 1 else l2.length := by
      by_cases h2 : x2.toNat < pivVal.toNat <;>
        simp [l3, l2, g2, x2, pivVal, sortFilterLt_take_succ (by omega : i + 2 < xs.length), h2]
    have hSum3 : l3.length + r3.length = i + 3 := by
      have h := sortFilterLt_ge_len (key := BitVec.toNat) pivVal.toNat (xs.take (i + 3))
      rw [List.length_take, hXsLen, Nat.min_eq_left (by omega)] at h; exact h
    have hSc3Len : sc3.length = len := by simp [sc3, hSc2Len]
    -- Step 3 (x3)
    let g3 := decide (x3.toNat < pivVal.toNat)
    let sc4 := sc3.set (if g3 then l3.length else len - 1 - r3.length) x3
    have hBuf4 := sortPartBuf_step_lt hXsLen (by omega : i + 3 < len) hBuf3
    let l4 := sortFilterLt BitVec.toNat pivVal.toNat (xs.take (i + 4))
    have hL4Len : l4.length = if g3 then l3.length + 1 else l3.length := by
      by_cases h3 : x3.toNat < pivVal.toNat <;>
        simp [l4, l3, g3, x3, pivVal, sortFilterLt_take_succ (by omega : i + 3 < xs.length), h3]
    have hSc4Len : sc4.length = len := by simp [sc4, hSc3Len]
    -- Execute BLK 17
    buf_enter
    -- [0] load w64 curPtr -> (x0, x1)
    buf_load 0
    · exact dq32_bufCell_read_u32List_w64_addr ptr _ .full xs (i := i) rfl (by omega) (by omega)
    -- [1..24] pure ops up to store 0
    buf_pure 24
    rw [dq32PackU32Pair_lo, dq32PackU32Pair_hi, bv64_next_lc_of_ule, ← hL1Len]
    -- [25] store w32 x0
    buf_store 1
    · exact bufCell_write_u32List_addr scPtr _ sc (i := if g0 then l0.length else len - 1 - r0.length) x0
        (bv64_part_dst_addr scPtr len i l0.length r0.length g0 hSum0 (by omega) (by omega))
        (by cases g0 <;> simp <;> omega) (by omega)
    -- [26..32] pure ops up to load w64 (curPtr + 8)
    buf_pure 7
    rw [bv64_next_lc_of_ule, ← hL2Len]
    -- [33] load w64 (curPtr + 8) -> (x2, x3)
    buf_load 0
    · exact dq32_bufCell_read_u32List_w64_addr ptr _ .full xs (i := i + 2)
        (bv64_add_mul4_off ptr i 2) (by omega) (by omega)
    -- [34..40] pure ops up to store 1
    buf_pure 7
    rw [dq32PackU32Pair_lo, dq32PackU32Pair_hi]
    -- [41] store w32 x1
    buf_store 1
    · exact bufCell_write_u32List_addr scPtr _ sc1 (i := if g1 then l1.length else len - 1 - r1.length) x1
        (bv64_part_dst_addr_sub scPtr len i l1.length r1.length 1 g1 (by omega) (by omega) (by omega))
        (by cases g1 <;> simp [hSc1Len] <;> omega) (by omega)
    -- [42..50] pure ops up to store 2
    buf_pure 9
    -- [51] store w32 x2
    buf_store 1
    · exact bufCell_write_u32List_addr scPtr _ sc2 (i := if g2 then l2.length else len - 1 - r2.length) x2
        (bv64_part_dst_addr_sub scPtr len i l2.length r2.length 2 g2 (by omega) (by omega) (by omega))
        (by cases g2 <;> simp [hSc2Len] <;> omega) (by omega)
    -- [52..64] pure ops up to store 3
    buf_pure 13
    rw [bv64_next_lc_of_ule, ← hL3Len, bv64_next_lc_of_ule, ← hL4Len]
    -- [65] store w32 x3
    buf_store 1
    · exact bufCell_write_u32List_addr scPtr _ sc3 (i := if g3 then l3.length else len - 1 - r3.length) x3
        (bv64_part_dst_addr_sub scPtr len i l3.length r3.length 3 g3 (by omega) (by omega) (by omega))
        (by cases g3 <;> simp [hSc3Len] <;> omega) (by omega)
    -- [66] cmp ult (curPtr + 16) endPtr3
    buf_pure 1
    have hCur4 : (ptr + BitVec.ofNat 64 (4 * i)) + 16#64 = ptr + BitVec.ofNat 64 (4 * (i + 4)) :=
      bv64_add_mul4_off ptr i 4
    have hRight4 : (scPtr + BitVec.ofNat 64 (4 * (len - i))) - 16#64 =
        scPtr + BitVec.ofNat 64 (4 * (len - (i + 4))) :=
      bv64_part_sub_off scPtr len i 4 (by omega)
    rw [hCur4, hRight4, bv64_ptr_ult_iff ptr len (i + 4) (endIdx - 3) hPtrVa (by omega) (by omega)]
    buf_branch
    · next hCont =>
      have hNext : i + 4 + 4 ≤ endIdx := by
        have := of_decide_eq_true hCont; omega
      exact ih (endIdx - (i + 4)) (by omega) (i + 4) sc4 rfl hNext hSc4Len hBuf4
    · next hStop =>
      have hDone : endIdx < i + 4 + 4 := by
        have : ¬ (i + 4 < endIdx - 3) := fun hc => hStop (decide_eq_true hc)
        omega
      apply BufReaches.done
      exact ⟨i + 4, sc4, by omega, hDone, hSc4Len, hBuf4, rfl, rfl⟩

private theorem normal_part_1x_buf {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls ptr scPtr scM4 limit' anc scEnd abEnd : BitVec 64}
    {xs : List (BitVec 32)} {len pivIdx endIdx : Nat}
    (hLenHi : len < 2 ^ 30) (hXsLen : xs.length = len)
    (hPtrVa : ptr.toNat + 4 * len ≤ 2 ^ 48)
    (hPivIdx : pivIdx < len) (hEndLe : endIdx ≤ len) :
    ∀ (rem : Nat) (i : Nat) (sc : List (BitVec 32)),
      endIdx - i = rem → i < endIdx →
      sc.length = len →
      SortPartBuf sc len
        (sortFilterLt BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take i))
        (sortFilterGe BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take i)) →
      BufReaches dq32Pfn symAddr ab tls
        (fun out m' =>
          ∃ sc' : List (BitVec 32),
            sc'.length = len ∧
            SortPartBuf sc' len
              (sortFilterLt BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take endIdx))
              (sortFilterGe BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take endIdx)) ∧
            out = .jump 21
              [ .int .w64 (ptr + BitVec.ofNat 64 (4 * endIdx)),
                .int .w64 (scPtr + BitVec.ofNat 64 (4 * (len - endIdx))),
                .int .w64 (BitVec.ofNat 64 endIdx),
                .int .w64 scPtr, .int .w64 ptr,
                .int .w64 (BitVec.ofNat 64 (sortFilterLt BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take endIdx)).length),
                .int .w64 scM4, .int .w64 (BitVec.ofNat 64 pivIdx),
                .int .w64 limit', .int .w64 (BitVec.ofNat 64 len),
                .int .w64 anc, .int .w64 scEnd,
                .int .w64 (BitVec.ofNat 64 (4 * pivIdx)), .int .w64 abEnd ] [] ∧
            m' = [BufCell.init ptr .full (u32ListBytes xs), BufCell.init scPtr .full (u32ListBytes sc')])
        20
        [ .int .w64 (ptr + BitVec.ofNat 64 (4 * i)),
          .int .w64 (scPtr + BitVec.ofNat 64 (4 * (len - i))),
          .int .w64 (BitVec.ofNat 64 endIdx),
          .int .w64 (ptr + BitVec.ofNat 64 (4 * endIdx)),
          .int .w64 ((xs[pivIdx]'(by omega)).zeroExtend 64),
          .int .w64 scPtr, .int .w64 ptr,
          .int .w64 (BitVec.ofNat 64 (sortFilterLt BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take i)).length),
          .int .w64 scM4, .int .w64 (BitVec.ofNat 64 pivIdx),
          .int .w64 limit', .int .w64 (BitVec.ofNat 64 len),
          .int .w64 anc, .int .w64 scEnd,
          .int .w64 (BitVec.ofNat 64 (4 * pivIdx)), .int .w64 abEnd ]
        []
        [BufCell.init ptr .full (u32ListBytes xs), BufCell.init scPtr .full (u32ListBytes sc)] := by
  let pivVal := xs[pivIdx]'(by omega)
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro i sc hRem hI hScLen hBuf
    let l0 := sortFilterLt BitVec.toNat pivVal.toNat (xs.take i)
    let r0 := sortFilterGe BitVec.toNat pivVal.toNat (xs.take i)
    have hSum0 : l0.length + r0.length = i := by
      have h := sortFilterLt_ge_len (key := BitVec.toNat) pivVal.toNat (xs.take i)
      rw [List.length_take, hXsLen, Nat.min_eq_left (by omega)] at h; exact h
    let x0 := xs[i]'(by omega)
    let g0 := decide (x0.toNat < pivVal.toNat)
    let sc1 := sc.set (if g0 then l0.length else len - 1 - r0.length) x0
    have hBuf1 := sortPartBuf_step_lt hXsLen (by omega : i < len) hBuf
    let l1 := sortFilterLt BitVec.toNat pivVal.toNat (xs.take (i + 1))
    have hL1Len : l1.length = if g0 then l0.length + 1 else l0.length := by
      by_cases h0 : x0.toNat < pivVal.toNat <;>
        simp [l1, l0, g0, x0, pivVal, sortFilterLt_take_succ (by omega : i < xs.length), h0]
    have hSc1Len : sc1.length = len := by simp [sc1, hScLen]
    buf_enter
    buf_pure 2
    buf_load 0
    · exact bufCell_read_u32List_addr ptr _ .full xs (i := i) rfl (by omega) (by omega)
    buf_pure 9
    buf_store 1
    · exact bufCell_write_u32List_addr scPtr _ sc (i := if g0 then l0.length else len - 1 - r0.length) x0
        (bv64_part_dst_addr scPtr len i l0.length r0.length g0 hSum0 (by omega) (by omega))
        (by cases g0 <;> simp <;> omega) (by omega)
    buf_pure 4
    have hCur1 : (ptr + BitVec.ofNat 64 (4 * i)) + 4#64 = ptr + BitVec.ofNat 64 (4 * (i + 1)) :=
      bv64_add_mul4_off ptr i 1
    have hRight1 : (scPtr + BitVec.ofNat 64 (4 * (len - i))) - 4#64 =
        scPtr + BitVec.ofNat 64 (4 * (len - (i + 1))) :=
      bv64_part_sub_off scPtr len i 1 (by omega)
    rw [hCur1, hRight1, bv64_next_lc_of_ule, ← hL1Len,
      bv64_ptr_ult_iff ptr len (i + 1) endIdx hPtrVa (by omega) (by omega)]
    buf_branch
    · next hCont =>
      have hNext : i + 1 < endIdx := of_decide_eq_true hCont
      exact ih (endIdx - (i + 1)) (by omega) (i + 1) sc1 rfl hNext hSc1Len hBuf1
    · next hStop =>
      have hEq : i + 1 = endIdx := by
        have : ¬ (i + 1 < endIdx) := fun hc => hStop (decide_eq_true hc)
        omega
      subst hEq
      apply BufReaches.done
      exact ⟨sc1, hSc1Len, hBuf1, rfl, rfl⟩

private theorem normal_part_pass_buf {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls ptr scPtr scM4 limit' anc scEnd abEnd : BitVec 64}
    {xs sc : List (BitVec 32)} {len pivIdx startIdx endIdx : Nat}
    (hLenHi : len < 2 ^ 30) (hXsLen : xs.length = len) (hScLen : sc.length = len)
    (hPtrVa : ptr.toNat + 4 * len ≤ 2 ^ 48)
    (hPivIdx : pivIdx < len) (hStartLe : startIdx ≤ endIdx) (hEndLe : endIdx ≤ len)
    (hBuf : SortPartBuf sc len
      (sortFilterLt BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take startIdx))
      (sortFilterGe BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take startIdx))) :
    BufReaches dq32Pfn symAddr ab tls
      (fun out m' =>
        ∃ sc' : List (BitVec 32),
          sc'.length = len ∧
          SortPartBuf sc' len
            (sortFilterLt BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take endIdx))
            (sortFilterGe BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take endIdx)) ∧
          out = .jump 21
            [ .int .w64 (ptr + BitVec.ofNat 64 (4 * endIdx)),
              .int .w64 (scPtr + BitVec.ofNat 64 (4 * (len - endIdx))),
              .int .w64 (BitVec.ofNat 64 endIdx),
              .int .w64 scPtr, .int .w64 ptr,
              .int .w64 (BitVec.ofNat 64 (sortFilterLt BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take endIdx)).length),
              .int .w64 scM4, .int .w64 (BitVec.ofNat 64 pivIdx),
              .int .w64 limit', .int .w64 (BitVec.ofNat 64 len),
              .int .w64 anc, .int .w64 scEnd,
              .int .w64 (BitVec.ofNat 64 (4 * pivIdx)), .int .w64 abEnd ] [] ∧
          m' = [BufCell.init ptr .full (u32ListBytes xs), BufCell.init scPtr .full (u32ListBytes sc')])
      15
      [ .int .w64 (ptr + BitVec.ofNat 64 (4 * startIdx)),
        .int .w64 (scPtr + BitVec.ofNat 64 (4 * (len - startIdx))),
        .int .w64 (BitVec.ofNat 64 endIdx),
        .int .w64 scPtr, .int .w64 ptr,
        .int .w64 (BitVec.ofNat 64 (sortFilterLt BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take startIdx)).length),
        .int .w64 scM4, .int .w64 (BitVec.ofNat 64 pivIdx),
        .int .w64 limit', .int .w64 (BitVec.ofNat 64 len),
        .int .w64 anc, .int .w64 scEnd,
        .int .w64 (BitVec.ofNat 64 (4 * pivIdx)), .int .w64 abEnd ]
      []
      [BufCell.init ptr .full (u32ListBytes xs), BufCell.init scPtr .full (u32ListBytes sc)] := by
  -- Helper from BLK 18 to BLK 21
  have hFrom18 : ∀ (i : Nat) (sc' : List (BitVec 32)),
      i ≤ endIdx → sc'.length = len →
      SortPartBuf sc' len
        (sortFilterLt BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take i))
        (sortFilterGe BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take i)) →
      BufReaches dq32Pfn symAddr ab tls
        (fun out m' =>
          ∃ sc'' : List (BitVec 32),
            sc''.length = len ∧
            SortPartBuf sc'' len
              (sortFilterLt BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take endIdx))
              (sortFilterGe BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take endIdx)) ∧
            out = .jump 21
              [ .int .w64 (ptr + BitVec.ofNat 64 (4 * endIdx)),
                .int .w64 (scPtr + BitVec.ofNat 64 (4 * (len - endIdx))),
                .int .w64 (BitVec.ofNat 64 endIdx),
                .int .w64 scPtr, .int .w64 ptr,
                .int .w64 (BitVec.ofNat 64 (sortFilterLt BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take endIdx)).length),
                .int .w64 scM4, .int .w64 (BitVec.ofNat 64 pivIdx),
                .int .w64 limit', .int .w64 (BitVec.ofNat 64 len),
                .int .w64 anc, .int .w64 scEnd,
                .int .w64 (BitVec.ofNat 64 (4 * pivIdx)), .int .w64 abEnd ] [] ∧
            m' = [BufCell.init ptr .full (u32ListBytes xs), BufCell.init scPtr .full (u32ListBytes sc'')])
        18
        [ .int .w64 (ptr + BitVec.ofNat 64 (4 * i)),
          .int .w64 (scPtr + BitVec.ofNat 64 (4 * (len - i))),
          .int .w64 (BitVec.ofNat 64 endIdx),
          .int .w64 scPtr, .int .w64 ptr,
          .int .w64 (BitVec.ofNat 64 (sortFilterLt BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take i)).length),
          .int .w64 scM4, .int .w64 (BitVec.ofNat 64 pivIdx),
          .int .w64 limit', .int .w64 (BitVec.ofNat 64 len),
          .int .w64 anc, .int .w64 scEnd,
          .int .w64 (BitVec.ofNat 64 (4 * pivIdx)), .int .w64 abEnd ]
        []
        [BufCell.init ptr .full (u32ListBytes xs), BufCell.init scPtr .full (u32ListBytes sc')] := by
    intro i sc' hiLe hSc'Len hBuf'
    buf_enter
    buf_pure 4
    rw [dq32_shl2 (by omega), bv64_ptr_ule_iff ptr len endIdx i hPtrVa (by omega) (by omega)]
    buf_branch
    · next hGe =>
      have hEq : i = endIdx := by have := of_decide_eq_true hGe; omega
      subst hEq
      apply BufReaches.done
      exact ⟨sc', hSc'Len, hBuf', rfl, rfl⟩
    · next hLt =>
      have hILt : i < endIdx := by
        have : ¬ (endIdx ≤ i) := fun hc => hLt (decide_eq_true hc)
        omega
      -- BLK 19 -> BLK 20
      buf_enter
      buf_pure 1
      buf_load 0
      · exact bufCell_read_u32List_addr ptr _ .full xs (i := pivIdx) rfl (by omega) (by omega)
      buf_pure 1
      buf_br
      exact normal_part_1x_buf hLenHi hXsLen hPtrVa hPivIdx hEndLe (endIdx - i) i sc' rfl hILt hSc'Len hBuf'
  -- Step BLK 15
  buf_enter
  buf_pure 9
  have hSat3 : (if (BitVec.ofNat 64 endIdx).ult 3#64 = true then 0#64
      else BitVec.ofNat 64 endIdx - 3#64) = BitVec.ofNat 64 (endIdx - 3) := by
    rw [bv64_ult_ofNat_iff (by omega) (by omega)]
    by_cases h3 : endIdx < 3
    · rw [decide_eq_true h3, show endIdx - 3 = 0 from by omega]; rfl
    · rw [decide_eq_false h3]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hEq : endIdx = (endIdx - 3) + 3 := by omega
      have hBv : BitVec.ofNat 64 endIdx = BitVec.ofNat 64 (endIdx - 3) + 3#64 := by
        rw [hEq, BitVec.ofNat_add]; rfl
      rw [hBv]; bv_omega
  rw [hSat3, dq32_shl2 (by omega),
    bv64_ptr_ule_iff ptr len (endIdx - 3) startIdx hPtrVa (by omega) (by omega)]
  buf_branch
  · next hSkip4 =>
    exact hFrom18 startIdx sc hStartLe hScLen hBuf
  · next hDo4 =>
    have hI4 : startIdx + 4 ≤ endIdx := by
      have : ¬ (endIdx - 3 ≤ startIdx) := fun hc => hDo4 (decide_eq_true hc)
      omega
    -- BLK 16 -> BLK 17 -> BLK 18
    buf_enter
    buf_pure 1
    buf_load 0
    · exact bufCell_read_u32List_addr ptr _ .full xs (i := pivIdx) rfl (by omega) (by omega)
    buf_pure 1
    buf_br
    refine dq32_bufReaches_bind
      (normal_part_4x_buf hLenHi hXsLen hPtrVa hPivIdx hEndLe (endIdx - startIdx) startIdx sc rfl hI4 hScLen hBuf)
      (fun _ _ _ ⟨_, _, _, _, _, _, hOut, _⟩ => by cases hOut)
      (fun nb nvs nrs m₁ ⟨i', sc', hi'Le, _, hSc'Len, hBuf', hOut, hM⟩ => by
        cases hOut; subst hM
        exact hFrom18 i' sc' hi'Le hSc'Len hBuf')

private theorem normal_part_two_pass_buf {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls ptr scPtr scM4 limit' anc abEnd : BitVec 64}
    {xs sc : List (BitVec 32)} {len pivIdx : Nat}
    (hLenHi : len < 2 ^ 30) (hXsLen : xs.length = len) (hScLen : sc.length = len)
    (hPtrVa : ptr.toNat + 4 * len ≤ 2 ^ 48) (hPivIdx : pivIdx < len) :
    BufReaches dq32Pfn symAddr ab tls
      (fun out m' =>
        ∃ sc' : List (BitVec 32),
          sc'.length = len ∧
          SortPartBuf sc' len
            (sortFilterLt BitVec.toNat (xs[pivIdx]'(by omega)).toNat xs)
            (sortFilterGe BitVec.toNat (xs[pivIdx]'(by omega)).toNat xs) ∧
          out = .jump 23
            [ .int .w64 scPtr, .int .w64 ptr,
              .int .w64 (BitVec.ofNat 64 (sortFilterLt BitVec.toNat (xs[pivIdx]'(by omega)).toNat xs).length),
              .int .w64 scM4, .int .w64 (BitVec.ofNat 64 pivIdx),
              .int .w64 limit', .int .w64 (BitVec.ofNat 64 len),
              .int .w64 anc, .int .w64 (scPtr + BitVec.ofNat 64 (4 * len)),
              .int .w64 (BitVec.ofNat 64 (4 * pivIdx)), .int .w64 abEnd ] [] ∧
          m' = [BufCell.init ptr .full (u32ListBytes xs), BufCell.init scPtr .full (u32ListBytes sc')])
      14
      [ .int .w64 scPtr, .int .w64 ptr, .int .w64 scM4,
        .int .w64 (BitVec.ofNat 64 pivIdx), .int .w64 limit',
        .int .w64 (BitVec.ofNat 64 len), .int .w64 anc,
        .int .w64 (scPtr + BitVec.ofNat 64 (4 * len)),
        .int .w64 (BitVec.ofNat 64 (4 * pivIdx)), .int .w64 abEnd ]
      []
      [BufCell.init ptr .full (u32ListBytes xs), BufCell.init scPtr .full (u32ListBytes sc)] := by
  let pivVal := xs[pivIdx]'(by omega)
  buf_enter
  buf_pure 7
  buf_br
  have hInitBuf : SortPartBuf sc len
      (sortFilterLt BitVec.toNat pivVal.toNat (xs.take 0))
      (sortFilterGe BitVec.toNat pivVal.toNat (xs.take 0)) := by
    simpa [sortFilterLt, sortFilterGe] using SortPartBuf.init (by omega : len ≤ sc.length)
  have hPass1 := normal_part_pass_buf (symAddr := symAddr) (ab := ab) (tls := tls)
    (ptr := ptr) (scPtr := scPtr) (scM4 := scM4) (limit' := limit') (anc := anc)
    (scEnd := scPtr + BitVec.ofNat 64 (4 * len)) (abEnd := abEnd)
    hLenHi hXsLen hScLen hPtrVa hPivIdx (Nat.zero_le pivIdx) (by omega) hInitBuf
  rw [show BitVec.ofNat 64 (4 * 0) = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero,
    show (sortFilterLt BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take 0)).length = 0 from rfl] at hPass1
  -- Pass 1: 0 .. pivIdx
  refine dq32_bufReaches_bind hPass1
    (fun _ _ _ ⟨_, _, _, hOut, _⟩ => by cases hOut)
    (fun nb nvs nrs m₁ ⟨sc1, hSc1Len, hBuf1, hOut, hM⟩ => by
      cases hOut; subst hM
      -- BLK 21: pivIdx ≠ len -> BLK 22
      buf_enter
      buf_pure 1
      have hNe : (BitVec.ofNat 64 pivIdx == BitVec.ofNat 64 len) = false := by
        rw [beq_eq_false_iff_ne]
        intro hEq
        have := congrArg BitVec.toNat hEq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pivIdx < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)] at this
        omega
      rw [hNe]
      buf_branch
      · next hc => cases hc
      · next _ =>
        -- BLK 22: push pivot to right
        let l1 := sortFilterLt BitVec.toNat pivVal.toNat (xs.take pivIdx)
        let r1 := sortFilterGe BitVec.toNat pivVal.toNat (xs.take pivIdx)
        have hSum1 : l1.length + r1.length = pivIdx := by
          have h := sortFilterLt_ge_len (key := BitVec.toNat) pivVal.toNat (xs.take pivIdx)
          rw [List.length_take, hXsLen, Nat.min_eq_left (by omega)] at h; exact h
        let sc2 := sc1.set (len - 1 - r1.length) pivVal
        have hSc2Len : sc2.length = len := by simp [sc2, hSc1Len]
        have hBuf2 : SortPartBuf sc2 len
            (sortFilterLt BitVec.toNat pivVal.toNat (xs.take (pivIdx + 1)))
            (sortFilterGe BitVec.toNat pivVal.toNat (xs.take (pivIdx + 1))) := by
          have hP := hBuf1.pushRight (by omega : l1.length + r1.length < len) pivVal
          rw [sortFilterLt_take_succ (by omega : pivIdx < xs.length),
            sortFilterGe_take_succ (by omega : pivIdx < xs.length),
            decide_eq_false (by omega : ¬ (pivVal.toNat < pivVal.toNat))]
          simpa only [Bool.false_eq_true, ↓reduceIte] using hP
        have hLcEq : (sortFilterLt BitVec.toNat pivVal.toNat (xs.take (pivIdx + 1))).length = l1.length := by
          rw [sortFilterLt_take_succ (by omega : pivIdx < xs.length),
            decide_eq_false (by omega : ¬ (pivVal.toNat < pivVal.toNat))]
          rfl
        buf_enter
        buf_pure 4
        buf_load 0
        · exact bufCell_read_u32List_addr ptr _ .full xs (i := pivIdx) rfl (by omega) (by omega)
        buf_pure 3
        buf_store 1
        · exact bufCell_write_u32List_addr scPtr _ sc1 (i := len - 1 - r1.length) pivVal
            (by
              have h := bv64_part_dst_addr scPtr len pivIdx l1.length r1.length false hSum1 (by omega) (by omega)
              simpa only [Bool.false_eq_true, ↓reduceIte] using h)
            (by omega) (by omega)
        buf_pure 2
        buf_br
        have hCurNext : (ptr + BitVec.ofNat 64 (4 * pivIdx)) + 4#64 =
            ptr + BitVec.ofNat 64 (4 * (pivIdx + 1)) := bv64_add_mul4_off ptr pivIdx 1
        have hRightNext : (scPtr + BitVec.ofNat 64 (4 * (len - pivIdx))) - 4#64 =
            scPtr + BitVec.ofNat 64 (4 * (len - (pivIdx + 1))) :=
          bv64_part_sub_off scPtr len pivIdx 1 (by omega)
        rw [hCurNext, hRightNext, ← hLcEq]
        -- Pass 2: pivIdx + 1 .. len
        refine dq32_bufReaches_bind
          (normal_part_pass_buf (scEnd := scPtr + BitVec.ofNat 64 (4 * len))
            hLenHi hXsLen hSc2Len hPtrVa hPivIdx (by omega) (Nat.le_refl len) hBuf2)
          (fun _ _ _ ⟨_, _, _, hOut2, _⟩ => by cases hOut2)
          (fun nb2 nvs2 nrs2 m₂ ⟨sc3, hSc3Len, hBuf3, hOut2, hM2⟩ => by
            cases hOut2; subst hM2
            -- BLK 21: len == len -> BLK 23
            buf_enter
            buf_pure 1
            simp only [beq_self_eq_true]
            buf_branch
            · next _ =>
              have hTakeAll : xs.take len = xs := List.take_of_length_le (by omega)
              rw [hTakeAll] at hBuf3 ⊢
              apply BufReaches.done
              exact ⟨sc3, hSc3Len, hBuf3, rfl, rfl⟩
            · next hc => cases hc rfl))

private theorem normal_rev_copy_buf {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls ptr scPtr limit' anc scEnd abEnd : BitVec 64}
    {leftWs rightWs sc : List (BitVec 32)} {len pivIdx : Nat}
    (hLenHi : len < 2 ^ 30) (hScLen : sc.length = len)
    (hSum : leftWs.length + rightWs.length = len)
    (hRightPos : 1 ≤ rightWs.length)
    (hBuf : SortPartBuf sc len leftWs rightWs) :
    ∀ (dstWs : List (BitVec 32)),
      dstWs.length = len →
      dstWs.take leftWs.length = leftWs →
      BufReaches dq32Pfn symAddr ab tls
        (fun out m' =>
          out = .jump 26
            [ .int .w64 (ptr + BitVec.ofNat 64 (4 * leftWs.length)),
              .int .w64 (BitVec.ofNat 64 rightWs.length),
              .int .w64 scPtr, .int .w64 ptr,
              .int .w64 (BitVec.ofNat 64 leftWs.length),
              .int .w64 (BitVec.ofNat 64 pivIdx),
              .int .w64 limit', .int .w64 (BitVec.ofNat 64 len),
              .int .w64 anc, .int .w64 scEnd,
              .int .w64 (BitVec.ofNat 64 (4 * pivIdx)), .int .w64 abEnd ] [] ∧
          m' = [BufCell.init ptr .full (u32ListBytes (leftWs ++ rightWs)),
                BufCell.init scPtr .full (u32ListBytes sc)])
        24
        [ .int .w64 (ptr + BitVec.ofNat 64 (4 * leftWs.length)),
          .int .w64 (BitVec.ofNat 64 rightWs.length),
          .int .w64 scPtr, .int .w64 ptr,
          .int .w64 (BitVec.ofNat 64 leftWs.length),
          .int .w64 (scPtr - 4#64),
          .int .w64 (BitVec.ofNat 64 pivIdx),
          .int .w64 limit', .int .w64 (BitVec.ofNat 64 len),
          .int .w64 anc, .int .w64 scEnd,
          .int .w64 (BitVec.ofNat 64 (4 * pivIdx)), .int .w64 abEnd ]
        []
        [BufCell.init ptr .full (u32ListBytes dstWs), BufCell.init scPtr .full (u32ListBytes sc)] := by
  intro dstWs hDstLen hDstTake
  -- Loop helper on BLK 25: `k` elements copied (`k < rightWs.length`), `rem = rightWs.length - k ≥ 1`
  have hLoop : ∀ (rem k : Nat) (cur : List (BitVec 32)),
      rightWs.length - k = rem → 1 ≤ rem →
      cur.length = len →
      cur.take (leftWs.length + k) = leftWs ++ rightWs.take k →
      BufReaches dq32Pfn symAddr ab tls
        (fun out m' =>
          out = .jump 26
            [ .int .w64 (ptr + BitVec.ofNat 64 (4 * leftWs.length)),
              .int .w64 (BitVec.ofNat 64 rightWs.length),
              .int .w64 scPtr, .int .w64 ptr,
              .int .w64 (BitVec.ofNat 64 leftWs.length),
              .int .w64 (BitVec.ofNat 64 pivIdx),
              .int .w64 limit', .int .w64 (BitVec.ofNat 64 len),
              .int .w64 anc, .int .w64 scEnd,
              .int .w64 (BitVec.ofNat 64 (4 * pivIdx)), .int .w64 abEnd ] [] ∧
          m' = [BufCell.init ptr .full (u32ListBytes (leftWs ++ rightWs)),
                BufCell.init scPtr .full (u32ListBytes sc)])
        25
        [ .int .w64 (ptr + BitVec.ofNat 64 (4 * leftWs.length)),
          .int .w64 (BitVec.ofNat 64 rightWs.length),
          .int .w64 (scPtr + BitVec.ofNat 64 (4 * (len - 1 - k))),
          .int .w64 (BitVec.ofNat 64 rem),
          .int .w64 (ptr + BitVec.ofNat 64 (4 * (leftWs.length + k))),
          .int .w64 scPtr, .int .w64 ptr,
          .int .w64 (BitVec.ofNat 64 leftWs.length),
          .int .w64 (BitVec.ofNat 64 pivIdx),
          .int .w64 limit', .int .w64 (BitVec.ofNat 64 len),
          .int .w64 anc, .int .w64 scEnd,
          .int .w64 (BitVec.ofNat 64 (4 * pivIdx)), .int .w64 abEnd ]
        []
        [BufCell.init ptr .full (u32ListBytes cur), BufCell.init scPtr .full (u32ListBytes sc)] := by
    intro rem
    induction rem with
    | zero => intro _ _ _ h1; omega
    | succ rem' ih =>
      intro k cur hRem _ hCurLen hCurTake
      have hkLt : k < rightWs.length := by omega
      let w := rightWs[k]'hkLt
      have hScGet : sc[len - 1 - k]'(by omega) = w :=
        sortPartBuf_right_get hBuf hScLen hSum hkLt
      let cur' := cur.set (leftWs.length + k) w
      have hCur'Len : cur'.length = len := by simp [cur', hCurLen]
      have hCur'Take : cur'.take (leftWs.length + (k + 1)) = leftWs ++ rightWs.take (k + 1) := by
        rw [show leftWs.length + (k + 1) = (leftWs.length + k) + 1 from by omega,
          drift_list_take_set_eq_append cur (leftWs.length + k) w (by omega),
          hCurTake, List.append_assoc, List.take_succ_eq_append_getElem hkLt]
      buf_enter
      buf_pure 2
      buf_load 1
      · exact bufCell_read_u32List_addr scPtr _ .full sc (i := len - 1 - k) rfl (by omega) (by omega)
      rw [hScGet]
      buf_pure 4
      buf_store 0
      · exact bufCell_write_u32List_addr ptr _ cur (i := leftWs.length + k) w rfl (by omega) (by omega)
      buf_pure 1
      have hNe : (BitVec.ofNat 64 (rem' + 1) != 1#64) = decide (rem' ≠ 0) := by
        simp only [ne_eq]
        by_cases h0 : rem' = 0
        · subst h0; simp
        · have hne : BitVec.ofNat 64 (rem' + 1) ≠ 1#64 := by
            intro hEq
            have := congrArg BitVec.toNat hEq
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem' + 1 < 2 ^ 64)] at this
            omega
          rw [decide_eq_true h0]
          exact decide_eq_true hne
      rw [hNe]
      buf_branch
      · next hCont =>
        have hPos : 1 ≤ rem' := by have := of_decide_eq_true hCont; omega
        have hSrcNext : (scPtr + BitVec.ofNat 64 (4 * (len - 1 - k))) + 0xfffffffffffffffc#64 =
            scPtr + BitVec.ofNat 64 (4 * (len - 1 - (k + 1))) := by
          have h1 : 4 * (len - 1 - k) = 4 * (len - 1 - (k + 1)) + 4 := by omega
          rw [h1, BitVec.ofNat_add]; bv_omega
        have hRemNext : BitVec.ofNat 64 (rem' + 1) - 1#64 = BitVec.ofNat 64 rem' := by
          rw [BitVec.ofNat_add]; bv_omega
        have hDstNext : (ptr + BitVec.ofNat 64 (4 * (leftWs.length + k))) + 4#64 =
            ptr + BitVec.ofNat 64 (4 * (leftWs.length + (k + 1))) := by
          have h1 : 4 * (leftWs.length + (k + 1)) = 4 * (leftWs.length + k) + 4 := by omega
          rw [h1, BitVec.ofNat_add]; bv_omega
        rw [hSrcNext, hRemNext, hDstNext]
        exact ih (k + 1) cur' (by omega) hPos hCur'Len hCur'Take
      · next hDone =>
        have hZero : rem' = 0 := by
          have : ¬ (rem' ≠ 0) := fun hc => hDone (decide_eq_true hc)
          omega
        have hkEnd : k + 1 = rightWs.length := by omega
        have hCurEq : cur.set (leftWs.length + k) w = leftWs ++ rightWs := by
          have hAll : cur'.take len = cur' := List.take_of_length_le (by omega)
          have h1 : leftWs.length + (k + 1) = len := by omega
          calc cur.set (leftWs.length + k) w = cur' := rfl
            _ = cur'.take len := hAll.symm
            _ = cur'.take (leftWs.length + (k + 1)) := by rw [h1]
            _ = leftWs ++ rightWs.take (k + 1) := hCur'Take
            _ = leftWs ++ rightWs := by rw [hkEnd, List.take_of_length_le (Nat.le_refl _)]
        simp only [List.cons_append, List.nil_append]
        rw [hCurEq]
        apply BufReaches.done
        exact ⟨rfl, rfl⟩
  -- Step BLK 24 -> BLK 25
  buf_enter
  buf_pure 7
  buf_br
  have hSrc0 : (scPtr - 4#64) + (BitVec.ofNat 64 len <<< 2) =
      scPtr + BitVec.ofNat 64 (4 * (len - 1 - 0)) := by
    rw [dq32_shl2 (by omega)]
    have h1 : 4 * len = 4 * (len - 1 - 0) + 4 := by omega
    rw [h1, BitVec.ofNat_add]; bv_omega
  have hDst0 : ptr + BitVec.ofNat 64 (4 * leftWs.length) =
      ptr + BitVec.ofNat 64 (4 * (leftWs.length + 0)) := by simp
  rw [hSrc0, hDst0]
  exact hLoop rightWs.length 0 dstWs (by omega) hRightPos hDstLen (by simpa using hDstTake)

set_option maxHeartbeats 800000 in
/-- Normal `< pivot` stable partition (`BLK 13..26 → BLK 30` if `leftLen = 0`, else `BLK 27`). -/
public theorem driftQuicksortU32_normal_part_wp {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {d scLen mcs pivIdx : Nat} {scPtr ptr limit' anc abEnd : BitVec 64}
    {xs : List (BitVec 32)} {F : SepProp}
    [∀ vs, AtomSep.IPM.ElimBupd (post vs)]
    [∀ vs, AtomSep.IPM.ElimBupd (tailPost vs)]
    (hMemcpyNone : P.fns 3 = none)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ext.calls 3 15 (V4CallSpec.ofCallSpecExact 15 3 0 (ipnsortMemcpySpec dq dstBs srcBs mcs)))
    (hLenLo : 33 ≤ xs.length) (hLenHi : xs.length < 2 ^ 30)
    (hScCap : xs.length ≤ scLen) (hScBound : 4 * scLen ≤ 2 ^ 63)
    (hPivIdx : pivIdx < xs.length)
    (hCont30 :
      (∀ x ∈ xs, (xs[pivIdx]'hPivIdx).toNat ≤ x.toNat) →
      (ptsTo ptr .full (u32ListBytes xs) ∗ ptsToUninit scPtr (4 * scLen) ∗
        ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        driftQuicksortU32_l2 ab post tailPost onExit 30
        [ .int .w64 scPtr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 pivIdx),
          .int .w64 limit', .int .w64 (BitVec.ofNat 64 xs.length),
          .int .w64 (scPtr + BitVec.ofNat 64 (4 * xs.length)),
          .int .w64 (BitVec.ofNat 64 (4 * pivIdx)), .int .w64 abEnd ])
    (hCont28 :
      let leftWs := sortFilterLt BitVec.toNat (xs[pivIdx]'hPivIdx).toNat xs
      let rightWs := sortFilterGe BitVec.toNat (xs[pivIdx]'hPivIdx).toNat xs
      1 ≤ leftWs.length → 1 ≤ rightWs.length →
      (ptsTo ptr .full (u32ListBytes (leftWs ++ rightWs)) ∗ ptsToUninit scPtr (4 * scLen) ∗
        ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        driftQuicksortU32_l2 ab post tailPost onExit 28
        [ .int .w64 (ptr + BitVec.ofNat 64 (4 * leftWs.length)),
          .int .w64 (BitVec.ofNat 64 rightWs.length),
          .int .w64 scPtr, .int .w64 ptr,
          .int .w64 (BitVec.ofNat 64 leftWs.length),
          .int .w64 limit', .int .w64 anc, .int .w64 abEnd ]) :
    (ptsTo ptr .full (u32ListBytes xs) ∗ ptsToUninit scPtr (4 * scLen) ∗
      ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F) ⊢
    wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
      driftQuicksortU32_l2 ab post tailPost onExit 13
      [ .int .w64 scPtr, .int .w64 ptr, .int .w64 (scPtr - 4#64),
        .int .w64 (BitVec.ofNat 64 pivIdx), .int .w64 limit',
        .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 anc,
        .int .w64 (scPtr + BitVec.ofNat 64 (4 * xs.length)),
        .int .w64 (BitVec.ofNat 64 (4 * pivIdx)), .int .w64 abEnd ] := by
  let len := xs.length
  let pivVal := xs[pivIdx]'hPivIdx
  have hXsLen : xs.length = len := rfl
  -- Extract ptr VA bound
  apply Entails.trans (sepConj_mono
    (extract_pers (ptsTo_u32List_va_addr_bound ptr .full xs (by omega))) Entails.rfl)
  apply Entails.trans (by sep_perm :
    _ ⊢ ⌜ptr.toNat + 4 * xs.length ≤ USER_VA_LIMIT⌝ ∗
      (ptsTo ptr .full (u32ListBytes xs) ∗ ptsToUninit scPtr (4 * scLen) ∗
        ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F))
  apply pure_sepConj_elim_left; intro hPtrVaRaw
  have hPtrVa : ptr.toNat + 4 * len ≤ 2 ^ 48 := by
    simp only [USER_VA_LIMIT, hXsLen] at hPtrVaRaw; omega
  -- Split & materialize scPtr[0..4*len) at BLK 13 (leading load!)
  haveI : AtomSep.IPM.ElimUninit
      (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        driftQuicksortU32_l2 ab post tailPost onExit 13
        [ .int .w64 scPtr, .int .w64 ptr, .int .w64 (scPtr - 4#64),
          .int .w64 (BitVec.ofNat 64 pivIdx), .int .w64 limit',
          .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 anc,
          .int .w64 (scPtr + BitVec.ofNat 64 (4 * xs.length)),
          .int .w64 (BitVec.ofNat 64 (4 * pivIdx)), .int .w64 abEnd ]) :=
    elimUninit_wpBlockTerm_of_leadingLoad (Or.inl rfl)
  apply Entails.trans (sepConj_mono Entails.rfl (sepConj_mono
    (ptsToUninit_split_ent scPtr (4 * len) (4 * scLen) (by omega) (by omega)) Entails.rfl))
  rw [show 4 * scLen - 4 * len = 4 * (scLen - len) from by omega]
  apply Entails.trans (by sep_perm :
    _ ⊢ ptsToUninit scPtr (4 * len) ∗
      (ptsTo ptr .full (u32ListBytes xs) ∗
        ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len)) (4 * (scLen - len)) ∗
        ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F))
  refine ptsToUninit_elim_u32List (base := scPtr) (n := len) fun sc hScLen => ?_
  -- Extract scPtr VA bound for memcpy
  apply Entails.trans (sepConj_mono
    (extract_pers (ptsTo_u32List_va_addr_bound scPtr .full sc (by omega))) Entails.rfl)
  apply Entails.trans (by sep_perm :
    _ ⊢ ⌜scPtr.toNat + 4 * sc.length ≤ USER_VA_LIMIT⌝ ∗
      (ptsTo scPtr .full (u32ListBytes sc) ∗ ptsTo ptr .full (u32ListBytes xs) ∗
        ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len)) (4 * (scLen - len)) ∗
        ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F))
  apply pure_sepConj_elim_left; intro hScVaRaw
  have hScVa : scPtr.toNat + 4 * len ≤ 2 ^ 48 := by
    simp only [USER_VA_LIMIT, hScLen] at hScVaRaw; omega
  -- Step BLK 13 (load scCap, check scCap < len) -> BLK 14
  prog_steps
  have hNotPanic : (BitVec.ofNat 64 scLen).ult (BitVec.ofNat 64 len) = false := by
    rw [bv64_ult_ofNat_iff (by omega) (by omega), decide_eq_false (by omega)]
  rw [hNotPanic]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- Lift normal_part_two_pass_buf (BLK 14 -> BLK 23)
  have hBuf14 := normal_part_two_pass_buf (symAddr := ext.symAddr) (ab := ab) (tls := cfg.tlsBase)
    (ptr := ptr) (scPtr := scPtr) (scM4 := scPtr - 4#64) (limit' := limit') (anc := anc)
    (abEnd := abEnd) hLenHi hXsLen hScLen hPtrVa hPivIdx
  have hLift14 := dq32_wpBlockTerm_of_bufReaches_empty (P := P) (ext := ext) (cfg := cfg)
    (onExit := onExit) (d := d) (fn := driftQuicksortU32_l2) (ab := ab)
    (post := post) (tailPost := tailPost)
    (F := ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len)) (4 * (scLen - len)) ∗
      ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F)
    hBuf14
    (fun nb nvs nrs m' ⟨sc1, hSc1Len, hPartBuf, hOut, hM⟩ => by
      cases hOut; subst hM
      simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]
      let leftWs := sortFilterLt BitVec.toNat pivVal.toNat xs
      let rightWs := sortFilterGe BitVec.toNat pivVal.toNat xs
      have hSum : leftWs.length + rightWs.length = len :=
        sortFilterLt_ge_len (key := BitVec.toNat) pivVal.toNat xs
      have hRightPos : 1 ≤ rightWs.length :=
        sortFilterGe_pos_of_mem (List.getElem_mem hPivIdx) (Nat.le_refl _)
      have hScTake : sc1.take leftWs.length = leftWs := hPartBuf.2.2.1
      -- Step BLK 23 up to memcpy(ptr, scPtr, 4 * leftWs.length)
      prog_steps
      rw [dq32_shl2 (k := leftWs.length) (by omega)]
      rw [ptsTo_u32List_split_at ptr .full xs leftWs.length (by omega) (by omega),
        ptsTo_u32List_split_at scPtr .full sc1 leftWs.length (by omega) (by omega)]
      prog_ext_call (hMemcpy .full (u32ListBytes (xs.take leftWs.length)) (u32ListBytes (sc1.take leftWs.length))) with
        (ptsTo (ptr + BitVec.ofNat 64 (4 * leftWs.length)) .full (u32ListBytes (xs.drop leftWs.length)) ∗
          ptsTo (scPtr + BitVec.ofNat 64 (4 * leftWs.length)) .full (u32ListBytes (sc1.drop leftWs.length)) ∗
          ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len)) (4 * (scLen - len)) ∗
          ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F)
      · simp only [V4CallSpec.ofCallSpecExact, ipnsortMemcpySpec, CallSpec.fn3_void,
          Bridges.mkV4GprSpec, CallSpec.a64, matchGprList, CallSpec.listGetD, AbiVal.as64,
          List.map_cons, List.map_nil]
        refine Entails.trans (by sep_perm) (sepConj_mono (pure_sepConj_intro_left ?_ Entails.rfl) Entails.rfl)
        simp only [u32ListBytes_length, List.length_take, hXsLen, hSc1Len,
          Nat.min_eq_left (by omega : leftWs.length ≤ len),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * leftWs.length < 2 ^ 64)]
        exact ⟨trivial, trivial, by omega, by omega⟩
      intro rets
      cases rets with
      | cons _ _ =>
        simp only [V4CallSpec.ofCallSpecExact, ipnsortMemcpySpec, CallSpec.fn3_void,
          Bridges.mkV4GprSpec, matchGprList]
        exact Entails.trans (by sep_perm : ⌜False⌝ ∗ _ ⊢ ⌜False⌝ ∗ _) (pure_sepConj_elim_left False.elim)
      | nil =>
        simp only [V4CallSpec.ofCallSpecExact, ipnsortMemcpySpec, CallSpec.fn3_void,
          Bridges.mkV4GprSpec, CallSpec.a64, matchGprList, CallSpec.listGetD, AbiVal.as64,
          List.map_cons, List.map_nil]
        -- Recombine ptr = leftWs ++ xs.drop leftWs.length, scPtr = sc1
        let dstWs := leftWs ++ xs.drop leftWs.length
        have hDstLen : dstWs.length = len := by
          simp only [dstWs, List.length_append, List.length_drop, hXsLen]; omega
        have hDstTake : dstWs.take leftWs.length = leftWs := by
          simp only [dstWs, List.take_append_of_le_length (Nat.le_refl _), List.take_of_length_le (Nat.le_refl _)]
        have hPtrRecomb : (ptsTo ptr .full (u32ListBytes (sc1.take leftWs.length)) ∗
            ptsTo (ptr + BitVec.ofNat 64 (4 * leftWs.length)) .full (u32ListBytes (xs.drop leftWs.length))) =
            ptsTo ptr .full (u32ListBytes dstWs) := by
          have hSp := ptsTo_u32List_split_at ptr .full dstWs leftWs.length (by omega) (by omega)
          have hDropEq : dstWs.drop leftWs.length = xs.drop leftWs.length := by
            simp only [dstWs, List.drop_append, List.drop_eq_nil_of_le (Nat.le_refl _),
              List.nil_append, Nat.sub_self, List.drop_zero]
          rw [hDstTake, hDropEq] at hSp
          rw [hScTake, ← hSp]
        have hScRecomb : (ptsTo scPtr .full (u32ListBytes (sc1.take leftWs.length)) ∗
            ptsTo (scPtr + BitVec.ofNat 64 (4 * leftWs.length)) .full (u32ListBytes (sc1.drop leftWs.length))) =
            ptsTo scPtr .full (u32ListBytes sc1) :=
          (ptsTo_u32List_split_at scPtr .full sc1 leftWs.length (by omega) (by omega)).symm
        apply Entails.trans (by sep_perm :
          _ ⊢ (ptsTo ptr .full (u32ListBytes (sc1.take leftWs.length)) ∗
                ptsTo (ptr + BitVec.ofNat 64 (4 * leftWs.length)) .full (u32ListBytes (xs.drop leftWs.length))) ∗
              (ptsTo scPtr .full (u32ListBytes (sc1.take leftWs.length)) ∗
                ptsTo (scPtr + BitVec.ofNat 64 (4 * leftWs.length)) .full (u32ListBytes (sc1.drop leftWs.length))) ∗
              ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len)) (4 * (scLen - len)) ∗
              ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F)
        rw [hPtrRecomb, hScRecomb]
        -- Finish BLK 23: len ≠ leftWs.length -> BLK 24
        prog_steps
        rw [dq32_shl2 (k := leftWs.length) (by omega)]
        have hSubRight : BitVec.ofNat 64 len - BitVec.ofNat 64 leftWs.length =
            BitVec.ofNat 64 rightWs.length := by
          have h1 : len = leftWs.length + rightWs.length := hSum.symm
          have h2 : BitVec.ofNat 64 len = BitVec.ofNat 64 leftWs.length + BitVec.ofNat 64 rightWs.length := by
            rw [h1, BitVec.ofNat_add]
          rw [h2]; bv_omega
        have hNeLen : (BitVec.ofNat 64 len == BitVec.ofNat 64 leftWs.length) = false := by
          rw [beq_eq_false_iff_ne]
          intro hEq
          have := congrArg BitVec.toNat hEq
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : leftWs.length < 2 ^ 64)] at this
          omega
        rw [hSubRight, hNeLen]
        simp only [Bool.false_eq_true, ↓reduceIte]
        -- Lift normal_rev_copy_buf (BLK 24..25 -> BLK 26)
        have hBuf24 := normal_rev_copy_buf (symAddr := ext.symAddr) (ab := ab) (tls := cfg.tlsBase)
          (ptr := ptr) (scPtr := scPtr) (limit' := limit') (anc := anc)
          (scEnd := scPtr + BitVec.ofNat 64 (4 * len)) (abEnd := abEnd)
          (pivIdx := pivIdx) hLenHi hSc1Len hSum hRightPos hPartBuf dstWs hDstLen hDstTake
        have hLift24 := dq32_wpBlockTerm_of_bufReaches_empty (P := P) (ext := ext) (cfg := cfg)
          (onExit := onExit) (d := d) (fn := driftQuicksortU32_l2) (ab := ab)
          (post := post) (tailPost := tailPost)
          (F := ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len)) (4 * (scLen - len)) ∗
            ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F)
          hBuf24
          (fun nb2 nvs2 nrs2 m2 ⟨hOut2, hM2⟩ => by
            cases hOut2; subst hM2
            simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]
            -- Step BLK 26: check leftWs.length == 0
            prog_steps
            prog_branch
            · next hZero =>
              have hL0 : leftWs.length = 0 := by
                have hEq := of_decide_eq_true hZero
                have := congrArg BitVec.toNat hEq
                simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : leftWs.length < 2 ^ 64)] at this
                exact this
              obtain ⟨hLNil, hRAll, hAllGe⟩ := sortFilterLt_nil_imp_ge_eq (key := BitVec.toNat) hL0
              have hAppEq : leftWs ++ rightWs = xs := by
                show sortFilterLt BitVec.toNat pivVal.toNat xs ++ sortFilterGe BitVec.toNat pivVal.toNat xs = xs
                rw [hLNil, hRAll]; rfl
              rw [hAppEq]
              haveI : ∀ vs, AtomSep.IPM.ElimBupd
                  (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
                    driftQuicksortU32_l2 ab post tailPost onExit 30 vs) := fun _ =>
                dq32_elimBupd_blk_eff (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
              apply Entails.trans (by sep_perm :
                _ ⊢ ptsTo scPtr .full (u32ListBytes sc1) ∗
                  ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len)) (4 * (scLen - len)) ∗
                  (ptsTo ptr .full (u32ListBytes xs) ∗
                    ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F))
              refine dq32_reclaim_sc hSc1Len hScCap (by omega) ?_
              exact Entails.trans (by sep_perm) (hCont30 hAllGe)
            · next hNonZero =>
              have hLPos : 1 ≤ leftWs.length := by
                by_cases h0 : leftWs.length = 0
                · exact False.elim (hNonZero (by simp [h0]))
                · omega
              -- Step BLK 27: len < leftWs.length is false (dead BLK 78) -> BLK 28
              prog_steps
              have hNotLt27 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 leftWs.length) = false := by
                rw [bv64_ult_ofNat_iff (by omega) (by omega), decide_eq_false (by omega)]
              rw [hNotLt27]
              simp only [Bool.false_eq_true, ↓reduceIte]
              haveI : ∀ vs, AtomSep.IPM.ElimBupd
                  (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
                    driftQuicksortU32_l2 ab post tailPost onExit 28 vs) := fun _ =>
                dq32_elimBupd_blk_eff (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
              apply Entails.trans (by sep_perm :
                _ ⊢ ptsTo scPtr .full (u32ListBytes sc1) ∗
                  ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len)) (4 * (scLen - len)) ∗
                  (ptsTo ptr .full (u32ListBytes (leftWs ++ rightWs)) ∗
                    ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F))
              refine dq32_reclaim_sc hSc1Len hScCap (by omega) ?_
              exact Entails.trans (by sep_perm) (hCont28 hLPos hRightPos))
          (fun _ _ _ ⟨hOut2, _⟩ => by cases hOut2)
        apply Entails.trans _ hLift24
        simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]
        sep_perm)
    (fun _ _ _ ⟨_, _, _, hOut, _⟩ => by cases hOut)
  apply Entails.trans _ hLift14
  simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]
  sep_perm

/-! ## Section 3: Equal-to-Ancestor `≤` Partition (`BLK 30..43 → BLK 76` or `BLK 44`) -/

set_option maxHeartbeats 800000 in
private theorem eq_anc_part_4x_buf {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls ptr scPtr limit' abEnd : BitVec 64}
    {xs : List (BitVec 32)} {len pivIdx endIdx : Nat}
    (hLenHi : len < 2 ^ 30) (hXsLen : xs.length = len)
    (hPtrVa : ptr.toNat + 4 * len ≤ 2 ^ 48)
    (hPivIdx : pivIdx < len) (hEndLe : endIdx ≤ len) :
    ∀ (rem : Nat) (i : Nat) (sc : List (BitVec 32)),
      endIdx - i = rem → i + 4 ≤ endIdx →
      sc.length = len →
      SortPartBuf sc len
        (sortFilterLe BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take i))
        (sortFilterGt BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take i)) →
      BufReaches dq32Pfn symAddr ab tls
        (fun out m' =>
          ∃ i' : Nat, ∃ sc' : List (BitVec 32),
            i' ≤ endIdx ∧ endIdx < i' + 4 ∧ sc'.length = len ∧
            SortPartBuf sc' len
              (sortFilterLe BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take i'))
              (sortFilterGt BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take i')) ∧
            out = .jump 35
              [ .int .w64 (ptr + BitVec.ofNat 64 (4 * i')),
                .int .w64 scPtr, .int .w64 ptr,
                .int .w64 (BitVec.ofNat 64 endIdx),
                .int .w64 limit', .int .w64 (BitVec.ofNat 64 len),
                .int .w64 (BitVec.ofNat 64 (sortFilterLe BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take i')).length),
                .int .w64 (scPtr + BitVec.ofNat 64 (4 * (len - i'))),
                .int .w64 (BitVec.ofNat 64 (4 * pivIdx)), .int .w64 abEnd ] [] ∧
            m' = [BufCell.init ptr .full (u32ListBytes xs), BufCell.init scPtr .full (u32ListBytes sc')])
        34
        [ .int .w64 (ptr + BitVec.ofNat 64 (4 * i)),
          .int .w64 (ptr + BitVec.ofNat 64 (4 * (endIdx - 3))),
          .int .w64 ((xs[pivIdx]'(by omega)).zeroExtend 64),
          .int .w64 scPtr, .int .w64 ptr,
          .int .w64 (BitVec.ofNat 64 endIdx),
          .int .w64 limit', .int .w64 (BitVec.ofNat 64 len),
          .int .w64 (BitVec.ofNat 64 (sortFilterLe BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take i)).length),
          .int .w64 (scPtr + BitVec.ofNat 64 (4 * (len - i))),
          .int .w64 (BitVec.ofNat 64 (4 * pivIdx)), .int .w64 abEnd ]
        []
        [BufCell.init ptr .full (u32ListBytes xs), BufCell.init scPtr .full (u32ListBytes sc)] := by
  let pivVal := xs[pivIdx]'(by omega)
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro i sc hRem hI4 hScLen hBuf
    let l0 := sortFilterLe BitVec.toNat pivVal.toNat (xs.take i)
    let r0 := sortFilterGt BitVec.toNat pivVal.toNat (xs.take i)
    have hSum0 : l0.length + r0.length = i := by
      have h := sortFilterLe_gt_len (key := BitVec.toNat) pivVal.toNat (xs.take i)
      rw [List.length_take, hXsLen, Nat.min_eq_left (by omega)] at h; exact h
    let x0 := xs[i]'(by omega)
    let x1 := xs[i + 1]'(by omega)
    let x2 := xs[i + 2]'(by omega)
    let x3 := xs[i + 3]'(by omega)
    -- Step 0 (x0)
    let g0 := decide (x0.toNat ≤ pivVal.toNat)
    let sc1 := sc.set (if g0 then l0.length else len - 1 - r0.length) x0
    have hBuf1 := sortPartBuf_step_le hXsLen (by omega : i < len) hBuf
    let l1 := sortFilterLe BitVec.toNat pivVal.toNat (xs.take (i + 1))
    let r1 := sortFilterGt BitVec.toNat pivVal.toNat (xs.take (i + 1))
    have hL1Len : l1.length = if g0 then l0.length + 1 else l0.length := by
      by_cases h0 : x0.toNat ≤ pivVal.toNat <;>
        simp [l1, l0, g0, x0, pivVal, sortFilterLe_take_succ (by omega : i < xs.length), h0]
    have hSum1 : l1.length + r1.length = i + 1 := by
      have h := sortFilterLe_gt_len (key := BitVec.toNat) pivVal.toNat (xs.take (i + 1))
      rw [List.length_take, hXsLen, Nat.min_eq_left (by omega)] at h; exact h
    have hSc1Len : sc1.length = len := by simp [sc1, hScLen]
    -- Step 1 (x1)
    let g1 := decide (x1.toNat ≤ pivVal.toNat)
    let sc2 := sc1.set (if g1 then l1.length else len - 1 - r1.length) x1
    have hBuf2 := sortPartBuf_step_le hXsLen (by omega : i + 1 < len) hBuf1
    let l2 := sortFilterLe BitVec.toNat pivVal.toNat (xs.take (i + 2))
    let r2 := sortFilterGt BitVec.toNat pivVal.toNat (xs.take (i + 2))
    have hL2Len : l2.length = if g1 then l1.length + 1 else l1.length := by
      by_cases h1 : x1.toNat ≤ pivVal.toNat <;>
        simp [l2, l1, g1, x1, pivVal, sortFilterLe_take_succ (by omega : i + 1 < xs.length), h1]
    have hSum2 : l2.length + r2.length = i + 2 := by
      have h := sortFilterLe_gt_len (key := BitVec.toNat) pivVal.toNat (xs.take (i + 2))
      rw [List.length_take, hXsLen, Nat.min_eq_left (by omega)] at h; exact h
    have hSc2Len : sc2.length = len := by simp [sc2, hSc1Len]
    -- Step 2 (x2)
    let g2 := decide (x2.toNat ≤ pivVal.toNat)
    let sc3 := sc2.set (if g2 then l2.length else len - 1 - r2.length) x2
    have hBuf3 := sortPartBuf_step_le hXsLen (by omega : i + 2 < len) hBuf2
    let l3 := sortFilterLe BitVec.toNat pivVal.toNat (xs.take (i + 3))
    let r3 := sortFilterGt BitVec.toNat pivVal.toNat (xs.take (i + 3))
    have hL3Len : l3.length = if g2 then l2.length + 1 else l2.length := by
      by_cases h2 : x2.toNat ≤ pivVal.toNat <;>
        simp [l3, l2, g2, x2, pivVal, sortFilterLe_take_succ (by omega : i + 2 < xs.length), h2]
    have hSum3 : l3.length + r3.length = i + 3 := by
      have h := sortFilterLe_gt_len (key := BitVec.toNat) pivVal.toNat (xs.take (i + 3))
      rw [List.length_take, hXsLen, Nat.min_eq_left (by omega)] at h; exact h
    have hSc3Len : sc3.length = len := by simp [sc3, hSc2Len]
    -- Step 3 (x3)
    let g3 := decide (x3.toNat ≤ pivVal.toNat)
    let sc4 := sc3.set (if g3 then l3.length else len - 1 - r3.length) x3
    have hBuf4 := sortPartBuf_step_le hXsLen (by omega : i + 3 < len) hBuf3
    let l4 := sortFilterLe BitVec.toNat pivVal.toNat (xs.take (i + 4))
    have hL4Len : l4.length = if g3 then l3.length + 1 else l3.length := by
      by_cases h3 : x3.toNat ≤ pivVal.toNat <;>
        simp [l4, l3, g3, x3, pivVal, sortFilterLe_take_succ (by omega : i + 3 < xs.length), h3]
    have hSc4Len : sc4.length = len := by simp [sc4, hSc3Len]
    -- Execute BLK 34
    buf_enter
    buf_load 0
    · exact dq32_bufCell_read_u32List_w64_addr ptr _ .full xs (i := i) rfl (by omega) (by omega)
    buf_pure 24
    rw [dq32PackU32Pair_lo, dq32PackU32Pair_hi, bv64_next_lc_of_gt, ← hL1Len]
    buf_store 1
    · exact bufCell_write_u32List_addr scPtr _ sc (i := if g0 then l0.length else len - 1 - r0.length) x0
        (by
          rw [bv32_ule_decide]
          exact bv64_part_dst_addr scPtr len i l0.length r0.length g0 hSum0 (by omega) (by omega))
        (by cases g0 <;> simp <;> omega) (by omega)
    buf_pure 7
    rw [bv64_next_lc_of_gt, ← hL2Len]
    buf_load 0
    · exact dq32_bufCell_read_u32List_w64_addr ptr _ .full xs (i := i + 2)
        (bv64_add_mul4_off ptr i 2) (by omega) (by omega)
    buf_pure 7
    rw [dq32PackU32Pair_lo, dq32PackU32Pair_hi]
    buf_store 1
    · exact bufCell_write_u32List_addr scPtr _ sc1 (i := if g1 then l1.length else len - 1 - r1.length) x1
        (by
          rw [bv32_ule_decide]
          exact bv64_part_dst_addr_sub scPtr len i l1.length r1.length 1 g1 (by omega) (by omega) (by omega))
        (by cases g1 <;> simp [hSc1Len] <;> omega) (by omega)
    buf_pure 8
    buf_store 1
    · exact bufCell_write_u32List_addr scPtr _ sc2 (i := if g2 then l2.length else len - 1 - r2.length) x2
        (by
          rw [bv32_ule_decide]
          exact bv64_part_dst_addr_sub scPtr len i l2.length r2.length 2 g2 (by omega) (by omega) (by omega))
        (by cases g2 <;> simp [hSc2Len] <;> omega) (by omega)
    buf_pure 14
    rw [bv64_next_lc_of_gt, ← hL3Len, bv64_next_lc_of_gt, ← hL4Len]
    buf_store 1
    · exact bufCell_write_u32List_addr scPtr _ sc3 (i := if g3 then l3.length else len - 1 - r3.length) x3
        (by
          rw [bv32_ule_decide]
          exact bv64_part_dst_addr_sub scPtr len i l3.length r3.length 3 g3 (by omega) (by omega) (by omega))
        (by cases g3 <;> simp [hSc3Len] <;> omega) (by omega)
    buf_pure 1
    have hCur4 : (ptr + BitVec.ofNat 64 (4 * i)) + 16#64 = ptr + BitVec.ofNat 64 (4 * (i + 4)) :=
      bv64_add_mul4_off ptr i 4
    have hRight4 : (scPtr + BitVec.ofNat 64 (4 * (len - i))) - 16#64 =
        scPtr + BitVec.ofNat 64 (4 * (len - (i + 4))) :=
      bv64_part_sub_off scPtr len i 4 (by omega)
    rw [hCur4, hRight4, bv64_ptr_ult_iff ptr len (i + 4) (endIdx - 3) hPtrVa (by omega) (by omega)]
    buf_branch
    · next hCont =>
      have hNext : i + 4 + 4 ≤ endIdx := by
        have := of_decide_eq_true hCont; omega
      exact ih (endIdx - (i + 4)) (by omega) (i + 4) sc4 rfl hNext hSc4Len hBuf4
    · next hStop =>
      have hDone : endIdx < i + 4 + 4 := by
        have : ¬ (i + 4 < endIdx - 3) := fun hc => hStop (decide_eq_true hc)
        omega
      apply BufReaches.done
      exact ⟨i + 4, sc4, by omega, hDone, hSc4Len, hBuf4, rfl, rfl⟩

private theorem eq_anc_part_1x_buf {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls ptr scPtr limit' abEnd : BitVec 64}
    {xs : List (BitVec 32)} {len pivIdx endIdx : Nat}
    (hLenHi : len < 2 ^ 30) (hXsLen : xs.length = len)
    (hPtrVa : ptr.toNat + 4 * len ≤ 2 ^ 48)
    (hPivIdx : pivIdx < len) (hEndLe : endIdx ≤ len) :
    ∀ (rem : Nat) (i : Nat) (sc : List (BitVec 32)),
      endIdx - i = rem → i < endIdx →
      sc.length = len →
      SortPartBuf sc len
        (sortFilterLe BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take i))
        (sortFilterGt BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take i)) →
      BufReaches dq32Pfn symAddr ab tls
        (fun out m' =>
          ∃ sc' : List (BitVec 32),
            sc'.length = len ∧
            SortPartBuf sc' len
              (sortFilterLe BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take endIdx))
              (sortFilterGt BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take endIdx)) ∧
            out = .jump 38
              [ .int .w64 (ptr + BitVec.ofNat 64 (4 * endIdx)),
                .int .w64 scPtr, .int .w64 ptr,
                .int .w64 (BitVec.ofNat 64 endIdx),
                .int .w64 limit', .int .w64 (BitVec.ofNat 64 len),
                .int .w64 (BitVec.ofNat 64 (sortFilterLe BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take endIdx)).length),
                .int .w64 (scPtr + BitVec.ofNat 64 (4 * (len - endIdx))),
                .int .w64 (BitVec.ofNat 64 (4 * pivIdx)), .int .w64 abEnd ] [] ∧
            m' = [BufCell.init ptr .full (u32ListBytes xs), BufCell.init scPtr .full (u32ListBytes sc')])
        37
        [ .int .w64 (ptr + BitVec.ofNat 64 (4 * i)),
          .int .w64 (ptr + BitVec.ofNat 64 (4 * endIdx)),
          .int .w64 ((xs[pivIdx]'(by omega)).zeroExtend 64),
          .int .w64 scPtr, .int .w64 ptr,
          .int .w64 (BitVec.ofNat 64 endIdx),
          .int .w64 limit', .int .w64 (BitVec.ofNat 64 len),
          .int .w64 (BitVec.ofNat 64 (sortFilterLe BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take i)).length),
          .int .w64 (scPtr + BitVec.ofNat 64 (4 * (len - i))),
          .int .w64 (BitVec.ofNat 64 (4 * pivIdx)), .int .w64 abEnd ]
        []
        [BufCell.init ptr .full (u32ListBytes xs), BufCell.init scPtr .full (u32ListBytes sc)] := by
  let pivVal := xs[pivIdx]'(by omega)
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro i sc hRem hI hScLen hBuf
    let l0 := sortFilterLe BitVec.toNat pivVal.toNat (xs.take i)
    let r0 := sortFilterGt BitVec.toNat pivVal.toNat (xs.take i)
    have hSum0 : l0.length + r0.length = i := by
      have h := sortFilterLe_gt_len (key := BitVec.toNat) pivVal.toNat (xs.take i)
      rw [List.length_take, hXsLen, Nat.min_eq_left (by omega)] at h; exact h
    let x0 := xs[i]'(by omega)
    let g0 := decide (x0.toNat ≤ pivVal.toNat)
    let sc1 := sc.set (if g0 then l0.length else len - 1 - r0.length) x0
    have hBuf1 := sortPartBuf_step_le hXsLen (by omega : i < len) hBuf
    let l1 := sortFilterLe BitVec.toNat pivVal.toNat (xs.take (i + 1))
    have hL1Len : l1.length = if g0 then l0.length + 1 else l0.length := by
      by_cases h0 : x0.toNat ≤ pivVal.toNat <;>
        simp [l1, l0, g0, x0, pivVal, sortFilterLe_take_succ (by omega : i < xs.length), h0]
    have hSc1Len : sc1.length = len := by simp [sc1, hScLen]
    buf_enter
    buf_pure 2
    buf_load 0
    · exact bufCell_read_u32List_addr ptr _ .full xs (i := i) rfl (by omega) (by omega)
    buf_pure 8
    buf_store 1
    · exact bufCell_write_u32List_addr scPtr _ sc (i := if g0 then l0.length else len - 1 - r0.length) x0
        (by
          rw [bv32_ule_decide]
          exact bv64_part_dst_addr scPtr len i l0.length r0.length g0 hSum0 (by omega) (by omega))
        (by cases g0 <;> simp <;> omega) (by omega)
    buf_pure 5
    have hCur1 : (ptr + BitVec.ofNat 64 (4 * i)) + 4#64 = ptr + BitVec.ofNat 64 (4 * (i + 1)) :=
      bv64_add_mul4_off ptr i 1
    have hRight1 : (scPtr + BitVec.ofNat 64 (4 * (len - i))) - 4#64 =
        scPtr + BitVec.ofNat 64 (4 * (len - (i + 1))) :=
      bv64_part_sub_off scPtr len i 1 (by omega)
    rw [hCur1, hRight1, bv64_next_lc_of_gt, ← hL1Len,
      bv64_ptr_ult_iff ptr len (i + 1) endIdx hPtrVa (by omega) (by omega)]
    buf_branch
    · next hCont =>
      have hNext : i + 1 < endIdx := of_decide_eq_true hCont
      exact ih (endIdx - (i + 1)) (by omega) (i + 1) sc1 rfl hNext hSc1Len hBuf1
    · next hStop =>
      have hEq : i + 1 = endIdx := by
        have : ¬ (i + 1 < endIdx) := fun hc => hStop (decide_eq_true hc)
        omega
      subst hEq
      apply BufReaches.done
      exact ⟨sc1, hSc1Len, hBuf1, rfl, rfl⟩

private theorem eq_anc_part_pass_buf {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls ptr scPtr limit' abEnd : BitVec 64}
    {xs sc : List (BitVec 32)} {len pivIdx startIdx endIdx : Nat}
    (hLenHi : len < 2 ^ 30) (hXsLen : xs.length = len) (hScLen : sc.length = len)
    (hPtrVa : ptr.toNat + 4 * len ≤ 2 ^ 48)
    (hPivIdx : pivIdx < len) (hStartLe : startIdx ≤ endIdx) (hEndLe : endIdx ≤ len)
    (hBuf : SortPartBuf sc len
      (sortFilterLe BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take startIdx))
      (sortFilterGt BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take startIdx))) :
    BufReaches dq32Pfn symAddr ab tls
      (fun out m' =>
        ∃ sc' : List (BitVec 32),
          sc'.length = len ∧
          SortPartBuf sc' len
            (sortFilterLe BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take endIdx))
            (sortFilterGt BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take endIdx)) ∧
          out = .jump 38
            [ .int .w64 (ptr + BitVec.ofNat 64 (4 * endIdx)),
              .int .w64 scPtr, .int .w64 ptr,
              .int .w64 (BitVec.ofNat 64 endIdx),
              .int .w64 limit', .int .w64 (BitVec.ofNat 64 len),
              .int .w64 (BitVec.ofNat 64 (sortFilterLe BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take endIdx)).length),
              .int .w64 (scPtr + BitVec.ofNat 64 (4 * (len - endIdx))),
              .int .w64 (BitVec.ofNat 64 (4 * pivIdx)), .int .w64 abEnd ] [] ∧
          m' = [BufCell.init ptr .full (u32ListBytes xs), BufCell.init scPtr .full (u32ListBytes sc')])
      32
      [ .int .w64 (ptr + BitVec.ofNat 64 (4 * startIdx)),
        .int .w64 scPtr, .int .w64 ptr,
        .int .w64 (BitVec.ofNat 64 endIdx),
        .int .w64 limit', .int .w64 (BitVec.ofNat 64 len),
        .int .w64 (BitVec.ofNat 64 (sortFilterLe BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take startIdx)).length),
        .int .w64 (scPtr + BitVec.ofNat 64 (4 * (len - startIdx))),
        .int .w64 (BitVec.ofNat 64 (4 * pivIdx)), .int .w64 abEnd ]
      []
      [BufCell.init ptr .full (u32ListBytes xs), BufCell.init scPtr .full (u32ListBytes sc)] := by
  have hFrom35 : ∀ (i : Nat) (sc' : List (BitVec 32)),
      i ≤ endIdx → sc'.length = len →
      SortPartBuf sc' len
        (sortFilterLe BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take i))
        (sortFilterGt BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take i)) →
      BufReaches dq32Pfn symAddr ab tls
        (fun out m' =>
          ∃ sc'' : List (BitVec 32),
            sc''.length = len ∧
            SortPartBuf sc'' len
              (sortFilterLe BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take endIdx))
              (sortFilterGt BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take endIdx)) ∧
            out = .jump 38
              [ .int .w64 (ptr + BitVec.ofNat 64 (4 * endIdx)),
                .int .w64 scPtr, .int .w64 ptr,
                .int .w64 (BitVec.ofNat 64 endIdx),
                .int .w64 limit', .int .w64 (BitVec.ofNat 64 len),
                .int .w64 (BitVec.ofNat 64 (sortFilterLe BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take endIdx)).length),
                .int .w64 (scPtr + BitVec.ofNat 64 (4 * (len - endIdx))),
                .int .w64 (BitVec.ofNat 64 (4 * pivIdx)), .int .w64 abEnd ] [] ∧
            m' = [BufCell.init ptr .full (u32ListBytes xs), BufCell.init scPtr .full (u32ListBytes sc'')])
        35
        [ .int .w64 (ptr + BitVec.ofNat 64 (4 * i)),
          .int .w64 scPtr, .int .w64 ptr,
          .int .w64 (BitVec.ofNat 64 endIdx),
          .int .w64 limit', .int .w64 (BitVec.ofNat 64 len),
          .int .w64 (BitVec.ofNat 64 (sortFilterLe BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take i)).length),
          .int .w64 (scPtr + BitVec.ofNat 64 (4 * (len - i))),
          .int .w64 (BitVec.ofNat 64 (4 * pivIdx)), .int .w64 abEnd ]
        []
        [BufCell.init ptr .full (u32ListBytes xs), BufCell.init scPtr .full (u32ListBytes sc')] := by
    intro i sc' hiLe hSc'Len hBuf'
    buf_enter
    buf_pure 4
    rw [dq32_shl2 (by omega), bv64_ptr_ule_iff ptr len endIdx i hPtrVa (by omega) (by omega)]
    buf_branch
    · next hGe =>
      have hEq : i = endIdx := by have := of_decide_eq_true hGe; omega
      subst hEq
      apply BufReaches.done
      exact ⟨sc', hSc'Len, hBuf', rfl, rfl⟩
    · next hLt =>
      have hILt : i < endIdx := by
        have : ¬ (endIdx ≤ i) := fun hc => hLt (decide_eq_true hc)
        omega
      buf_enter
      buf_pure 1
      buf_load 0
      · exact bufCell_read_u32List_addr ptr _ .full xs (i := pivIdx) rfl (by omega) (by omega)
      buf_pure 1
      buf_br
      exact eq_anc_part_1x_buf hLenHi hXsLen hPtrVa hPivIdx hEndLe (endIdx - i) i sc' rfl hILt hSc'Len hBuf'
  buf_enter
  buf_pure 9
  have hSat3 : (if (BitVec.ofNat 64 endIdx).ult 3#64 = true then 0#64
      else BitVec.ofNat 64 endIdx - 3#64) = BitVec.ofNat 64 (endIdx - 3) := by
    rw [bv64_ult_ofNat_iff (by omega) (by omega)]
    by_cases h3 : endIdx < 3
    · rw [decide_eq_true h3, show endIdx - 3 = 0 from by omega]; rfl
    · rw [decide_eq_false h3]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hEq : endIdx = (endIdx - 3) + 3 := by omega
      have hBv : BitVec.ofNat 64 endIdx = BitVec.ofNat 64 (endIdx - 3) + 3#64 := by
        rw [hEq, BitVec.ofNat_add]; rfl
      rw [hBv]; bv_omega
  rw [hSat3, dq32_shl2 (by omega),
    bv64_ptr_ule_iff ptr len (endIdx - 3) startIdx hPtrVa (by omega) (by omega)]
  buf_branch
  · next hSkip4 =>
    exact hFrom35 startIdx sc hStartLe hScLen hBuf
  · next hDo4 =>
    have hI4 : startIdx + 4 ≤ endIdx := by
      have : ¬ (endIdx - 3 ≤ startIdx) := fun hc => hDo4 (decide_eq_true hc)
      omega
    buf_enter
    buf_pure 1
    buf_load 0
    · exact bufCell_read_u32List_addr ptr _ .full xs (i := pivIdx) rfl (by omega) (by omega)
    buf_pure 1
    buf_br
    refine dq32_bufReaches_bind
      (eq_anc_part_4x_buf hLenHi hXsLen hPtrVa hPivIdx hEndLe (endIdx - startIdx) startIdx sc rfl hI4 hScLen hBuf)
      (fun _ _ _ ⟨_, _, _, _, _, _, hOut, _⟩ => by cases hOut)
      (fun nb nvs nrs m₁ ⟨i', sc', hi'Le, _, hSc'Len, hBuf', hOut, hM⟩ => by
        cases hOut; subst hM
        exact hFrom35 i' sc' hi'Le hSc'Len hBuf')

private theorem eq_anc_part_two_pass_buf {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls ptr scPtr limit' abEnd : BitVec 64}
    {xs sc : List (BitVec 32)} {len pivIdx : Nat}
    (hLenHi : len < 2 ^ 30) (hXsLen : xs.length = len) (hScLen : sc.length = len)
    (hPtrVa : ptr.toNat + 4 * len ≤ 2 ^ 48) (hPivIdx : pivIdx < len) :
    BufReaches dq32Pfn symAddr ab tls
      (fun out m' =>
        ∃ sc' : List (BitVec 32),
          sc'.length = len ∧
          SortPartBuf sc' len
            (sortFilterLe BitVec.toNat (xs[pivIdx]'(by omega)).toNat xs)
            (sortFilterGt BitVec.toNat (xs[pivIdx]'(by omega)).toNat xs) ∧
          out = .jump 40
            [ .int .w64 scPtr, .int .w64 ptr,
              .int .w64 limit', .int .w64 (BitVec.ofNat 64 len),
              .int .w64 (BitVec.ofNat 64 (sortFilterLe BitVec.toNat (xs[pivIdx]'(by omega)).toNat xs).length),
              .int .w64 abEnd ] [] ∧
          m' = [BufCell.init ptr .full (u32ListBytes xs), BufCell.init scPtr .full (u32ListBytes sc')])
      31
      [ .int .w64 scPtr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 pivIdx),
        .int .w64 limit', .int .w64 (BitVec.ofNat 64 len),
        .int .w64 (scPtr + BitVec.ofNat 64 (4 * len)),
        .int .w64 (BitVec.ofNat 64 (4 * pivIdx)), .int .w64 abEnd ]
      []
      [BufCell.init ptr .full (u32ListBytes xs), BufCell.init scPtr .full (u32ListBytes sc)] := by
  let pivVal := xs[pivIdx]'(by omega)
  buf_enter
  buf_pure 3
  buf_br
  have hInitBuf : SortPartBuf sc len
      (sortFilterLe BitVec.toNat pivVal.toNat (xs.take 0))
      (sortFilterGt BitVec.toNat pivVal.toNat (xs.take 0)) := by
    simpa [sortFilterLe, sortFilterGt] using SortPartBuf.init (by omega : len ≤ sc.length)
  have hPass1 := eq_anc_part_pass_buf (symAddr := symAddr) (ab := ab) (tls := tls)
    (ptr := ptr) (scPtr := scPtr) (limit' := limit') (abEnd := abEnd)
    hLenHi hXsLen hScLen hPtrVa hPivIdx (Nat.zero_le pivIdx) (by omega) hInitBuf
  rw [show BitVec.ofNat 64 (4 * 0) = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero,
    show (sortFilterLe BitVec.toNat (xs[pivIdx]'(by omega)).toNat (xs.take 0)).length = 0 from rfl] at hPass1
  -- Pass 1: 0 .. pivIdx
  refine dq32_bufReaches_bind hPass1
    (fun _ _ _ ⟨_, _, _, hOut, _⟩ => by cases hOut)
    (fun nb nvs nrs m₁ ⟨sc1, hSc1Len, hBuf1, hOut, hM⟩ => by
      cases hOut; subst hM
      -- BLK 38: pivIdx ≠ len -> BLK 39
      buf_enter
      buf_pure 1
      have hNe : (BitVec.ofNat 64 pivIdx == BitVec.ofNat 64 len) = false := by
        rw [beq_eq_false_iff_ne]
        intro hEq
        have := congrArg BitVec.toNat hEq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pivIdx < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)] at this
        omega
      rw [hNe]
      buf_branch
      · next hc => cases hc
      · next _ =>
        -- BLK 39: push pivot to LEFT!
        let l1 := sortFilterLe BitVec.toNat pivVal.toNat (xs.take pivIdx)
        let r1 := sortFilterGt BitVec.toNat pivVal.toNat (xs.take pivIdx)
        have hSum1 : l1.length + r1.length = pivIdx := by
          have h := sortFilterLe_gt_len (key := BitVec.toNat) pivVal.toNat (xs.take pivIdx)
          rw [List.length_take, hXsLen, Nat.min_eq_left (by omega)] at h; exact h
        let sc2 := sc1.set l1.length pivVal
        have hSc2Len : sc2.length = len := by simp [sc2, hSc1Len]
        have hBuf2 : SortPartBuf sc2 len
            (sortFilterLe BitVec.toNat pivVal.toNat (xs.take (pivIdx + 1)))
            (sortFilterGt BitVec.toNat pivVal.toNat (xs.take (pivIdx + 1))) := by
          have hP := hBuf1.pushLeft (by omega : l1.length + r1.length < len) pivVal
          rw [sortFilterLe_take_succ (by omega : pivIdx < xs.length),
            sortFilterGt_take_succ (by omega : pivIdx < xs.length),
            decide_eq_true (Nat.le_refl _)]
          simpa only [↓reduceIte] using hP
        have hLcSucc : (sortFilterLe BitVec.toNat pivVal.toNat (xs.take (pivIdx + 1))).length = l1.length + 1 := by
          rw [sortFilterLe_take_succ (by omega : pivIdx < xs.length),
            decide_eq_true (Nat.le_refl _)]
          simp [l1]
        buf_enter
        buf_pure 2
        buf_load 0
        · exact bufCell_read_u32List_addr ptr _ .full xs (i := pivIdx) rfl (by omega) (by omega)
        buf_pure 5
        buf_store 1
        · exact bufCell_write_u32List_addr scPtr _ sc1 (i := l1.length) pivVal
            (by rw [dq32_shl2 (k := l1.length) (by omega)]) (by omega) (by omega)
        buf_pure 4
        buf_br
        have hCurNext : (ptr + BitVec.ofNat 64 (4 * pivIdx)) + 4#64 =
            ptr + BitVec.ofNat 64 (4 * (pivIdx + 1)) := bv64_add_mul4_off ptr pivIdx 1
        have hRightNext : (scPtr + BitVec.ofNat 64 (4 * (len - pivIdx))) - 4#64 =
            scPtr + BitVec.ofNat 64 (4 * (len - (pivIdx + 1))) :=
          bv64_part_sub_off scPtr len pivIdx 1 (by omega)
        have hLcNext : BitVec.ofNat 64 l1.length + 1#64 =
            BitVec.ofNat 64 (sortFilterLe BitVec.toNat pivVal.toNat (xs.take (pivIdx + 1))).length := by
          rw [hLcSucc, BitVec.ofNat_add]
        rw [hCurNext, hRightNext, hLcNext]
        -- Pass 2: pivIdx + 1 .. len
        refine dq32_bufReaches_bind
          (eq_anc_part_pass_buf hLenHi hXsLen hSc2Len hPtrVa hPivIdx (by omega) (Nat.le_refl len) hBuf2)
          (fun _ _ _ ⟨_, _, _, hOut2, _⟩ => by cases hOut2)
          (fun nb2 nvs2 nrs2 m₂ ⟨sc3, hSc3Len, hBuf3, hOut2, hM2⟩ => by
            cases hOut2; subst hM2
            buf_enter
            buf_pure 1
            simp only [beq_self_eq_true]
            buf_branch
            · next _ =>
              have hTakeAll : xs.take len = xs := List.take_of_length_le (by omega)
              rw [hTakeAll] at hBuf3 ⊢
              apply BufReaches.done
              exact ⟨sc3, hSc3Len, hBuf3, rfl, rfl⟩
            · next hc => cases hc rfl))

private theorem eq_anc_rev_copy_buf {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls ptr scPtr limit' abEnd : BitVec 64}
    {leWs gtWs sc : List (BitVec 32)} {len : Nat}
    (hLenHi : len < 2 ^ 30) (hScLen : sc.length = len)
    (hSum : leWs.length + gtWs.length = len)
    (hGtPos : 1 ≤ gtWs.length)
    (hBuf : SortPartBuf sc len leWs gtWs) :
    ∀ (dstWs : List (BitVec 32)),
      dstWs.length = len →
      dstWs.take leWs.length = leWs →
      BufReaches dq32Pfn symAddr ab tls
        (fun out m' =>
          out = .jump 43
            [ .int .w64 scPtr,
              .int .w64 (ptr + BitVec.ofNat 64 (4 * leWs.length)),
              .int .w64 (BitVec.ofNat 64 gtWs.length),
              .int .w64 limit', .int .w64 (BitVec.ofNat 64 len),
              .int .w64 (BitVec.ofNat 64 leWs.length),
              .int .w64 abEnd ] [] ∧
          m' = [BufCell.init ptr .full (u32ListBytes (leWs ++ gtWs)),
                BufCell.init scPtr .full (u32ListBytes sc)])
        41
        [ .int .w64 scPtr, .int .w64 ptr,
          .int .w64 (BitVec.ofNat 64 gtWs.length),
          .int .w64 limit', .int .w64 (BitVec.ofNat 64 len),
          .int .w64 (BitVec.ofNat 64 leWs.length),
          .int .w64 abEnd ]
        []
        [BufCell.init ptr .full (u32ListBytes dstWs), BufCell.init scPtr .full (u32ListBytes sc)] := by
  intro dstWs hDstLen hDstTake
  have hLoop : ∀ (rem k : Nat) (cur : List (BitVec 32)),
      gtWs.length - k = rem → 1 ≤ rem →
      cur.length = len →
      cur.take (leWs.length + k) = leWs ++ gtWs.take k →
      BufReaches dq32Pfn symAddr ab tls
        (fun out m' =>
          out = .jump 43
            [ .int .w64 scPtr,
              .int .w64 (ptr + BitVec.ofNat 64 (4 * leWs.length)),
              .int .w64 (BitVec.ofNat 64 gtWs.length),
              .int .w64 limit', .int .w64 (BitVec.ofNat 64 len),
              .int .w64 (BitVec.ofNat 64 leWs.length),
              .int .w64 abEnd ] [] ∧
          m' = [BufCell.init ptr .full (u32ListBytes (leWs ++ gtWs)),
                BufCell.init scPtr .full (u32ListBytes sc)])
        42
        [ .int .w64 (BitVec.ofNat 64 (len - k)),
          .int .w64 (ptr + BitVec.ofNat 64 (4 * (leWs.length + k))),
          .int .w64 (scPtr - 4#64),
          .int .w64 scPtr,
          .int .w64 (ptr + BitVec.ofNat 64 (4 * leWs.length)),
          .int .w64 (BitVec.ofNat 64 gtWs.length),
          .int .w64 limit', .int .w64 (BitVec.ofNat 64 len),
          .int .w64 (BitVec.ofNat 64 leWs.length),
          .int .w64 abEnd ]
        []
        [BufCell.init ptr .full (u32ListBytes cur), BufCell.init scPtr .full (u32ListBytes sc)] := by
    intro rem
    induction rem with
    | zero => intro _ _ _ h1; omega
    | succ rem' ih =>
      intro k cur hRem _ hCurLen hCurTake
      have hkLt : k < gtWs.length := by omega
      let w := gtWs[k]'hkLt
      have hScGet : sc[len - 1 - k]'(by omega) = w :=
        sortPartBuf_right_get hBuf hScLen hSum hkLt
      let cur' := cur.set (leWs.length + k) w
      have hCur'Len : cur'.length = len := by simp [cur', hCurLen]
      have hCur'Take : cur'.take (leWs.length + (k + 1)) = leWs ++ gtWs.take (k + 1) := by
        rw [show leWs.length + (k + 1) = (leWs.length + k) + 1 from by omega,
          drift_list_take_set_eq_append cur (leWs.length + k) w (by omega),
          hCurTake, List.append_assoc, List.take_succ_eq_append_getElem hkLt]
      buf_enter
      buf_pure 3
      buf_load 1
      · exact bufCell_read_u32List_addr scPtr _ .full sc (i := len - 1 - k)
          (by
            rw [dq32_shl2 (by omega)]
            have h1 : 4 * (len - k) = 4 * (len - 1 - k) + 4 := by omega
            rw [h1, BitVec.ofNat_add]; bv_omega)
          (by omega) (by omega)
      rw [hScGet]
      buf_pure 5
      buf_store 0
      · exact bufCell_write_u32List_addr ptr _ cur (i := leWs.length + k) w rfl (by omega) (by omega)
      buf_pure 1
      have hSub1 : BitVec.ofNat 64 (len - k) - 1#64 = BitVec.ofNat 64 (len - (k + 1)) := by
        have h1 : len - k = (len - (k + 1)) + 1 := by omega
        have h2 : BitVec.ofNat 64 (len - k) = BitVec.ofNat 64 (len - (k + 1)) + 1#64 := by
          rw [h1, BitVec.ofNat_add]
        rw [h2]; bv_omega
      rw [hSub1]
      have hNe : (BitVec.ofNat 64 leWs.length != BitVec.ofNat 64 (len - (k + 1))) =
          decide (rem' ≠ 0) := by
        simp only [ne_eq]
        by_cases h0 : rem' = 0
        · have hEq : len - (k + 1) = leWs.length := by omega
          rw [hEq, decide_eq_false (by omega)]; simp
        · have hne : BitVec.ofNat 64 leWs.length ≠ BitVec.ofNat 64 (len - (k + 1)) := by
            intro hEq
            have := congrArg BitVec.toNat hEq
            simp only [BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : len - (k + 1) < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : leWs.length < 2 ^ 64)] at this
            omega
          rw [decide_eq_true h0]
          exact decide_eq_true hne
      rw [hNe]
      buf_branch
      · next hCont =>
        have hPos : 1 ≤ rem' := by have := of_decide_eq_true hCont; omega
        have hDstNext : (ptr + BitVec.ofNat 64 (4 * (leWs.length + k))) + 4#64 =
            ptr + BitVec.ofNat 64 (4 * (leWs.length + (k + 1))) := by
          have h1 : 4 * (leWs.length + (k + 1)) = 4 * (leWs.length + k) + 4 := by omega
          rw [h1, BitVec.ofNat_add]; bv_omega
        rw [hDstNext]
        exact ih (k + 1) cur' (by omega) hPos hCur'Len hCur'Take
      · next hDone =>
        have hZero : rem' = 0 := by
          have : ¬ (rem' ≠ 0) := fun hc => hDone (decide_eq_true hc)
          omega
        have hkEnd : k + 1 = gtWs.length := by omega
        have hCurEq : cur.set (leWs.length + k) w = leWs ++ gtWs := by
          have hAll : cur'.take len = cur' := List.take_of_length_le (by omega)
          have h1 : leWs.length + (k + 1) = len := by omega
          calc cur.set (leWs.length + k) w = cur' := rfl
            _ = cur'.take len := hAll.symm
            _ = cur'.take (leWs.length + (k + 1)) := by rw [h1]
            _ = leWs ++ gtWs.take (k + 1) := hCur'Take
            _ = leWs ++ gtWs := by rw [hkEnd, List.take_of_length_le (Nat.le_refl _)]
        simp only [List.cons_append, List.nil_append]
        rw [hCurEq]
        apply BufReaches.done
        exact ⟨rfl, rfl⟩
  buf_enter
  buf_pure 7
  buf_br
  rw [dq32_shl2 (by omega)]
  have hLen0 : BitVec.ofNat 64 len = BitVec.ofNat 64 (len - 0) := rfl
  have hDst0 : ptr + BitVec.ofNat 64 (4 * leWs.length) =
      ptr + BitVec.ofNat 64 (4 * (leWs.length + 0)) := by simp
  rw [hDst0]
  exact hLoop gtWs.length 0 dstWs (by omega) hGtPos hDstLen (by simpa using hDstTake)

set_option maxHeartbeats 800000 in
/-- Equal-to-ancestor `≤ pivot` stable partition (`BLK 30..43 → BLK 76` if `gtLen = 0`, else `BLK 44`). -/
public theorem driftQuicksortU32_eq_anc_part_wp {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {d scLen mcs pivIdx : Nat} {scPtr ptr limit' abEnd : BitVec 64}
    {xs : List (BitVec 32)} {F : SepProp}
    [∀ vs, AtomSep.IPM.ElimBupd (post vs)]
    [∀ vs, AtomSep.IPM.ElimBupd (tailPost vs)]
    (hMemcpyNone : P.fns 3 = none)
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ext.calls 3 15 (V4CallSpec.ofCallSpecExact 15 3 0 (ipnsortMemcpySpec dq dstBs srcBs mcs)))
    (hLenLo : 33 ≤ xs.length) (hLenHi : xs.length < 2 ^ 30)
    (hScCap : xs.length ≤ scLen) (hScBound : 4 * scLen ≤ 2 ^ 63)
    (hPivIdx : pivIdx < xs.length)
    (hAllGe : ∀ x ∈ xs, (xs[pivIdx]'hPivIdx).toNat ≤ x.toNat)
    (hPost : ∀ ys : List (BitVec 32), StableSortedByKey BitVec.toNat xs ys →
      (ptsTo ptr .full (u32ListBytes ys) ∗ ptsToUninit scPtr (4 * scLen) ∗
        ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F) ⊢ post [])
    (hCont44 :
      let leWs := sortFilterLe BitVec.toNat (xs[pivIdx]'hPivIdx).toNat xs
      let gtWs := sortFilterGt BitVec.toNat (xs[pivIdx]'hPivIdx).toNat xs
      1 ≤ leWs.length → 1 ≤ gtWs.length →
      (ptsTo ptr .full (u32ListBytes (leWs ++ gtWs)) ∗ ptsToUninit scPtr (4 * scLen) ∗
        ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        driftQuicksortU32_l2 ab post tailPost onExit 44
        [ .int .w64 scPtr,
          .int .w64 (ptr + BitVec.ofNat 64 (4 * leWs.length)),
          .int .w64 (BitVec.ofNat 64 gtWs.length),
          .int .w64 limit', .int .w64 abEnd ]) :
    (ptsTo ptr .full (u32ListBytes xs) ∗ ptsToUninit scPtr (4 * scLen) ∗
      ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F) ⊢
    wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
      driftQuicksortU32_l2 ab post tailPost onExit 30
      [ .int .w64 scPtr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 pivIdx),
        .int .w64 limit', .int .w64 (BitVec.ofNat 64 xs.length),
        .int .w64 (scPtr + BitVec.ofNat 64 (4 * xs.length)),
        .int .w64 (BitVec.ofNat 64 (4 * pivIdx)), .int .w64 abEnd ] := by
  let len := xs.length
  let pivVal := xs[pivIdx]'hPivIdx
  have hXsLen : xs.length = len := rfl
  apply Entails.trans (sepConj_mono
    (extract_pers (ptsTo_u32List_va_addr_bound ptr .full xs (by omega))) Entails.rfl)
  apply Entails.trans (by sep_perm :
    _ ⊢ ⌜ptr.toNat + 4 * xs.length ≤ USER_VA_LIMIT⌝ ∗
      (ptsTo ptr .full (u32ListBytes xs) ∗ ptsToUninit scPtr (4 * scLen) ∗
        ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F))
  apply pure_sepConj_elim_left; intro hPtrVaRaw
  have hPtrVa : ptr.toNat + 4 * len ≤ 2 ^ 48 := by
    simp only [USER_VA_LIMIT, hXsLen] at hPtrVaRaw; omega
  haveI : AtomSep.IPM.ElimUninit
      (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
        driftQuicksortU32_l2 ab post tailPost onExit 30
        [ .int .w64 scPtr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 pivIdx),
          .int .w64 limit', .int .w64 (BitVec.ofNat 64 xs.length),
          .int .w64 (scPtr + BitVec.ofNat 64 (4 * xs.length)),
          .int .w64 (BitVec.ofNat 64 (4 * pivIdx)), .int .w64 abEnd ]) :=
    elimUninit_wpBlockTerm_of_leadingLoad (Or.inr rfl)
  apply Entails.trans (sepConj_mono Entails.rfl (sepConj_mono
    (ptsToUninit_split_ent scPtr (4 * len) (4 * scLen) (by omega) (by omega)) Entails.rfl))
  rw [show 4 * scLen - 4 * len = 4 * (scLen - len) from by omega]
  apply Entails.trans (by sep_perm :
    _ ⊢ ptsToUninit scPtr (4 * len) ∗
      (ptsTo ptr .full (u32ListBytes xs) ∗
        ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len)) (4 * (scLen - len)) ∗
        ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F))
  refine ptsToUninit_elim_u32List (base := scPtr) (n := len) fun sc hScLen => ?_
  apply Entails.trans (sepConj_mono
    (extract_pers (ptsTo_u32List_va_addr_bound scPtr .full sc (by omega))) Entails.rfl)
  apply Entails.trans (by sep_perm :
    _ ⊢ ⌜scPtr.toNat + 4 * sc.length ≤ USER_VA_LIMIT⌝ ∗
      (ptsTo scPtr .full (u32ListBytes sc) ∗ ptsTo ptr .full (u32ListBytes xs) ∗
        ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len)) (4 * (scLen - len)) ∗
        ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F))
  apply pure_sepConj_elim_left; intro hScVaRaw
  have hScVa : scPtr.toNat + 4 * len ≤ 2 ^ 48 := by
    simp only [USER_VA_LIMIT, hScLen] at hScVaRaw; omega
  -- Step BLK 30 (load scCap, check scCap < len) -> BLK 31
  prog_steps
  have hNotPanic : (BitVec.ofNat 64 scLen).ult (BitVec.ofNat 64 len) = false := by
    rw [bv64_ult_ofNat_iff (by omega) (by omega), decide_eq_false (by omega)]
  rw [hNotPanic]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- Lift eq_anc_part_two_pass_buf (BLK 31 -> BLK 40)
  have hBuf31 := eq_anc_part_two_pass_buf (symAddr := ext.symAddr) (ab := ab) (tls := cfg.tlsBase)
    (ptr := ptr) (scPtr := scPtr) (limit' := limit') (abEnd := abEnd)
    hLenHi hXsLen hScLen hPtrVa hPivIdx
  have hLift31 := dq32_wpBlockTerm_of_bufReaches_empty (P := P) (ext := ext) (cfg := cfg)
    (onExit := onExit) (d := d) (fn := driftQuicksortU32_l2) (ab := ab)
    (post := post) (tailPost := tailPost)
    (F := ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len)) (4 * (scLen - len)) ∗
      ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F)
    hBuf31
    (fun nb nvs nrs m' ⟨sc1, hSc1Len, hPartBuf, hOut, hM⟩ => by
      cases hOut; subst hM
      simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]
      let leWs := sortFilterLe BitVec.toNat pivVal.toNat xs
      let gtWs := sortFilterGt BitVec.toNat pivVal.toNat xs
      have hSum : leWs.length + gtWs.length = len :=
        sortFilterLe_gt_len (key := BitVec.toNat) pivVal.toNat xs
      have hLePos : 1 ≤ leWs.length :=
        sortFilterLe_pos_of_mem (List.getElem_mem hPivIdx) (Nat.le_refl _)
      have hScTake : sc1.take leWs.length = leWs := hPartBuf.2.2.1
      -- Step BLK 40 up to memcpy(ptr, scPtr, 4 * leWs.length)
      prog_steps
      rw [dq32_shl2 (k := leWs.length) (by omega)]
      rw [ptsTo_u32List_split_at ptr .full xs leWs.length (by omega) (by omega),
        ptsTo_u32List_split_at scPtr .full sc1 leWs.length (by omega) (by omega)]
      prog_ext_call (hMemcpy .full (u32ListBytes (xs.take leWs.length)) (u32ListBytes (sc1.take leWs.length))) with
        (ptsTo (ptr + BitVec.ofNat 64 (4 * leWs.length)) .full (u32ListBytes (xs.drop leWs.length)) ∗
          ptsTo (scPtr + BitVec.ofNat 64 (4 * leWs.length)) .full (u32ListBytes (sc1.drop leWs.length)) ∗
          ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len)) (4 * (scLen - len)) ∗
          ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F)
      · simp only [V4CallSpec.ofCallSpecExact, ipnsortMemcpySpec, CallSpec.fn3_void,
          Bridges.mkV4GprSpec, CallSpec.a64, matchGprList, CallSpec.listGetD, AbiVal.as64,
          List.map_cons, List.map_nil]
        refine Entails.trans (by sep_perm) (sepConj_mono (pure_sepConj_intro_left ?_ Entails.rfl) Entails.rfl)
        simp only [u32ListBytes_length, List.length_take, hXsLen, hSc1Len,
          Nat.min_eq_left (by omega : leWs.length ≤ len),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * leWs.length < 2 ^ 64)]
        exact ⟨trivial, trivial, by omega, by omega⟩
      intro rets
      cases rets with
      | cons _ _ =>
        simp only [V4CallSpec.ofCallSpecExact, ipnsortMemcpySpec, CallSpec.fn3_void,
          Bridges.mkV4GprSpec, matchGprList]
        exact Entails.trans (by sep_perm : ⌜False⌝ ∗ _ ⊢ ⌜False⌝ ∗ _) (pure_sepConj_elim_left False.elim)
      | nil =>
        simp only [V4CallSpec.ofCallSpecExact, ipnsortMemcpySpec, CallSpec.fn3_void,
          Bridges.mkV4GprSpec, CallSpec.a64, matchGprList, CallSpec.listGetD, AbiVal.as64,
          List.map_cons, List.map_nil]
        let dstWs := leWs ++ xs.drop leWs.length
        have hDstLen : dstWs.length = len := by
          simp only [dstWs, List.length_append, List.length_drop, hXsLen]; omega
        have hDstTake : dstWs.take leWs.length = leWs := by
          simp only [dstWs, List.take_append_of_le_length (Nat.le_refl _), List.take_of_length_le (Nat.le_refl _)]
        have hPtrRecomb : (ptsTo ptr .full (u32ListBytes (sc1.take leWs.length)) ∗
            ptsTo (ptr + BitVec.ofNat 64 (4 * leWs.length)) .full (u32ListBytes (xs.drop leWs.length))) =
            ptsTo ptr .full (u32ListBytes dstWs) := by
          have hSp := ptsTo_u32List_split_at ptr .full dstWs leWs.length (by omega) (by omega)
          have hDropEq : dstWs.drop leWs.length = xs.drop leWs.length := by
            simp only [dstWs, List.drop_append, List.drop_eq_nil_of_le (Nat.le_refl _),
              List.nil_append, Nat.sub_self, List.drop_zero]
          rw [hDstTake, hDropEq] at hSp
          rw [hScTake, ← hSp]
        have hScRecomb : (ptsTo scPtr .full (u32ListBytes (sc1.take leWs.length)) ∗
            ptsTo (scPtr + BitVec.ofNat 64 (4 * leWs.length)) .full (u32ListBytes (sc1.drop leWs.length))) =
            ptsTo scPtr .full (u32ListBytes sc1) :=
          (ptsTo_u32List_split_at scPtr .full sc1 leWs.length (by omega) (by omega)).symm
        apply Entails.trans (by sep_perm :
          _ ⊢ (ptsTo ptr .full (u32ListBytes (sc1.take leWs.length)) ∗
                ptsTo (ptr + BitVec.ofNat 64 (4 * leWs.length)) .full (u32ListBytes (xs.drop leWs.length))) ∗
              (ptsTo scPtr .full (u32ListBytes (sc1.take leWs.length)) ∗
                ptsTo (scPtr + BitVec.ofNat 64 (4 * leWs.length)) .full (u32ListBytes (sc1.drop leWs.length))) ∗
              ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len)) (4 * (scLen - len)) ∗
              ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F)
        rw [hPtrRecomb, hScRecomb]
        prog_steps
        have hSubGt : BitVec.ofNat 64 len - BitVec.ofNat 64 leWs.length =
            BitVec.ofNat 64 gtWs.length := by
          have h1 : len = leWs.length + gtWs.length := hSum.symm
          have h2 : BitVec.ofNat 64 len = BitVec.ofNat 64 leWs.length + BitVec.ofNat 64 gtWs.length := by
            rw [h1, BitVec.ofNat_add]
          rw [h2]; bv_omega
        rw [hSubGt]
        prog_branch
        · next hAllEq =>
          -- BLK 76: all elements equal pivVal, so xs is already sorted!
          have hLeEqLen : leWs.length = len := by
            have hEq := of_decide_eq_true hAllEq
            have := congrArg BitVec.toNat hEq
            simp only [BitVec.toNat_ofNat] at this
            rw [Nat.mod_eq_of_lt (by omega : xs.length < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : leWs.length < 2 ^ 64)] at this
            omega
          have hGtNil : gtWs = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hLeEqXs : leWs = xs := sortFilterLe_eq_self_of_gt_nil hGtNil
          have hDstEqXs : dstWs = xs := by
            show leWs ++ xs.drop leWs.length = xs
            rw [hLeEqXs, List.drop_eq_nil_of_le (Nat.le_refl _), List.append_nil]
          have hSorted : StableSortedByKey BitVec.toNat xs xs := by
            apply StableSortedByKey.of_sorted
            apply SortedByKey.of_all_eq (p := pivVal.toNat)
            intro x hx
            have hGe : pivVal.toNat ≤ x.toNat := hAllGe x hx
            have hMemLe : x ∈ leWs := by rwa [hLeEqXs]
            have hLe : x.toNat ≤ pivVal.toNat := by
              simp only [leWs, sortFilterLe, List.mem_filter] at hMemLe
              exact of_decide_eq_true hMemLe.2
            omega
          rw [hDstEqXs]
          prog_steps
          apply Entails.trans (by sep_perm :
            _ ⊢ ptsTo scPtr .full (u32ListBytes sc1) ∗
              ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len)) (4 * (scLen - len)) ∗
              (ptsTo ptr .full (u32ListBytes xs) ∗
                ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F))
          refine dq32_reclaim_sc hSc1Len hScCap (by omega) ?_
          exact Entails.trans (by sep_perm) (hPost xs hSorted)
        · next hNeLen =>
          have hGtPos : 1 ≤ gtWs.length := by
            by_cases h0 : gtWs.length = 0
            · have hEq : leWs.length = xs.length := by omega
              exact False.elim (hNeLen (by rw [hEq]; exact beq_self_eq_true _))
            · omega
          -- Lift eq_anc_rev_copy_buf (BLK 41..42 -> BLK 43)
          have hBuf41 := eq_anc_rev_copy_buf (symAddr := ext.symAddr) (ab := ab) (tls := cfg.tlsBase)
            (ptr := ptr) (scPtr := scPtr) (limit' := limit') (abEnd := abEnd)
            hLenHi hSc1Len hSum hGtPos hPartBuf dstWs hDstLen hDstTake
          have hLift41 := dq32_wpBlockTerm_of_bufReaches_empty (P := P) (ext := ext) (cfg := cfg)
            (onExit := onExit) (d := d) (fn := driftQuicksortU32_l2) (ab := ab)
            (post := post) (tailPost := tailPost)
            (F := ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len)) (4 * (scLen - len)) ∗
              ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F)
            hBuf41
            (fun nb2 nvs2 nrs2 m2 ⟨hOut2, hM2⟩ => by
              cases hOut2; subst hM2
              simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]
              -- Step BLK 43: len < leWs.length is false (dead BLK 80) -> BLK 44
              prog_steps
              have hNotLt : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 leWs.length) = false := by
                rw [bv64_ult_ofNat_iff (by omega) (by omega), decide_eq_false (by omega)]
              rw [hNotLt]
              simp only [Bool.false_eq_true, ↓reduceIte]
              haveI : ∀ vs, AtomSep.IPM.ElimBupd
                  (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
                    driftQuicksortU32_l2 ab post tailPost onExit 44 vs) := fun _ =>
                dq32_elimBupd_blk44
              apply Entails.trans (by sep_perm :
                _ ⊢ ptsTo scPtr .full (u32ListBytes sc1) ∗
                  ptsToUninit (scPtr + BitVec.ofNat 64 (4 * len)) (4 * (scLen - len)) ∗
                  (ptsTo ptr .full (u32ListBytes (leWs ++ gtWs)) ∗
                    ptsTo (ab 0 + 16#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 scLen)) ∗ F))
              refine dq32_reclaim_sc hSc1Len hScCap (by omega) ?_
              exact Entails.trans (by sep_perm) (hCont44 hLePos hGtPos))
            (fun _ _ _ ⟨hOut2, _⟩ => by cases hOut2)
          apply Entails.trans _ hLift41
          simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]
          sep_perm)
    (fun _ _ _ ⟨_, _, _, hOut, _⟩ => by cases hOut)
  apply Entails.trans _ hLift31
  simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sepConj_emp]
  sep_perm

end VerifiedLibraries.RustStd.Sort
