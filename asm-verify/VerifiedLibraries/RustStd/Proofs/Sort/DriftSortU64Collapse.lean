/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortDefs
public import VerifiedLibraries.RustStd.Generated.Sort.DriftSortU64Decomp
public import VerifiedLibraries.RustStd.Proofs.Sort.DriftSortU64Merge
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.RustStd.Proofs.Pure.DriftsortPure
import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortV5Helpers
import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortV5Helpers

/-!
# `core::slice::sort::stable::drift::sort<u64/usize>` — Powersort Run-Stack Collapse

Proves the powersort run-stack collapse loop (`blocks 15, 17..29, 37, 38 → 39`) of
`driftSortU64_l2` on ProofLib V5 (Tier 0 `MidProg`), calling `driftSortU64_merge_blk30_wp`
for sorted-run merges and `driftQuicksortU64Spec` (in lazy mode only) for unsorted runs.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open Arm64 Arm64.Process AtomSep ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure.Driftsort
open VerifiedLibraries.RustStd.Generated.Sort.DriftSortU64Decomp

public section

private theorem bv64_shl3_eq (n : Nat) (hBound : 8 * n < 2 ^ 64) :
    BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.shiftLeft_eq]
  omega

private theorem bv64_mergeEnd_eq (ptr : BitVec 64) {scanPos tot : Nat}
    (hTot1 : 1 ≤ tot) (hLe : tot ≤ scanPos) (hBound : 8 * scanPos < 2 ^ 64) :
    (ptr - 8#64) + BitVec.ofNat 64 (8 * scanPos) =
      (ptr + BitVec.ofNat 64 (8 * (scanPos - tot))) + BitVec.ofNat 64 (8 * (tot - 1)) := by
  have h1 : BitVec.ofNat 64 (8 * scanPos) =
      8#64 + (BitVec.ofNat 64 (8 * (scanPos - tot)) + BitVec.ofNat 64 (8 * (tot - 1))) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hBound,
      Nat.mod_eq_of_lt (by omega : 8 * (scanPos - tot) < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 * (tot - 1) < 2 ^ 64)]
    omega
  rw [h1, ← BitVec.add_assoc, BitVec.sub_add_cancel, BitVec.add_assoc]

private theorem bv64_endPtr_eq (ptr : BitVec 64) {scanPos tot : Nat}
    (hLe : tot ≤ scanPos) (hBound : 8 * scanPos < 2 ^ 64) :
    ptr + BitVec.ofNat 64 (8 * scanPos) =
      (ptr + BitVec.ofNat 64 (8 * (scanPos - tot))) + BitVec.ofNat 64 (8 * tot) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hBound,
    Nat.mod_eq_of_lt (by omega : 8 * (scanPos - tot) < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 8 * tot < 2 ^ 64)]
  omega

private theorem bv64_sub_ofNat_eq {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  omega

private theorem bv64_add_ofNat_eq {a b : Nat} (h : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt h]

private theorem u64Array_split4 (ptr : BitVec 64) (p a b s : List (BitVec 64))
    (hBound : 8 * (p.length + a.length + b.length + s.length) ≤ 2 ^ 64) :
    ptsTo ptr .full (u64ListBytes (p ++ a ++ b ++ s)) =
      (ptsTo ptr .full (u64ListBytes p) ∗
       ptsTo (ptr + BitVec.ofNat 64 (8 * p.length)) .full (u64ListBytes a) ∗
       ptsTo ((ptr + BitVec.ofNat 64 (8 * p.length)) + BitVec.ofNat 64 (8 * a.length)) .full
         (u64ListBytes b) ∗
       ptsTo (ptr + BitVec.ofNat 64 (8 * (p.length + a.length + b.length))) .full
         (u64ListBytes s)) := by
  have h1 := u64Array_split_at ptr .full (p ++ a ++ b ++ s) p.length (by simp) (by simp; omega)
  have h1t : (p ++ a ++ b ++ s).take p.length = p := by
    simp [List.append_assoc]
  have h1d : (p ++ a ++ b ++ s).drop p.length = a ++ b ++ s := by
    simp [List.append_assoc]
  rw [h1t, h1d] at h1
  have h2 := u64Array_split_at (ptr + BitVec.ofNat 64 (8 * p.length)) .full (a ++ b ++ s)
    (a.length + b.length) (by simp) (by simp; omega)
  have h2t : (a ++ b ++ s).take (a.length + b.length) = a ++ b := by
    have : a.length + b.length = (a ++ b).length := by simp
    rw [this, List.take_left]
  have h2d : (a ++ b ++ s).drop (a.length + b.length) = s := by
    have : a.length + b.length = (a ++ b).length := by simp
    rw [this, List.drop_left]
  rw [h2t, h2d] at h2
  have h3 := u64Array_split_at (ptr + BitVec.ofNat 64 (8 * p.length)) .full (a ++ b) a.length
    (by simp) (by simp; omega)
  have h3t : (a ++ b).take a.length = a := List.take_left
  have h3d : (a ++ b).drop a.length = b := List.drop_left
  rw [h3t, h3d] at h3
  have haddr : (ptr + BitVec.ofNat 64 (8 * p.length)) + BitVec.ofNat 64 (8 * (a.length + b.length)) =
      ptr + BitVec.ofNat 64 (8 * (p.length + a.length + b.length)) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [haddr] at h2
  rw [h1, h2, h3, sepConj_assoc]

private theorem u64Array_split3_mid (ptr : BitVec 64) (p ab s : List (BitVec 64))
    (hBound : 8 * (p.length + ab.length + s.length) ≤ 2 ^ 64) :
    ptsTo ptr .full (u64ListBytes (p ++ ab ++ s)) =
      (ptsTo ptr .full (u64ListBytes p) ∗
       ptsTo (ptr + BitVec.ofNat 64 (8 * p.length)) .full (u64ListBytes ab) ∗
       ptsTo (ptr + BitVec.ofNat 64 (8 * (p.length + ab.length))) .full (u64ListBytes s)) := by
  have h1 := u64Array_split_at ptr .full (p ++ ab ++ s) p.length (by simp) (by simp; omega)
  have h1t : (p ++ ab ++ s).take p.length = p := by simp [List.append_assoc]
  have h1d : (p ++ ab ++ s).drop p.length = ab ++ s := by simp [List.append_assoc]
  rw [h1t, h1d] at h1
  have h2 := u64Array_split_at (ptr + BitVec.ofNat 64 (8 * p.length)) .full (ab ++ s) ab.length
    (by simp) (by simp; omega)
  have h2t : (ab ++ s).take ab.length = ab := List.take_left
  have h2d : (ab ++ s).drop ab.length = s := List.drop_left
  rw [h2t, h2d] at h2
  have haddr : (ptr + BitVec.ofNat 64 (8 * p.length)) + BitVec.ofNat 64 (8 * ab.length) =
      ptr + BitVec.ofNat 64 (8 * (p.length + ab.length)) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [haddr] at h2
  rw [h1, h2]

private theorem driftRunWord_and1_eq_zero (rLen : Nat) (rSorted : Bool) :
    ((driftRunWord rLen rSorted &&& 1#64) == 0#64) = !rSorted := by
  simpa using (driftRunWord_bit0 (rLen := rLen) (rSorted := rSorted))

private theorem driftRunWord_and1_ne_zero (rLen : Nat) (rSorted : Bool) :
    ((driftRunWord rLen rSorted &&& 1#64) != 0#64) = rSorted := by
  have h := driftRunWord_and1_eq_zero rLen rSorted
  cases rSorted <;> simp_all

private theorem bv32_qsort_limit_eq (n : Nat) :
    (BitVec.zeroExtend 64
      (((BitVec.truncate 32 (BitVec.ofNat 64 (bvClz (BitVec.ofNat 64 n ||| 1#64)))) <<< 1) ^^^ 0x7e#32)).truncate 32 =
      BitVec.ofNat 32 (driftsortQsortMaxLimit n) := by
  have hTrunc : ∀ x : BitVec 32, (BitVec.zeroExtend 64 x).truncate 32 = x := by
    intro x; apply BitVec.eq_of_toNat_eq
    simp [BitVec.truncate, BitVec.zeroExtend]
  rw [hTrunc]
  have hClz : BitVec.ofNat 64 (bvClz (BitVec.ofNat 64 n ||| 1#64)) = (BitVec.ofNat 64 n ||| 1#64).clz := by
    apply BitVec.eq_of_toNat_eq
    rw [bvClz64_eq_clz_toNat]
    simp
  rw [hClz]
  exact driftsort_clz_limit_bv32

/-- Shared continuation for `B28 → B29 → B30 → B17` once both `leftSorted` and `rightSorted`
    are sorted. -/
private theorem driftSortU64_blk28_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {eager : Bool} {len0 mcs qsortStack : Nat}
    (hExt : DriftSortMergeExtHyps P ext eager len0 mcs qsortStack)
    {ptr scratchPtr cmpPtr : BitVec 64}
    {pref leftSorted rightSorted suff : List (BitVec 64)}
    {top' scLen power : Nat}
    {F : SepProp}
    (hLPos : 0 < leftSorted.length) (hRPos : 0 < rightSorted.length)
    (hLSorted : SortedByKey BitVec.toNat leftSorted)
    (hRSorted : SortedByKey BitVec.toNat rightSorted)
    (hTotBound : 8 * (pref.length + leftSorted.length + rightSorted.length + suff.length) ≤ 2 ^ 48)
    (hMinSc : min leftSorted.length rightSorted.length ≤ scLen) (hScBound : 8 * scLen ≤ 2 ^ 63)
    (hCont17 :
      (ptsTo ptr .full (u64ListBytes
          (pref ++ stableMerge BitVec.toNat leftSorted rightSorted ++ suff)) ∗
       ptsToUninit scratchPtr (8 * scLen) ∗
       ptsToU64 (ab 0 + 48#64) .full
         ((ptr + BitVec.ofNat 64 (8 * pref.length)) +
           BitVec.ofNat 64 (8 * (leftSorted.length + rightSorted.length - 1))) ∗
       ptsToU64 (ab 0 + 64#64) .full cmpPtr ∗
       ptsToU64 (ab 0 + 88#64) .full scratchPtr ∗
       ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 power) ∗
       ptsToU64 (ab 0 + 104#64) .full (BitVec.ofNat 64 scLen) ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        driftSortU64_l2 ab post tailPost onExit 17
        [.int .w64 (BitVec.ofNat 64 scLen),
         .int .w64 (ab 0 + 720#64),
         .int .w64 cmpPtr,
         .int .w64 (BitVec.ofNat 64 (leftSorted.length + rightSorted.length)),
         .int .w64 (BitVec.ofNat 64 top'),
         .int .w64 (BitVec.ofNat 64 power),
         .int .w64 ((ptr + BitVec.ofNat 64 (8 * pref.length)) +
           BitVec.ofNat 64 (8 * (leftSorted.length + rightSorted.length))),
         .int .w64 (BitVec.ofNat 64 top')]) :
    (ptsTo ptr .full (u64ListBytes (pref ++ leftSorted ++ rightSorted ++ suff)) ∗
     ptsToUninit scratchPtr (8 * scLen) ∗
     ptsToU64 (ab 0 + 48#64) .full
       ((ptr + BitVec.ofNat 64 (8 * pref.length)) +
         BitVec.ofNat 64 (8 * (leftSorted.length + rightSorted.length - 1))) ∗
     ptsToU64 (ab 0 + 64#64) .full cmpPtr ∗
     ptsToU64 (ab 0 + 88#64) .full scratchPtr ∗
     ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 power) ∗
     ptsToU64 (ab 0 + 104#64) .full (BitVec.ofNat 64 scLen) ∗ F) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
      driftSortU64_l2 ab post tailPost onExit 28
      [.int .w64 (BitVec.ofNat 64 scLen),
       .int .w64 (ab 0 + 720#64),
       .int .w64 (ptr + BitVec.ofNat 64 (8 * pref.length)),
       .int .w64 cmpPtr,
       .int .w64 (BitVec.ofNat 64 (leftSorted.length + rightSorted.length)),
       .int .w64 (BitVec.ofNat 64 top'),
       .int .w64 (BitVec.ofNat 64 power),
       .int .w64 ((ptr + BitVec.ofNat 64 (8 * pref.length)) +
         BitVec.ofNat 64 (8 * (leftSorted.length + rightSorted.length))),
       .int .w64 (BitVec.ofNat 64 top'),
       .int .w64 (BitVec.ofNat 64 leftSorted.length),
       .int .w64 (BitVec.ofNat 64 rightSorted.length)] := by
  prog_enter
  prog_pure_n 2
  have hLNe0 : (BitVec.ofNat 64 leftSorted.length == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have h1 := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : leftSorted.length < 2 ^ 64)] at h1
    omega
  rw [hLNe0]
  dsimp only [wpOps]
  refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
    (cond := false) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
  simp only [Bool.false_eq_true, ↓reduceIte, envGetList, envGet, List.map, List.getD,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  prog_enter
  prog_pure_n 3
  have hRLtEq : (BitVec.ofNat 64 rightSorted.length).ult (BitVec.ofNat 64 leftSorted.length) =
      decide (rightSorted.length < leftSorted.length) := by
    simp [BitVec.ult, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : rightSorted.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : leftSorted.length < 2 ^ 64)]
  have hMinSel : (if (BitVec.ofNat 64 rightSorted.length).ult (BitVec.ofNat 64 leftSorted.length) = true
      then BitVec.ofNat 64 rightSorted.length else BitVec.ofNat 64 leftSorted.length) =
      BitVec.ofNat 64 (if rightSorted.length < leftSorted.length then rightSorted.length else leftSorted.length) := by
    rw [hRLtEq]; by_cases h : rightSorted.length < leftSorted.length <;> simp [h]
  rw [hMinSel]
  have hScLtF : (BitVec.ofNat 64 scLen).ult
      (BitVec.ofNat 64 (if rightSorted.length < leftSorted.length then rightSorted.length else leftSorted.length)) =
      false := by
    have hMin' : (if rightSorted.length < leftSorted.length then rightSorted.length else leftSorted.length) ≤ scLen := by
      dsimp only [min] at hMinSc; split at hMinSc <;> split <;> omega
    simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : scLen < 2 ^ 64)]
    split
    · rw [Nat.mod_eq_of_lt (by omega)]; split at hMin' <;> omega
    · rw [Nat.mod_eq_of_lt (by omega)]; split at hMin' <;> omega
  rw [hScLtF]
  dsimp only [wpOps]
  refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
    (cond := false) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
  simp only [Bool.false_eq_true, ↓reduceIte, envGetList, envGet, List.map, List.getD,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  have hSplitPre : ptsTo ptr .full (u64ListBytes (pref ++ leftSorted ++ rightSorted ++ suff)) =
      (ptsTo ptr .full (u64ListBytes pref) ∗
       ptsTo (ptr + BitVec.ofNat 64 (8 * pref.length)) .full (u64ListBytes (leftSorted ++ rightSorted)) ∗
       ptsTo (ptr + BitVec.ofNat 64 (8 * (pref.length + (leftSorted ++ rightSorted).length))) .full
         (u64ListBytes suff)) := by
    have h := u64Array_split3_mid ptr pref (leftSorted ++ rightSorted) suff (by simp; omega)
    simpa [List.append_assoc] using h
  refine Entails.trans ?_ (driftSortU64_merge_blk30_wp hExt
    (leftPtr := ptr + BitVec.ofNat 64 (8 * pref.length)) (scratchPtr := scratchPtr)
    (cmpPtr := cmpPtr) (L := leftSorted) (R := rightSorted)
    (top' := top') (scLen := scLen) (power := power)
    (F := ptsTo ptr .full (u64ListBytes pref) ∗
      ptsTo (ptr + BitVec.ofNat 64 (8 * (pref.length + (leftSorted ++ rightSorted).length))) .full
        (u64ListBytes suff) ∗ F)
    hLPos hRPos hLSorted hRSorted (by omega) hMinSc (by omega) ?_)
  · rw [hSplitPre]; sep_perm
  · have hMergeLen : (stableMerge BitVec.toNat leftSorted rightSorted).length =
        leftSorted.length + rightSorted.length := stableMerge_length (key := BitVec.toNat) leftSorted rightSorted
    have hSplitPost := u64Array_split3_mid ptr pref (stableMerge BitVec.toNat leftSorted rightSorted)
      suff (by rw [hMergeLen]; omega)
    rw [hMergeLen] at hSplitPost
    refine Entails.trans ?_ hCont17
    rw [hSplitPost]
    simp only [List.length_append]
    sep_perm

/-- Helper for `B22` (right run already sorted, jumps to `B28`) and `B27` (right run unsorted,
    sorts it via `hQsortLazy`, jumps to `B28`). -/
private theorem driftSortU64_blk27_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {eager : Bool} {len0 mcs qsortStack : Nat}
    (hExt : DriftSortMergeExtHyps P ext eager len0 mcs qsortStack)
    (hEagerF : eager = false)
    {ptr scratchPtr cmpPtr : BitVec 64}
    {pref leftSorted rightOrig suff : List (BitVec 64)}
    {top' scLen power : Nat}
    {F : SepProp}
    (hLPos : 0 < leftSorted.length) (hRPos : 0 < rightOrig.length)
    (hRLen0 : rightOrig.length ≤ len0) (hLen0Bound : len0 < 2 ^ 30)
    (hRSc : rightOrig.length ≤ scLen) (hScGe48 : 48 ≤ scLen) (hScBound : 8 * scLen ≤ 2 ^ 63)
    (hLSorted : SortedByKey BitVec.toNat leftSorted)
    (hTotBound : 8 * (pref.length + leftSorted.length + rightOrig.length + suff.length) ≤ 2 ^ 48)
    (hMinSc : min leftSorted.length rightOrig.length ≤ scLen)
    (hCont17 :
      ∀ rightSorted : List (BitVec 64),
        StableSortedByKey BitVec.toNat rightOrig rightSorted →
        (ptsTo ptr .full (u64ListBytes
            (pref ++ stableMerge BitVec.toNat leftSorted rightSorted ++ suff)) ∗
         ptsToUninit scratchPtr (8 * scLen) ∗
         ptsToU64 (ab 0 + 48#64) .full
           ((ptr + BitVec.ofNat 64 (8 * pref.length)) +
             BitVec.ofNat 64 (8 * (leftSorted.length + rightOrig.length - 1))) ∗
         ptsToU64 (ab 0 + 64#64) .full cmpPtr ∗
         ptsToU64 (ab 0 + 88#64) .full scratchPtr ∗
         ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 power) ∗
         ptsToU64 (ab 0 + 104#64) .full (BitVec.ofNat 64 scLen) ∗ F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
          driftSortU64_l2 ab post tailPost onExit 17
          [.int .w64 (BitVec.ofNat 64 scLen),
           .int .w64 (ab 0 + 720#64),
           .int .w64 cmpPtr,
           .int .w64 (BitVec.ofNat 64 (leftSorted.length + rightOrig.length)),
           .int .w64 (BitVec.ofNat 64 top'),
           .int .w64 (BitVec.ofNat 64 power),
           .int .w64 ((ptr + BitVec.ofNat 64 (8 * pref.length)) +
             BitVec.ofNat 64 (8 * (leftSorted.length + rightOrig.length))),
           .int .w64 (BitVec.ofNat 64 top')]) :
    (ptsTo ptr .full (u64ListBytes (pref ++ leftSorted ++ rightOrig ++ suff)) ∗
     ptsToUninit scratchPtr (8 * scLen) ∗
     ptsToU64 (ab 0 + 48#64) .full
       ((ptr + BitVec.ofNat 64 (8 * pref.length)) +
         BitVec.ofNat 64 (8 * (leftSorted.length + rightOrig.length - 1))) ∗
     ptsToU64 (ab 0 + 64#64) .full cmpPtr ∗
     ptsToU64 (ab 0 + 88#64) .full scratchPtr ∗
     ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 power) ∗
     ptsToU64 (ab 0 + 104#64) .full (BitVec.ofNat 64 scLen) ∗ F) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
      driftSortU64_l2 ab post tailPost onExit 27
      [.int .w64 (ab 0 + 720#64),
       .int .w64 (ptr + BitVec.ofNat 64 (8 * pref.length)),
       .int .w64 cmpPtr,
       .int .w64 (BitVec.ofNat 64 (leftSorted.length + rightOrig.length)),
       .int .w64 (BitVec.ofNat 64 top'),
       .int .w64 ((ptr + BitVec.ofNat 64 (8 * pref.length)) +
         BitVec.ofNat 64 (8 * (leftSorted.length + rightOrig.length))),
       .int .w64 (BitVec.ofNat 64 top'),
       .int .w64 (BitVec.ofNat 64 leftSorted.length),
       .int .w64 (BitVec.ofNat 64 rightOrig.length)] := by
  prog_enter
  prog_pure_n 6
  prog_load
  prog_pure_n 2
  prog_load
  prog_pure_n 15
  have hSplit := u64Array_split4 ptr pref leftSorted rightOrig suff (by omega)
  refine Entails.trans (by rw [hSplit]; exact Entails.refl _) ?_
  have hShlL := bv64_shl3_eq leftSorted.length (by omega)
  rw [hShlL]
  have hLimLe := driftsortQsortMaxLimit_mono hRLen0 (by omega : len0 < 2 ^ 64)
  have hQs := hExt.hQsortLazy hEagerF rightOrig scLen (driftsortQsortMaxLimit rightOrig.length)
    hRLen0 hLimLe
  prog_ext_call! hQs => _
  · exact hExt.hP1
  · dsimp only [ABI.V2.CallSpec.a64, List.map, ABI.V2.CallSpec.listGetD, ABI.V2.AbiVal.as64,
      ancPivotU64Res]
    have hLimLt : driftsortQsortMaxLimit rightOrig.length < 2 ^ 32 := by
      rw [driftsortQsortLimit_eq_two_mul_log2 hRPos (by omega)]
      have hLog : Nat.log2 rightOrig.length < 64 := (Nat.log2_lt (by omega)).mpr (by omega)
      omega
    refine ⟨rfl, rfl, ?_, hLimLt, by omega, by omega, by omega⟩
    exact bv32_qsort_limit_eq rightOrig.length
  · dsimp only [ABI.V2.CallSpec.a64, List.map, ABI.V2.CallSpec.listGetD, ABI.V2.AbiVal.as64,
      ancPivotU64Res]
    refine Entails.trans (by sep_perm) ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun rightSorted => ?_
    refine Entails.trans (by rw [sepConj_assoc]; exact Entails.refl _) ?_
    refine pure_sepConj_elim_left fun hRSt => ?_
    have hRLenEq : rightSorted.length = rightOrig.length := StableSortedByKey.length_eq hRSt
    prog_pure_n 1
    prog_load
    prog_pure_n 1
    prog_load
    prog_pure_n 2
    have hRNe0 : (BitVec.ofNat 64 rightOrig.length == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      have h1 := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : rightOrig.length < 2 ^ 64)] at h1
      omega
    rw [hRNe0]
    dsimp only [wpOps]
    refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
      (cond := false) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
    simp only [Bool.false_eq_true, ↓reduceIte, envGetList, envGet, List.map, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    have hSplit' := u64Array_split4 ptr pref leftSorted rightSorted suff (by rw [hRLenEq]; omega)
    rw [hRLenEq] at hSplit'
    have h28 := driftSortU64_blk28_wp hExt
      (pref := pref) (leftSorted := leftSorted) (rightSorted := rightSorted) (suff := suff)
      (top' := top') (scLen := scLen) (power := power) (F := F)
      hLPos (by omega) hLSorted hRSt.2.1 (by omega) (by rw [hRLenEq]; exact hMinSc) hScBound
      (by rw [hRLenEq]; exact hCont17 rightSorted hRSt)
    rw [hRLenEq] at h28
    refine Entails.trans ?_ h28
    rw [hSplit']
    refine Entails.trans (by sep_perm : _ ⊢ ⌜True⌝ ∗ _) (pure_sepConj_elim_left fun _ => by sep_perm)

/-- Complete powersort run-stack collapse (`B15 → B18 → ... → B39`). -/
theorem driftSortU64_collapse_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {eager : Bool} {mcs qsortStack : Nat}
    {ptr scratchPtr cmpPtr scale nextRunWord s48 s56 s72 s96 : BitVec 64}
    {xs0 : List (BitVec 64)}
    {scLen minGood scanPos power : Nat}
    {runsMem : List (BitVec 64)} {powersMem : List (BitVec 8)}
    {st : List (DriftStackRun (BitVec 64) × Nat)}
    {curRun : DriftStackRun (BitVec 64)}
    {F : SepProp}
    (hExt : DriftSortMergeExtHyps P ext eager xs0.length mcs qsortStack)
    (hLenBound : xs0.length < 2 ^ 30)
    (hScMin : max (xs0.length - xs0.length / 2) 48 ≤ scLen)
    (hScBound : 8 * scLen ≤ 2 ^ 63)
    (hPowBound : power ≤ 63)
    (hStPos : 1 ≤ st.length)
    (hStInv : DriftRunStackInv BitVec.toNat eager scLen runsMem powersMem st)
    (hCurValid : DriftStackRunValid BitVec.toNat eager scLen curRun)
    (hScanLe : scanPos ≤ xs0.length)
    (hOrigEq : driftStackRunsOrig st ++ curRun.orig = xs0.take scanPos)
    (hCont39 :
      ∀ (st' : List (DriftStackRun (BitVec 64) × Nat))
        (curRun' : DriftStackRun (BitVec 64)),
        DriftRunStackInv BitVec.toNat eager scLen runsMem powersMem st' →
        DriftStackRunValid BitVec.toNat eager scLen curRun' →
        (∀ i (hi : i < st'.length), (st'[i]'hi).2 < power) →
        driftStackRunsOrig st' ++ curRun'.orig = xs0.take scanPos →
        (ptsTo ptr .full (u64ListBytes (driftStackRunsCur st' ++ curRun'.cur ++ xs0.drop scanPos)) ∗
         ptsToUninit scratchPtr (8 * scLen) ∗
         driftSortU64FixedSlots ab ptr scratchPtr cmpPtr scale xs0.length scLen minGood eager ∗
         driftSortU64SpillSlots ab ((ptr - 8#64) + BitVec.ofNat 64 (8 * scanPos))
           nextRunWord (BitVec.ofNat 64 scanPos) (BitVec.ofNat 64 power) ∗
         ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
         ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem) ∗ F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
          driftSortU64_l2 ab post tailPost onExit 39
          [.int .w64 (BitVec.ofNat 64 scLen),
           .int .w64 (ab 0 + 720#64),
           .int .w64 (BitVec.ofNat 64 xs0.length),
           .int .w64 cmpPtr,
           .int .w64 (BitVec.ofNat 64 scanPos),
           .int .w64 (driftRunWord curRun'.orig.length curRun'.sorted),
           .int .w64 (BitVec.ofNat 64 (st'.length + 1)),
           .int .w64 (BitVec.ofNat 64 power),
           .int .w64 nextRunWord]) :
    (ptsTo ptr .full (u64ListBytes (driftStackRunsCur st ++ curRun.cur ++ xs0.drop scanPos)) ∗
     ptsToUninit scratchPtr (8 * scLen) ∗
     driftSortU64FixedSlots ab ptr scratchPtr cmpPtr scale xs0.length scLen minGood eager ∗
     driftSortU64SpillSlots ab s48 s56 s72 s96 ∗
     ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
     ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem) ∗ F) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
      driftSortU64_l2 ab post tailPost onExit 15
      [.int .w64 (BitVec.ofNat 64 scLen),
       .int .w64 (ab 0 + 720#64),
       .int .w64 cmpPtr,
       .int .w64 (BitVec.ofNat 64 scanPos),
       .int .w64 (driftRunWord curRun.orig.length curRun.sorted),
       .int .w64 (BitVec.ofNat 64 (st.length + 1)),
       .int .w64 (BitVec.ofNat 64 power),
       .int .w64 nextRunWord] := by
  have hScanEq : (driftStackRunsOrig st).length + curRun.orig.length = scanPos := by
    have h := congrArg List.length hOrigEq; simp [List.length_take] at h; omega
  have hShlScan := bv64_shl3_eq scanPos (by omega)
  dsimp only [driftSortU64FixedSlots, driftSortU64SpillSlots]
  prog_enter
  prog_steps_block
  rw [hShlScan]
  -- Loop at B18 with measure `st.length`
  let LoopPre : Nat → List Val → SepProp := fun n args =>
    ∃ₛ stL : List (DriftStackRun (BitVec 64) × Nat),
    ∃ₛ curL : DriftStackRun (BitVec 64),
      ⌜n = stL.length ∧ 1 ≤ stL.length ∧
       DriftRunStackInv BitVec.toNat eager scLen runsMem powersMem stL ∧
       DriftStackRunValid BitVec.toNat eager scLen curL ∧
       driftStackRunsOrig stL ++ curL.orig = xs0.take scanPos ∧
       args = [.int .w64 (BitVec.ofNat 64 scLen),
               .int .w64 (ab 0 + 720#64),
               .int .w64 cmpPtr,
               .int .w64 (driftRunWord curL.orig.length curL.sorted),
               .int .w64 (BitVec.ofNat 64 (stL.length + 1)),
               .int .w64 (BitVec.ofNat 64 power),
               .int .w64 (ptr + BitVec.ofNat 64 (8 * scanPos))]⌝ ∗
      ptsTo ptr .full (u64ListBytes (driftStackRunsCur stL ++ curL.cur ++ xs0.drop scanPos)) ∗
      ptsToUninit scratchPtr (8 * scLen) ∗
      driftSortU64FixedSlots ab ptr scratchPtr cmpPtr scale xs0.length scLen minGood eager ∗
      driftSortU64SpillSlots ab ((ptr - 8#64) + BitVec.ofNat 64 (8 * scanPos))
        nextRunWord (BitVec.ofNat 64 scanPos) (BitVec.ofNat 64 power) ∗
      ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
      ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem) ∗ F
  have hLoop := wpBlockTerm_loop_gen
    (A := progArch arm64V4Arch .erased P ext cfg onExit) (lm := .erased)
    (envCtx := ext) (cfg := cfg) (fn := driftSortU64_l2) (ab := ab)
    (post := post) (tailPost := tailPost) (onExit := onExit)
    18 LoopPre (fun n args ih => by
      dsimp only [LoopPre]
      refine sepExists_elim fun stL => sepExists_elim fun curL =>
        pure_sepConj_elim_left fun ⟨hn, hStLPos, hStLInv, hCurLValid, hOrigL, hArgs⟩ => ?_
      subst hArgs
      have hStSplit : ∃ (rest : List (DriftStackRun (BitVec 64) × Nat))
          (leftRun : DriftStackRun (BitVec 64)) (leftPow : Nat), stL = rest ++ [(leftRun, leftPow)] := by
        cases hRev : stL.reverse with
        | nil =>
          have h0 := congrArg List.length hRev
          simp only [List.length_reverse, List.length_nil] at h0; omega
        | cons hd tl =>
          refine ⟨tl.reverse, hd.1, hd.2, ?_⟩
          have := congrArg List.reverse hRev
          simpa using this
      rcases hStSplit with ⟨rest, leftRun, leftPow, hStEq'⟩
      rw [hStEq'] at hStLInv hOrigL
      obtain ⟨hRestInv, hLeftValid, hLPow1, hLPow63, hRunMemAt, hPowMemAt⟩ :=
        DriftRunStackInv.pop hStLInv
      have hStLenEq : stL.length = rest.length + 1 := by rw [hStEq']; simp
      have hRestLe62 : rest.length ≤ 62 := by have := hStLInv.length_le_63; simp at this; omega
      have hCurLenEq := hCurLValid.cur_length
      have hLeftLenEq := hLeftValid.cur_length
      have hRestCurLen := hRestInv.cur_length_eq_orig
      have hScanEqL : (driftStackRunsOrig rest).length + leftRun.orig.length + curL.orig.length = scanPos := by
        have h := congrArg List.length hOrigL
        simp [driftStackRunsOrig_append_singleton, List.length_take] at h; omega
      have hLeftPos : 1 ≤ leftRun.orig.length := hLeftValid.1
      have hRightPos : 1 ≤ curL.orig.length := hCurLValid.1
      have hTotLeLen : leftRun.orig.length + curL.orig.length ≤ xs0.length := by omega
      have hMinSc : min leftRun.orig.length curL.orig.length ≤ scLen := by omega
      -- Helper: exit via B38 → B39 with (stExit, curExit)
      have hExit38 : ∀ (stE : List (DriftStackRun (BitVec 64) × Nat)) (curE : DriftStackRun (BitVec 64)),
          DriftRunStackInv BitVec.toNat eager scLen runsMem powersMem stE →
          DriftStackRunValid BitVec.toNat eager scLen curE →
          (∀ i (hi : i < stE.length), (stE[i]'hi).2 < power) →
          driftStackRunsOrig stE ++ curE.orig = xs0.take scanPos →
          (ptsTo ptr .full (u64ListBytes (driftStackRunsCur stE ++ curE.cur ++ xs0.drop scanPos)) ∗
           ptsToUninit scratchPtr (8 * scLen) ∗
           driftSortU64FixedSlots ab ptr scratchPtr cmpPtr scale xs0.length scLen minGood eager ∗
           driftSortU64SpillSlots ab ((ptr - 8#64) + BitVec.ofNat 64 (8 * scanPos))
             nextRunWord (BitVec.ofNat 64 scanPos) (BitVec.ofNat 64 power) ∗
           ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
           ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem) ∗ F) ⊢
          wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
            driftSortU64_l2 ab post tailPost onExit 38
            [.int .w64 (BitVec.ofNat 64 scLen),
             .int .w64 (ab 0 + 720#64),
             .int .w64 cmpPtr,
             .int .w64 (driftRunWord curE.orig.length curE.sorted),
             .int .w64 (BitVec.ofNat 64 (stE.length + 1)),
             .int .w64 (BitVec.ofNat 64 power)] := by
        intro stE curE hInvE hValE hLtE hOrigE
        dsimp only [driftSortU64FixedSlots, driftSortU64SpillSlots]
        prog_enter
        prog_steps_block
        refine Entails.trans ?_ (hCont39 stE curE hInvE hValE hLtE hOrigE)
        dsimp only [driftSortU64FixedSlots, driftSortU64SpillSlots]
        sep_perm
      -- Enter B18
      prog_enter
      prog_pure_n 5
      have hTopSub1 : BitVec.ofNat 64 (stL.length + 1) - 1#64 = BitVec.ofNat 64 (rest.length + 1) := by
        rw [hStLenEq]; exact bv64_sub_ofNat_eq (by omega) (by omega)
      rw [hTopSub1]
      refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem) ∗ _)
        (wpOps_load_u8List (base := ab 0 + 646#64) (dq := .full) (xs := powersMem)
          (i := rest.length + 1) rfl (by rw [hRestInv.hpow_len]; omega) ?_)
      rw [hPowMemAt]
      prog_pure_n 3
      have hCmpPow : (BitVec.setWidth 32 (BitVec.ofNat 8 leftPow)).ult
          ((BitVec.ofNat 64 power).truncate 32) = decide (leftPow < power) := by
        simp [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : leftPow < 256),
          Nat.mod_eq_of_lt (by omega : leftPow < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : power < 2 ^ 32)]
      rw [hCmpPow]
      by_cases hPowLt : leftPow < power
      · simp only [hPowLt, decide_true]
        dsimp only [wpOps]
        refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
          (cond := true) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
        simp only [↓reduceIte, envGetList, envGet, List.map, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        have hAllLt : ∀ i (hi : i < (rest ++ [(leftRun, leftPow)]).length),
            ((rest ++ [(leftRun, leftPow)])[i]'hi).2 < power := by
          intro i hi
          by_cases hLast : i = rest.length
          · subst hLast; simp [hPowLt]
          · have hi' : i < rest.length := by simp at hi; omega
            have hlt := hStLInv.hpow_inc i rest.length hi (by simp) hi'
            simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem_cons_zero] at hlt
            omega
        have hEx := hExit38 (rest ++ [(leftRun, leftPow)]) curL hStLInv hCurLValid hAllLt hOrigL
        rw [← hStEq'] at hEx
        refine Entails.trans ?_ hEx
        sep_perm
      · simp only [hPowLt, decide_false]
        dsimp only [wpOps]
        refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
          (cond := false) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
        simp only [Bool.false_eq_true, ↓reduceIte, envGetList, envGet, List.map, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        -- Enter B19
        prog_enter
        prog_pure_n 8
        have hShlTop := bv64_shl3_eq (rest.length + 1) (by omega)
        rw [hShlTop]
        refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗ _)
          (wpOps_load_u64List (base := ab 0 + 112#64) (dq := .full) (xs := runsMem)
            (i := rest.length + 1) rfl (by rw [hRestInv.hruns_len]; omega) ?_)
        rw [hRunMemAt]
        prog_pure_n 14
        have hLsrL := driftRunWord_lsr1 (rLen := leftRun.orig.length) (rSorted := leftRun.sorted) (by omega)
        have hLsrR := driftRunWord_lsr1 (rLen := curL.orig.length) (rSorted := curL.sorted) (by omega)
        have hOrr : (BitVec.zeroExtend 64
            ((driftRunWord leftRun.orig.length leftRun.sorted).truncate 32 |||
              (driftRunWord curL.orig.length curL.sorted).truncate 32) &&& 1#64) =
            if (leftRun.sorted || curL.sorted) then 1#64 else 0#64 :=
          driftRunWord_orr_and1 (lLen := leftRun.orig.length) (rLen := curL.orig.length)
            (lS := leftRun.sorted) (rS := curL.sorted)
        have hTotAdd := bv64_add_ofNat_eq (a := leftRun.orig.length) (b := curL.orig.length) (by omega)
        rw [hLsrL, hLsrR, hOrr, hTotAdd]
        have hTotLeScEq : (BitVec.ofNat 64 (leftRun.orig.length + curL.orig.length)).ule
            (BitVec.ofNat 64 scLen) = decide (leftRun.orig.length + curL.orig.length ≤ scLen) := by
          simp [BitVec.ule, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : leftRun.orig.length + curL.orig.length < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : scLen < 2 ^ 64)]
        rw [hTotLeScEq]
        by_cases hCoal : !(leftRun.sorted || curL.sorted) ∧ leftRun.orig.length + curL.orig.length ≤ scLen
        · obtain ⟨hNeither, hTotSc⟩ := hCoal
          have hLSF : leftRun.sorted = false := by cases h1 : leftRun.sorted <;> simp_all
          have hRSF : curL.sorted = false := by cases h1 : curL.sorted <;> simp_all
          have hEagerF : eager = false := (hLeftValid.2.2 hLSF).1
          simp only [hLSF, hRSF, hTotSc, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
            decide_true, beq_self_eq_true]
          dsimp only [wpOps]
          refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
            (cond := true) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
          simp only [↓reduceIte, envGetList, envGet, List.map, List.getD,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
          -- B24: lazy coalesce
          prog_enter
          prog_pure_n 4
          have hMkFalse := driftRunWord_make_false (rLen := leftRun.orig.length + curL.orig.length) (by omega)
          rw [hMkFalse]
          let mergedRun : DriftStackRun (BitVec 64) :=
            { orig := leftRun.orig ++ curL.orig, cur := leftRun.cur ++ curL.cur, sorted := false }
          have hMergedValid : DriftStackRunValid BitVec.toNat eager scLen mergedRun := by
            refine ⟨by simp [mergedRun]; omega, fun h => Bool.noConfusion h, fun _ => ?_⟩
            dsimp only [mergedRun]
            refine ⟨hEagerF, ?_, by simp; omega⟩
            rw [(hLeftValid.2.2 hLSF).2.1, (hCurLValid.2.2 hRSF).2.1]
          have hOrigM : driftStackRunsOrig rest ++ mergedRun.orig = xs0.take scanPos := by
            simpa [mergedRun, driftStackRunsOrig_append_singleton, List.append_assoc] using hOrigL
          have hCurM : driftStackRunsCur stL ++ curL.cur ++ xs0.drop scanPos =
              driftStackRunsCur rest ++ mergedRun.cur ++ xs0.drop scanPos := by
            rw [hStEq']; simp [mergedRun, driftStackRunsCur_append_singleton, List.append_assoc]
          have hGt1 : (1#64 : BitVec 64).ult (BitVec.ofNat 64 (rest.length + 1)) =
              decide (1 ≤ rest.length) := by
            have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
            have h2 : (BitVec.ofNat 64 (rest.length + 1)).toNat = rest.length + 1 := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            rw [BitVec.ult, h1, h2]
            by_cases h : 1 ≤ rest.length
            · simp only [h, decide_true, decide_eq_true_eq]; omega
            · simp only [h, decide_false, decide_eq_false_iff_not]; omega
          rw [hGt1]
          by_cases hRestPos : 1 ≤ rest.length
          · simp only [hRestPos, decide_true]
            dsimp only [wpOps]
            refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
              (cond := true) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
            simp only [↓reduceIte, envGetList, envGet, List.map, List.getD,
              List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
            refine Entails.trans ?_ (ih rest.length _ (by omega))
            dsimp only [LoopPre]
            refine Entails.trans ?_ (sepExists_intro _ rest)
            refine Entails.trans ?_ (sepExists_intro _ mergedRun)
            refine pure_sepConj_intro_left ⟨rfl, hRestPos, hRestInv, hMergedValid, hOrigM, ?_⟩ ?_
            · simp [mergedRun]
            · rw [hCurM]; sep_perm
          · have hRestNil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
            simp only [hRestPos, decide_false]
            dsimp only [wpOps]
            refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
              (cond := false) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
            simp only [Bool.false_eq_true, ↓reduceIte, envGetList, envGet, List.map, List.getD,
              List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
            -- B25 → B37 → B38
            prog_enter; prog_steps_block
            have hEx := hExit38 [] mergedRun (by subst hRestNil; exact hRestInv)
              hMergedValid (fun _ hi => by simp at hi) (by subst hRestNil; exact hOrigM)
            simp only [mergedRun, List.length_append, List.length_nil, Nat.zero_add] at hEx
            refine Entails.trans ?_ hEx
            rw [hCurM, hRestNil]; sep_perm
        · -- Branch to B20 (sort unsorted runs if any, then merge via B28 → B29 → B30 → B17)
          have hCondF : (if decide (leftRun.orig.length + curL.orig.length ≤ scLen) = true then
              ((if (leftRun.sorted || curL.sorted) = true then 1#64 else 0#64) == 0#64) else false) = false := by
            by_cases h1 : leftRun.orig.length + curL.orig.length ≤ scLen
            · have h2 : (leftRun.sorted || curL.sorted) = true := by
                cases hL : leftRun.sorted <;> cases hR : curL.sorted <;> simp_all
              simp [h1, h2]
            · simp [h1]
          rw [hCondF]
          dsimp only [wpOps]
          refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
            (cond := false) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
          simp only [Bool.false_eq_true, ↓reduceIte, envGetList, envGet, List.map, List.getD,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
          -- Shared B17 continuation after merge produces `mergedSorted`
          have hCont17 : ∀ (leftSorted rightSorted : List (BitVec 64)),
              StableSortedByKey BitVec.toNat leftRun.orig leftSorted →
              StableSortedByKey BitVec.toNat curL.orig rightSorted →
              (ptsTo ptr .full (u64ListBytes
                  (driftStackRunsCur rest ++ stableMerge BitVec.toNat leftSorted rightSorted ++
                    xs0.drop scanPos)) ∗
               ptsToUninit scratchPtr (8 * scLen) ∗
               ptsToU64 (ab 0 + 48#64) .full
                 ((ptr + BitVec.ofNat 64 (8 * (driftStackRunsCur rest).length)) +
                   BitVec.ofNat 64 (8 * (leftRun.orig.length + curL.orig.length - 1))) ∗
               ptsToU64 (ab 0 + 64#64) .full cmpPtr ∗
               ptsToU64 (ab 0 + 88#64) .full scratchPtr ∗
               ptsToU64 (ab 0 + 96#64) .full (BitVec.ofNat 64 power) ∗
               ptsToU64 (ab 0 + 104#64) .full (BitVec.ofNat 64 scLen) ∗
               (ptsToU64 (ab 0 + 16#64) .full scale ∗
                ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 xs0.length) ∗
                ptsToU64 (ab 0 + 32#64) .full (ptr - 8#64) ∗
                ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 minGood) ∗
                ptsToU64 (ab 0 + 80#64) .full ptr ∗
                ptsToU32 (ab 0 + 12#64) .full (if eager then 1#32 else 0#32) ∗
                ptsToU64 (ab 0 + 56#64) .full nextRunWord ∗
                ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 scanPos) ∗
                ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
                ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem) ∗ F)) ⊢
              wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
                driftSortU64_l2 ab post tailPost onExit 17
                [.int .w64 (BitVec.ofNat 64 scLen),
                 .int .w64 (ab 0 + 720#64),
                 .int .w64 cmpPtr,
                 .int .w64 (BitVec.ofNat 64 (leftRun.orig.length + curL.orig.length)),
                 .int .w64 (BitVec.ofNat 64 (rest.length + 1)),
                 .int .w64 (BitVec.ofNat 64 power),
                 .int .w64 ((ptr + BitVec.ofNat 64 (8 * (driftStackRunsCur rest).length)) +
                   BitVec.ofNat 64 (8 * (leftRun.orig.length + curL.orig.length))),
                 .int .w64 (BitVec.ofNat 64 (rest.length + 1))] := by
            intro leftSorted rightSorted hLSt hRSt
            let mergedRun : DriftStackRun (BitVec 64) :=
              { orig := leftRun.orig ++ curL.orig,
                cur := stableMerge BitVec.toNat leftSorted rightSorted,
                sorted := true }
            have hMergedValid : DriftStackRunValid BitVec.toNat eager scLen mergedRun :=
              ⟨by simp [mergedRun]; omega, fun _ => StableSortedByKey.of_stableMerge hLSt hRSt,
               fun h => Bool.noConfusion h⟩
            have hOrigM : driftStackRunsOrig rest ++ mergedRun.orig = xs0.take scanPos := by
              simpa [mergedRun, driftStackRunsOrig_append_singleton, List.append_assoc] using hOrigL
            have hMergeEndBack :
                (ptr + BitVec.ofNat 64 (8 * (driftStackRunsCur rest).length)) +
                  BitVec.ofNat 64 (8 * (leftRun.orig.length + curL.orig.length - 1)) =
                (ptr - 8#64) + BitVec.ofNat 64 (8 * scanPos) := by
              have h := bv64_mergeEnd_eq ptr (scanPos := scanPos)
                (tot := leftRun.orig.length + curL.orig.length) (by omega) (by omega) (by omega)
              have hOff : scanPos - (leftRun.orig.length + curL.orig.length) =
                  (driftStackRunsCur rest).length := by omega
              rw [hOff] at h; exact h.symm
            have hEndBack :
                (ptr + BitVec.ofNat 64 (8 * (driftStackRunsCur rest).length)) +
                  BitVec.ofNat 64 (8 * (leftRun.orig.length + curL.orig.length)) =
                ptr + BitVec.ofNat 64 (8 * scanPos) := by
              have h := bv64_endPtr_eq ptr (scanPos := scanPos)
                (tot := leftRun.orig.length + curL.orig.length) (by omega) (by omega)
              have hOff : scanPos - (leftRun.orig.length + curL.orig.length) =
                  (driftStackRunsCur rest).length := by omega
              rw [hOff] at h; exact h.symm
            rw [hMergeEndBack, hEndBack]
            prog_enter
            prog_pure_n 6
            have hMkTrue := driftRunWord_make_true (rLen := leftRun.orig.length + curL.orig.length) (by omega)
            rw [hMkTrue]
            have hLe1 : (BitVec.ofNat 64 (rest.length + 1)).ule 1#64 = decide (rest.length = 0) := by
              by_cases h : rest.length = 0 <;>
                simp [BitVec.ule, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : rest.length + 1 < 2 ^ 64), h] <;> omega
            rw [hLe1]
            by_cases hRest0 : rest.length = 0
            · have hRestNil : rest = [] := List.eq_nil_of_length_eq_zero hRest0
              simp only [hRest0, decide_true]
              dsimp only [wpOps]
              refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
                (cond := true) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
              simp only [↓reduceIte, envGetList, envGet, List.map, List.getD,
                List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
              -- B37 → B38
              prog_enter; prog_steps_block
              have hEx := hExit38 [] mergedRun (by subst hRestNil; exact hRestInv)
                hMergedValid (fun _ hi => by simp at hi) (by subst hRestNil; exact hOrigM)
              simp only [mergedRun, List.length_append, List.length_nil, Nat.zero_add] at hEx
              refine Entails.trans ?_ hEx
              subst hRestNil
              dsimp only [driftSortU64FixedSlots, driftSortU64SpillSlots, mergedRun]
              sep_perm
            · simp only [hRest0, decide_false]
              dsimp only [wpOps]
              refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
                (cond := false) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
              simp only [Bool.false_eq_true, ↓reduceIte, envGetList, envGet, List.map, List.getD,
                List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
              refine Entails.trans ?_ (ih rest.length _ (by omega))
              dsimp only [LoopPre]
              refine Entails.trans ?_ (sepExists_intro _ rest)
              refine Entails.trans ?_ (sepExists_intro _ mergedRun)
              refine pure_sepConj_intro_left ⟨rfl, by omega, hRestInv, hMergedValid, hOrigM, ?_⟩ ?_
              · simp [mergedRun]
              · dsimp only [driftSortU64FixedSlots, driftSortU64SpillSlots, mergedRun]
                sep_perm
          -- Shared B22 continuation (leftSorted is sorted, right = curL.cur is already sorted)
          have hBlk22 : ∀ (leftSorted : List (BitVec 64)),
              StableSortedByKey BitVec.toNat leftRun.orig leftSorted →
              curL.sorted = true →
              (ptsTo ptr .full (u64ListBytes
                  (driftStackRunsCur rest ++ leftSorted ++ curL.cur ++ xs0.drop scanPos)) ∗
               ptsToUninit scratchPtr (8 * scLen) ∗
               driftSortU64FixedSlots ab ptr scratchPtr cmpPtr scale xs0.length scLen minGood eager ∗
               driftSortU64SpillSlots ab ((ptr - 8#64) + BitVec.ofNat 64 (8 * scanPos))
                 nextRunWord (BitVec.ofNat 64 scanPos) (BitVec.ofNat 64 power) ∗
               ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
               ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem) ∗ F) ⊢
              wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
                driftSortU64_l2 ab post tailPost onExit 22
                [.int .w64 (BitVec.ofNat 64 scLen),
                 .int .w64 (ab 0 + 720#64),
                 .int .w64 (ptr + BitVec.ofNat 64 (8 * (driftStackRunsCur rest).length)),
                 .int .w64 cmpPtr,
                 .int .w64 (BitVec.ofNat 64 (leftRun.orig.length + curL.orig.length)),
                 .int .w64 (BitVec.ofNat 64 (rest.length + 1)),
                 .int .w64 (ptr + BitVec.ofNat 64 (8 * scanPos)),
                 .int .w64 (BitVec.ofNat 64 (rest.length + 1)),
                 .int .w64 (BitVec.ofNat 64 leftRun.orig.length),
                 .int .w64 (BitVec.ofNat 64 curL.orig.length)] := by
            intro leftSorted hLSt hRS
            have hLLenEq := StableSortedByKey.length_eq hLSt
            have hRSt := hCurLValid.2.1 hRS
            dsimp only [driftSortU64FixedSlots, driftSortU64SpillSlots]
            prog_enter
            prog_pure_n 1; prog_load; prog_pure_n 2
            have hRNe0 : (BitVec.ofNat 64 curL.orig.length != 0#64) = true := by
              rw [bne_iff_ne]; intro h
              have h1 := congrArg BitVec.toNat h
              simp only [BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : curL.orig.length < 2 ^ 64)] at h1
              omega
            rw [hRNe0]
            dsimp only [wpOps]
            refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
              (cond := true) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
            simp only [↓reduceIte, envGetList, envGet, List.map, List.getD,
              List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
            have hMergeEnd :
                (ptr - 8#64) + BitVec.ofNat 64 (8 * scanPos) =
                (ptr + BitVec.ofNat 64 (8 * (driftStackRunsCur rest).length)) +
                  BitVec.ofNat 64 (8 * (leftRun.orig.length + curL.orig.length - 1)) := by
              have h := bv64_mergeEnd_eq ptr (scanPos := scanPos)
                (tot := leftRun.orig.length + curL.orig.length) (by omega) (by omega) (by omega)
              have hOff : scanPos - (leftRun.orig.length + curL.orig.length) =
                  (driftStackRunsCur rest).length := by omega
              rw [hOff] at h; exact h
            have hEndEq :
                ptr + BitVec.ofNat 64 (8 * scanPos) =
                (ptr + BitVec.ofNat 64 (8 * (driftStackRunsCur rest).length)) +
                  BitVec.ofNat 64 (8 * (leftRun.orig.length + curL.orig.length)) := by
              have h := bv64_endPtr_eq ptr (scanPos := scanPos)
                (tot := leftRun.orig.length + curL.orig.length) (by omega) (by omega)
              have hOff : scanPos - (leftRun.orig.length + curL.orig.length) =
                  (driftStackRunsCur rest).length := by omega
              rw [hOff] at h; exact h
            rw [hMergeEnd, hEndEq]
            have hSub := driftSortU64_blk28_wp hExt
              (pref := driftStackRunsCur rest) (leftSorted := leftSorted)
              (rightSorted := curL.cur) (suff := xs0.drop scanPos)
              (top' := rest.length + 1) (scLen := scLen) (power := power)
              (F := ptsToU64 (ab 0 + 16#64) .full scale ∗
                ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 xs0.length) ∗
                ptsToU64 (ab 0 + 32#64) .full (ptr - 8#64) ∗
                ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 minGood) ∗
                ptsToU64 (ab 0 + 80#64) .full ptr ∗
                ptsToU32 (ab 0 + 12#64) .full (if eager then 1#32 else 0#32) ∗
                ptsToU64 (ab 0 + 56#64) .full nextRunWord ∗
                ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 scanPos) ∗
                ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
                ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem) ∗ F)
              (by omega) (by omega) hLSt.2.1 hRSt.2.1
              (by simp [List.length_drop]; omega) (by omega) hScBound
              (by rw [hLLenEq, hCurLenEq]; exact hCont17 leftSorted curL.cur hLSt hRSt)
            rw [hLLenEq, hCurLenEq] at hSub
            refine Entails.trans ?_ hSub
            sep_perm
          -- Enter B20
          dsimp only [driftSortU64FixedSlots, driftSortU64SpillSlots]
          prog_enter
          prog_pure_n 1; prog_load
          prog_pure_n 2; prog_load
          prog_pure_n 8
          have hLeftOffEq : BitVec.ofNat 64 scanPos -
              BitVec.ofNat 64 (leftRun.orig.length + curL.orig.length) =
              BitVec.ofNat 64 (driftStackRunsCur rest).length := by
            rw [bv64_sub_ofNat_eq (by omega) (by omega)]
            congr 1; omega
          have hShlOff := bv64_shl3_eq (driftStackRunsCur rest).length (by omega)
          rw [hLeftOffEq, hShlOff, driftRunWord_and1_eq_zero]
          have hCurEqWs : driftStackRunsCur stL ++ curL.cur ++ xs0.drop scanPos =
              driftStackRunsCur rest ++ leftRun.cur ++ curL.cur ++ xs0.drop scanPos := by
            rw [hStEq']; simp [driftStackRunsCur_append_singleton, List.append_assoc]
          cases hLS : leftRun.sorted with
          | true =>
            have hLSt := hLeftValid.2.1 hLS
            simp only [Bool.not_true]
            dsimp only [wpOps]
            refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
              (cond := false) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
            simp only [Bool.false_eq_true, ↓reduceIte, envGetList, envGet, List.map, List.getD,
              List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
            -- Enter B21
            prog_enter
            prog_pure_n 4
            rw [driftRunWord_and1_eq_zero]
            cases hRS : curL.sorted with
            | true =>
              simp only [Bool.not_true]
              dsimp only [wpOps]
              refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
                (cond := false) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
              simp only [Bool.false_eq_true, ↓reduceIte, envGetList, envGet, List.map, List.getD,
                List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
              refine Entails.trans ?_ (hBlk22 leftRun.cur hLSt hRS)
              rw [hCurEqWs]
              dsimp only [driftSortU64FixedSlots, driftSortU64SpillSlots]
              sep_perm
            | false =>
              have ⟨hEagerF, hRCurOrig, hRSc⟩ := hCurLValid.2.2 hRS
              simp only [Bool.not_false]
              dsimp only [wpOps]
              refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
                (cond := true) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
              simp only [↓reduceIte, envGetList, envGet, List.map, List.getD,
                List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
              have hMergeEnd :
                  (ptr - 8#64) + BitVec.ofNat 64 (8 * scanPos) =
                  (ptr + BitVec.ofNat 64 (8 * (driftStackRunsCur rest).length)) +
                    BitVec.ofNat 64 (8 * (leftRun.orig.length + curL.orig.length - 1)) := by
                have h := bv64_mergeEnd_eq ptr (scanPos := scanPos)
                  (tot := leftRun.orig.length + curL.orig.length) (by omega) (by omega) (by omega)
                have hOff : scanPos - (leftRun.orig.length + curL.orig.length) =
                    (driftStackRunsCur rest).length := by omega
                rw [hOff] at h; exact h
              have hEndEq :
                  ptr + BitVec.ofNat 64 (8 * scanPos) =
                  (ptr + BitVec.ofNat 64 (8 * (driftStackRunsCur rest).length)) +
                    BitVec.ofNat 64 (8 * (leftRun.orig.length + curL.orig.length)) := by
                have h := bv64_endPtr_eq ptr (scanPos := scanPos)
                  (tot := leftRun.orig.length + curL.orig.length) (by omega) (by omega)
                have hOff : scanPos - (leftRun.orig.length + curL.orig.length) =
                    (driftStackRunsCur rest).length := by omega
                rw [hOff] at h; exact h
              rw [hMergeEnd, hEndEq]
              have hSub := driftSortU64_blk27_wp hExt hEagerF
                (pref := driftStackRunsCur rest) (leftSorted := leftRun.cur)
                (rightOrig := curL.orig) (suff := xs0.drop scanPos)
                (top' := rest.length + 1) (scLen := scLen) (power := power)
                (F := ptsToU64 (ab 0 + 16#64) .full scale ∗
                  ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 xs0.length) ∗
                  ptsToU64 (ab 0 + 32#64) .full (ptr - 8#64) ∗
                  ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 minGood) ∗
                  ptsToU64 (ab 0 + 80#64) .full ptr ∗
                  ptsToU32 (ab 0 + 12#64) .full (if eager then 1#32 else 0#32) ∗
                  ptsToU64 (ab 0 + 56#64) .full nextRunWord ∗
                  ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 scanPos) ∗
                  ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
                  ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem) ∗ F)
                (by omega) (by omega) (by omega) hLenBound hRSc (by omega) hScBound
                hLSt.2.1 (by simp [List.length_drop]; omega) (by omega)
                (fun rightSorted hRSt => by
                  rw [hLeftLenEq]; exact hCont17 leftRun.cur rightSorted hLSt hRSt)
              rw [hLeftLenEq] at hSub
              refine Entails.trans ?_ hSub
              rw [hCurEqWs, hRCurOrig]
              sep_perm
          | false =>
            have ⟨hEagerF, hLCurOrig, hLSc⟩ := hLeftValid.2.2 hLS
            simp only [Bool.not_false]
            dsimp only [wpOps]
            refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
              (cond := true) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
            simp only [↓reduceIte, envGetList, envGet, List.map, List.getD,
              List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
            -- Enter B26: quicksort leftRun.orig
            prog_enter
            prog_pure_n 3; prog_load
            prog_pure_n 1; prog_load
            prog_pure_n 18
            have hSplit4 := u64Array_split4 ptr (driftStackRunsCur rest) leftRun.orig curL.cur
              (xs0.drop scanPos) (by simp [List.length_drop]; omega)
            rw [hCurEqWs, hLCurOrig, hSplit4]
            have hLimLe := driftsortQsortMaxLimit_mono (a := leftRun.orig.length) (b := xs0.length)
              (by omega) (by omega)
            have hQs := hExt.hQsortLazy hEagerF leftRun.orig scLen
              (driftsortQsortMaxLimit leftRun.orig.length) (by omega) hLimLe
            prog_ext_call! hQs => _
            · exact hExt.hP1
            · dsimp only [ABI.V2.CallSpec.a64, List.map, ABI.V2.CallSpec.listGetD, ABI.V2.AbiVal.as64,
                ancPivotU64Res]
              have hLimLt : driftsortQsortMaxLimit leftRun.orig.length < 2 ^ 32 := by
                rw [driftsortQsortLimit_eq_two_mul_log2 hLeftPos (by omega)]
                have hLog : Nat.log2 leftRun.orig.length < 64 := (Nat.log2_lt (by omega)).mpr (by omega)
                omega
              refine ⟨rfl, rfl, ?_, hLimLt, by omega, by omega, by omega⟩
              exact bv32_qsort_limit_eq leftRun.orig.length
            · dsimp only [ABI.V2.CallSpec.a64, List.map, ABI.V2.CallSpec.listGetD, ABI.V2.AbiVal.as64,
                ancPivotU64Res]
              refine Entails.trans (by sep_perm) ?_
              rw [sepExists_sepConj_left]
              refine sepExists_elim fun leftSorted => ?_
              refine Entails.trans (by rw [sepConj_assoc]; exact Entails.refl _) ?_
              refine pure_sepConj_elim_left fun hLSt => ?_
              have hLLenEq : leftSorted.length = leftRun.orig.length := StableSortedByKey.length_eq hLSt
              prog_pure_n 1; prog_load; prog_pure_n 4
              rw [driftRunWord_and1_ne_zero]
              have hSplit4' := u64Array_split4 ptr (driftStackRunsCur rest) leftSorted curL.cur
                (xs0.drop scanPos) (by rw [hLLenEq]; simp [List.length_drop]; omega)
              rw [hLLenEq] at hSplit4'
              cases hRS : curL.sorted with
              | true =>
                dsimp only [wpOps]
                refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
                  (cond := true) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
                simp only [↓reduceIte, envGetList, envGet, List.map, List.getD,
                  List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
                refine Entails.trans ?_ (hBlk22 leftSorted hLSt hRS)
                rw [hSplit4']
                dsimp only [driftSortU64FixedSlots, driftSortU64SpillSlots]
                refine Entails.trans (by sep_perm : _ ⊢ ⌜True⌝ ∗ _) (pure_sepConj_elim_left fun _ => by sep_perm)
              | false =>
                have ⟨_, hRCurOrig, hRSc⟩ := hCurLValid.2.2 hRS
                dsimp only [wpOps]
                refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
                  (cond := false) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
                simp only [Bool.false_eq_true, ↓reduceIte, envGetList, envGet, List.map, List.getD,
                  List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
                have hMergeEnd :
                    (ptr - 8#64) + BitVec.ofNat 64 (8 * scanPos) =
                    (ptr + BitVec.ofNat 64 (8 * (driftStackRunsCur rest).length)) +
                      BitVec.ofNat 64 (8 * (leftRun.orig.length + curL.orig.length - 1)) := by
                  have h := bv64_mergeEnd_eq ptr (scanPos := scanPos)
                    (tot := leftRun.orig.length + curL.orig.length) (by omega) (by omega) (by omega)
                  have hOff : scanPos - (leftRun.orig.length + curL.orig.length) =
                      (driftStackRunsCur rest).length := by omega
                  rw [hOff] at h; exact h
                have hEndEq :
                    ptr + BitVec.ofNat 64 (8 * scanPos) =
                    (ptr + BitVec.ofNat 64 (8 * (driftStackRunsCur rest).length)) +
                      BitVec.ofNat 64 (8 * (leftRun.orig.length + curL.orig.length)) := by
                  have h := bv64_endPtr_eq ptr (scanPos := scanPos)
                    (tot := leftRun.orig.length + curL.orig.length) (by omega) (by omega)
                  have hOff : scanPos - (leftRun.orig.length + curL.orig.length) =
                      (driftStackRunsCur rest).length := by omega
                  rw [hOff] at h; exact h
                rw [hMergeEnd, hEndEq]
                have hSub := driftSortU64_blk27_wp hExt hEagerF
                  (pref := driftStackRunsCur rest) (leftSorted := leftSorted)
                  (rightOrig := curL.orig) (suff := xs0.drop scanPos)
                  (top' := rest.length + 1) (scLen := scLen) (power := power)
                  (F := ptsToU64 (ab 0 + 16#64) .full scale ∗
                    ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 xs0.length) ∗
                    ptsToU64 (ab 0 + 32#64) .full (ptr - 8#64) ∗
                    ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 minGood) ∗
                    ptsToU64 (ab 0 + 80#64) .full ptr ∗
                    ptsToU32 (ab 0 + 12#64) .full (if eager then 1#32 else 0#32) ∗
                    ptsToU64 (ab 0 + 56#64) .full nextRunWord ∗
                    ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 scanPos) ∗
                    ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
                    ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem) ∗ F)
                  (by omega) (by omega) (by omega) hLenBound hRSc (by omega) hScBound
                  hLSt.2.1 (by simp [List.length_drop]; omega) (by omega)
                  (fun rightSorted hRSt => by
                    rw [hLLenEq]; exact hCont17 leftSorted rightSorted hLSt hRSt)
                rw [hLLenEq] at hSub
                refine Entails.trans ?_ hSub
                rw [hRCurOrig] at hSplit4' ⊢
                rw [hSplit4']
                refine Entails.trans (by sep_perm : _ ⊢ ⌜True⌝ ∗ _) (pure_sepConj_elim_left fun _ => by sep_perm))
  refine Entails.trans ?_ (hLoop st.length _)
  dsimp only [LoopPre]
  refine Entails.trans ?_ (sepExists_intro _ st)
  refine Entails.trans ?_ (sepExists_intro _ curRun)
  refine pure_sepConj_intro_left ⟨rfl, hStPos, hStInv, hCurValid, hOrigEq, rfl⟩ ?_
  dsimp only [driftSortU64FixedSlots, driftSortU64SpillSlots]
  sep_perm

end

end VerifiedLibraries.RustStd.Sort
