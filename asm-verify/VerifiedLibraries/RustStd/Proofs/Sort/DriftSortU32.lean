/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortDefs
public import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortScalarAtoms
public import VerifiedLibraries.RustStd.Proofs.Sort.SqrtApprox
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortV5Helpers
import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortV5Helpers
import VerifiedLibraries.RustStd.Proofs.Sort.DriftSortU32Merge
import VerifiedLibraries.RustStd.Generated.Sort.DriftSortU32Decomp

/-!
# `core::slice::sort::stable::drift::sort::<u32 / char>` Proof (`DriftSortU32`)

Verifies `driftSortU32CanonAtom` (299 instructions, 720-byte local stack frame + 96-byte saved
registers = `816` bytes) on ProofLib V5 Tier 0 (`MidProg`) against `driftSortU32Spec` for BOTH
`eager = true` (requiring only `driftQuicksortSmallU32Spec`, `sqrtApproxSpec`, and
`ipnsortMemcpySpec`) and `eager = false` (additionally requiring `driftQuicksortU32Spec`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V5
open VerifiedLibraries.RustStd
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Pure.Driftsort
open VerifiedLibraries.RustStd.Generated.Sort.DriftSortU32Decomp

/-! ## 1. Pure Run-Scan & Reversal Helpers -/

private theorem sortedByKey_of_adj {α : Type} {key : α → Nat} {xs : List α}
    (h : ∀ i (hi : i + 1 < xs.length), key (xs[i]'(by omega)) ≤ key (xs[i + 1]'hi)) :
    SortedByKey key xs := by
  rw [SortedByKey.iff_getElem]
  intro i j hi hj hij
  have hDiff : ∀ d (hd : i + d < xs.length), key (xs[i]'hi) ≤ key (xs[i + d]'hd) := by
    intro d
    induction d with
    | zero => intro _; exact Nat.le_refl _
    | succ d ih =>
      intro hlt
      exact Nat.le_trans (ih (by omega)) (h (i + d) (by omega))
  simpa only [Nat.add_sub_cancel' (Nat.le_of_lt hij)] using hDiff (j - i) (by omega)

private theorem strictlyDesc_of_adj {α : Type} {key : α → Nat} {xs : List α}
    (h : ∀ i (hi : i + 1 < xs.length), key (xs[i + 1]'hi) < key (xs[i]'(by omega))) :
    StrictlyDescendingByKey key xs := by
  rw [StrictlyDescendingByKey.iff_getElem]
  intro i j hi hj hij
  have hDiff : ∀ d, 1 ≤ d → ∀ (hd : i + d < xs.length), key (xs[i + d]'hd) < key (xs[i]'hi) := by
    intro d
    induction d with
    | zero => intro h0; omega
    | succ d ih =>
      intro _ hlt
      cases d with
      | zero => exact h i (by omega)
      | succ d' =>
        exact Nat.lt_trans (h (i + d' + 1) (by omega)) (ih (by omega) (by omega))
  simpa only [Nat.add_sub_cancel' (Nat.le_of_lt hij)] using hDiff (j - i) (by omega) (by omega)

private theorem list_eq_reverse_of_swapped {α : Type} {orig cur : List α}
    (hLen : cur.length = orig.length)
    (hLow : ∀ j (hj : j < orig.length / 2), cur[j]'(by omega) = orig[orig.length - 1 - j]'(by omega))
    (hHigh : ∀ j (hj : orig.length - orig.length / 2 ≤ j) (hjl : j < orig.length),
      cur[j]'(by omega) = orig[orig.length - 1 - j]'(by omega))
    (hMid : ∀ j (h1 : orig.length / 2 ≤ j) (h2 : j < orig.length - orig.length / 2),
      cur[j]'(by omega) = orig[j]'(by omega)) :
    cur = orig.reverse := by
  apply List.ext_getElem (by simp [hLen])
  intro j hj1 hj2
  rw [List.getElem_reverse]
  by_cases h1 : j < orig.length / 2
  · exact hLow j h1
  · by_cases h2 : orig.length - orig.length / 2 ≤ j
    · exact hHigh j h2 (by omega)
    · exact (hMid j (by omega) (by omega)).trans (by congr 1; omega)

/-! ## 2. Short-Run Fallback (`B6 -> (B7 | B13) -> B14`) -/

private theorem driftSortU32_b6_short_run
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {eager : Bool} {len0 mcs qsortStack : Nat}
    (hExt : DriftSortU32ExtHyps P ext eager len0 mcs qsortStack)
    (ptr scratchPtr cmpPtr scale s48 s56 s72 s96 curRunWord : BitVec 64)
    (scLen minGood scanPos topVal : Nat)
    (xs0 ws : List (BitVec 32))
    (hXs0Len : xs0.length = len0)
    (hWsLen : ws.length = len0)
    (hScanLt : scanPos < len0)
    (hWsDrop : ws.drop scanPos = xs0.drop scanPos)
    (hLen0 : len0 < 2 ^ 30)
    (hMinGood1 : 1 ≤ minGood) (hMinGoodLe : minGood ≤ scLen)
    (hScLo : max (len0 - len0 / 2) 48 ≤ scLen)
    (hScHi : 4 * scLen ≤ 2 ^ 63)
    (F : SepProp)
    (hCont : ∀ (nextRun : DriftStackRun (BitVec 32)) (ws' : List (BitVec 32)),
      DriftStackRunValid BitVec.toNat eager scLen nextRun →
      1 ≤ nextRun.orig.length →
      scanPos + nextRun.orig.length ≤ len0 →
      nextRun.orig = (xs0.drop scanPos).take nextRun.orig.length →
      ws'.length = len0 →
      ws'.take scanPos = ws.take scanPos →
      (ws'.drop scanPos).take nextRun.orig.length = nextRun.cur →
      ws'.drop (scanPos + nextRun.orig.length) = xs0.drop (scanPos + nextRun.orig.length) →
      (driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
       driftSortU32SpillSlots ab s48 s56 s72 s96 ∗
       ptsTo ptr .full (u32ListBytes ws') ∗
       ptsToUninit scratchPtr (4 * scLen) ∗
       F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
          ext cfg driftSortU32_l2 ab post tailPost (fun o _ => onExit o) 14
          [.int .w64 (BitVec.ofNat 64 scLen),
           .int .w64 (ab 0 + 720#64),
           .int .w64 (BitVec.ofNat 64 len0),
           .int .w64 cmpPtr,
           .int .w64 (BitVec.ofNat 64 scanPos),
           .int .w64 curRunWord,
           .int .w64 (BitVec.ofNat 64 topVal),
           .int .w64 (driftRunWord nextRun.orig.length nextRun.sorted)]) :
    (driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
     driftSortU32SpillSlots ab s48 s56 s72 s96 ∗
     ptsTo ptr .full (u32ListBytes ws) ∗
     ptsToUninit scratchPtr (4 * scLen) ∗
     F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
        ext cfg driftSortU32_l2 ab post tailPost (fun o _ => onExit o) 6
        [.int .w64 (ptr + BitVec.ofNat 64 (4 * scanPos)),
         .int .w64 (BitVec.ofNat 64 scLen),
         .int .w64 (ab 0 + 720#64),
         .int .w64 (BitVec.ofNat 64 len0),
         .int .w64 cmpPtr,
         .int .w64 (BitVec.ofNat 64 scanPos),
         .int .w64 curRunWord,
         .int .w64 (BitVec.ofNat 64 topVal),
         .int .w64 (BitVec.ofNat 64 (len0 - scanPos))] := by
  let rem := len0 - scanPos
  prog_enter
  unfold driftSortU32FixedSlots
  prog_pure_n 1; prog_load; prog_pure_n 5
  cases eager with
  | true =>
    -- `eager = true`: branch to B7, call `driftQuicksortSmallU32Spec` on `min rem 32` elements
    have hEagCmp : (BitVec.zeroExtend 64 (1#32) &&& 1#64 == 0#64) = false := by decide
    simp only [↓reduceIte, hEagCmp]
    dsimp only [wpOps]
    refine wpTerm_condBr_false_arm64 rfl ?_
    dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    prog_enter; prog_pure_n 10; prog_load; prog_pure_n 3; prog_load; prog_pure_n 1; prog_load; prog_pure_n 9
    let k := min rem 32
    have hkSel : (if (BitVec.ofNat 64 (len0 - scanPos)).ult 32#64 = true
        then BitVec.ofNat 64 (len0 - scanPos) else 32#64) =
        BitVec.ofNat 64 k := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len0 - scanPos < 2 ^ 64)]
      by_cases h : len0 - scanPos < 32
      · simp [h, k, rem, Nat.min_eq_left (by omega : len0 - scanPos ≤ 32)]
      · simp [h, k, rem, Nat.min_eq_right (by omega : 32 ≤ len0 - scanPos)]
    let origSeg := (xs0.drop scanPos).take k
    have hOrigSegLen : origSeg.length = k := by simp [origSeg, hXs0Len, k, rem]
    have hWsSeg : (ws.drop scanPos).take k = origSeg := by simp [origSeg, hWsDrop]
    have hWsSplit := u32List_split3_seg ptr ws scanPos k (by omega) (by omega)
    rw [hWsSeg] at hWsSplit
    have hSc48 : 48 ≤ scLen := Nat.le_trans (Nat.le_max_right _ _) hScLo
    have hCallSpec := hExt.hQsortSmall origSeg scLen (by omega) (by intro _; omega) hScHi
    refine wpProgOps_call_ext_gpr0 hExt.hNone1 hCallSpec
      (xs := [ptr + BitVec.ofNat 64 (4 * scanPos), BitVec.ofNat 64 k,
              scratchPtr, BitVec.ofNat 64 scLen, 0#64, 0#64, cmpPtr])
      (F := ptsTo ptr .full (u32ListBytes (ws.take scanPos)) ∗
            ptsTo (ptr + BitVec.ofNat 64 (4 * (scanPos + k))) .full (u32ListBytes (ws.drop (scanPos + k))) ∗
            ptsToU32 (ab 0 + 12#64) .full 1#32 ∗
            ptsToU64 (ab 0 + 16#64) .full scale ∗
            ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 len0) ∗
            ptsToU64 (ab 0 + 32#64) .full (ptr - 4#64) ∗
            ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 minGood) ∗
            ptsToU64 (ab 0 + 64#64) .full cmpPtr ∗
            ptsToU64 (ab 0 + 80#64) .full ptr ∗
            ptsToU64 (ab 0 + 88#64) .full scratchPtr ∗
            ptsToU64 (ab 0 + 104#64) .full (BitVec.ofNat 64 scLen) ∗
            driftSortU32SpillSlots ab s48 s56 s72 s96 ∗ F)
      (by simp [envGetList, envGet, hkSel]) rfl ?_ ?_
    · simp only [driftQuicksortSmallU32Spec, CallSpec.fn7_void, CallSpec.a64, AbiVal.as64, List.map]
      have hPure : BitVec.ofNat 64 k = BitVec.ofNat 64 origSeg.length ∧
          origSeg.length ≤ 32 ∧ True ∧
          (2 ≤ origSeg.length → origSeg.length + 16 ≤ scLen) ∧ 4 * scLen ≤ 2 ^ 63 :=
        ⟨by rw [hOrigSegLen], by omega, trivial, fun _ => by omega, hScHi⟩
      rw [hWsSplit]
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo (ptr + BitVec.ofNat 64 (4 * scanPos)) .full (u32ListBytes origSeg) ∗
         ptsToUninit scratchPtr (4 * scLen)) ∗ _) ?_
      exact sepConj_mono (pure_sepConj_intro_left hPure (Entails.refl _)) (by sep_perm)
    · simp only [driftQuicksortSmallU32Spec, CallSpec.fn7_void, CallSpec.a64, AbiVal.as64, List.map]
      refine Entails.trans (by rw [sepExists_sepConj_left]; exact Entails.rfl) (sepExists_elim fun ys => ?_)
      refine Entails.trans (by sep_perm : _ ⊢ ⌜StableSortedByKey BitVec.toNat origSeg ys⌝ ∗ _) ?_
      refine pure_sep_elim fun hYsStable => ?_
      prog_pure_n 2; prog_load; prog_pure_n 4; prog_load
      dsimp only [wpOps]
      refine wpTerm_br_arm64 ?_
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      have hYsLen : ys.length = k := by rw [hYsStable.length_eq, hOrigSegLen]
      let nextRun : DriftStackRun (BitVec 32) := { orig := origSeg, cur := ys, sorted := true }
      let ws' := ws.take scanPos ++ ys ++ ws.drop (scanPos + k)
      have hWs'Len : ws'.length = len0 := by simp [ws', hWsLen, hYsLen]; omega
      have hWs'Take : ws'.take scanPos = ws.take scanPos := by
        simp only [ws', List.append_assoc]
        rw [List.take_left' (by rw [List.length_take]; omega)]
      have hWs'Mid : (ws'.drop scanPos).take k = ys := by
        simp only [ws', List.append_assoc]
        rw [List.drop_left' (by rw [List.length_take]; omega), List.take_left' hYsLen]
      have hWs'Drop : ws'.drop (scanPos + k) = xs0.drop (scanPos + k) := by
        simp only [ws']
        rw [List.drop_left' (by rw [List.length_append, List.length_take, hWsLen, hYsLen]; omega)]
        have h1 := congrArg (List.drop k) hWsDrop
        simpa only [List.drop_drop] using h1
      have hWs'Join := u32List_splice_mem ptr ws ys scanPos k (by omega) (by omega) hYsLen
      have hWordTrue : (1#64 ||| (BitVec.ofNat 64 k <<< 1)) =
          driftRunWord nextRun.orig.length nextRun.sorted := by
        simpa [nextRun, hOrigSegLen] using driftRunWord_make_true (rLen := k) (by omega)
      rw [hkSel, hWordTrue]
      have hValid : DriftStackRunValid BitVec.toNat true scLen nextRun :=
        ⟨by simp [nextRun, hOrigSegLen, k, rem]; omega,
         fun _ => hYsStable, fun h => Bool.noConfusion h⟩
      refine Entails.trans ?_ (hCont nextRun ws' hValid (by simp [nextRun, hOrigSegLen, k, rem]; omega)
        (by simp [nextRun, hOrigSegLen, k, rem]; omega) (by simp [nextRun, origSeg, hOrigSegLen])
        hWs'Len hWs'Take (by simpa [nextRun, hOrigSegLen] using hWs'Mid)
        (by simpa [nextRun, hOrigSegLen] using hWs'Drop))
      unfold driftSortU32FixedSlots
      rw [← hWs'Join]; sep_perm
  | false =>
    -- `eager = false`: branch to B13, take `min rem minGood` unsorted run without touching `ws`
    have hEagCmp : (BitVec.zeroExtend 64 (0#32) &&& 1#64 == 0#64) = true := by decide
    simp only [Bool.false_eq_true, ↓reduceIte, hEagCmp]
    dsimp only [wpOps]
    refine wpTerm_condBr_true_arm64 rfl ?_
    dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    prog_enter; prog_pure_n 1; prog_load; prog_pure_n 4
    dsimp only [wpOps]
    refine wpTerm_br_arm64 ?_
    dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    let k := min rem minGood
    have hkSel : (if (BitVec.ofNat 64 (len0 - scanPos)).ult (BitVec.ofNat 64 minGood) = true
        then BitVec.ofNat 64 (len0 - scanPos) else BitVec.ofNat 64 minGood) = BitVec.ofNat 64 k := by
      simp only [BitVec.ult, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : len0 - scanPos < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : minGood < 2 ^ 64)]
      by_cases h : len0 - scanPos < minGood
      · simp [h, k, rem, Nat.min_eq_left (by omega : len0 - scanPos ≤ minGood)]
      · simp [h, k, rem, Nat.min_eq_right (by omega : minGood ≤ len0 - scanPos)]
    let origSeg := (xs0.drop scanPos).take k
    have hOrigSegLen : origSeg.length = k := by simp [origSeg, hXs0Len, k, rem]
    let nextRun : DriftStackRun (BitVec 32) := { orig := origSeg, cur := origSeg, sorted := false }
    have hWordFalse : (BitVec.ofNat 64 k <<< 1) =
        driftRunWord nextRun.orig.length nextRun.sorted := by
      simpa [nextRun, hOrigSegLen] using driftRunWord_make_false (rLen := k) (by omega)
    rw [hkSel, hWordFalse]
    have hValid : DriftStackRunValid BitVec.toNat false scLen nextRun :=
      ⟨by simp [nextRun, hOrigSegLen, k, rem]; omega,
       fun h => Bool.noConfusion h,
       fun _ => ⟨rfl, rfl, by simp [nextRun, hOrigSegLen, k]; omega⟩⟩
    have hWsMid : (ws.drop scanPos).take k = origSeg := by simp [origSeg, hWsDrop]
    have hWsDrop' : ws.drop (scanPos + k) = xs0.drop (scanPos + k) := by
      have h1 := congrArg (List.drop k) hWsDrop
      simpa only [List.drop_drop] using h1
    refine Entails.trans ?_ (hCont nextRun ws hValid (by simp [nextRun, hOrigSegLen, k, rem]; omega)
      (by simp [nextRun, hOrigSegLen, k, rem]; omega) (by simp [nextRun, origSeg, hOrigSegLen])
      hWsLen rfl (by simpa [nextRun, hOrigSegLen] using hWsMid)
      (by simpa [nextRun, hOrigSegLen] using hWsDrop'))
    unfold driftSortU32FixedSlots; sep_perm

/-! ## 3. In-Place Reversal (`B60 -> B61 loop -> B62 -> B12 -> B14`) -/

private theorem driftSortU32_b60_reverse
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (ptr scratchPtr cmpPtr scale s48 s56 s72 s96 curRunWord : BitVec 64)
    (len0 scLen minGood scanPos topVal k : Nat) (eager : Bool)
    (xs0 ws : List (BitVec 32))
    (hXs0Len : xs0.length = len0)
    (hWsLen : ws.length = len0)
    (hLen0 : len0 < 2 ^ 30)
    (hk2 : 2 ≤ k) (hkFit : scanPos + k ≤ len0)
    (hWsDrop : ws.drop scanPos = xs0.drop scanPos)
    (hDesc : StrictlyDescendingByKey BitVec.toNat ((xs0.drop scanPos).take k))
    (F : SepProp)
    (hCont : ∀ (nextRun : DriftStackRun (BitVec 32)) (ws' : List (BitVec 32)),
      DriftStackRunValid BitVec.toNat eager scLen nextRun →
      1 ≤ nextRun.orig.length →
      scanPos + nextRun.orig.length ≤ len0 →
      nextRun.orig = (xs0.drop scanPos).take nextRun.orig.length →
      ws'.length = len0 →
      ws'.take scanPos = ws.take scanPos →
      (ws'.drop scanPos).take nextRun.orig.length = nextRun.cur →
      ws'.drop (scanPos + nextRun.orig.length) = xs0.drop (scanPos + nextRun.orig.length) →
      (driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
       driftSortU32SpillSlots ab s48 s56 s72 s96 ∗
       ptsTo ptr .full (u32ListBytes ws') ∗
       F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
          ext cfg driftSortU32_l2 ab post tailPost (fun o _ => onExit o) 14
          [.int .w64 (BitVec.ofNat 64 scLen),
           .int .w64 (ab 0 + 720#64),
           .int .w64 (BitVec.ofNat 64 len0),
           .int .w64 cmpPtr,
           .int .w64 (BitVec.ofNat 64 scanPos),
           .int .w64 curRunWord,
           .int .w64 (BitVec.ofNat 64 topVal),
           .int .w64 (driftRunWord nextRun.orig.length nextRun.sorted)]) :
    (driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
     driftSortU32SpillSlots ab s48 s56 s72 s96 ∗
     ptsTo ptr .full (u32ListBytes ws) ∗
     F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
        ext cfg driftSortU32_l2 ab post tailPost (fun o _ => onExit o) 60
        [.int .w64 (ptr + BitVec.ofNat 64 (4 * scanPos)),
         .int .w64 (BitVec.ofNat 64 scLen),
         .int .w64 (ab 0 + 720#64),
         .int .w64 (BitVec.ofNat 64 len0),
         .int .w64 cmpPtr,
         .int .w64 (BitVec.ofNat 64 scanPos),
         .int .w64 curRunWord,
         .int .w64 (BitVec.ofNat 64 topVal),
         .int .w64 (BitVec.ofNat 64 (k / 2)),
         .int .w64 (BitVec.ofNat 64 k)] := by
  let origSeg := (xs0.drop scanPos).take k
  have hOrigLen : origSeg.length = k := by simp [origSeg, hXs0Len]; omega
  -- Split `ws` into `[0..scanPos)`, `origSeg`, `[scanPos+k..len0)`
  have hWsSplit := u32List_split3_seg ptr ws scanPos k (by omega) (by omega)
  have hWsMid0 : (ws.drop scanPos).take k = origSeg := by simp [origSeg, hWsDrop]
  rw [hWsMid0] at hWsSplit
  let base := ptr + BitVec.ofNat 64 (4 * scanPos)
  have hRightInit : (ptr - 4#64) + ((BitVec.ofNat 64 k <<< 2) + (BitVec.ofNat 64 scanPos <<< 2)) =
      base + BitVec.ofNat 64 (4 * (k - 1)) := by
    rw [bv64_ofNat_shl2 (by omega), bv64_ofNat_shl2 (by omega), ← BitVec.ofNat_add]
    have h1 : 4 * k + 4 * scanPos = 4 * (scanPos + k) := by omega
    rw [h1, bv64_ptr_sub4_add ptr (by omega) (by omega)]
    simp only [base, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  prog_enter
  unfold driftSortU32FixedSlots
  prog_pure_n 3; prog_load; prog_pure_n 4
  dsimp only [wpOps]
  refine wpTerm_br_arm64 ?_
  dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  simp only [hRightInit]
  -- Now prove the B61 swap loop by induction on `remSwaps` (`1 ≤ remSwaps ≤ k / 2`)
  suffices hB61 : ∀ (remSwaps : Nat) (seg : List (BitVec 32)),
      1 ≤ remSwaps → remSwaps ≤ k / 2 →
      (hSL : seg.length = k) →
      (∀ j (hj : j < k / 2 - remSwaps),
        seg[j]'(by omega) = origSeg[k - 1 - j]'(by omega)) →
      (∀ j (h1 : k - (k / 2 - remSwaps) ≤ j) (h2 : j < k),
        seg[j]'(by omega) = origSeg[k - 1 - j]'(by omega)) →
      (∀ j (h1 : k / 2 - remSwaps ≤ j) (h2 : j < k - (k / 2 - remSwaps)),
        seg[j]'(by omega) = origSeg[j]'(by omega)) →
      (driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
       driftSortU32SpillSlots ab s48 s56 s72 s96 ∗
       ptsTo ptr .full (u32ListBytes (ws.take scanPos)) ∗
       ptsTo base .full (u32ListBytes seg) ∗
       ptsTo (ptr + BitVec.ofNat 64 (4 * (scanPos + k))) .full (u32ListBytes (ws.drop (scanPos + k))) ∗
       F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
          ext cfg driftSortU32_l2 ab post tailPost (fun o _ => onExit o) 61
          [.int .w64 (base + BitVec.ofNat 64 (4 * (k / 2 - remSwaps))),
           .int .w64 (BitVec.ofNat 64 scLen),
           .int .w64 (ab 0 + 720#64),
           .int .w64 (BitVec.ofNat 64 len0),
           .int .w64 cmpPtr,
           .int .w64 (BitVec.ofNat 64 scanPos),
           .int .w64 curRunWord,
           .int .w64 (BitVec.ofNat 64 topVal),
           .int .w64 (BitVec.ofNat 64 remSwaps),
           .int .w64 (base + BitVec.ofNat 64 (4 * (k - 1 - (k / 2 - remSwaps)))),
           .int .w64 (BitVec.ofNat 64 k)] by
    have hInit := hB61 (k / 2) origSeg (by omega) (Nat.le_refl _) hOrigLen
      (fun j hj => by omega) (fun j h1 h2 => by omega) (fun _ _ _ => rfl)
    simp only [Nat.sub_self, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero] at hInit
    refine Entails.trans ?_ hInit
    unfold driftSortU32FixedSlots
    rw [hWsSplit]; sep_perm
  intro remSwaps
  induction remSwaps with
  | zero => intro _ h1; omega
  | succ rem' ih =>
    intro seg _ hLe hSegLen hLow hHigh hMid
    let idx := k / 2 - (rem' + 1)
    let ridx := k - 1 - idx
    have hIdxLt : idx < ridx := by omega
    have hValL : seg[idx]'(by omega) = origSeg[idx]'(by omega) := hMid idx (by omega) (by omega)
    have hValR : seg[ridx]'(by omega) = origSeg[ridx]'(by omega) := hMid ridx (by omega) (by omega)
    prog_enter
    -- [0] load `seg[ridx]` from `rightPtr`
    refine Entails.trans (by sep_perm : _ ⊢ ptsTo base .full (u32ListBytes seg) ∗ _) ?_
    refine wpOps_load_u32List (i := ridx) (by simp [envGet, idx, ridx]) (by omega) ?_
    -- [1] load `seg[idx]` from `leftPtr`
    refine wpOps_load_u32List (i := idx) (by simp [envGet, idx]) (by omega) ?_
    rw [hValL, hValR]
    prog_pure_n 4
    -- [6] store `origSeg[ridx]` at `leftPtr` (`idx`)
    refine wpOps_store_u32List (i := idx) (v := origSeg[ridx]'(by omega))
      (by simp [envGet, idx]) (by rfl) (by omega) ?_
    prog_pure_n 2
    -- [9] store `origSeg[idx]` at `rightPtr` (`ridx`)
    refine wpOps_store_u32List (i := ridx) (v := origSeg[idx]'(by omega))
      (by simp [envGet, idx, ridx]) (by rfl) (by rw [List.length_set]; omega) ?_
    prog_pure_n 1
    let seg' := (seg.set idx (origSeg[ridx]'(by omega))).set ridx (origSeg[idx]'(by omega))
    have hSeg'Len : seg'.length = k := by simp [seg', hSegLen]
    have hLow' : ∀ j (hj : j < idx + 1), seg'[j]'(by omega) = origSeg[k - 1 - j]'(by omega) := by
      intro j hj
      by_cases hje : j = idx
      · subst hje
        simp only [seg', List.getElem_set_ne (by omega : ridx ≠ idx), List.getElem_set_self]
        rfl
      · simp only [seg', List.getElem_set_ne (by omega : ridx ≠ j),
          List.getElem_set_ne (by omega : idx ≠ j)]
        exact hLow j (by omega)
    have hHigh' : ∀ j (h1 : k - (idx + 1) ≤ j) (h2 : j < k),
        seg'[j]'(by omega) = origSeg[k - 1 - j]'(by omega) := by
      intro j h1 h2
      by_cases hje : j = ridx
      · subst hje
        simp only [seg', List.getElem_set_self]
        congr 1; omega
      · simp only [seg', List.getElem_set_ne (by omega : ridx ≠ j),
          List.getElem_set_ne (by omega : idx ≠ j)]
        exact hHigh j (by omega) h2
    have hMid' : ∀ j (h1 : idx + 1 ≤ j) (h2 : j < k - (idx + 1)),
        seg'[j]'(by omega) = origSeg[j]'(by omega) := by
      intro j h1 h2
      simp only [seg', List.getElem_set_ne (by omega : ridx ≠ j),
        List.getElem_set_ne (by omega : idx ≠ j)]
      exact hMid j (by omega) (by omega)
    have hSub1 : BitVec.ofNat 64 (rem' + 1) - 1#64 = BitVec.ofNat 64 rem' := by
      have h1 : BitVec.ofNat 64 (rem' + 1) = BitVec.ofNat 64 rem' + 1#64 := by
        rw [← BitVec.ofNat_add]
      rw [h1]; bv_omega
    rw [hSub1]
    cases rem' with
    | zero =>
      -- Done! `rem' = 0`: exit B61 -> B62 -> B12 -> B14!
      have hNe1 : (BitVec.ofNat 64 (0 + 1) != 1#64) = false := by decide
      rw [hNe1]
      dsimp only [wpOps]
      refine wpTerm_condBr_false_arm64 rfl ?_
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      prog_enter; dsimp only [wpOps]; refine wpTerm_br_arm64 ?_
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      prog_enter; prog_pure_n 4; dsimp only [wpOps]; refine wpTerm_br_arm64 ?_
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      have hIdxEnd : idx + 1 = k / 2 := by dsimp only [idx]; omega
      have hSegRev : seg' = origSeg.reverse :=
        list_eq_reverse_of_swapped (by omega)
          (fun j hj => by simpa [hOrigLen] using hLow' j (by omega))
          (fun j h1 h2 => by simpa [hOrigLen] using hHigh' j (by omega) (by omega))
          (fun j h1 h2 => by simpa [hOrigLen] using hMid' j (by omega) (by omega))
      have hRevStable : StableSortedByKey BitVec.toNat origSeg seg' := by
        rw [hSegRev]; exact hDesc.reverse_stable
      let nextRun : DriftStackRun (BitVec 32) := { orig := origSeg, cur := seg', sorted := true }
      let ws' := ws.take scanPos ++ seg' ++ ws.drop (scanPos + k)
      have hWs'Len : ws'.length = len0 := by simp [ws', hWsLen, hSeg'Len]; omega
      have hWs'Take : ws'.take scanPos = ws.take scanPos := by
        simp only [ws', List.append_assoc]
        rw [List.take_left' (by rw [List.length_take]; omega)]
      have hWs'Mid : (ws'.drop scanPos).take k = seg' := by
        simp only [ws', List.append_assoc]
        rw [List.drop_left' (by rw [List.length_take]; omega), List.take_left' hSeg'Len]
      have hWs'Drop : ws'.drop (scanPos + k) = xs0.drop (scanPos + k) := by
        simp only [ws']
        rw [List.drop_left' (by rw [List.length_append, List.length_take, hWsLen, hSeg'Len]; omega)]
        have h1 := congrArg (List.drop k) hWsDrop
        simpa only [List.drop_drop] using h1
      have hWs'Join := u32List_splice_mem ptr ws seg' scanPos k (by omega) (by omega) hSeg'Len
      have hWordTrue : (1#64 ||| (BitVec.ofNat 64 k <<< 1)) =
          driftRunWord nextRun.orig.length nextRun.sorted := by
        simpa [nextRun, hOrigLen] using driftRunWord_make_true (rLen := k) (by omega)
      simp only [hWordTrue]
      have hValid : DriftStackRunValid BitVec.toNat eager scLen nextRun :=
        ⟨by simp [nextRun, hOrigLen]; omega, fun _ => hRevStable, fun h => Bool.noConfusion h⟩
      refine Entails.trans ?_ (hCont nextRun ws' hValid (by simp [nextRun, hOrigLen]; omega)
        (by simp [nextRun, hOrigLen]; omega) (by simp [nextRun, origSeg, hOrigLen])
        hWs'Len hWs'Take (by simpa [nextRun, hOrigLen] using hWs'Mid)
        (by simpa [nextRun, hOrigLen] using hWs'Drop))
      rw [← hWs'Join]; sep_perm
    | succ rem'' =>
      -- Continue B61 with `rem'' + 1`
      have hNe1 : (BitVec.ofNat 64 (rem'' + 1 + 1) != 1#64) = true := by
        rw [bne_iff_ne]; intro h
        have h1 := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem'' + 1 + 1 < 2 ^ 64)] at h1
        change rem'' + 1 + 1 = 1 at h1; omega
      rw [hNe1]
      dsimp only [wpOps]
      refine wpTerm_condBr_true_arm64 rfl ?_
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      have hIdxNext : k / 2 - (rem'' + 1) = idx + 1 := by dsimp only [idx]; omega
      have hLNext : base + BitVec.ofNat 64 (4 * idx) + 4#64 =
          base + BitVec.ofNat 64 (4 * (k / 2 - (rem'' + 1))) := by
        rw [bv64_add_4 base (by omega), hIdxNext]
      have hRNext : base + BitVec.ofNat 64 (4 * ridx) + 18446744073709551612#64 =
          base + BitVec.ofNat 64 (4 * (k - 1 - (k / 2 - (rem'' + 1)))) := by
        have h1 := bv64_add_sub4 base (k := ridx) (by omega) (by omega)
        rw [h1]; congr 2; omega
      rw [hLNext, hRNext]
      refine Entails.trans (by sep_perm) (ih seg' (by omega) (by omega) hSeg'Len
        (by simpa only [hIdxNext] using hLow')
        (by simpa only [hIdxNext] using hHigh')
        (by simpa only [hIdxNext] using hMid'))

/-! ## 4. Descending & Ascending Run Scans (`B50`, `B54`) & Full Run Finder (`B5 -> B14`) -/

private theorem driftSortU32_b50_desc_scan
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (ptr scratchPtr cmpPtr scale s48 s56 s72 s96 curRunWord : BitVec 64)
    (len0 scLen minGood scanPos topVal : Nat) (eager : Bool)
    (xs0 ws : List (BitVec 32))
    (hXs0Len : xs0.length = len0)
    (hWsLen : ws.length = len0)
    (hLen0 : len0 < 2 ^ 30)
    (hRemGt2 : 2 < len0 - scanPos)
    (hWsDrop : ws.drop scanPos = xs0.drop scanPos)
    (_hFirst : (xs0[scanPos + 1]'(by omega)).toNat < (xs0[scanPos]'(by omega)).toNat)
    (F : SepProp)
    (hCont : ∀ (k : Nat), 2 ≤ k → k ≤ len0 - scanPos →
      StrictlyDescendingByKey BitVec.toNat ((xs0.drop scanPos).take k) →
      (driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
       driftSortU32SpillSlots ab s48 s56 s72 s96 ∗
       ptsTo ptr .full (u32ListBytes ws) ∗
       F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
          ext cfg driftSortU32_l2 ab post tailPost (fun o _ => onExit o) 57
          [.int .w64 (ptr + BitVec.ofNat 64 (4 * scanPos)),
           .int .w64 (BitVec.ofNat 64 scLen),
           .int .w64 (ab 0 + 720#64),
           .int .w64 (BitVec.ofNat 64 len0),
           .int .w64 cmpPtr,
           .int .w64 (BitVec.ofNat 64 scanPos),
           .int .w64 curRunWord,
           .int .w64 (BitVec.ofNat 64 topVal),
           .int .w64 (BitVec.ofNat 64 (len0 - scanPos)),
           .int .w64 (BitVec.zeroExtend 64 (xs0[scanPos + 1]'(by omega))),
           .int .w64 (BitVec.zeroExtend 64 (xs0[scanPos]'(by omega))),
           .int .w64 (BitVec.ofNat 64 k)]) :
    ∀ (k : Nat) (hk2 : 2 ≤ k) (hkLt : k < len0 - scanPos),
      (∀ j (hj : j + 1 < k),
        (xs0[scanPos + j + 1]'(by omega)).toNat < (xs0[scanPos + j]'(by omega)).toNat) →
      (driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
       driftSortU32SpillSlots ab s48 s56 s72 s96 ∗
       ptsTo ptr .full (u32ListBytes ws) ∗
       F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
          ext cfg driftSortU32_l2 ab post tailPost (fun o _ => onExit o) 50
          [.int .w64 (ptr + BitVec.ofNat 64 (4 * scanPos)),
           .int .w64 (BitVec.ofNat 64 scLen),
           .int .w64 (ab 0 + 720#64),
           .int .w64 (BitVec.ofNat 64 len0),
           .int .w64 cmpPtr,
           .int .w64 (BitVec.ofNat 64 scanPos),
           .int .w64 curRunWord,
           .int .w64 (BitVec.ofNat 64 topVal),
           .int .w64 (BitVec.ofNat 64 (len0 - scanPos)),
           .int .w64 (BitVec.zeroExtend 64 (xs0[scanPos + 1]'(by omega))),
           .int .w64 (BitVec.zeroExtend 64 (xs0[scanPos]'(by omega))),
           .int .w64 (BitVec.ofNat 64 k),
           .int .w64 (BitVec.zeroExtend 64 (xs0[scanPos + k - 1]'(by omega)))] := by
  intro k hk2 hkLt hAdj
  suffices hGen : ∀ (n k : Nat), (len0 - scanPos) - k = n → (hk2 : 2 ≤ k) → (hkLt : k < len0 - scanPos) →
      (∀ j (hj : j + 1 < k),
        (xs0[scanPos + j + 1]'(by omega)).toNat < (xs0[scanPos + j]'(by omega)).toNat) →
      (driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
       driftSortU32SpillSlots ab s48 s56 s72 s96 ∗
       ptsTo ptr .full (u32ListBytes ws) ∗
       F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
          ext cfg driftSortU32_l2 ab post tailPost (fun o _ => onExit o) 50
          [.int .w64 (ptr + BitVec.ofNat 64 (4 * scanPos)),
           .int .w64 (BitVec.ofNat 64 scLen),
           .int .w64 (ab 0 + 720#64),
           .int .w64 (BitVec.ofNat 64 len0),
           .int .w64 cmpPtr,
           .int .w64 (BitVec.ofNat 64 scanPos),
           .int .w64 curRunWord,
           .int .w64 (BitVec.ofNat 64 topVal),
           .int .w64 (BitVec.ofNat 64 (len0 - scanPos)),
           .int .w64 (BitVec.zeroExtend 64 (xs0[scanPos + 1]'(by omega))),
           .int .w64 (BitVec.zeroExtend 64 (xs0[scanPos]'(by omega))),
           .int .w64 (BitVec.ofNat 64 k),
           .int .w64 (BitVec.zeroExtend 64 (xs0[scanPos + k - 1]'(by omega)))] from
    hGen ((len0 - scanPos) - k) k rfl hk2 hkLt hAdj
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k hN hk2 hkLt hAdj
    have hWsGet : ws[scanPos + k]'(by omega) = xs0[scanPos + k]'(by omega) := by
      have h1 : (ws.drop scanPos)[k]'(by simp [hWsLen]; omega) =
          (xs0.drop scanPos)[k]'(by simp [hXs0Len]; omega) := by simp [hWsDrop]
      simpa [List.getElem_drop] using h1
    have hAddrK : ptr + BitVec.ofNat 64 (4 * scanPos) + BitVec.ofNat 64 k <<< 2 =
        ptr + BitVec.ofNat 64 (4 * (scanPos + k)) := by
      rw [bv64_ofNat_shl2 (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    have hTruncId : ∀ x : BitVec 32, (BitVec.zeroExtend 64 x).truncate 32 = x := fun _ => by bv_omega
    prog_enter; prog_pure_n 3
    refine Entails.trans (by sep_perm : _ ⊢ ptsTo ptr .full (u32ListBytes ws) ∗ _) ?_
    refine wpOps_load_u32List (i := scanPos + k) (by simp [envGet, hAddrK]) (by omega) ?_
    rw [hWsGet]
    prog_pure_n 3
    have hMkDesc : ∀ m (hm : m ≤ len0 - scanPos),
        (∀ j (hj : j + 1 < m), (xs0[scanPos + j + 1]'(by omega)).toNat < (xs0[scanPos + j]'(by omega)).toNat) →
        StrictlyDescendingByKey BitVec.toNat ((xs0.drop scanPos).take m) := by
      intro m hm ha
      refine strictlyDesc_of_adj fun j hj => ?_
      have hj' : j + 1 < m := by simp [hXs0Len] at hj; omega
      simpa [List.getElem_take, List.getElem_drop, Nat.add_assoc] using ha j hj'
    by_cases hStop : (xs0[scanPos + k - 1]'(by omega)).toNat ≤ (xs0[scanPos + k]'(by omega)).toNat
    · -- Stop at `k` -> B57!
      have hUleTrue : (xs0[scanPos + k - 1]'(by omega)).ule (xs0[scanPos + k]'(by omega)) = true := by
        simp [BitVec.ule, hStop]
      simp only [hUleTrue]
      dsimp only [wpOps]
      refine wpTerm_condBr_true_arm64 rfl ?_
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      refine Entails.trans (by sep_perm) (hCont k hk2 (by omega) (hMkDesc k (by omega) hAdj))
    · -- Continue: `xs0[scanPos + k] < xs0[scanPos + k - 1]` -> B51
      have hUleFalse : (xs0[scanPos + k - 1]'(by omega)).ule (xs0[scanPos + k]'(by omega)) = false := by
        simp [BitVec.ule]; omega
      simp only [hUleFalse]
      dsimp only [wpOps]
      refine wpTerm_condBr_false_arm64 rfl ?_
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      prog_enter; prog_pure_n 5
      have hAdd1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by rw [← BitVec.ofNat_add]
      have hAdj' : ∀ j (hj : j + 1 < k + 1),
          (xs0[scanPos + j + 1]'(by omega)).toNat < (xs0[scanPos + j]'(by omega)).toNat := by
        intro j hj
        by_cases hjk : j + 1 < k
        · exact hAdj j hjk
        · have hjEq : j = k - 1 := by omega
          subst hjEq
          have h1 : xs0[scanPos + (k - 1)]'(by omega) = xs0[scanPos + k - 1]'(by omega) := by
            congr 1; omega
          have h2 : xs0[scanPos + (k - 1) + 1]'(by omega) = xs0[scanPos + k]'(by omega) := by
            congr 1; omega
          rw [h1, h2]; omega
      simp only [hAdd1]
      by_cases hEnd : k + 1 = len0 - scanPos
      · -- Reached end of slice -> B52 -> B56 -> B57 with `k = len0 - scanPos`!
        have hEqFalse : (BitVec.ofNat 64 (len0 - scanPos) != BitVec.ofNat 64 (k + 1)) = false := by
          rw [hEnd]; simp
        simp only [hEqFalse]
        dsimp only [wpOps]
        refine wpTerm_condBr_false_arm64 rfl ?_
        dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        prog_enter; dsimp only [wpOps]; refine wpTerm_br_arm64 ?_
        dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        prog_enter; prog_pure_n 2; dsimp only [wpOps]; refine wpTerm_br_arm64 ?_
        dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        refine Entails.trans (by sep_perm) (hCont (len0 - scanPos) (by omega) (Nat.le_refl _)
          (hMkDesc (len0 - scanPos) (Nat.le_refl _) (by simpa only [hEnd] using hAdj')))
      · -- Loop back to B50 with `k + 1`
        have hNeTrue : (BitVec.ofNat 64 (len0 - scanPos) != BitVec.ofNat 64 (k + 1)) = true := by
          rw [bne_iff_ne]; intro h
          have h1 := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : len0 - scanPos < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)] at h1
          omega
        simp only [hNeTrue]
        dsimp only [wpOps]
        refine wpTerm_condBr_true_arm64 rfl ?_
        dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        have hIdxEq : scanPos + (k + 1) - 1 = scanPos + k := by omega
        have hNext := ih ((len0 - scanPos) - (k + 1)) (by omega) (k + 1) rfl (by omega) (by omega) hAdj'
        simp only [hIdxEq] at hNext
        refine Entails.trans (by sep_perm) hNext

private theorem driftSortU32_b54_asc_scan
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (ptr scratchPtr cmpPtr scale s48 s56 s72 s96 curRunWord : BitVec 64)
    (len0 scLen minGood scanPos topVal : Nat) (eager : Bool)
    (xs0 ws : List (BitVec 32))
    (hXs0Len : xs0.length = len0)
    (hWsLen : ws.length = len0)
    (hLen0 : len0 < 2 ^ 30)
    (hRemGt2 : 2 < len0 - scanPos)
    (hWsDrop : ws.drop scanPos = xs0.drop scanPos)
    (F : SepProp)
    (hCont : ∀ (k : Nat), 2 ≤ k → k ≤ len0 - scanPos →
      SortedByKey BitVec.toNat ((xs0.drop scanPos).take k) →
      (driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
       driftSortU32SpillSlots ab s48 s56 s72 s96 ∗
       ptsTo ptr .full (u32ListBytes ws) ∗
       F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
          ext cfg driftSortU32_l2 ab post tailPost (fun o _ => onExit o) 57
          [.int .w64 (ptr + BitVec.ofNat 64 (4 * scanPos)),
           .int .w64 (BitVec.ofNat 64 scLen),
           .int .w64 (ab 0 + 720#64),
           .int .w64 (BitVec.ofNat 64 len0),
           .int .w64 cmpPtr,
           .int .w64 (BitVec.ofNat 64 scanPos),
           .int .w64 curRunWord,
           .int .w64 (BitVec.ofNat 64 topVal),
           .int .w64 (BitVec.ofNat 64 (len0 - scanPos)),
           .int .w64 (BitVec.zeroExtend 64 (xs0[scanPos + 1]'(by omega))),
           .int .w64 (BitVec.zeroExtend 64 (xs0[scanPos]'(by omega))),
           .int .w64 (BitVec.ofNat 64 k)]) :
    ∀ (k : Nat) (hk2 : 2 ≤ k) (hkLt : k < len0 - scanPos),
      (∀ j (hj : j + 1 < k),
        (xs0[scanPos + j]'(by omega)).toNat ≤ (xs0[scanPos + j + 1]'(by omega)).toNat) →
      (driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
       driftSortU32SpillSlots ab s48 s56 s72 s96 ∗
       ptsTo ptr .full (u32ListBytes ws) ∗
       F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
          ext cfg driftSortU32_l2 ab post tailPost (fun o _ => onExit o) 54
          [.int .w64 (ptr + BitVec.ofNat 64 (4 * scanPos)),
           .int .w64 (BitVec.ofNat 64 scLen),
           .int .w64 (ab 0 + 720#64),
           .int .w64 (BitVec.ofNat 64 len0),
           .int .w64 cmpPtr,
           .int .w64 (BitVec.ofNat 64 scanPos),
           .int .w64 curRunWord,
           .int .w64 (BitVec.ofNat 64 topVal),
           .int .w64 (BitVec.ofNat 64 (len0 - scanPos)),
           .int .w64 (BitVec.zeroExtend 64 (xs0[scanPos + 1]'(by omega))),
           .int .w64 (BitVec.zeroExtend 64 (xs0[scanPos]'(by omega))),
           .int .w64 (BitVec.ofNat 64 k),
           .int .w64 (BitVec.zeroExtend 64 (xs0[scanPos + k - 1]'(by omega)))] := by
  intro k hk2 hkLt hAdj
  suffices hGen : ∀ (n k : Nat), (len0 - scanPos) - k = n → (hk2 : 2 ≤ k) → (hkLt : k < len0 - scanPos) →
      (∀ j (hj : j + 1 < k),
        (xs0[scanPos + j]'(by omega)).toNat ≤ (xs0[scanPos + j + 1]'(by omega)).toNat) →
      (driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
       driftSortU32SpillSlots ab s48 s56 s72 s96 ∗
       ptsTo ptr .full (u32ListBytes ws) ∗
       F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
          ext cfg driftSortU32_l2 ab post tailPost (fun o _ => onExit o) 54
          [.int .w64 (ptr + BitVec.ofNat 64 (4 * scanPos)),
           .int .w64 (BitVec.ofNat 64 scLen),
           .int .w64 (ab 0 + 720#64),
           .int .w64 (BitVec.ofNat 64 len0),
           .int .w64 cmpPtr,
           .int .w64 (BitVec.ofNat 64 scanPos),
           .int .w64 curRunWord,
           .int .w64 (BitVec.ofNat 64 topVal),
           .int .w64 (BitVec.ofNat 64 (len0 - scanPos)),
           .int .w64 (BitVec.zeroExtend 64 (xs0[scanPos + 1]'(by omega))),
           .int .w64 (BitVec.zeroExtend 64 (xs0[scanPos]'(by omega))),
           .int .w64 (BitVec.ofNat 64 k),
           .int .w64 (BitVec.zeroExtend 64 (xs0[scanPos + k - 1]'(by omega)))] from
    hGen ((len0 - scanPos) - k) k rfl hk2 hkLt hAdj
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k hN hk2 hkLt hAdj
    have hWsGet : ws[scanPos + k]'(by omega) = xs0[scanPos + k]'(by omega) := by
      have h1 : (ws.drop scanPos)[k]'(by simp [hWsLen]; omega) =
          (xs0.drop scanPos)[k]'(by simp [hXs0Len]; omega) := by simp [hWsDrop]
      simpa [List.getElem_drop] using h1
    have hAddrK : ptr + BitVec.ofNat 64 (4 * scanPos) + BitVec.ofNat 64 k <<< 2 =
        ptr + BitVec.ofNat 64 (4 * (scanPos + k)) := by
      rw [bv64_ofNat_shl2 (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    have hTruncId : ∀ x : BitVec 32, (BitVec.zeroExtend 64 x).truncate 32 = x := fun _ => by bv_omega
    prog_enter; prog_pure_n 3
    refine Entails.trans (by sep_perm : _ ⊢ ptsTo ptr .full (u32ListBytes ws) ∗ _) ?_
    refine wpOps_load_u32List (i := scanPos + k) (by simp [envGet, hAddrK]) (by omega) ?_
    rw [hWsGet]
    prog_pure_n 3
    have hMkSort : ∀ m (hm : m ≤ len0 - scanPos),
        (∀ j (hj : j + 1 < m), (xs0[scanPos + j]'(by omega)).toNat ≤ (xs0[scanPos + j + 1]'(by omega)).toNat) →
        SortedByKey BitVec.toNat ((xs0.drop scanPos).take m) := by
      intro m hm ha
      refine sortedByKey_of_adj fun j hj => ?_
      have hj' : j + 1 < m := by simp [hXs0Len] at hj; omega
      simpa [List.getElem_take, List.getElem_drop, Nat.add_assoc] using ha j hj'
    by_cases hStop : (xs0[scanPos + k]'(by omega)).toNat < (xs0[scanPos + k - 1]'(by omega)).toNat
    · -- Stop at `k` -> B57!
      have hUltTrue : (xs0[scanPos + k]'(by omega)).ult (xs0[scanPos + k - 1]'(by omega)) = true := by
        simp [BitVec.ult, hStop]
      simp only [hUltTrue]
      dsimp only [wpOps]
      refine wpTerm_condBr_true_arm64 rfl ?_
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      refine Entails.trans (by sep_perm) (hCont k hk2 (by omega) (hMkSort k (by omega) hAdj))
    · -- Continue: `xs0[scanPos + k - 1] ≤ xs0[scanPos + k]` -> B55
      have hUltFalse : (xs0[scanPos + k]'(by omega)).ult (xs0[scanPos + k - 1]'(by omega)) = false := by
        simp [BitVec.ult]; omega
      simp only [hUltFalse]
      dsimp only [wpOps]
      refine wpTerm_condBr_false_arm64 rfl ?_
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      prog_enter; prog_pure_n 5
      have hAdd1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by rw [← BitVec.ofNat_add]
      have hAdj' : ∀ j (hj : j + 1 < k + 1),
          (xs0[scanPos + j]'(by omega)).toNat ≤ (xs0[scanPos + j + 1]'(by omega)).toNat := by
        intro j hj
        by_cases hjk : j + 1 < k
        · exact hAdj j hjk
        · have hjEq : j = k - 1 := by omega
          subst hjEq
          have h1 : xs0[scanPos + (k - 1)]'(by omega) = xs0[scanPos + k - 1]'(by omega) := by
            congr 1; omega
          have h2 : xs0[scanPos + (k - 1) + 1]'(by omega) = xs0[scanPos + k]'(by omega) := by
            congr 1; omega
          rw [h1, h2]; omega
      simp only [hAdd1]
      by_cases hEnd : k + 1 = len0 - scanPos
      · -- Reached end of slice -> B56 -> B57 with `k = len0 - scanPos`!
        have hEqFalse : (BitVec.ofNat 64 (len0 - scanPos) != BitVec.ofNat 64 (k + 1)) = false := by
          rw [hEnd]; simp
        simp only [hEqFalse]
        dsimp only [wpOps]
        refine wpTerm_condBr_false_arm64 rfl ?_
        dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        prog_enter; prog_pure_n 2; dsimp only [wpOps]; refine wpTerm_br_arm64 ?_
        dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        refine Entails.trans (by sep_perm) (hCont (len0 - scanPos) (by omega) (Nat.le_refl _)
          (hMkSort (len0 - scanPos) (Nat.le_refl _) (by simpa only [hEnd] using hAdj')))
      · -- Loop back to B54 with `k + 1`
        have hNeTrue : (BitVec.ofNat 64 (len0 - scanPos) != BitVec.ofNat 64 (k + 1)) = true := by
          rw [bne_iff_ne]; intro h
          have h1 := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : len0 - scanPos < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64)] at h1
          omega
        simp only [hNeTrue]
        dsimp only [wpOps]
        refine wpTerm_condBr_true_arm64 rfl ?_
        dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        have hIdxEq : scanPos + (k + 1) - 1 = scanPos + k := by omega
        have hNext := ih ((len0 - scanPos) - (k + 1)) (by omega) (k + 1) rfl (by omega) (by omega) hAdj'
        simp only [hIdxEq] at hNext
        refine Entails.trans (by sep_perm) hNext

/-- Full run-finder `B5 -> ... -> B14`: produces a valid `nextRun` covering `[scanPos, scanPos + nextLen)`. -/
private theorem driftSortU32_b5_find_run
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {eager : Bool} {len0 mcs qsortStack : Nat}
    (hExt : DriftSortU32ExtHyps P ext eager len0 mcs qsortStack)
    (ptr scratchPtr cmpPtr scale s48 s56 s72 s96 curRunWord : BitVec 64)
    (scLen minGood scanPos topVal : Nat)
    (xs0 ws : List (BitVec 32))
    (hXs0Len : xs0.length = len0)
    (hWsLen : ws.length = len0)
    (hScanLt : scanPos < len0)
    (hWsDrop : ws.drop scanPos = xs0.drop scanPos)
    (hLen0 : len0 < 2 ^ 30)
    (hMinGood1 : 1 ≤ minGood) (hMinGoodLe : minGood ≤ scLen)
    (hScLo : max (len0 - len0 / 2) 48 ≤ scLen)
    (hScHi : 4 * scLen ≤ 2 ^ 63)
    (F : SepProp)
    (hCont : ∀ (nextRun : DriftStackRun (BitVec 32)) (ws' : List (BitVec 32)),
      DriftStackRunValid BitVec.toNat eager scLen nextRun →
      1 ≤ nextRun.orig.length →
      scanPos + nextRun.orig.length ≤ len0 →
      nextRun.orig = (xs0.drop scanPos).take nextRun.orig.length →
      ws'.length = len0 →
      ws'.take scanPos = ws.take scanPos →
      (ws'.drop scanPos).take nextRun.orig.length = nextRun.cur →
      ws'.drop (scanPos + nextRun.orig.length) = xs0.drop (scanPos + nextRun.orig.length) →
      (driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
       driftSortU32SpillSlots ab s48 s56 s72 s96 ∗
       ptsTo ptr .full (u32ListBytes ws') ∗
       ptsToUninit scratchPtr (4 * scLen) ∗
       F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
          ext cfg driftSortU32_l2 ab post tailPost (fun o _ => onExit o) 14
          [.int .w64 (BitVec.ofNat 64 scLen),
           .int .w64 (ab 0 + 720#64),
           .int .w64 (BitVec.ofNat 64 len0),
           .int .w64 cmpPtr,
           .int .w64 (BitVec.ofNat 64 scanPos),
           .int .w64 curRunWord,
           .int .w64 (BitVec.ofNat 64 topVal),
           .int .w64 (driftRunWord nextRun.orig.length nextRun.sorted)]) :
    (driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
     driftSortU32SpillSlots ab s48 s56 s72 s96 ∗
     ptsTo ptr .full (u32ListBytes ws) ∗
     ptsToUninit scratchPtr (4 * scLen) ∗
     F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
        ext cfg driftSortU32_l2 ab post tailPost (fun o _ => onExit o) 5
        [.int .w64 (BitVec.ofNat 64 scLen),
         .int .w64 (ab 0 + 720#64),
         .int .w64 (BitVec.ofNat 64 len0),
         .int .w64 cmpPtr,
         .int .w64 (BitVec.ofNat 64 scanPos),
         .int .w64 curRunWord,
         .int .w64 (BitVec.ofNat 64 topVal),
         .int .w64 (BitVec.ofNat 64 (len0 - scanPos))] := by
  let rem := len0 - scanPos
  -- Shared short-run fallback helper
  have hB6 := driftSortU32_b6_short_run hExt ptr scratchPtr cmpPtr scale s48 s56 s72 s96
    curRunWord scLen minGood scanPos topVal xs0 ws hXs0Len hWsLen hScanLt hWsDrop hLen0
    hMinGood1 hMinGoodLe hScLo hScHi F hCont
  -- Shared sorted-run exit at B12 for already-sorted prefix of length `k`
  have hB12 : ∀ (k : Nat), 1 ≤ k → k ≤ rem →
      SortedByKey BitVec.toNat ((xs0.drop scanPos).take k) →
      (driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
       driftSortU32SpillSlots ab s48 s56 s72 s96 ∗
       ptsTo ptr .full (u32ListBytes ws) ∗
       ptsToUninit scratchPtr (4 * scLen) ∗
       F) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
          ext cfg driftSortU32_l2 ab post tailPost (fun o _ => onExit o) 12
          [.int .w64 (BitVec.ofNat 64 scLen),
           .int .w64 (ab 0 + 720#64),
           .int .w64 (BitVec.ofNat 64 len0),
           .int .w64 cmpPtr,
           .int .w64 (BitVec.ofNat 64 scanPos),
           .int .w64 curRunWord,
           .int .w64 (BitVec.ofNat 64 topVal),
           .int .w64 (BitVec.ofNat 64 k)] := by
    intro k hk1 hkLe hSortK
    prog_enter; prog_pure_n 4; dsimp only [wpOps]; refine wpTerm_br_arm64 ?_
    dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    let seg := (xs0.drop scanPos).take k
    have hSegLen : seg.length = k := by simp [seg, hXs0Len]; omega
    let nextRun : DriftStackRun (BitVec 32) := { orig := seg, cur := seg, sorted := true }
    have hWordTrue : (1#64 ||| (BitVec.ofNat 64 k <<< 1)) =
        driftRunWord nextRun.orig.length nextRun.sorted := by
      simpa [nextRun, hSegLen] using driftRunWord_make_true (rLen := k) (by omega)
    simp only [hWordTrue]
    have hValid : DriftStackRunValid BitVec.toNat eager scLen nextRun :=
      ⟨by simp [nextRun, hSegLen]; omega,
       fun _ => StableSortedByKey.of_sorted hSortK,
       fun h => Bool.noConfusion h⟩
    have hWsMid : (ws.drop scanPos).take k = seg := by simp [seg, hWsDrop]
    have hWsDrop' : ws.drop (scanPos + k) = xs0.drop (scanPos + k) := by
      have h1 := congrArg (List.drop k) hWsDrop
      simpa only [List.drop_drop] using h1
    exact hCont nextRun ws hValid (by simp [nextRun, hSegLen]; omega)
      (by simp [nextRun, hSegLen]; omega) (by simp [nextRun, seg, hSegLen])
      hWsLen rfl (by simpa [nextRun, hSegLen] using hWsMid)
      (by simpa [nextRun, hSegLen] using hWsDrop')
  -- Enter B5: load `ptr` (`a80`) and `minGood` (`a40`), compute `ptr + 4*scanPos`, compare `minGood ≤ rem`
  prog_enter
  unfold driftSortU32FixedSlots
  prog_pure_n 1; prog_load; prog_pure_n 4; prog_load; prog_pure_n 1
  have hShlScan : BitVec.ofNat 64 scanPos <<< 2 = BitVec.ofNat 64 (4 * scanPos) :=
    bv64_ofNat_shl2 (by omega)
  simp only [hShlScan]
  by_cases hRemGe : minGood ≤ rem
  · -- `minGood ≤ rem` -> B10
    have hUleTrue : (BitVec.ofNat 64 minGood).ule (BitVec.ofNat 64 (len0 - scanPos)) = true := by
      simp [BitVec.ule, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : minGood < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : len0 - scanPos < 2 ^ 64)]; omega
    rw [hUleTrue]
    dsimp only [wpOps]
    refine wpTerm_condBr_true_arm64 rfl ?_
    dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    -- B10: compare `2 ≤ rem`
    prog_enter; prog_pure_n 2
    by_cases hRem2 : 2 ≤ rem
    · -- `2 ≤ rem` -> B42: load `ws[scanPos]` and `ws[scanPos + 1]`
      have hUle2 : (2#64 : BitVec 64).ule (BitVec.ofNat 64 (len0 - scanPos)) = true := by
        simp [BitVec.ule, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : len0 - scanPos < 2 ^ 64)]; omega
      rw [hUle2]
      dsimp only [wpOps]
      refine wpTerm_condBr_true_arm64 rfl ?_
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      have hWs0 : ws[scanPos]'(by omega) = xs0[scanPos]'(by omega) := by
        have h1 : (ws.drop scanPos)[0]'(by simp [hWsLen]; omega) =
            (xs0.drop scanPos)[0]'(by simp [hXs0Len]; omega) := by simp [hWsDrop]
        simpa [List.getElem_drop] using h1
      have hWs1 : ws[scanPos + 1]'(by omega) = xs0[scanPos + 1]'(by omega) := by
        have h1 : (ws.drop scanPos)[1]'(by simp [hWsLen]; omega) =
            (xs0.drop scanPos)[1]'(by simp [hXs0Len]; omega) := by simp [hWsDrop]
        simpa [List.getElem_drop] using h1
      have hAddr1 : ptr + BitVec.ofNat 64 (4 * scanPos) + 4#64 =
          ptr + BitVec.ofNat 64 (4 * (scanPos + 1)) := bv64_add_4 ptr (by omega)
      prog_enter
      refine Entails.trans (by sep_perm : _ ⊢ ptsTo ptr .full (u32ListBytes ws) ∗ _) ?_
      refine wpOps_load_u32List (i := scanPos) (by simp [envGet]) (by omega) ?_
      prog_pure_n 2
      refine wpOps_load_u32List (i := scanPos + 1) (by simp [envGet, hAddr1]) (by omega) ?_
      rw [hWs0, hWs1]
      prog_pure_n 3
      -- Branch on `xs0[scanPos] ≤ xs0[scanPos + 1]` (ascending vs strictly descending)
      by_cases hAsc : (xs0[scanPos]'(by omega)).toNat ≤ (xs0[scanPos + 1]'(by omega)).toNat
      · -- Weakly ascending -> B46
        have hAscTrue : (xs0[scanPos]'(by omega)).ule (xs0[scanPos + 1]'(by omega)) = true := by
          simp [BitVec.ule, hAsc]
        simp only [hAscTrue]
        dsimp only [wpOps]
        refine wpTerm_condBr_true_arm64 rfl ?_
        dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        prog_enter; prog_pure_n 2
        by_cases hRemEq2 : rem = 2
        · -- `rem = 2` -> B47 -> B48 -> B12 (since `minGood ≤ rem = 2`, `2 < minGood` is false!)
          have hNe2 : (BitVec.ofNat 64 (len0 - scanPos) != 2#64) = false := by
            have h1 : len0 - scanPos = 2 := hRemEq2
            rw [h1]; decide
          rw [hNe2]
          dsimp only [wpOps]
          refine wpTerm_condBr_false_arm64 rfl ?_
          dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD]
          prog_enter; prog_pure_n 1; prog_load; prog_pure_n 2
          have hMinNotGt2 : (2#64 : BitVec 64).ult (BitVec.ofNat 64 minGood) = false := by
            simp [BitVec.ult, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : minGood < 2 ^ 64)]; omega
          simp only [hMinNotGt2]
          dsimp only [wpOps]
          refine wpTerm_condBr_false_arm64 rfl ?_
          dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD]
          prog_enter; prog_pure_n 1; dsimp only [wpOps]; refine wpTerm_br_arm64 ?_
          dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD]
          have hSort2 : SortedByKey BitVec.toNat ((xs0.drop scanPos).take 2) := by
            refine sortedByKey_of_adj fun j hj => ?_
            have hj0 : j = 0 := by simp [hXs0Len] at hj; omega
            subst hj0; simpa [List.getElem_take, List.getElem_drop] using hAsc
          refine Entails.trans ?_ (hB12 2 (by omega) hRem2 hSort2)
          unfold driftSortU32FixedSlots; sep_perm
        · -- `rem > 2` -> B53 -> B54 ascending scan -> B57 -> (B6 | B58 -> B12)
          have hNe2 : (BitVec.ofNat 64 (len0 - scanPos) != 2#64) = true := by
            rw [bne_iff_ne]; intro h
            have h1 := congrArg BitVec.toNat h
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len0 - scanPos < 2 ^ 64)] at h1
            change len0 - scanPos = 2 at h1; omega
          rw [hNe2]
          dsimp only [wpOps]
          refine wpTerm_condBr_true_arm64 rfl ?_
          dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD]
          prog_enter; prog_pure_n 3; dsimp only [wpOps]; refine wpTerm_br_arm64 ?_
          dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD]
          have hScan54 := driftSortU32_b54_asc_scan (P := P) (ext := ext) (cfg := cfg)
            (onExit := onExit) (ab := ab) (post := post) (tailPost := tailPost)
            ptr scratchPtr cmpPtr scale s48 s56 s72 s96
            curRunWord len0 scLen minGood scanPos topVal eager xs0 ws hXs0Len hWsLen hLen0
            (by omega) hWsDrop (ptsToUninit scratchPtr (4 * scLen) ∗ F) (fun k hk2 hkLe hSortK => by
              prog_enter
              unfold driftSortU32FixedSlots
              prog_pure_n 1; prog_load; prog_pure_n 1
              by_cases hkShort : k < minGood
              · have hUlt : (BitVec.ofNat 64 k).ult (BitVec.ofNat 64 minGood) = true := by
                  simp [BitVec.ult, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : minGood < 2 ^ 64), hkShort]
                simp only [hUlt]
                dsimp only [wpOps]
                refine wpTerm_condBr_true_arm64 rfl ?_
                dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
                  List.getElem?_cons_succ, Option.getD]
                refine Entails.trans ?_ hB6
                unfold driftSortU32FixedSlots; sep_perm
              · have hUlt : (BitVec.ofNat 64 k).ult (BitVec.ofNat 64 minGood) = false := by
                  simp [BitVec.ult, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : minGood < 2 ^ 64)]; omega
                simp only [hUlt]
                dsimp only [wpOps]
                refine wpTerm_condBr_false_arm64 rfl ?_
                dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
                  List.getElem?_cons_succ, Option.getD]
                prog_enter; prog_pure_n 3
                simp only [hAscTrue]
                dsimp only [wpOps]
                refine wpTerm_condBr_true_arm64 rfl ?_
                dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
                  List.getElem?_cons_succ, Option.getD]
                refine Entails.trans ?_ (hB12 k (by omega) hkLe hSortK)
                unfold driftSortU32FixedSlots; sep_perm)
            2 (Nat.le_refl _) (by omega) (fun j hj => by
              have hj0 : j = 0 := by omega
              subst hj0; simpa only [Nat.add_zero] using hAsc)
          have hIdx1 : scanPos + 2 - 1 = scanPos + 1 := by omega
          simp only [hIdx1] at hScan54
          refine Entails.trans ?_ hScan54
          unfold driftSortU32FixedSlots; sep_perm
      · -- Strictly descending (`xs0[scanPos + 1] < xs0[scanPos]`) -> B43
        have hAscFalse : (xs0[scanPos]'(by omega)).ule (xs0[scanPos + 1]'(by omega)) = false := by
          simp [BitVec.ule]; omega
        simp only [hAscFalse]
        dsimp only [wpOps]
        refine wpTerm_condBr_false_arm64 rfl ?_
        dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        prog_enter; prog_pure_n 2
        by_cases hRemEq2 : rem = 2
        · -- `rem = 2` -> B44 -> B45 -> B60 (reverse 2 elements!)
          have hNe2 : (BitVec.ofNat 64 (len0 - scanPos) != 2#64) = false := by
            have h1 : len0 - scanPos = 2 := hRemEq2
            rw [h1]; decide
          rw [hNe2]
          dsimp only [wpOps]
          refine wpTerm_condBr_false_arm64 rfl ?_
          dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD]
          prog_enter; prog_pure_n 1; prog_load; prog_pure_n 2
          have hMinNotGt2 : (2#64 : BitVec 64).ult (BitVec.ofNat 64 minGood) = false := by
            simp [BitVec.ult, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : minGood < 2 ^ 64)]; omega
          simp only [hMinNotGt2]
          dsimp only [wpOps]
          refine wpTerm_condBr_false_arm64 rfl ?_
          dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD]
          prog_enter; prog_pure_n 2; dsimp only [wpOps]; refine wpTerm_br_arm64 ?_
          dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD]
          have hDesc2 : StrictlyDescendingByKey BitVec.toNat ((xs0.drop scanPos).take 2) := by
            refine strictlyDesc_of_adj fun j hj => ?_
            have hj0 : j = 0 := by simp [hXs0Len] at hj; omega
            subst hj0; simp [List.getElem_take, List.getElem_drop]; omega
          have hRev := driftSortU32_b60_reverse ptr scratchPtr cmpPtr scale s48 s56 s72 s96
            curRunWord len0 scLen minGood scanPos topVal 2 eager xs0 ws hXs0Len hWsLen hLen0
            (Nat.le_refl _) (by omega) hWsDrop hDesc2 (ptsToUninit scratchPtr (4 * scLen) ∗ F)
            (fun nextRun ws' h1 h2 h3 h4 h5 h6 h7 h8 =>
              Entails.trans (by sep_perm) (hCont nextRun ws' h1 h2 h3 h4 h5 h6 h7 h8))
          refine Entails.trans ?_ hRev
          unfold driftSortU32FixedSlots; sep_perm
        · -- `rem > 2` -> B49 -> B50 descending scan -> B57 -> (B6 | B58 -> B59 -> B60 reverse)
          have hNe2 : (BitVec.ofNat 64 (len0 - scanPos) != 2#64) = true := by
            rw [bne_iff_ne]; intro h
            have h1 := congrArg BitVec.toNat h
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len0 - scanPos < 2 ^ 64)] at h1
            change len0 - scanPos = 2 at h1; omega
          rw [hNe2]
          dsimp only [wpOps]
          refine wpTerm_condBr_true_arm64 rfl ?_
          dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD]
          prog_enter; prog_pure_n 3; dsimp only [wpOps]; refine wpTerm_br_arm64 ?_
          dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD]
          have hScan50 := driftSortU32_b50_desc_scan (P := P) (ext := ext) (cfg := cfg)
            (onExit := onExit) (ab := ab) (post := post) (tailPost := tailPost)
            ptr scratchPtr cmpPtr scale s48 s56 s72 s96
            curRunWord len0 scLen minGood scanPos topVal eager xs0 ws hXs0Len hWsLen hLen0
            (by omega) hWsDrop (by omega) (ptsToUninit scratchPtr (4 * scLen) ∗ F)
            (fun k hk2 hkLe hDescK => by
              prog_enter
              unfold driftSortU32FixedSlots
              prog_pure_n 1; prog_load; prog_pure_n 1
              by_cases hkShort : k < minGood
              · have hUlt : (BitVec.ofNat 64 k).ult (BitVec.ofNat 64 minGood) = true := by
                  simp [BitVec.ult, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : minGood < 2 ^ 64), hkShort]
                simp only [hUlt]
                dsimp only [wpOps]
                refine wpTerm_condBr_true_arm64 rfl ?_
                dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
                  List.getElem?_cons_succ, Option.getD]
                refine Entails.trans ?_ hB6
                unfold driftSortU32FixedSlots; sep_perm
              · have hUlt : (BitVec.ofNat 64 k).ult (BitVec.ofNat 64 minGood) = false := by
                  simp [BitVec.ult, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : minGood < 2 ^ 64)]; omega
                simp only [hUlt]
                dsimp only [wpOps]
                refine wpTerm_condBr_false_arm64 rfl ?_
                dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
                  List.getElem?_cons_succ, Option.getD]
                prog_enter; prog_pure_n 3
                simp only [hAscFalse]
                dsimp only [wpOps]
                refine wpTerm_condBr_false_arm64 rfl ?_
                dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
                  List.getElem?_cons_succ, Option.getD]
                -- B59: `k >>> 1 == 0` is false since `2 ≤ k` -> B60 reverse!
                prog_enter; prog_pure_n 4
                have hLsr : BitVec.ofNat 64 k >>> 1 = BitVec.ofNat 64 (k / 2) := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega),
                      Nat.mod_eq_of_lt (by omega)]
                have hHalfNe0 : (BitVec.ofNat 64 (k / 2) == 0#64) = false := by
                  rw [beq_eq_false_iff_ne]; intro h
                  have h1 := congrArg BitVec.toNat h
                  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k / 2 < 2 ^ 64)] at h1
                  change k / 2 = 0 at h1; omega
                simp only [hLsr, hHalfNe0]
                dsimp only [wpOps]
                refine wpTerm_condBr_false_arm64 rfl ?_
                dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
                  List.getElem?_cons_succ, Option.getD]
                have hRev := driftSortU32_b60_reverse ptr scratchPtr cmpPtr scale s48 s56 s72 s96
                  curRunWord len0 scLen minGood scanPos topVal k eager xs0 ws hXs0Len hWsLen hLen0
                  hk2 (by omega) hWsDrop hDescK (ptsToUninit scratchPtr (4 * scLen) ∗ F)
                  (fun nextRun ws' h1 h2 h3 h4 h5 h6 h7 h8 =>
                    Entails.trans (by sep_perm) (hCont nextRun ws' h1 h2 h3 h4 h5 h6 h7 h8))
                refine Entails.trans ?_ hRev
                unfold driftSortU32FixedSlots; sep_perm)
            2 (Nat.le_refl _) (by omega) (fun j hj => by
              have hj0 : j = 0 := by omega
              subst hj0; simp only [Nat.add_zero]; omega)
          have hIdx1 : scanPos + 2 - 1 = scanPos + 1 := by omega
          simp only [hIdx1] at hScan50
          refine Entails.trans ?_ hScan50
          unfold driftSortU32FixedSlots; sep_perm
    · -- `rem < 2` (so `rem = 1`): B10 -> B11 -> B12 -> B14 (singleton sorted run!)
      have hRem1 : rem = 1 := by omega
      have hUle2 : (2#64 : BitVec 64).ule (BitVec.ofNat 64 (len0 - scanPos)) = false := by
        have h1 : len0 - scanPos = 1 := hRem1
        rw [h1]; decide
      rw [hUle2]
      dsimp only [wpOps]
      refine wpTerm_condBr_false_arm64 rfl ?_
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      prog_enter; prog_pure_n 2; dsimp only [wpOps]; refine wpTerm_br_arm64 ?_
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      have hSort1 : SortedByKey BitVec.toNat ((xs0.drop scanPos).take rem) := by
        have hLen1 : ((xs0.drop scanPos).take rem).length = 1 := by simp [hXs0Len]; omega
        cases hSeg : (xs0.drop scanPos).take rem with
        | nil => simp [hSeg] at hLen1
        | cons a rest =>
          cases rest with
          | nil => exact SortedByKey.singleton a
          | cons _ _ => simp [hSeg] at hLen1
      refine Entails.trans ?_ (hB12 rem (by omega) (Nat.le_refl _) hSort1)
      unfold driftSortU32FixedSlots; sep_perm
  · -- `rem < minGood` -> B6 short-run fallback!
    have hUleFalse : (BitVec.ofNat 64 minGood).ule (BitVec.ofNat 64 (len0 - scanPos)) = false := by
      simp [BitVec.ule, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : minGood < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : len0 - scanPos < 2 ^ 64)]; omega
    rw [hUleFalse]
    dsimp only [wpOps]
    refine wpTerm_condBr_false_arm64 rfl ?_
    dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    refine Entails.trans ?_ hB6
    unfold driftSortU32FixedSlots; sep_perm

/-! ## 5. Finalization (`B63 -> (B64?) -> B65`) -/

private theorem driftSortU32_b63_finish
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64}
    {eager : Bool} {len0 mcs qsortStack : Nat}
    (hExt : DriftSortU32ExtHyps P ext eager len0 mcs qsortStack)
    (ptr scratchPtr cmpPtr scale s48 s56 s72 s96 : BitVec 64)
    (scLen minGood : Nat)
    (runsMem : List (BitVec 64)) (powersMem : List (BitVec 8))
    (curRun : DriftStackRun (BitVec 32))
    (xs0 ws : List (BitVec 32))
    (hRunsLen : runsMem.length = 66) (hPowLen : powersMem.length = 66)
    (hXs0Len : xs0.length = len0)
    (hOrigEq : curRun.orig = xs0)
    (hWsEq : ws = curRun.cur)
    (hCurValid : DriftStackRunValid BitVec.toNat eager scLen curRun)
    (hLen0 : len0 < 2 ^ 30)
    (hScLo : max (len0 - len0 / 2) 48 ≤ scLen)
    (hScHi : 4 * scLen ≤ 2 ^ 63)
    (hAbBound : (ab 0).toNat + 720 ≤ 2 ^ 64) :
    (driftSortU32Pads ab ∗
     driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
     driftSortU32SpillSlots ab s48 s56 s72 s96 ∗
     ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
     ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem) ∗
     ptsTo ptr .full (u32ListBytes ws) ∗
     ptsToUninit scratchPtr (4 * scLen)) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
        ext cfg driftSortU32_l2 ab
        (fun rets => |==> (midAllocaRes arm64V4Arch.logic driftSortU32_l2.allocas ab ∗
          (match rets with
           | [] =>
             ∃ₛ ys : List (BitVec 32),
               ⌜StableSortedByKey BitVec.toNat xs0 ys⌝ ∗
               ptsTo ptr .full (u32ListBytes ys) ∗
               ptsToUninit scratchPtr (4 * scLen)
           | _ => ⌜False⌝)))
        (fun _ => ⌜False⌝)
        (fun o _ => onExit o) 63
        [.int .w64 (BitVec.ofNat 64 scLen),
         .int .w64 (BitVec.ofNat 64 len0),
         .int .w64 cmpPtr,
         .int .w64 (driftRunWord curRun.orig.length curRun.sorted)] := by
  have hBit : (driftRunWord curRun.orig.length curRun.sorted &&& 1#64 != 0#64) = curRun.sorted := by
    have h0 := driftRunWord_bit0 (rLen := curRun.orig.length) (rSorted := curRun.sorted)
    simp only [BitVec.ushiftRight_zero] at h0
    simp only [bne, h0, Bool.not_not]
  have hReclaim :
      (driftSortU32Pads ab ∗
       driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
       driftSortU32SpillSlots ab s48 s56 s72 s96 ∗
       ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
       ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem)) ⊢
        |==> midAllocaRes arm64V4Arch.logic driftSortU32_l2.allocas ab := by
    refine Entails.trans (driftSortU32_frame_reclaim ab ptr scratchPtr cmpPtr scale s48 s56 s72 s96
      len0 scLen minGood eager runsMem powersMem hRunsLen hPowLen) (bupd_mono ?_)
    have hAlloc : driftSortU32_l2.allocas = [{ size := 720, align := 16 }] := rfl
    rw [hAlloc, midAllocaRes_singleton]
    exact pure_sepConj_intro_left hAbBound (by change ptsToUninit (ab 0) 720 ⊢ ptsToUninit (ab 0) 720 ∗ emp; rw [sepConj_emp]; exact Entails.rfl)
  prog_enter; prog_pure_n 4
  simp only [hBit]
  cases hCS : curRun.sorted with
  | true =>
    -- Already stably sorted! B63 -> B65 (return + reclaim 720-byte frame)
    have hStable : StableSortedByKey BitVec.toNat xs0 ws := by
      rw [← hOrigEq, hWsEq]; exact hCurValid.2.1 hCS
    dsimp only [wpOps]
    refine wpTerm_condBr_true_arm64 rfl ?_
    dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    prog_enter; dsimp only [wpOps]
    refine wpTerm_ret_erased (A := progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) ?_
    dsimp only [envGetList, List.map]
    refine Entails.trans (by sep_perm : _ ⊢
      (driftSortU32Pads ab ∗
       driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
       driftSortU32SpillSlots ab s48 s56 s72 s96 ∗
       ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
       ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem)) ∗
      (ptsTo ptr .full (u32ListBytes ws) ∗ ptsToUninit scratchPtr (4 * scLen))) ?_
    refine Entails.trans (sepConj_mono hReclaim (bupd_intro _)) ?_
    refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
    refine sepConj_mono (Entails.refl _) ?_
    exact Entails.trans (pure_sepConj_intro_left hStable (Entails.refl _))
      (sepExists_intro (Φ := fun ys => ⌜StableSortedByKey BitVec.toNat xs0 ys⌝ ∗
        ptsTo ptr .full (u32ListBytes ys) ∗ ptsToUninit scratchPtr (4 * scLen)) ws)
  | false =>
    -- Unsorted single run (`eager = false`, `len0 ≤ scLen`): B63 -> B64 (call full quicksort!) -> B65
    obtain ⟨hEagerFalse, hCurEq, hLenLeSc⟩ := hCurValid.2.2 hCS
    have hWsOrig : ws = xs0 := by rw [hWsEq, hCurEq, hOrigEq]
    have hLenPos : 1 ≤ len0 := by have := hCurValid.1; rw [hOrigEq, hXs0Len] at this; exact this
    dsimp only [wpOps]
    refine wpTerm_condBr_false_arm64 rfl ?_
    dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    prog_enter
    unfold driftSortU32FixedSlots
    prog_pure_n 3; prog_load; prog_pure_n 2; prog_load; prog_pure_n 16
    let lim := driftsortQsortMaxLimit len0
    have hLimLt : lim < 2 ^ 32 := by
      have h1 := driftsortQsortLimit_eq_two_mul_log2 hLenPos (by omega)
      have h2 : Nat.log2 len0 < 30 := Nat.log2_lt (by omega) |>.mpr (by omega)
      dsimp only [lim]; omega
    have hCallSpec := hExt.hQsortFull hEagerFalse xs0 scLen lim
      (by omega) (Nat.le_refl _) (by omega) (by rw [hXs0Len]; have := Nat.le_max_right (len0 - len0 / 2) 48; rw [hOrigEq, hXs0Len] at hLenLeSc; omega) hScHi
    rw [hWsOrig]
    refine wpProgOps_call_ext_gpr0 hExt.hNone1 hCallSpec
      (xs := [ptr, BitVec.ofNat 64 len0, scratchPtr, BitVec.ofNat 64 scLen,
              BitVec.zeroExtend 64
                ((BitVec.truncate 32
                  (BitVec.ofNat 64 (ProofLib.V4.bvClz (BitVec.ofNat 64 len0 ||| 1#64))) <<<
                  1#32) ^^^ 0x7e#32),
              0#64, cmpPtr])
      (F := driftSortU32Pads ab ∗
            ptsToU32 (ab 0 + 12#64) .full (if eager then 1#32 else 0#32) ∗
            ptsToU64 (ab 0 + 16#64) .full scale ∗
            ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 len0) ∗
            ptsToU64 (ab 0 + 32#64) .full (ptr - 4#64) ∗
            ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 minGood) ∗
            ptsToU64 (ab 0 + 64#64) .full cmpPtr ∗
            ptsToU64 (ab 0 + 80#64) .full ptr ∗
            ptsToU64 (ab 0 + 88#64) .full scratchPtr ∗
            ptsToU64 (ab 0 + 104#64) .full (BitVec.ofNat 64 scLen) ∗
            driftSortU32SpillSlots ab s48 s56 s72 s96 ∗
            ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
            ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem))
      (by simp [envGetList, envGet]) rfl ?_ ?_
    · simp only [driftQuicksortU32Spec, CallSpec.fn7_void, CallSpec.a64, AbiVal.as64,
        List.map, ancPivotU32Res]
      have hPure : BitVec.ofNat 64 len0 = BitVec.ofNat 64 xs0.length ∧ True ∧
          (BitVec.zeroExtend 64
            ((BitVec.truncate 32
              (BitVec.ofNat 64 (ProofLib.V4.bvClz (BitVec.ofNat 64 len0 ||| 1#64))) <<<
              1#32) ^^^ 0x7e#32)).truncate 32 = BitVec.ofNat 32 lim ∧
          lim < 2 ^ 32 ∧ xs0.length < 2 ^ 30 ∧
          max xs0.length 48 ≤ scLen ∧ 4 * scLen ≤ 2 ^ 63 :=
        ⟨by rw [hXs0Len], trivial, clz_limit_bv64_to_32, hLimLt, by omega,
         by rw [hXs0Len]; have := Nat.le_max_right (len0 - len0 / 2) 48; rw [hOrigEq, hXs0Len] at hLenLeSc; omega,
         hScHi⟩
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo ptr .full (u32ListBytes xs0) ∗ ptsToUninit scratchPtr (4 * scLen)) ∗ _) ?_
      refine sepConj_mono ?_ (by sep_perm)
      refine pure_sepConj_intro_left hPure ?_
      refine Entails.trans (by rw [← sepConj_emp (ptsTo _ _ _ ∗ _)]; exact Entails.rfl) ?_
      rw [sepConj_assoc]
      exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (pure_intro trivial))
    · simp only [driftQuicksortU32Spec, CallSpec.fn7_void, CallSpec.a64, AbiVal.as64,
        List.map, ancPivotU32Res]
      refine Entails.trans (by rw [sepExists_sepConj_left]; exact Entails.rfl) (sepExists_elim fun ys => ?_)
      refine Entails.trans (by sep_perm : _ ⊢ ⌜StableSortedByKey BitVec.toNat xs0 ys⌝ ∗ _) ?_
      refine pure_sep_elim fun hYsStable => ?_
      refine Entails.trans (by sep_perm : _ ⊢ ⌜True⌝ ∗ _) (pure_sep_elim fun _ => ?_)
      dsimp only [wpOps]
      refine wpTerm_br_arm64 ?_
      dsimp only [envGetList, List.map]
      prog_enter; dsimp only [wpOps]
      refine wpTerm_ret_erased (A := progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) ?_
      dsimp only [envGetList, List.map]
      refine Entails.trans (by unfold driftSortU32FixedSlots; sep_perm : _ ⊢
        (driftSortU32Pads ab ∗
         driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
         driftSortU32SpillSlots ab s48 s56 s72 s96 ∗
         ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
         ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem)) ∗
        (ptsTo ptr .full (u32ListBytes ys) ∗ ptsToUninit scratchPtr (4 * scLen))) ?_
      refine Entails.trans (sepConj_mono hReclaim (bupd_intro _)) ?_
      refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
      refine sepConj_mono (Entails.refl _) ?_
      exact Entails.trans (pure_sepConj_intro_left hYsStable (Entails.refl _))
        (sepExists_intro (Φ := fun ys => ⌜StableSortedByKey BitVec.toNat xs0 ys⌝ ∗
          ptsTo ptr .full (u32ListBytes ys) ∗ ptsToUninit scratchPtr (4 * scLen)) ys)

/-! ## 6. Outer Powersort Loop (`B39`, `B40`, `B8`, `B14`, `B5`) -/

private theorem driftRunWord_shr1 {rLen : Nat} {rSorted : Bool} (hLen : rLen < 2 ^ 63) :
    driftRunWord rLen rSorted >>> 1 = BitVec.ofNat 64 rLen := by
  unfold driftRunWord
  cases rSorted <;> apply BitVec.eq_of_toNat_eq
  · simp [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  · simp [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega

private abbrev driftSortU32RetPost (ab : AllocaId → BitVec 64) (ptr scratchPtr : BitVec 64)
    (scLen : Nat) (xs0 : List (BitVec 32)) : List Val → SepProp :=
  fun rets => |==> (midAllocaRes arm64V4Arch.logic driftSortU32_l2.allocas ab ∗
    (match rets with
     | [] =>
       ∃ₛ ys : List (BitVec 32),
         ⌜StableSortedByKey BitVec.toNat xs0 ys⌝ ∗
         ptsTo ptr .full (u32ListBytes ys) ∗
         ptsToUninit scratchPtr (4 * scLen)
     | _ => ⌜False⌝))

/-- EOF `B39 -> B63 -> B65`: stores final run at index `1` (`top = 1`), sees `len0 ≤ len0`,
    and delegates to `driftSortU32_b63_finish`. -/
private theorem driftSortU32_b39_eof
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64}
    {eager : Bool} {len0 mcs qsortStack : Nat}
    (hExt : DriftSortU32ExtHyps P ext eager len0 mcs qsortStack)
    (ptr scratchPtr cmpPtr scale s48 s56 s72 s96 nextRunWord : BitVec 64)
    (scLen minGood : Nat)
    (runsMem : List (BitVec 64)) (powersMem : List (BitVec 8))
    (curRun : DriftStackRun (BitVec 32))
    (xs0 ws : List (BitVec 32))
    (hRunsLen : runsMem.length = 66) (hPowLen : powersMem.length = 66)
    (hXs0Len : xs0.length = len0)
    (hOrigEq : curRun.orig = xs0)
    (hWsEq : ws = curRun.cur)
    (hCurValid : DriftStackRunValid BitVec.toNat eager scLen curRun)
    (hLen0 : len0 < 2 ^ 30)
    (hScLo : max (len0 - len0 / 2) 48 ≤ scLen)
    (hScHi : 4 * scLen ≤ 2 ^ 63)
    (hAbBound : (ab 0).toNat + 720 ≤ 2 ^ 64) :
    (driftSortU32Pads ab ∗
     driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
     driftSortU32SpillSlots ab s48 s56 s72 s96 ∗
     ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
     ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem) ∗
     ptsTo ptr .full (u32ListBytes ws) ∗
     ptsToUninit scratchPtr (4 * scLen)) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
        ext cfg driftSortU32_l2 ab
        (driftSortU32RetPost ab ptr scratchPtr scLen xs0)
        (fun _ => ⌜False⌝)
        (fun o _ => onExit o) 39
        [.int .w64 (BitVec.ofNat 64 scLen),
         .int .w64 (ab 0 + 720#64),
         .int .w64 (BitVec.ofNat 64 len0),
         .int .w64 cmpPtr,
         .int .w64 (BitVec.ofNat 64 len0),
         .int .w64 (driftRunWord curRun.orig.length curRun.sorted),
         .int .w64 1#64,
         .int .w64 0#64,
         .int .w64 nextRunWord] := by
  prog_enter; prog_pure_n 4
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗ _) ?_
  refine ds32_wpOps_store_u64List (i := 1) (v := driftRunWord curRun.orig.length curRun.sorted)
    (by simp [envGet]) rfl (by omega) ?_
  prog_pure_n 4
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem) ∗ _) ?_
  refine ds32_wpOps_store_u8List (i := 1) (v := 0#8)
    (by simp [envGet]) rfl (by omega) ?_
  prog_pure_n 1
  have hUle : (BitVec.ofNat 64 len0).ule (BitVec.ofNat 64 len0) = true := by simp [BitVec.ule]
  rw [hUle]
  dsimp only [wpOps]
  refine wpTerm_condBr_true_arm64 rfl ?_
  dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm)
    (driftSortU32_b63_finish hExt ptr scratchPtr cmpPtr scale s48 s56 s72 s96
      scLen minGood (runsMem.set 1 (driftRunWord curRun.orig.length curRun.sorted))
      (powersMem.set 1 0#8) curRun xs0 ws (by simp [hRunsLen]) (by simp [hPowLen])
      hXs0Len hOrigEq hWsEq hCurValid hLen0 hScLo hScHi hAbBound)

/-- EOF `B8`: collapses all remaining stack entries (if `st.length ≥ 1`) with `newPow = 0`,
    reducing `st'` to `[]`, then enters `B39 -> B63 -> B65`. -/
private theorem driftSortU32_b8_eof
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64}
    {eager : Bool} {len0 mcs qsortStack : Nat}
    (hExt : DriftSortU32ExtHyps P ext eager len0 mcs qsortStack)
    (ptr scratchPtr cmpPtr scale s48 s56 s72 s96 : BitVec 64)
    (scLen minGood : Nat)
    (runsMem : List (BitVec 64)) (powersMem : List (BitVec 8))
    (st : List (DriftStackRun (BitVec 32) × Nat))
    (curRun : DriftStackRun (BitVec 32))
    (xs0 ws : List (BitVec 32))
    (hInv : DriftRunStackInv BitVec.toNat eager scLen runsMem powersMem st)
    (hCur : DriftStackRunValid BitVec.toNat eager scLen curRun)
    (hXs0Len : xs0.length = len0)
    (hOrigEq : driftStackRunsOrig st ++ curRun.orig = xs0)
    (hWsEq : ws = driftStackRunsCur st ++ curRun.cur)
    (hLen0 : len0 < 2 ^ 30)
    (hScLo : max (len0 - len0 / 2) 48 ≤ scLen)
    (hScHi : 4 * scLen ≤ 2 ^ 63)
    (hAbBound : (ab 0).toNat + 720 ≤ 2 ^ 64) :
    (driftSortU32Pads ab ∗
     driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
     driftSortU32SpillSlots ab s48 s56 s72 s96 ∗
     ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
     ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem) ∗
     ptsTo ptr .full (u32ListBytes ws) ∗
     ptsToUninit scratchPtr (4 * scLen)) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
        ext cfg driftSortU32_l2 ab
        (driftSortU32RetPost ab ptr scratchPtr scLen xs0)
        (fun _ => ⌜False⌝)
        (fun o _ => onExit o) 8
        [.int .w64 (BitVec.ofNat 64 scLen),
         .int .w64 (ab 0 + 720#64),
         .int .w64 (BitVec.ofNat 64 len0),
         .int .w64 cmpPtr,
         .int .w64 (BitVec.ofNat 64 len0),
         .int .w64 (driftRunWord curRun.orig.length curRun.sorted),
         .int .w64 (BitVec.ofNat 64 (st.length + 1))] := by
  have hStLe : st.length ≤ 63 := hInv.hlen_le
  have hScanEq : (driftStackRunsOrig st).length + curRun.orig.length = len0 := by
    have h1 := congrArg List.length hOrigEq
    rw [List.length_append, hXs0Len] at h1; exact h1
  have hCurLen : curRun.cur.length = curRun.orig.length := by
    cases hS : curRun.sorted with
    | true => exact (hCur.2.1 hS).length_eq
    | false => rw [(hCur.2.2 hS).2.1]
  have hWsLen : ws.length = len0 := by
    rw [hWsEq, List.length_append, hInv.cur_length_eq_orig, hCurLen]; exact hScanEq
  prog_enter; prog_pure_n 4
  cases hSt : st with
  | nil =>
    have hUle : (2#64 : BitVec 64).ule (BitVec.ofNat 64 (([] : List (DriftStackRun (BitVec 32) × Nat)).length + 1)) = false := by
      decide
    rw [hUle]
    dsimp only [wpOps]
    refine wpTerm_condBr_false_arm64 rfl ?_
    dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    prog_enter; dsimp only [wpOps]; refine wpTerm_br_arm64 ?_
    dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    have hOrig' : curRun.orig = xs0 := by simpa [hSt, driftStackRunsOrig] using hOrigEq
    have hWs' : ws = curRun.cur := by simpa [hSt, driftStackRunsCur] using hWsEq
    exact driftSortU32_b39_eof hExt ptr scratchPtr cmpPtr scale s48 s56 s72 s96 1#64
      scLen minGood runsMem powersMem curRun xs0 ws hInv.hruns_len hInv.hpow_len
      hXs0Len hOrig' hWs' hCur hLen0 hScLo hScHi hAbBound
  | cons hd tl =>
    subst hSt
    have hUle : (2#64 : BitVec 64).ule (BitVec.ofNat 64 ((hd :: tl).length + 1)) = true := by
      simp [BitVec.ule, BitVec.toNat_ofNat]
      simp only [List.length_cons] at hStLe
      omega
    rw [hUle]
    dsimp only [wpOps]
    refine wpTerm_condBr_true_arm64 rfl ?_
    dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    have hWsPref : ws.take len0 = driftStackRunsCur (hd :: tl) ++ curRun.cur := by
      rw [List.take_of_length_le (by omega), hWsEq]
    refine Entails.trans (by sep_perm)
      (driftSortU32_collapse_b15 (P := P) (ext := ext) (cfg := cfg) (onExit := onExit)
        (ab := ab) (post := driftSortU32RetPost ab ptr scratchPtr scLen xs0)
        (tailPost := fun _ => ⌜False⌝) hExt ptr scratchPtr cmpPtr scale s48 s56 s72 s96 1#64
        scLen minGood len0 0 runsMem powersMem (hd :: tl) curRun ws (by simp)
        hInv hCur hScanEq (Nat.le_refl _) hLen0 hScLo hScHi (by omega) hWsLen hWsPref
        (driftSortU32Pads ab) (fun st' curRun' ws' hInv' hCur' hPowLt hOrig' hWs'Len hWs'Pref _ => by
          have hSt'Nil : st' = [] := by
            cases hS : st' with
            | nil => rfl
            | cons _ _ =>
              have h0 := hPowLt 0 (by simp [hS])
              omega
          subst hSt'Nil
          have hOrig'' : curRun'.orig = xs0 := by
            simpa [driftStackRunsOrig] using hOrig'.trans hOrigEq
          have hWs'' : ws' = curRun'.cur := by
            have h1 : ws'.take len0 = ws' := List.take_of_length_le (by omega)
            rw [← h1, hWs'Pref]; simp [driftStackRunsCur]
          refine Entails.trans (by sep_perm)
            (driftSortU32_b39_eof hExt ptr scratchPtr cmpPtr scale
              ((ptr - 4#64) + BitVec.ofNat 64 (4 * len0)) 1#64 (BitVec.ofNat 64 len0) 0#64 1#64
              scLen minGood runsMem powersMem curRun' xs0 ws' hInv'.hruns_len hInv'.hpow_len
              hXs0Len hOrig'' hWs'' hCur' hLen0 hScLo hScHi hAbBound)))

/-- Main powersort loop starting at `B5` with `1 ≤ scanPos < len0` and `top = st.length + 1 ≥ 1`. -/
private theorem driftSortU32_b5_loop
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64}
    {eager : Bool} {len0 mcs qsortStack : Nat}
    (hExt : DriftSortU32ExtHyps P ext eager len0 mcs qsortStack)
    (ptr scratchPtr cmpPtr : BitVec 64)
    (scLen minGood : Nat)
    (xs0 : List (BitVec 32))
    (hXs0Len : xs0.length = len0)
    (hLen2 : 2 ≤ len0) (hLen0 : len0 < 2 ^ 30)
    (hMinGood1 : 1 ≤ minGood) (hMinGoodLe : minGood ≤ scLen)
    (hScLo : max (len0 - len0 / 2) 48 ≤ scLen)
    (hScHi : 4 * scLen ≤ 2 ^ 63)
    (hAbBound : (ab 0).toNat + 720 ≤ 2 ^ 64) :
    ∀ (n scanPos : Nat)
      (s48 s56 s72 s96 : BitVec 64)
      (runsMem : List (BitVec 64)) (powersMem : List (BitVec 8))
      (st : List (DriftStackRun (BitVec 32) × Nat))
      (curRun : DriftStackRun (BitVec 32))
      (ws : List (BitVec 32)),
      len0 - scanPos = n →
      1 ≤ scanPos → scanPos < len0 →
      DriftRunStackInv BitVec.toNat eager scLen runsMem powersMem st →
      DriftStackRunValid BitVec.toNat eager scLen curRun →
      driftStackRunsOrig st ++ curRun.orig = xs0.take scanPos →
      ws.length = len0 →
      ws.take scanPos = driftStackRunsCur st ++ curRun.cur →
      ws.drop scanPos = xs0.drop scanPos →
      (driftSortU32Pads ab ∗
       driftSortU32FixedSlots ab ptr scratchPtr cmpPtr
         (BitVec.ofNat 64 ((2 ^ 62 + len0 - 1) / len0)) len0 scLen minGood eager ∗
       driftSortU32SpillSlots ab s48 s56 s72 s96 ∗
       ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
       ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem) ∗
       ptsTo ptr .full (u32ListBytes ws) ∗
       ptsToUninit scratchPtr (4 * scLen)) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
          ext cfg driftSortU32_l2 ab
          (driftSortU32RetPost ab ptr scratchPtr scLen xs0)
          (fun _ => ⌜False⌝)
          (fun o _ => onExit o) 5
          [.int .w64 (BitVec.ofNat 64 scLen),
           .int .w64 (ab 0 + 720#64),
           .int .w64 (BitVec.ofNat 64 len0),
           .int .w64 cmpPtr,
           .int .w64 (BitVec.ofNat 64 scanPos),
           .int .w64 (driftRunWord curRun.orig.length curRun.sorted),
           .int .w64 (BitVec.ofNat 64 (st.length + 1)),
           .int .w64 (BitVec.ofNat 64 (len0 - scanPos))] := by
  let scaleNat := (2 ^ 62 + len0 - 1) / len0
  let scale : BitVec 64 := BitVec.ofNat 64 scaleNat
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro scanPos s48 s56 s72 s96 runsMem powersMem st curRun ws
      hN hScanPos hScanLt hInv hCur hOrigEq hWsLen hWsPref hWsDrop
    have hStLe : st.length ≤ 63 := hInv.hlen_le
    have hScanSum : (driftStackRunsOrig st).length + curRun.orig.length = scanPos := by
      have h1 := congrArg List.length hOrigEq
      rw [List.length_append, List.length_take, hXs0Len] at h1; omega
    have hCurLenLe : curRun.orig.length ≤ scanPos := by omega
    refine Entails.trans (by sep_perm)
      (driftSortU32_b5_find_run (P := P) (ext := ext) (cfg := cfg) (onExit := onExit)
        (ab := ab) (post := driftSortU32RetPost ab ptr scratchPtr scLen xs0)
        (tailPost := fun _ => ⌜False⌝) hExt ptr scratchPtr cmpPtr scale s48 s56 s72 s96
        (driftRunWord curRun.orig.length curRun.sorted) scLen minGood scanPos (st.length + 1)
        xs0 ws hXs0Len hWsLen hScanLt hWsDrop hLen0 hMinGood1 hMinGoodLe hScLo hScHi
        (driftSortU32Pads ab ∗
         ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
         ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem))
        (fun nextRun ws1 hNextValid hNextPos hScanNextLe hNextOrig hWs1Len hWs1Take hWs1Mid hWs1Drop => by
          have hWs1Pref : ws1.take scanPos = driftStackRunsCur st ++ curRun.cur := by
            rw [hWs1Take, hWsPref]
          -- Step B14: compute powersort `newPow` (`1 ≤ newPow ≤ 63`) and check `top < 2`
          prog_enter
          unfold driftSortU32FixedSlots
          prog_pure_n 3; prog_load; prog_pure_n 12
          have hShl1 : BitVec.ofNat 64 scanPos <<< 1 = BitVec.ofNat 64 (2 * scanPos) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : scanPos < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : 2 * scanPos < 2 ^ 64)]
            omega
          have hCurShr : driftRunWord curRun.orig.length curRun.sorted >>> 1 =
              BitVec.ofNat 64 curRun.orig.length := driftRunWord_shr1 (by omega)
          have hNextShr : driftRunWord nextRun.orig.length nextRun.sorted >>> 1 =
              BitVec.ofNat 64 nextRun.orig.length := driftRunWord_shr1 (by omega)
          have hSubA : BitVec.ofNat 64 (2 * scanPos) - BitVec.ofNat 64 curRun.orig.length =
              BitVec.ofNat 64 (2 * scanPos - curRun.orig.length) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : 2 * scanPos < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : curRun.orig.length < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : 2 * scanPos - curRun.orig.length < 2 ^ 64)]
            omega
          have hAddB : BitVec.ofNat 64 (2 * scanPos) + BitVec.ofNat 64 nextRun.orig.length =
              BitVec.ofNat 64 (2 * scanPos + nextRun.orig.length) := by
            rw [← BitVec.ofNat_add]
          have hPowSpec := powersort_power_eq (len := len0) (scanPos := scanPos)
            (curLen := curRun.orig.length) (nextLen := nextRun.orig.length)
            hLen2 hLen0 hCurLenLe hScanNextLe hNextPos
          let aVal := 2 * scanPos - curRun.orig.length
          let bVal := 2 * scanPos + nextRun.orig.length
          let xorVal := (BitVec.ofNat 64 bVal * scale) ^^^ (BitVec.ofNat 64 aVal * scale)
          let newPow := xorVal.clz.toNat
          have hPow1 : 1 ≤ newPow := hPowSpec.1
          have hPow63 : newPow ≤ 63 := hPowSpec.2.1
          have hClzEq : BitVec.ofNat 64 (ProofLib.V4.bvClz xorVal) = BitVec.ofNat 64 newPow := by
            rw [bvClz64_eq_clz_toNat]
          rw [hShl1, hCurShr, hNextShr, hSubA, hAddB, hClzEq]
          -- Shared B39 -> B40 -> (B8 | B41 -> B5) continuation
          have hB39 : ∀ (st' : List (DriftStackRun (BitVec 32) × Nat))
              (curRun' : DriftStackRun (BitVec 32)) (ws2 : List (BitVec 32))
              (s48' s56' s72' s96' : BitVec 64),
              DriftRunStackInv BitVec.toNat eager scLen runsMem powersMem st' →
              DriftStackRunValid BitVec.toNat eager scLen curRun' →
              (∀ i (hi : i < st'.length), (st'[i]'hi).2 < newPow) →
              driftStackRunsOrig st' ++ curRun'.orig = driftStackRunsOrig st ++ curRun.orig →
              ws2.length = len0 →
              ws2.take scanPos = driftStackRunsCur st' ++ curRun'.cur →
              ws2.drop scanPos = ws1.drop scanPos →
              (driftSortU32Pads ab ∗
               driftSortU32FixedSlots ab ptr scratchPtr cmpPtr scale len0 scLen minGood eager ∗
               driftSortU32SpillSlots ab s48' s56' s72' s96' ∗
               ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
               ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem) ∗
               ptsTo ptr .full (u32ListBytes ws2) ∗
               ptsToUninit scratchPtr (4 * scLen)) ⊢
                wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
                  ext cfg driftSortU32_l2 ab
                  (driftSortU32RetPost ab ptr scratchPtr scLen xs0)
                  (fun _ => ⌜False⌝)
                  (fun o _ => onExit o) 39
                  [.int .w64 (BitVec.ofNat 64 scLen),
                   .int .w64 (ab 0 + 720#64),
                   .int .w64 (BitVec.ofNat 64 len0),
                   .int .w64 cmpPtr,
                   .int .w64 (BitVec.ofNat 64 scanPos),
                   .int .w64 (driftRunWord curRun'.orig.length curRun'.sorted),
                   .int .w64 (BitVec.ofNat 64 (st'.length + 1)),
                   .int .w64 (BitVec.ofNat 64 newPow),
                   .int .w64 (driftRunWord nextRun.orig.length nextRun.sorted)] := by
            intro st' curRun' ws2 s48' s56' s72' s96'
              hInv' hCur' hPowLt hOrig' hWs2Len hWs2Pref hWs2Drop
            have hSt'Le : st'.length ≤ 63 := hInv'.hlen_le
            prog_enter; prog_pure_n 4
            have hShl3 : BitVec.ofNat 64 (st'.length + 1) <<< 3 =
                BitVec.ofNat 64 (8 * (st'.length + 1)) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : st'.length + 1 < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : 8 * (st'.length + 1) < 2 ^ 64)]
              omega
            refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗ _) ?_
            refine ds32_wpOps_store_u64List (i := st'.length + 1)
              (v := driftRunWord curRun'.orig.length curRun'.sorted)
              (by simp [envGet, hShl3]) rfl (by have := hInv'.hruns_len; omega) ?_
            prog_pure_n 4
            have hPowTrunc : (BitVec.ofNat 64 newPow).truncate 8 = BitVec.ofNat 8 newPow := by
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : newPow < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : newPow < 2 ^ 8)]
            refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem) ∗ _) ?_
            refine ds32_wpOps_store_u8List (i := st'.length + 1) (v := BitVec.ofNat 8 newPow)
              (by simp [envGet]) (by simp [envGet, hPowTrunc])
              (by have := hInv'.hpow_len; omega) ?_
            prog_pure_n 1
            have hNotEof : (BitVec.ofNat 64 len0).ule (BitVec.ofNat 64 scanPos) = false := by
              simp [BitVec.ule, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : len0 < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : scanPos < 2 ^ 64)]; omega
            rw [hNotEof]
            dsimp only [wpOps]
            refine wpTerm_condBr_false_arm64 rfl ?_
            dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD]
            -- Step B40
            prog_enter; prog_pure_n 9
            let stNext := st' ++ [(curRun', newPow)]
            let scanPos' := scanPos + nextRun.orig.length
            have hScanAdd : BitVec.ofNat 64 scanPos + BitVec.ofNat 64 nextRun.orig.length =
                BitVec.ofNat 64 scanPos' := by rw [← BitVec.ofNat_add]
            have hTopAdd : BitVec.ofNat 64 (st'.length + 1) + 1#64 =
                BitVec.ofNat 64 (stNext.length + 1) := by
              rw [← BitVec.ofNat_add]; congr 1; simp [stNext, Nat.add_assoc]
            have hRemSub : BitVec.ofNat 64 len0 - BitVec.ofNat 64 scanPos' =
                BitVec.ofNat 64 (len0 - scanPos') := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : len0 < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : scanPos' < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : len0 - scanPos' < 2 ^ 64)]
              omega
            rw [hNextShr, hScanAdd, hTopAdd, hRemSub]
            have hInvNext := DriftRunStackInv.push hInv' hCur' hPow1 hPow63 hPowLt
            have hOrigNext : driftStackRunsOrig stNext ++ nextRun.orig = xs0.take scanPos' := by
              rw [driftStackRunsOrig_append_singleton, hOrig', hOrigEq, hNextOrig]
              have hTakeAdd := List.take_add (l := xs0) (i := scanPos) (j := nextRun.orig.length)
              simpa [scanPos'] using hTakeAdd.symm
            have hWs2TakeNext : ws2.take scanPos' = driftStackRunsCur stNext ++ nextRun.cur := by
              rw [driftStackRunsCur_append_singleton, ← hWs2Pref]
              have hTakeAdd := List.take_add (l := ws2) (i := scanPos) (j := nextRun.orig.length)
              have hMid2 : (ws2.drop scanPos).take nextRun.orig.length = nextRun.cur := by
                rw [hWs2Drop]; exact hWs1Mid
              rw [hTakeAdd, hMid2]
            have hWs2DropNext : ws2.drop scanPos' = xs0.drop scanPos' := by
              have h1 := congrArg (List.drop nextRun.orig.length) hWs2Drop
              simp only [List.drop_drop] at h1
              exact h1.trans hWs1Drop
            by_cases hDone : scanPos' = len0
            · -- Reached EOF -> B8!
              have hUleTrue : (BitVec.ofNat 64 len0).ule (BitVec.ofNat 64 scanPos') = true := by
                rw [hDone]; simp [BitVec.ule]
              rw [hUleTrue]
              dsimp only [wpOps]
              refine wpTerm_condBr_true_arm64 rfl ?_
              dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
                List.getElem?_cons_succ, Option.getD]
              have hOrigAll : driftStackRunsOrig stNext ++ nextRun.orig = xs0 := by
                rw [hOrigNext, hDone, List.take_of_length_le (by omega)]
              have hWsAll : ws2 = driftStackRunsCur stNext ++ nextRun.cur := by
                rw [← hWs2TakeNext, hDone, List.take_of_length_le (by omega)]
              rw [hDone]
              refine Entails.trans (by sep_perm)
                (driftSortU32_b8_eof hExt ptr scratchPtr cmpPtr scale s48' s56' s72' s96'
                  scLen minGood
                  (runsMem.set (st'.length + 1) (driftRunWord curRun'.orig.length curRun'.sorted))
                  (powersMem.set (st'.length + 1) (BitVec.ofNat 8 newPow))
                  stNext nextRun xs0 ws2 hInvNext hNextValid hXs0Len hOrigAll hWsAll
                  hLen0 hScLo hScHi hAbBound)
            · -- More elements -> B41 -> B5 (`ih`)!
              have hScanPos'Lt : scanPos' < len0 := by omega
              have hUleFalse : (BitVec.ofNat 64 len0).ule (BitVec.ofNat 64 scanPos') = false := by
                simp [BitVec.ule, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : len0 < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : scanPos' < 2 ^ 64)]; omega
              rw [hUleFalse]
              dsimp only [wpOps]
              refine wpTerm_condBr_false_arm64 rfl ?_
              dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
                List.getElem?_cons_succ, Option.getD]
              prog_enter; dsimp only [wpOps]; refine wpTerm_br_arm64 ?_
              dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
                List.getElem?_cons_succ, Option.getD]
              refine Entails.trans (by sep_perm)
                (ih (len0 - scanPos') (by omega) scanPos' s48' s56' s72' s96'
                  (runsMem.set (st'.length + 1) (driftRunWord curRun'.orig.length curRun'.sorted))
                  (powersMem.set (st'.length + 1) (BitVec.ofNat 8 newPow))
                  stNext nextRun ws2 rfl (by omega) hScanPos'Lt
                  hInvNext hNextValid hOrigNext hWs2Len hWs2TakeNext hWs2DropNext)
          -- Back in B14: branch `top < 2` (`st = []`) vs `top ≥ 2` (`1 ≤ st.length`)
          cases hSt : st with
          | nil =>
            have hUlt : (BitVec.ofNat 64 (([] : List (DriftStackRun (BitVec 32) × Nat)).length + 1)).ult 2#64 = true := by
              decide
            rw [hUlt]
            dsimp only [wpOps]
            refine wpTerm_condBr_true_arm64 rfl ?_
            dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD]
            refine Entails.trans (by unfold driftSortU32FixedSlots; sep_perm)
              (hB39 [] curRun ws1 s48 s56 s72 s96 (by simpa [hSt] using hInv) hCur
                (fun _ hi => by simp at hi) (by simp [hSt]) hWs1Len
                (by simpa [hSt] using hWs1Pref) rfl)
          | cons hd tl =>
            subst hSt
            have hUlt : (BitVec.ofNat 64 ((hd :: tl).length + 1)).ult 2#64 = false := by
              simp [BitVec.ult, BitVec.toNat_ofNat]
              simp only [List.length_cons] at hStLe
              omega
            rw [hUlt]
            dsimp only [wpOps]
            refine wpTerm_condBr_false_arm64 rfl ?_
            dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD]
            refine Entails.trans (by unfold driftSortU32FixedSlots; sep_perm)
              (driftSortU32_collapse_b15 (P := P) (ext := ext) (cfg := cfg) (onExit := onExit)
                (ab := ab) (post := driftSortU32RetPost ab ptr scratchPtr scLen xs0)
                (tailPost := fun _ => ⌜False⌝) hExt ptr scratchPtr cmpPtr scale s48 s56 s72 s96
                (driftRunWord nextRun.orig.length nextRun.sorted)
                scLen minGood scanPos newPow runsMem powersMem (hd :: tl) curRun ws1
                (by simp) hInv hCur hScanSum
                (by omega) hLen0 hScLo hScHi hPow63 hWs1Len hWs1Pref
                (driftSortU32Pads ab)
                (fun st' curRun' ws2 hInv' hCur' hPowLt hOrig' hWs2Len hWs2Pref hWs2Drop =>
                  Entails.trans (by sep_perm)
                    (hB39 st' curRun' ws2
                      ((ptr - 4#64) + BitVec.ofNat 64 (4 * scanPos))
                      (driftRunWord nextRun.orig.length nextRun.sorted)
                      (BitVec.ofNat 64 scanPos) (BitVec.ofNat 64 newPow)
                      hInv' hCur' hPowLt hOrig' hWs2Len hWs2Pref hWs2Drop)))))

/-- First outer iteration at `B5` (`scanPos = 0`, `top = 0`, `curRunWord = 1#64`):
    finds the first run, writes dummy `runs[0]`/`powers[0]`, and dispatches to `B8` or `driftSortU32_b5_loop`. -/
private theorem driftSortU32_b5_init
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64}
    {eager : Bool} {len0 mcs qsortStack : Nat}
    (hExt : DriftSortU32ExtHyps P ext eager len0 mcs qsortStack)
    (ptr scratchPtr cmpPtr s48 s56 s72 s96 : BitVec 64)
    (scLen minGood : Nat)
    (runsMem : List (BitVec 64)) (powersMem : List (BitVec 8))
    (xs0 : List (BitVec 32))
    (hRunsLen : runsMem.length = 66) (hPowLen : powersMem.length = 66)
    (hXs0Len : xs0.length = len0)
    (hLen2 : 2 ≤ len0) (hLen0 : len0 < 2 ^ 30)
    (hMinGood1 : 1 ≤ minGood) (hMinGoodLe : minGood ≤ scLen)
    (hScLo : max (len0 - len0 / 2) 48 ≤ scLen)
    (hScHi : 4 * scLen ≤ 2 ^ 63)
    (hAbBound : (ab 0).toNat + 720 ≤ 2 ^ 64) :
    (driftSortU32Pads ab ∗
     driftSortU32FixedSlots ab ptr scratchPtr cmpPtr
       (BitVec.ofNat 64 ((2 ^ 62 + len0 - 1) / len0)) len0 scLen minGood eager ∗
     driftSortU32SpillSlots ab s48 s56 s72 s96 ∗
     ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
     ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem) ∗
     ptsTo ptr .full (u32ListBytes xs0) ∗
     ptsToUninit scratchPtr (4 * scLen)) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased
        ext cfg driftSortU32_l2 ab
        (driftSortU32RetPost ab ptr scratchPtr scLen xs0)
        (fun _ => ⌜False⌝)
        (fun o _ => onExit o) 5
        [.int .w64 (BitVec.ofNat 64 scLen),
         .int .w64 (ab 0 + 720#64),
         .int .w64 (BitVec.ofNat 64 len0),
         .int .w64 cmpPtr,
         .int .w64 0#64,
         .int .w64 1#64,
         .int .w64 0#64,
         .int .w64 (BitVec.ofNat 64 len0)] := by
  let scale : BitVec 64 := BitVec.ofNat 64 ((2 ^ 62 + len0 - 1) / len0)
  have hSub0 : len0 - 0 = len0 := Nat.sub_zero len0
  rw [← hSub0]
  refine Entails.trans (by sep_perm)
    (driftSortU32_b5_find_run (P := P) (ext := ext) (cfg := cfg) (onExit := onExit)
      (ab := ab) (post := driftSortU32RetPost ab ptr scratchPtr scLen xs0)
      (tailPost := fun _ => ⌜False⌝) hExt ptr scratchPtr cmpPtr scale s48 s56 s72 s96
      1#64 scLen minGood 0 0 xs0 xs0 hXs0Len hXs0Len (by omega) rfl hLen0
      hMinGood1 hMinGoodLe hScLo hScHi
      (driftSortU32Pads ab ∗
       ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
       ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem))
      (fun nextRun ws1 hNextValid hNextPos hScanNextLe hNextOrig hWs1Len _ hWs1Mid hWs1Drop => by
        -- B14 with `top = 0 < 2`: always branches true to B39!
        prog_enter
        unfold driftSortU32FixedSlots
        prog_pure_n 3; prog_load; prog_pure_n 12
        dsimp only [wpOps]
        refine wpTerm_condBr_true_arm64 rfl ?_
        dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        -- B39 with `top = 0`, `scanPos = 0`: writes dummy `runs[0]` & `powers[0]`, branches false to B40
        prog_enter; prog_pure_n 4
        refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗ _) ?_
        refine ds32_wpOps_store_u64List (i := 0) (v := 1#64)
          (by simp [envGet]) rfl (by omega) ?_
        prog_pure_n 4
        let pow0 : BitVec 8 := (BitVec.ofNat 64 (ProofLib.V4.bvClz
          (((0#64 <<< 1#64 + (driftRunWord nextRun.orig.length nextRun.sorted >>> 1#64)) * scale) ^^^
           ((0#64 <<< 1#64 - (1#64 >>> 1#64)) * scale)))).truncate 8
        refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem) ∗ _) ?_
        refine ds32_wpOps_store_u8List (i := 0) (v := pow0)
          (by simp [envGet]) rfl (by omega) ?_
        prog_pure_n 1
        have hNotEof : (BitVec.ofNat 64 len0).ule 0#64 = false := by
          simp [BitVec.ule, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : len0 < 2 ^ 64)]; omega
        rw [hNotEof]
        dsimp only [wpOps]
        refine wpTerm_condBr_false_arm64 rfl ?_
        dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        -- B40: `scanPos' = nextRun.orig.length`, `top' = 1`
        prog_enter; prog_pure_n 9
        let k := nextRun.orig.length
        have hkLe : k ≤ len0 := by dsimp only [k]; omega
        have hNextShr : driftRunWord k nextRun.sorted >>> 1 = BitVec.ofNat 64 k :=
          driftRunWord_shr1 (by omega)
        have hSubK : BitVec.ofNat 64 len0 - BitVec.ofNat 64 k = BitVec.ofNat 64 (len0 - k) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : len0 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : len0 - k < 2 ^ 64)]
          omega
        rw [hNextShr, hSubK]
        have hInvNil : DriftRunStackInv (α := BitVec 32) BitVec.toNat eager scLen
            (runsMem.set 0 1#64) (powersMem.set 0 pow0) [] :=
          ⟨by simp [hRunsLen], by simp [hPowLen], by simp,
           fun _ hi => by simp at hi, fun _ hi => by simp at hi,
           fun _ _ hi => by simp at hi, fun _ hi => by simp at hi, fun _ hi => by simp at hi⟩
        have hNextOrig' : nextRun.orig = xs0.take k := by simpa [k] using hNextOrig
        have hWs1Take' : ws1.take k = nextRun.cur := by simpa [k] using hWs1Mid
        have hWs1Drop' : ws1.drop k = xs0.drop k := by simpa [k] using hWs1Drop
        by_cases hAll : k = len0
        · -- Single run covers entire slice -> B8!
          have hUleTrue : (BitVec.ofNat 64 len0).ule (BitVec.ofNat 64 k) = true := by
            rw [hAll]; simp [BitVec.ule]
          rw [hUleTrue]
          dsimp only [wpOps]
          refine wpTerm_condBr_true_arm64 rfl ?_
          dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD]
          rw [hAll]
          have hOrigAll : driftStackRunsOrig ([] : List (DriftStackRun (BitVec 32) × Nat)) ++
              nextRun.orig = xs0 := by
            simp [driftStackRunsOrig, hNextOrig', hAll, List.take_of_length_le (by omega : xs0.length ≤ len0)]
          have hWsAll : ws1 = driftStackRunsCur ([] : List (DriftStackRun (BitVec 32) × Nat)) ++
              nextRun.cur := by
            simp only [driftStackRunsCur, List.map_nil, List.flatten_nil, List.nil_append]
            rw [← hWs1Take', hAll, List.take_of_length_le (by omega : ws1.length ≤ len0)]
          refine Entails.trans (by unfold driftSortU32FixedSlots; sep_perm)
            (driftSortU32_b8_eof hExt ptr scratchPtr cmpPtr scale s48 s56 s72 s96
              scLen minGood _ _ [] nextRun xs0 ws1 hInvNil hNextValid hXs0Len
              hOrigAll hWsAll hLen0 hScLo hScHi hAbBound)
        · -- More elements remain -> B41 -> B5 (`driftSortU32_b5_loop`)!
          have hKLt : k < len0 := by omega
          have hUleFalse : (BitVec.ofNat 64 len0).ule (BitVec.ofNat 64 k) = false := by
            simp [BitVec.ule, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : len0 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]; omega
          rw [hUleFalse]
          dsimp only [wpOps]
          refine wpTerm_condBr_false_arm64 rfl ?_
          dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD]
          prog_enter; dsimp only [wpOps]; refine wpTerm_br_arm64 ?_
          dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD]
          refine Entails.trans (by unfold driftSortU32FixedSlots; sep_perm)
            (driftSortU32_b5_loop hExt ptr scratchPtr cmpPtr scLen minGood xs0
              hXs0Len hLen2 hLen0 hMinGood1 hMinGoodLe hScLo hScHi hAbBound
              (len0 - k) k s48 s56 s72 s96 _ _ [] nextRun ws1 rfl hNextPos hKLt
              hInvNil hNextValid (by simpa [driftStackRunsOrig] using hNextOrig')
              hWs1Len (by simpa [driftStackRunsCur] using hWs1Take') hWs1Drop')))

/-! ## 7. Prologue & Whole-Function WP Proof (`B0 -> B1 -> (B2 | B3) -> B4 -> B5`) -/

private theorem u64List_of_bytes :
    ∀ (n : Nat) (bs : List (BitVec 8)), bs.length = 8 * n →
      ∃ ws : List (BitVec 64), ws.length = n ∧ u64ListBytes ws = bs
  | 0, bs, hLen => ⟨[], rfl, by cases bs <;> simp_all [u64ListBytes]⟩
  | n + 1, bs, hLen => by
    match bs with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      have hRestLen : rest.length = 8 * n := by simp at hLen; omega
      obtain ⟨ws, hWsLen, hWsBytes⟩ := u64List_of_bytes n rest hRestLen
      refine ⟨word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0 :: ws,
        by simp [hWsLen], ?_⟩
      simp only [u64ListBytes, hWsBytes]
      have hRt : leBytes64 (word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0) =
          [b0, b1, b2, b3, b4, b5, b6, b7] :=
        AtomSep.Pure.leBytes64_word64OfBytesLE (xs := [b0, b1, b2, b3, b4, b5, b6, b7]) (off := 0) (by simp)
      rw [hRt]; rfl
    | [] => simp at hLen
    | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
    | [_, _, _, _, _, _, _] => simp at hLen; omega

private theorem ptsTo_split_u64_head (base : BitVec 64) (bs : List (BitVec 8))
    (h8 : 8 ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64) :
    ptsTo base .full bs =
      (ptsToU64 base .full (word64OfBytesLE bs 0) ∗
       ptsTo (base + 8#64) .full (bs.drop 8)) := by
  have hSplit := ptsTo_split_at_eq (base := base) (dq := .full) (bs := bs) (k := 8) h8 h64
  have hRt : leBytes64 (word64OfBytesLE bs 0) = bs.take 8 :=
    AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
  rw [hSplit, ptsToU64, hRt]

private theorem ptsTo_split_u32_head (base : BitVec 64) (bs : List (BitVec 8))
    (h4 : 4 ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64) :
    ptsTo base .full bs =
      (ptsToU32 base .full (word32OfBytesLE bs 0) ∗
       ptsTo (base + 4#64) .full (bs.drop 4)) := by
  have hSplit := ptsTo_split_at_eq (base := base) (dq := .full) (bs := bs) (k := 4) h4 h64
  have hRt : leBytes32 (word32OfBytesLE bs 0) = bs.take 4 :=
    AtomSep.Pure.leBytes32_word32OfBytesLE (xs := bs) (off := 0) (by omega)
  rw [hSplit, ptsToU32, hRt]

private theorem matchGprList_succ_elim {n : Nat} {args : List Val}
    {k : List (BitVec 64) → SepProp} {Q : SepProp}
    (h : ∀ x0 rest, args = .int .w64 x0 :: rest →
      matchGprList n rest (fun vs => k (x0 :: vs)) ⊢ Q) :
    matchGprList (n + 1) args k ⊢ Q := by
  cases args with
  | nil => exact pure_elim False.elim
  | cons a rest =>
    cases a with
    | bool _ | v128 _ => exact pure_elim False.elim
    | int w v =>
      cases w with
      | w8 | w16 | w32 => exact pure_elim False.elim
      | w64 => exact h v rest rfl

private theorem matchGprList_nil_elim {args : List Val}
    {k : List (BitVec 64) → SepProp} {Q : SepProp}
    (h : args = [] → k [] ⊢ Q) :
    matchGprList 0 args k ⊢ Q := by
  cases args with
  | nil => exact h rfl
  | cons _ _ => exact pure_elim False.elim

private theorem matchGprList_6_elim {args : List Val} {k : List (BitVec 64) → SepProp} {Q : SepProp}
    (h : ∀ x0 x1 x2 x3 x4 x5 : BitVec 64, args = [.int .w64 x0, .int .w64 x1, .int .w64 x2,
      .int .w64 x3, .int .w64 x4, .int .w64 x5] → k [x0, x1, x2, x3, x4, x5] ⊢ Q) :
    matchGprList 6 args k ⊢ Q := by
  refine matchGprList_succ_elim fun x0 r0 hr0 => ?_
  refine matchGprList_succ_elim fun x1 r1 hr1 => ?_
  refine matchGprList_succ_elim fun x2 r2 hr2 => ?_
  refine matchGprList_succ_elim fun x3 r3 hr3 => ?_
  refine matchGprList_succ_elim fun x4 r4 hr4 => ?_
  refine matchGprList_succ_elim fun x5 r5 hr5 => ?_
  refine matchGprList_nil_elim fun hr6 => ?_
  subst hr6; subst hr5; subst hr4; subst hr3; subst hr2; subst hr1; subst hr0
  exact h x0 x1 x2 x3 x4 x5 rfl

private theorem driftSortU32_wp_body
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {eager : Bool} {scLen mcs qsortStack stackNeed : Nat}
    (xs0 : List (BitVec 32))
    (hExt : DriftSortU32ExtHyps
      (MidProg.add MidProg.empty 99 { fn := driftSortU32_l2, cc := 0 })
      ext eager xs0.length mcs qsortStack) :
    ∀ args,
      (V4CallSpec.ofCallSpecExact 0 6 0 (driftSortU32Spec xs0 scLen eager stackNeed)).pre args ⊢
        wpProgCall arm64V4Arch .erased
          (MidProg.add MidProg.empty 99 { fn := driftSortU32_l2, cc := 0 }) ext
          { tlsBase := 0#64 } (fun o _ => onExit o) 99 0 args
          ((V4CallSpec.ofCallSpecExact 0 6 0 (driftSortU32Spec xs0 scLen eager stackNeed)).post args) := by
  intro args
  dsimp only [V4CallSpec.ofCallSpecExact]
  refine matchGprList_6_elim fun ptr len scratchPtr scCap eagerVal cmpPtr hArgs => ?_
  subst hArgs
  dsimp only [driftSortU32Spec, CallSpec.fn6_void, CallSpec.a64, AbiVal.as64, List.map]
  refine pure_sep_elim fun ⟨hLenEq, hScCapEq, hEagEq, hLen0, hScLo, hScHi⟩ => ?_
  subst hLenEq; subst hScCapEq; subst hEagEq
  let len0 := xs0.length
  refine wpProgCall_enter_uninit (A := arm64V4Arch) (mf := { fn := driftSortU32_l2, cc := 0 })
    ?_ rfl fun ab _ => ?_
  · simp [MidProg.add]
  have hAlloc : driftSortU32_l2.allocas = [{ size := 720, align := 16 }] := rfl
  rw [hAlloc, midAllocaRes_singleton]
  change ((ptsTo ptr .full (u32ListBytes xs0) ∗ ptsToUninit scratchPtr (4 * scLen)) ∗
    (⌜(ab 0).toNat + 720 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 720 ∗ emp)) ⊢ _
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 720 ≤ 2 ^ 64⌝ ∗
    ptsToUninit (ab 0) 720 ∗
    (ptsTo ptr .full (u32ListBytes xs0) ∗ ptsToUninit scratchPtr (4 * scLen))) ?_
  refine pure_sep_elim fun hAbBound => ?_
  -- Split 720-byte frame into 3 uninit pads + 628B chunk (`a12..a640`) + 66B chunk (`a646..a712`)
  have hSplit720 : ptsToUninit (ab 0) 720 =
      (ptsToUninit (ab 0 + 12#64) 628 ∗
       ptsToUninit (ab 0 + 646#64) 66 ∗
       driftSortU32Pads ab) := by
    have s1 := ptsToUninit_split (ab 0) 12 708 (by omega)
    have s2 := ptsToUninit_split (ab 0 + 12#64) 628 80 (by omega)
    have s3 := ptsToUninit_split (ab 0 + 640#64) 6 74 (by omega)
    have s4 := ptsToUninit_split (ab 0 + 646#64) 66 8 (by omega)
    simp only [BitVec.add_assoc] at s2 s3 s4
    change ptsToUninit (ab 0) (12 + 708) = _
    rw [s1]
    change _ ∗ ptsToUninit (ab 0 + 12#64) (628 + 80) = _
    rw [s2]
    change _ ∗ _ ∗ ptsToUninit (ab 0 + 640#64) (6 + 74) = _
    rw [s3]
    change _ ∗ _ ∗ _ ∗ ptsToUninit (ab 0 + 646#64) (66 + 8) = _
    rw [s4, driftSortU32Pads]
    sep_perm
  rw [hSplit720]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToUninit (ab 0 + 12#64) 628 ∗
    (ptsToUninit (ab 0 + 646#64) 66 ∗ driftSortU32Pads ab ∗
     ptsTo ptr .full (u32ListBytes xs0) ∗ ptsToUninit scratchPtr (4 * scLen))) ?_
  refine ProofLib.V4.uninitBupd_materialize arm64V4Arch.logic (ab 0 + 12#64) 628 _ _ fun bs628 hLen628 => ?_
  change (ptsTo (ab 0 + 12#64) .full bs628 ∗
    (ptsToUninit (ab 0 + 646#64) 66 ∗ driftSortU32Pads ab ∗
     ptsTo ptr .full (u32ListBytes xs0) ∗ ptsToUninit scratchPtr (4 * scLen))) ⊢ _
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToUninit (ab 0 + 646#64) 66 ∗
    (ptsTo (ab 0 + 12#64) .full bs628 ∗ driftSortU32Pads ab ∗
     ptsTo ptr .full (u32ListBytes xs0) ∗ ptsToUninit scratchPtr (4 * scLen))) ?_
  refine ProofLib.V4.uninitBupd_materialize arm64V4Arch.logic (ab 0 + 646#64) 66 _ _ fun powBs hPowLen => ?_
  change (ptsTo (ab 0 + 646#64) .full powBs ∗
    (ptsTo (ab 0 + 12#64) .full bs628 ∗ driftSortU32Pads ab ∗
     ptsTo ptr .full (u32ListBytes xs0) ∗ ptsToUninit scratchPtr (4 * scLen))) ⊢ _
  refine Entails.trans ?_ (ProofLib.V4.uninitBupd_intro arm64V4Arch.logic _)
  -- Decompose `bs628` into `a12` (u32), 12 u64 slots (`a16..a104`), and `runs[66]` (`a112`)
  rw [ptsTo_split_u32_head (ab 0 + 12#64) bs628 (by omega) (by omega)]
  have h16 : (ab 0 + 12#64) + 4#64 = ab 0 + 16#64 := by bv_omega
  rw [h16, ptsTo_split_u64_head (ab 0 + 16#64) _ (by simp [hLen628]) (by simp [hLen628])]
  have h24 : (ab 0 + 16#64) + 8#64 = ab 0 + 24#64 := by bv_omega
  rw [h24, ptsTo_split_u64_head (ab 0 + 24#64) _ (by simp [hLen628]) (by simp [hLen628])]
  have h32 : (ab 0 + 24#64) + 8#64 = ab 0 + 32#64 := by bv_omega
  rw [h32, ptsTo_split_u64_head (ab 0 + 32#64) _ (by simp [hLen628]) (by simp [hLen628])]
  have h40 : (ab 0 + 32#64) + 8#64 = ab 0 + 40#64 := by bv_omega
  rw [h40, ptsTo_split_u64_head (ab 0 + 40#64) _ (by simp [hLen628]) (by simp [hLen628])]
  have h48 : (ab 0 + 40#64) + 8#64 = ab 0 + 48#64 := by bv_omega
  rw [h48, ptsTo_split_u64_head (ab 0 + 48#64) _ (by simp [hLen628]) (by simp [hLen628])]
  have h56 : (ab 0 + 48#64) + 8#64 = ab 0 + 56#64 := by bv_omega
  rw [h56, ptsTo_split_u64_head (ab 0 + 56#64) _ (by simp [hLen628]) (by simp [hLen628])]
  have h64 : (ab 0 + 56#64) + 8#64 = ab 0 + 64#64 := by bv_omega
  rw [h64, ptsTo_split_u64_head (ab 0 + 64#64) _ (by simp [hLen628]) (by simp [hLen628])]
  have h72 : (ab 0 + 64#64) + 8#64 = ab 0 + 72#64 := by bv_omega
  rw [h72, ptsTo_split_u64_head (ab 0 + 72#64) _ (by simp [hLen628]) (by simp [hLen628])]
  have h80 : (ab 0 + 72#64) + 8#64 = ab 0 + 80#64 := by bv_omega
  rw [h80, ptsTo_split_u64_head (ab 0 + 80#64) _ (by simp [hLen628]) (by simp [hLen628])]
  have h88 : (ab 0 + 80#64) + 8#64 = ab 0 + 88#64 := by bv_omega
  rw [h88, ptsTo_split_u64_head (ab 0 + 88#64) _ (by simp [hLen628]) (by simp [hLen628])]
  have h96 : (ab 0 + 88#64) + 8#64 = ab 0 + 96#64 := by bv_omega
  rw [h96, ptsTo_split_u64_head (ab 0 + 96#64) _ (by simp [hLen628]) (by simp [hLen628])]
  have h104 : (ab 0 + 96#64) + 8#64 = ab 0 + 104#64 := by bv_omega
  rw [h104, ptsTo_split_u64_head (ab 0 + 104#64) _ (by simp [hLen628]) (by simp [hLen628])]
  have h112 : (ab 0 + 104#64) + 8#64 = ab 0 + 112#64 := by bv_omega
  rw [h112]
  obtain ⟨runsMem, hRunsLen, hRunsBytes⟩ :=
    u64List_of_bytes 66 _ (by simp [hLen628] : ((((bs628.drop 4).drop 8).drop 8).drop 8 |>.drop 8 |>.drop 8 |>.drop 8 |>.drop 8 |>.drop 8 |>.drop 8 |>.drop 8 |>.drop 8 |>.drop 8).length = 8 * 66)
  rw [← hRunsBytes]
  have hPowU8 : powBs = u8ListBytes powBs := rfl
  rw [hPowU8]
  -- Generalize the 12 initial stack word values cleanly so goals stay tiny!
  generalize word64OfBytesLE (bs628.drop 4) 0 = v16
  generalize word64OfBytesLE ((bs628.drop 4).drop 8) 0 = v24
  generalize word64OfBytesLE (((bs628.drop 4).drop 8).drop 8) 0 = v32
  generalize word64OfBytesLE ((((bs628.drop 4).drop 8).drop 8).drop 8) 0 = v40
  generalize word64OfBytesLE (((((bs628.drop 4).drop 8).drop 8).drop 8).drop 8) 0 = s48
  generalize word64OfBytesLE ((((((bs628.drop 4).drop 8).drop 8).drop 8).drop 8).drop 8) 0 = s56
  generalize word64OfBytesLE (((((((bs628.drop 4).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) 0 = v64
  generalize word64OfBytesLE ((((((((bs628.drop 4).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) 0 = s72
  generalize word64OfBytesLE (((((((((bs628.drop 4).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) 0 = v80
  generalize word64OfBytesLE ((((((((((bs628.drop 4).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) 0 = v88
  generalize word64OfBytesLE (((((((((((bs628.drop 4).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) 0 = s96
  generalize word64OfBytesLE ((((((((((((bs628.drop 4).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) 0 = v104
  -- Step B0: store `eager.truncate 32` at `a12`, store `ptr` at `a80`, check `len0 < 2`
  change _ ⊢ wpBlockTerm (progArch arm64V4Arch .erased _ ext _ (fun o _ => onExit o))
    .erased ext _ driftSortU32_l2 ab
    (fun rets => |==> (midAllocaRes arm64V4Arch.logic driftSortU32_l2.allocas ab ∗
      matchGprList 0 rets (fun _ =>
        ∃ₛ ys : List (BitVec 32),
          ⌜StableSortedByKey BitVec.toNat xs0 ys⌝ ∗
          ptsTo ptr .full (u32ListBytes ys) ∗
          ptsToUninit scratchPtr (4 * scLen))))
    (fun rets => |==> (midAllocaRes arm64V4Arch.logic driftSortU32_l2.allocas ab ∗
      matchGprList 0 rets (fun _ =>
        ∃ₛ ys : List (BitVec 32),
          ⌜StableSortedByKey BitVec.toNat xs0 ys⌝ ∗
          ptsTo ptr .full (u32ListBytes ys) ∗
          ptsToUninit scratchPtr (4 * scLen))))
    (fun o _ => onExit o) 0 _
  have hEnc64 : ∀ (a v : BitVec 64),
      ptsTo a .full (Val.encodeLE .w64 (.int .w64 v)) = ptsToU64 a .full v := fun _ _ => rfl
  have hEnc32 : ∀ (a : BitVec 64) (v : BitVec 32),
      ptsTo a .full (Val.encodeLE .w32 (.int .w32 v)) = ptsToU32 a .full v := fun _ _ => rfl
  prog_enter; prog_pure_n 4; prog_store; prog_pure_n 1; prog_store; prog_pure_n 1
  have hEagTr : (if eager then 1#64 else 0#64).truncate 32 =
      (if eager then 1#32 else 0#32) := by cases eager <;> decide
  rw [hEagTr, hEnc64, hEnc32]
  by_cases hSmall : len0 < 2
  · -- Early return (`len0 < 2`): B0 -> B65!
    have hUlt2 : (BitVec.ofNat 64 len0).ult 2#64 = true := by
      simp [BitVec.ult, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : len0 < 2 ^ 64), hSmall]
    rw [hUlt2]
    dsimp only [wpOps]
    refine wpTerm_condBr_true_arm64 rfl ?_
    dsimp only [envGetList, List.map]
    prog_enter; dsimp only [wpOps]
    refine wpTerm_ret_erased (A := progArch arm64V4Arch .erased _ ext _ (fun o _ => onExit o)) ?_
    dsimp only [envGetList, List.map, matchGprList]
    have hStable : StableSortedByKey BitVec.toNat xs0 xs0 :=
      stableSortedByKey_of_lt_two hSmall
    have hReclaimRaw :
        (driftSortU32Pads ab ∗
         ptsToU32 (ab 0 + 12#64) .full (if eager then 1#32 else 0#32) ∗
         ptsToU64 (ab 0 + 16#64) .full v16 ∗
         ptsToU64 (ab 0 + 24#64) .full v24 ∗
         ptsToU64 (ab 0 + 32#64) .full v32 ∗
         ptsToU64 (ab 0 + 40#64) .full v40 ∗
         ptsToU64 (ab 0 + 64#64) .full v64 ∗
         ptsToU64 (ab 0 + 80#64) .full ptr ∗
         ptsToU64 (ab 0 + 88#64) .full v88 ∗
         ptsToU64 (ab 0 + 104#64) .full v104 ∗
         driftSortU32SpillSlots ab s48 s56 s72 s96 ∗
         ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
         ptsTo (ab 0 + 646#64) .full (u8ListBytes powBs)) ⊢
          |==> midAllocaRes arm64V4Arch.logic driftSortU32_l2.allocas ab := by
      have hUninit112 : ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ⊢ |==> ptsToUninit (ab 0 + 112#64) 528 := by
        simpa only [hRunsLen] using ptsTo_u64List_to_uninit (ab 0 + 112#64) runsMem
      have hUninit646 : ptsTo (ab 0 + 646#64) .full (u8ListBytes powBs) ⊢ |==> ptsToUninit (ab 0 + 646#64) 66 := by
        simpa only [hPowLen] using ptsTo_u8List_to_uninit (ab 0 + 646#64) powBs
      have hStep : ∀ (p q : SepProp), (p ⊢ |==> q) → ∀ (r s : SepProp), (r ⊢ |==> s) →
          (p ∗ r) ⊢ |==> (q ∗ s) := fun _ _ hp _ _ hr =>
        Entails.trans (sepConj_mono hp hr) (bupd_sepConj _ _)
      have hToU64 : ∀ (a v : BitVec 64), ptsToU64 a .full v ⊢ |==> ptsToUninit a 8 := fun a v => by
        simpa only [ptsToU64, leBytes64_len] using ptsTo_uninit_of_full a (Arm64.leBytes64 v)
      have hToU32 : ∀ (a : BitVec 64) (v : BitVec 32), ptsToU32 a .full v ⊢ |==> ptsToUninit a 4 := fun a v => by
        simpa only [ptsToU32, leBytes32_len] using ptsTo_uninit_of_full a (Arm64.leBytes32 v)
      have hComb : (driftSortU32Pads ab ∗
          ptsToU32 (ab 0 + 12#64) .full (if eager then 1#32 else 0#32) ∗
          ptsToU64 (ab 0 + 16#64) .full v16 ∗
          ptsToU64 (ab 0 + 24#64) .full v24 ∗
          ptsToU64 (ab 0 + 32#64) .full v32 ∗
          ptsToU64 (ab 0 + 40#64) .full v40 ∗
          ptsToU64 (ab 0 + 64#64) .full v64 ∗
          ptsToU64 (ab 0 + 80#64) .full ptr ∗
          ptsToU64 (ab 0 + 88#64) .full v88 ∗
          ptsToU64 (ab 0 + 104#64) .full v104 ∗
          driftSortU32SpillSlots ab s48 s56 s72 s96 ∗
          ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
          ptsTo (ab 0 + 646#64) .full (u8ListBytes powBs)) ⊢
          |==> (driftSortU32Pads ab ∗
            ptsToUninit (ab 0 + 12#64) 4 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
            ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 8 ∗
            ptsToUninit (ab 0 + 40#64) 8 ∗ ptsToUninit (ab 0 + 48#64) 8 ∗
            ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
            ptsToUninit (ab 0 + 72#64) 8 ∗ ptsToUninit (ab 0 + 80#64) 8 ∗
            ptsToUninit (ab 0 + 88#64) 8 ∗ ptsToUninit (ab 0 + 96#64) 8 ∗
            ptsToUninit (ab 0 + 104#64) 8 ∗ ptsToUninit (ab 0 + 112#64) 528 ∗
            ptsToUninit (ab 0 + 646#64) 66) := by
        refine Entails.trans (by unfold driftSortU32SpillSlots; sep_perm)
          (hStep _ _ (bupd_intro _) _ _ (hStep _ _ (hToU32 _ (if eager then 1#32 else 0#32)) _ _
            (hStep _ _ (hToU64 _ v16) _ _ (hStep _ _ (hToU64 _ v24) _ _
              (hStep _ _ (hToU64 _ v32) _ _ (hStep _ _ (hToU64 _ v40) _ _
                (hStep _ _ (hToU64 _ s48) _ _ (hStep _ _ (hToU64 _ s56) _ _
                  (hStep _ _ (hToU64 _ v64) _ _ (hStep _ _ (hToU64 _ s72) _ _
                    (hStep _ _ (hToU64 _ ptr) _ _ (hStep _ _ (hToU64 _ v88) _ _
                      (hStep _ _ (hToU64 _ s96) _ _ (hStep _ _ (hToU64 _ v104) _ _
                        (hStep _ _ hUninit112 _ _ hUninit646)))))))))))))))
      refine Entails.trans hComb (bupd_mono ?_)
      have hMerge628 :
          ptsToUninit (ab 0 + 12#64) 628 =
          (ptsToUninit (ab 0 + 12#64) 4 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
           ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 8 ∗
           ptsToUninit (ab 0 + 40#64) 8 ∗ ptsToUninit (ab 0 + 48#64) 8 ∗
           ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
           ptsToUninit (ab 0 + 72#64) 8 ∗ ptsToUninit (ab 0 + 80#64) 8 ∗
           ptsToUninit (ab 0 + 88#64) 8 ∗ ptsToUninit (ab 0 + 96#64) 8 ∗
           ptsToUninit (ab 0 + 104#64) 8 ∗ ptsToUninit (ab 0 + 112#64) 528) := by
        have m1 := ptsToUninit_split (ab 0 + 12#64) 4 624 (by omega)
        have m2 := ptsToUninit_split (ab 0 + 16#64) 8 616 (by omega)
        have m3 := ptsToUninit_split (ab 0 + 24#64) 8 608 (by omega)
        have m4 := ptsToUninit_split (ab 0 + 32#64) 8 600 (by omega)
        have m5 := ptsToUninit_split (ab 0 + 40#64) 8 592 (by omega)
        have m6 := ptsToUninit_split (ab 0 + 48#64) 8 584 (by omega)
        have m7 := ptsToUninit_split (ab 0 + 56#64) 8 576 (by omega)
        have m8 := ptsToUninit_split (ab 0 + 64#64) 8 568 (by omega)
        have m9 := ptsToUninit_split (ab 0 + 72#64) 8 560 (by omega)
        have m10 := ptsToUninit_split (ab 0 + 80#64) 8 552 (by omega)
        have m11 := ptsToUninit_split (ab 0 + 88#64) 8 544 (by omega)
        have m12 := ptsToUninit_split (ab 0 + 96#64) 8 536 (by omega)
        have m13 := ptsToUninit_split (ab 0 + 104#64) 8 528 (by omega)
        simp only [BitVec.add_assoc] at m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13
        change ptsToUninit (ab 0 + 12#64) (4 + 624) = _
        rw [m1]; change _ ∗ ptsToUninit (ab 0 + 16#64) (8 + 616) = _
        rw [m2]; change _ ∗ _ ∗ ptsToUninit (ab 0 + 24#64) (8 + 608) = _
        rw [m3]; change _ ∗ _ ∗ _ ∗ ptsToUninit (ab 0 + 32#64) (8 + 600) = _
        rw [m4]; change _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (ab 0 + 40#64) (8 + 592) = _
        rw [m5]; change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (ab 0 + 48#64) (8 + 584) = _
        rw [m6]; change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (ab 0 + 56#64) (8 + 576) = _
        rw [m7]; change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (ab 0 + 64#64) (8 + 568) = _
        rw [m8]; change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (ab 0 + 72#64) (8 + 560) = _
        rw [m9]; change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (ab 0 + 80#64) (8 + 552) = _
        rw [m10]; change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (ab 0 + 88#64) (8 + 544) = _
        rw [m11]; change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (ab 0 + 96#64) (8 + 536) = _
        rw [m12]; change _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (ab 0 + 104#64) (8 + 528) = _
        rw [m13]; rfl
      rw [hAlloc, midAllocaRes_singleton]
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToUninit (ab 0 + 12#64) 4 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
         ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 8 ∗
         ptsToUninit (ab 0 + 40#64) 8 ∗ ptsToUninit (ab 0 + 48#64) 8 ∗
         ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
         ptsToUninit (ab 0 + 72#64) 8 ∗ ptsToUninit (ab 0 + 80#64) 8 ∗
         ptsToUninit (ab 0 + 88#64) 8 ∗ ptsToUninit (ab 0 + 96#64) 8 ∗
         ptsToUninit (ab 0 + 104#64) 8 ∗ ptsToUninit (ab 0 + 112#64) 528) ∗
        ptsToUninit (ab 0 + 646#64) 66 ∗ driftSortU32Pads ab) ?_
      rw [← hMerge628, ← hSplit720]
      exact pure_sepConj_intro_left hAbBound
        (by change ptsToUninit (ab 0) 720 ⊢ ptsToUninit (ab 0) 720 ∗ emp; rw [sepConj_emp]; exact Entails.rfl)
    refine Entails.trans (by unfold driftSortU32SpillSlots; sep_perm : _ ⊢
      (driftSortU32Pads ab ∗
       ptsToU32 (ab 0 + 12#64) .full (if eager then 1#32 else 0#32) ∗
       ptsToU64 (ab 0 + 16#64) .full v16 ∗
       ptsToU64 (ab 0 + 24#64) .full v24 ∗
       ptsToU64 (ab 0 + 32#64) .full v32 ∗
       ptsToU64 (ab 0 + 40#64) .full v40 ∗
       ptsToU64 (ab 0 + 64#64) .full v64 ∗
       ptsToU64 (ab 0 + 80#64) .full ptr ∗
       ptsToU64 (ab 0 + 88#64) .full v88 ∗
       ptsToU64 (ab 0 + 104#64) .full v104 ∗
       driftSortU32SpillSlots ab s48 s56 s72 s96 ∗
       ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
       ptsTo (ab 0 + 646#64) .full (u8ListBytes powBs)) ∗
      (ptsTo ptr .full (u32ListBytes xs0) ∗ ptsToUninit scratchPtr (4 * scLen))) ?_
    refine Entails.trans (sepConj_mono hReclaimRaw (bupd_intro _)) ?_
    refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
    refine sepConj_mono (Entails.refl _) ?_
    exact Entails.trans (pure_sepConj_intro_left hStable (Entails.refl _))
      (sepExists_intro (Φ := fun ys => ⌜StableSortedByKey BitVec.toNat xs0 ys⌝ ∗
        ptsTo ptr .full (u32ListBytes ys) ∗ ptsToUninit scratchPtr (4 * scLen)) xs0)
  · -- `2 ≤ len0`: B0 -> B1 -> (B2 | B3) -> B4 -> B5!
    have hLen2 : 2 ≤ len0 := by omega
    have hUlt2 : (BitVec.ofNat 64 len0).ult 2#64 = false := by
      simp [BitVec.ult, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : len0 < 2 ^ 64)]; omega
    rw [hUlt2]
    dsimp only [wpOps]
    refine wpTerm_condBr_false_arm64 rfl ?_
    dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    -- Step B1: store `scLen` (`a104`), `scratchPtr` (`a88`), `scale` (`a16`), check `4096 < len0`
    prog_enter; prog_pure_n 7; prog_store; prog_pure_n 1; prog_store; prog_pure_n 7; prog_store; prog_pure_n 1
    rw [hEnc64, hEnc64, hEnc64]
    have hUdivEq : ProofLib.V4.evalBinOp .udiv .w64 0x4000000000000000#64 (BitVec.ofNat 64 xs0.length) =
        0x4000000000000000#64 / BitVec.ofNat 64 xs0.length := by
      simp only [ProofLib.V4.evalBinOp]
      simp only [BitVec.toNat_ofNat]
      split
      · rename_i h0
        rw [beq_iff_eq] at h0
        change xs0.length % 2 ^ 64 = 0 at h0
        rw [Nat.mod_eq_of_lt (by omega : xs0.length < 2 ^ 64)] at h0
        omega
      · rfl
    have hScaleVal :
        (if ((0x4000000000000000#64 / BitVec.ofNat 64 xs0.length) *
             BitVec.ofNat 64 xs0.length == 0x4000000000000000#64) = true
         then 0x4000000000000000#64 / BitVec.ofNat 64 xs0.length
         else 0x4000000000000000#64 / BitVec.ofNat 64 xs0.length + 1#64) =
        BitVec.ofNat 64 ((2 ^ 62 + xs0.length - 1) / xs0.length) := by
      have hPs := powersort_scale_eq (len := xs0.length) (by omega) (by omega)
      dsimp only at hPs
      cases hEq : ((0x4000000000000000#64 / BitVec.ofNat 64 xs0.length) *
          BitVec.ofNat 64 xs0.length == 0x4000000000000000#64)
      · simpa only [hEq, ↓reduceIte, Bool.false_eq_true] using hPs
      · simpa only [hEq, ↓reduceIte, Bool.true_eq_false] using hPs
    rw [hUdivEq, hScaleVal]
    -- Shared B4 continuation for any `minGood` (`1 ≤ minGood ≤ scLen`)
    have hB4 : ∀ (minGood : Nat), 1 ≤ minGood → minGood ≤ scLen →
        (driftSortU32Pads ab ∗
         ptsToU32 (ab 0 + 12#64) .full (if eager then 1#32 else 0#32) ∗
         ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 ((2 ^ 62 + len0 - 1) / len0)) ∗
         ptsToU64 (ab 0 + 24#64) .full v24 ∗
         ptsToU64 (ab 0 + 32#64) .full v32 ∗
         ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 minGood) ∗
         ptsToU64 (ab 0 + 64#64) .full v64 ∗
         ptsToU64 (ab 0 + 80#64) .full ptr ∗
         ptsToU64 (ab 0 + 88#64) .full scratchPtr ∗
         ptsToU64 (ab 0 + 104#64) .full (BitVec.ofNat 64 scLen) ∗
         driftSortU32SpillSlots ab s48 s56 s72 s96 ∗
         ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
         ptsTo (ab 0 + 646#64) .full (u8ListBytes powBs) ∗
         ptsTo ptr .full (u32ListBytes xs0) ∗
         ptsToUninit scratchPtr (4 * scLen)) ⊢
          wpBlockTerm (progArch arm64V4Arch .erased
              (MidProg.add MidProg.empty 99 { fn := driftSortU32_l2, cc := 0 }) ext
              { tlsBase := 0#64 } (fun o _ => onExit o)) .erased
            ext { tlsBase := 0#64 } driftSortU32_l2 ab
            (fun rets => |==> (midAllocaRes arm64V4Arch.logic driftSortU32_l2.allocas ab ∗
              matchGprList 0 rets (fun _ =>
                ∃ₛ ys : List (BitVec 32),
                  ⌜StableSortedByKey BitVec.toNat xs0 ys⌝ ∗
                  ptsTo ptr .full (u32ListBytes ys) ∗
                  ptsToUninit scratchPtr (4 * scLen))))
            (fun rets => |==> (midAllocaRes arm64V4Arch.logic driftSortU32_l2.allocas ab ∗
              matchGprList 0 rets (fun _ =>
                ∃ₛ ys : List (BitVec 32),
                  ⌜StableSortedByKey BitVec.toNat xs0 ys⌝ ∗
                  ptsTo ptr .full (u32ListBytes ys) ∗
                  ptsToUninit scratchPtr (4 * scLen))))
            (fun o _ => onExit o) 4
            [.int .w64 (BitVec.ofNat 64 scLen),
             .int .w64 (ab 0 + 720#64),
             .int .w64 (BitVec.ofNat 64 len0),
             .int .w64 cmpPtr] := by
      intro minGood hMin1 hMinLe
      prog_enter; prog_pure_n 1; prog_load; prog_pure_n 4; prog_store
      prog_pure_n 3; prog_store; prog_pure_n 2
      prog_store; prog_pure_n 2
      rw [hEnc64, hEnc64, hEnc64]
      have hNotEof : (BitVec.ofNat 64 len0).ule 0#64 = false := by
        simp [BitVec.ule, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : len0 < 2 ^ 64)]; omega
      rw [hNotEof]
      dsimp only [wpOps]
      refine wpTerm_condBr_false_arm64 rfl ?_
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      refine Entails.trans ?_
        (wpBlockTerm_mono
          (progArch arm64V4Arch .erased
            (MidProg.add MidProg.empty 99 { fn := driftSortU32_l2, cc := 0 }) ext
            { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased ext { tlsBase := 0#64 } driftSortU32_l2 ab
          (post1 := driftSortU32RetPost ab ptr scratchPtr scLen xs0)
          (tailPost1 := fun _ => ⌜False⌝)
          (fun rets => by cases rets <;> exact Entails.rfl)
          (fun _ => pure_elim False.elim)
          (fun _ _ h => h) 5 _)
      refine Entails.trans (by unfold driftSortU32FixedSlots; sep_perm)
        (driftSortU32_b5_init hExt ptr scratchPtr cmpPtr s48 s56 s72 s96
          scLen minGood runsMem powBs xs0 hRunsLen hPowLen rfl hLen2 hLen0
          hMin1 hMinLe hScLo hScHi hAbBound)
    by_cases hLarge : 4096 < len0
    · -- `4096 < len0`: B1 -> B3 (call `sqrt_approx(len0)`) -> B4!
      have hUgt : (4096#64 : BitVec 64).ult (BitVec.ofNat 64 len0) = true := by
        simp [BitVec.ult, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : len0 < 2 ^ 64), hLarge]
      rw [hUgt]
      dsimp only [wpOps]
      refine wpTerm_condBr_true_arm64 rfl ?_
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      prog_enter; prog_pure_n 2
      refine wpProgOps_call_ext_gpr1 hExt.hNone0 hExt.hSqrt
        (xs := [BitVec.ofNat 64 len0])
        (F := driftSortU32Pads ab ∗
              ptsToU32 (ab 0 + 12#64) .full (if eager then 1#32 else 0#32) ∗
              ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 ((2 ^ 62 + len0 - 1) / len0)) ∗
              ptsToU64 (ab 0 + 24#64) .full v24 ∗
              ptsToU64 (ab 0 + 32#64) .full v32 ∗
              ptsToU64 (ab 0 + 40#64) .full v40 ∗
              ptsToU64 (ab 0 + 64#64) .full v64 ∗
              ptsToU64 (ab 0 + 80#64) .full ptr ∗
              ptsToU64 (ab 0 + 88#64) .full scratchPtr ∗
              ptsToU64 (ab 0 + 104#64) .full (BitVec.ofNat 64 scLen) ∗
              driftSortU32SpillSlots ab s48 s56 s72 s96 ∗
              ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
              ptsTo (ab 0 + 646#64) .full (u8ListBytes powBs) ∗
              ptsTo ptr .full (u32ListBytes xs0) ∗
              ptsToUninit scratchPtr (4 * scLen))
        (by rfl) rfl ?_ ?_
      · simp only [CallSpec.ofAbiSpec, sqrtApproxSpec, emp_sepConj]
        unfold driftSortU32SpillSlots; sep_perm
      · intro r0
        simp only [CallSpec.ofAbiSpec, sqrtApproxSpec, CallSig.c, List.map]
        refine pure_sep_elim fun hR0Eq => ?_
        have hR0Eq' : r0 = Pure.sqrtApprox (BitVec.ofNat 64 len0) := hR0Eq
        prog_pure_n 1; prog_load; prog_pure_n 1; prog_store
        rw [hEnc64]
        dsimp only [wpOps]
        refine wpTerm_br_arm64 ?_
        dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD]
        have hBnds := Pure.sqrtApprox_bounds (BitVec.ofNat 64 len0)
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hLarge)
        rw [← hR0Eq'] at hBnds
        have hLenToNat : (BitVec.ofNat 64 len0).toNat = len0 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [hLenToNat] at hBnds
        have hR0OfNat : r0 = BitVec.ofNat 64 r0.toNat := by simp
        rw [hR0OfNat]
        refine Entails.trans (by sep_perm)
          (hB4 r0.toNat hBnds.1 (by have := Nat.le_max_left (len0 - len0 / 2) 48; omega))
    · -- `len0 ≤ 4096`: B1 -> B2 (`min (len0 - len0/2) 64`) -> B4!
      have hUgt : (4096#64 : BitVec 64).ult (BitVec.ofNat 64 len0) = false := by
        simp [BitVec.ult, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : len0 < 2 ^ 64)]; omega
      rw [hUgt]
      dsimp only [wpOps]
      refine wpTerm_condBr_false_arm64 rfl ?_
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      prog_enter; prog_pure_n 8; prog_store
      rw [hEnc64]
      dsimp only [wpOps]
      refine wpTerm_br_arm64 ?_
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      have hMinSmall := minGood_small_eq hLen2 (by omega : len0 ≤ 4096)
      dsimp only at hMinSmall
      rw [hMinSmall]
      refine Entails.trans (by unfold driftSortU32SpillSlots; sep_perm)
        (hB4 (min (len0 - len0 / 2) 64) (by omega)
          (by have := Nat.le_max_left (len0 - len0 / 2) 48; omega))

/-! ## 8. V5 Linking & Public Exports (`eager = true` and `eager = false`) -/

private theorem driftsortMedian3Depth_mono : ∀ {n m : Nat}, n ≤ m →
    Pure.Driftsort.driftsortMedian3Depth n ≤ Pure.Driftsort.driftsortMedian3Depth m := by
  intro n m hle
  induction n using Nat.strongRecOn generalizing m with
  | ind n ih =>
    unfold Pure.Driftsort.driftsortMedian3Depth
    dsimp only
    split
    · split <;> omega
    · split
      · omega
      · have hsub := ih (n / 8) (by omega) (by omega : n / 8 ≤ m / 8)
        omega

private theorem driftQuicksortU32StackNeed_mono {l1 l2 n1 n2 mcs : Nat}
    (hl : l1 ≤ l2) (hn : n1 ≤ n2) :
    driftQuicksortU32StackNeed l1 n1 mcs ≤ driftQuicksortU32StackNeed l2 n2 mcs := by
  unfold driftQuicksortU32StackNeed median3StackNeed
  have hm := driftsortMedian3Depth_mono (Nat.div_le_div_right (c := 8) hn)
  omega

/-- Canonical `FnSpecAt` proof for `core::slice::sort::stable::drift::sort<u32/char>` with `eager = true`.
    Requires ONLY `sqrtApproxSpec`, `driftQuicksortSmallU32Spec`, and `ipnsortMemcpySpec`! -/
public theorem ruststd_drift_sort_u32_eager_canon_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (xs : List (BitVec 32)) (scLen mcs : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded driftSortU32CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded driftSortU32CanonAtom pl)
    (hSqrt : AbiCallOk onExit (pl.resolveTarget (.sym driftSymSqrtApprox false) 0) ctx sqrtApproxSpec .sysv)
    (hQsortSmall : ∀ (ys : List (BitVec 32)) (sc : Nat),
      ys.length ≤ 32 → (2 ≤ ys.length → ys.length + 16 ≤ sc) → 4 * sc ≤ 2 ^ 63 →
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymQuicksort false) 0)
        (driftQuicksortSmallU32Spec ys sc driftQuicksortSmallU32StackNeed))
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymMemcpy false) 0)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr driftSortU32CanonAtom.id)
      (driftSortU32Spec xs scLen true (driftSortEagerU32StackNeed mcs)) := by
  let maxCallee : Nat := max driftQuicksortSmallU32StackNeed mcs
  let stackOf : SymId → Nat
    | 0 => 0
    | 1 => driftQuicksortSmallU32StackNeed
    | 2 => mcs
    | 99 => 816 + maxCallee
    | _ => 0
  let symAddr : SymId → BitVec 64
    | 0 => pl.resolveTarget (.sym driftSymSqrtApprox false) 0
    | 1 => pl.resolveTarget (.sym driftSymQuicksort false) 0
    | 2 => pl.resolveTarget (.sym driftSymMemcpy false) 0
    | 99 => pl.atomAddr driftSortU32CanonAtom.id
    | _ => 0#64
  let calls : SymId → CallConvId → V4CallSpec SepProp → Prop := fun s cId sp =>
    (s = 0 ∧ cId = 1 ∧ sp = V4CallSpec.ofCallSpecExact 1 1 1
      (CallSpec.ofAbiSpec (CallSig.c 1 1 0 .sysv) sqrtApproxSpec)) ∨
    (s = 1 ∧ cId = 2 ∧ ∃ ys sc, ys.length ≤ 32 ∧ (2 ≤ ys.length → ys.length + 16 ≤ sc) ∧
      4 * sc ≤ 2 ^ 63 ∧
      sp = V4CallSpec.ofCallSpecExact 2 7 0
        (driftQuicksortSmallU32Spec ys sc driftQuicksortSmallU32StackNeed)) ∨
    (s = 2 ∧ cId = 3 ∧ ∃ dq dstBs srcBs,
      sp = V4CallSpec.ofCallSpecExact 3 3 0 (ipnsortMemcpySpec dq dstBs srcBs mcs))
  let ext : Arm64EnvCtx := {
    symAddr := symAddr
    calls := calls
    callsInd := fun _ _ _ => False
    callConvs := driftSortU32_ccTable
  }
  have hSqrtFn : ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymSqrtApprox false) 0)
      (CallSpec.ofAbiSpec (CallSig.c 1 1 0 .sysv) sqrtApproxSpec) :=
    fnSpecAt_of_abiCallOk_ofAbiSpec (CallSig.c 1 1 0 .sysv) hSqrt
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    intro s cId c sig sp hCall hLook hSig
    rcases hCall with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, ys, sc, h1, h2, h3, rfl⟩ | ⟨rfl, rfl, dq, dstBs, srcBs, rfl⟩
    · have hc : c = aapcs64CallConv 1 1 0 0 false := Option.some.inj (hLook.symm.trans rfl)
      subst hc
      have hsig' : sig = CallSig.c 1 1 0 .sysv := Option.some.inj (hSig.symm.trans rfl)
      subst hsig'
      exact fnSpecAt_ofCallSpecExact (sn := 0) (stackNeed := 0) rfl (Nat.le_refl _) hSqrtFn
    · have hc : c = aapcs64CallConv 7 0 0 0 false := Option.some.inj (hLook.symm.trans rfl)
      subst hc
      have hsig' : sig = CallSig.c 7 0 driftQuicksortSmallU32StackNeed .sysv := Option.some.inj (hSig.symm.trans rfl)
      subst hsig'
      exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _) (hQsortSmall ys sc h1 h2 h3)
    · have hc : c = aapcs64CallConv 3 0 0 0 false := Option.some.inj (hLook.symm.trans rfl)
      subst hc
      have hsig' : sig = CallSig.c 3 0 mcs .sysv := Option.some.inj (hSig.symm.trans rfl)
      subst hsig'
      exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _) (hMemcpy dq dstBs srcBs)
  have hExtHyps : DriftSortU32ExtHyps
      (MidProg.add MidProg.empty 99 { fn := driftSortU32_l2, cc := 0 })
      ext true xs.length mcs driftQuicksortSmallU32StackNeed :=
    ⟨by simp [MidProg.add], by simp [MidProg.add], by simp [MidProg.add],
     Or.inl ⟨rfl, rfl, rfl⟩,
     fun ys sc h1 h2 h3 => Or.inr (Or.inl ⟨rfl, rfl, ys, sc, h1, h2, h3, rfl⟩),
     fun h => Bool.noConfusion h,
     fun dq dstBs srcBs => Or.inr (Or.inr ⟨rfl, rfl, dq, dstBs, srcBs, rfl⟩)⟩
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr (sym := 99) (ccId := 0) (nArgs := 6) (nRets := 0)
    (sn := driftSortEagerU32StackNeed mcs) (fn := driftSortU32_l2)
    hExtSound (by rfl) (by rfl) (by simp [stackOf, maxCallee, driftSortEagerU32StackNeed])
    (fun envCtx hSymAddr _ hConvs hCalls => by
      have hL := driftSortU32_lowerSoundWith onExit pl ctx envCtx maxCallee
        (fun d => stackOf d.sym) hCode hVen
        (by
          intro d hd
          simp only [driftSortU32_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl <;> simp [stackOf, maxCallee] <;> omega)
        (fun desc calleeCc sig sp hMem hLook hSig hCall => by
          simp only [driftSortU32_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl | rfl
          · exact ⟨rfl, by
              have hFn := hCalls 0 1 calleeCc sig sp hLook hSig hCall
              simpa [ext, symAddr, driftSymSqrtApprox] using hFn⟩
          · exact ⟨rfl, by
              have hFn := hCalls 1 2 calleeCc sig sp hLook hSig hCall
              simpa [ext, symAddr, driftSymQuicksort] using hFn⟩
          · exact ⟨rfl, by
              have hFn := hCalls 2 3 calleeCc sig sp hLook hSig hCall
              simpa [ext, symAddr, driftSymMemcpy] using hFn⟩)
      exact hL.forget)
    (driftSortU32_wp_body xs hExtHyps)

/-- Atom-matched `FnSpecAt` proof for `core::slice::sort::stable::drift::sort<u32/char>` with `eager = true`.
    Requires ONLY `sqrtApproxSpec`, `driftQuicksortSmallU32Spec`, and `ipnsortMemcpySpec`! -/
public theorem ruststd_drift_sort_u32_eager_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftSortTargets)
    (xs : List (BitVec 32)) (scLen mcs : Nat)
    (hMatch : isDriftSortU32Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hSqrt : AbiCallOk onExit (pl.resolveTarget t.sqrtApproxTarget 0) ctx sqrtApproxSpec .sysv)
    (hQsortSmall : ∀ (ys : List (BitVec 32)) (sc : Nat),
      ys.length ≤ 32 → (2 ≤ ys.length → ys.length + 16 ≤ sc) → 4 * sc ≤ 2 ^ 63 →
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.quicksortTarget 0)
        (driftQuicksortSmallU32Spec ys sc driftQuicksortSmallU32StackNeed))
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.memcpyTarget 0)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (driftSortU32Spec xs scLen true (driftSortEagerU32StackNeed mcs)) := by
  let pl' := driftPullPlacementTarget pl canonDriftSortU32AtomId atom.id t.symMap
  have hRes := ruststd_drift_sort_u32_eager_canon_fnSpecAt (pl := pl') xs scLen mcs
    (Entails.trans hCode (codeAtomLoaded_of_isDriftSortU32Atom hMatch))
    (Entails.trans hVen (atomVeneersLoaded_of_isDriftSortU32Atom hMatch))
    (by simpa [pl', DriftSortTargets.symMap, driftSymSqrtApprox] using hSqrt)
    (fun ys sc h1 h2 h3 => by
      simpa [pl', DriftSortTargets.symMap, driftSymQuicksort, driftSymSqrtApprox] using
        hQsortSmall ys sc h1 h2 h3)
    (fun dq dstBs srcBs => by
      simpa [pl', DriftSortTargets.symMap, driftSymMemcpy, driftSymQuicksort, driftSymSqrtApprox] using
        hMemcpy dq dstBs srcBs)
  have hId : driftSortU32CanonAtom.id = canonDriftSortU32AtomId := rfl
  rw [hId, driftPullPlacementTarget_atomAddr_self] at hRes
  exact hRes

/-- Atom-matched `AbiCallOk` export for `core::slice::sort::stable::drift::sort<u32/char>` with `eager = true`. -/
public theorem ruststd_drift_sort_u32_eager_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftSortTargets)
    (xs : List (BitVec 32)) (scLen mcs : Nat)
    (hMatch : isDriftSortU32Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hSqrt : AbiCallOk onExit (pl.resolveTarget t.sqrtApproxTarget 0) ctx sqrtApproxSpec .sysv)
    (hQsortSmall : ∀ (ys : List (BitVec 32)) (sc : Nat),
      ys.length ≤ 32 → (2 ≤ ys.length → ys.length + 16 ≤ sc) → 4 * sc ≤ 2 ^ 63 →
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.quicksortTarget 0)
        (driftQuicksortSmallU32Spec ys sc driftQuicksortSmallU32StackNeed))
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.memcpyTarget 0)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (driftSortU32Spec xs scLen true (driftSortEagerU32StackNeed mcs)).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt (ruststd_drift_sort_u32_eager_fnSpecAt atom t xs scLen mcs
    hMatch hCode hVen hSqrt hQsortSmall hMemcpy)

/-- Canonical `FnSpecAt` proof for `core::slice::sort::stable::drift::sort<u32/char>` with `eager = false`. -/
public theorem ruststd_drift_sort_u32_lazy_canon_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (xs : List (BitVec 32)) (scLen mcs : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded driftSortU32CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded driftSortU32CanonAtom pl)
    (hSqrt : AbiCallOk onExit (pl.resolveTarget (.sym driftSymSqrtApprox false) 0) ctx sqrtApproxSpec .sysv)
    (hQsortSmall : ∀ (ys : List (BitVec 32)) (sc : Nat),
      ys.length ≤ 32 → (2 ≤ ys.length → ys.length + 16 ≤ sc) → 4 * sc ≤ 2 ^ 63 →
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymQuicksort false) 0)
        (driftQuicksortSmallU32Spec ys sc driftQuicksortSmallU32StackNeed))
    (hQsort : ∀ (ys : List (BitVec 32)) (sc limit : Nat),
      ys.length ≤ xs.length → limit ≤ driftsortQsortMaxLimit xs.length →
      ys.length < 2 ^ 30 → max ys.length 48 ≤ sc → 4 * sc ≤ 2 ^ 63 →
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymQuicksort false) 0)
        (driftQuicksortU32Spec ys sc none limit (driftQuicksortU32StackNeed limit ys.length mcs)))
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymMemcpy false) 0)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr driftSortU32CanonAtom.id)
      (driftSortU32Spec xs scLen false (driftSortU32StackNeed false xs.length mcs)) := by
  let qsortStack : Nat := driftQuicksortU32StackNeed (driftsortQsortMaxLimit xs.length) xs.length mcs
  have hSmallLeQ : driftQuicksortSmallU32StackNeed ≤ qsortStack := by
    simp only [qsortStack, driftQuicksortU32StackNeed, driftSortEagerU32StackNeed,
      driftQuicksortSmallU32StackNeed]; omega
  have hMcsLeQ : mcs ≤ qsortStack := by
    simp only [qsortStack, driftQuicksortU32StackNeed, driftSortEagerU32StackNeed]; omega
  let stackOf : SymId → Nat
    | 0 => 0
    | 1 => qsortStack
    | 2 => mcs
    | 99 => 816 + qsortStack
    | _ => 0
  let symAddr : SymId → BitVec 64
    | 0 => pl.resolveTarget (.sym driftSymSqrtApprox false) 0
    | 1 => pl.resolveTarget (.sym driftSymQuicksort false) 0
    | 2 => pl.resolveTarget (.sym driftSymMemcpy false) 0
    | 99 => pl.atomAddr driftSortU32CanonAtom.id
    | _ => 0#64
  let calls : SymId → CallConvId → V4CallSpec SepProp → Prop := fun s cId sp =>
    (s = 0 ∧ cId = 1 ∧ sp = V4CallSpec.ofCallSpecExact 1 1 1
      (CallSpec.ofAbiSpec (CallSig.c 1 1 0 .sysv) sqrtApproxSpec)) ∨
    (s = 1 ∧ cId = 2 ∧ ∃ ys sc, ys.length ≤ 32 ∧ (2 ≤ ys.length → ys.length + 16 ≤ sc) ∧
      4 * sc ≤ 2 ^ 63 ∧
      sp = V4CallSpec.ofCallSpecExact 2 7 0
        (driftQuicksortSmallU32Spec ys sc driftQuicksortSmallU32StackNeed)) ∨
    (s = 1 ∧ cId = 2 ∧ ∃ ys sc limit, ys.length ≤ xs.length ∧
      limit ≤ driftsortQsortMaxLimit xs.length ∧
      ys.length < 2 ^ 30 ∧ max ys.length 48 ≤ sc ∧ 4 * sc ≤ 2 ^ 63 ∧
      sp = V4CallSpec.ofCallSpecExact 2 7 0
        (driftQuicksortU32Spec ys sc none limit qsortStack)) ∨
    (s = 2 ∧ cId = 3 ∧ ∃ dq dstBs srcBs,
      sp = V4CallSpec.ofCallSpecExact 3 3 0 (ipnsortMemcpySpec dq dstBs srcBs mcs))
  let ext : Arm64EnvCtx := {
    symAddr := symAddr
    calls := calls
    callsInd := fun _ _ _ => False
    callConvs := driftSortU32_ccTable
  }
  have hSqrtFn : ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymSqrtApprox false) 0)
      (CallSpec.ofAbiSpec (CallSig.c 1 1 0 .sysv) sqrtApproxSpec) :=
    fnSpecAt_of_abiCallOk_ofAbiSpec (CallSig.c 1 1 0 .sysv) hSqrt
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    intro s cId c sig sp hCall hLook hSig
    rcases hCall with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, ys, sc, h1, h2, h3, rfl⟩ |
      ⟨rfl, rfl, ys, sc, limit, h1, h2, h3, h4, h5, rfl⟩ | ⟨rfl, rfl, dq, dstBs, srcBs, rfl⟩
    · have hc : c = aapcs64CallConv 1 1 0 0 false := Option.some.inj (hLook.symm.trans rfl)
      subst hc
      have hsig' : sig = CallSig.c 1 1 0 .sysv := Option.some.inj (hSig.symm.trans rfl)
      subst hsig'
      exact fnSpecAt_ofCallSpecExact (sn := 0) (stackNeed := 0) rfl (Nat.le_refl _) hSqrtFn
    · have hc : c = aapcs64CallConv 7 0 0 0 false := Option.some.inj (hLook.symm.trans rfl)
      subst hc
      have hsig' : sig = CallSig.c 7 0 qsortStack .sysv := Option.some.inj (hSig.symm.trans rfl)
      subst hsig'
      exact fnSpecAt_ofCallSpecExact rfl hSmallLeQ (hQsortSmall ys sc h1 h2 h3)
    · have hc : c = aapcs64CallConv 7 0 0 0 false := Option.some.inj (hLook.symm.trans rfl)
      subst hc
      have hsig' : sig = CallSig.c 7 0 qsortStack .sysv := Option.some.inj (hSig.symm.trans rfl)
      subst hsig'
      have hQMono : ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymQuicksort false) 0)
          (driftQuicksortU32Spec ys sc none limit qsortStack) :=
        Entails.trans (hQsort ys sc limit h1 h2 h3 h4 h5)
          (fnSpecAt_mono (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
            (driftQuicksortU32StackNeed_mono h2 h1) rfl rfl rfl)
      exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _) hQMono
    · have hc : c = aapcs64CallConv 3 0 0 0 false := Option.some.inj (hLook.symm.trans rfl)
      subst hc
      have hsig' : sig = CallSig.c 3 0 mcs .sysv := Option.some.inj (hSig.symm.trans rfl)
      subst hsig'
      exact fnSpecAt_ofCallSpecExact rfl (Nat.le_refl _) (hMemcpy dq dstBs srcBs)
  have hExtHyps : DriftSortU32ExtHyps
      (MidProg.add MidProg.empty 99 { fn := driftSortU32_l2, cc := 0 })
      ext false xs.length mcs qsortStack :=
    ⟨by simp [MidProg.add], by simp [MidProg.add], by simp [MidProg.add],
     Or.inl ⟨rfl, rfl, rfl⟩,
     fun ys sc h1 h2 h3 => Or.inr (Or.inl ⟨rfl, rfl, ys, sc, h1, h2, h3, rfl⟩),
     fun _ ys sc limit h1 h2 h3 h4 h5 =>
       Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ys, sc, limit, h1, h2, h3, h4, h5, rfl⟩)),
     fun dq dstBs srcBs => Or.inr (Or.inr (Or.inr ⟨rfl, rfl, dq, dstBs, srcBs, rfl⟩))⟩
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr (sym := 99) (ccId := 0) (nArgs := 6) (nRets := 0)
    (sn := driftSortU32StackNeed false xs.length mcs) (fn := driftSortU32_l2)
    hExtSound (by rfl) (by rfl) (by simp [stackOf, qsortStack, driftSortU32StackNeed])
    (fun envCtx hSymAddr _ hConvs hCalls => by
      have hL := driftSortU32_lowerSoundWith onExit pl ctx envCtx qsortStack
        (fun d => stackOf d.sym) hCode hVen
        (by
          intro d hd
          simp only [driftSortU32_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl
          · simp [stackOf]
          · simp [stackOf]
          · simpa [stackOf] using hMcsLeQ)
        (fun desc calleeCc sig sp hMem hLook hSig hCall => by
          simp only [driftSortU32_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl | rfl
          · exact ⟨rfl, by
              have hFn := hCalls 0 1 calleeCc sig sp hLook hSig hCall
              simpa [ext, symAddr, driftSymSqrtApprox] using hFn⟩
          · exact ⟨rfl, by
              have hFn := hCalls 1 2 calleeCc sig sp hLook hSig hCall
              simpa [ext, symAddr, driftSymQuicksort] using hFn⟩
          · exact ⟨rfl, by
              have hFn := hCalls 2 3 calleeCc sig sp hLook hSig hCall
              simpa [ext, symAddr, driftSymMemcpy] using hFn⟩)
      exact hL.forget)
    (driftSortU32_wp_body xs hExtHyps)

/-- Atom-matched `FnSpecAt` proof for `core::slice::sort::stable::drift::sort<u32/char>` with `eager = false`. -/
public theorem ruststd_drift_sort_u32_lazy_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftSortTargets)
    (xs : List (BitVec 32)) (scLen mcs : Nat)
    (hMatch : isDriftSortU32Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hSqrt : AbiCallOk onExit (pl.resolveTarget t.sqrtApproxTarget 0) ctx sqrtApproxSpec .sysv)
    (hQsortSmall : ∀ (ys : List (BitVec 32)) (sc : Nat),
      ys.length ≤ 32 → (2 ≤ ys.length → ys.length + 16 ≤ sc) → 4 * sc ≤ 2 ^ 63 →
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.quicksortTarget 0)
        (driftQuicksortSmallU32Spec ys sc driftQuicksortSmallU32StackNeed))
    (hQsort : ∀ (ys : List (BitVec 32)) (sc limit : Nat),
      ys.length ≤ xs.length → limit ≤ driftsortQsortMaxLimit xs.length →
      ys.length < 2 ^ 30 → max ys.length 48 ≤ sc → 4 * sc ≤ 2 ^ 63 →
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.quicksortTarget 0)
        (driftQuicksortU32Spec ys sc none limit (driftQuicksortU32StackNeed limit ys.length mcs)))
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.memcpyTarget 0)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (driftSortU32Spec xs scLen false (driftSortU32StackNeed false xs.length mcs)) := by
  let pl' := driftPullPlacementTarget pl canonDriftSortU32AtomId atom.id t.symMap
  have hRes := ruststd_drift_sort_u32_lazy_canon_fnSpecAt (pl := pl') xs scLen mcs
    (Entails.trans hCode (codeAtomLoaded_of_isDriftSortU32Atom hMatch))
    (Entails.trans hVen (atomVeneersLoaded_of_isDriftSortU32Atom hMatch))
    (by simpa [pl', DriftSortTargets.symMap, driftSymSqrtApprox] using hSqrt)
    (fun ys sc h1 h2 h3 => by
      simpa [pl', DriftSortTargets.symMap, driftSymQuicksort, driftSymSqrtApprox] using
        hQsortSmall ys sc h1 h2 h3)
    (fun ys sc limit h1 h2 h3 h4 h5 => by
      simpa [pl', DriftSortTargets.symMap, driftSymQuicksort, driftSymSqrtApprox] using
        hQsort ys sc limit h1 h2 h3 h4 h5)
    (fun dq dstBs srcBs => by
      simpa [pl', DriftSortTargets.symMap, driftSymMemcpy, driftSymQuicksort, driftSymSqrtApprox] using
        hMemcpy dq dstBs srcBs)
  have hId : driftSortU32CanonAtom.id = canonDriftSortU32AtomId := rfl
  rw [hId, driftPullPlacementTarget_atomAddr_self] at hRes
  exact hRes

/-- Atom-matched `AbiCallOk` export for `core::slice::sort::stable::drift::sort<u32/char>` with `eager = false`. -/
public theorem ruststd_drift_sort_u32_lazy_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftSortTargets)
    (xs : List (BitVec 32)) (scLen mcs : Nat)
    (hMatch : isDriftSortU32Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hSqrt : AbiCallOk onExit (pl.resolveTarget t.sqrtApproxTarget 0) ctx sqrtApproxSpec .sysv)
    (hQsortSmall : ∀ (ys : List (BitVec 32)) (sc : Nat),
      ys.length ≤ 32 → (2 ≤ ys.length → ys.length + 16 ≤ sc) → 4 * sc ≤ 2 ^ 63 →
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.quicksortTarget 0)
        (driftQuicksortSmallU32Spec ys sc driftQuicksortSmallU32StackNeed))
    (hQsort : ∀ (ys : List (BitVec 32)) (sc limit : Nat),
      ys.length ≤ xs.length → limit ≤ driftsortQsortMaxLimit xs.length →
      ys.length < 2 ^ 30 → max ys.length 48 ≤ sc → 4 * sc ≤ 2 ^ 63 →
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.quicksortTarget 0)
        (driftQuicksortU32Spec ys sc none limit (driftQuicksortU32StackNeed limit ys.length mcs)))
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget t.memcpyTarget 0)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (driftSortU32Spec xs scLen false (driftSortU32StackNeed false xs.length mcs)).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt (ruststd_drift_sort_u32_lazy_fnSpecAt atom t xs scLen mcs
    hMatch hCode hVen hSqrt hQsortSmall hQsort hMemcpy)

end VerifiedLibraries.RustStd.Sort
