/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64AtomBridge
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16LexIntrosortCommon
import ProofLib.Core.V4.Tactics
import ProofLib.Arm64.V5

set_option autoImplicit false

/-!
# Small-Array & Heapsort Fallbacks for 16-Byte POD Lexicographical `__introsort`

Verifies the non-insertion-sort base cases of `std::__1::__introsort` for 16-byte POD
slices with inlined lexicographical comparison (`stdIntrosortPod16LexCanonAtom`):
- `B30` (`n = 3`): tail call to `__sort3` (`sym 9`), reclaiming the 16-byte local alloca.
- `B41` (`n = 4`): tail call to `__sort4` (`sym 6`), reclaiming the 16-byte local alloca.
- `B31` (`n = 5`): tail call to `__sort5` (`sym 5`), reclaiming the 16-byte local alloca.
- `B32`–`B40` (`n = 2`): inlined lexicographical comparison `xs[1] < xs[0]` and conditional
  128-bit swap through the 16-byte local alloca (`LexTemp16`), returning via `B74`.
- `B68`–`B72` (`n ≥ 24, depth = 0`): inlined heapsort (`make_heap` via `B70` calling
  `__sift_down`, followed by `sort_heap` via `B71` calling `__pop_heap` down to `curN = 2`,
  returning via `B72` → `B74`).
-/

namespace VerifiedLibraries.Libcxx.Sort

open VerifiedLibraries.Libcxx.Sort.Pod16LexIntrosort
open AtomSep AtomSep.ABI.V2 AtomSep.ObjLink AsmCore.Process
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort

private theorem valid_of_perm_sm {reader : SliceBytesReader} {xs ys : List Pod16}
    (hValid : ∀ x ∈ xs, reader.valid x) (hPerm : ys.Perm xs) :
    ∀ x ∈ ys, reader.valid x :=
  fun x hx => hValid x (hPerm.subset hx)

private theorem bv64_sub1_ofNat_sm {k : Nat} (hk : 1 ≤ k) (hBound : k < 2 ^ 64) :
    BitVec.ofNat 64 k - 1#64 = BitVec.ofNat 64 (k - 1) := by
  rw [show k = (k - 1) + 1 by omega, BitVec.ofNat_add]
  bv_omega

private theorem bv64_add_16_sub16_sm (base : BitVec 64) {k : Nat} (hk : 1 ≤ k) :
    base + BitVec.ofNat 64 (16 * k) - 16#64 = base + BitVec.ofNat 64 (16 * (k - 1)) := by
  rw [show 16 * k = 16 * (k - 1) + 16 by omega, BitVec.ofNat_add]
  bv_omega

private theorem pod16Array_join2_sm (base : BitVec 64) (dq : Dfrac) (xs ys : List Pod16)
    (hBound : 16 * (xs.length + ys.length) ≤ 2 ^ 64) :
    ptsTo base dq (pod16ListBytes xs) ∗
      ptsTo (base + BitVec.ofNat 64 (16 * xs.length)) dq (pod16ListBytes ys) =
    ptsTo base dq (pod16ListBytes (xs ++ ys)) := by
  have h := pod16Array_split_at base dq (xs ++ ys) xs.length (by simp) (by simp; omega)
  simpa [List.take_left, List.drop_left] using h.symm

private theorem isMaxHeap_take_iff {lt : Pod16 → Pod16 → Bool} {xs : List Pod16} {m : Nat}
    (hm : m ≤ xs.length) :
    IsMaxHeap lt (xs.take m) m ↔ IsMaxHeap lt xs m := by
  constructor
  · intro h p c hp hc h0 hcm hpc
    have hpt : p < (xs.take m).length := by simp; omega
    have hct : c < (xs.take m).length := by simp; omega
    have h1 := h p c hpt hct h0 hcm hpc
    simpa [List.getElem_take] using h1
  · intro h p c hp hc h0 hcm hpc
    have hpx : p < xs.length := by simp at hp; omega
    have hcx : c < xs.length := by simp at hc; omega
    have h1 := h p c hpx hcx h0 hcm hpc
    simpa [List.getElem_take] using h1

private theorem isMaxHeap_append_prefix {lt : Pod16 → Pod16 → Bool} {pref suf : List Pod16} {m : Nat}
    (hm : m ≤ pref.length) (h : IsMaxHeap lt pref m) :
    IsMaxHeap lt (pref ++ suf) m := by
  intro p c hp hc h0 hcm hpc
  have hp' : p < pref.length := by omega
  have hc' : c < pref.length := by omega
  simpa [List.getElem_append_left hp', List.getElem_append_left hc'] using h p c hp' hc' h0 hcm hpc

private theorem popHeap_step_invariants
    (reader : SliceBytesReader) {cur pref' : List Pod16} {k : Nat}
    (hk : k + 2 ≤ cur.length)
    (hHeap : IsMaxHeap reader.lexLt cur (k + 2))
    (hSuf : SuffixSorted reader.lexLt cur (k + 2))
    (hPlS : PrefixLeSuffix reader.lexLt cur (k + 2))
    (hPermPref : pref'.Perm (cur.take (k + 2)))
    (hHeap' : IsMaxHeap reader.lexLt pref' (pref'.length - 1))
    (hLastEq : ∀ (h0 : 0 < (cur.take (k + 2)).length) (hl : pref'.length - 1 < pref'.length),
      pref'[pref'.length - 1]'hl = (cur.take (k + 2))[0]'h0) :
    let cur' := pref' ++ cur.drop (k + 2)
    cur'.Perm cur ∧
    IsMaxHeap reader.lexLt cur' (k + 1) ∧
    SuffixSorted reader.lexLt cur' (k + 1) ∧
    PrefixLeSuffix reader.lexLt cur' (k + 1) := by
  intro cur'
  have hLenPref : pref'.length = k + 2 := by
    rw [hPermPref.length_eq, List.length_take]; omega
  have hLenCur' : cur'.length = cur.length := by
    simp [cur', hLenPref]; omega
  have hPermCur' : cur'.Perm cur := by
    have h1 : (pref' ++ cur.drop (k + 2)).Perm (cur.take (k + 2) ++ cur.drop (k + 2)) :=
      hPermPref.append_right _
    rwa [List.take_append_drop] at h1
  have hHeapNew : IsMaxHeap reader.lexLt cur' (k + 1) := by
    have hH1 : IsMaxHeap reader.lexLt pref' (k + 1) := by
      simpa [hLenPref] using hHeap'
    exact isMaxHeap_append_prefix (by omega) hH1
  have hAtK1 : cur'[k + 1]'(by omega) = cur[0]'(by omega) := by
    have h1 : cur'[k + 1]'(by omega) = pref'[k + 1]'(by omega) :=
      List.getElem_append_left (by omega)
    rw [h1]
    have h2 := hLastEq (by simp; omega) (by omega)
    have h3 : pref'[k + 1]'(by omega) = pref'[pref'.length - 1]'(by omega) := by
      congr 1; omega
    rw [h3, h2]
    simp [List.getElem_take]
  have hPrefMemTake : ∀ i (hi : i < k + 2),
      ∃ idx, ∃ hidx : idx < k + 2, cur'[i]'(by omega) = cur[idx]'(by omega) := by
    intro i hi
    have h1 : cur'[i]'(by omega) = pref'[i]'(by omega) :=
      List.getElem_append_left (by omega)
    have hMem : pref'[i]'(by omega) ∈ cur.take (k + 2) :=
      hPermPref.subset (List.getElem_mem (by omega))
    obtain ⟨idx, hidx, hEq⟩ := List.mem_iff_getElem.mp hMem
    have hidxLt : idx < k + 2 := by simp at hidx; omega
    refine ⟨idx, hidxLt, ?_⟩
    rw [h1, ← hEq]
    simp [List.getElem_take]
  have hDropEq : ∀ j (hj : j < cur'.length), k + 2 ≤ j →
      cur'[j]'hj = cur[j]'(by omega) := by
    intro j hj hge
    have h1 : cur'[j]'hj = (cur.drop (k + 2))[j - pref'.length]'(by simp; omega) :=
      List.getElem_append_right (by omega)
    rw [h1, List.getElem_drop]
    congr 1; omega
  have hSufNew : SuffixSorted reader.lexLt cur' (k + 1) := by
    intro i j hi hj hki hij
    by_cases hiEq : i = k + 1
    · subst hiEq
      rw [hAtK1, hDropEq j hj (by omega)]
      exact hPlS 0 j (by omega) (by omega) (by omega) (by omega)
    · rw [hDropEq i hi (by omega), hDropEq j hj (by omega)]
      exact hSuf i j (by omega) (by omega) (by omega) hij
  have hPlSNew : PrefixLeSuffix reader.lexLt cur' (k + 1) := by
    intro i j hi hj hik hkj
    obtain ⟨idx, hidx, hEqI⟩ := hPrefMemTake i (by omega)
    rw [hEqI]
    by_cases hjEq : j = k + 1
    · subst hjEq
      rw [hAtK1]
      exact isMaxHeap_root_ge (strictWeakOrder_lexLt reader) hk hHeap hidx
    · rw [hDropEq j hj (by omega)]
      exact hPlS idx j (by omega) (by omega) hidx (by omega)
  exact ⟨hPermCur', hHeapNew, hSufNew, hPlSNew⟩

/-! ## 1. Tail Calls for `n = 3, 4, 5` (`B30`, `B41`, `B31`) -/

public section

/-- `B30` (`n = 3`): reclaims `LexTemp16` and tail-calls `__sort3` (`sym 9, cc 1`). -/
theorem wpLexIntro_B30_sort3
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {reader : SliceBytesReader} {xs : List Pod16}
    {first last comp : BitVec 64} {F : SepProp}
    (hBase : IntrosortLexBaseExt ext ab reader)
    (hLen : xs.length = 3)
    (hLast : last = first + BitVec.ofNat 64 (16 * xs.length))
    (hValid : ∀ x ∈ xs, reader.valid x)
    (hTail : ∀ ys : List Pod16, ys.Perm xs → SortedBy reader.lexLt ys →
      (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ F) ⊢ tailPost []) :
    (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢
      wpLexIntroBlk ext onExit ab post tailPost 30
        [.int .w64 first, .int .w64 comp, .int .w64 (last - 16#64)] := by
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩
  all_goals try (simp at hLen)
  have hLastM16 : last - 16#64 = first + 32#64 := by rw [hLast]; simp; bv_omega
  prog_enter
  prog_pure_n 8
  prog_term
  refine wpTerm_tailCall_erased (A := arm64V4Arch)
    (spec := V4CallSpec.withTailAlloca introsortLexFnL2'.allocas ab
      (V4CallSpec.ofCallSpecExact 1 4 0 (stdSort3Pod16LexSpec reader a0 a1 a2)))
    (F := F) (hBase.sort3Tail a0 a1 a2) ?_ ?_
  · simp only [V4CallSpec.withTailAlloca, V4CallSpec.ofCallSpecExact, mkV4GprSpec,
      stdSort3Pod16LexSpec, CallSpec.fn4_void, envGetList, envGet, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, matchGprList,
      List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
    rw [hLastM16, ptsTo_pod16List_three]
    have hV : reader.valid a0 ∧ reader.valid a1 ∧ reader.valid a2 :=
      ⟨hValid a0 (by simp), hValid a1 (by simp), hValid a2 (by simp)⟩
    refine Entails.trans (Q := (LexTemp16 ab ∗
        (ptsTo first .full (pod16Bytes a0) ∗ ptsTo (first + 16#64) .full (pod16Bytes a1) ∗
          ptsTo (first + 32#64) .full (pod16Bytes a2) ∗ reader.mem)) ∗ F)
      (by sep_perm) ?_
    exact sepConj_mono_left F (sepConj_mono (allocaRes_of_lexTemp16 ab)
      (pure_sepConj_intro_left hV (Entails.refl _)))
  · intro retVals
    dsimp only [V4CallSpec.withTailAlloca, V4CallSpec.ofCallSpecExact, mkV4GprSpec,
      stdSort3Pod16LexSpec, CallSpec.fn4_void, envGetList, envGet, matchGprList, List.map,
      CallSpec.a64, CallSpec.listGetD, AbiVal.as64, Val.as64]
    cases retVals with
    | cons _ _ =>
        dsimp only [matchGprList]; exact pure_sepConj_elim_left (fun h : False => h.elim)
    | nil =>
        dsimp only [matchGprList]
        simp only [hLastM16]
        refine sepExists_sepConj_elim_left fun b0 => ?_
        refine sepExists_sepConj_elim_left fun b1 => ?_
        refine sepExists_sepConj_elim_left fun b2 => ?_
        refine Entails.trans
          (Q := ⌜[b0, b1, b2].Perm [a0, a1, a2] ∧ SortedBy reader.lexLt [b0, b1, b2]⌝ ∗
            (ptsTo first .full (pod16ListBytes [b0, b1, b2]) ∗ reader.mem ∗ F)) ?_ ?_
        · rw [ptsTo_pod16List_three]; sep_perm
        · refine pure_sepConj_elim_left fun ⟨hP, hS⟩ => ?_
          exact hTail [b0, b1, b2] hP hS

/-- `B41` (`n = 4`): reclaims `LexTemp16` and tail-calls `__sort4` (`sym 6, cc 4`). -/
theorem wpLexIntro_B41_sort4
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {reader : SliceBytesReader} {xs : List Pod16}
    {first last comp : BitVec 64} {F : SepProp}
    (hBase : IntrosortLexBaseExt ext ab reader)
    (hLen : xs.length = 4)
    (hLast : last = first + BitVec.ofNat 64 (16 * xs.length))
    (hValid : ∀ x ∈ xs, reader.valid x)
    (hTail : ∀ ys : List Pod16, ys.Perm xs → SortedBy reader.lexLt ys →
      (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ F) ⊢ tailPost []) :
    (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢
      wpLexIntroBlk ext onExit ab post tailPost 41
        [.int .w64 first, .int .w64 comp, .int .w64 (last - 16#64)] := by
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩
  all_goals try (simp at hLen)
  have hLastM16 : last - 16#64 = first + 48#64 := by rw [hLast]; simp; bv_omega
  prog_enter
  prog_pure_n 10
  prog_term
  refine wpTerm_tailCall_erased (A := arm64V4Arch)
    (spec := V4CallSpec.withTailAlloca introsortLexFnL2'.allocas ab
      (V4CallSpec.ofCallSpecExact 4 5 0 (stdSort4Pod16LexSpec reader a0 a1 a2 a3)))
    (F := F) (hBase.sort4 a0 a1 a2 a3) ?_ ?_
  · simp only [V4CallSpec.withTailAlloca, V4CallSpec.ofCallSpecExact, mkV4GprSpec,
      stdSort4Pod16LexSpec, CallSpec.fn5_void, envGetList, envGet, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, matchGprList,
      List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
    rw [hLastM16, ptsTo_pod16List_four]
    have hV : reader.valid a0 ∧ reader.valid a1 ∧ reader.valid a2 ∧ reader.valid a3 :=
      ⟨hValid a0 (by simp), hValid a1 (by simp), hValid a2 (by simp), hValid a3 (by simp)⟩
    refine Entails.trans (Q := (LexTemp16 ab ∗
        (ptsTo first .full (pod16Bytes a0) ∗ ptsTo (first + 16#64) .full (pod16Bytes a1) ∗
          ptsTo (first + 32#64) .full (pod16Bytes a2) ∗
          ptsTo (first + 48#64) .full (pod16Bytes a3) ∗ reader.mem)) ∗ F)
      (by sep_perm) ?_
    exact sepConj_mono_left F (sepConj_mono (allocaRes_of_lexTemp16 ab)
      (pure_sepConj_intro_left hV (Entails.refl _)))
  · intro retVals
    dsimp only [V4CallSpec.withTailAlloca, V4CallSpec.ofCallSpecExact, mkV4GprSpec,
      stdSort4Pod16LexSpec, CallSpec.fn5_void, envGetList, envGet, matchGprList, List.map,
      CallSpec.a64, CallSpec.listGetD, AbiVal.as64, Val.as64]
    cases retVals with
    | cons _ _ =>
        dsimp only [matchGprList]; exact pure_sepConj_elim_left (fun h : False => h.elim)
    | nil =>
        dsimp only [matchGprList]
        simp only [hLastM16]
        refine sepExists_sepConj_elim_left fun b0 => ?_
        refine sepExists_sepConj_elim_left fun b1 => ?_
        refine sepExists_sepConj_elim_left fun b2 => ?_
        refine sepExists_sepConj_elim_left fun b3 => ?_
        refine Entails.trans
          (Q := ⌜[b0, b1, b2, b3].Perm [a0, a1, a2, a3] ∧
              SortedBy reader.lexLt [b0, b1, b2, b3]⌝ ∗
            (ptsTo first .full (pod16ListBytes [b0, b1, b2, b3]) ∗ reader.mem ∗ F)) ?_ ?_
        · rw [ptsTo_pod16List_four]; sep_perm
        · refine pure_sepConj_elim_left fun ⟨hP, hS⟩ => ?_
          exact hTail [b0, b1, b2, b3] hP hS

/-- `B31` (`n = 5`): reclaims `LexTemp16` and tail-calls `__sort5` (`sym 5, cc 5`). -/
theorem wpLexIntro_B31_sort5
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {reader : SliceBytesReader} {xs : List Pod16}
    {first last comp : BitVec 64} {F : SepProp}
    (hBase : IntrosortLexBaseExt ext ab reader)
    (hLen : xs.length = 5)
    (hLast : last = first + BitVec.ofNat 64 (16 * xs.length))
    (hValid : ∀ x ∈ xs, reader.valid x)
    (hTail : ∀ ys : List Pod16, ys.Perm xs → SortedBy reader.lexLt ys →
      (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ F) ⊢ tailPost []) :
    (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢
      wpLexIntroBlk ext onExit ab post tailPost 31
        [.int .w64 first, .int .w64 comp, .int .w64 (last - 16#64)] := by
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | _⟩⟩⟩⟩⟩
  all_goals try (simp at hLen)
  have hLastM16 : last - 16#64 = first + 64#64 := by rw [hLast]; simp; bv_omega
  prog_enter
  prog_pure_n 12
  prog_term
  refine wpTerm_tailCall_erased (A := arm64V4Arch)
    (spec := V4CallSpec.withTailAlloca introsortLexFnL2'.allocas ab
      (V4CallSpec.ofCallSpecExact 5 6 0 (stdSort5Pod16LexSpec reader a0 a1 a2 a3 a4)))
    (F := F) (hBase.sort5 a0 a1 a2 a3 a4) ?_ ?_
  · simp only [V4CallSpec.withTailAlloca, V4CallSpec.ofCallSpecExact, mkV4GprSpec,
      stdSort5Pod16LexSpec, CallSpec.fn6_void, envGetList, envGet, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, matchGprList,
      List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
    rw [hLastM16, ptsTo_pod16List_five]
    have hV : reader.valid a0 ∧ reader.valid a1 ∧ reader.valid a2 ∧
        reader.valid a3 ∧ reader.valid a4 :=
      ⟨hValid a0 (by simp), hValid a1 (by simp), hValid a2 (by simp),
       hValid a3 (by simp), hValid a4 (by simp)⟩
    refine Entails.trans (Q := (LexTemp16 ab ∗
        (ptsTo first .full (pod16Bytes a0) ∗ ptsTo (first + 16#64) .full (pod16Bytes a1) ∗
          ptsTo (first + 32#64) .full (pod16Bytes a2) ∗
          ptsTo (first + 48#64) .full (pod16Bytes a3) ∗
          ptsTo (first + 64#64) .full (pod16Bytes a4) ∗ reader.mem)) ∗ F)
      (by sep_perm) ?_
    exact sepConj_mono_left F (sepConj_mono (allocaRes_of_lexTemp16 ab)
      (pure_sepConj_intro_left hV (Entails.refl _)))
  · intro retVals
    dsimp only [V4CallSpec.withTailAlloca, V4CallSpec.ofCallSpecExact, mkV4GprSpec,
      stdSort5Pod16LexSpec, CallSpec.fn6_void, envGetList, envGet, matchGprList, List.map,
      CallSpec.a64, CallSpec.listGetD, AbiVal.as64, Val.as64]
    cases retVals with
    | cons _ _ =>
        dsimp only [matchGprList]; exact pure_sepConj_elim_left (fun h : False => h.elim)
    | nil =>
        dsimp only [matchGprList]
        simp only [hLastM16]
        refine sepExists_sepConj_elim_left fun b0 => ?_
        refine sepExists_sepConj_elim_left fun b1 => ?_
        refine sepExists_sepConj_elim_left fun b2 => ?_
        refine sepExists_sepConj_elim_left fun b3 => ?_
        refine sepExists_sepConj_elim_left fun b4 => ?_
        refine Entails.trans
          (Q := ⌜[b0, b1, b2, b3, b4].Perm [a0, a1, a2, a3, a4] ∧
              SortedBy reader.lexLt [b0, b1, b2, b3, b4]⌝ ∗
            (ptsTo first .full (pod16ListBytes [b0, b1, b2, b3, b4]) ∗ reader.mem ∗ F)) ?_ ?_
        · rw [ptsTo_pod16List_five]; sep_perm
        · refine pure_sepConj_elim_left fun ⟨hP, hS⟩ => ?_
          exact hTail [b0, b1, b2, b3, b4] hP hS

end

/-! ## 2. `n = 2` Inlined Compare & Swap (`B32`–`B40`) -/

private theorem wpLexIntro_B40_swap2
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {reader : SliceBytesReader} {a0 a1 : Pod16}
    {first lastM16 : BitVec 64} {F : SepProp}
    (hLastM16 : lastM16 = first + 16#64)
    (hLt : reader.lexLt a1 a0 = true)
    (hPost : ∀ ys : List Pod16, ys.Perm [a0, a1] → SortedBy reader.lexLt ys →
      (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢ post []) :
    (ptsTo first .full (pod16ListBytes [a0, a1]) ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢
      wpLexIntroBlk ext onExit ab post tailPost 40 [.int .w64 lastM16, .int .w64 first] := by
  have hBound : 16 * [a0, a1].length ≤ 2 ^ 64 := by simp
  have hIdx1 : lastM16 = first + BitVec.ofNat 64 (16 * 1) := by rw [hLastM16]
  prog_enter
  refine wpLexIntroOps_load_pod16_v128 (i := 0) (by simp) hBound (by simp [envGet]) ?_
  refine wpLexIntroOps_load_pod16_v128 (i := 1) (by simp) hBound (by simp [envGet, hIdx1]) ?_
  prog_pure_n 1
  refine Entails.trans (by sep_perm :
    (ptsTo first .full (pod16ListBytes [a0, a1]) ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢
    LexTemp16 ab ∗ (ptsTo first .full (pod16ListBytes [a0, a1]) ∗ reader.mem ∗ F)) ?_
  refine wpLexIntroOps_store_temp16 (v := a0) (by simp [envGet]) (by simp [envGet]) ?_
  refine Entails.trans (by sep_perm :
    (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0) .full (pod16Bytes a0) ∗
      ptsTo first .full (pod16ListBytes [a0, a1]) ∗ reader.mem ∗ F) ⊢
    ptsTo first .full (pod16ListBytes [a0, a1]) ∗
      (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0) .full (pod16Bytes a0) ∗ reader.mem ∗ F)) ?_
  refine wpLexIntroOps_store_pod16_v128 (i := 0) (v := a1) (by simp) hBound
    (by simp [envGet]) (by simp [envGet]) ?_
  prog_pure_n 1
  refine Entails.trans (by sep_perm :
    (ptsTo first .full (pod16ListBytes ([a0, a1].set 0 a1)) ∗
      ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0) .full (pod16Bytes a0) ∗ reader.mem ∗ F) ⊢
    (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0) .full (pod16Bytes a0) ∗
      (ptsTo first .full (pod16ListBytes ([a0, a1].set 0 a1)) ∗ reader.mem ∗ F))) ?_
  refine wpLexIntroOps_load_temp16_release (v := a0) (by simp [envGet]) ?_
  refine Entails.trans (by sep_perm :
    (LexTemp16 ab ∗ ptsTo first .full (pod16ListBytes ([a0, a1].set 0 a1)) ∗ reader.mem ∗ F) ⊢
    ptsTo first .full (pod16ListBytes ([a0, a1].set 0 a1)) ∗ (reader.mem ∗ LexTemp16 ab ∗ F)) ?_
  refine wpLexIntroOps_store_pod16_v128 (i := 1) (v := a0) (by simp) (by simp)
    (by simp [envGet, hIdx1]) (by simp [envGet]) ?_
  prog_term; prog_term
  have hSet : (([a0, a1].set 0 a1).set 1 a0) = [a1, a0] := rfl
  rw [hSet]
  exact wpLexIntro_B74_ret
    (hPost [a1, a0] (List.Perm.swap a0 a1 [])
      (sortedBy_two ((strictWeakOrder_lexLt reader).asymm _ _ hLt)))

private theorem wpLexIntro_B39_dec2
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {reader : SliceBytesReader} {a0 a1 : Pod16}
    {first lastM16 flag : BitVec 64} {F : SepProp}
    (hLastM16 : lastM16 = first + 16#64)
    (hFlag : (BitVec.truncate 32 flag == 0#32) = !reader.lexLt a1 a0)
    (hPost : ∀ ys : List Pod16, ys.Perm [a0, a1] → SortedBy reader.lexLt ys →
      (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢ post []) :
    (ptsTo first .full (pod16ListBytes [a0, a1]) ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢
      wpLexIntroBlk ext onExit ab post tailPost 39
        [.int .w64 lastM16, .int .w64 first, .int .w64 flag] := by
  prog_enter; prog_pure_n 3; prog_term; prog_term
  rw [hFlag]
  cases hc : reader.lexLt a1 a0 with
  | false =>
      simp only [Bool.not_false, ↓reduceIte]
      exact wpLexIntro_B74_ret (hPost [a0, a1] (List.Perm.refl _) (sortedBy_two hc))
  | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact wpLexIntro_B40_swap2 hLastM16 hc hPost

private theorem wpLexIntro_B35_loop2
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {reader : SliceBytesReader} {a0 a1 : Pod16}
    {first lastM16 : BitVec 64} {F : SepProp}
    (hLastM16 : lastM16 = first + 16#64)
    (hv0 : reader.valid a0) (hv1 : reader.valid a1)
    (hPost : ∀ ys : List Pod16, ys.Perm [a0, a1] → SortedBy reader.lexLt ys →
      (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢ post []) :
    ∀ (rem i : Nat),
      i < a1.2.toNat → i < a0.2.toNat →
      rem = min (a1.2.toNat - i) (a0.2.toNat - i) →
      reader.lexLt a1 a0 = bytesLt ((reader.bytesOf a1).drop i) ((reader.bytesOf a0).drop i) →
      (ptsTo first .full (pod16ListBytes [a0, a1]) ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢
        wpLexIntroBlk ext onExit ab post tailPost 35
          [.int .w64 lastM16, .int .w64 first,
           .int .w64 (a1.1 + BitVec.ofNat 64 i), .int .w64 (a0.1 + BitVec.ofNat 64 i),
           .int .w64 (BitVec.ofNat 64 (a1.2.toNat - 1 - i)),
           .int .w64 (BitVec.ofNat 64 (a0.2.toNat - 1 - i))] := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
      intro i hi1 hi0 hRem hEq
      have hLen1 : (reader.bytesOf a1).length = a1.2.toNat := reader.len_eq a1 hv1
      have hLen0 : (reader.bytesOf a0).length = a0.2.toNat := reader.len_eq a0 hv0
      have hi1' : i < (reader.bytesOf a1).length := by omega
      have hi0' : i < (reader.bytesOf a0).length := by omega
      prog_enter
      prog_pure_n 2
      refine Entails.trans (by sep_perm :
        (ptsTo first .full (pod16ListBytes [a0, a1]) ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢
        reader.mem ∗ (ptsTo first .full (pod16ListBytes [a0, a1]) ∗ LexTemp16 ab ∗ F)) ?_
      refine wpLexIntroOps_load_reader_byte hv1 hi1 (by simp [envGet]) ?_
      prog_pure_n 3
      refine wpLexIntroOps_load_reader_byte hv0 hi0 (by simp [envGet]) ?_
      prog_pure_n 4
      prog_term; prog_term
      rw [bv8_zext32_ult]
      by_cases hLt : (reader.bytesOf a1)[i]'hi1' < (reader.bytesOf a0)[i]'hi0'
      · simp only [hLt, decide_true, ↓reduceIte]
        have hRes : reader.lexLt a1 a0 = true := by
          rw [hEq]; exact bytesLt_drop_true_of_lt hi1' hi0' hLt
        exact Entails.trans (by sep_perm) (wpLexIntro_B40_swap2 hLastM16 hRes hPost)
      · simp only [hLt, decide_false, Bool.false_eq_true, ↓reduceIte]
        -- B36: test b0 < b1
        prog_enter; prog_pure_n 3; prog_term; prog_term
        rw [bv8_zext64_trunc32, bv8_zext64_trunc32, bv8_zext32_ult]
        by_cases hGt : (reader.bytesOf a0)[i]'hi0' < (reader.bytesOf a1)[i]'hi1'
        · simp only [hGt, decide_true, ↓reduceIte]
          have hRes : reader.lexLt a1 a0 = false := by
            rw [hEq]; exact bytesLt_drop_false_of_gt hi1' hi0' hLt hGt
          exact Entails.trans (by sep_perm)
            (wpLexIntro_B74_ret (hPost [a0, a1] (List.Perm.refl _) (sortedBy_two hRes)))
        · simp only [hGt, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hStepEq : reader.lexLt a1 a0 =
              bytesLt ((reader.bytesOf a1).drop (i + 1)) ((reader.bytesOf a0).drop (i + 1)) := by
            rw [hEq]; exact bytesLt_drop_step_eq hi1' hi0' hLt hGt
          -- B37: check rem1 == 0
          prog_enter; prog_pure_n 8; prog_term; prog_term
          have hRem1Eq : (BitVec.ofNat 64 (a1.2.toNat - 1 - i) == 0#64) =
              decide (a1.2.toNat - 1 - i = 0) :=
            bv64_ofNat_eq_zero (by omega)
          have hRem0Eq : (BitVec.ofNat 64 (a0.2.toNat - 1 - i) == 0#64) =
              decide (a0.2.toNat - 1 - i = 0) :=
            bv64_ofNat_eq_zero (by omega)
          rw [hRem1Eq, hRem0Eq]
          by_cases hEnd1 : a1.2.toNat - 1 - i = 0
          · simp only [hEnd1, decide_true, ↓reduceIte]
            have hDrop1 : (reader.bytesOf a1).drop (i + 1) = [] :=
              List.drop_eq_nil_of_le (by omega)
            rw [hDrop1] at hStepEq
            refine Entails.trans (by sep_perm) (wpLexIntro_B39_dec2 hLastM16 ?_ hPost)
            by_cases hEnd0 : a0.2.toNat - 1 - i = 0
            · have hDrop0 : (reader.bytesOf a0).drop (i + 1) = [] :=
                List.drop_eq_nil_of_le (by omega)
              rw [hDrop0] at hStepEq
              simp [hEnd0, hStepEq, bytesLt]
            · have hLenDrop0 : 0 < ((reader.bytesOf a0).drop (i + 1)).length := by simp; omega
              cases hD0 : (reader.bytesOf a0).drop (i + 1) with
              | nil => simp [hD0] at hLenDrop0
              | cons _ _ =>
                  rw [hD0] at hStepEq
                  simp [hEnd0, hStepEq, bytesLt]
          · simp only [hEnd1, decide_false, Bool.false_eq_true, ↓reduceIte]
            -- B38: check rem0 != 0
            prog_enter; prog_pure_n 8; prog_term; prog_term
            have hRem0Ne : (BitVec.ofNat 64 (a0.2.toNat - 1 - i) != 0#64) =
                decide (a0.2.toNat - 1 - i ≠ 0) := by
              rw [bne, bv64_ofNat_eq_zero (by omega)]
              by_cases h : a0.2.toNat - 1 - i = 0 <;> simp [h]
            rw [hRem0Ne]
            by_cases hEnd0 : a0.2.toNat - 1 - i = 0
            · simp only [hEnd0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
              have hDrop0 : (reader.bytesOf a0).drop (i + 1) = [] :=
                List.drop_eq_nil_of_le (by omega)
              rw [hDrop0] at hStepEq
              have hRes : reader.lexLt a1 a0 = false := by
                rw [hStepEq]; cases (reader.bytesOf a1).drop (i + 1) <;> rfl
              refine Entails.trans (by sep_perm) (wpLexIntro_B39_dec2 hLastM16 ?_ hPost)
              simp [hRes]
            · simp only [hEnd0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
              have hP1 : a1.1 + BitVec.ofNat 64 i + 1#64 = a1.1 + BitVec.ofNat 64 (i + 1) := by
                rw [BitVec.ofNat_add]; bv_omega
              have hP0 : a0.1 + BitVec.ofNat 64 i + 1#64 = a0.1 + BitVec.ofNat 64 (i + 1) := by
                rw [BitVec.ofNat_add]; bv_omega
              rw [hP1, hP0, bv64_sub1_ofNat_pred hEnd1 (by omega), bv64_sub1_ofNat_pred hEnd0 (by omega)]
              refine Entails.trans (by sep_perm)
                (ih (min (a1.2.toNat - (i + 1)) (a0.2.toNat - (i + 1))) (by omega)
                  (i + 1) (by omega) (by omega) rfl hStepEq)

public section

/-- `B32` (`n = 2`): inlined lexicographical compare `xs[1] < xs[0]` and conditional swap. -/
theorem wpLexIntro_B32_sort2
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {reader : SliceBytesReader} {xs : List Pod16}
    {first last : BitVec 64} {F : SepProp}
    (hLen : xs.length = 2)
    (hLast : last = first + BitVec.ofNat 64 (16 * xs.length))
    (hValid : ∀ x ∈ xs, reader.valid x)
    (hPost : ∀ ys : List Pod16, ys.Perm xs → SortedBy reader.lexLt ys →
      (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢ post []) :
    (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢
      wpLexIntroBlk ext onExit ab post tailPost 32 [.int .w64 last, .int .w64 first] := by
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩
  all_goals try (simp at hLen)
  have hv0 : reader.valid a0 := hValid a0 (by simp)
  have hv1 : reader.valid a1 := hValid a1 (by simp)
  have hBound : 16 * [a0, a1].length ≤ 2 ^ 64 := by simp
  have hLastM16 : last + 0xfffffffffffffff0#64 = first + 16#64 := by rw [hLast]; simp; bv_omega
  have hIdx0Hi : first + 8#64 = first + BitVec.ofNat 64 (16 * 0) + 8#64 := by bv_omega
  have hIdx1 : last + 0xfffffffffffffff0#64 = first + BitVec.ofNat 64 (16 * 1) := by
    rw [hLastM16]
  have hIdx1Hi : last + 0xfffffffffffffff0#64 + 8#64 = first + BitVec.ofNat 64 (16 * 1) + 8#64 := by
    rw [hLastM16]
  prog_enter
  prog_pure_n 2
  refine wpLexIntroOps_load_pod16_hi (i := 0) (by simp) hBound (by simp [envGet, hIdx0Hi]) ?_
  prog_pure_n 2
  refine wpLexIntroOps_load_pod16_lo (i := 1) (by simp) hBound (by simp [envGet, hIdx1]) ?_
  prog_pure_n 2
  refine wpLexIntroOps_load_pod16_hi (i := 1) (by simp) hBound (by simp [envGet, hIdx1Hi]) ?_
  prog_pure_n 8
  prog_term; prog_term
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, bv64_eq_zero_iff]
  by_cases ha1 : a1.2.toNat = 0
  · simp only [ha1, decide_true, ↓reduceIte]
    have hRes := bytesLt_of_zero_left reader hv1 hv0 ha1
    refine wpLexIntro_B39_dec2 hLastM16 ?_ hPost
    by_cases ha0 : a0.2.toNat = 0 <;> simp [ha0, hRes]
  · simp only [ha1, decide_false, Bool.false_eq_true, ↓reduceIte]
    -- B33: test len0 == 0
    prog_enter; prog_pure_n 2; prog_term; prog_term
    simp only [bv64_eq_zero_iff]
    by_cases ha0 : a0.2.toNat = 0
    · simp only [ha0, decide_true, ↓reduceIte]
      have hRes := bytesLt_of_zero_right reader (a := a1) hv0 ha0
      refine wpLexIntro_B39_dec2 hLastM16 ?_ hPost
      simp [hRes]
    · simp only [ha0, decide_false, Bool.false_eq_true, ↓reduceIte]
      -- B34: load ptr0 = a0.1 and enter B35 loop
      prog_enter
      refine wpLexIntroOps_load_pod16_lo (i := 0) (by simp) hBound (by simp [envGet]) ?_
      prog_pure_n 4
      prog_term; prog_term
      simp only [List.getElem_cons_zero]
      rw [bv64_sub1_init ha1, bv64_sub1_init ha0]
      have hP1 : a1.1 = a1.1 + BitVec.ofNat 64 0 := by bv_omega
      have hP0 : a0.1 = a0.1 + BitVec.ofNat 64 0 := by bv_omega
      rw [hP1, hP0]
      exact wpLexIntro_B35_loop2 hLastM16 hv0 hv1 hPost
        (min (a1.2.toNat - 0) (a0.2.toNat - 0)) 0 (by omega) (by omega) rfl
        (by simp [SliceBytesReader.lexLt])

end

/-! ## 3. Heapsort Fallback (`B68`–`B72`) -/

private theorem wpLexIntro_B71_sortHeap
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {reader : SliceBytesReader} {orig : List Pod16}
    {first comp : BitVec 64} {F : SepProp}
    (hBase : IntrosortLexBaseExt ext ab reader)
    (hBound : 16 * orig.length ≤ 2 ^ 48)
    (hValidOrig : ∀ x ∈ orig, reader.valid x)
    (hPost : ∀ ys : List Pod16, ys.Perm orig → SortedBy reader.lexLt ys →
      (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢ post []) :
    ∀ (k : Nat) (cur : List Pod16),
      k + 2 ≤ orig.length →
      cur.Perm orig →
      IsMaxHeap reader.lexLt cur (k + 2) →
      SuffixSorted reader.lexLt cur (k + 2) →
      PrefixLeSuffix reader.lexLt cur (k + 2) →
      (ptsTo first .full (pod16ListBytes cur) ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢
        wpLexIntroBlk ext onExit ab post tailPost 71
          [.int .w64 (first + BitVec.ofNat 64 (16 * (k + 2))), .int .w64 first,
           .int .w64 comp, .int .w64 (BitVec.ofNat 64 (k + 2))] := by
  intro k
  induction k with
  | zero =>
      intro cur hk hPerm hHeap hSuf hPlS
      have hLenCur : cur.length = orig.length := hPerm.length_eq
      have hValidCur : ∀ x ∈ cur, reader.valid x := valid_of_perm_sm hValidOrig hPerm
      have hValidPref : ∀ x ∈ cur.take 2, reader.valid x :=
        fun x hx => hValidCur x (List.mem_of_mem_take hx)
      have hLenTake : (cur.take 2).length = 2 := by simp; omega
      have hHeapTake : IsMaxHeap reader.lexLt (cur.take 2) (cur.take 2).length := by
        rw [hLenTake]; exact (isMaxHeap_take_iff (by omega)).mpr hHeap
      prog_enter; prog_pure_n 8
      rw [pod16Array_split_at first .full cur 2 (by omega) (by omega)]
      refine wpOps_call_erased_rule arm64V4Arch ext _ ab _
        (spec := V4CallSpec.ofCallSpecExact 1 4 0 (stdPopHeapPod16LexSpec reader (cur.take 2)))
        (F := ptsTo (first + BitVec.ofNat 64 (16 * 2)) .full (pod16ListBytes (cur.drop 2)) ∗
          LexTemp16 ab ∗ F)
        (hBase.popHeap (cur.take 2)) ?_ ?_
      · dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdPopHeapPod16LexSpec,
          CallSpec.fn4_void, envGetList, envGet, matchGprList, List.map,
          CallSpec.a64, CallSpec.listGetD, AbiVal.as64, Val.as64]
        refine Entails.trans (by sep_perm :
          ((ptsTo first .full (pod16ListBytes (cur.take 2)) ∗
              ptsTo (first + BitVec.ofNat 64 (16 * 2)) .full (pod16ListBytes (cur.drop 2))) ∗
            reader.mem ∗ LexTemp16 ab ∗ F) ⊢
          (ptsTo first .full (pod16ListBytes (cur.take 2)) ∗ reader.mem) ∗
            (ptsTo (first + BitVec.ofNat 64 (16 * 2)) .full (pod16ListBytes (cur.drop 2)) ∗
              LexTemp16 ab ∗ F)) ?_
        exact sepConj_mono_left _ (pure_sepConj_intro_left
          ⟨by simp [hLenTake], by simp [hLenTake], by omega, hHeapTake, hValidPref⟩
          (Entails.refl _))
      · intro rets
        dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdPopHeapPod16LexSpec,
          CallSpec.fn4_void, envGetList, envGet, matchGprList]
        cases rets with
        | cons _ _ =>
            dsimp only [matchGprList]; exact pure_sepConj_elim_left (fun h : False => h.elim)
        | nil =>
            dsimp only [matchGprList, List.reverse_nil, List.nil_append]
            refine sepExists_sepConj_elim_left fun pref' => ?_
            refine Entails.trans
              (Q := ⌜pref'.Perm (cur.take 2) ∧ IsMaxHeap reader.lexLt pref' (pref'.length - 1) ∧
                  (∀ (h0 : 0 < (cur.take 2).length) (hl : pref'.length - 1 < pref'.length),
                    pref'[pref'.length - 1]'hl = (cur.take 2)[0]'h0)⌝ ∗
                (ptsTo first .full (pod16ListBytes pref') ∗
                  ptsTo (first + BitVec.ofNat 64 (16 * 2)) .full (pod16ListBytes (cur.drop 2)) ∗
                  reader.mem ∗ LexTemp16 ab ∗ F)) (by sep_perm) ?_
            refine pure_sepConj_elim_left fun ⟨hPermP, hHeapP, hLastP⟩ => ?_
            have hLenP : pref'.length = 2 := by rw [hPermP.length_eq]; exact hLenTake
            have hJoin : ptsTo first .full (pod16ListBytes pref') ∗
                ptsTo (first + BitVec.ofNat 64 (16 * 2)) .full (pod16ListBytes (cur.drop 2)) =
                ptsTo first .full (pod16ListBytes (pref' ++ cur.drop 2)) := by
              simpa [hLenP] using pod16Array_join2_sm first .full pref' (cur.drop 2) (by simp; omega)
            rw [← sepConj_assoc, hJoin]
            have ⟨hPerm1, _, hSuf1, hPlS1⟩ :=
              popHeap_step_invariants reader (k := 0) (by omega) hHeap hSuf hPlS hPermP hHeapP hLastP
            prog_pure_n 6; prog_term; prog_term
            -- B72 -> B74
            prog_enter; prog_term; prog_term
            exact wpLexIntro_B74_ret
              (hPost (pref' ++ cur.drop 2) (hPerm1.trans hPerm)
                (sortedBy_of_suffixSorted_le_one (k := 1) (by omega) hSuf1 hPlS1))
  | succ k' ih =>
      intro cur hk hPerm hHeap hSuf hPlS
      have hLenCur : cur.length = orig.length := hPerm.length_eq
      have hValidCur : ∀ x ∈ cur, reader.valid x := valid_of_perm_sm hValidOrig hPerm
      have hValidPref : ∀ x ∈ cur.take (k' + 3), reader.valid x :=
        fun x hx => hValidCur x (List.mem_of_mem_take hx)
      have hLenTake : (cur.take (k' + 3)).length = k' + 3 := by simp; omega
      have hHeapTake : IsMaxHeap reader.lexLt (cur.take (k' + 3)) (cur.take (k' + 3)).length := by
        rw [hLenTake]; exact (isMaxHeap_take_iff (by omega)).mpr hHeap
      prog_enter; prog_pure_n 8
      rw [pod16Array_split_at first .full cur (k' + 3) (by omega) (by omega)]
      refine wpOps_call_erased_rule arm64V4Arch ext _ ab _
        (spec := V4CallSpec.ofCallSpecExact 1 4 0 (stdPopHeapPod16LexSpec reader (cur.take (k' + 3))))
        (F := ptsTo (first + BitVec.ofNat 64 (16 * (k' + 3))) .full (pod16ListBytes (cur.drop (k' + 3))) ∗
          LexTemp16 ab ∗ F)
        (hBase.popHeap (cur.take (k' + 3))) ?_ ?_
      · dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdPopHeapPod16LexSpec,
          CallSpec.fn4_void, envGetList, envGet, matchGprList, List.map,
          CallSpec.a64, CallSpec.listGetD, AbiVal.as64, Val.as64]
        refine Entails.trans (by sep_perm :
          ((ptsTo first .full (pod16ListBytes (cur.take (k' + 3))) ∗
              ptsTo (first + BitVec.ofNat 64 (16 * (k' + 3))) .full (pod16ListBytes (cur.drop (k' + 3)))) ∗
            reader.mem ∗ LexTemp16 ab ∗ F) ⊢
          (ptsTo first .full (pod16ListBytes (cur.take (k' + 3))) ∗ reader.mem) ∗
            (ptsTo (first + BitVec.ofNat 64 (16 * (k' + 3))) .full (pod16ListBytes (cur.drop (k' + 3))) ∗
              LexTemp16 ab ∗ F)) ?_
        exact sepConj_mono_left _ (pure_sepConj_intro_left
          ⟨by simp [hLenTake], by simp [hLenTake], by omega, hHeapTake, hValidPref⟩
          (Entails.refl _))
      · intro rets
        dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdPopHeapPod16LexSpec,
          CallSpec.fn4_void, envGetList, envGet, matchGprList]
        cases rets with
        | cons _ _ =>
            dsimp only [matchGprList]; exact pure_sepConj_elim_left (fun h : False => h.elim)
        | nil =>
            dsimp only [matchGprList, List.reverse_nil, List.nil_append]
            refine sepExists_sepConj_elim_left fun pref' => ?_
            refine Entails.trans
              (Q := ⌜pref'.Perm (cur.take (k' + 3)) ∧
                  IsMaxHeap reader.lexLt pref' (pref'.length - 1) ∧
                  (∀ (h0 : 0 < (cur.take (k' + 3)).length) (hl : pref'.length - 1 < pref'.length),
                    pref'[pref'.length - 1]'hl = (cur.take (k' + 3))[0]'h0)⌝ ∗
                (ptsTo first .full (pod16ListBytes pref') ∗
                  ptsTo (first + BitVec.ofNat 64 (16 * (k' + 3))) .full
                    (pod16ListBytes (cur.drop (k' + 3))) ∗
                  reader.mem ∗ LexTemp16 ab ∗ F)) (by sep_perm) ?_
            refine pure_sepConj_elim_left fun ⟨hPermP, hHeapP, hLastP⟩ => ?_
            have hLenP : pref'.length = k' + 3 := by rw [hPermP.length_eq]; exact hLenTake
            have hJoin : ptsTo first .full (pod16ListBytes pref') ∗
                ptsTo (first + BitVec.ofNat 64 (16 * (k' + 3))) .full
                  (pod16ListBytes (cur.drop (k' + 3))) =
                ptsTo first .full (pod16ListBytes (pref' ++ cur.drop (k' + 3))) := by
              simpa [hLenP] using
                pod16Array_join2_sm first .full pref' (cur.drop (k' + 3)) (by simp; omega)
            rw [← sepConj_assoc, hJoin]
            have ⟨hPerm1, hHeap1, hSuf1, hPlS1⟩ :=
              popHeap_step_invariants reader (k := k' + 1) (by omega) hHeap hSuf hPlS
                hPermP hHeapP hLastP
            prog_pure_n 6; prog_term; prog_term
            have hUgt : (2#64 : BitVec 64).ult (BitVec.ofNat 64 (k' + 3)) = true := by
              rw [bv64_len_ugt2 (by omega)]; simp
            rw [hUgt]; simp only [↓reduceIte]
            rw [bv64_sub1_ofNat_sm (by omega) (by omega),
                bv64_add_16_sub16_sm first (by omega)]
            exact ih (pref' ++ cur.drop (k' + 3)) (by omega) (hPerm1.trans hPerm) hHeap1 hSuf1 hPlS1

private theorem wpLexIntro_B70_makeHeap
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {reader : SliceBytesReader} {orig : List Pod16}
    {first last comp : BitVec 64} {F : SepProp}
    (hBase : IntrosortLexBaseExt ext ab reader)
    (hGe2 : 2 ≤ orig.length)
    (hLast : last = first + BitVec.ofNat 64 (16 * orig.length))
    (hBound : 16 * orig.length ≤ 2 ^ 48)
    (hValidOrig : ∀ x ∈ orig, reader.valid x)
    (hPost : ∀ ys : List Pod16, ys.Perm orig → SortedBy reader.lexLt ys →
      (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢ post []) :
    ∀ (s : Nat) (cur : List Pod16),
      s < orig.length →
      cur.Perm orig →
      IsMaxHeapFrom reader.lexLt cur (s + 1) orig.length →
      (ptsTo first .full (pod16ListBytes cur) ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢
        wpLexIntroBlk ext onExit ab post tailPost 70
          [.int .w64 last, .int .w64 first, .int .w64 comp,
           .int .w64 (BitVec.ofNat 64 s), .int .w64 (BitVec.ofNat 64 orig.length)] := by
  intro s
  induction s with
  | zero =>
      intro cur _ hPerm hHeap
      have hLenCur : cur.length = orig.length := hPerm.length_eq
      have hValidCur : ∀ x ∈ cur, reader.valid x := valid_of_perm_sm hValidOrig hPerm
      prog_enter; prog_pure_n 8
      refine wpOps_call_erased_rule arm64V4Arch ext _ ab _
        (spec := V4CallSpec.ofCallSpecExact 1 4 0 (stdSiftDownPod16LexSpec reader cur 0))
        (F := LexTemp16 ab ∗ F) (hBase.siftDown cur 0) ?_ ?_
      · dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdSiftDownPod16LexSpec,
          CallSpec.fn4_void, envGetList, envGet, matchGprList, List.map,
          CallSpec.a64, CallSpec.listGetD, AbiVal.as64, Val.as64]
        rw [← hLenCur] at hHeap
        refine Entails.trans (by sep_perm :
          (ptsTo first .full (pod16ListBytes cur) ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢
          (ptsTo first .full (pod16ListBytes cur) ∗ reader.mem) ∗ (LexTemp16 ab ∗ F)) ?_
        exact sepConj_mono_left _ (pure_sepConj_intro_left
          ⟨by simp [hLenCur], rfl, by omega, hHeap, hValidCur⟩ (Entails.refl _))
      · intro rets
        dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdSiftDownPod16LexSpec,
          CallSpec.fn4_void, envGetList, envGet, matchGprList]
        cases rets with
        | cons _ _ =>
            dsimp only [matchGprList]; exact pure_sepConj_elim_left (fun h : False => h.elim)
        | nil =>
            dsimp only [matchGprList, List.reverse_nil, List.nil_append]
            refine sepExists_sepConj_elim_left fun ys => ?_
            refine Entails.trans
              (Q := ⌜ys.Perm cur ∧ IsMaxHeapFrom reader.lexLt ys 0 ys.length⌝ ∗
                (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ LexTemp16 ab ∗ F))
              (by sep_perm) ?_
            refine pure_sepConj_elim_left fun ⟨hPY, hHY⟩ => ?_
            prog_pure_n 6; prog_term; prog_term
            have hPermY : ys.Perm orig := hPY.trans hPerm
            have hLenY : ys.length = orig.length := hPermY.length_eq
            have hK : (orig.length - 2) + 2 = orig.length := by omega
            have hLast' : last = first + BitVec.ofNat 64 (16 * ((orig.length - 2) + 2)) := by
              rw [hK]; exact hLast
            have hN' : BitVec.ofNat 64 orig.length = BitVec.ofNat 64 ((orig.length - 2) + 2) := by
              rw [hK]
            rw [hLast', hN']
            have hHeapY : IsMaxHeap reader.lexLt ys ((orig.length - 2) + 2) := by
              rw [hK, ← hLenY]; exact hHY
            have hSufY : SuffixSorted reader.lexLt ys ((orig.length - 2) + 2) := by
              intro i j _ hj hi _; omega
            have hPlSY : PrefixLeSuffix reader.lexLt ys ((orig.length - 2) + 2) := by
              intro i j _ hj _ hkj; omega
            exact wpLexIntro_B71_sortHeap hBase hBound hValidOrig hPost
              (orig.length - 2) ys (by omega) hPermY hHeapY hSufY hPlSY
  | succ s' ih =>
      intro cur hLt hPerm hHeap
      have hLenCur : cur.length = orig.length := hPerm.length_eq
      have hValidCur : ∀ x ∈ cur, reader.valid x := valid_of_perm_sm hValidOrig hPerm
      prog_enter; prog_pure_n 8
      refine wpOps_call_erased_rule arm64V4Arch ext _ ab _
        (spec := V4CallSpec.ofCallSpecExact 1 4 0 (stdSiftDownPod16LexSpec reader cur (s' + 1)))
        (F := LexTemp16 ab ∗ F) (hBase.siftDown cur (s' + 1)) ?_ ?_
      · dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdSiftDownPod16LexSpec,
          CallSpec.fn4_void, envGetList, envGet, matchGprList, List.map,
          CallSpec.a64, CallSpec.listGetD, AbiVal.as64, Val.as64]
        rw [← hLenCur] at hHeap
        refine Entails.trans (by sep_perm :
          (ptsTo first .full (pod16ListBytes cur) ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢
          (ptsTo first .full (pod16ListBytes cur) ∗ reader.mem) ∗ (LexTemp16 ab ∗ F)) ?_
        exact sepConj_mono_left _ (pure_sepConj_intro_left
          ⟨by simp [hLenCur], rfl, by omega, hHeap, hValidCur⟩ (Entails.refl _))
      · intro rets
        dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdSiftDownPod16LexSpec,
          CallSpec.fn4_void, envGetList, envGet, matchGprList]
        cases rets with
        | cons _ _ =>
            dsimp only [matchGprList]; exact pure_sepConj_elim_left (fun h : False => h.elim)
        | nil =>
            dsimp only [matchGprList, List.reverse_nil, List.nil_append]
            refine sepExists_sepConj_elim_left fun ys => ?_
            refine Entails.trans
              (Q := ⌜ys.Perm cur ∧ IsMaxHeapFrom reader.lexLt ys (s' + 1) ys.length⌝ ∗
                (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ LexTemp16 ab ∗ F))
              (by sep_perm) ?_
            refine pure_sepConj_elim_left fun ⟨hPY, hHY⟩ => ?_
            prog_pure_n 6; prog_term; prog_term
            have hSub1 : BitVec.ofNat 64 (s' + 1) - 1#64 = BitVec.ofNat 64 s' := by
              rw [BitVec.ofNat_add]; bv_omega
            have hNe0 : (BitVec.ofNat 64 (s' + 1) != 0#64) = true := by
              rw [bne, bv64_ofNat_eq_zero (by omega)]; simp
            rw [hNe0, hSub1]; simp only [↓reduceIte]
            have hPermY : ys.Perm orig := hPY.trans hPerm
            rw [hPermY.length_eq] at hHY
            exact ih ys (by omega) hPermY hHY

public section

/-- `B68` (`n ≥ 24, depth = 0`): inlined heapsort (`make_heap` + `sort_heap` → `B74`). -/
theorem wpLexIntro_B68_heapsort
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {reader : SliceBytesReader} {xs : List Pod16}
    {first last comp : BitVec 64} {F : SepProp}
    (hBase : IntrosortLexBaseExt ext ab reader)
    (hGe2 : 2 ≤ xs.length)
    (hLast : last = first + BitVec.ofNat 64 (16 * xs.length))
    (hBound : 16 * xs.length ≤ 2 ^ 48)
    (hValid : ∀ x ∈ xs, reader.valid x)
    (hPost : ∀ ys : List Pod16, ys.Perm xs → SortedBy reader.lexLt ys →
      (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢ post []) :
    (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢
      wpLexIntroBlk ext onExit ab post tailPost 68
        [.int .w64 last, .int .w64 first, .int .w64 comp,
         .int .w64 (BitVec.ofNat 64 xs.length - 2#64), .int .w64 (BitVec.ofNat 64 xs.length)] := by
  prog_enter; prog_pure_n 1; prog_term; prog_term
  have hNe : (first == last) = false := by
    rw [show (first == last) =
        (first + BitVec.ofNat 64 (16 * 0) == first + BitVec.ofNat 64 (16 * xs.length)) by
        rw [hLast]; simp,
      bv64_add_16_mul_eq_iff first (by omega) (by omega)]
    simp; omega
  rw [hNe]; simp only [Bool.false_eq_true, ↓reduceIte]
  -- B69: start = (n - 2) >>> 1 = (n - 2) / 2
  prog_enter; prog_pure_n 2; prog_term; prog_term
  have hSub2 : BitVec.ofNat 64 xs.length - 2#64 = BitVec.ofNat 64 (xs.length - 2) := by
    rw [show xs.length = (xs.length - 2) + 2 by omega, BitVec.ofNat_add]; bv_omega
  rw [hSub2, bv64_lshr1_ofNat (xs.length - 2) (by omega)]
  have hStartLt : (xs.length - 2) / 2 < xs.length := by omega
  have hVac : IsMaxHeapFrom reader.lexLt xs ((xs.length - 2) / 2 + 1) xs.length :=
    isMaxHeapFrom_vacuous reader.lexLt xs (by omega)
  exact wpLexIntro_B70_makeHeap hBase hGe2 hLast hBound hValid hPost
    ((xs.length - 2) / 2) xs hStartLt (List.Perm.refl xs) hVac

end

end VerifiedLibraries.Libcxx.Sort
