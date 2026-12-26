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
# Insertion Sort Fallbacks (`B42`–`B67`, `B73`, `B75`–`B94`) for 16-Byte POD Lexicographical `__introsort`

Verifies both inlined insertion-sort paths entered at `B42` for small partitions (`2 ≤ n ≤ 23`):
- **Guarded insertion sort (`leftmost = true`, `B43`–`B67`)**: outer loop `B47`–`B56` and
  guarded inner loop `B57`–`B67` stopping at `first`.
- **Unguarded insertion sort (`leftmost = false`, `B73`, `B75`–`B94`)**: outer loop
  `B76`–`B85` and unguarded inner loop `B86`–`B94` relying on the left sentinel at `first - 16`
  (`∀ x ∈ xs, reader.lexLt x sentVal = false`).
-/

namespace VerifiedLibraries.Libcxx.Sort

open VerifiedLibraries.Libcxx.Sort.Pod16LexIntrosort
open AtomSep AtomSep.ABI.V2 AtomSep.ObjLink AsmCore.Process
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort

private theorem valid_of_perm_is {reader : SliceBytesReader} {xs ys : List Pod16}
    (hValid : ∀ x ∈ xs, reader.valid x) (hPerm : ys.Perm xs) :
    ∀ x ∈ ys, reader.valid x :=
  fun x hx => hValid x (hPerm.subset hx)

private theorem valid_of_insHoleInv {reader : SliceBytesReader} {orig xs : List Pod16}
    {i j : Nat} {v : Pod16}
    (hValidOrig : ∀ x ∈ orig, reader.valid x)
    (hInv : InsHoleInv reader.lexLt orig xs i j v) :
    reader.valid v ∧ ∀ k (hk : k < xs.length), k ≠ j → reader.valid (xs[k]'hk) := by
  have hPerm : (xs.set j v).Perm orig := hInv.2.2.2.1
  have hj : j < xs.length := by have := hInv.2.1; have := hInv.2.2.1; omega
  refine ⟨?_, ?_⟩
  · have hMem : v ∈ xs.set j v := by
      have hm := List.getElem_mem (l := xs.set j v) (n := j) (by simp [hj])
      rwa [List.getElem_set_self (by simp [hj])] at hm
    exact hValidOrig v (hPerm.subset hMem)
  · intro k hk hne
    have hMem : xs[k]'hk ∈ xs.set j v := by
      have hm := List.getElem_mem (l := xs.set j v) (n := k) (by simp [hk])
      rwa [List.getElem_set_ne (Ne.symm hne) (by simp [hk])] at hm
    exact hValidOrig _ (hPerm.subset hMem)

private theorem insHole_key_le_sentinel {reader : SliceBytesReader} {orig xs : List Pod16}
    {i j : Nat} {v sentVal : Pod16}
    (hSent : ∀ x ∈ orig, reader.lexLt x sentVal = false)
    (hInv : InsHoleInv reader.lexLt orig xs i j v) :
    reader.lexLt v sentVal = false := by
  have hPerm : (xs.set j v).Perm orig := hInv.2.2.2.1
  have hj : j < xs.length := by have := hInv.2.1; have := hInv.2.2.1; omega
  have hMem : v ∈ xs.set j v := by
    have hm := List.getElem_mem (l := xs.set j v) (n := j) (by simp [hj])
    rwa [List.getElem_set_self (by simp [hj])] at hm
  exact hSent v (hPerm.subset hMem)

private theorem bv64_add_16_mul_step (first : BitVec 64) (i : Nat) :
    first + BitVec.ofNat 64 (16 * i) + 16#64 = first + BitVec.ofNat 64 (16 * (i + 1)) := by
  rw [show 16 * (i + 1) = 16 * i + 16 by omega, BitVec.ofNat_add]; bv_omega

private theorem bv64_add_16_mul_pred_plus16 (first : BitVec 64) {i : Nat} (hi : 1 ≤ i) :
    first + BitVec.ofNat 64 (16 * (i - 1)) + 16#64 = first + BitVec.ofNat 64 (16 * i) := by
  rw [show 16 * i = 16 * (i - 1) + 16 by omega, BitVec.ofNat_add]; bv_omega

private theorem bv64_add_16_mul_pred_plus24 (first : BitVec 64) {i : Nat} (hi : 1 ≤ i) :
    first + BitVec.ofNat 64 (16 * (i - 1)) + 24#64 = first + BitVec.ofNat 64 (16 * i) + 8#64 := by
  rw [show 16 * i = 16 * (i - 1) + 16 by omega, BitVec.ofNat_add]; bv_omega

/-! ## 1. Guarded Insertion Sort (`B43`–`B67`) -/

private theorem wpLexIntro_B61_innerCmp_guarded
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {reader : SliceBytesReader} {v cand : Pod16}
    {last first curPtr candPtr holePtr : BitVec 64} {R : SepProp}
    (hv : reader.valid v) (hc : reader.valid cand)
    (hGe : reader.lexLt v cand = false →
      (reader.mem ∗ R) ⊢ wpLexIntroBlk ext onExit ab post tailPost 45
        [.int .w64 last, .int .w64 first, .int .w64 curPtr,
         .int .w64 v.2, .int .w64 v.1, .int .w64 holePtr])
    (hLt : reader.lexLt v cand = true →
      (reader.mem ∗ R) ⊢ wpLexIntroBlk ext onExit ab post tailPost 66
        [.int .w64 last, .int .w64 first, .int .w64 curPtr,
         .int .w64 v.2, .int .w64 candPtr, .int .w64 v.1, .int .w64 holePtr]) :
    ∀ (rem k : Nat),
      k < v.2.toNat → k < cand.2.toNat →
      rem = min (v.2.toNat - k) (cand.2.toNat - k) →
      reader.lexLt v cand = bytesLt ((reader.bytesOf v).drop k) ((reader.bytesOf cand).drop k) →
      (reader.mem ∗ R) ⊢
        wpLexIntroBlk ext onExit ab post tailPost 61
          [.int .w64 last, .int .w64 first, .int .w64 curPtr,
           .int .w64 v.2, .int .w64 candPtr, .int .w64 v.1, .int .w64 holePtr,
           .int .w64 (BitVec.ofNat 64 (v.2.toNat - 1 - k)),
           .int .w64 (cand.1 + BitVec.ofNat 64 k),
           .int .w64 (v.1 + BitVec.ofNat 64 k),
           .int .w64 (BitVec.ofNat 64 (cand.2.toNat - 1 - k))] := by
  have hB65 : ∀ (flag : BitVec 64),
      (BitVec.truncate 32 flag == 0#32) = !reader.lexLt v cand →
      (reader.mem ∗ R) ⊢ wpLexIntroBlk ext onExit ab post tailPost 65
        [.int .w64 last, .int .w64 first, .int .w64 curPtr,
         .int .w64 v.2, .int .w64 candPtr, .int .w64 v.1, .int .w64 holePtr,
         .int .w64 flag] := by
    intro flag hF
    prog_enter; prog_pure_n 3; prog_term; prog_term
    rw [hF]
    cases hR : reader.lexLt v cand with
    | false => simp only [Bool.not_false, ↓reduceIte]; exact hGe hR
    | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hLt hR
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
      intro k hkV hkC hRem hEq
      have hLenV : (reader.bytesOf v).length = v.2.toNat := reader.len_eq v hv
      have hLenC : (reader.bytesOf cand).length = cand.2.toNat := reader.len_eq cand hc
      have hkV' : k < (reader.bytesOf v).length := by omega
      have hkC' : k < (reader.bytesOf cand).length := by omega
      prog_enter; prog_pure_n 2
      refine wpLexIntroOps_load_reader_byte hv hkV (by simp [envGet]) ?_
      prog_pure_n 3
      refine wpLexIntroOps_load_reader_byte hc hkC (by simp [envGet]) ?_
      prog_pure_n 4; prog_term; prog_term
      rw [bv8_zext32_ult]
      by_cases hB : (reader.bytesOf v)[k]'hkV' < (reader.bytesOf cand)[k]'hkC'
      · simp only [hB, decide_true, ↓reduceIte]
        exact hLt (by rw [hEq]; exact bytesLt_drop_true_of_lt hkV' hkC' hB)
      · simp only [hB, decide_false, Bool.false_eq_true, ↓reduceIte]
        -- B62: test bC < bV
        prog_enter; prog_pure_n 3; prog_term; prog_term
        rw [bv8_zext64_trunc32, bv8_zext64_trunc32, bv8_zext32_ult]
        by_cases hGt : (reader.bytesOf cand)[k]'hkC' < (reader.bytesOf v)[k]'hkV'
        · simp only [hGt, decide_true, ↓reduceIte]
          exact hGe (by rw [hEq]; exact bytesLt_drop_false_of_gt hkV' hkC' hB hGt)
        · simp only [hGt, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hStepEq : reader.lexLt v cand =
              bytesLt ((reader.bytesOf v).drop (k + 1)) ((reader.bytesOf cand).drop (k + 1)) := by
            rw [hEq]; exact bytesLt_drop_step_eq hkV' hkC' hB hGt
          -- B63: check remV == 0
          prog_enter; prog_pure_n 8; prog_term; prog_term
          have hRemVEq : (BitVec.ofNat 64 (v.2.toNat - 1 - k) == 0#64) =
              decide (v.2.toNat - 1 - k = 0) := bv64_ofNat_eq_zero (by omega)
          have hRemCEq : (BitVec.ofNat 64 (cand.2.toNat - 1 - k) == 0#64) =
              decide (cand.2.toNat - 1 - k = 0) := bv64_ofNat_eq_zero (by omega)
          simp only [hRemVEq, hRemCEq]
          by_cases hEndV : v.2.toNat - 1 - k = 0
          · simp only [hEndV, decide_true, ↓reduceIte]
            have hDropV : (reader.bytesOf v).drop (k + 1) = [] := List.drop_eq_nil_of_le (by omega)
            rw [hDropV] at hStepEq
            refine hB65 _ ?_
            by_cases hEndC : cand.2.toNat - 1 - k = 0
            · have hDropC : (reader.bytesOf cand).drop (k + 1) = [] :=
                List.drop_eq_nil_of_le (by omega)
              rw [hDropC] at hStepEq; simp [hEndC, hStepEq, bytesLt]
            · have hPos : 0 < ((reader.bytesOf cand).drop (k + 1)).length := by simp; omega
              cases hD : (reader.bytesOf cand).drop (k + 1) with
              | nil => simp [hD] at hPos
              | cons _ _ => rw [hD] at hStepEq; simp [hEndC, hStepEq, bytesLt]
          · simp only [hEndV, decide_false, Bool.false_eq_true, ↓reduceIte]
            -- B64: check remC != 0
            prog_enter; prog_pure_n 8; prog_term; prog_term
            have hRemCNe : (BitVec.ofNat 64 (cand.2.toNat - 1 - k) != 0#64) =
                decide (cand.2.toNat - 1 - k ≠ 0) := by
              rw [bne, bv64_ofNat_eq_zero (by omega)]
              by_cases h : cand.2.toNat - 1 - k = 0 <;> simp [h]
            rw [hRemCNe]
            by_cases hEndC : cand.2.toNat - 1 - k = 0
            · simp only [hEndC, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
              have hDropC : (reader.bytesOf cand).drop (k + 1) = [] :=
                List.drop_eq_nil_of_le (by omega)
              rw [hDropC] at hStepEq
              have hRes : reader.lexLt v cand = false := by
                rw [hStepEq]; cases (reader.bytesOf v).drop (k + 1) <;> rfl
              exact hB65 _ (by simp [hRes])
            · simp only [hEndC, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
              have hPV : v.1 + BitVec.ofNat 64 k + 1#64 = v.1 + BitVec.ofNat 64 (k + 1) := by
                rw [BitVec.ofNat_add]; bv_omega
              have hPC : cand.1 + BitVec.ofNat 64 k + 1#64 = cand.1 + BitVec.ofNat 64 (k + 1) := by
                rw [BitVec.ofNat_add]; bv_omega
              rw [hPV, hPC, bv64_sub1_ofNat_pred hEndV (by omega),
                  bv64_sub1_ofNat_pred hEndC (by omega)]
              exact ih (min (v.2.toNat - (k + 1)) (cand.2.toNat - (k + 1))) (by omega)
                (k + 1) (by omega) (by omega) rfl hStepEq

private theorem wpLexIntro_B58_inner_guarded
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {reader : SliceBytesReader} {orig : List Pod16}
    {last first : BitVec 64} {i : Nat} {v : Pod16} {F : SepProp}
    (hi : i < orig.length)
    (hBound : 16 * orig.length ≤ 2 ^ 48)
    (hValidOrig : ∀ x ∈ orig, reader.valid x)
    (hDone : ∀ ys : List Pod16, ys.Perm orig → PrefixSorted reader.lexLt ys (i + 1) →
      (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ F) ⊢
        wpLexIntroBlk ext onExit ab post tailPost 47
          [.int .w64 last, .int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * i))]) :
    ∀ (j : Nat) (cur : List Pod16),
      1 ≤ j → j ≤ i →
      InsHoleInv reader.lexLt orig cur i j v →
      (ptsTo first .full (pod16ListBytes cur) ∗ reader.mem ∗ F) ⊢
        wpLexIntroBlk ext onExit ab post tailPost 58
          [.int .w64 last, .int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * i)),
           .int .w64 v.2,
           .int .w64 (first + BitVec.ofNat 64 (16 * j)),
           .int .w64 v.1,
           .int .w64 (first + BitVec.ofNat 64 (16 * j))] := by
  -- Helper for B46 (store v into holePtr = first + 16 * hIdx -> B47)
  have hB46 : ∀ (cur : List Pod16) (hIdx : Nat) (hh : hIdx < cur.length),
      cur.length = orig.length →
      (cur.set hIdx v).Perm orig →
      PrefixSorted reader.lexLt (cur.set hIdx v) (i + 1) →
      (ptsTo first .full (pod16ListBytes cur) ∗ reader.mem ∗ F) ⊢
        wpLexIntroBlk ext onExit ab post tailPost 46
          [.int .w64 last, .int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * i)),
           .int .w64 v.2, .int .w64 (first + BitVec.ofNat 64 (16 * hIdx)), .int .w64 v.1] := by
    intro cur hIdx hh hLen hP hPref
    prog_enter
    refine wpLexIntroOps_store_pod16_lo (i := hIdx) (lo' := v.1) hh (by omega)
      (by simp [envGet]) (by simp [envGet]) ?_
    prog_pure_n 2
    refine wpLexIntroOps_store_pod16_hi (i := hIdx) (hi' := v.2) (by simp [hh]) (by simp; omega)
      (by simp [envGet]) (by simp [envGet]) ?_
    prog_term; prog_term
    rw [list_set_pod16_pair cur hh v]
    exact hDone (cur.set hIdx v) hP hPref
  intro j
  induction j with
  | zero => intro _ h1; omega
  | succ j' ih =>
      intro cur _ hji hInv
      have hLen : cur.length = orig.length := hInv.1
      have hjLt : j' + 1 < cur.length := by omega
      have hj'Lt : j' < cur.length := by omega
      have ⟨hvValid, hCurValid⟩ := valid_of_insHoleInv hValidOrig hInv
      have hcValid : reader.valid (cur[j']'hj'Lt) := hCurValid j' hj'Lt (by omega)
      let cand := cur[j']'hj'Lt
      have hCandAddr : first + BitVec.ofNat 64 (16 * (j' + 1)) + 0xfffffffffffffff0#64 =
          first + BitVec.ofNat 64 (16 * j') := by
        simpa using bv64_16_mul_add_neg16 first (i := j' + 1) (by omega)
      -- Continuation on v >= cand -> B45 -> B46 -> B47
      have hGe : reader.lexLt v cand = false →
          (reader.mem ∗ ptsTo first .full (pod16ListBytes cur) ∗ F) ⊢
            wpLexIntroBlk ext onExit ab post tailPost 45
              [.int .w64 last, .int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * i)),
               .int .w64 v.2, .int .w64 v.1, .int .w64 (first + BitVec.ofNat 64 (16 * (j' + 1)))] := by
        intro hFalse
        prog_enter; prog_pure_n 2; prog_term; prog_term
        have ⟨hP, hPref⟩ := insHoleInv_finish_ge (strictWeakOrder_lexLt reader) hInv hFalse
        exact Entails.trans (by sep_perm) (hB46 cur (j' + 1) hjLt hLen hP hPref)
      -- Continuation on v < cand -> B66 (shift cand to hole j'+1)
      have hLt : reader.lexLt v cand = true →
          (reader.mem ∗ ptsTo first .full (pod16ListBytes cur) ∗ F) ⊢
            wpLexIntroBlk ext onExit ab post tailPost 66
              [.int .w64 last, .int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * i)),
               .int .w64 v.2,
               .int .w64 (first + BitVec.ofNat 64 (16 * j')),
               .int .w64 v.1,
               .int .w64 (first + BitVec.ofNat 64 (16 * (j' + 1)))] := by
        intro hTrue
        have hInvNext := insHoleInv_step_shift hInv hTrue
        prog_enter
        refine Entails.trans (by sep_perm :
          (reader.mem ∗ ptsTo first .full (pod16ListBytes cur) ∗ F) ⊢
          ptsTo first .full (pod16ListBytes cur) ∗ (reader.mem ∗ F)) ?_
        refine wpLexIntroOps_load_pod16_v128 (i := j') hj'Lt (by omega) (by simp [envGet]) ?_
        refine wpLexIntroOps_store_pod16_v128 (i := j' + 1) (v := cand) hjLt (by omega)
          (by simp [envGet]) (by simp [envGet, cand]) ?_
        prog_pure_n 3; prog_term; prog_term
        have hEqFirst : (first + BitVec.ofNat 64 (16 * j') != first) = decide (j' ≠ 0) := by
          rw [bne, show (first + BitVec.ofNat 64 (16 * j') == first) =
              (first + BitVec.ofNat 64 (16 * j') == first + BitVec.ofNat 64 (16 * 0)) by simp,
            bv64_add_16_mul_eq_iff first (by omega) (by omega)]
          cases j' <;> simp
        rw [hEqFirst]
        cases j' with
        | zero =>
            simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
            -- B67 -> B46 -> B47
            prog_enter; prog_pure_n 2; prog_term; prog_term
            have ⟨hP, hPref⟩ := insHoleInv_finish_zero (strictWeakOrder_lexLt reader) hInvNext
            simpa using hB46 (cur.set 1 cand) 0 (by simp; omega) (by simp [hLen]) hP hPref
        | succ j'' =>
            simp only [ne_eq, Nat.succ_ne_zero, not_false_eq_true, decide_true, ↓reduceIte]
            exact ih (cur.set (j'' + 2) cand) (by omega) (by omega) hInvNext
      -- Helper for B65
      have hB65 : ∀ (flag : BitVec 64),
          (BitVec.truncate 32 flag == 0#32) = !reader.lexLt v cand →
          (ptsTo first .full (pod16ListBytes cur) ∗ reader.mem ∗ F) ⊢
            wpLexIntroBlk ext onExit ab post tailPost 65
              [.int .w64 last, .int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * i)),
               .int .w64 v.2,
               .int .w64 (first + BitVec.ofNat 64 (16 * j')),
               .int .w64 v.1,
               .int .w64 (first + BitVec.ofNat 64 (16 * (j' + 1))),
               .int .w64 flag] := by
        intro flag hF
        prog_enter; prog_pure_n 3; prog_term; prog_term
        rw [hF]
        cases hR : reader.lexLt v cand with
        | false => simp only [Bool.not_false, ↓reduceIte]; exact Entails.trans (by sep_perm) (hGe hR)
        | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact Entails.trans (by sep_perm) (hLt hR)
      -- B58: load cand.1 and cand.2, check empty cases
      prog_enter; prog_pure_n 2
      refine wpLexIntroOps_load_pod16_lo (i := j') hj'Lt (by omega)
        (by simp [envGet, hCandAddr]) ?_
      prog_pure_n 2
      refine wpLexIntroOps_load_pod16_hi (i := j') hj'Lt (by omega)
        (by simp [envGet, hCandAddr]) ?_
      prog_pure_n 8; prog_term; prog_term
      simp only [hCandAddr, bv64_eq_zero_iff]
      by_cases hv0 : v.2.toNat = 0
      · simp only [hv0, decide_true, ↓reduceIte]
        have hRes := bytesLt_of_zero_left reader hvValid hcValid hv0
        refine hB65 _ ?_
        by_cases hc0 : (cur[j']'hj'Lt).2.toNat = 0 <;> simp [hc0, hRes, cand]
      · simp only [hv0, decide_false, Bool.false_eq_true, ↓reduceIte]
        -- B59: test cand.2 == 0
        prog_enter; prog_pure_n 2; prog_term; prog_term
        simp only [bv64_eq_zero_iff]
        by_cases hc0 : (cur[j']'hj'Lt).2.toNat = 0
        · simp only [hc0, decide_true, ↓reduceIte]
          have hRes := bytesLt_of_zero_right reader (a := v) hcValid hc0
          exact hB65 _ (by simp [hRes, cand])
        · simp only [hc0, decide_false, Bool.false_eq_true, ↓reduceIte]
          -- B60 -> B61 byte-compare loop
          prog_enter; prog_pure_n 6; prog_term; prog_term
          rw [bv64_sub1_init hv0, bv64_sub1_init hc0]
          have hLoop := wpLexIntro_B61_innerCmp_guarded hvValid hcValid hGe hLt
            (min (v.2.toNat - 0) (cand.2.toNat - 0)) 0 (by omega) (by omega) rfl
            (by simp [SliceBytesReader.lexLt])
          simpa only [BitVec.add_zero, Nat.sub_zero, cand] using
            Entails.trans (by sep_perm) hLoop

private theorem wpLexIntro_B51_outerCmp_guarded
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {reader : SliceBytesReader} {v prev : Pod16}
    {last first curPtr prevPtr : BitVec 64} {R : SepProp}
    (hv : reader.valid v) (hp : reader.valid prev)
    (hGe : reader.lexLt v prev = false →
      (reader.mem ∗ R) ⊢ wpLexIntroBlk ext onExit ab post tailPost 47
        [.int .w64 last, .int .w64 first, .int .w64 curPtr])
    (hLt : reader.lexLt v prev = true →
      (reader.mem ∗ R) ⊢ wpLexIntroBlk ext onExit ab post tailPost 56
        [.int .w64 last, .int .w64 first, .int .w64 curPtr,
         .int .w64 v.2, .int .w64 v.1, .int .w64 prevPtr]) :
    ∀ (rem k : Nat),
      k < v.2.toNat → k < prev.2.toNat →
      rem = min (v.2.toNat - k) (prev.2.toNat - k) →
      reader.lexLt v prev = bytesLt ((reader.bytesOf v).drop k) ((reader.bytesOf prev).drop k) →
      (reader.mem ∗ R) ⊢
        wpLexIntroBlk ext onExit ab post tailPost 51
          [.int .w64 last, .int .w64 first, .int .w64 curPtr, .int .w64 v.2,
           .int .w64 (prev.1 + BitVec.ofNat 64 k), .int .w64 v.1, .int .w64 prevPtr,
           .int .w64 (v.1 + BitVec.ofNat 64 k),
           .int .w64 (BitVec.ofNat 64 (v.2.toNat - 1 - k)),
           .int .w64 (BitVec.ofNat 64 (prev.2.toNat - 1 - k))] := by
  have hB55 : ∀ (flag : BitVec 64),
      (BitVec.truncate 32 flag == 0#32) = !reader.lexLt v prev →
      (reader.mem ∗ R) ⊢ wpLexIntroBlk ext onExit ab post tailPost 55
        [.int .w64 last, .int .w64 first, .int .w64 curPtr,
         .int .w64 v.2, .int .w64 v.1, .int .w64 prevPtr, .int .w64 flag] := by
    intro flag hF
    prog_enter; prog_pure_n 3; prog_term; prog_term
    rw [hF]
    cases hR : reader.lexLt v prev with
    | false => simp only [Bool.not_false, ↓reduceIte]; exact hGe hR
    | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hLt hR
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
      intro k hkV hkP hRem hEq
      have hLenV : (reader.bytesOf v).length = v.2.toNat := reader.len_eq v hv
      have hLenP : (reader.bytesOf prev).length = prev.2.toNat := reader.len_eq prev hp
      have hkV' : k < (reader.bytesOf v).length := by omega
      have hkP' : k < (reader.bytesOf prev).length := by omega
      prog_enter; prog_pure_n 2
      refine wpLexIntroOps_load_reader_byte hv hkV (by simp [envGet]) ?_
      prog_pure_n 3
      refine wpLexIntroOps_load_reader_byte hp hkP (by simp [envGet]) ?_
      prog_pure_n 4; prog_term; prog_term
      rw [bv8_zext32_ult]
      by_cases hB : (reader.bytesOf v)[k]'hkV' < (reader.bytesOf prev)[k]'hkP'
      · simp only [hB, decide_true, ↓reduceIte]
        exact hLt (by rw [hEq]; exact bytesLt_drop_true_of_lt hkV' hkP' hB)
      · simp only [hB, decide_false, Bool.false_eq_true, ↓reduceIte]
        -- B52: test bP < bV
        prog_enter; prog_pure_n 3; prog_term; prog_term
        rw [bv8_zext64_trunc32, bv8_zext64_trunc32, bv8_zext32_ult]
        by_cases hGt : (reader.bytesOf prev)[k]'hkP' < (reader.bytesOf v)[k]'hkV'
        · simp only [hGt, decide_true, ↓reduceIte]
          exact hGe (by rw [hEq]; exact bytesLt_drop_false_of_gt hkV' hkP' hB hGt)
        · simp only [hGt, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hStepEq : reader.lexLt v prev =
              bytesLt ((reader.bytesOf v).drop (k + 1)) ((reader.bytesOf prev).drop (k + 1)) := by
            rw [hEq]; exact bytesLt_drop_step_eq hkV' hkP' hB hGt
          -- B53: check remV == 0
          prog_enter; prog_pure_n 8; prog_term; prog_term
          have hRemVEq : (BitVec.ofNat 64 (v.2.toNat - 1 - k) == 0#64) =
              decide (v.2.toNat - 1 - k = 0) := bv64_ofNat_eq_zero (by omega)
          have hRemPEq : (BitVec.ofNat 64 (prev.2.toNat - 1 - k) == 0#64) =
              decide (prev.2.toNat - 1 - k = 0) := bv64_ofNat_eq_zero (by omega)
          simp only [hRemVEq, hRemPEq]
          by_cases hEndV : v.2.toNat - 1 - k = 0
          · simp only [hEndV, decide_true, ↓reduceIte]
            have hDropV : (reader.bytesOf v).drop (k + 1) = [] := List.drop_eq_nil_of_le (by omega)
            rw [hDropV] at hStepEq
            refine hB55 _ ?_
            by_cases hEndP : prev.2.toNat - 1 - k = 0
            · have hDropP : (reader.bytesOf prev).drop (k + 1) = [] :=
                List.drop_eq_nil_of_le (by omega)
              rw [hDropP] at hStepEq; simp [hEndP, hStepEq, bytesLt]
            · have hPos : 0 < ((reader.bytesOf prev).drop (k + 1)).length := by simp; omega
              cases hD : (reader.bytesOf prev).drop (k + 1) with
              | nil => simp [hD] at hPos
              | cons _ _ => rw [hD] at hStepEq; simp [hEndP, hStepEq, bytesLt]
          · simp only [hEndV, decide_false, Bool.false_eq_true, ↓reduceIte]
            -- B54: check remP != 0
            prog_enter; prog_pure_n 8; prog_term; prog_term
            have hRemPNe : (BitVec.ofNat 64 (prev.2.toNat - 1 - k) != 0#64) =
                decide (prev.2.toNat - 1 - k ≠ 0) := by
              rw [bne, bv64_ofNat_eq_zero (by omega)]
              by_cases h : prev.2.toNat - 1 - k = 0 <;> simp [h]
            simp only [hRemPNe]
            by_cases hEndP : prev.2.toNat - 1 - k = 0
            · simp only [hEndP, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
              have hDropP : (reader.bytesOf prev).drop (k + 1) = [] :=
                List.drop_eq_nil_of_le (by omega)
              rw [hDropP] at hStepEq
              have hRes : reader.lexLt v prev = false := by
                rw [hStepEq]; cases (reader.bytesOf v).drop (k + 1) <;> rfl
              exact hB55 _ (by simp [hRes])
            · simp only [hEndP, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
              have hPV : v.1 + BitVec.ofNat 64 k + 1#64 = v.1 + BitVec.ofNat 64 (k + 1) := by
                rw [BitVec.ofNat_add]; bv_omega
              have hPP : prev.1 + BitVec.ofNat 64 k + 1#64 = prev.1 + BitVec.ofNat 64 (k + 1) := by
                rw [BitVec.ofNat_add]; bv_omega
              rw [hPV, hPP, bv64_sub1_ofNat_pred hEndV (by omega),
                  bv64_sub1_ofNat_pred hEndP (by omega)]
              exact ih (min (v.2.toNat - (k + 1)) (prev.2.toNat - (k + 1))) (by omega)
                (k + 1) (by omega) (by omega) rfl hStepEq

private theorem wpLexIntro_B48_outer_guarded
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {reader : SliceBytesReader} {orig : List Pod16}
    {last first : BitVec 64} {F : SepProp}
    (hLast : last = first + BitVec.ofNat 64 (16 * orig.length))
    (hBound : 16 * orig.length ≤ 2 ^ 48)
    (hValidOrig : ∀ x ∈ orig, reader.valid x)
    (hPost : ∀ ys : List Pod16, ys.Perm orig → SortedBy reader.lexLt ys →
      (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ F) ⊢ post []) :
    ∀ (rem i : Nat) (cur : List Pod16),
      1 ≤ i → i < orig.length → rem = orig.length - i →
      cur.Perm orig →
      PrefixSorted reader.lexLt cur i →
      (ptsTo first .full (pod16ListBytes cur) ∗ reader.mem ∗ F) ⊢
        wpLexIntroBlk ext onExit ab post tailPost 48
          [.int .w64 last, .int .w64 first,
           .int .w64 (first + BitVec.ofNat 64 (16 * (i - 1))),
           .int .w64 (first + BitVec.ofNat 64 (16 * i))] := by
  intro rem
  induction rem with
  | zero => intro _ _ _ hi hRem; omega
  | succ rem' ih =>
      intro i cur hi1 hiLt hRem hPerm hPref
      have hLen : cur.length = orig.length := hPerm.length_eq
      have hValidCur : ∀ x ∈ cur, reader.valid x := valid_of_perm_is hValidOrig hPerm
      have hiCur : i < cur.length := by omega
      have hpCur : i - 1 < cur.length := by omega
      let v := cur[i]'hiCur
      let prev := cur[i - 1]'hpCur
      have hvValid : reader.valid v := hValidCur v (List.getElem_mem hiCur)
      have hpValid : reader.valid prev := hValidCur prev (List.getElem_mem hpCur)
      -- B47 continuation after placing element i into sorted prefix [0..i+1)
      have hB47 : ∀ ys : List Pod16, ys.Perm orig → PrefixSorted reader.lexLt ys (i + 1) →
          (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ F) ⊢
            wpLexIntroBlk ext onExit ab post tailPost 47
              [.int .w64 last, .int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * i))] := by
        intro ys hPY hPrefY
        prog_enter; prog_pure_n 3; prog_term; prog_term
        rw [bv64_add_16_mul_step first i, hLast,
            bv64_add_16_mul_eq_iff first (by omega) (by omega)]
        by_cases hDone : i + 1 = orig.length
        · simp only [hDone, decide_true, ↓reduceIte]
          have hLenY : ys.length = orig.length := hPY.length_eq
          exact wpLexIntro_B74_ret
            (hPost ys hPY (sortedBy_of_prefixSorted_ge (by omega) hPrefY))
        · simp only [hDone, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hPrev : first + BitVec.ofNat 64 (16 * i) =
              first + BitVec.ofNat 64 (16 * ((i + 1) - 1)) := by simp
          rw [← hLast, hPrev]
          exact ih (i + 1) ys (by omega) (by omega) (by omega) hPY hPrefY
      -- Continuation on v >= prev -> B47
      have hGe : reader.lexLt v prev = false →
          (reader.mem ∗ ptsTo first .full (pod16ListBytes cur) ∗ F) ⊢
            wpLexIntroBlk ext onExit ab post tailPost 47
              [.int .w64 last, .int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * i))] := by
        intro hFalse
        exact Entails.trans (by sep_perm)
          (hB47 cur hPerm (prefixSorted_step_no_shift (strictWeakOrder_lexLt reader) hiCur (by omega) hPref hFalse))
      -- Continuation on v < prev -> B56 (shift prev to i, enter B46 if i=1 else B57->B58)
      have hLt : reader.lexLt v prev = true →
          (reader.mem ∗ ptsTo first .full (pod16ListBytes cur) ∗ F) ⊢
            wpLexIntroBlk ext onExit ab post tailPost 56
              [.int .w64 last, .int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * i)),
               .int .w64 v.2, .int .w64 v.1, .int .w64 (first + BitVec.ofNat 64 (16 * (i - 1)))] := by
        intro hTrue
        have hInv0 : InsHoleInv reader.lexLt orig cur i i v := insHoleInv_init hPerm hiCur hPref
        have hInv0' : InsHoleInv reader.lexLt orig cur i ((i - 1) + 1) v := by
          rwa [show (i - 1) + 1 = i by omega]
        have hInv1 : InsHoleInv reader.lexLt orig (cur.set ((i - 1) + 1) prev) i (i - 1) v :=
          insHoleInv_step_shift hInv0' hTrue
        have hSetEq : cur.set ((i - 1) + 1) prev = cur.set i prev := by congr 1; omega
        rw [hSetEq] at hInv1
        prog_enter
        refine Entails.trans (by sep_perm :
          (reader.mem ∗ ptsTo first .full (pod16ListBytes cur) ∗ F) ⊢
          ptsTo first .full (pod16ListBytes cur) ∗ (reader.mem ∗ F)) ?_
        refine wpLexIntroOps_load_pod16_v128 (i := i - 1) hpCur (by omega) (by simp [envGet]) ?_
        prog_pure_n 3
        refine wpLexIntroOps_store_pod16_v128 (i := i) (v := prev) hiCur (by omega)
          (by simp [envGet]) (by simp [envGet, prev]) ?_
        prog_term; prog_term
        have hEqFirst : (first + BitVec.ofNat 64 (16 * (i - 1)) == first) = decide (i - 1 = 0) := by
          rw [show (first + BitVec.ofNat 64 (16 * (i - 1)) == first) =
              (first + BitVec.ofNat 64 (16 * (i - 1)) == first + BitVec.ofNat 64 (16 * 0)) by simp,
            bv64_add_16_mul_eq_iff first (by omega) (by omega)]
        rw [hEqFirst]
        by_cases hI1 : i - 1 = 0
        · simp only [hI1, decide_true, ↓reduceIte]
          -- B46: store v at first + 0 -> B47
          have hInvZero : InsHoleInv reader.lexLt orig (cur.set i prev) i 0 v := by rwa [hI1] at hInv1
          have ⟨hP, hPrefY⟩ := insHoleInv_finish_zero (strictWeakOrder_lexLt reader) hInvZero
          prog_enter
          refine wpLexIntroOps_store_pod16_lo (i := 0) (lo' := v.1) (by simp; omega) (by simp; omega)
            (by simp [envGet]) (by simp [envGet]) ?_
          prog_pure_n 2
          refine wpLexIntroOps_store_pod16_hi (i := 0) (hi' := v.2) (by simp; omega) (by simp; omega)
            (by simp [envGet]) (by simp [envGet]) ?_
          prog_term; prog_term
          rw [list_set_pod16_pair (cur.set i prev) (by simp; omega) v]
          exact hB47 ((cur.set i prev).set 0 v) hP hPrefY
        · simp only [hI1, decide_false, Bool.false_eq_true, ↓reduceIte]
          -- B57 -> B58 inner guarded loop
          prog_enter; prog_pure_n 2; prog_term; prog_term
          exact wpLexIntro_B58_inner_guarded hiLt hBound hValidOrig hB47
            (i - 1) (cur.set i prev) (by omega) (by omega) hInv1
      -- Helper for B55
      have hB55 : ∀ (flag : BitVec 64),
          (BitVec.truncate 32 flag == 0#32) = !reader.lexLt v prev →
          (ptsTo first .full (pod16ListBytes cur) ∗ reader.mem ∗ F) ⊢
            wpLexIntroBlk ext onExit ab post tailPost 55
              [.int .w64 last, .int .w64 first, .int .w64 (first + BitVec.ofNat 64 (16 * i)),
               .int .w64 v.2, .int .w64 v.1, .int .w64 (first + BitVec.ofNat 64 (16 * (i - 1))),
               .int .w64 flag] := by
        intro flag hF
        prog_enter; prog_pure_n 3; prog_term; prog_term
        rw [hF]
        cases hR : reader.lexLt v prev with
        | false => simp only [Bool.not_false, ↓reduceIte]; exact Entails.trans (by sep_perm) (hGe hR)
        | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact Entails.trans (by sep_perm) (hLt hR)
      -- B48: load prev.2, v.1, v.2, check empty cases
      prog_enter; prog_pure_n 6
      refine wpLexIntroOps_load_pod16_hi (i := i - 1) hpCur (by omega)
        (by simp [envGet]) ?_
      prog_pure_n 2
      refine wpLexIntroOps_load_pod16_lo (i := i) hiCur (by omega)
        (by simp [envGet, bv64_add_16_mul_pred_plus16 first hi1]) ?_
      prog_pure_n 2
      refine wpLexIntroOps_load_pod16_hi (i := i) hiCur (by omega)
        (by simp [envGet, bv64_add_16_mul_pred_plus24 first hi1]) ?_
      prog_pure_n 8; prog_term; prog_term
      simp only [bv64_eq_zero_iff]
      by_cases hv0 : (cur[i]'hiCur).2.toNat = 0
      · simp only [hv0, decide_true, ↓reduceIte]
        have hRes := bytesLt_of_zero_left reader hvValid hpValid hv0
        refine hB55 _ ?_
        by_cases hp0 : (cur[i - 1]'hpCur).2.toNat = 0 <;> simp [hp0, hRes, prev]
      · simp only [hv0, decide_false, Bool.false_eq_true, ↓reduceIte]
        -- B49: test prev.2 == 0
        prog_enter; prog_pure_n 2; prog_term; prog_term
        simp only [bv64_eq_zero_iff]
        by_cases hp0 : (cur[i - 1]'hpCur).2.toNat = 0
        · simp only [hp0, decide_true, ↓reduceIte]
          have hRes := bytesLt_of_zero_right reader (a := v) hpValid hp0
          exact hB55 _ (by simp [hRes])
        · simp only [hp0, decide_false, Bool.false_eq_true, ↓reduceIte]
          -- B50: load prev.1 and enter B51 loop
          prog_enter
          refine wpLexIntroOps_load_pod16_lo (i := i - 1) hpCur (by omega) (by simp [envGet]) ?_
          prog_pure_n 6; prog_term; prog_term
          rw [bv64_sub1_init hv0, bv64_sub1_init hp0]
          have hLoop := wpLexIntro_B51_outerCmp_guarded hvValid hpValid hGe hLt
            (min (v.2.toNat - 0) (prev.2.toNat - 0)) 0
            (by change 0 < (cur[i]'hiCur).2.toNat; omega)
            (by change 0 < (cur[i - 1]'hpCur).2.toNat; omega) rfl
            (by simp [SliceBytesReader.lexLt])
          simpa only [BitVec.add_zero, Nat.sub_zero, v, prev] using
            Entails.trans (by sep_perm) hLoop

/-! ## 2. Unguarded Insertion Sort (`B73`, `B75`–`B94`) -/

private theorem wpLexIntro_B90_innerCmp_unguarded
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {reader : SliceBytesReader} {v cand : Pod16}
    {last curPtr nextCandPtr curHolePtr : BitVec 64} {R : SepProp}
    (hv : reader.valid v) (hc : reader.valid cand)
    (hGe : reader.lexLt v cand = false →
      (reader.mem ∗ R) ⊢ wpLexIntroBlk ext onExit ab post tailPost 75
        [.int .w64 last, .int .w64 curPtr, .int .w64 v.2,
         .int .w64 v.1, .int .w64 curHolePtr])
    (hLt : reader.lexLt v cand = true →
      (reader.mem ∗ R) ⊢ wpLexIntroBlk ext onExit ab post tailPost 87
        [.int .w64 last, .int .w64 curPtr, .int .w64 nextCandPtr,
         .int .w64 v.2, .int .w64 v.1, .int .w64 curHolePtr]) :
    ∀ (rem k : Nat),
      k < v.2.toNat → k < cand.2.toNat →
      rem = min (v.2.toNat - k) (cand.2.toNat - k) →
      reader.lexLt v cand = bytesLt ((reader.bytesOf v).drop k) ((reader.bytesOf cand).drop k) →
      (reader.mem ∗ R) ⊢
        wpLexIntroBlk ext onExit ab post tailPost 90
          [.int .w64 last, .int .w64 curPtr, .int .w64 nextCandPtr, .int .w64 v.2,
           .int .w64 (cand.1 + BitVec.ofNat 64 k), .int .w64 v.1, .int .w64 curHolePtr,
           .int .w64 (BitVec.ofNat 64 (cand.2.toNat - 1 - k)),
           .int .w64 (v.1 + BitVec.ofNat 64 k),
           .int .w64 (BitVec.ofNat 64 (v.2.toNat - 1 - k))] := by
  have hB86 : ∀ (flag : BitVec 64),
      ((flag &&& 1#64) == 0#64) = !reader.lexLt v cand →
      (reader.mem ∗ R) ⊢ wpLexIntroBlk ext onExit ab post tailPost 86
        [.int .w64 last, .int .w64 curPtr, .int .w64 nextCandPtr,
         .int .w64 v.2, .int .w64 v.1, .int .w64 curHolePtr, .int .w64 flag] := by
    intro flag hF
    prog_enter; prog_pure_n 4; prog_term; prog_term
    rw [hF]
    cases hR : reader.lexLt v cand with
    | false => simp only [Bool.not_false, ↓reduceIte]; exact hGe hR
    | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hLt hR
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
      intro k hkV hkC hRem hEq
      have hLenV : (reader.bytesOf v).length = v.2.toNat := reader.len_eq v hv
      have hLenC : (reader.bytesOf cand).length = cand.2.toNat := reader.len_eq cand hc
      have hkV' : k < (reader.bytesOf v).length := by omega
      have hkC' : k < (reader.bytesOf cand).length := by omega
      prog_enter; prog_pure_n 2
      refine wpLexIntroOps_load_reader_byte hv hkV (by simp [envGet]) ?_
      prog_pure_n 3
      refine wpLexIntroOps_load_reader_byte hc hkC (by simp [envGet]) ?_
      prog_pure_n 4; prog_term; prog_term
      rw [bv8_zext32_ult]
      by_cases hB : (reader.bytesOf v)[k]'hkV' < (reader.bytesOf cand)[k]'hkC'
      · simp only [hB, decide_true, ↓reduceIte]
        exact hLt (by rw [hEq]; exact bytesLt_drop_true_of_lt hkV' hkC' hB)
      · simp only [hB, decide_false, Bool.false_eq_true, ↓reduceIte]
        -- B91: test bC < bV
        prog_enter; prog_pure_n 3; prog_term; prog_term
        rw [bv8_zext64_trunc32, bv8_zext64_trunc32, bv8_zext32_ult]
        by_cases hGt : (reader.bytesOf cand)[k]'hkC' < (reader.bytesOf v)[k]'hkV'
        · simp only [hGt, decide_true, ↓reduceIte]
          exact hGe (by rw [hEq]; exact bytesLt_drop_false_of_gt hkV' hkC' hB hGt)
        · simp only [hGt, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hStepEq : reader.lexLt v cand =
              bytesLt ((reader.bytesOf v).drop (k + 1)) ((reader.bytesOf cand).drop (k + 1)) := by
            rw [hEq]; exact bytesLt_drop_step_eq hkV' hkC' hB hGt
          -- B92: check remV == 0
          prog_enter; prog_pure_n 8; prog_term; prog_term
          have hRemVEq : (BitVec.ofNat 64 (v.2.toNat - 1 - k) == 0#64) =
              decide (v.2.toNat - 1 - k = 0) := bv64_ofNat_eq_zero (by omega)
          have hRemCEq : (BitVec.ofNat 64 (cand.2.toNat - 1 - k) == 0#64) =
              decide (cand.2.toNat - 1 - k = 0) := bv64_ofNat_eq_zero (by omega)
          simp only [hRemVEq, hRemCEq]
          by_cases hEndV : v.2.toNat - 1 - k = 0
          · simp only [hEndV, decide_true, ↓reduceIte]
            have hDropV : (reader.bytesOf v).drop (k + 1) = [] := List.drop_eq_nil_of_le (by omega)
            rw [hDropV] at hStepEq
            refine hB86 _ ?_
            by_cases hEndC : cand.2.toNat - 1 - k = 0
            · have hDropC : (reader.bytesOf cand).drop (k + 1) = [] :=
                List.drop_eq_nil_of_le (by omega)
              rw [hDropC] at hStepEq; simp [hEndC, hStepEq, bytesLt]
            · have hPos : 0 < ((reader.bytesOf cand).drop (k + 1)).length := by simp; omega
              cases hD : (reader.bytesOf cand).drop (k + 1) with
              | nil => simp [hD] at hPos
              | cons _ _ => rw [hD] at hStepEq; simp [hEndC, hStepEq, bytesLt]
          · simp only [hEndV, decide_false, Bool.false_eq_true, ↓reduceIte]
            -- B93: check remC != 0
            prog_enter; prog_pure_n 8; prog_term; prog_term
            have hRemCNe : (BitVec.ofNat 64 (cand.2.toNat - 1 - k) != 0#64) =
                decide (cand.2.toNat - 1 - k ≠ 0) := by
              rw [bne, bv64_ofNat_eq_zero (by omega)]
              by_cases h : cand.2.toNat - 1 - k = 0 <;> simp [h]
            simp only [hRemCNe]
            by_cases hEndC : cand.2.toNat - 1 - k = 0
            · simp only [hEndC, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
              -- B94 -> B86
              prog_enter; prog_term; prog_term
              have hDropC : (reader.bytesOf cand).drop (k + 1) = [] :=
                List.drop_eq_nil_of_le (by omega)
              rw [hDropC] at hStepEq
              have hRes : reader.lexLt v cand = false := by
                rw [hStepEq]; cases (reader.bytesOf v).drop (k + 1) <;> rfl
              exact hB86 _ (by simp [hRes])
            · simp only [hEndC, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
              have hPV : v.1 + BitVec.ofNat 64 k + 1#64 = v.1 + BitVec.ofNat 64 (k + 1) := by
                rw [BitVec.ofNat_add]; bv_omega
              have hPC : cand.1 + BitVec.ofNat 64 k + 1#64 = cand.1 + BitVec.ofNat 64 (k + 1) := by
                rw [BitVec.ofNat_add]; bv_omega
              rw [hPV, hPC, bv64_sub1_ofNat_pred hEndV (by omega),
                  bv64_sub1_ofNat_pred hEndC (by omega)]
              exact ih (min (v.2.toNat - (k + 1)) (cand.2.toNat - (k + 1))) (by omega)
                (k + 1) (by omega) (by omega) rfl hStepEq

private theorem wpLexIntro_B87_inner_unguarded
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {reader : SliceBytesReader} {orig : List Pod16}
    {dqSent : Dfrac} {sentVal : Pod16}
    {last first : BitVec 64} {i : Nat} {v : Pod16} {F : SepProp}
    (hi : i < orig.length)
    (hBound : 16 * orig.length ≤ 2 ^ 48)
    (hValidOrig : ∀ x ∈ orig, reader.valid x)
    (hSentValid : reader.valid sentVal)
    (hSentLe : ∀ x ∈ orig, reader.lexLt x sentVal = false)
    (hDone : ∀ ys : List Pod16, ys.Perm orig → PrefixSorted reader.lexLt ys (i + 1) →
      (ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗
        ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ F) ⊢
        wpLexIntroBlk ext onExit ab post tailPost 76
          [.int .w64 last, .int .w64 (first + BitVec.ofNat 64 (16 * i))]) :
    ∀ (j : Nat) (cur : List Pod16),
      1 ≤ j → (hji : j ≤ i) →
      (hInv : InsHoleInv reader.lexLt orig cur i j v) →
      reader.lexLt v (cur[j - 1]'(by have := hInv.1; omega)) = true →
      (ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗
        ptsTo first .full (pod16ListBytes cur) ∗ reader.mem ∗ F) ⊢
        wpLexIntroBlk ext onExit ab post tailPost 87
          [.int .w64 last, .int .w64 (first + BitVec.ofNat 64 (16 * i)),
           .int .w64 (first + BitVec.ofNat 64 (16 * (j - 1))),
           .int .w64 v.2, .int .w64 v.1,
           .int .w64 (first + BitVec.ofNat 64 (16 * j))] := by
  -- Helper for B75 (store v into holePtr = first + 16 * hIdx -> B76)
  have hB75 : ∀ (cur : List Pod16) (hIdx : Nat) (hh : hIdx < cur.length),
      cur.length = orig.length →
      (cur.set hIdx v).Perm orig →
      PrefixSorted reader.lexLt (cur.set hIdx v) (i + 1) →
      (ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗
        ptsTo first .full (pod16ListBytes cur) ∗ reader.mem ∗ F) ⊢
        wpLexIntroBlk ext onExit ab post tailPost 75
          [.int .w64 last, .int .w64 (first + BitVec.ofNat 64 (16 * i)),
           .int .w64 v.2, .int .w64 v.1, .int .w64 (first + BitVec.ofNat 64 (16 * hIdx))] := by
    intro cur hIdx hh hLen hP hPref
    prog_enter
    refine Entails.trans (by sep_perm :
      (ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗
        ptsTo first .full (pod16ListBytes cur) ∗ reader.mem ∗ F) ⊢
      ptsTo first .full (pod16ListBytes cur) ∗
        (ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗ reader.mem ∗ F)) ?_
    refine wpLexIntroOps_store_pod16_lo (i := hIdx) (lo' := v.1) hh (by omega)
      (by simp [envGet]) (by simp [envGet]) ?_
    prog_pure_n 2
    refine wpLexIntroOps_store_pod16_hi (i := hIdx) (hi' := v.2) (by simp [hh]) (by simp; omega)
      (by simp [envGet]) (by simp [envGet]) ?_
    prog_term; prog_term
    rw [list_set_pod16_pair cur hh v]
    exact Entails.trans (by sep_perm) (hDone (cur.set hIdx v) hP hPref)
  intro j
  induction j with
  | zero => intro _ h1; omega
  | succ j' ih =>
      intro cur _ hji hInv hLtPrev
      have hLen : cur.length = orig.length := hInv.1
      have hjLt : j' + 1 < cur.length := by omega
      have hj'Lt : j' < cur.length := by omega
      have ⟨hvValid, hCurValid⟩ := valid_of_insHoleInv hValidOrig hInv
      let prev := cur[j']'hj'Lt
      have hInvNext : InsHoleInv reader.lexLt orig (cur.set (j' + 1) prev) i j' v :=
        insHoleInv_step_shift hInv hLtPrev
      have hLenNext : (cur.set (j' + 1) prev).length = orig.length := by simp [hLen]
      -- B87 first part: load cur[j'] (w128) and store into cur[j'+1]
      prog_enter
      refine Entails.trans (by sep_perm :
        (ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗
          ptsTo first .full (pod16ListBytes cur) ∗ reader.mem ∗ F) ⊢
        ptsTo first .full (pod16ListBytes cur) ∗
          (ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗ reader.mem ∗ F)) ?_
      refine wpLexIntroOps_load_pod16_v128 (i := j') hj'Lt (by omega) (by simp [envGet]) ?_
      prog_pure_n 4
      refine wpLexIntroOps_store_pod16_v128 (i := j' + 1) (v := prev) hjLt (by omega)
        (by simp [envGet]) (by simp [envGet, prev]) ?_
      prog_pure_n 2
      -- Now compare v against *(first + 16 * j' - 16): either sentVal (j'=0) or cur[j'-1] (j'>0)
      cases j' with
      | zero =>
          -- nextCandPtr = first + 0 + (-16) = first - 16 (sentinel!)
          have hSentAddr : first + BitVec.ofNat 64 (16 * (0 + 1 - 1)) + 0xfffffffffffffff0#64 =
              first - 16#64 := by bv_omega
          have hZeroIdx : (0 + 1 - 1 : Nat) = 0 := rfl
          have hVLeSent : reader.lexLt v sentVal = false := insHole_key_le_sentinel hSentLe hInv
          have ⟨hP0, hPref0⟩ := insHoleInv_finish_zero (strictWeakOrder_lexLt reader) hInvNext
          refine Entails.trans (by sep_perm :
            (ptsTo first .full (pod16ListBytes (cur.set 1 prev)) ∗
              ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗ reader.mem ∗ F) ⊢
            ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗
              (ptsTo first .full (pod16ListBytes (cur.set 1 prev)) ∗ reader.mem ∗ F)) ?_
          refine wpLexIntroOps_load_elem_lo (a := first - 16#64) (x := sentVal)
            (by simp [envGet]; bv_omega) ?_
          prog_pure_n 2
          refine wpLexIntroOps_load_elem_hi (a := first - 16#64) (x := sentVal)
            (by simp [envGet]; bv_omega) ?_
          prog_pure_n 8; prog_term; prog_term
          simp only [hSentAddr, hZeroIdx]
          have hGeSent : reader.lexLt v sentVal = false →
              (reader.mem ∗ ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗
                ptsTo first .full (pod16ListBytes (cur.set 1 prev)) ∗ F) ⊢
                wpLexIntroBlk ext onExit ab post tailPost 75
                  [.int .w64 last, .int .w64 (first + BitVec.ofNat 64 (16 * i)),
                   .int .w64 v.2, .int .w64 v.1, .int .w64 (first + BitVec.ofNat 64 (16 * 0))] := by
            intro _; exact Entails.trans (by sep_perm)
              (hB75 (cur.set 1 prev) 0 (by simp; omega) hLenNext hP0 hPref0)
          have hLtSent : reader.lexLt v sentVal = true →
              (reader.mem ∗ ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗
                ptsTo first .full (pod16ListBytes (cur.set 1 prev)) ∗ F) ⊢
                wpLexIntroBlk ext onExit ab post tailPost 87
                  [.int .w64 last, .int .w64 (first + BitVec.ofNat 64 (16 * i)),
                   .int .w64 (first - 16#64), .int .w64 v.2, .int .w64 v.1,
                   .int .w64 (first + BitVec.ofNat 64 (16 * 0))] := by
            intro hT; rw [hVLeSent] at hT; cases hT
          have hB86Sent : ∀ (flag : BitVec 64),
              ((flag &&& 1#64) == 0#64) = true →
              (ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗
                ptsTo first .full (pod16ListBytes (cur.set 1 prev)) ∗ reader.mem ∗ F) ⊢
                wpLexIntroBlk ext onExit ab post tailPost 86
                  [.int .w64 last, .int .w64 (first + BitVec.ofNat 64 (16 * i)),
                   .int .w64 (first - 16#64), .int .w64 v.2, .int .w64 v.1,
                   .int .w64 (first + BitVec.ofNat 64 (16 * 0)), .int .w64 flag] := by
            intro flag hF
            prog_enter; prog_pure_n 4; prog_term; prog_term
            rw [hF]; simp only [↓reduceIte]
            exact hB75 (cur.set 1 prev) 0 (by simp; omega) hLenNext hP0 hPref0
          simp only [bv64_eq_zero_iff]
          by_cases hv0 : v.2.toNat = 0
          · simp only [hv0, decide_true, ↓reduceIte]
            have hRes := bytesLt_of_zero_left reader hvValid hSentValid hv0
            rw [hVLeSent] at hRes
            have hs0 : sentVal.2.toNat = 0 := by
              by_cases h : sentVal.2.toNat = 0
              · exact h
              · simp [h] at hRes
            exact hB86Sent _ (by simp [hs0])
          · simp only [hv0, decide_false, Bool.false_eq_true, ↓reduceIte]
            -- B88: test sentVal.2 == 0
            prog_enter; prog_pure_n 2; prog_term; prog_term
            simp only [bv64_eq_zero_iff]
            by_cases hs0 : sentVal.2.toNat = 0
            · simp only [hs0, decide_true, ↓reduceIte]
              exact hB86Sent _ (by simp)
            · simp only [hs0, decide_false, Bool.false_eq_true, ↓reduceIte]
              -- B89 -> B90 byte-compare loop
              prog_enter; prog_pure_n 6; prog_term; prog_term
              rw [bv64_sub1_init hv0, bv64_sub1_init hs0]
              have hLoop := wpLexIntro_B90_innerCmp_unguarded hvValid hSentValid hGeSent hLtSent
                (min (v.2.toNat - 0) (sentVal.2.toNat - 0)) 0 (by omega) (by omega) rfl
                (by simp [SliceBytesReader.lexLt])
              simpa only [BitVec.add_zero, Nat.sub_zero] using
                Entails.trans (by sep_perm) hLoop
      | succ j'' =>
          simp only [Nat.add_sub_cancel]
          -- nextCandPtr = first + 16 * j'' (in-bounds element cur'[j'']!)
          have hCandAddr : first + BitVec.ofNat 64 (16 * (j'' + 1)) + 0xfffffffffffffff0#64 =
              first + BitVec.ofNat 64 (16 * j'') := by
            simpa using bv64_16_mul_add_neg16 first (i := j'' + 1) (by omega)
          let cur' := cur.set (j'' + 1 + 1) prev
          have hj''Lt : j'' < cur'.length := by simp [cur']; omega
          let cand := cur'[j'']'hj''Lt
          have hCandEq : cand = cur[j'']'(by omega) := by
            simp [cand, cur', List.getElem_set_ne (show j'' + 1 + 1 ≠ j'' by omega)]
          have hcValid : reader.valid cand := by
            rw [hCandEq]; exact hCurValid j'' (by omega) (by omega)
          refine wpLexIntroOps_load_pod16_lo (i := j'') hj''Lt (by omega)
            (by simp [envGet, hCandAddr]) ?_
          prog_pure_n 2
          refine wpLexIntroOps_load_pod16_hi (i := j'') hj''Lt (by omega)
            (by simp [envGet, hCandAddr]) ?_
          prog_pure_n 8; prog_term; prog_term
          simp only [hCandAddr]
          have hGeC : reader.lexLt v cand = false →
              (reader.mem ∗ ptsTo first .full (pod16ListBytes cur') ∗
                ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗ F) ⊢
                wpLexIntroBlk ext onExit ab post tailPost 75
                  [.int .w64 last, .int .w64 (first + BitVec.ofNat 64 (16 * i)),
                   .int .w64 v.2, .int .w64 v.1,
                   .int .w64 (first + BitVec.ofNat 64 (16 * (j'' + 1)))] := by
            intro hFalse
            have ⟨hP, hPref⟩ := insHoleInv_finish_ge (strictWeakOrder_lexLt reader) hInvNext hFalse
            exact Entails.trans (by sep_perm)
              (hB75 cur' (j'' + 1) (by simp [cur']; omega) hLenNext hP hPref)
          have hLtC : reader.lexLt v cand = true →
              (reader.mem ∗ ptsTo first .full (pod16ListBytes cur') ∗
                ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗ F) ⊢
                wpLexIntroBlk ext onExit ab post tailPost 87
                  [.int .w64 last, .int .w64 (first + BitVec.ofNat 64 (16 * i)),
                   .int .w64 (first + BitVec.ofNat 64 (16 * j'')),
                   .int .w64 v.2, .int .w64 v.1,
                   .int .w64 (first + BitVec.ofNat 64 (16 * (j'' + 1)))] := by
            intro hTrue
            exact Entails.trans (by sep_perm)
              (ih cur' (by omega) (by omega) hInvNext hTrue)
          have hB86C : ∀ (flag : BitVec 64),
              ((flag &&& 1#64) == 0#64) = !reader.lexLt v cand →
              (ptsTo first .full (pod16ListBytes cur') ∗
                ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗ reader.mem ∗ F) ⊢
                wpLexIntroBlk ext onExit ab post tailPost 86
                  [.int .w64 last, .int .w64 (first + BitVec.ofNat 64 (16 * i)),
                   .int .w64 (first + BitVec.ofNat 64 (16 * j'')),
                   .int .w64 v.2, .int .w64 v.1,
                   .int .w64 (first + BitVec.ofNat 64 (16 * (j'' + 1))), .int .w64 flag] := by
            intro flag hF
            prog_enter; prog_pure_n 4; prog_term; prog_term
            rw [hF]
            cases hR : reader.lexLt v cand with
            | false => simp only [Bool.not_false, ↓reduceIte]; exact Entails.trans (by sep_perm) (hGeC hR)
            | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact Entails.trans (by sep_perm) (hLtC hR)
          simp only [bv64_eq_zero_iff]
          by_cases hv0 : v.2.toNat = 0
          · simp only [hv0, decide_true, ↓reduceIte]
            have hRes := bytesLt_of_zero_left reader hvValid hcValid hv0
            refine hB86C _ ?_
            by_cases hc0 : ((cur.set (j'' + 1 + 1) prev)[j'']'hj''Lt).2.toNat = 0 <;>
              simp [hc0, hRes, cand, cur']
          · simp only [hv0, decide_false, Bool.false_eq_true, ↓reduceIte]
            -- B88: test cand.2 == 0
            prog_enter; prog_pure_n 2; prog_term; prog_term
            simp only [bv64_eq_zero_iff]
            by_cases hc0 : ((cur.set (j'' + 1 + 1) prev)[j'']'hj''Lt).2.toNat = 0
            · simp only [hc0, decide_true, ↓reduceIte]
              have hRes := bytesLt_of_zero_right reader (a := v) hcValid hc0
              exact hB86C _ (by simp [hRes, cand, cur'])
            · simp only [hc0, decide_false, Bool.false_eq_true, ↓reduceIte]
              -- B89 -> B90 byte-compare loop
              prog_enter; prog_pure_n 6; prog_term; prog_term
              rw [bv64_sub1_init hv0, bv64_sub1_init hc0]
              have hLoop := wpLexIntro_B90_innerCmp_unguarded hvValid hcValid hGeC hLtC
                (min (v.2.toNat - 0) (cand.2.toNat - 0)) 0 (by omega)
                (by change 0 < ((cur.set (j'' + 1 + 1) prev)[j'']'hj''Lt).2.toNat; omega) rfl
                (by simp [SliceBytesReader.lexLt])
              simpa only [BitVec.add_zero, Nat.sub_zero, cand, cur'] using
                Entails.trans (by sep_perm) hLoop

private theorem wpLexIntro_B80_outerCmp_unguarded
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {reader : SliceBytesReader} {v prev : Pod16}
    {last curPtr prevPtr : BitVec 64} {R : SepProp}
    (hv : reader.valid v) (hp : reader.valid prev)
    (hGe : reader.lexLt v prev = false →
      (reader.mem ∗ R) ⊢ wpLexIntroBlk ext onExit ab post tailPost 76
        [.int .w64 last, .int .w64 curPtr])
    (hLt : reader.lexLt v prev = true →
      (reader.mem ∗ R) ⊢ wpLexIntroBlk ext onExit ab post tailPost 85
        [.int .w64 last, .int .w64 curPtr, .int .w64 prevPtr,
         .int .w64 v.2, .int .w64 v.1]) :
    ∀ (rem k : Nat),
      k < v.2.toNat → k < prev.2.toNat →
      rem = min (v.2.toNat - k) (prev.2.toNat - k) →
      reader.lexLt v prev = bytesLt ((reader.bytesOf v).drop k) ((reader.bytesOf prev).drop k) →
      (reader.mem ∗ R) ⊢
        wpLexIntroBlk ext onExit ab post tailPost 80
          [.int .w64 last, .int .w64 curPtr, .int .w64 prevPtr, .int .w64 v.2,
           .int .w64 (BitVec.ofNat 64 (v.2.toNat - 1 - k)),
           .int .w64 v.1, .int .w64 (prev.1 + BitVec.ofNat 64 k),
           .int .w64 (BitVec.ofNat 64 (prev.2.toNat - 1 - k)),
           .int .w64 (v.1 + BitVec.ofNat 64 k)] := by
  have hB84 : ∀ (flag : BitVec 64),
      (BitVec.truncate 32 flag == 0#32) = !reader.lexLt v prev →
      (reader.mem ∗ R) ⊢ wpLexIntroBlk ext onExit ab post tailPost 84
        [.int .w64 last, .int .w64 curPtr, .int .w64 prevPtr,
         .int .w64 v.2, .int .w64 v.1, .int .w64 flag] := by
    intro flag hF
    prog_enter; prog_pure_n 3; prog_term; prog_term
    rw [hF]
    cases hR : reader.lexLt v prev with
    | false => simp only [Bool.not_false, ↓reduceIte]; exact hGe hR
    | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hLt hR
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
      intro k hkV hkP hRem hEq
      have hLenV : (reader.bytesOf v).length = v.2.toNat := reader.len_eq v hv
      have hLenP : (reader.bytesOf prev).length = prev.2.toNat := reader.len_eq prev hp
      have hkV' : k < (reader.bytesOf v).length := by omega
      have hkP' : k < (reader.bytesOf prev).length := by omega
      prog_enter; prog_pure_n 2
      refine wpLexIntroOps_load_reader_byte hv hkV (by simp [envGet]) ?_
      prog_pure_n 3
      refine wpLexIntroOps_load_reader_byte hp hkP (by simp [envGet]) ?_
      prog_pure_n 4; prog_term; prog_term
      rw [bv8_zext32_ult]
      by_cases hB : (reader.bytesOf v)[k]'hkV' < (reader.bytesOf prev)[k]'hkP'
      · simp only [hB, decide_true, ↓reduceIte]
        exact hLt (by rw [hEq]; exact bytesLt_drop_true_of_lt hkV' hkP' hB)
      · simp only [hB, decide_false, Bool.false_eq_true, ↓reduceIte]
        -- B81: test bP < bV
        prog_enter; prog_pure_n 3; prog_term; prog_term
        rw [bv8_zext64_trunc32, bv8_zext64_trunc32, bv8_zext32_ult]
        by_cases hGt : (reader.bytesOf prev)[k]'hkP' < (reader.bytesOf v)[k]'hkV'
        · simp only [hGt, decide_true, ↓reduceIte]
          exact hGe (by rw [hEq]; exact bytesLt_drop_false_of_gt hkV' hkP' hB hGt)
        · simp only [hGt, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hStepEq : reader.lexLt v prev =
              bytesLt ((reader.bytesOf v).drop (k + 1)) ((reader.bytesOf prev).drop (k + 1)) := by
            rw [hEq]; exact bytesLt_drop_step_eq hkV' hkP' hB hGt
          -- B82: check remV == 0
          prog_enter; prog_pure_n 8; prog_term; prog_term
          have hRemVEq : (BitVec.ofNat 64 (v.2.toNat - 1 - k) == 0#64) =
              decide (v.2.toNat - 1 - k = 0) := bv64_ofNat_eq_zero (by omega)
          have hRemPEq : (BitVec.ofNat 64 (prev.2.toNat - 1 - k) == 0#64) =
              decide (prev.2.toNat - 1 - k = 0) := bv64_ofNat_eq_zero (by omega)
          simp only [hRemVEq, hRemPEq]
          by_cases hEndV : v.2.toNat - 1 - k = 0
          · simp only [hEndV, decide_true, ↓reduceIte]
            have hDropV : (reader.bytesOf v).drop (k + 1) = [] := List.drop_eq_nil_of_le (by omega)
            rw [hDropV] at hStepEq
            refine hB84 _ ?_
            by_cases hEndP : prev.2.toNat - 1 - k = 0
            · have hDropP : (reader.bytesOf prev).drop (k + 1) = [] :=
                List.drop_eq_nil_of_le (by omega)
              rw [hDropP] at hStepEq; simp [hEndP, hStepEq, bytesLt]
            · have hPos : 0 < ((reader.bytesOf prev).drop (k + 1)).length := by simp; omega
              cases hD : (reader.bytesOf prev).drop (k + 1) with
              | nil => simp [hD] at hPos
              | cons _ _ => rw [hD] at hStepEq; simp [hEndP, hStepEq, bytesLt]
          · simp only [hEndV, decide_false, Bool.false_eq_true, ↓reduceIte]
            -- B83: check remP != 0
            prog_enter; prog_pure_n 8; prog_term; prog_term
            have hRemPNe : (BitVec.ofNat 64 (prev.2.toNat - 1 - k) != 0#64) =
                decide (prev.2.toNat - 1 - k ≠ 0) := by
              rw [bne, bv64_ofNat_eq_zero (by omega)]
              by_cases h : prev.2.toNat - 1 - k = 0 <;> simp [h]
            simp only [hRemPNe]
            by_cases hEndP : prev.2.toNat - 1 - k = 0
            · simp only [hEndP, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
              have hDropP : (reader.bytesOf prev).drop (k + 1) = [] :=
                List.drop_eq_nil_of_le (by omega)
              rw [hDropP] at hStepEq
              have hRes : reader.lexLt v prev = false := by
                rw [hStepEq]; cases (reader.bytesOf v).drop (k + 1) <;> rfl
              exact hB84 _ (by simp [hRes])
            · simp only [hEndP, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
              have hPV : v.1 + BitVec.ofNat 64 k + 1#64 = v.1 + BitVec.ofNat 64 (k + 1) := by
                rw [BitVec.ofNat_add]; bv_omega
              have hPP : prev.1 + BitVec.ofNat 64 k + 1#64 = prev.1 + BitVec.ofNat 64 (k + 1) := by
                rw [BitVec.ofNat_add]; bv_omega
              rw [hPV, hPP, bv64_sub1_ofNat_pred hEndV (by omega),
                  bv64_sub1_ofNat_pred hEndP (by omega)]
              exact ih (min (v.2.toNat - (k + 1)) (prev.2.toNat - (k + 1))) (by omega)
                (k + 1) (by omega) (by omega) rfl hStepEq

private theorem wpLexIntro_B77_outer_unguarded
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {reader : SliceBytesReader} {orig : List Pod16}
    {dqSent : Dfrac} {sentVal : Pod16}
    {last first : BitVec 64} {F : SepProp}
    (hLast : last = first + BitVec.ofNat 64 (16 * orig.length))
    (hBound : 16 * orig.length ≤ 2 ^ 48)
    (hValidOrig : ∀ x ∈ orig, reader.valid x)
    (hSentValid : reader.valid sentVal)
    (hSentLe : ∀ x ∈ orig, reader.lexLt x sentVal = false)
    (hPost : ∀ ys : List Pod16, ys.Perm orig → SortedBy reader.lexLt ys →
      (ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗
        ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ F) ⊢ post []) :
    ∀ (rem i : Nat) (cur : List Pod16),
      1 ≤ i → i < orig.length → rem = orig.length - i →
      cur.Perm orig →
      PrefixSorted reader.lexLt cur i →
      (ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗
        ptsTo first .full (pod16ListBytes cur) ∗ reader.mem ∗ F) ⊢
        wpLexIntroBlk ext onExit ab post tailPost 77
          [.int .w64 last,
           .int .w64 (first + BitVec.ofNat 64 (16 * (i - 1))),
           .int .w64 (first + BitVec.ofNat 64 (16 * i))] := by
  intro rem
  induction rem with
  | zero => intro _ _ _ hi hRem; omega
  | succ rem' ih =>
      intro i cur hi1 hiLt hRem hPerm hPref
      have hLen : cur.length = orig.length := hPerm.length_eq
      have hValidCur : ∀ x ∈ cur, reader.valid x := valid_of_perm_is hValidOrig hPerm
      have hiCur : i < cur.length := by omega
      have hpCur : i - 1 < cur.length := by omega
      let v := cur[i]'hiCur
      let prev := cur[i - 1]'hpCur
      have hvValid : reader.valid v := hValidCur v (List.getElem_mem hiCur)
      have hpValid : reader.valid prev := hValidCur prev (List.getElem_mem hpCur)
      -- B76 continuation
      have hB76 : ∀ ys : List Pod16, ys.Perm orig → PrefixSorted reader.lexLt ys (i + 1) →
          (ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗
            ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ F) ⊢
            wpLexIntroBlk ext onExit ab post tailPost 76
              [.int .w64 last, .int .w64 (first + BitVec.ofNat 64 (16 * i))] := by
        intro ys hPY hPrefY
        prog_enter; prog_pure_n 3; prog_term; prog_term
        rw [bv64_add_16_mul_step first i, hLast,
            bv64_add_16_mul_eq_iff first (by omega) (by omega)]
        by_cases hDone : i + 1 = orig.length
        · simp only [hDone, decide_true, ↓reduceIte]
          have hLenY : ys.length = orig.length := hPY.length_eq
          exact wpLexIntro_B74_ret
            (hPost ys hPY (sortedBy_of_prefixSorted_ge (by omega) hPrefY))
        · simp only [hDone, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hPrev : first + BitVec.ofNat 64 (16 * i) =
              first + BitVec.ofNat 64 (16 * ((i + 1) - 1)) := by simp
          rw [← hLast, hPrev]
          exact ih (i + 1) ys (by omega) (by omega) (by omega) hPY hPrefY
      have hGe : reader.lexLt v prev = false →
          (reader.mem ∗ ptsTo first .full (pod16ListBytes cur) ∗
            ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗ F) ⊢
            wpLexIntroBlk ext onExit ab post tailPost 76
              [.int .w64 last, .int .w64 (first + BitVec.ofNat 64 (16 * i))] := by
        intro hFalse
        exact Entails.trans (by sep_perm)
          (hB76 cur hPerm (prefixSorted_step_no_shift (strictWeakOrder_lexLt reader) hiCur (by omega) hPref hFalse))
      have hLt : reader.lexLt v prev = true →
          (reader.mem ∗ ptsTo first .full (pod16ListBytes cur) ∗
            ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗ F) ⊢
            wpLexIntroBlk ext onExit ab post tailPost 85
              [.int .w64 last, .int .w64 (first + BitVec.ofNat 64 (16 * i)),
               .int .w64 (first + BitVec.ofNat 64 (16 * (i - 1))),
               .int .w64 v.2, .int .w64 v.1] := by
        intro hTrue
        prog_enter; prog_pure_n 2; prog_term; prog_term
        have hInv0 : InsHoleInv reader.lexLt orig cur i i v := insHoleInv_init hPerm hiCur hPref
        exact Entails.trans (by sep_perm)
          (wpLexIntro_B87_inner_unguarded hiLt hBound hValidOrig hSentValid hSentLe hB76
            i cur hi1 (Nat.le_refl i) hInv0 hTrue)
      have hB84 : ∀ (flag : BitVec 64),
          (BitVec.truncate 32 flag == 0#32) = !reader.lexLt v prev →
          (ptsTo first .full (pod16ListBytes cur) ∗
            ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗ reader.mem ∗ F) ⊢
            wpLexIntroBlk ext onExit ab post tailPost 84
              [.int .w64 last, .int .w64 (first + BitVec.ofNat 64 (16 * i)),
               .int .w64 (first + BitVec.ofNat 64 (16 * (i - 1))),
               .int .w64 v.2, .int .w64 v.1, .int .w64 flag] := by
        intro flag hF
        prog_enter; prog_pure_n 3; prog_term; prog_term
        rw [hF]
        cases hR : reader.lexLt v prev with
        | false => simp only [Bool.not_false, ↓reduceIte]; exact Entails.trans (by sep_perm) (hGe hR)
        | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact Entails.trans (by sep_perm) (hLt hR)
      -- B77: load prev.2, v.1, v.2, check empty cases
      prog_enter; prog_pure_n 6
      refine Entails.trans (by sep_perm :
        (ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗
          ptsTo first .full (pod16ListBytes cur) ∗ reader.mem ∗ F) ⊢
        ptsTo first .full (pod16ListBytes cur) ∗
          (ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗ reader.mem ∗ F)) ?_
      refine wpLexIntroOps_load_pod16_hi (i := i - 1) hpCur (by omega)
        (by simp [envGet]) ?_
      prog_pure_n 2
      refine wpLexIntroOps_load_pod16_lo (i := i) hiCur (by omega)
        (by simp [envGet, bv64_add_16_mul_pred_plus16 first hi1]) ?_
      prog_pure_n 2
      refine wpLexIntroOps_load_pod16_hi (i := i) hiCur (by omega)
        (by simp [envGet, bv64_add_16_mul_pred_plus24 first hi1]) ?_
      prog_pure_n 8; prog_term; prog_term
      simp only [bv64_eq_zero_iff]
      by_cases hv0 : (cur[i]'hiCur).2.toNat = 0
      · simp only [hv0, decide_true, ↓reduceIte]
        have hRes := bytesLt_of_zero_left reader hvValid hpValid hv0
        refine hB84 _ ?_
        by_cases hp0 : (cur[i - 1]'hpCur).2.toNat = 0 <;> simp [hp0, hRes, prev]
      · simp only [hv0, decide_false, Bool.false_eq_true, ↓reduceIte]
        -- B78: test prev.2 == 0
        prog_enter; prog_pure_n 2; prog_term; prog_term
        simp only [bv64_eq_zero_iff]
        by_cases hp0 : (cur[i - 1]'hpCur).2.toNat = 0
        · simp only [hp0, decide_true, ↓reduceIte]
          have hRes := bytesLt_of_zero_right reader (a := v) hpValid hp0
          exact hB84 _ (by simp [hRes])
        · simp only [hp0, decide_false, Bool.false_eq_true, ↓reduceIte]
          -- B79: load prev.1 and enter B80 loop
          prog_enter
          refine wpLexIntroOps_load_pod16_lo (i := i - 1) hpCur (by omega) (by simp [envGet]) ?_
          prog_pure_n 6; prog_term; prog_term
          rw [bv64_sub1_init hv0, bv64_sub1_init hp0]
          have hLoop := wpLexIntro_B80_outerCmp_unguarded hvValid hpValid hGe hLt
            (min (v.2.toNat - 0) (prev.2.toNat - 0)) 0
            (by change 0 < (cur[i]'hiCur).2.toNat; omega)
            (by change 0 < (cur[i - 1]'hpCur).2.toNat; omega) rfl
            (by simp [SliceBytesReader.lexLt])
          simpa only [BitVec.add_zero, Nat.sub_zero, v, prev] using
            Entails.trans (by sep_perm) hLoop

/-! ## 3. Entry Dispatcher `B42` -/

public section

/-- `B42` (`2 ≤ n ≤ 23`): dispatches on `leftmost` to guarded (`B43`–`B67`) or unguarded
    (`B73`, `B75`–`B94`) inlined insertion sort, returning via `B74`. -/
theorem wpLexIntro_B42_insSort
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {reader : SliceBytesReader} {xs : List Pod16}
    {dqSent : Dfrac} {sentVal : Pod16}
    {first last lmVal : BitVec 64} {leftmost : Bool} {F : SepProp}
    (hGe2 : 2 ≤ xs.length)
    (hLast : last = first + BitVec.ofNat 64 (16 * xs.length))
    (hBound : 16 * xs.length ≤ 2 ^ 48)
    (hLm : lmVal.getLsbD 0 = leftmost)
    (hValid : ∀ x ∈ xs, reader.valid x)
    (hSent : leftmost = false →
      reader.valid sentVal ∧ ∀ x ∈ xs, reader.lexLt x sentVal = false)
    (hPost : ∀ ys : List Pod16, ys.Perm xs → SortedBy reader.lexLt ys →
      ((if leftmost then emp else ptsTo (first - 16#64) dqSent (pod16Bytes sentVal)) ∗
        ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ F) ⊢ post []) :
    ((if leftmost then emp else ptsTo (first - 16#64) dqSent (pod16Bytes sentVal)) ∗
      ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ F) ⊢
      wpLexIntroBlk ext onExit ab post tailPost 42
        [.int .w64 last, .int .w64 first, .int .w64 lmVal] := by
  have hNe0 : (first != last) = true := by
    rw [bne, show (first == last) =
        (first + BitVec.ofNat 64 (16 * 0) == first + BitVec.ofNat 64 (16 * xs.length)) by
        rw [hLast]; simp,
      bv64_add_16_mul_eq_iff first (by omega) (by omega)]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]; omega
  have hNe1 : (first + 16#64 == last) = false := by
    rw [show (first + 16#64 == last) =
        (first + BitVec.ofNat 64 (16 * 1) == first + BitVec.ofNat 64 (16 * xs.length)) by
        rw [hLast],
      bv64_add_16_mul_eq_iff first (by omega) (by omega)]
    simp only [decide_eq_false_iff_not]; omega
  have hPref1 : PrefixSorted reader.lexLt xs 1 := by
    intro a b _ _ _ _; omega
  have hF0 : first = first + BitVec.ofNat 64 (16 * (1 - 1)) := by simp
  have hF1 : first + 16#64 = first + BitVec.ofNat 64 (16 * 1) := by simp
  prog_enter; prog_pure_n 15; prog_term; prog_term
  rw [bv64_and1_eq_zero_iff hLm, hNe0, hNe1]
  cases leftmost with
  | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      -- B43 -> B44 -> B48
      prog_enter; prog_pure_n 4; prog_term; prog_term
      have hFlag0 : ((BitVec.zeroExtend 64 0#32 &&& 1#64) != 0#64) = false := by decide
      rw [hFlag0]; simp only [Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_pure_n 2; prog_term; prog_term
      rw [hF1]
      have hPost' : ∀ ys : List Pod16, ys.Perm xs → SortedBy reader.lexLt ys →
          (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ F) ⊢ post [] := by
        intro ys hP hS
        have hP' := hPost ys hP hS
        simp only [↓reduceIte] at hP'
        exact Entails.trans (by sep_perm) hP'
      have hGoal := wpLexIntro_B48_outer_guarded
        (ext := ext) (onExit := onExit) (ab := ab) (tailPost := tailPost)
        hLast hBound hValid hPost'
        (xs.length - 1) 1 xs (Nat.le_refl 1) (by omega) rfl (List.Perm.refl xs) hPref1
      rw [← hF0] at hGoal
      exact Entails.trans (by sep_perm) hGoal
  | false =>
      simp only [Bool.not_false, ↓reduceIte]
      -- B73 -> B77
      prog_enter; prog_pure_n 4; prog_term; prog_term
      have hFlag0 : ((BitVec.zeroExtend 64 0#32 &&& 1#64) == 0#64) = true := by decide
      rw [hFlag0]; simp only [↓reduceIte]
      obtain ⟨hSentValid, hSentLe⟩ := hSent rfl
      rw [hF1]
      have hPost' : ∀ ys : List Pod16, ys.Perm xs → SortedBy reader.lexLt ys →
          (ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗
            ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ F) ⊢ post [] := by
        intro ys hP hS
        have hP' := hPost ys hP hS
        simp only [Bool.false_eq_true, ↓reduceIte] at hP'
        exact hP'
      have hGoal := wpLexIntro_B77_outer_unguarded
        (ext := ext) (onExit := onExit) (ab := ab) (tailPost := tailPost)
        hLast hBound hValid hSentValid hSentLe hPost'
        (xs.length - 1) 1 xs (Nat.le_refl 1) (by omega) rfl (List.Perm.refl xs) hPref1
      rw [← hF0] at hGoal
      exact hGoal

end

end VerifiedLibraries.Libcxx.Sort
