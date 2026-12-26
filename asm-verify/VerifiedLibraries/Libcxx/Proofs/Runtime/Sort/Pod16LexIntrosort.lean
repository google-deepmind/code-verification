/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.Core.ObjUnit
public import VerifiedLibraries.Libcxx.Proofs.Pure.Introsort
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16Defs
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16LexAtoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16LexDefs
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Generated.StdIntrosortPod16LexDecomp
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16V5Helpers
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16LexIntrosortCommon
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16LexIntrosortSmall
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16LexIntrosortInsSort
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16LexIntrosortPivot

set_option autoImplicit false

/-!
# V5 Proof of `std::__1::__introsort` (16-Byte POD Inlined Lexicographical Comparator)

Verifies `std::__1::__introsort<..., __less<void, void>&, Slice16*, false>` (`365` insns, `15`
relocs, `frameSize = 112`) on ProofLib V5 Tier 0 by combining:
- Small-array & heapsort fallbacks (`Pod16LexIntrosortSmall`: `B30`, `B41`, `B31`, `B32`–`B40`, `B68`–`B72`),
- Guarded & unguarded inlined insertion sort (`Pod16LexIntrosortInsSort`: `B42`–`B67`, `B73`, `B75`–`B94`),
- Median-of-3 / Tukey-ninther pivot selection & sentinel compare (`Pod16LexIntrosortPivot`: `B11`–`B22`),
- Outer loop & recursion (`B0`–`B10`, `B23`–`B29`) lowered via
  `arm64AtomBridge_abiLowerSoundTermNoTpidrWith_tailAlloc` and strong induction on recursion depth.
-/

namespace VerifiedLibraries.Libcxx.Sort

open VerifiedLibraries.Libcxx.Sort.Pod16LexIntrosort
open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L2 ProofLib.V4.Tactics
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open AsmCore.Process VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Generated.StdIntrosortPod16LexDecomp

/-! ## 1. Pure Partition/Join & BitVec Helpers -/

private theorem entails_ite_true {P A B : SepProp} {c : Bool} (hc : c = true) (h : P ⊢ A) :
    P ⊢ if c then A else B := by rw [hc]; exact h

private theorem entails_ite_false {P A B : SepProp} {c : Bool} (hc : c = false) (h : P ⊢ B) :
    P ⊢ if c then A else B := by rw [hc]; exact h

private theorem pod16Array_join3 (base : BitVec 64) (dq : Dfrac)
    (xs : List Pod16) (p : Pod16) (ys : List Pod16)
    (hBound : 16 * (xs.length + 1 + ys.length) ≤ 2 ^ 64) :
    ptsTo base dq (pod16ListBytes xs) ∗
      ptsTo (base + BitVec.ofNat 64 (16 * xs.length)) dq (pod16Bytes p) ∗
      ptsTo (base + BitVec.ofNat 64 (16 * (xs.length + 1))) dq (pod16ListBytes ys) =
    ptsTo base dq (pod16ListBytes (xs ++ p :: ys)) := by
  have h := pod16Array_split3 base dq (xs ++ p :: ys) xs.length (by simp) (by simp; omega)
  have hTake : (xs ++ p :: ys).take xs.length = xs := List.take_left
  have hElem : (xs ++ p :: ys)[xs.length]'(by simp) = p := by simp
  have hDrop : (xs ++ p :: ys).drop (xs.length + 1) = ys := by simp [List.drop_append]
  rw [hTake, hElem, hDrop] at h
  exact h.symm

private theorem bv64_asr4_16_mul_lex (n : Nat) (hn : 16 * n ≤ 2 ^ 48) :
    (BitVec.ofNat 64 (16 * n)).sshiftRight 4 = BitVec.ofNat 64 n := by
  have hMsb : (BitVec.ofNat 64 (16 * n)).msb = false := by
    rw [BitVec.msb_eq_decide]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 16 * n < 2 ^ 64 by omega)]
    exact decide_eq_false (by omega)
  rw [BitVec.sshiftRight_eq_of_msb_false hMsb]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 16 * n < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.shiftRight_eq_div_pow]
  omega

private theorem bv64_sub_self_lex (a : BitVec 64) : a - a = 0#64 := by bv_omega

private theorem bv64_add_sub_left_lex (a b : BitVec 64) : a + b - a = b := by bv_omega

private theorem bv64_add_sub_right_lex (a b : BitVec 64) : a + b - b = a := by bv_omega

private theorem bv64_mul16_sub16_lex (base : BitVec 64) {r : Nat} (hr : 1 ≤ r) :
    base + BitVec.ofNat 64 (16 * r) - 16#64 = base + BitVec.ofNat 64 (16 * (r - 1)) := by
  rw [show 16 * r = 16 * (r - 1) + 16 by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
  exact bv64_add_sub_right_lex _ _

private theorem bv64_mul16_add16_lex (base : BitVec 64) (k : Nat) :
    base + BitVec.ofNat 64 (16 * k) + 16#64 = base + BitVec.ofNat 64 (16 * (k + 1)) := by
  rw [show 16 * (k + 1) = 16 * k + 16 by omega, BitVec.ofNat_add, BitVec.add_assoc]

private theorem valid_of_perm_lex {reader : SliceBytesReader} {xs ys : List Pod16}
    (hV : ∀ x ∈ xs, reader.valid x) (hP : ys.Perm xs) : ∀ x ∈ ys, reader.valid x :=
  fun _ hx => hV _ (hP.subset hx)

private theorem isPartitionedAt_of_partRight_lex (reader : SliceBytesReader)
    {xs : List Pod16} {piv : Pod16} {k : Nat}
    (hk : k < xs.length) (hPiv : xs[k]'hk = piv)
    (hPR : IsPartRightResult reader.lexLt xs piv k) :
    IsPartitionedAt reader.lexLt xs k := by
  have hord := strictWeakOrder_lexLt reader
  refine ⟨hk, fun _ i hi hik => ?_, fun _ j hj hkj => ?_⟩
  · rw [hPiv]; exact hord.asymm _ _ (hPR.2.1 i hi hik)
  · rw [hPiv]; exact hPR.2.2 j hj (by omega)

private theorem partLeft_right_sentinel_lex (reader : SliceBytesReader)
    {xs : List Pod16} {piv : Pod16} {r : Nat}
    (hPL : IsPartLeftResult reader.lexLt xs piv r) :
    ∀ x ∈ xs.drop r, reader.lexLt x piv = false := by
  have hord := strictWeakOrder_lexLt reader
  intro x hx
  rw [List.mem_iff_getElem] at hx
  rcases hx with ⟨j, hj, rfl⟩
  rw [List.getElem_drop]
  have hlt : r + j < xs.length := by rw [List.length_drop] at hj; omega
  exact hord.asymm _ _ (hPL.2.2 (r + j) hlt (by omega))

private theorem partLeft_join_lex (reader : SliceBytesReader)
    {orig xs rightS : List Pod16} {sentVal piv : Pod16} {r : Nat}
    (hPerm : xs.Perm orig)
    (hSentLe : ∀ x ∈ orig, reader.lexLt x sentVal = false)
    (hSentGePiv : reader.lexLt sentVal piv = false)
    (hPL : IsPartLeftResult reader.lexLt xs piv r)
    (hRPerm : rightS.Perm (xs.drop r))
    (hRSort : SortedBy reader.lexLt rightS) :
    (xs.take r ++ rightS).Perm orig ∧ SortedBy reader.lexLt (xs.take r ++ rightS) := by
  have hord := strictWeakOrder_lexLt reader
  have hTakeLen : (xs.take r).length = r := by rw [List.length_take]; exact Nat.min_eq_left hPL.1
  have hAllPerm : (xs.take r ++ rightS).Perm xs :=
    (List.Perm.append_left (xs.take r) hRPerm).trans (by rw [List.take_append_drop])
  refine ⟨hAllPerm.trans hPerm, ?_⟩
  have hDrop : (xs.take r ++ rightS).drop r = rightS := by
    rw [List.drop_append, hTakeLen, Nat.sub_self, List.drop_zero,
      List.drop_of_length_le (by omega), List.nil_append]
  refine sortedBy_of_equal_pivot_join hord (k := r) (pivot := piv)
    (by rw [List.length_append, hTakeLen]; omega) ?_ ?_ (by rw [hDrop]; exact hRSort)
  · intro i hi hir
    have hiTake : i < (xs.take r).length := by omega
    rw [List.getElem_append_left hiTake, List.getElem_take]
    have hiXs : i < xs.length := by have := hPL.1; omega
    have hGeSent : reader.lexLt (xs[i]'hiXs) sentVal = false :=
      hSentLe _ (hPerm.subset (List.getElem_mem hiXs))
    have hLePiv : reader.lexLt piv (xs[i]'hiXs) = false := hPL.2.1 i hiXs hir
    exact ⟨hord.le_trans hSentGePiv hGeSent, hLePiv⟩
  · intro j hj hkr
    have hjR : j - r < rightS.length := by rw [List.length_append, hTakeLen] at hj; omega
    have hEq : (xs.take r ++ rightS)[j]'hj = rightS[j - r]'hjR := by
      rw [List.getElem_append_right (by omega)]; simp [hTakeLen]
    rw [hEq]
    exact partLeft_right_sentinel_lex reader hPL _ (hRPerm.subset (List.getElem_mem hjR))

/-! ## 2. Outer Loop `B2` (Strong Induction on `xs.length`) & Function WP (`B0`) -/

private theorem wpLexIntro_B2_loop
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {reader : SliceBytesReader} {maxDepth : Nat}
    (hBase : IntrosortLexBaseExt ext ab reader)
    (hDeep : 1 ≤ maxDepth → IntrosortLexDeepExt ext (maxDepth - 1) reader)
    (nBound : Nat) :
    ∀ (xs : List Pod16) (first last comp lmVal : BitVec 64)
      (leftmost : Bool) (dqSent : Dfrac) (sentVal : Pod16)
      (depthCur : Nat) (F : SepProp),
      xs.length ≤ nBound → depthCur ≤ maxDepth → depthCur < 2 ^ 64 →
      last = first + BitVec.ofNat 64 (16 * xs.length) →
      lmVal.getLsbD 0 = leftmost →
      (∀ x ∈ xs, reader.valid x) →
      (leftmost = false → reader.valid sentVal ∧ ∀ x ∈ xs, reader.lexLt x sentVal = false) →
      (∀ ys : List Pod16, ys.Perm xs → SortedBy reader.lexLt ys →
        ((if leftmost then emp else ptsTo (first - 16#64) dqSent (pod16Bytes sentVal)) ∗
          ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢ post []) →
      (∀ ys : List Pod16, ys.Perm xs → SortedBy reader.lexLt ys →
        ((if leftmost then emp else ptsTo (first - 16#64) dqSent (pod16Bytes sentVal)) ∗
          ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ F) ⊢ tailPost []) →
      ((if leftmost then emp else ptsTo (first - 16#64) dqSent (pod16Bytes sentVal)) ∗
        ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢
        wpLexIntroBlk ext onExit ab post tailPost 2
          [.int .w64 last, .int .w64 comp, .int .w64 (BitVec.ofNat 64 depthCur),
           .int .w64 lmVal, .int .w64 (last - 16#64), .int .w64 first] := by
  have hord := strictWeakOrder_lexLt reader
  induction nBound with
  | zero =>
    intro xs first last comp lmVal leftmost dqSent sentVal depthCur F
      hLen _ _ hLast _ _ _ hPost _
    have hNil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hNil
    have hLastEq : last = first := by simpa using hLast
    have hSub0 : last - first = 0#64 := by rw [hLastEq]; exact bv64_sub_self_lex first
    prog_enter; prog_steps_block
    refine entails_ite_false (by rw [hSub0]; decide) ?_
    prog_enter; prog_steps_block
    refine entails_ite_false (by rw [hSub0]; decide) ?_
    exact wpLexIntro_B74_ret (hPost [] (List.Perm.refl []) (by simp [SortedBy]))
  | succ n' ih =>
    intro xs first last comp lmVal leftmost dqSent sentVal depthCur F
      hLen hDepthLe hDepth64 hLast hLm hValid hSent hPost hTail
    -- Extract length bound 16 * xs.length ≤ 2 ^ 48 from ptsTo
    refine Entails.trans
      (sepConj_mono_right _ (sepConj_mono_left _ (ptsTo_pod16List_len_bound first .full xs))) ?_
    refine Entails.trans
      (Q := ⌜16 * xs.length ≤ 2 ^ 48⌝ ∗
        ((if leftmost then emp else ptsTo (first - 16#64) dqSent (pod16Bytes sentVal)) ∗
          ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ LexTemp16 ab ∗ F))
      (by sep_perm) (pure_sepConj_elim_left fun hBound48 => ?_)
    have hLt48 : xs.length < 2 ^ 48 := by omega
    have hSubLen : (last - first).sshiftRight 4 = BitVec.ofNat 64 xs.length := by
      rw [hLast, bv64_add_sub_left_lex]
      exact bv64_asr4_16_mul_lex xs.length hBound48
    let sentP : SepProp :=
      if leftmost then emp else ptsTo (first - 16#64) dqSent (pod16Bytes sentVal)
    prog_enter; prog_steps_block
    by_cases hGe3 : 3 ≤ xs.length
    · refine entails_ite_true (by rw [hSubLen, bv64_len_sgt2 hLt48]; simp [hGe3]) ?_
      -- B6: check == 3
      prog_enter; prog_steps_block
      by_cases hEq3 : xs.length = 3
      · refine entails_ite_true (by rw [hSubLen, bv64_len_eq (by omega) (by omega)]; simp [hEq3]) ?_
        refine Entails.trans (by sep_perm :
          (sentP ∗ ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢
          (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ LexTemp16 ab ∗ (sentP ∗ F))) ?_
        exact wpLexIntro_B30_sort3 hBase hEq3 hLast hValid fun ys hP hS =>
          Entails.trans (by sep_perm) (hTail ys hP hS)
      · refine entails_ite_false (by rw [hSubLen, bv64_len_eq (by omega) (by omega)]; simp [hEq3]) ?_
        -- B7: check == 4
        prog_enter; prog_steps_block
        by_cases hEq4 : xs.length = 4
        · refine entails_ite_true (by rw [hSubLen, bv64_len_eq (by omega) (by omega)]; simp [hEq4]) ?_
          refine Entails.trans (by sep_perm :
            (sentP ∗ ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢
            (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ LexTemp16 ab ∗ (sentP ∗ F))) ?_
          exact wpLexIntro_B41_sort4 hBase hEq4 hLast hValid fun ys hP hS =>
            Entails.trans (by sep_perm) (hTail ys hP hS)
        · refine entails_ite_false (by rw [hSubLen, bv64_len_eq (by omega) (by omega)]; simp [hEq4]) ?_
          -- B8: check == 5
          prog_enter; prog_steps_block
          by_cases hEq5 : xs.length = 5
          · refine entails_ite_true (by rw [hSubLen, bv64_len_eq (by omega) (by omega)]; simp [hEq5]) ?_
            refine Entails.trans (by sep_perm :
              (sentP ∗ ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢
              (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ LexTemp16 ab ∗ (sentP ∗ F))) ?_
            exact wpLexIntro_B31_sort5 hBase hEq5 hLast hValid fun ys hP hS =>
              Entails.trans (by sep_perm) (hTail ys hP hS)
          · refine entails_ite_false (by rw [hSubLen, bv64_len_eq (by omega) (by omega)]; simp [hEq5]) ?_
            -- B9: check ≤ 23
            prog_enter; prog_steps_block
            by_cases hLe23 : xs.length ≤ 23
            · refine entails_ite_true (by rw [hSubLen, bv64_len_sle23 hLt48]; simp [hLe23]) ?_
              exact wpLexIntro_B42_insSort (by omega) hLast hBound48 hLm hValid hSent
                fun ys hP hS => hPost ys hP hS
            · refine entails_ite_false (by rw [hSubLen, bv64_len_sle23 hLt48]; simp [hLe23]) ?_
              have hGe24 : 24 ≤ xs.length := by omega
              -- B10: check depthCur == 0
              prog_enter; prog_steps_block
              cases depthCur with
              | zero =>
                refine entails_ite_true (by decide) ?_
                rw [hSubLen]
                refine Entails.trans (by sep_perm :
                  (sentP ∗ ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢
                  (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ LexTemp16 ab ∗ (sentP ∗ F))) ?_
                exact wpLexIntro_B68_heapsort hBase (by omega) hLast hBound48 hValid fun ys hP hS =>
                  Entails.trans (by sep_perm) (hPost ys hP hS)
              | succ d' =>
                have hDNe0 : (BitVec.ofNat 64 (d' + 1) == 0#64) = false := by
                  rw [bv64_ofNat_eq_zero hDepth64]; simp
                refine entails_ite_false hDNe0 ?_
                rw [hSubLen]
                have hDeepExt := hDeep (by omega)
                -- B11: pivot selection -> B23 (part_right) or B27 (part_left)
                refine wpLexIntro_B11_pivot hDeepExt hGe24 hLast hBound48 rfl (by omega) hDepth64
                  hLm hValid hSent ?_ ?_
                · -- B23: __partition_with_equals_on_right
                  intro ys hPermY hGuard
                  have hLenY : ys.length = xs.length := hPermY.length_eq
                  have hLastY : last = first + BitVec.ofNat 64 (16 * ys.length) := by
                    rw [hLenY]; exact hLast
                  have hValidY : ∀ x ∈ ys, reader.valid x := valid_of_perm_lex hValid hPermY
                  have hSubD : (d' + 1) - 1 = d' := by omega
                  rw [hSubD]
                  prog_enter; prog_steps_block
                  refine wpOps_call_erased_rule arm64V4Arch ext _ ab _
                    (spec := V4CallSpec.ofCallSpecExact 2 3 2 (stdPartRightPod16LexSpec reader ys))
                    (F := sentP ∗ LexTemp16 ab ∗ F)
                    (hDeepExt.partRight ys) ?_ ?_
                  · simp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdPartRightPod16LexSpec,
                      CallSpec.fn3_pair, envGetList, envGet, List.getD, List.getElem?_cons_succ,
                      List.getElem?_cons_zero, Option.getD_some, matchGprList, List.map,
                      CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
                    refine Entails.trans (by sep_perm :
                      (sentP ∗ ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢
                      (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem) ∗
                        (sentP ∗ LexTemp16 ab ∗ F)) ?_
                    exact sepConj_mono_left _ (pure_sepConj_intro_left
                      ⟨hLastY, by omega, hValidY, hGuard⟩ (Entails.refl _))
                  · intro rets
                    simp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdPartRightPod16LexSpec,
                      CallSpec.fn3_pair, envGetList]
                    rcases rets with _ | ⟨r0v, rets1⟩
                    · exact pure_sepConj_elim_left (fun h : False => h.elim)
                    cases r0v with
                    | bool _ | v128 _ => exact pure_sepConj_elim_left (fun h : False => h.elim)
                    | int w0 r0 =>
                      cases w0 with
                      | w8 | w16 | w32 => exact pure_sepConj_elim_left (fun h : False => h.elim)
                      | w64 =>
                        rcases rets1 with _ | ⟨r1v, rets2⟩
                        · exact pure_sepConj_elim_left (fun h : False => h.elim)
                        cases r1v with
                        | bool _ | v128 _ => exact pure_sepConj_elim_left (fun h : False => h.elim)
                        | int w1 r1 =>
                          cases w1 with
                          | w8 | w16 | w32 => exact pure_sepConj_elim_left (fun h : False => h.elim)
                          | w64 =>
                            cases rets2; case cons _ _ => exact pure_sepConj_elim_left (fun h : False => h.elim)
                            simp only [matchGprList, List.map, CallSpec.a64, CallSpec.listGetD,
                              AbiVal.as64, List.reverse_cons, List.reverse_nil, List.nil_append,
                              List.cons_append, List.getD,
                              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
                            refine sepExists_sepConj_elim_left fun ys1 => ?_
                            refine sepExists_sepConj_elim_left fun k => ?_
                            refine sepExists_sepConj_elim_left fun alreadyPart => ?_
                            refine Entails.trans
                              (Q := ⌜k < ys1.length ∧ r0 = first + BitVec.ofNat 64 (16 * k) ∧
                                r1 = (if alreadyPart then 1#64 else 0#64) ∧ ys1.Perm ys ∧
                                (∀ (h0 : 0 < ys.length) (hk : k < ys1.length),
                                  ys1[k]'hk = ys[0]'h0 ∧ IsPartRightResult reader.lexLt ys1 (ys[0]'h0) k)⌝ ∗
                                (ptsTo first .full (pod16ListBytes ys1) ∗ reader.mem ∗
                                  sentP ∗ LexTemp16 ab ∗ F))
                              (by sep_perm) ?_
                            refine pure_sepConj_elim_left fun ⟨hkLt, hr0, hr1, hP1, hPR⟩ => ?_
                            have hPerm1 : ys1.Perm xs := hP1.trans hPermY
                            have hLen1 : ys1.length = xs.length := hPerm1.length_eq
                            have hValid1 : ∀ x ∈ ys1, reader.valid x := valid_of_perm_lex hValid hPerm1
                            have ⟨hPivEq, hPartR⟩ := hPR (by omega) hkLt
                            have hPartAt : IsPartitionedAt reader.lexLt ys1 k :=
                              isPartitionedAt_of_partRight_lex reader hkLt hPivEq hPartR
                            let piv : Pod16 := ys1[k]'hkLt
                            let pivPtr : BitVec 64 := first + BitVec.ofNat 64 (16 * k)
                            have hPivP16 : pivPtr + 16#64 = first + BitVec.ofNat 64 (16 * (k + 1)) :=
                              bv64_mul16_add16_lex first k
                            have hPivP16Sub : first + BitVec.ofNat 64 (16 * (k + 1)) - 16#64 = pivPtr := by
                              rw [← hPivP16]; exact bv64_add_sub_right_lex pivPtr 16#64
                            have hRightLast : last =
                                (first + BitVec.ofNat 64 (16 * (k + 1))) +
                                  BitVec.ofNat 64 (16 * (ys1.drop (k + 1)).length) := by
                              rw [List.length_drop, hLast, ← hLen1]
                              exact bv64_last_sub_drop_16 first (by omega)
                            have hRightSent : ∀ x ∈ ys1.drop (k + 1), reader.lexLt x piv = false :=
                              introsort_right_sentinel hPartAt
                            have hPivValid : reader.valid piv := hValid1 _ (List.getElem_mem hkLt)
                            have hTakeLen : (ys1.take k).length = k := by
                              rw [List.length_take]; exact Nat.min_eq_left (by omega)
                            have hLeftSent : leftmost = false →
                                reader.valid sentVal ∧ ∀ x ∈ ys1.take k, reader.lexLt x sentVal = false := by
                              intro hlmF
                              have ⟨hSV, hSL⟩ := hSent hlmF
                              exact ⟨hSV, fun x hx =>
                                hSL x (hPerm1.subset (List.mem_of_mem_take hx))⟩
                            -- Shared B26 helper: recursively sort left [first..pivPtr), then B2 on right
                            have hB26 : ∀ (leftCur rightCur : List Pod16),
                                leftCur.Perm (ys1.take k) → rightCur.Perm (ys1.drop (k + 1)) →
                                (ptsTo first .full (pod16ListBytes leftCur) ∗
                                  ptsTo pivPtr .full (pod16Bytes piv) ∗
                                  ptsTo (first + BitVec.ofNat 64 (16 * (k + 1))) .full (pod16ListBytes rightCur) ∗
                                  sentP ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢
                                wpLexIntroBlk ext onExit ab post tailPost 26
                                  [.int .w64 last, .int .w64 first, .int .w64 comp,
                                   .int .w64 (BitVec.ofNat 64 d'), .int .w64 lmVal,
                                   .int .w64 (last - 16#64), .int .w64 pivPtr] := by
                              intro leftCur rightCur hPLeft hPRight
                              have hLLeft : leftCur.length = k := by rw [hPLeft.length_eq, hTakeLen]
                              have hLRight : rightCur.length = (ys1.drop (k + 1)).length := hPRight.length_eq
                              prog_enter; prog_steps_block
                              refine wpOps_call_erased_rule arm64V4Arch ext _ ab _
                                (spec := V4CallSpec.ofCallSpecExact 4 5 0
                                  (stdIntrosortPod16LexSpec reader leftCur d' leftmost dqSent sentVal))
                                (F := ptsTo pivPtr .full (pod16Bytes piv) ∗
                                  ptsTo (first + BitVec.ofNat 64 (16 * (k + 1))) .full (pod16ListBytes rightCur) ∗
                                  LexTemp16 ab ∗ F)
                                (hDeepExt.recIntro leftCur d' leftmost dqSent sentVal (by omega)) ?_ ?_
                              · simp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec,
                                  stdIntrosortPod16LexSpec, CallSpec.fn5_void, envGetList, envGet,
                                  List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
                                  Option.getD_some, matchGprList, List.map, CallSpec.a64,
                                  CallSpec.listGetD, AbiVal.as64]
                                refine Entails.trans (by sep_perm :
                                  (ptsTo first .full (pod16ListBytes leftCur) ∗
                                    ptsTo pivPtr .full (pod16Bytes piv) ∗
                                    ptsTo (first + BitVec.ofNat 64 (16 * (k + 1))) .full (pod16ListBytes rightCur) ∗
                                    sentP ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢
                                  (sentP ∗ ptsTo first .full (pod16ListBytes leftCur) ∗ reader.mem) ∗
                                  (ptsTo pivPtr .full (pod16Bytes piv) ∗
                                    ptsTo (first + BitVec.ofNat 64 (16 * (k + 1))) .full (pod16ListBytes rightCur) ∗
                                    LexTemp16 ab ∗ F)) ?_
                                refine sepConj_mono_left _ (pure_sepConj_intro_left ?_ (Entails.refl _))
                                refine ⟨by rw [hLLeft], trivial, by omega, ?_, ?_, ?_⟩
                                · rw [bv64_zext_trunc32_and1_getLsbD0, hLm]
                                · exact valid_of_perm_lex
                                    (fun x hx => hValid1 x (List.mem_of_mem_take hx)) hPLeft
                                · intro hlmF
                                  have ⟨hSV, hSL⟩ := hLeftSent hlmF
                                  exact ⟨hSV, fun x hx => hSL x (hPLeft.subset hx)⟩
                              · intro recRets
                                simp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec,
                                  stdIntrosortPod16LexSpec, CallSpec.fn5_void, envGetList]
                                cases recRets with
                                | cons _ _ =>
                                  dsimp only [matchGprList]
                                  exact pure_sepConj_elim_left (fun h : False => h.elim)
                                | nil =>
                                  dsimp only [matchGprList, List.reverse_nil, List.nil_append]
                                  refine sepExists_sepConj_elim_left fun leftS => ?_
                                  refine Entails.trans
                                    (Q := ⌜leftS.Perm leftCur ∧ SortedBy reader.lexLt leftS⌝ ∗
                                      (ptsTo ((first + BitVec.ofNat 64 (16 * (k + 1))) - 16#64) .full (pod16Bytes piv) ∗
                                        ptsTo (first + BitVec.ofNat 64 (16 * (k + 1))) .full (pod16ListBytes rightCur) ∗
                                        reader.mem ∗ LexTemp16 ab ∗
                                        (ptsTo first .full (pod16ListBytes leftS) ∗ sentP ∗ F)))
                                    (by rw [hPivP16Sub]; sep_perm) ?_
                                  refine pure_sepConj_elim_left fun ⟨hPLS, hSLS⟩ => ?_
                                  -- B26 -> B2 on rightCur with leftmost = false, sentVal = piv
                                  prog_steps_block
                                  rw [hPivP16]
                                  have hRightLast' : last =
                                      (first + BitVec.ofNat 64 (16 * (k + 1))) +
                                        BitVec.ofNat 64 (16 * rightCur.length) := by
                                    rw [hLRight]; exact hRightLast
                                  have hLenDrop : rightCur.length ≤ n' := by
                                    rw [hLRight, List.length_drop]; omega
                                  refine ih rightCur (first + BitVec.ofNat 64 (16 * (k + 1))) last
                                    comp 0#64 false .full piv d'
                                    (ptsTo first .full (pod16ListBytes leftS) ∗ sentP ∗ F)
                                    hLenDrop (by omega) (by omega) hRightLast' rfl
                                    (valid_of_perm_lex
                                      (fun x hx => hValid1 x (List.mem_of_mem_drop hx)) hPRight)
                                    (fun _ => ⟨hPivValid, fun x hx => hRightSent x (hPRight.subset hx)⟩)
                                    ?_ ?_
                                  · intro rightS hPRS hSRS
                                    have ⟨hPermAll, hSortAll⟩ := introsort_rec_join hord hPerm1 hPartAt
                                      (hPLS.trans hPLeft) hSLS (hPRS.trans hPRight) hSRS
                                    have hLSLen : leftS.length = k := by rw [hPLS.length_eq, hLLeft]
                                    have hJoin := pod16Array_join3 first .full leftS piv rightS
                                      (by
                                        have h2 : rightS.length = ys1.length - (k + 1) := by
                                          rw [hPRS.length_eq, hLRight, List.length_drop]
                                        omega)
                                    rw [hLSLen] at hJoin
                                    refine Entails.trans ?_ (hPost (leftS ++ piv :: rightS) hPermAll hSortAll)
                                    rw [← hJoin, hPivP16Sub]; simp only [Bool.false_eq_true, ↓reduceIte]; sep_perm
                                  · intro rightS hPRS hSRS
                                    have ⟨hPermAll, hSortAll⟩ := introsort_rec_join hord hPerm1 hPartAt
                                      (hPLS.trans hPLeft) hSLS (hPRS.trans hPRight) hSRS
                                    have hLSLen : leftS.length = k := by rw [hPLS.length_eq, hLLeft]
                                    have hJoin := pod16Array_join3 first .full leftS piv rightS
                                      (by
                                        have h2 : rightS.length = ys1.length - (k + 1) := by
                                          rw [hPRS.length_eq, hLRight, List.length_drop]
                                        omega)
                                    rw [hLSLen] at hJoin
                                    refine Entails.trans ?_ (hTail (leftS ++ piv :: rightS) hPermAll hSortAll)
                                    rw [← hJoin, hPivP16Sub]; simp only [Bool.false_eq_true, ↓reduceIte]; sep_perm
                            -- Back in B23: split ys1 into (take k, piv, drop (k + 1)) and branch on alreadyPart
                            prog_steps_block
                            rw [hr0, hr1, pod16Array_split3 first .full ys1 k hkLt (by omega)]
                            cases alreadyPart with
                            | false =>
                              simp only [Bool.false_eq_true, ↓reduceIte,
                                show (0#64 &&& 1#64 == 0#64) = true by decide]
                              exact Entails.trans (by sep_perm)
                                (hB26 (ys1.take k) (ys1.drop (k + 1))
                                  (List.Perm.refl _) (List.Perm.refl _))
                            | true =>
                              simp only [↓reduceIte,
                                show (1#64 &&& 1#64 == 0#64) = false by decide,
                                Bool.false_eq_true]
                              -- B24: call ins_sort_inc on left, then ins_sort_inc on right
                              prog_enter; prog_steps_block
                              refine wpOps_call_erased_rule arm64V4Arch ext _ ab _
                                (spec := V4CallSpec.ofCallSpecExact 3 3 1
                                  (stdInsSortIncPod16LexSpec reader (ys1.take k)))
                                (F := ptsTo pivPtr .full (pod16Bytes piv) ∗
                                  ptsTo (first + BitVec.ofNat 64 (16 * (k + 1))) .full
                                    (pod16ListBytes (ys1.drop (k + 1))) ∗
                                  sentP ∗ LexTemp16 ab ∗ F)
                                (hDeepExt.insSortInc (ys1.take k)) ?_ ?_
                              · simp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec,
                                  stdInsSortIncPod16LexSpec, CallSpec.fn3, envGetList, envGet,
                                  List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
                                  Option.getD_some, matchGprList, List.map, CallSpec.a64,
                                  CallSpec.listGetD, AbiVal.as64]
                                refine Entails.trans (by sep_perm :
                                  ((ptsTo first .full (pod16ListBytes (ys1.take k)) ∗
                                      ptsTo pivPtr .full (pod16Bytes piv) ∗
                                      ptsTo (first + BitVec.ofNat 64 (16 * (k + 1))) .full
                                        (pod16ListBytes (ys1.drop (k + 1)))) ∗
                                    reader.mem ∗ sentP ∗ LexTemp16 ab ∗ F) ⊢
                                  (ptsTo first .full (pod16ListBytes (ys1.take k)) ∗ reader.mem) ∗
                                  (ptsTo pivPtr .full (pod16Bytes piv) ∗
                                    ptsTo (first + BitVec.ofNat 64 (16 * (k + 1))) .full
                                      (pod16ListBytes (ys1.drop (k + 1))) ∗
                                    sentP ∗ LexTemp16 ab ∗ F)) ?_
                                exact sepConj_mono_left _ (pure_sepConj_intro_left
                                  ⟨by rw [hTakeLen], fun x hx => hValid1 x (List.mem_of_mem_take hx)⟩
                                  (Entails.refl _))
                              · intro retsL
                                simp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec,
                                  stdInsSortIncPod16LexSpec, CallSpec.fn3, envGetList]
                                rcases retsL with _ | ⟨rLv, retsL1⟩
                                · exact pure_sepConj_elim_left (fun h : False => h.elim)
                                cases rLv with
                                | bool _ | v128 _ => exact pure_sepConj_elim_left (fun h : False => h.elim)
                                | int wL rL =>
                                  cases wL with
                                  | w8 | w16 | w32 => exact pure_sepConj_elim_left (fun h : False => h.elim)
                                  | w64 =>
                                    cases retsL1; case cons _ _ => exact pure_sepConj_elim_left (fun h : False => h.elim)
                                    dsimp only [matchGprList, List.map, CallSpec.a64,
                                      CallSpec.listGetD, AbiVal.as64, List.reverse_cons,
                                      List.reverse_nil, List.nil_append, List.cons_append]
                                    refine sepExists_sepConj_elim_left fun left1 => ?_
                                    refine sepExists_sepConj_elim_left fun doneL => ?_
                                    refine Entails.trans
                                      (Q := ⌜left1.Perm (ys1.take k) ∧
                                        rL = (if doneL then 1#64 else 0#64) ∧
                                        (doneL = true → SortedBy reader.lexLt left1)⌝ ∗
                                        (ptsTo first .full (pod16ListBytes left1) ∗ reader.mem ∗
                                          ptsTo pivPtr .full (pod16Bytes piv) ∗
                                          ptsTo (first + BitVec.ofNat 64 (16 * (k + 1))) .full
                                            (pod16ListBytes (ys1.drop (k + 1))) ∗
                                          sentP ∗ LexTemp16 ab ∗ F))
                                      (by sep_perm) ?_
                                    refine pure_sepConj_elim_left fun ⟨hPL1, hrL, hSL1⟩ => ?_
                                    prog_steps_block
                                    -- Second call in B24: ins_sort_inc on right [pivPtr + 16 .. last)
                                    refine wpOps_call_erased_rule arm64V4Arch ext _ ab _
                                      (spec := V4CallSpec.ofCallSpecExact 3 3 1
                                        (stdInsSortIncPod16LexSpec reader (ys1.drop (k + 1))))
                                      (F := ptsTo first .full (pod16ListBytes left1) ∗
                                        ptsTo pivPtr .full (pod16Bytes piv) ∗
                                        sentP ∗ LexTemp16 ab ∗ F)
                                      (hDeepExt.insSortInc (ys1.drop (k + 1))) ?_ ?_
                                    · simp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec,
                                        stdInsSortIncPod16LexSpec, CallSpec.fn3, envGetList, envGet,
                                        List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
                                        Option.getD_some, matchGprList, List.map, CallSpec.a64,
                                        CallSpec.listGetD, AbiVal.as64]
                                      rw [hPivP16]
                                      refine Entails.trans (by sep_perm :
                                        (ptsTo first .full (pod16ListBytes left1) ∗ reader.mem ∗
                                          ptsTo pivPtr .full (pod16Bytes piv) ∗
                                          ptsTo (first + BitVec.ofNat 64 (16 * (k + 1))) .full
                                            (pod16ListBytes (ys1.drop (k + 1))) ∗
                                          sentP ∗ LexTemp16 ab ∗ F) ⊢
                                        (ptsTo (first + BitVec.ofNat 64 (16 * (k + 1))) .full
                                          (pod16ListBytes (ys1.drop (k + 1))) ∗ reader.mem) ∗
                                        (ptsTo first .full (pod16ListBytes left1) ∗
                                          ptsTo pivPtr .full (pod16Bytes piv) ∗
                                          sentP ∗ LexTemp16 ab ∗ F)) ?_
                                      exact sepConj_mono_left _ (pure_sepConj_intro_left
                                        ⟨hRightLast, fun x hx => hValid1 x (List.mem_of_mem_drop hx)⟩
                                        (Entails.refl _))
                                    · intro retsR
                                      simp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec,
                                        stdInsSortIncPod16LexSpec, CallSpec.fn3, envGetList]
                                      rcases retsR with _ | ⟨rRv, retsR1⟩
                                      · exact pure_sepConj_elim_left (fun h : False => h.elim)
                                      cases rRv with
                                      | bool _ | v128 _ => exact pure_sepConj_elim_left (fun h : False => h.elim)
                                      | int wR rR =>
                                        cases wR with
                                        | w8 | w16 | w32 =>
                                          exact pure_sepConj_elim_left (fun h : False => h.elim)
                                        | w64 =>
                                          cases retsR1; case cons _ _ => exact pure_sepConj_elim_left (fun h : False => h.elim)
                                          dsimp only [matchGprList, List.map, CallSpec.a64,
                                            CallSpec.listGetD, AbiVal.as64, List.reverse_cons,
                                            List.reverse_nil, List.nil_append, List.cons_append]
                                          refine sepExists_sepConj_elim_left fun right1 => ?_
                                          refine sepExists_sepConj_elim_left fun doneR => ?_
                                          refine Entails.trans
                                            (Q := ⌜right1.Perm (ys1.drop (k + 1)) ∧
                                              rR = (if doneR then 1#64 else 0#64) ∧
                                              (doneR = true → SortedBy reader.lexLt right1)⌝ ∗
                                              (ptsTo (first + BitVec.ofNat 64 (16 * (k + 1))) .full
                                                (pod16ListBytes right1) ∗ reader.mem ∗
                                                ptsTo first .full (pod16ListBytes left1) ∗
                                                ptsTo pivPtr .full (pod16Bytes piv) ∗
                                                sentP ∗ LexTemp16 ab ∗ F))
                                            (by rw [hPivP16]; sep_perm) ?_
                                          refine pure_sepConj_elim_left fun ⟨hPR1, hrR, hSR1⟩ => ?_
                                          prog_steps_block
                                          rw [hrR, hrL]
                                          cases doneR with
                                          | true =>
                                            -- B28: right is sorted! Check doneL
                                            simp only [↓reduceIte,
                                              show (1#64 &&& 1#64 != 0#64) = true by decide]
                                            prog_enter; prog_steps_block
                                            cases doneL with
                                            | true =>
                                              -- B29 -> B74: BOTH sorted!
                                              simp only [↓reduceIte,
                                                show (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) &&& 1#64 == 0#64) = false by decide,
                                                Bool.false_eq_true]
                                              prog_enter; prog_steps_block
                                              have ⟨hPermAll, hSortAll⟩ := introsort_rec_join hord
                                                hPerm1 hPartAt hPL1 (hSL1 rfl) hPR1 (hSR1 rfl)
                                              have hL1Len : left1.length = k := by rw [hPL1.length_eq, hTakeLen]
                                              have hJoin := pod16Array_join3 first .full left1 piv right1
                                                (by
                                                  have h2 : right1.length = ys1.length - (k + 1) := by
                                                    rw [hPR1.length_eq, List.length_drop]
                                                  omega)
                                              rw [hL1Len] at hJoin
                                              exact Entails.trans
                                                (by rw [← hJoin]; sep_perm)
                                                (hPost (left1 ++ piv :: right1) hPermAll hSortAll)
                                            | false =>
                                              -- B1 -> B2 on left1 (last := pivPtr, lastM16 := pivPtr - 16)
                                              simp only [Bool.false_eq_true, ↓reduceIte,
                                                show (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) &&& 1#64 == 0#64) = true by decide]
                                              prog_enter; prog_steps_block
                                              have hLLeft1 : left1.length = k := by rw [hPL1.length_eq, hTakeLen]
                                              refine Entails.trans (by sep_perm :
                                                (ptsTo (first + BitVec.ofNat 64 (16 * (k + 1))) .full (pod16ListBytes right1) ∗
                                                  reader.mem ∗ ptsTo first .full (pod16ListBytes left1) ∗
                                                  ptsTo pivPtr .full (pod16Bytes piv) ∗ sentP ∗ LexTemp16 ab ∗ F) ⊢
                                                sentP ∗ ptsTo first .full (pod16ListBytes left1) ∗
                                                  reader.mem ∗ LexTemp16 ab ∗
                                                  (ptsTo pivPtr .full (pod16Bytes piv) ∗
                                                    ptsTo (first + BitVec.ofNat 64 (16 * (k + 1))) .full
                                                      (pod16ListBytes right1) ∗ F)) ?_
                                              refine ih left1 first pivPtr comp lmVal leftmost dqSent
                                                sentVal d'
                                                (ptsTo pivPtr .full (pod16Bytes piv) ∗
                                                  ptsTo (first + BitVec.ofNat 64 (16 * (k + 1))) .full
                                                    (pod16ListBytes right1) ∗ F)
                                                (by omega) (by omega) (by omega)
                                                (by rw [hLLeft1]) hLm
                                                (valid_of_perm_lex
                                                  (fun x hx => hValid1 x (List.mem_of_mem_take hx)) hPL1)
                                                (fun hlmF => by
                                                  have ⟨hSV, hSL⟩ := hLeftSent hlmF
                                                  exact ⟨hSV, fun x hx => hSL x (hPL1.subset hx)⟩)
                                                ?_ ?_
                                              · intro leftS hPLS hSLS
                                                have ⟨hPermAll, hSortAll⟩ := introsort_rec_join hord
                                                  hPerm1 hPartAt (hPLS.trans hPL1) hSLS hPR1 (hSR1 rfl)
                                                have hLSLen : leftS.length = k := by rw [hPLS.length_eq, hLLeft1]
                                                have hJoin := pod16Array_join3 first .full leftS piv right1
                                                  (by
                                                    have h2 : right1.length = ys1.length - (k + 1) := by
                                                      rw [hPR1.length_eq, List.length_drop]
                                                    omega)
                                                rw [hLSLen] at hJoin
                                                refine Entails.trans (by rw [← hJoin]; sep_perm)
                                                  (hPost (leftS ++ piv :: right1) hPermAll hSortAll)
                                              · intro leftS hPLS hSLS
                                                have ⟨hPermAll, hSortAll⟩ := introsort_rec_join hord
                                                  hPerm1 hPartAt (hPLS.trans hPL1) hSLS hPR1 (hSR1 rfl)
                                                have hLSLen : leftS.length = k := by rw [hPLS.length_eq, hLLeft1]
                                                have hJoin := pod16Array_join3 first .full leftS piv right1
                                                  (by
                                                    have h2 : right1.length = ys1.length - (k + 1) := by
                                                      rw [hPR1.length_eq, List.length_drop]
                                                    omega)
                                                rw [hLSLen] at hJoin
                                                refine Entails.trans (by rw [← hJoin]; sep_perm)
                                                  (hTail (leftS ++ piv :: right1) hPermAll hSortAll)
                                          | false =>
                                            -- B25: right NOT sorted. Check doneL
                                            simp only [Bool.false_eq_true, ↓reduceIte,
                                              show (0#64 &&& 1#64 != 0#64) = false by decide]
                                            prog_enter; prog_steps_block
                                            cases doneL with
                                            | true =>
                                              -- B25 -> B2 on right1, preserving lmVal, depth' = d'
                                              simp only [↓reduceIte,
                                                show (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) &&& 1#64 != 0#64) = true by decide]
                                              rw [hPivP16]
                                              have hR1Len : right1.length = (ys1.drop (k + 1)).length := hPR1.length_eq
                                              have hR1Last : last =
                                                  (first + BitVec.ofNat 64 (16 * (k + 1))) +
                                                    BitVec.ofNat 64 (16 * right1.length) := by
                                                rw [hR1Len]; exact hRightLast
                                              cases leftmost with
                                              | true =>
                                                refine Entails.trans (by dsimp only [sentP, ite_true]; sep_perm :
                                                  (ptsTo (first + BitVec.ofNat 64 (16 * (k + 1))) .full (pod16ListBytes right1) ∗
                                                    reader.mem ∗ ptsTo first .full (pod16ListBytes left1) ∗
                                                    ptsTo pivPtr .full (pod16Bytes piv) ∗
                                                    sentP ∗ LexTemp16 ab ∗ F) ⊢
                                                  emp ∗ ptsTo (first + BitVec.ofNat 64 (16 * (k + 1))) .full (pod16ListBytes right1) ∗
                                                    reader.mem ∗ LexTemp16 ab ∗
                                                    (ptsTo first .full (pod16ListBytes left1) ∗
                                                      ptsTo pivPtr .full (pod16Bytes piv) ∗ F)) ?_
                                                refine ih right1 (first + BitVec.ofNat 64 (16 * (k + 1))) last
                                                  comp lmVal true .full piv d'
                                                  (ptsTo first .full (pod16ListBytes left1) ∗
                                                    ptsTo pivPtr .full (pod16Bytes piv) ∗ F)
                                                  (by rw [hR1Len, List.length_drop]; omega)
                                                  (by omega) (by omega) hR1Last hLm
                                                  (valid_of_perm_lex
                                                    (fun x hx => hValid1 x (List.mem_of_mem_drop hx)) hPR1)
                                                  (fun h => nomatch h) ?_ ?_
                                                · intro rightS hPRS hSRS
                                                  have ⟨hPermAll, hSortAll⟩ := introsort_rec_join hord
                                                    hPerm1 hPartAt hPL1 (hSL1 rfl) (hPRS.trans hPR1) hSRS
                                                  have hL1Len : left1.length = k := by rw [hPL1.length_eq, hTakeLen]
                                                  have hJoin := pod16Array_join3 first .full left1 piv rightS
                                                    (by
                                                      have h2 : rightS.length = ys1.length - (k + 1) := by
                                                        rw [hPRS.length_eq, hR1Len, List.length_drop]
                                                      omega)
                                                  rw [hL1Len] at hJoin
                                                  refine Entails.trans (by rw [← hJoin]; simp only [↓reduceIte]; sep_perm)
                                                    (hPost (left1 ++ piv :: rightS) hPermAll hSortAll)
                                                · intro rightS hPRS hSRS
                                                  have ⟨hPermAll, hSortAll⟩ := introsort_rec_join hord
                                                    hPerm1 hPartAt hPL1 (hSL1 rfl) (hPRS.trans hPR1) hSRS
                                                  have hL1Len : left1.length = k := by rw [hPL1.length_eq, hTakeLen]
                                                  have hJoin := pod16Array_join3 first .full left1 piv rightS
                                                    (by
                                                      have h2 : rightS.length = ys1.length - (k + 1) := by
                                                        rw [hPRS.length_eq, hR1Len, List.length_drop]
                                                      omega)
                                                  rw [hL1Len] at hJoin
                                                  refine Entails.trans (by rw [← hJoin]; simp only [↓reduceIte]; sep_perm)
                                                    (hTail (left1 ++ piv :: rightS) hPermAll hSortAll)
                                              | false =>
                                                refine Entails.trans (by rw [hPivP16Sub]; sep_perm :
                                                  (ptsTo (first + BitVec.ofNat 64 (16 * (k + 1))) .full (pod16ListBytes right1) ∗
                                                    reader.mem ∗ ptsTo first .full (pod16ListBytes left1) ∗
                                                    ptsTo pivPtr .full (pod16Bytes piv) ∗
                                                    sentP ∗ LexTemp16 ab ∗ F) ⊢
                                                  ptsTo ((first + BitVec.ofNat 64 (16 * (k + 1))) - 16#64) .full (pod16Bytes piv) ∗
                                                    ptsTo (first + BitVec.ofNat 64 (16 * (k + 1))) .full (pod16ListBytes right1) ∗
                                                    reader.mem ∗ LexTemp16 ab ∗
                                                    (ptsTo first .full (pod16ListBytes left1) ∗ sentP ∗ F)) ?_
                                                refine ih right1 (first + BitVec.ofNat 64 (16 * (k + 1))) last
                                                  comp lmVal false .full piv d'
                                                  (ptsTo first .full (pod16ListBytes left1) ∗ sentP ∗ F)
                                                  (by rw [hR1Len, List.length_drop]; omega)
                                                  (by omega) (by omega) hR1Last hLm
                                                  (valid_of_perm_lex
                                                    (fun x hx => hValid1 x (List.mem_of_mem_drop hx)) hPR1)
                                                  (fun _ => ⟨hPivValid, fun x hx => hRightSent x (hPR1.subset hx)⟩)
                                                  ?_ ?_
                                                · intro rightS hPRS hSRS
                                                  have ⟨hPermAll, hSortAll⟩ := introsort_rec_join hord
                                                    hPerm1 hPartAt hPL1 (hSL1 rfl) (hPRS.trans hPR1) hSRS
                                                  have hL1Len : left1.length = k := by rw [hPL1.length_eq, hTakeLen]
                                                  have hJoin := pod16Array_join3 first .full left1 piv rightS
                                                    (by
                                                      have h2 : rightS.length = ys1.length - (k + 1) := by
                                                        rw [hPRS.length_eq, hR1Len, List.length_drop]
                                                      omega)
                                                  rw [hL1Len] at hJoin
                                                  refine Entails.trans
                                                    (by rw [← hJoin, hPivP16Sub]; simp only [sentP, Bool.false_eq_true, ↓reduceIte]; sep_perm)
                                                    (hPost (left1 ++ piv :: rightS) hPermAll hSortAll)
                                                · intro rightS hPRS hSRS
                                                  have ⟨hPermAll, hSortAll⟩ := introsort_rec_join hord
                                                    hPerm1 hPartAt hPL1 (hSL1 rfl) (hPRS.trans hPR1) hSRS
                                                  have hL1Len : left1.length = k := by rw [hPL1.length_eq, hTakeLen]
                                                  have hJoin := pod16Array_join3 first .full left1 piv rightS
                                                    (by
                                                      have h2 : rightS.length = ys1.length - (k + 1) := by
                                                        rw [hPRS.length_eq, hR1Len, List.length_drop]
                                                      omega)
                                                  rw [hL1Len] at hJoin
                                                  refine Entails.trans
                                                    (by rw [← hJoin, hPivP16Sub]; simp only [sentP, Bool.false_eq_true, ↓reduceIte]; sep_perm)
                                                    (hTail (left1 ++ piv :: rightS) hPermAll hSortAll)
                                            | false =>
                                              -- B25 -> B26
                                              simp only [Bool.false_eq_true, ↓reduceIte,
                                                show (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) &&& 1#64 != 0#64) = false by decide]
                                              exact Entails.trans (by sep_perm) (hB26 left1 right1 hPL1 hPR1)
                · -- B27: __partition_with_equals_on_left (leftmost = false, sentVal ≥ ys[0])
                  intro ys hLmFalse hPermY hSentGePiv
                  have hLenY : ys.length = xs.length := hPermY.length_eq
                  have hLastY : last = first + BitVec.ofNat 64 (16 * ys.length) := by
                    rw [hLenY]; exact hLast
                  have hValidY : ∀ x ∈ ys, reader.valid x := valid_of_perm_lex hValid hPermY
                  have ⟨_, hSL⟩ := hSent hLmFalse
                  have h0LtY : 0 < ys.length := by omega
                  have hSubD : (d' + 1) - 1 = d' := by omega
                  rw [hSubD]
                  prog_enter; prog_steps_block
                  refine wpOps_call_erased_rule arm64V4Arch ext _ ab _
                    (spec := V4CallSpec.ofCallSpecExact 3 3 1 (stdPartLeftPod16LexSpec reader ys))
                    (F := ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗ LexTemp16 ab ∗ F)
                    (hDeepExt.partLeft ys) ?_ ?_
                  · simp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdPartLeftPod16LexSpec,
                      CallSpec.fn3, envGetList, envGet, List.getD, List.getElem?_cons_succ,
                      List.getElem?_cons_zero, Option.getD_some, matchGprList, List.map,
                      CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
                    refine Entails.trans (by sep_perm :
                      (ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗
                        ptsTo first .full (pod16ListBytes ys) ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢
                      (ptsTo first .full (pod16ListBytes ys) ∗ reader.mem) ∗
                      (ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗ LexTemp16 ab ∗ F)) ?_
                    exact sepConj_mono_left _ (pure_sepConj_intro_left
                      ⟨hLastY, by omega, hValidY⟩ (Entails.refl _))
                  · intro plRets
                    simp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdPartLeftPod16LexSpec,
                      CallSpec.fn3, envGetList]
                    rcases plRets with _ | ⟨rPlv, plRets1⟩
                    · exact pure_sepConj_elim_left (fun h : False => h.elim)
                    cases rPlv with
                    | bool _ | v128 _ => exact pure_sepConj_elim_left (fun h : False => h.elim)
                    | int wPl rPl =>
                      cases wPl with
                      | w8 | w16 | w32 => exact pure_sepConj_elim_left (fun h : False => h.elim)
                      | w64 =>
                        cases plRets1; case cons _ _ => exact pure_sepConj_elim_left (fun h : False => h.elim)
                        simp only [matchGprList, List.map, CallSpec.a64, CallSpec.listGetD,
                          AbiVal.as64, List.reverse_cons, List.reverse_nil, List.nil_append,
                          List.cons_append, List.getD, List.getElem?_cons_zero,
                          List.getElem?_cons_succ, Option.getD_some]
                        refine sepExists_sepConj_elim_left fun ys1 => ?_
                        refine sepExists_sepConj_elim_left fun r => ?_
                        refine Entails.trans
                          (Q := ⌜1 ≤ r ∧ r ≤ ys1.length ∧
                            rPl = first + BitVec.ofNat 64 (16 * r) ∧ ys1.Perm ys ∧
                            (∀ (h0 : 0 < ys.length) (hr : r - 1 < ys1.length),
                              ys1[r - 1]'hr = ys[0]'h0 ∧ IsPartLeftResult reader.lexLt ys1 (ys[0]'h0) r)⌝ ∗
                            (ptsTo first .full (pod16ListBytes ys1) ∗ reader.mem ∗
                              ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗ LexTemp16 ab ∗ F))
                          (by sep_perm) ?_
                        refine pure_sepConj_elim_left fun ⟨hr1, hrLe, hrPl, hP1, hPL⟩ => ?_
                        have hPerm1 : ys1.Perm xs := hP1.trans hPermY
                        have hLen1 : ys1.length = xs.length := hPerm1.length_eq
                        have hValid1 : ∀ x ∈ ys1, reader.valid x := valid_of_perm_lex hValid hPerm1
                        have ⟨hPivEq, hPartL⟩ := hPL h0LtY (by omega)
                        let piv : Pod16 := ys[0]'h0LtY
                        have hPivValid : reader.valid piv := hValidY _ (List.getElem_mem h0LtY)
                        have hSplit := pod16Array_split3 first .full ys1 (r - 1) (by omega) (by omega)
                        have hRSub : r - 1 + 1 = r := by omega
                        rw [hRSub, hPivEq] at hSplit
                        have hSub16 : first + BitVec.ofNat 64 (16 * r) - 16#64 =
                            first + BitVec.ofNat 64 (16 * (r - 1)) := bv64_mul16_sub16_lex first hr1
                        -- B27 -> B2 on ys1.drop r with leftmost = false, sentVal = piv
                        prog_steps_block
                        rw [hrPl]
                        have hRightLast : last =
                            (first + BitVec.ofNat 64 (16 * r)) +
                              BitVec.ofNat 64 (16 * (ys1.drop r).length) := by
                          rw [List.length_drop, hLast, ← hLen1]
                          exact bv64_last_sub_drop_16 first hrLe
                        refine Entails.trans
                          (by rw [hSplit, hSub16]; sep_perm :
                            (ptsTo first .full (pod16ListBytes ys1) ∗ reader.mem ∗
                              ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗ LexTemp16 ab ∗ F) ⊢
                            ptsTo ((first + BitVec.ofNat 64 (16 * r)) - 16#64) .full (pod16Bytes piv) ∗
                              ptsTo (first + BitVec.ofNat 64 (16 * r)) .full (pod16ListBytes (ys1.drop r)) ∗
                              reader.mem ∗ LexTemp16 ab ∗
                              (ptsTo first .full (pod16ListBytes (ys1.take (r - 1))) ∗
                                ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗ F)) ?_
                        refine ih (ys1.drop r) (first + BitVec.ofNat 64 (16 * r)) last
                          comp 0#64 false .full piv d'
                          (ptsTo first .full (pod16ListBytes (ys1.take (r - 1))) ∗
                            ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗ F)
                          (by rw [List.length_drop]; omega) (by omega) (by omega)
                          hRightLast rfl
                          (fun x hx => hValid1 x (List.mem_of_mem_drop hx))
                          (fun _ => ⟨hPivValid, partLeft_right_sentinel_lex reader hPartL⟩)
                          ?_ ?_
                        · intro rightS hPRS hSRS
                          have ⟨hPermAll, hSortAll⟩ := partLeft_join_lex reader hPerm1 hSL
                            (hSentGePiv h0LtY) hPartL hPRS hSRS
                          have hTakeEq : ys1.take r = ys1.take (r - 1) ++ [piv] := by
                            have h1 : ys1.take r = ys1.take ((r - 1) + 1) := by rw [hRSub]
                            rw [h1, List.take_add_one, List.getElem?_eq_getElem (by omega),
                              Option.toList_some, hPivEq]
                          have hJoin := pod16Array_join3 first .full (ys1.take (r - 1)) piv rightS
                            (by
                              rw [List.length_take, Nat.min_eq_left (by omega),
                                hPRS.length_eq, List.length_drop]
                              omega)
                          rw [List.length_take, Nat.min_eq_left (by omega), hRSub] at hJoin
                          have hListEq : ys1.take (r - 1) ++ piv :: rightS = ys1.take r ++ rightS := by
                            rw [hTakeEq, List.append_assoc, List.singleton_append]
                          rw [hListEq] at hJoin
                          refine Entails.trans
                            (by rw [← hJoin, hSub16]; simp only [hLmFalse, Bool.false_eq_true, ↓reduceIte]; sep_perm)
                            (hPost (ys1.take r ++ rightS) hPermAll hSortAll)
                        · intro rightS hPRS hSRS
                          have ⟨hPermAll, hSortAll⟩ := partLeft_join_lex reader hPerm1 hSL
                            (hSentGePiv h0LtY) hPartL hPRS hSRS
                          have hTakeEq : ys1.take r = ys1.take (r - 1) ++ [piv] := by
                            have h1 : ys1.take r = ys1.take ((r - 1) + 1) := by rw [hRSub]
                            rw [h1, List.take_add_one, List.getElem?_eq_getElem (by omega),
                              Option.toList_some, hPivEq]
                          have hJoin := pod16Array_join3 first .full (ys1.take (r - 1)) piv rightS
                            (by
                              rw [List.length_take, Nat.min_eq_left (by omega),
                                hPRS.length_eq, List.length_drop]
                              omega)
                          rw [List.length_take, Nat.min_eq_left (by omega), hRSub] at hJoin
                          have hListEq : ys1.take (r - 1) ++ piv :: rightS = ys1.take r ++ rightS := by
                            rw [hTakeEq, List.append_assoc, List.singleton_append]
                          rw [hListEq] at hJoin
                          refine Entails.trans
                            (by rw [← hJoin, hSub16]; simp only [hLmFalse, Bool.false_eq_true, ↓reduceIte]; sep_perm)
                            (hTail (ys1.take r ++ rightS) hPermAll hSortAll)
    · -- xs.length < 3: B3 -> (xs.length < 2 -> B74 | xs.length == 2 -> B4 -> B5 -> B32)
      refine entails_ite_false (by rw [hSubLen, bv64_len_sgt2 hLt48]; simp [hGe3]) ?_
      prog_enter; prog_steps_block
      by_cases hGe2 : 2 ≤ xs.length
      · refine entails_ite_true (by rw [hSubLen, bv64_len_uge2 hLt48]; simp [hGe2]) ?_
        have hEq2 : xs.length = 2 := by omega
        prog_enter; prog_steps_block
        refine entails_ite_false (by rw [bne, hSubLen, bv64_len_eq (by omega) (by omega)]; simp [hEq2]) ?_
        prog_enter; prog_term; prog_term
        refine Entails.trans (by sep_perm :
          (sentP ∗ ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ LexTemp16 ab ∗ F) ⊢
          (ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗ LexTemp16 ab ∗ (sentP ∗ F))) ?_
        exact wpLexIntro_B32_sort2 hEq2 hLast hValid fun ys hP hS =>
          Entails.trans (by sep_perm) (hPost ys hP hS)
      · refine entails_ite_false (by rw [hSubLen, bv64_len_uge2 hLt48]; simp [hGe2]) ?_
        have hSortShort : SortedBy reader.lexLt xs := by
          cases xs with
          | nil => simp [SortedBy]
          | cons a tl =>
            cases tl with
            | nil => simp [SortedBy]
            | cons _ _ => simp at hGe2
        exact wpLexIntro_B74_ret (hPost xs (List.Perm.refl xs) hSortShort)

/-- Whole-function L2 WP for `std::__1::__introsort` (`introsortLexFnL2'`). -/
private theorem wpFn_stdIntrosortPod16Lex
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64}
    {reader : SliceBytesReader} {xs : List Pod16}
    {depth : Nat} {leftmost : Bool} {dqSent : Dfrac} {sentVal : Pod16}
    (hBase : IntrosortLexBaseExt ext ab reader)
    (hDeep : 1 ≤ depth → IntrosortLexDeepExt ext (depth - 1) reader)
    (args : List Val) :
    ((V4CallSpec.ofCallSpecExact 0 5 0
        (stdIntrosortPod16LexSpec reader xs depth leftmost dqSent sentVal)).pre args ∗
      allocaRes introsortLexFnL2'.allocas ab) ⊢
    wpFnTerm arm64V4Arch .erased ext { tlsBase := 0#64 } introsortLexFnL2' ab
      (fun rets => |==> (allocaRes introsortLexFnL2'.allocas ab ∗
        (V4CallSpec.ofCallSpecExact 0 5 0
          (stdIntrosortPod16LexSpec reader xs depth leftmost dqSent sentVal)).post args rets))
      (fun rets => |==>
        (V4CallSpec.ofCallSpecExact 0 5 0
          (stdIntrosortPod16LexSpec reader xs depth leftmost dqSent sentVal)).post args rets)
      (fun o _ => onExit o) args := by
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdIntrosortPod16LexSpec, CallSpec.fn5_void]
  rcases args with _ | ⟨v0, args1⟩
  · dsimp only [matchGprList]; exact pure_sepConj_elim_left (fun h : False => h.elim)
  cases v0 with
  | bool _ | v128 _ => dsimp only [matchGprList]; exact pure_sepConj_elim_left (fun h : False => h.elim)
  | int w0 first =>
    cases w0 with
    | w8 | w16 | w32 => dsimp only [matchGprList]; exact pure_sepConj_elim_left (fun h : False => h.elim)
    | w64 =>
      rcases args1 with _ | ⟨v1, args2⟩
      · dsimp only [matchGprList]; exact pure_sepConj_elim_left (fun h : False => h.elim)
      cases v1 with
      | bool _ | v128 _ => dsimp only [matchGprList]; exact pure_sepConj_elim_left (fun h : False => h.elim)
      | int w1 last =>
        cases w1 with
        | w8 | w16 | w32 => dsimp only [matchGprList]; exact pure_sepConj_elim_left (fun h : False => h.elim)
        | w64 =>
          rcases args2 with _ | ⟨v2, args3⟩
          · dsimp only [matchGprList]; exact pure_sepConj_elim_left (fun h : False => h.elim)
          cases v2 with
          | bool _ | v128 _ => dsimp only [matchGprList]; exact pure_sepConj_elim_left (fun h : False => h.elim)
          | int w2 comp =>
            cases w2 with
            | w8 | w16 | w32 => dsimp only [matchGprList]; exact pure_sepConj_elim_left (fun h : False => h.elim)
            | w64 =>
              rcases args3 with _ | ⟨v3, args4⟩
              · dsimp only [matchGprList]; exact pure_sepConj_elim_left (fun h : False => h.elim)
              cases v3 with
              | bool _ | v128 _ => dsimp only [matchGprList]; exact pure_sepConj_elim_left (fun h : False => h.elim)
              | int w3 depthArg =>
                cases w3 with
                | w8 | w16 | w32 => dsimp only [matchGprList]; exact pure_sepConj_elim_left (fun h : False => h.elim)
                | w64 =>
                  rcases args4 with _ | ⟨v4, args5⟩
                  · dsimp only [matchGprList]; exact pure_sepConj_elim_left (fun h : False => h.elim)
                  cases v4 with
                  | bool _ | v128 _ => dsimp only [matchGprList]; exact pure_sepConj_elim_left (fun h : False => h.elim)
                  | int w4 lmArg =>
                    cases w4 with
                    | w8 | w16 | w32 => dsimp only [matchGprList]; exact pure_sepConj_elim_left (fun h : False => h.elim)
                    | w64 =>
                      cases args5; case cons _ _ => dsimp only [matchGprList]; exact pure_sepConj_elim_left (fun h : False => h.elim)
                      dsimp only [matchGprList, List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
                      refine Entails.trans (by sep_perm :
                        ((⌜last = first + BitVec.ofNat 64 (16 * xs.length) ∧
                            depthArg = BitVec.ofNat 64 depth ∧ depth < 2 ^ 64 ∧
                            lmArg.getLsbD 0 = leftmost ∧ (∀ x ∈ xs, reader.valid x) ∧
                            (leftmost = false → reader.valid sentVal ∧ ∀ x ∈ xs, reader.lexLt x sentVal = false)⌝ ∗
                          (if leftmost then emp else ptsTo (first - 16#64) dqSent (pod16Bytes sentVal)) ∗
                          ptsTo first .full (pod16ListBytes xs) ∗ reader.mem) ∗
                          allocaRes introsortLexFnL2'.allocas ab) ⊢
                        ⌜last = first + BitVec.ofNat 64 (16 * xs.length) ∧
                          depthArg = BitVec.ofNat 64 depth ∧ depth < 2 ^ 64 ∧
                          lmArg.getLsbD 0 = leftmost ∧ (∀ x ∈ xs, reader.valid x) ∧
                          (leftmost = false → reader.valid sentVal ∧ ∀ x ∈ xs, reader.lexLt x sentVal = false)⌝ ∗
                        ((if leftmost then emp else ptsTo (first - 16#64) dqSent (pod16Bytes sentVal)) ∗
                          ptsTo first .full (pod16ListBytes xs) ∗ reader.mem ∗
                          allocaRes introsortLexFnL2'.allocas ab ∗ emp)) ?_
                      refine pure_sepConj_elim_left fun ⟨hLast, hDepthArg, hDepth64, hLm, hValid, hSent⟩ => ?_
                      subst hDepthArg
                      refine Entails.trans
                        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                          (sepConj_mono_left emp (allocaRes_lexIntro_to_temp16 ab))))) ?_
                      -- B0 -> B1 -> B2
                      change _ ⊢ wpLexIntroBlk ext onExit ab _ _ 0 _
                      prog_enter; prog_steps_block
                      prog_enter; prog_steps_block
                      have hLmZ : (BitVec.zeroExtend 64 (BitVec.truncate 32 lmArg)).getLsbD 0 = leftmost := by
                        rw [bv64_zext_trunc32_getLsbD0, hLm]
                      refine wpLexIntro_B2_loop hBase hDeep xs.length
                        xs first last comp (BitVec.zeroExtend 64 (BitVec.truncate 32 lmArg))
                        leftmost dqSent sentVal depth emp
                        (Nat.le_refl _) (Nat.le_refl _) hDepth64 hLast hLmZ hValid hSent ?_ ?_
                      · intro ys hP hS
                        dsimp only [matchGprList]
                        refine Entails.trans
                          (Q := (|==> allocaRes introsortLexFnL2'.allocas ab) ∗
                            (∃ₛ xs' : List Pod16, ⌜xs'.Perm xs ∧ SortedBy reader.lexLt xs'⌝ ∗
                              (if leftmost then emp else ptsTo (first - 16#64) dqSent (pod16Bytes sentVal)) ∗
                              ptsTo first .full (pod16ListBytes xs') ∗ reader.mem)) ?_
                          (bupd_frame_r _ _)
                        refine Entails.trans (Q := LexTemp16 ab ∗
                            ((if leftmost then emp else ptsTo (first - 16#64) dqSent (pod16Bytes sentVal)) ∗
                              ptsTo first .full (pod16ListBytes ys) ∗ reader.mem))
                          (by sep_perm) ?_
                        refine sepConj_mono (allocaRes_of_lexTemp16 ab) ?_
                        refine Entails.trans ?_ (sepExists_intro _ ys)
                        exact pure_sepConj_intro_left ⟨hP, hS⟩ (by sep_perm)
                      · intro ys hP hS
                        dsimp only [matchGprList]
                        refine Entails.trans ?_ (bupd_intro _)
                        refine Entails.trans ?_ (sepExists_intro _ ys)
                        exact pure_sepConj_intro_left ⟨hP, hS⟩ (by sep_perm)

/-! ## 3. Cert 1/2 Tail-Alloca Bridge & Depth-Indexed `FnSpecAt` Induction -/

private theorem introsortLex_canon_id :
    stdIntrosortPod16LexCanonAtom.id = canonStdIntrosortPod16LexId := rfl

private theorem introsortLex_l2_allocas_eq :
    introsortLexFnL2'.allocas = introsortLexFnL1'.allocas := by decide

private theorem introsortLex_ccTable_lookup_0 :
    stdIntrosortPod16Lex_ccTable.lookup 0 = some (aapcs64CallConv 5 0 0 0 false) := by decide
private theorem introsortLex_ccTable_lookup_1 :
    stdIntrosortPod16Lex_ccTable.lookup 1 = some (aapcs64CallConv 4 0 0 0 false) := by decide
private theorem introsortLex_ccTable_lookup_2 :
    stdIntrosortPod16Lex_ccTable.lookup 2 = some (aapcs64CallConv 3 2 0 0 false) := by decide
private theorem introsortLex_ccTable_lookup_3 :
    stdIntrosortPod16Lex_ccTable.lookup 3 = some (aapcs64CallConv 3 1 0 0 false) := by decide
private theorem introsortLex_ccTable_lookup_4 :
    stdIntrosortPod16Lex_ccTable.lookup 4 = some (aapcs64CallConv 5 0 0 0 false) := by decide
private theorem introsortLex_ccTable_lookup_5 :
    stdIntrosortPod16Lex_ccTable.lookup 5 = some (aapcs64CallConv 6 0 0 0 false) := by decide

private theorem introsortLex_hints_frameSize :
    introsortLexHints'.frameSize = 112 := rfl

private theorem introsortLexHints'_callees_eq :
    introsortLexHints'.callees = [
      { sym := 0, target := .sym "__libcxx_pod16_lex_sort3" true, ccId := 1, stackNeed := 0 },
      { sym := 1, target := .sym "__libcxx_pod16_lex_part_right" true, ccId := 2, stackNeed := 0 },
      { sym := 2, target := .sym "__libcxx_pod16_lex_ins_sort_inc" true, ccId := 3, stackNeed := 0 },
      { sym := 3, target := .sym "__libcxx_pod16_lex_introsort" true, ccId := 4, stackNeed := 0 },
      { sym := 4, target := .sym "__libcxx_pod16_lex_part_left" true, ccId := 3, stackNeed := 0 },
      { sym := 7, target := .sym "__libcxx_pod16_lex_sift_down" true, ccId := 1, stackNeed := 0 },
      { sym := 8, target := .sym "__libcxx_pod16_lex_pop_heap" true, ccId := 1, stackNeed := 0 }
    ] := by decide

private theorem introsortLexHints'_tailAllocCallees_eq :
    introsortLexHints'.tailAllocCallees = [
      { sym := 5, target := .sym "__libcxx_pod16_lex_sort5" true, ccId := 5, stackNeed := 0 },
      { sym := 6, target := .sym "__libcxx_pod16_lex_sort4" true, ccId := 4, stackNeed := 0 },
      { sym := 9, target := .sym "__libcxx_pod16_lex_sort3" true, ccId := 1, stackNeed := 0 }
    ] := by decide

private theorem fnSpecAt_ofCallSpecExact_mono_lex {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {ccId nArgs nRets sn csSn : Nat}
    {cc : CallConv Arm64Loc} {sig : CallSig} {cs : CallSpec}
    (hcc : cc = aapcs64CallConv nArgs nRets 0 0 false)
    (hSig : callConvToCallSig? cc sn .sysv = some sig)
    (hCsSig : cs.sig = CallSig.c nArgs nRets csSn .sysv)
    (hle : csSn ≤ sn)
    (h : ctx ⊢ FnSpecAt onExit pc cs)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    ctx ⊢ FnSpecAt onExit pc (V4CallSpec.toCallSpec sig (V4CallSpec.ofCallSpecExact ccId nArgs nRets cs)) := by
  subst hcc
  have hEq : sig = CallSig.c nArgs nRets sn .sysv :=
    Option.some.inj (hSig.symm.trans (callConvToCallSig?_aapcs64C nArgs nRets sn .sysv hA hR))
  subst hEq
  exact fnSpecAt_ofCallSpecExact hCsSig hle h hA hR

/-- Build the `ab`-dependent `Arm64EnvCtx` for `Pod16Lex` `__introsort` at recursion depth `depth`:
    at `depth = 0` only base callees (`sort3Tail`, `sort4`, `sort5`, `siftDown`, `popHeap`) are
    inhabited; at `depth = d' + 1` all callees including non-tail `sort3`, `partRight`, `insSortInc`,
    `partLeft`, and recursive `__introsort` (`d'' ≤ d'`) are inhabited. -/
private def mkLexIntroEnvCtx
    (symAddr : SymId → BitVec 64)
    (reader : SliceBytesReader) (depth : Nat)
    (ab : AllocaId → BitVec 64) : Arm64EnvCtx :=
  { symAddr := symAddr
    callConvs := stdIntrosortPod16Lex_ccTable
    calls := fun sym cc spec =>
      (sym = 9 ∧ cc = 1 ∧ ∃ a0 a1 a2,
        spec = V4CallSpec.withTailAlloca introsortLexFnL2'.allocas ab
          (V4CallSpec.ofCallSpecExact 1 4 0 (stdSort3Pod16LexSpec reader a0 a1 a2))) ∨
      (sym = 6 ∧ cc = 4 ∧ ∃ a0 a1 a2 a3,
        spec = V4CallSpec.withTailAlloca introsortLexFnL2'.allocas ab
          (V4CallSpec.ofCallSpecExact 4 5 0 (stdSort4Pod16LexSpec reader a0 a1 a2 a3))) ∨
      (sym = 5 ∧ cc = 5 ∧ ∃ a0 a1 a2 a3 a4,
        spec = V4CallSpec.withTailAlloca introsortLexFnL2'.allocas ab
          (V4CallSpec.ofCallSpecExact 5 6 0 (stdSort5Pod16LexSpec reader a0 a1 a2 a3 a4))) ∨
      (sym = 7 ∧ cc = 1 ∧ ∃ ys startIdx,
        spec = V4CallSpec.ofCallSpecExact 1 4 0 (stdSiftDownPod16LexSpec reader ys startIdx)) ∨
      (sym = 8 ∧ cc = 1 ∧ ∃ ys,
        spec = V4CallSpec.ofCallSpecExact 1 4 0 (stdPopHeapPod16LexSpec reader ys)) ∨
      (1 ≤ depth ∧ (
        (sym = 0 ∧ cc = 1 ∧ ∃ a0 a1 a2,
          spec = V4CallSpec.ofCallSpecExact 1 4 0 (stdSort3Pod16LexSpec reader a0 a1 a2)) ∨
        (sym = 1 ∧ cc = 2 ∧ ∃ ys,
          spec = V4CallSpec.ofCallSpecExact 2 3 2 (stdPartRightPod16LexSpec reader ys)) ∨
        (sym = 2 ∧ cc = 3 ∧ ∃ ys,
          spec = V4CallSpec.ofCallSpecExact 3 3 1 (stdInsSortIncPod16LexSpec reader ys)) ∨
        (sym = 3 ∧ cc = 4 ∧ ∃ ys d' lm' dqS' sV', d' ≤ depth - 1 ∧
          spec = V4CallSpec.ofCallSpecExact 4 5 0
            (stdIntrosortPod16LexSpec reader ys d' lm' dqS' sV')) ∨
        (sym = 4 ∧ cc = 3 ∧ ∃ ys,
          spec = V4CallSpec.ofCallSpecExact 3 3 1 (stdPartLeftPod16LexSpec reader ys))))
    callsInd := fun _ _ _ => False }

private theorem mkLexIntroEnvCtx_base
    (symAddr : SymId → BitVec 64) (reader : SliceBytesReader) (depth : Nat)
    (ab : AllocaId → BitVec 64) :
    IntrosortLexBaseExt (mkLexIntroEnvCtx symAddr reader depth ab) ab reader := by
  refine ⟨
    fun a0 a1 a2 => Or.inl ⟨rfl, rfl, a0, a1, a2, rfl⟩,
    fun a0 a1 a2 a3 => Or.inr (Or.inl ⟨rfl, rfl, a0, a1, a2, a3, rfl⟩),
    fun a0 a1 a2 a3 a4 => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, a0, a1, a2, a3, a4, rfl⟩)),
    fun ys s => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ys, s, rfl⟩))),
    fun ys => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ys, rfl⟩))))⟩

private theorem mkLexIntroEnvCtx_deep
    (symAddr : SymId → BitVec 64) (reader : SliceBytesReader) (depth : Nat)
    (ab : AllocaId → BitVec 64) (hd : 1 ≤ depth) :
    IntrosortLexDeepExt (mkLexIntroEnvCtx symAddr reader depth ab) (depth - 1) reader := by
  refine ⟨
    fun a0 a1 a2 => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hd, Or.inl ⟨rfl, rfl, a0, a1, a2, rfl⟩⟩)))),
    fun ys => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hd, Or.inr (Or.inl ⟨rfl, rfl, ys, rfl⟩)⟩)))),
    fun ys => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hd, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ys, rfl⟩))⟩)))),
    fun ys => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hd, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ys, rfl⟩)))⟩)))),
    fun ys d' lm' dqS' sV' hd' =>
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hd, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ys, d', lm', dqS', sV', hd', rfl⟩)))⟩))))⟩

/-- Core placement-generic `FnSpecAt` proof for `Pod16Lex` `std::__1::__introsort` by strong
    induction on `depth`. -/
private theorem libcxx_std_introsort_pod16_lex_fnSpecAt_core
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (reader : SliceBytesReader)
    (introsortSym sort3Sym sort4Sym sort5Sym partLeftSym partRightSym insSortIncSym
      siftDownSym popHeapSym : String)
    {real : CodeAtom}
    (hBytes : real.bytes = stdIntrosortPod16LexCanonAtom.bytes)
    (hRels : real.relocs = stdIntrosortPod16LexCanonAtom.relocs.map
      (remapReloc0 (sortIdMap1 canonStdIntrosortPod16LexId real.id)
        (pod16LexSymMap introsortSym sort3Sym sort4Sym sort5Sym partLeftSym partRightSym
          insSortIncSym siftDownSym popHeapSym)))
    (hAlign : Nat.max real.align 4 % 4 = 0)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hSelfAddr : pl.symAddr introsortSym = pl.atomAddr real.id)
    (hWeakIntro : pl.isUndefWeakTarget (.sym introsortSym true) = false)
    (hWeakSort3 : pl.isUndefWeakTarget (.sym sort3Sym true) = false)
    (hWeakSort4 : pl.isUndefWeakTarget (.sym sort4Sym true) = false)
    (hWeakSort5 : pl.isUndefWeakTarget (.sym sort5Sym true) = false)
    (hWeakPartLeft : pl.isUndefWeakTarget (.sym partLeftSym true) = false)
    (hWeakPartRight : pl.isUndefWeakTarget (.sym partRightSym true) = false)
    (hWeakInsSortInc : pl.isUndefWeakTarget (.sym insSortIncSym true) = false)
    (hWeakSiftDown : pl.isUndefWeakTarget (.sym siftDownSym true) = false)
    (hWeakPopHeap : pl.isUndefWeakTarget (.sym popHeapSym true) = false)
    (hSort3 : ∀ a0 a1 a2,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort3Sym) (stdSort3Pod16LexSpec reader a0 a1 a2))
    (hSort4 : ∀ a0 a1 a2 a3,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort4Sym) (stdSort4Pod16LexSpec reader a0 a1 a2 a3))
    (hSort5 : ∀ a0 a1 a2 a3 a4,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort5Sym) (stdSort5Pod16LexSpec reader a0 a1 a2 a3 a4))
    (hPartLeft : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr partLeftSym) (stdPartLeftPod16LexSpec reader ys))
    (hPartRight : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr partRightSym) (stdPartRightPod16LexSpec reader ys))
    (hInsSortInc : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr insSortIncSym) (stdInsSortIncPod16LexSpec reader ys))
    (hSiftDown : ∀ ys startIdx,
      ctx ⊢ FnSpecAt onExit (pl.symAddr siftDownSym) (stdSiftDownPod16LexSpec reader ys startIdx))
    (hPopHeap : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr popHeapSym) (stdPopHeapPod16LexSpec reader ys))
    (maxD : Nat) :
    ∀ (depth : Nat) (xs : List Pod16) (leftmost : Bool) (dqSent : Dfrac) (sentVal : Pod16),
      depth ≤ maxD →
      ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
        (stdIntrosortPod16LexSpec reader xs depth leftmost dqSent sentVal) := by
  let idMap := sortIdMap1 canonStdIntrosortPod16LexId real.id
  let symMap := pod16LexSymMap introsortSym sort3Sym sort4Sym sort5Sym partLeftSym partRightSym
    insSortIncSym siftDownSym popHeapSym
  let pl' := pullPlacement0 pl idMap symMap
  have hCode' : ctx ⊢ CodeAtomLoaded stdIntrosortPod16LexCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_retag0_match
      (by rw [introsortLex_canon_id]; simp [idMap, sortIdMap1]) rfl hAlign hBytes hRels (by decide))
  have hVen' : ctx ⊢ AtomVeneersLoaded stdIntrosortPod16LexCanonAtom pl' :=
    Entails.trans hVen (atomVeneersLoaded_of_retag0
      (by rw [introsortLex_canon_id]; simp [idMap, sortIdMap1]) hRels)
  have hAtomAddr : pl'.atomAddr stdIntrosortPod16LexCanonAtom.id = pl.atomAddr real.id := by
    simp [pl', pullPlacement0, introsortLex_canon_id, idMap, sortIdMap1]
  have hResolve : ∀ s : String,
      pl'.resolveTarget (.sym s true) 0 = pl.symAddr (symMap s) := by
    intro s; simp [pl', pullPlacement0, LinkPlacement.resolveTarget]
  have hWeakMap : ∀ s : String,
      pl'.isUndefWeakTarget (.sym s true) = pl.isUndefWeakTarget (.sym (symMap s) true) := by
    intro s; simp [pl', pullPlacement0, LinkPlacement.isUndefWeakTarget]
  have hMapIntro : symMap "__libcxx_pod16_lex_introsort" = introsortSym := rfl
  have hMapSort3 : symMap "__libcxx_pod16_lex_sort3" = sort3Sym := rfl
  have hMapSort4 : symMap "__libcxx_pod16_lex_sort4" = sort4Sym := rfl
  have hMapSort5 : symMap "__libcxx_pod16_lex_sort5" = sort5Sym := rfl
  have hMapPartLeft : symMap "__libcxx_pod16_lex_part_left" = partLeftSym := rfl
  have hMapPartRight : symMap "__libcxx_pod16_lex_part_right" = partRightSym := rfl
  have hMapInsSortInc : symMap "__libcxx_pod16_lex_ins_sort_inc" = insSortIncSym := rfl
  have hMapSiftDown : symMap "__libcxx_pod16_lex_sift_down" = siftDownSym := rfl
  have hMapPopHeap : symMap "__libcxx_pod16_lex_pop_heap" = popHeapSym := rfl
  have hSymAddrFn : SymId → BitVec 64 := fun _ => pl.atomAddr real.id
  have hPersL : arm64V4Arch.logic.Persistent ctx := ⟨SepPersistent.persistent⟩
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx hPersL introsortLexFnL2' introsortLexFnL1' :=
    L2.raiseFn_refines_term arm64V4Arch .erased ctx hPersL
      introsortLexFnL1' L2.L2Hints.default
      (fun _ _ h => by cases h) (fun _ _ h => by simp [L2.L2Hints.default, L2.rawTableLookup] at h)
  -- Shared tail-alloc stack function and tail-call discharge (identical for depth = 0 and depth = d' + 1)
  let tailAllocStack : Arm64AtomCalleeDesc → Nat := fun d =>
    if d.sym == 5 then 304
    else if d.sym == 6 then 176
    else if d.sym == 9 then 80
    else 0
  have hTailDischarge : ∀ (depth : Nat) (ab : AllocaId → BitVec 64)
      (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
      (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ introsortLexHints'.tailAllocCallees →
      stdIntrosortPod16Lex_ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (tailAllocStack desc) desc.flavor = some sig →
      (mkLexIntroEnvCtx hSymAddrFn reader depth ab).calls desc.sym desc.ccId spec →
      pl'.isUndefWeakTarget desc.target = false ∧
      ∃ calleeSpec : V4CallSpec SepProp,
        (∀ args, spec.pre args ⊢ |==> (allocaRes introsortLexFnL1'.allocas ab ∗ calleeSpec.pre args)) ∧
        (∀ args rets, calleeSpec.post args rets ⊢ spec.post args rets) ∧
        (ctx ⊢ FnSpecAt onExit (pl'.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig calleeSpec)) := by
    intro depth ab desc calleeCc sig spec hMem hLk hSig hCall
    rw [introsortLexHints'_tailAllocCallees_eq] at hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl
    · -- sym 5: sort5
      rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, a0, a1, a2, a3, a4, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hC⟩
      all_goals try simp at h
      · rw [introsortLex_ccTable_lookup_5] at hLk; cases hLk
        refine ⟨by rw [hWeakMap, hMapSort5]; exact hWeakSort5,
          V4CallSpec.ofCallSpecExact 5 6 0 (stdSort5Pod16LexSpec reader a0 a1 a2 a3 a4),
          fun args => by rw [← introsortLex_l2_allocas_eq]; exact bupd_frame_r _ _,
          fun _ _ => Entails.refl _, ?_⟩
        rw [hResolve, hMapSort5]
        exact fnSpecAt_ofCallSpecExact_mono_lex rfl hSig rfl (by simp [tailAllocStack])
          (hSort5 a0 a1 a2 a3 a4)
      · rcases hC with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
    · -- sym 6: sort4
      rcases hCall with ⟨h, _⟩ | ⟨_, _, a0, a1, a2, a3, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hC⟩
      all_goals try simp at h
      · rw [introsortLex_ccTable_lookup_4] at hLk; cases hLk
        refine ⟨by rw [hWeakMap, hMapSort4]; exact hWeakSort4,
          V4CallSpec.ofCallSpecExact 4 5 0 (stdSort4Pod16LexSpec reader a0 a1 a2 a3),
          fun args => by rw [← introsortLex_l2_allocas_eq]; exact bupd_frame_r _ _,
          fun _ _ => Entails.refl _, ?_⟩
        rw [hResolve, hMapSort4]
        exact fnSpecAt_ofCallSpecExact_mono_lex rfl hSig rfl (by simp [tailAllocStack])
          (hSort4 a0 a1 a2 a3)
      · rcases hC with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
    · -- sym 9: sort3Tail
      rcases hCall with ⟨_, _, a0, a1, a2, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hC⟩
      all_goals try simp at h
      · rw [introsortLex_ccTable_lookup_1] at hLk; cases hLk
        refine ⟨by rw [hWeakMap, hMapSort3]; exact hWeakSort3,
          V4CallSpec.ofCallSpecExact 1 4 0 (stdSort3Pod16LexSpec reader a0 a1 a2),
          fun args => by rw [← introsortLex_l2_allocas_eq]; exact bupd_frame_r _ _,
          fun _ _ => Entails.refl _, ?_⟩
        rw [hResolve, hMapSort3]
        exact fnSpecAt_ofCallSpecExact_mono_lex rfl hSig rfl (by simp [tailAllocStack])
          (hSort3 a0 a1 a2)
      · rcases hC with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
  induction maxD with
  | zero =>
    intro depth xs leftmost dqSent sentVal hdLe
    have hd0 : depth = 0 := by omega
    subst hd0
    let maxCS : Nat := 256
    let envCtx := mkLexIntroEnvCtx hSymAddrFn reader 0
    let calleeStack : Arm64AtomCalleeDesc → Nat := fun d =>
      if d.sym == 7 then 0
      else if d.sym == 8 then 16
      else 0
    have hLowerL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_tailAlloc onExit
      stdIntrosortPod16LexCanonAtom pl' ctx stdIntrosortPod16Lex_ccTable
      (aapcs64CallConv 5 0 0 0 false) introsortLexHints' introsortLexFnL1'
      envCtx maxCS calleeStack tailAllocStack
      (hcc := introsortLex_ccTable_lookup_0)
      (hPres := fun _ h => h)
      (hNoTls := introsortLex_l1_noTls)
      (hCode := hCode') (hVen := hVen') (hChk := introsortLex_atom_ok')
      (hStackLe := by
        intro d hd
        rw [introsortLexHints'_callees_eq] at hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [calleeStack, maxCS])
      (hTailAllocStackLe := by
        intro d hd
        rw [introsortLexHints'_tailAllocCallees_eq] at hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;>
          simp [tailAllocStack, maxCS, introsortLex_hints_frameSize])
      (hCalls := by
        intro ab desc calleeCc sig spec _ hMem hLk hSig hCall
        rw [introsortLexHints'_callees_eq] at hMem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
        · rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
        · rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
        · rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
        · rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
        · -- sym 7: siftDown
          rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, ys, startIdx, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
          all_goals try simp at h
          rw [introsortLex_ccTable_lookup_1] at hLk; cases hLk
          refine ⟨by rw [hWeakMap, hMapSiftDown]; exact hWeakSiftDown, ?_⟩
          rw [hResolve, hMapSiftDown]
          exact fnSpecAt_ofCallSpecExact_mono_lex rfl hSig rfl (by simp [calleeStack])
            (hSiftDown ys startIdx)
        · -- sym 8: popHeap
          rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, ys, rfl⟩ | ⟨h, _⟩
          all_goals try simp at h
          rw [introsortLex_ccTable_lookup_1] at hLk; cases hLk
          refine ⟨by rw [hWeakMap, hMapPopHeap]; exact hWeakPopHeap, ?_⟩
          rw [hResolve, hMapPopHeap]
          exact fnSpecAt_ofCallSpecExact_mono_lex rfl hSig rfl (by simp [calleeStack])
            (hPopHeap ys))
      (hTailAllocCalls := fun ab desc calleeCc sig spec _ hMem hLk hSig hCall =>
        hTailDischarge 0 ab desc calleeCc sig spec hMem hLk hSig hCall)
    have hLowerL2 := Arm64AbiLowerSoundTermNoTpidrWithTailAlloca.of_refines
      introsortLex_l2_allocas_eq (Entails.refl ctx) hRef hLowerL1
    rw [hAtomAddr, introsortLex_hints_frameSize] at hLowerL2
    have hAbi := abiCallOk_of_abiLowerSoundTermNoTpidrWithTailAlloca
      (spec := V4CallSpec.ofCallSpecExact 0 5 0
        (stdIntrosortPod16LexSpec reader xs 0 leftmost dqSent sentVal))
      hLowerL2
      (fun args ab _ => wpFn_stdIntrosortPod16Lex
        (mkLexIntroEnvCtx_base hSymAddrFn reader 0 ab)
        (fun h => by omega) args)
    exact fnSpecAt_of_abiCallOk_ofCallSpecExact (ccId := 0) (nArgs := 5) (nRets := 0)
      (sn := pod16LexIntrosortStack 0) rfl (by simp [pod16LexIntrosortStack, maxCS]) hAbi
  | succ d' ih =>
    intro depth xs leftmost dqSent sentVal hdLe
    by_cases hLePrev : depth ≤ d'
    · exact ih depth xs leftmost dqSent sentVal hLePrev
    · have hdEq : depth = d' + 1 := by omega
      subst hdEq
      let maxCS : Nat := 368 + 112 * d'
      let envCtx := mkLexIntroEnvCtx hSymAddrFn reader (d' + 1)
      let calleeStack : Arm64AtomCalleeDesc → Nat := fun d =>
        if d.sym == 0 then 80
        else if d.sym == 1 then 16
        else if d.sym == 2 then 368
        else if d.sym == 3 then pod16LexIntrosortStack d'
        else if d.sym == 4 then 16
        else if d.sym == 7 then 0
        else if d.sym == 8 then 16
        else 0
      have hLowerL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_tailAlloc onExit
        stdIntrosortPod16LexCanonAtom pl' ctx stdIntrosortPod16Lex_ccTable
        (aapcs64CallConv 5 0 0 0 false) introsortLexHints' introsortLexFnL1'
        envCtx maxCS calleeStack tailAllocStack
        (hcc := introsortLex_ccTable_lookup_0)
        (hPres := fun _ h => h)
        (hNoTls := introsortLex_l1_noTls)
        (hCode := hCode') (hVen := hVen') (hChk := introsortLex_atom_ok')
        (hStackLe := by
          intro d hd
          rw [introsortLexHints'_callees_eq] at hd
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [calleeStack, maxCS, pod16LexIntrosortStack] <;> omega)
        (hTailAllocStackLe := by
          intro d hd
          rw [introsortLexHints'_tailAllocCallees_eq] at hd
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl <;>
            simp [tailAllocStack, maxCS, introsortLex_hints_frameSize] <;> omega)
        (hCalls := by
          intro ab desc calleeCc sig spec _ hMem hLk hSig hCall
          rw [introsortLexHints'_callees_eq] at hMem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · -- sym 0: sort3
            rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hC⟩
            all_goals try simp at h
            rcases hC with ⟨_, _, a0, a1, a2, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
            all_goals try simp at h
            rw [introsortLex_ccTable_lookup_1] at hLk; cases hLk
            refine ⟨by rw [hWeakMap, hMapSort3]; exact hWeakSort3, ?_⟩
            rw [hResolve, hMapSort3]
            exact fnSpecAt_ofCallSpecExact_mono_lex rfl hSig rfl (by simp [calleeStack])
              (hSort3 a0 a1 a2)
          · -- sym 1: partRight
            rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hC⟩
            all_goals try simp at h
            rcases hC with ⟨h, _⟩ | ⟨_, _, ys, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
            all_goals try simp at h
            rw [introsortLex_ccTable_lookup_2] at hLk; cases hLk
            refine ⟨by rw [hWeakMap, hMapPartRight]; exact hWeakPartRight, ?_⟩
            rw [hResolve, hMapPartRight]
            exact fnSpecAt_ofCallSpecExact_mono_lex rfl hSig rfl (by simp [calleeStack])
              (hPartRight ys)
          · -- sym 2: insSortInc
            rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hC⟩
            all_goals try simp at h
            rcases hC with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, ys, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
            all_goals try simp at h
            rw [introsortLex_ccTable_lookup_3] at hLk; cases hLk
            refine ⟨by rw [hWeakMap, hMapInsSortInc]; exact hWeakInsSortInc, ?_⟩
            rw [hResolve, hMapInsSortInc]
            exact fnSpecAt_ofCallSpecExact_mono_lex rfl hSig rfl (by simp [calleeStack])
              (hInsSortInc ys)
          · -- sym 3: recursive introsort (d'' ≤ d')
            rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hC⟩
            all_goals try simp at h
            rcases hC with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, ys, d'', lm'', dqS'', sV'', hd'', rfl⟩ | ⟨h, _⟩
            all_goals try simp at h
            rw [introsortLex_ccTable_lookup_4] at hLk; cases hLk
            refine ⟨by rw [hWeakMap, hMapIntro]; exact hWeakIntro, ?_⟩
            rw [hResolve, hMapIntro, hSelfAddr]
            exact fnSpecAt_ofCallSpecExact_mono_lex rfl hSig rfl
              (by simp [calleeStack, pod16LexIntrosortStack]; omega)
              (ih d'' ys lm'' dqS'' sV'' (by omega))
          · -- sym 4: partLeft
            rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hC⟩
            all_goals try simp at h
            rcases hC with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, ys, rfl⟩
            all_goals try simp at h
            rw [introsortLex_ccTable_lookup_3] at hLk; cases hLk
            refine ⟨by rw [hWeakMap, hMapPartLeft]; exact hWeakPartLeft, ?_⟩
            rw [hResolve, hMapPartLeft]
            exact fnSpecAt_ofCallSpecExact_mono_lex rfl hSig rfl (by simp [calleeStack])
              (hPartLeft ys)
          · -- sym 7: siftDown
            rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, ys, startIdx, rfl⟩ | ⟨h, _⟩ | ⟨_, hC⟩
            all_goals try simp at h
            · rw [introsortLex_ccTable_lookup_1] at hLk; cases hLk
              refine ⟨by rw [hWeakMap, hMapSiftDown]; exact hWeakSiftDown, ?_⟩
              rw [hResolve, hMapSiftDown]
              exact fnSpecAt_ofCallSpecExact_mono_lex rfl hSig rfl (by simp [calleeStack])
                (hSiftDown ys startIdx)
            · rcases hC with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
          · -- sym 8: popHeap
            rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, ys, rfl⟩ | ⟨_, hC⟩
            all_goals try simp at h
            · rw [introsortLex_ccTable_lookup_1] at hLk; cases hLk
              refine ⟨by rw [hWeakMap, hMapPopHeap]; exact hWeakPopHeap, ?_⟩
              rw [hResolve, hMapPopHeap]
              exact fnSpecAt_ofCallSpecExact_mono_lex rfl hSig rfl (by simp [calleeStack])
                (hPopHeap ys)
            · rcases hC with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h)
        (hTailAllocCalls := fun ab desc calleeCc sig spec _ hMem hLk hSig hCall =>
          hTailDischarge (d' + 1) ab desc calleeCc sig spec hMem hLk hSig hCall)
      have hLowerL2 := Arm64AbiLowerSoundTermNoTpidrWithTailAlloca.of_refines
        introsortLex_l2_allocas_eq (Entails.refl ctx) hRef hLowerL1
      rw [hAtomAddr, introsortLex_hints_frameSize] at hLowerL2
      have hAbi := abiCallOk_of_abiLowerSoundTermNoTpidrWithTailAlloca
        (spec := V4CallSpec.ofCallSpecExact 0 5 0
          (stdIntrosortPod16LexSpec reader xs (d' + 1) leftmost dqSent sentVal))
        hLowerL2
        (fun args ab _ => wpFn_stdIntrosortPod16Lex
          (mkLexIntroEnvCtx_base hSymAddrFn reader (d' + 1) ab)
          (fun hd => mkLexIntroEnvCtx_deep hSymAddrFn reader (d' + 1) ab hd)
          args)
      exact fnSpecAt_of_abiCallOk_ofCallSpecExact (ccId := 0) (nArgs := 5) (nRets := 0)
        (sn := pod16LexIntrosortStack (d' + 1)) rfl
        (by simp [pod16LexIntrosortStack, maxCS]; omega) hAbi

/-! ## 4. Exported Matchers, `FnSpecAt`, & `AbiCallOk` Theorems -/

/-- Decidable (`by decide`) matcher for `std::__1::__introsort<..., __less<void, void>&, Slice16*, false>`
    parameterized by arbitrary downstream mangled symbol names for itself and its 8 callees. -/
@[expose] public def isStdIntrosortPod16LexAtomSym (atom : CodeAtom)
    (introsortSym : String := stdIntrosortPod16LexSym)
    (sort3Sym : String := stdSort3Pod16LexSym)
    (sort4Sym : String := stdSort4Pod16LexSym)
    (sort5Sym : String := stdSort5Pod16LexSym)
    (partLeftSym : String := stdPartLeftPod16LexSym)
    (partRightSym : String := stdPartRightPod16LexSym)
    (insSortIncSym : String := stdInsSortIncPod16LexSym)
    (siftDownSym : String := stdSiftDownPod16LexSym)
    (popHeapSym : String := stdPopHeapPod16LexSym) : Bool :=
  let idMap := sortIdMap1 canonStdIntrosortPod16LexId atom.id
  let symMap := pod16LexSymMap introsortSym sort3Sym sort4Sym sort5Sym partLeftSym partRightSym
    insSortIncSym siftDownSym popHeapSym
  atom.bytes == stdIntrosortPod16LexCanonAtom.bytes &&
  atom.relocs == stdIntrosortPod16LexCanonAtom.relocs.map (remapReloc0 idMap symMap) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Placement-generic `FnSpecAt` for `std::__1::__introsort<..., __less<void, void>&, Slice16*, false>`
    parameterized by arbitrary downstream symbol names for itself and its 8 callees. -/
public theorem libcxx_std_introsort_pod16_lex_fnSpecAt_sym
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (reader : SliceBytesReader)
    (xs : List Pod16) (depth : Nat) (leftmost : Bool) (dqSent : Dfrac) (sentVal : Pod16)
    (introsortSym : String := stdIntrosortPod16LexSym)
    (sort3Sym : String := stdSort3Pod16LexSym)
    (sort4Sym : String := stdSort4Pod16LexSym)
    (sort5Sym : String := stdSort5Pod16LexSym)
    (partLeftSym : String := stdPartLeftPod16LexSym)
    (partRightSym : String := stdPartRightPod16LexSym)
    (insSortIncSym : String := stdInsSortIncPod16LexSym)
    (siftDownSym : String := stdSiftDownPod16LexSym)
    (popHeapSym : String := stdPopHeapPod16LexSym)
    {real : CodeAtom}
    (hMatch : isStdIntrosortPod16LexAtomSym real introsortSym sort3Sym sort4Sym sort5Sym
      partLeftSym partRightSym insSortIncSym siftDownSym popHeapSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hSelfAddr : pl.symAddr introsortSym = pl.atomAddr real.id)
    (hWeakIntro : pl.isUndefWeakTarget (.sym introsortSym true) = false)
    (hWeakSort3 : pl.isUndefWeakTarget (.sym sort3Sym true) = false)
    (hWeakSort4 : pl.isUndefWeakTarget (.sym sort4Sym true) = false)
    (hWeakSort5 : pl.isUndefWeakTarget (.sym sort5Sym true) = false)
    (hWeakPartLeft : pl.isUndefWeakTarget (.sym partLeftSym true) = false)
    (hWeakPartRight : pl.isUndefWeakTarget (.sym partRightSym true) = false)
    (hWeakInsSortInc : pl.isUndefWeakTarget (.sym insSortIncSym true) = false)
    (hWeakSiftDown : pl.isUndefWeakTarget (.sym siftDownSym true) = false)
    (hWeakPopHeap : pl.isUndefWeakTarget (.sym popHeapSym true) = false)
    (hSort3 : ∀ a0 a1 a2,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort3Sym) (stdSort3Pod16LexSpec reader a0 a1 a2))
    (hSort4 : ∀ a0 a1 a2 a3,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort4Sym) (stdSort4Pod16LexSpec reader a0 a1 a2 a3))
    (hSort5 : ∀ a0 a1 a2 a3 a4,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort5Sym) (stdSort5Pod16LexSpec reader a0 a1 a2 a3 a4))
    (hPartLeft : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr partLeftSym) (stdPartLeftPod16LexSpec reader ys))
    (hPartRight : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr partRightSym) (stdPartRightPod16LexSpec reader ys))
    (hInsSortInc : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr insSortIncSym) (stdInsSortIncPod16LexSpec reader ys))
    (hSiftDown : ∀ ys startIdx,
      ctx ⊢ FnSpecAt onExit (pl.symAddr siftDownSym) (stdSiftDownPod16LexSpec reader ys startIdx))
    (hPopHeap : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr popHeapSym) (stdPopHeapPod16LexSpec reader ys)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stdIntrosortPod16LexSpec reader xs depth leftmost dqSent sentVal) := by
  unfold isStdIntrosortPod16LexAtomSym at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  exact libcxx_std_introsort_pod16_lex_fnSpecAt_core reader
    introsortSym sort3Sym sort4Sym sort5Sym partLeftSym partRightSym insSortIncSym
    siftDownSym popHeapSym
    hMatch.1.1 hMatch.1.2 hMatch.2 hCode hVen hSelfAddr
    hWeakIntro hWeakSort3 hWeakSort4 hWeakSort5 hWeakPartLeft hWeakPartRight
    hWeakInsSortInc hWeakSiftDown hWeakPopHeap
    hSort3 hSort4 hSort5 hPartLeft hPartRight hInsSortInc hSiftDown hPopHeap
    depth depth xs leftmost dqSent sentVal (Nat.le_refl _)

/-- Placement-generic `AbiCallOk` for `std::__1::__introsort<..., __less<void, void>&, Slice16*, false>`
    parameterized by arbitrary downstream symbol names. -/
public theorem libcxx_std_introsort_pod16_lex_abi_ok_sym
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (reader : SliceBytesReader)
    (xs : List Pod16) (depth : Nat) (leftmost : Bool) (dqSent : Dfrac) (sentVal : Pod16)
    (introsortSym : String := stdIntrosortPod16LexSym)
    (sort3Sym : String := stdSort3Pod16LexSym)
    (sort4Sym : String := stdSort4Pod16LexSym)
    (sort5Sym : String := stdSort5Pod16LexSym)
    (partLeftSym : String := stdPartLeftPod16LexSym)
    (partRightSym : String := stdPartRightPod16LexSym)
    (insSortIncSym : String := stdInsSortIncPod16LexSym)
    (siftDownSym : String := stdSiftDownPod16LexSym)
    (popHeapSym : String := stdPopHeapPod16LexSym)
    {real : CodeAtom}
    (hMatch : isStdIntrosortPod16LexAtomSym real introsortSym sort3Sym sort4Sym sort5Sym
      partLeftSym partRightSym insSortIncSym siftDownSym popHeapSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hSelfAddr : pl.symAddr introsortSym = pl.atomAddr real.id)
    (hWeakIntro : pl.isUndefWeakTarget (.sym introsortSym true) = false)
    (hWeakSort3 : pl.isUndefWeakTarget (.sym sort3Sym true) = false)
    (hWeakSort4 : pl.isUndefWeakTarget (.sym sort4Sym true) = false)
    (hWeakSort5 : pl.isUndefWeakTarget (.sym sort5Sym true) = false)
    (hWeakPartLeft : pl.isUndefWeakTarget (.sym partLeftSym true) = false)
    (hWeakPartRight : pl.isUndefWeakTarget (.sym partRightSym true) = false)
    (hWeakInsSortInc : pl.isUndefWeakTarget (.sym insSortIncSym true) = false)
    (hWeakSiftDown : pl.isUndefWeakTarget (.sym siftDownSym true) = false)
    (hWeakPopHeap : pl.isUndefWeakTarget (.sym popHeapSym true) = false)
    (hSort3 : ∀ a0 a1 a2,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort3Sym) (stdSort3Pod16LexSpec reader a0 a1 a2))
    (hSort4 : ∀ a0 a1 a2 a3,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort4Sym) (stdSort4Pod16LexSpec reader a0 a1 a2 a3))
    (hSort5 : ∀ a0 a1 a2 a3 a4,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort5Sym) (stdSort5Pod16LexSpec reader a0 a1 a2 a3 a4))
    (hPartLeft : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr partLeftSym) (stdPartLeftPod16LexSpec reader ys))
    (hPartRight : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr partRightSym) (stdPartRightPod16LexSpec reader ys))
    (hInsSortInc : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr insSortIncSym) (stdInsSortIncPod16LexSpec reader ys))
    (hSiftDown : ∀ ys startIdx,
      ctx ⊢ FnSpecAt onExit (pl.symAddr siftDownSym) (stdSiftDownPod16LexSpec reader ys startIdx))
    (hPopHeap : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr popHeapSym) (stdPopHeapPod16LexSpec reader ys)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stdIntrosortPod16LexSpec reader xs depth leftmost dqSent sentVal).toAbiSpec
      .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_std_introsort_pod16_lex_fnSpecAt_sym reader xs depth leftmost dqSent sentVal
      introsortSym sort3Sym sort4Sym sort5Sym partLeftSym partRightSym insSortIncSym
      siftDownSym popHeapSym hMatch hCode hVen hSelfAddr
      hWeakIntro hWeakSort3 hWeakSort4 hWeakSort5 hWeakPartLeft hWeakPartRight
      hWeakInsSortInc hWeakSiftDown hWeakPopHeap
      hSort3 hSort4 hSort5 hPartLeft hPartRight hInsSortInc hSiftDown hPopHeap)

/-- Placement-generic `FnSpecAt` for `std::__1::__introsort<..., __less<void, void>&, Slice16*, false>`,
    matching `isStdIntrosortPod16LexAtom`. -/
public theorem libcxx_std_introsort_pod16_lex_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (reader : SliceBytesReader)
    (xs : List Pod16) (depth : Nat) (leftmost : Bool) (dqSent : Dfrac) (sentVal : Pod16)
    {real : CodeAtom}
    (hMatch : isStdIntrosortPod16LexAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hSelfAddr : pl.symAddr stdIntrosortPod16LexSym = pl.atomAddr real.id)
    (hWeakIntro : pl.isUndefWeakTarget (.sym stdIntrosortPod16LexSym true) = false)
    (hWeakSort3 : pl.isUndefWeakTarget (.sym stdSort3Pod16LexSym true) = false)
    (hWeakSort4 : pl.isUndefWeakTarget (.sym stdSort4Pod16LexSym true) = false)
    (hWeakSort5 : pl.isUndefWeakTarget (.sym stdSort5Pod16LexSym true) = false)
    (hWeakPartLeft : pl.isUndefWeakTarget (.sym stdPartLeftPod16LexSym true) = false)
    (hWeakPartRight : pl.isUndefWeakTarget (.sym stdPartRightPod16LexSym true) = false)
    (hWeakInsSortInc : pl.isUndefWeakTarget (.sym stdInsSortIncPod16LexSym true) = false)
    (hWeakSiftDown : pl.isUndefWeakTarget (.sym stdSiftDownPod16LexSym true) = false)
    (hWeakPopHeap : pl.isUndefWeakTarget (.sym stdPopHeapPod16LexSym true) = false)
    (hSort3 : ∀ a0 a1 a2,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdSort3Pod16LexSym) (stdSort3Pod16LexSpec reader a0 a1 a2))
    (hSort4 : ∀ a0 a1 a2 a3,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdSort4Pod16LexSym) (stdSort4Pod16LexSpec reader a0 a1 a2 a3))
    (hSort5 : ∀ a0 a1 a2 a3 a4,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdSort5Pod16LexSym) (stdSort5Pod16LexSpec reader a0 a1 a2 a3 a4))
    (hPartLeft : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdPartLeftPod16LexSym) (stdPartLeftPod16LexSpec reader ys))
    (hPartRight : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdPartRightPod16LexSym) (stdPartRightPod16LexSpec reader ys))
    (hInsSortInc : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdInsSortIncPod16LexSym) (stdInsSortIncPod16LexSpec reader ys))
    (hSiftDown : ∀ ys startIdx,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdSiftDownPod16LexSym) (stdSiftDownPod16LexSpec reader ys startIdx))
    (hPopHeap : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdPopHeapPod16LexSym) (stdPopHeapPod16LexSpec reader ys)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stdIntrosortPod16LexSpec reader xs depth leftmost dqSent sentVal) :=
  libcxx_std_introsort_pod16_lex_fnSpecAt_sym reader xs depth leftmost dqSent sentVal
    stdIntrosortPod16LexSym stdSort3Pod16LexSym stdSort4Pod16LexSym stdSort5Pod16LexSym
    stdPartLeftPod16LexSym stdPartRightPod16LexSym stdInsSortIncPod16LexSym
    stdSiftDownPod16LexSym stdPopHeapPod16LexSym
    hMatch hCode hVen hSelfAddr
    hWeakIntro hWeakSort3 hWeakSort4 hWeakSort5 hWeakPartLeft hWeakPartRight
    hWeakInsSortInc hWeakSiftDown hWeakPopHeap
    hSort3 hSort4 hSort5 hPartLeft hPartRight hInsSortInc hSiftDown hPopHeap

/-- Placement-generic `AbiCallOk` for `std::__1::__introsort<..., __less<void, void>&, Slice16*, false>`. -/
public theorem libcxx_std_introsort_pod16_lex_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (reader : SliceBytesReader)
    (xs : List Pod16) (depth : Nat) (leftmost : Bool) (dqSent : Dfrac) (sentVal : Pod16)
    {real : CodeAtom}
    (hMatch : isStdIntrosortPod16LexAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hSelfAddr : pl.symAddr stdIntrosortPod16LexSym = pl.atomAddr real.id)
    (hWeakIntro : pl.isUndefWeakTarget (.sym stdIntrosortPod16LexSym true) = false)
    (hWeakSort3 : pl.isUndefWeakTarget (.sym stdSort3Pod16LexSym true) = false)
    (hWeakSort4 : pl.isUndefWeakTarget (.sym stdSort4Pod16LexSym true) = false)
    (hWeakSort5 : pl.isUndefWeakTarget (.sym stdSort5Pod16LexSym true) = false)
    (hWeakPartLeft : pl.isUndefWeakTarget (.sym stdPartLeftPod16LexSym true) = false)
    (hWeakPartRight : pl.isUndefWeakTarget (.sym stdPartRightPod16LexSym true) = false)
    (hWeakInsSortInc : pl.isUndefWeakTarget (.sym stdInsSortIncPod16LexSym true) = false)
    (hWeakSiftDown : pl.isUndefWeakTarget (.sym stdSiftDownPod16LexSym true) = false)
    (hWeakPopHeap : pl.isUndefWeakTarget (.sym stdPopHeapPod16LexSym true) = false)
    (hSort3 : ∀ a0 a1 a2,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdSort3Pod16LexSym) (stdSort3Pod16LexSpec reader a0 a1 a2))
    (hSort4 : ∀ a0 a1 a2 a3,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdSort4Pod16LexSym) (stdSort4Pod16LexSpec reader a0 a1 a2 a3))
    (hSort5 : ∀ a0 a1 a2 a3 a4,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdSort5Pod16LexSym) (stdSort5Pod16LexSpec reader a0 a1 a2 a3 a4))
    (hPartLeft : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdPartLeftPod16LexSym) (stdPartLeftPod16LexSpec reader ys))
    (hPartRight : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdPartRightPod16LexSym) (stdPartRightPod16LexSpec reader ys))
    (hInsSortInc : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdInsSortIncPod16LexSym) (stdInsSortIncPod16LexSpec reader ys))
    (hSiftDown : ∀ ys startIdx,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdSiftDownPod16LexSym) (stdSiftDownPod16LexSpec reader ys startIdx))
    (hPopHeap : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdPopHeapPod16LexSym) (stdPopHeapPod16LexSpec reader ys)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stdIntrosortPod16LexSpec reader xs depth leftmost dqSent sentVal).toAbiSpec
      .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_std_introsort_pod16_lex_fnSpecAt reader xs depth leftmost dqSent sentVal
      hMatch hCode hVen hSelfAddr
      hWeakIntro hWeakSort3 hWeakSort4 hWeakSort5 hWeakPartLeft hWeakPartRight
      hWeakInsSortInc hWeakSiftDown hWeakPopHeap
      hSort3 hSort4 hSort5 hPartLeft hPartRight hInsSortInc hSiftDown hPopHeap)

/-- Top-level `leftmost = true` `FnSpecAt` corollary (`stdIntrosortPod16LexTopSpec`). -/
public theorem libcxx_std_introsort_pod16_lex_top_fnSpecAt_sym
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (reader : SliceBytesReader)
    (xs : List Pod16) (depth : Nat)
    (introsortSym : String := stdIntrosortPod16LexSym)
    (sort3Sym : String := stdSort3Pod16LexSym)
    (sort4Sym : String := stdSort4Pod16LexSym)
    (sort5Sym : String := stdSort5Pod16LexSym)
    (partLeftSym : String := stdPartLeftPod16LexSym)
    (partRightSym : String := stdPartRightPod16LexSym)
    (insSortIncSym : String := stdInsSortIncPod16LexSym)
    (siftDownSym : String := stdSiftDownPod16LexSym)
    (popHeapSym : String := stdPopHeapPod16LexSym)
    {real : CodeAtom}
    (hMatch : isStdIntrosortPod16LexAtomSym real introsortSym sort3Sym sort4Sym sort5Sym
      partLeftSym partRightSym insSortIncSym siftDownSym popHeapSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hSelfAddr : pl.symAddr introsortSym = pl.atomAddr real.id)
    (hWeakIntro : pl.isUndefWeakTarget (.sym introsortSym true) = false)
    (hWeakSort3 : pl.isUndefWeakTarget (.sym sort3Sym true) = false)
    (hWeakSort4 : pl.isUndefWeakTarget (.sym sort4Sym true) = false)
    (hWeakSort5 : pl.isUndefWeakTarget (.sym sort5Sym true) = false)
    (hWeakPartLeft : pl.isUndefWeakTarget (.sym partLeftSym true) = false)
    (hWeakPartRight : pl.isUndefWeakTarget (.sym partRightSym true) = false)
    (hWeakInsSortInc : pl.isUndefWeakTarget (.sym insSortIncSym true) = false)
    (hWeakSiftDown : pl.isUndefWeakTarget (.sym siftDownSym true) = false)
    (hWeakPopHeap : pl.isUndefWeakTarget (.sym popHeapSym true) = false)
    (hSort3 : ∀ a0 a1 a2,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort3Sym) (stdSort3Pod16LexSpec reader a0 a1 a2))
    (hSort4 : ∀ a0 a1 a2 a3,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort4Sym) (stdSort4Pod16LexSpec reader a0 a1 a2 a3))
    (hSort5 : ∀ a0 a1 a2 a3 a4,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort5Sym) (stdSort5Pod16LexSpec reader a0 a1 a2 a3 a4))
    (hPartLeft : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr partLeftSym) (stdPartLeftPod16LexSpec reader ys))
    (hPartRight : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr partRightSym) (stdPartRightPod16LexSpec reader ys))
    (hInsSortInc : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr insSortIncSym) (stdInsSortIncPod16LexSpec reader ys))
    (hSiftDown : ∀ ys startIdx,
      ctx ⊢ FnSpecAt onExit (pl.symAddr siftDownSym) (stdSiftDownPod16LexSpec reader ys startIdx))
    (hPopHeap : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr popHeapSym) (stdPopHeapPod16LexSpec reader ys)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stdIntrosortPod16LexTopSpec reader xs depth) := by
  refine Entails.trans
    (libcxx_std_introsort_pod16_lex_fnSpecAt_sym reader xs depth true .full (0#64, 0#64)
      introsortSym sort3Sym sort4Sym sort5Sym partLeftSym partRightSym insSortIncSym
      siftDownSym popHeapSym hMatch hCode hVen hSelfAddr
      hWeakIntro hWeakSort3 hWeakSort4 hWeakSort5 hWeakPartLeft hWeakPartRight
      hWeakInsSortInc hWeakSiftDown hWeakPopHeap
      hSort3 hSort4 hSort5 hPartLeft hPartRight hInsSortInc hSiftDown hPopHeap) ?_
  refine fnSpecAt_mono ?_ ?_ (Nat.le_refl _) rfl rfl rfl
  · intro args
    simp only [stdIntrosortPod16LexSpec, stdIntrosortPod16LexTopSpec, CallSpec.fn5_void, ↓reduceIte]
    refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5⟩ => ?_
    exact pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, fun h => nomatch h⟩ (by sep_perm)
  · intro args rets
    simp only [stdIntrosortPod16LexSpec, stdIntrosortPod16LexTopSpec, CallSpec.fn5_void, ↓reduceIte]
    refine sepExists_elim fun xs' => ?_
    refine Entails.trans ?_ (sepExists_intro _ xs')
    refine pure_sepConj_elim_left fun h => ?_
    exact pure_sepConj_intro_left h (by sep_perm)

end VerifiedLibraries.Libcxx.Sort
