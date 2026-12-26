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
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16IndAtoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16IndDefs
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Generated.StdIntrosortPod16IndDecomp
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16V5Helpers
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16IndIntrosortCommon
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16IndIntrosortSmall
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16IndIntrosortPivot

set_option autoImplicit false

/-!
# V5 Proof of `std::__1::__introsort` (16-Byte POD Indirect Comparator)

Verifies `std::__1::__introsort<..., bool (*&)(T, T), T*, false>` (`561` insns, `9` relocs, `30`
indirect `BLR`, `frameSize = 192`) on ProofLib V5 Tier 0 by combining the base-case/heapsort
subgraph (`Pod16IndIntrosortSmall`), the median-of-3/Tukey-ninther pivot subgraph
(`Pod16IndIntrosortPivot`), and the outer loop + recursion (`B0`–`B11`, `B60`–`B68`) lowered via
`arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailAlloca` and strong induction on recursion depth.
-/

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L2 ProofLib.V4.Tactics
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open AsmCore.Process VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Generated.StdIntrosortPod16IndDecomp

/-! ## 1. Pure Partition/Join, BitVec, & Memory Helpers -/

private theorem bv64_asr4_16_mul_p16 (n : Nat) (hn : 16 * n ≤ 2 ^ 48) :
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

private theorem bv64_first_add_8_eq_idx0_hi_o (first : BitVec 64) :
    first + 8#64 = first + BitVec.ofNat 64 (16 * 0) + 8#64 := by bv_omega

private theorem valid_of_perm_o {valid : Pod16 → Prop} {xs ys : List Pod16}
    (hV : ∀ x ∈ xs, valid x) (hP : ys.Perm xs) : ∀ x ∈ ys, valid x :=
  fun _ hx => hV _ (hP.subset hx)

private theorem isPartitionedAt_of_partRight_p16 {lt : Pod16 → Pod16 → Bool}
    (hord : StrictWeakOrder lt) {xs : List Pod16} {piv : Pod16} {k : Nat}
    (hk : k < xs.length) (hPiv : xs[k]'hk = piv) (hPR : IsPartRightResult lt xs piv k) :
    IsPartitionedAt lt xs k := by
  refine ⟨hk, fun _ i hi hik => ?_, fun _ j hj hkj => ?_⟩
  · rw [hPiv]; exact hord.asymm _ _ (hPR.2.1 i hi hik)
  · rw [hPiv]; exact hPR.2.2 j hj (by omega)

private theorem partLeft_right_sentinel_p16 {lt : Pod16 → Pod16 → Bool}
    (hord : StrictWeakOrder lt) {xs : List Pod16} {piv : Pod16} {r : Nat}
    (hPL : IsPartLeftResult lt xs piv r) :
    ∀ x ∈ xs.drop r, lt x piv = false := by
  intro x hx
  rw [List.mem_iff_getElem] at hx
  rcases hx with ⟨j, hj, rfl⟩
  rw [List.getElem_drop]
  have hlt : r + j < xs.length := by rw [List.length_drop] at hj; omega
  exact hord.asymm _ _ (hPL.2.2 (r + j) hlt (by omega))

private theorem partLeft_join {lt : Pod16 → Pod16 → Bool}
    (hord : StrictWeakOrder lt) {orig xs rightS : List Pod16} {sentVal piv : Pod16} {r : Nat}
    (hPerm : xs.Perm orig)
    (hSentLe : ∀ x ∈ orig, lt x sentVal = false)
    (hSentGePiv : lt sentVal piv = false)
    (hPL : IsPartLeftResult lt xs piv r)
    (hRPerm : rightS.Perm (xs.drop r))
    (hRSort : SortedBy lt rightS) :
    (xs.take r ++ rightS).Perm orig ∧ SortedBy lt (xs.take r ++ rightS) := by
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
    have hGeSent : lt (xs[i]'hiXs) sentVal = false :=
      hSentLe _ (hPerm.subset (List.getElem_mem hiXs))
    have hLePiv : lt piv (xs[i]'hiXs) = false := hPL.2.1 i hiXs hir
    exact ⟨hord.le_trans hSentGePiv hGeSent, hLePiv⟩
  · intro j hj hkr
    have hjR : j - r < rightS.length := by rw [List.length_append, hTakeLen] at hj; omega
    have hEq : (xs.take r ++ rightS)[j]'hj = rightS[j - r]'hjR := by
      rw [List.getElem_append_right (by omega)]; simp [hTakeLen]
    rw [hEq]
    exact partLeft_right_sentinel_p16 hord hPL _ (hRPerm.subset (List.getElem_mem hjR))

private theorem wpIntroOps_store_u64_uninit {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {ptrVar valVar : VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    {a v : BitVec 64} {F : SepProp}
    (hAddr : (envGet env ptrVar).as64 = a)
    (hVal : envGet env valVar = .int .w64 v)
    (hCont : (ptsToU64 a .full v ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) rest env k) :
    (ptsToUninit a 8 ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.store .w64 ptrVar valVar :: rest) env k := by
  refine wpOps_store_uninit_exact_pulled_erased (A := arm64V4Arch) (w := .w64)
    (a := a) (v := .int .w64 v) (F := F) rfl hAddr hVal ?_
  rw [show Val.encodeLE .w64 (.int .w64 v) = Arm64.leBytes64 v from rfl]
  exact hCont

private theorem wpIntroOps_store_u64_full {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {ptrVar valVar : VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    {a v0 v : BitVec 64} {F : SepProp}
    (hAddr : (envGet env ptrVar).as64 = a)
    (hVal : envGet env valVar = .int .w64 v)
    (hCont : (ptsToU64 a .full v ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) rest env k) :
    (ptsToU64 a .full v0 ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.store .w64 ptrVar valVar :: rest) env k := by
  change (ptsTo a .full (Arm64.leBytes64 v0) ∗ F) ⊢ _
  refine wpOps_store_full_erased (A := arm64V4Arch) (w := .w64) hAddr
    (by simp [Arm64.leBytes64, MemW.bytes]) ?_
  rw [hVal, show Val.encodeLE .w64 (.int .w64 v) = Arm64.leBytes64 v from rfl]
  exact hCont

/-! ## 2. Outer Loop `B3` (Strong Induction on `xs.length`) & Function WP (`B0`) -/

private theorem wpIntro_B3_loop
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop} {cmpMem : SepProp}
    {dqComp : Dfrac} {cmpFn : BitVec 64} {cmpStack maxDepth : Nat}
    (hord : StrictWeakOrder lt)
    (hBase : IntrosortIndBaseExt ext ab lt valid cmpMem dqComp cmpFn cmpStack)
    (hDeep : 1 ≤ maxDepth →
      IntrosortIndDeepExt ext (maxDepth - 1) lt valid cmpMem dqComp cmpFn cmpStack)
    (nBound : Nat) :
    ∀ (xs : List Pod16) (first last compSlot lmVal : BitVec 64)
      (leftmost : Bool) (dqSent : Dfrac) (sentVal : Pod16)
      (depthCur : Nat) (F : SepProp),
      xs.length ≤ nBound → depthCur ≤ maxDepth → depthCur < 2 ^ 64 →
      last = first + BitVec.ofNat 64 (16 * xs.length) →
      lmVal.getLsbD 0 = leftmost →
      (∀ x ∈ xs, valid x) →
      (leftmost = false → valid sentVal ∧ ∀ x ∈ xs, lt x sentVal = false) →
      (∀ (ys : List Pod16) (endSlot : BitVec 64), ys.Perm xs → SortedBy lt ys →
        (ptsTo first .full (pod16ListBytes ys) ∗
          (if leftmost then emp else ptsTo (first - 16#64) dqSent (pod16Bytes sentVal)) ∗
          ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ IntroAlloca ab endSlot ∗ F) ⊢ post []) →
      (∀ ys : List Pod16, ys.Perm xs → SortedBy lt ys →
        (ptsTo first .full (pod16ListBytes ys) ∗
          (if leftmost then emp else ptsTo (first - 16#64) dqSent (pod16Bytes sentVal)) ∗
          ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ F) ⊢ tailPost []) →
      (ptsTo first .full (pod16ListBytes xs) ∗
        (if leftmost then emp else ptsTo (first - 16#64) dqSent (pod16Bytes sentVal)) ∗
        ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ IntroAlloca ab (last - 16#64) ∗ F) ⊢
        wpIntroBlk ext onExit ab post tailPost 3
          [.int .w64 compSlot, .int .w64 last, .int .w64 lmVal, .int .w64 (ab 0 + 96#64),
           .int .w64 first, .int .w64 (1#64 - BitVec.ofNat 64 depthCur)] := by
  induction nBound with
  | zero =>
    intro xs first last compSlot lmVal leftmost dqSent sentVal depthCur F
      hLen _ _ hLast _ _ _ hPost _
    have hNil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hNil
    have hLastEq : last = first := by simpa using hLast
    have hSub0 : last - first = 0#64 := by rw [hLastEq]; bv_omega
    prog_enter; prog_pure_n 11; prog_term; prog_term
    refine entails_ite_false (by simp [hSub0]) ?_
    prog_enter; prog_term; prog_term
    refine entails_ite_false (by simp [hSub0]) ?_
    exact wpIntro_B103 (hPost [] (last - 16#64) (List.Perm.refl []) (by simp [SortedBy]))
  | succ n' ih =>
    intro xs first last compSlot lmVal leftmost dqSent sentVal depthCur F
      hLen hDepthLe hDepth64 hLast hLm hValid hSent hPost hTail
    -- Extract length bound 16 * xs.length ≤ 2 ^ 48 from ptsTo
    refine Entails.trans
      (sepConj_mono_left _ (ptsTo_pod16List_len_bound first .full xs)) ?_
    refine Entails.trans
      (Q := ⌜16 * xs.length ≤ 2 ^ 48⌝ ∗
        (ptsTo first .full (pod16ListBytes xs) ∗
          (if leftmost then emp else ptsTo (first - 16#64) dqSent (pod16Bytes sentVal)) ∗
          ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ IntroAlloca ab (last - 16#64) ∗ F))
      (by sep_perm) (pure_sepConj_elim_left fun hBound48 => ?_)
    have hLt48 : xs.length < 2 ^ 48 := by omega
    have hSubLen : (last - first).sshiftRight 4 = BitVec.ofNat 64 xs.length := by
      rw [hLast]
      have hSub : first + BitVec.ofNat 64 (16 * xs.length) - first =
          BitVec.ofNat 64 (16 * xs.length) := by bv_omega
      rw [hSub]
      exact bv64_asr4_16_mul_p16 xs.length hBound48
    let sentP : SepProp :=
      if leftmost then emp else ptsTo (first - 16#64) dqSent (pod16Bytes sentVal)
    prog_enter; prog_pure_n 11; prog_term; prog_term
    by_cases hGe3 : 3 ≤ xs.length
    · refine entails_ite_true (by rw [hSubLen, bv64_len_sgt2 hLt48]; simp [hGe3]) ?_
      -- B7: check == 3
      prog_enter; prog_pure_n 2; prog_term; prog_term
      by_cases hEq3 : xs.length = 3
      · refine entails_ite_true (by rw [hSubLen, bv64_len_eq (by omega) (by omega)]; simp [hEq3]) ?_
        refine Entails.trans (by sep_perm :
          (ptsTo first .full (pod16ListBytes xs) ∗ sentP ∗ ptsToU64 compSlot dqComp cmpFn ∗
            cmpMem ∗ IntroAlloca ab (last - 16#64) ∗ F) ⊢
          (ptsTo first .full (pod16ListBytes xs) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
            IntroAlloca ab (last - 16#64) ∗ (sentP ∗ F))) ?_
        exact wpIntro_B69_sort3 hord hBase hEq3 hLast hValid fun ys hP hS =>
          Entails.trans (by sep_perm) (hPost ys (last - 16#64) hP hS)
      · refine entails_ite_false (by rw [hSubLen, bv64_len_eq (by omega) (by omega)]; simp [hEq3]) ?_
        -- B8: check == 4
        prog_enter; prog_pure_n 2; prog_term; prog_term
        by_cases hEq4 : xs.length = 4
        · refine entails_ite_true (by rw [hSubLen, bv64_len_eq (by omega) (by omega)]; simp [hEq4]) ?_
          refine Entails.trans (by sep_perm :
            (ptsTo first .full (pod16ListBytes xs) ∗ sentP ∗ ptsToU64 compSlot dqComp cmpFn ∗
              cmpMem ∗ IntroAlloca ab (last - 16#64) ∗ F) ⊢
            (ptsTo first .full (pod16ListBytes xs) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
              IntroAlloca ab (last - 16#64) ∗ (sentP ∗ F))) ?_
          exact wpIntro_B75_sort4 hBase hEq4 hLast hValid fun ys hP hS =>
            Entails.trans (by sep_perm) (hTail ys hP hS)
        · refine entails_ite_false (by rw [hSubLen, bv64_len_eq (by omega) (by omega)]; simp [hEq4]) ?_
          -- B9: check == 5
          prog_enter; prog_pure_n 2; prog_term; prog_term
          by_cases hEq5 : xs.length = 5
          · refine entails_ite_true (by rw [hSubLen, bv64_len_eq (by omega) (by omega)]; simp [hEq5]) ?_
            refine Entails.trans (by sep_perm :
              (ptsTo first .full (pod16ListBytes xs) ∗ sentP ∗ ptsToU64 compSlot dqComp cmpFn ∗
                cmpMem ∗ IntroAlloca ab (last - 16#64) ∗ F) ⊢
              (ptsTo first .full (pod16ListBytes xs) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
                IntroAlloca ab (last - 16#64) ∗ (sentP ∗ F))) ?_
            exact wpIntro_B72_sort5 hBase hEq5 hLast hValid fun ys hP hS =>
              Entails.trans (by sep_perm) (hTail ys hP hS)
          · refine entails_ite_false (by rw [hSubLen, bv64_len_eq (by omega) (by omega)]; simp [hEq5]) ?_
            -- B10: check ≤ 23
            prog_enter; prog_pure_n 2; prog_term; prog_term
            by_cases hLe23 : xs.length ≤ 23
            · refine entails_ite_true (by rw [hSubLen, bv64_len_sle23 hLt48]; simp [hLe23]) ?_
              exact wpIntro_B76_insSort hord hBase (by omega) hLast hBound48 hLm hValid hSent
                fun ys hP hS => Entails.trans (by sep_perm) (hPost ys (last - 16#64) hP hS)
            · refine entails_ite_false (by rw [hSubLen, bv64_len_sle23 hLt48]; simp [hLe23]) ?_
              have hGe24 : 24 ≤ xs.length := by omega
              -- B11: check depthCur == 0 (1 - depthCur == 1)
              prog_enter; prog_pure_n 2; prog_term; prog_term
              cases depthCur with
              | zero =>
                refine entails_ite_true (by decide) ?_
                rw [hSubLen]
                refine Entails.trans (by sep_perm :
                  (ptsTo first .full (pod16ListBytes xs) ∗ sentP ∗ ptsToU64 compSlot dqComp cmpFn ∗
                    cmpMem ∗ IntroAlloca ab (last - 16#64) ∗ F) ⊢
                  (ptsTo first .full (pod16ListBytes xs) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
                    IntroAlloca ab (last - 16#64) ∗ (sentP ∗ F))) ?_
                exact wpIntro_B87_heapsort hBase (by omega) hLast hBound48 hValid fun ys hP hS =>
                  Entails.trans (by sep_perm) (hTail ys hP hS)
              | succ d' =>
                have hDNe0 : (1#64 - BitVec.ofNat 64 (d' + 1) == 1#64) = false := by
                  rw [bv64_depth_zero_eq (d' + 1) hDepth64]; simp
                refine entails_ite_false hDNe0 ?_
                rw [hSubLen]
                have hDeepExt := hDeep (by omega)
                -- B12: pivot selection -> B60 (leftmost = false) or B61 (leftmost = true)
                refine Entails.trans (by sep_perm :
                  (ptsTo first .full (pod16ListBytes xs) ∗ sentP ∗ ptsToU64 compSlot dqComp cmpFn ∗
                    cmpMem ∗ IntroAlloca ab (last - 16#64) ∗ F) ⊢
                  (ptsTo first .full (pod16ListBytes xs) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
                    IntroAlloca ab (last - 16#64) ∗ (sentP ∗ F))) ?_
                refine wpIntro_B12_pivot hord hBase hGe24 hLast hBound48 hLm hValid
                  fun ys hPermY hGuard => ?_
                have hLenY : ys.length = xs.length := hPermY.length_eq
                have hLastY : last = first + BitVec.ofNat 64 (16 * ys.length) := by
                  rw [hLenY]; exact hLast
                have hValidY : ∀ x ∈ ys, valid x := valid_of_perm_o hValid hPermY
                -- Shared B61 (__partition_with_equals_on_right -> B62 / B64 -> B66/B67/B63)
                have hB61 :
                    (ptsTo first .full (pod16ListBytes ys) ∗ sentP ∗
                      ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗ IntroAlloca ab (last - 16#64) ∗ F) ⊢
                    wpIntroBlk ext onExit ab post tailPost 61
                      [.int .w64 compSlot, .int .w64 last, .int .w64 lmVal, .int .w64 first,
                       .int .w64 (ab 0 + 96#64), .int .w64 (1#64 - BitVec.ofNat 64 (d' + 1))] := by
                  prog_enter; prog_pure_n 6
                  refine wpOps_call_erased_rule arm64V4Arch ext _ ab _
                    (spec := V4CallSpec.ofCallSpecExact 2 3 2
                      (stdPartRightPod16IndSpec lt valid cmpMem dqComp cmpFn ys cmpStack))
                    (F := sentP ∗ IntroAlloca ab (last - 16#64) ∗ F)
                    (hDeepExt.partRight ys) ?_ ?_
                  · simp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdPartRightPod16IndSpec,
                      CallSpec.fn3_pair, envGetList, envGet, List.getD, List.getElem?_cons_succ,
                      List.getElem?_cons_zero, Option.getD_some, matchGprList, List.map,
                      CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
                    refine Entails.trans (by sep_perm :
                      (ptsTo first .full (pod16ListBytes ys) ∗ sentP ∗ ptsToU64 compSlot dqComp cmpFn ∗
                        cmpMem ∗ IntroAlloca ab (last - 16#64) ∗ F) ⊢
                      (ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ∗
                        (sentP ∗ IntroAlloca ab (last - 16#64) ∗ F)) ?_
                    exact sepConj_mono_left _ (pure_sepConj_intro_left
                      ⟨hLastY, by omega, hValidY, fun _ => hGuard⟩ (Entails.refl _))
                  · intro rets
                    simp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdPartRightPod16IndSpec,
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
                                  ys1[k]'hk = ys[0]'h0 ∧ IsPartRightResult lt ys1 (ys[0]'h0) k)⌝ ∗
                                (ptsTo first .full (pod16ListBytes ys1) ∗ sentP ∗
                                  ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
                                  IntroAlloca ab (last - 16#64) ∗ F))
                              (by sep_perm) ?_
                            refine pure_sepConj_elim_left fun ⟨hkLt, hr0, hr1, hP1, hPR⟩ => ?_
                            have hPerm1 : ys1.Perm xs := hP1.trans hPermY
                            have hLen1 : ys1.length = xs.length := hPerm1.length_eq
                            have hValid1 : ∀ x ∈ ys1, valid x := valid_of_perm_o hValid hPerm1
                            have ⟨hPivEq, hPartR⟩ := hPR (by omega) hkLt
                            have hPartAt : IsPartitionedAt lt ys1 k :=
                              isPartitionedAt_of_partRight_p16 hord hkLt hPivEq hPartR
                            let piv : Pod16 := ys1[k]'hkLt
                            let pivPtr : BitVec 64 := first + BitVec.ofNat 64 (16 * k)
                            have hPivP16 : pivPtr + 16#64 = first + BitVec.ofNat 64 (16 * (k + 1)) := by
                              dsimp only [pivPtr]
                              rw [BitVec.add_assoc, ← BitVec.ofNat_add,
                                show 16 * k + 16 = 16 * (k + 1) by omega]
                            have hPivP16Sub : first + BitVec.ofNat 64 (16 * (k + 1)) - 16#64 = pivPtr := by
                              rw [← hPivP16]; bv_omega
                            have hRightLast : last =
                                (first + BitVec.ofNat 64 (16 * (k + 1))) +
                                  BitVec.ofNat 64 (16 * (ys1.drop (k + 1)).length) := by
                              rw [List.length_drop, hLast, ← hLen1]
                              exact bv64_last_sub_drop_16 first (by omega)
                            have hRightSent : ∀ x ∈ ys1.drop (k + 1), lt x piv = false :=
                              introsort_right_sentinel hPartAt
                            have hPivValid : valid piv := hValid1 _ (List.getElem_mem hkLt)
                            have hTakeLen : (ys1.take k).length = k := by
                              rw [List.length_take]; exact Nat.min_eq_left (by omega)
                            have hLeftSent : leftmost = false →
                                valid sentVal ∧ ∀ x ∈ ys1.take k, lt x sentVal = false := by
                              intro hlmF
                              have ⟨hSV, hSL⟩ := hSent hlmF
                              exact ⟨hSV, fun x hx =>
                                hSL x (hPerm1.subset (List.mem_of_mem_take hx))⟩
                            -- Shared B64 helper: recursively sort left [first..pivPtr), then B66->B2->B3 on right
                            have hB64 : ∀ (leftCur rightCur : List Pod16),
                                leftCur.Perm (ys1.take k) → rightCur.Perm (ys1.drop (k + 1)) →
                                (ptsTo first .full (pod16ListBytes leftCur) ∗
                                  ptsTo pivPtr .full (pod16Bytes piv) ∗
                                  ptsTo (first + BitVec.ofNat 64 (16 * (k + 1))) .full (pod16ListBytes rightCur) ∗
                                  sentP ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
                                  IntroAlloca ab (last - 16#64) ∗ F) ⊢
                                wpIntroBlk ext onExit ab post tailPost 64
                                  [.int .w64 compSlot, .int .w64 last, .int .w64 lmVal, .int .w64 first,
                                   .int .w64 (ab 0 + 96#64), .int .w64 (1#64 - BitVec.ofNat 64 (d' + 1)),
                                   .int .w64 pivPtr] := by
                              intro leftCur rightCur hPLeft hPRight
                              have hLLeft : leftCur.length = k := by rw [hPLeft.length_eq, hTakeLen]
                              have hLRight : rightCur.length = (ys1.drop (k + 1)).length := hPRight.length_eq
                              prog_enter; prog_pure_n 12
                              refine wpOps_call_erased_rule arm64V4Arch ext _ ab _
                                (spec := V4CallSpec.ofCallSpecExact 4 5 0
                                  (stdIntrosortPod16IndSpec lt valid cmpMem dqComp cmpFn
                                    leftCur d' leftmost dqSent sentVal cmpStack))
                                (F := ptsTo pivPtr .full (pod16Bytes piv) ∗
                                  ptsTo (first + BitVec.ofNat 64 (16 * (k + 1))) .full (pod16ListBytes rightCur) ∗
                                  IntroAlloca ab (last - 16#64) ∗ F)
                                (hDeepExt.recIntro leftCur d' leftmost dqSent sentVal (by omega)) ?_ ?_
                              · simp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec,
                                  stdIntrosortPod16IndSpec, CallSpec.fn5_void, envGetList, envGet,
                                  List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
                                  Option.getD_some, matchGprList, List.map, CallSpec.a64,
                                  CallSpec.listGetD, AbiVal.as64]
                                refine Entails.trans (by sep_perm :
                                  (ptsTo first .full (pod16ListBytes leftCur) ∗
                                    ptsTo pivPtr .full (pod16Bytes piv) ∗
                                    ptsTo (first + BitVec.ofNat 64 (16 * (k + 1))) .full (pod16ListBytes rightCur) ∗
                                    sentP ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
                                    IntroAlloca ab (last - 16#64) ∗ F) ⊢
                                  (sentP ∗ ptsTo first .full (pod16ListBytes leftCur) ∗
                                    ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ∗
                                  (ptsTo pivPtr .full (pod16Bytes piv) ∗
                                    ptsTo (first + BitVec.ofNat 64 (16 * (k + 1))) .full (pod16ListBytes rightCur) ∗
                                    IntroAlloca ab (last - 16#64) ∗ F)) ?_
                                refine sepConj_mono_left _ (pure_sepConj_intro_left ?_ (Entails.refl _))
                                refine ⟨by rw [hLLeft], bv64_neg_depthState d', by omega, ?_, ?_, ?_⟩
                                · rw [bv64_zext_trunc32_and1_getLsbD0, hLm]
                                · exact valid_of_perm_o
                                    (fun x hx => hValid1 x (List.mem_of_mem_take hx)) hPLeft
                                · intro hlmF
                                  have ⟨hSV, hSL⟩ := hLeftSent hlmF
                                  exact ⟨hSV, fun x hx => hSL x (hPLeft.subset hx)⟩
                              · intro recRets
                                simp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec,
                                  stdIntrosortPod16IndSpec, CallSpec.fn5_void, envGetList, 
                                  ]
                                cases recRets with
                                | cons _ _ =>
                                  dsimp only [matchGprList]
                                  exact pure_sepConj_elim_left (fun h : False => h.elim)
                                | nil =>
                                  dsimp only [matchGprList, List.reverse_nil, List.nil_append]
                                  refine sepExists_sepConj_elim_left fun leftS => ?_
                                  refine Entails.trans
                                    (Q := ⌜leftS.Perm leftCur ∧ SortedBy lt leftS⌝ ∗
                                      (ptsTo (first + BitVec.ofNat 64 (16 * (k + 1))) .full (pod16ListBytes rightCur) ∗
                                        ptsTo ((first + BitVec.ofNat 64 (16 * (k + 1))) - 16#64) .full (pod16Bytes piv) ∗
                                        ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
                                        IntroAlloca ab (last - 16#64) ∗
                                        (ptsTo first .full (pod16ListBytes leftS) ∗ sentP ∗ F)))
                                    (by rw [hPivP16Sub]; sep_perm) ?_
                                  refine pure_sepConj_elim_left fun ⟨hPLS, hSLS⟩ => ?_
                                  -- B64 -> B66 -> B2 -> B3 on rightCur with leftmost = false, sentVal = piv
                                  prog_pure_n 2; prog_term; prog_term
                                  prog_enter; prog_pure_n 3; prog_term; prog_term
                                  prog_enter; prog_pure_n 2; prog_term; prog_term
                                  rw [hPivP16, bv64_neg_depthState d']
                                  have hRightLast' : last =
                                      (first + BitVec.ofNat 64 (16 * (k + 1))) +
                                        BitVec.ofNat 64 (16 * rightCur.length) := by
                                    rw [hLRight]; exact hRightLast
                                  have hLenDrop : rightCur.length ≤ n' := by
                                    rw [hLRight, List.length_drop]; omega
                                  refine ih rightCur (first + BitVec.ofNat 64 (16 * (k + 1))) last
                                    compSlot 0#64 false .full piv d'
                                    (ptsTo first .full (pod16ListBytes leftS) ∗ sentP ∗ F)
                                    hLenDrop (by omega) (by omega) hRightLast' rfl
                                    (valid_of_perm_o
                                      (fun x hx => hValid1 x (List.mem_of_mem_drop hx)) hPRight)
                                    (fun _ => ⟨hPivValid, fun x hx => hRightSent x (hPRight.subset hx)⟩)
                                    ?_ ?_
                                  · intro rightS endSlot hPRS hSRS
                                    have ⟨hPermAll, hSortAll⟩ := introsort_rec_join hord hPerm1 hPartAt
                                      (hPLS.trans hPLeft) hSLS (hPRS.trans hPRight) hSRS
                                    have hJoin := pod16Array_join3 first .full leftS piv rightS
                                      (by
                                        have h1 : leftS.length = k := by rw [hPLS.length_eq, hLLeft]
                                        have h2 : rightS.length = ys1.length - (k + 1) := by
                                          rw [hPRS.length_eq, hLRight, List.length_drop]
                                        omega)
                                    have hLSLen : leftS.length = k := by rw [hPLS.length_eq, hLLeft]
                                    rw [hLSLen] at hJoin
                                    refine Entails.trans ?_ (hPost (leftS ++ piv :: rightS) endSlot hPermAll hSortAll)
                                    rw [← hJoin, hPivP16Sub]; simp only [Bool.false_eq_true, ↓reduceIte]; sep_perm
                                  · intro rightS hPRS hSRS
                                    have ⟨hPermAll, hSortAll⟩ := introsort_rec_join hord hPerm1 hPartAt
                                      (hPLS.trans hPLeft) hSLS (hPRS.trans hPRight) hSRS
                                    have hJoin := pod16Array_join3 first .full leftS piv rightS
                                      (by
                                        have h1 : leftS.length = k := by rw [hPLS.length_eq, hLLeft]
                                        have h2 : rightS.length = ys1.length - (k + 1) := by
                                          rw [hPRS.length_eq, hLRight, List.length_drop]
                                        omega)
                                    have hLSLen : leftS.length = k := by rw [hPLS.length_eq, hLLeft]
                                    rw [hLSLen] at hJoin
                                    refine Entails.trans ?_ (hTail (leftS ++ piv :: rightS) hPermAll hSortAll)
                                    rw [← hJoin, hPivP16Sub]; simp only [Bool.false_eq_true, ↓reduceIte]; sep_perm
                            -- Back in B61: split ys1 into (take k, piv, drop (k + 1)) and branch on alreadyPart
                            prog_pure_n 6; prog_term; prog_term
                            rw [hr0, hr1, pod16Array_split3 first .full ys1 k hkLt (by omega)]
                            cases alreadyPart with
                            | false =>
                              simp only [Bool.false_eq_true, ↓reduceIte,
                                show (0#64 &&& 1#64 == 0#64) = true by decide]
                              exact Entails.trans (by sep_perm)
                                (hB64 (ys1.take k) (ys1.drop (k + 1))
                                  (List.Perm.refl _) (List.Perm.refl _))
                            | true =>
                              simp only [↓reduceIte,
                                show (1#64 &&& 1#64 == 0#64) = false by decide,
                                Bool.false_eq_true]
                              -- B62: call ins_sort_inc on left, then ins_sort_inc on right
                              prog_enter; prog_pure_n 6
                              refine wpOps_call_erased_rule arm64V4Arch ext _ ab _
                                (spec := V4CallSpec.ofCallSpecExact 3 3 1
                                  (stdInsSortIncPod16IndSpec lt valid cmpMem dqComp cmpFn
                                    (ys1.take k) cmpStack))
                                (F := ptsTo pivPtr .full (pod16Bytes piv) ∗
                                  ptsTo (first + BitVec.ofNat 64 (16 * (k + 1))) .full
                                    (pod16ListBytes (ys1.drop (k + 1))) ∗
                                  sentP ∗ IntroAlloca ab (last - 16#64) ∗ F)
                                (hDeepExt.insSortInc (ys1.take k)) ?_ ?_
                              · simp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec,
                                  stdInsSortIncPod16IndSpec, CallSpec.fn3, envGetList, envGet,
                                  List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
                                  Option.getD_some, matchGprList, List.map, CallSpec.a64,
                                  CallSpec.listGetD, AbiVal.as64]
                                refine Entails.trans (by sep_perm :
                                  ((ptsTo first .full (pod16ListBytes (ys1.take k)) ∗
                                      ptsTo pivPtr .full (pod16Bytes piv) ∗
                                      ptsTo (first + BitVec.ofNat 64 (16 * (k + 1))) .full
                                        (pod16ListBytes (ys1.drop (k + 1)))) ∗
                                    sentP ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
                                    IntroAlloca ab (last - 16#64) ∗ F) ⊢
                                  (ptsTo first .full (pod16ListBytes (ys1.take k)) ∗
                                    ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ∗
                                  (ptsTo pivPtr .full (pod16Bytes piv) ∗
                                    ptsTo (first + BitVec.ofNat 64 (16 * (k + 1))) .full
                                      (pod16ListBytes (ys1.drop (k + 1))) ∗
                                    sentP ∗ IntroAlloca ab (last - 16#64) ∗ F)) ?_
                                exact sepConj_mono_left _ (pure_sepConj_intro_left
                                  ⟨by rw [hTakeLen], fun x hx => hValid1 x (List.mem_of_mem_take hx)⟩
                                  (Entails.refl _))
                              · intro retsL
                                simp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec,
                                  stdInsSortIncPod16IndSpec, CallSpec.fn3, envGetList, 
                                  ]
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
                                        (doneL = true → SortedBy lt left1)⌝ ∗
                                        (ptsTo first .full (pod16ListBytes left1) ∗
                                          ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
                                          ptsTo pivPtr .full (pod16Bytes piv) ∗
                                          ptsTo (first + BitVec.ofNat 64 (16 * (k + 1))) .full
                                            (pod16ListBytes (ys1.drop (k + 1))) ∗
                                          sentP ∗ IntroAlloca ab (last - 16#64) ∗ F))
                                      (by sep_perm) ?_
                                    refine pure_sepConj_elim_left fun ⟨hPL1, hrL, hSL1⟩ => ?_
                                    prog_pure_n 12
                                    -- Second call in B62: ins_sort_inc on right [pivPtr + 16 .. last)
                                    refine wpOps_call_erased_rule arm64V4Arch ext _ ab _
                                      (spec := V4CallSpec.ofCallSpecExact 3 3 1
                                        (stdInsSortIncPod16IndSpec lt valid cmpMem dqComp cmpFn
                                          (ys1.drop (k + 1)) cmpStack))
                                      (F := ptsTo first .full (pod16ListBytes left1) ∗
                                        ptsTo pivPtr .full (pod16Bytes piv) ∗
                                        sentP ∗ IntroAlloca ab (last - 16#64) ∗ F)
                                      (hDeepExt.insSortInc (ys1.drop (k + 1))) ?_ ?_
                                    · simp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec,
                                        stdInsSortIncPod16IndSpec, CallSpec.fn3, envGetList, envGet,
                                        List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
                                        Option.getD_some, matchGprList, List.map, CallSpec.a64,
                                        CallSpec.listGetD, AbiVal.as64]
                                      rw [hPivP16]
                                      refine Entails.trans (by sep_perm :
                                        (ptsTo first .full (pod16ListBytes left1) ∗
                                          ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
                                          ptsTo pivPtr .full (pod16Bytes piv) ∗
                                          ptsTo (first + BitVec.ofNat 64 (16 * (k + 1))) .full
                                            (pod16ListBytes (ys1.drop (k + 1))) ∗
                                          sentP ∗ IntroAlloca ab (last - 16#64) ∗ F) ⊢
                                        (ptsTo (first + BitVec.ofNat 64 (16 * (k + 1))) .full
                                          (pod16ListBytes (ys1.drop (k + 1))) ∗
                                          ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ∗
                                        (ptsTo first .full (pod16ListBytes left1) ∗
                                          ptsTo pivPtr .full (pod16Bytes piv) ∗
                                          sentP ∗ IntroAlloca ab (last - 16#64) ∗ F)) ?_
                                      exact sepConj_mono_left _ (pure_sepConj_intro_left
                                        ⟨hRightLast, fun x hx => hValid1 x (List.mem_of_mem_drop hx)⟩
                                        (Entails.refl _))
                                    · intro retsR
                                      simp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec,
                                        stdInsSortIncPod16IndSpec, CallSpec.fn3, envGetList, 
                                        ]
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
                                              (doneR = true → SortedBy lt right1)⌝ ∗
                                              (ptsTo (first + BitVec.ofNat 64 (16 * (k + 1))) .full
                                                (pod16ListBytes right1) ∗
                                                ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
                                                ptsTo first .full (pod16ListBytes left1) ∗
                                                ptsTo pivPtr .full (pod16Bytes piv) ∗
                                                sentP ∗ IntroAlloca ab (last - 16#64) ∗ F))
                                            (by rw [hPivP16]; sep_perm) ?_
                                          refine pure_sepConj_elim_left fun ⟨hPR1, hrR, hSR1⟩ => ?_
                                          prog_pure_n 4; prog_term; prog_term
                                          rw [hrR, hrL]
                                          cases doneR with
                                          | true =>
                                            -- B67: right is sorted! Check doneL
                                            simp only [↓reduceIte,
                                              show (1#64 &&& 1#64 != 0#64) = true by decide]
                                            prog_enter; prog_pure_n 8; prog_term; prog_term
                                            cases doneL with
                                            | true =>
                                              -- B68 -> B103: BOTH sorted!
                                              simp only [↓reduceIte,
                                                show (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) &&& 1#64 == 0#64) = false by decide,
                                                Bool.false_eq_true]
                                              prog_enter; prog_term; prog_term
                                              have ⟨hPermAll, hSortAll⟩ := introsort_rec_join hord
                                                hPerm1 hPartAt hPL1 (hSL1 rfl) hPR1 (hSR1 rfl)
                                              have hJoin := pod16Array_join3 first .full left1 piv right1
                                                (by
                                                  have h1 : left1.length = k := by rw [hPL1.length_eq, hTakeLen]
                                                  have h2 : right1.length = ys1.length - (k + 1) := by
                                                    rw [hPR1.length_eq, List.length_drop]
                                                  omega)
                                              have hL1Len : left1.length = k := by rw [hPL1.length_eq, hTakeLen]
                                              rw [hL1Len] at hJoin
                                              exact wpIntro_B103 (Entails.trans
                                                (by rw [← hJoin]; sep_perm)
                                                (hPost (left1 ++ piv :: right1) (last - 16#64) hPermAll hSortAll))
                                            | false =>
                                              -- B1 -> B2 -> B3 on left1 (updates [ab 0 + 8] := pivPtr - 16)
                                              simp only [Bool.false_eq_true, ↓reduceIte,
                                                show (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) &&& 1#64 == 0#64) = true by decide]
                                              rw [bv64_neg_depthState d']
                                              prog_enter; prog_pure_n 5
                                              rw [introAlloca_frame_lastSlot]
                                              refine Entails.trans (by sep_perm :
                                                (ptsTo (first + BitVec.ofNat 64 (16 * (k + 1))) .full (pod16ListBytes right1) ∗
                                                  ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
                                                  ptsTo first .full (pod16ListBytes left1) ∗
                                                  ptsTo pivPtr .full (pod16Bytes piv) ∗
                                                  sentP ∗
                                                  (ptsToU64 (ab 0 + 8#64) .full (last - 16#64) ∗
                                                    ⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 8 ∗
                                                    ptsToUninit (ab 0 + 16#64) 64 ∗ Temp16 (ab 0 + 80#64)) ∗ F) ⊢
                                                ptsToU64 (ab 0 + 8#64) .full (last - 16#64) ∗
                                                  ((⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 8 ∗
                                                    ptsToUninit (ab 0 + 16#64) 64 ∗ Temp16 (ab 0 + 80#64)) ∗
                                                  ptsTo first .full (pod16ListBytes left1) ∗
                                                  sentP ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
                                                  ptsTo pivPtr .full (pod16Bytes piv) ∗
                                                  ptsTo (first + BitVec.ofNat 64 (16 * (k + 1))) .full
                                                    (pod16ListBytes right1) ∗ F)) ?_
                                              refine wpIntroOps_store_u64_full (v := pivPtr - 16#64)
                                                (by simp [envGet]) (by simp [envGet, pivPtr]) ?_
                                              prog_term; prog_term
                                              prog_enter; prog_pure_n 2; prog_term; prog_term
                                              have hLLeft1 : left1.length = k := by rw [hPL1.length_eq, hTakeLen]
                                              refine Entails.trans
                                                (by rw [introAlloca_frame_lastSlot]; sep_perm :
                                                  (ptsToU64 (ab 0 + 8#64) .full (pivPtr - 16#64) ∗
                                                    ((⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 8 ∗
                                                      ptsToUninit (ab 0 + 16#64) 64 ∗ Temp16 (ab 0 + 80#64)) ∗
                                                    ptsTo first .full (pod16ListBytes left1) ∗
                                                    sentP ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
                                                    ptsTo pivPtr .full (pod16Bytes piv) ∗
                                                    ptsTo (first + BitVec.ofNat 64 (16 * (k + 1))) .full
                                                      (pod16ListBytes right1) ∗ F)) ⊢
                                                  ptsTo first .full (pod16ListBytes left1) ∗
                                                    sentP ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
                                                    IntroAlloca ab (pivPtr - 16#64) ∗
                                                    (ptsTo pivPtr .full (pod16Bytes piv) ∗
                                                      ptsTo (first + BitVec.ofNat 64 (16 * (k + 1))) .full
                                                        (pod16ListBytes right1) ∗ F)) ?_
                                              refine ih left1 first pivPtr compSlot lmVal leftmost dqSent
                                                sentVal d'
                                                (ptsTo pivPtr .full (pod16Bytes piv) ∗
                                                  ptsTo (first + BitVec.ofNat 64 (16 * (k + 1))) .full
                                                    (pod16ListBytes right1) ∗ F)
                                                (by omega) (by omega) (by omega)
                                                (by rw [hLLeft1]) hLm
                                                (valid_of_perm_o
                                                  (fun x hx => hValid1 x (List.mem_of_mem_take hx)) hPL1)
                                                (fun hlmF => by
                                                  have ⟨hSV, hSL⟩ := hLeftSent hlmF
                                                  exact ⟨hSV, fun x hx => hSL x (hPL1.subset hx)⟩)
                                                ?_ ?_
                                              · intro leftS endSlot hPLS hSLS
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
                                                  (hPost (leftS ++ piv :: right1) endSlot hPermAll hSortAll)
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
                                            -- B63: right NOT sorted. Check doneL
                                            simp only [Bool.false_eq_true, ↓reduceIte,
                                              show (0#64 &&& 1#64 != 0#64) = false by decide]
                                            prog_enter; prog_pure_n 6; prog_term; prog_term
                                            cases doneL with
                                            | true =>
                                              -- B63 -> B3 on right1, preserving lmVal, depth' = d'
                                              simp only [↓reduceIte,
                                                show (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) &&& 1#64 != 0#64) = true by decide]
                                              rw [hPivP16, bv64_depthState_add1 d']
                                              have hR1Len : right1.length = (ys1.drop (k + 1)).length := hPR1.length_eq
                                              have hR1Last : last =
                                                  (first + BitVec.ofNat 64 (16 * (k + 1))) +
                                                    BitVec.ofNat 64 (16 * right1.length) := by
                                                rw [hR1Len]; exact hRightLast
                                              -- When leftmost = true: no sentinel needed; frame piv into F.
                                              -- When leftmost = false: piv at pivPtr = (first + 16*(k+1)) - 16 IS the new sentinel!
                                              cases leftmost with
                                              | true =>
                                                refine Entails.trans (by dsimp only [sentP, ite_true]; sep_perm :
                                                  (ptsTo (first + BitVec.ofNat 64 (16 * (k + 1))) .full (pod16ListBytes right1) ∗
                                                    ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
                                                    ptsTo first .full (pod16ListBytes left1) ∗
                                                    ptsTo pivPtr .full (pod16Bytes piv) ∗
                                                    sentP ∗ IntroAlloca ab (last - 16#64) ∗ F) ⊢
                                                  ptsTo (first + BitVec.ofNat 64 (16 * (k + 1))) .full (pod16ListBytes right1) ∗
                                                    emp ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
                                                    IntroAlloca ab (last - 16#64) ∗
                                                    (ptsTo first .full (pod16ListBytes left1) ∗
                                                      ptsTo pivPtr .full (pod16Bytes piv) ∗ F)) ?_
                                                refine ih right1 (first + BitVec.ofNat 64 (16 * (k + 1))) last
                                                  compSlot lmVal true .full piv d'
                                                  (ptsTo first .full (pod16ListBytes left1) ∗
                                                    ptsTo pivPtr .full (pod16Bytes piv) ∗ F)
                                                  (by rw [hR1Len, List.length_drop]; omega)
                                                  (by omega) (by omega) hR1Last hLm
                                                  (valid_of_perm_o
                                                    (fun x hx => hValid1 x (List.mem_of_mem_drop hx)) hPR1)
                                                  (fun h => nomatch h) ?_ ?_
                                                · intro rightS endSlot hPRS hSRS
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
                                                    (hPost (left1 ++ piv :: rightS) endSlot hPermAll hSortAll)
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
                                                    ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
                                                    ptsTo first .full (pod16ListBytes left1) ∗
                                                    ptsTo pivPtr .full (pod16Bytes piv) ∗
                                                    sentP ∗ IntroAlloca ab (last - 16#64) ∗ F) ⊢
                                                  ptsTo (first + BitVec.ofNat 64 (16 * (k + 1))) .full (pod16ListBytes right1) ∗
                                                    ptsTo ((first + BitVec.ofNat 64 (16 * (k + 1))) - 16#64) .full (pod16Bytes piv) ∗
                                                    ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
                                                    IntroAlloca ab (last - 16#64) ∗
                                                    (ptsTo first .full (pod16ListBytes left1) ∗ sentP ∗ F)) ?_
                                                refine ih right1 (first + BitVec.ofNat 64 (16 * (k + 1))) last
                                                  compSlot lmVal false .full piv d'
                                                  (ptsTo first .full (pod16ListBytes left1) ∗ sentP ∗ F)
                                                  (by rw [hR1Len, List.length_drop]; omega)
                                                  (by omega) (by omega) hR1Last hLm
                                                  (valid_of_perm_o
                                                    (fun x hx => hValid1 x (List.mem_of_mem_drop hx)) hPR1)
                                                  (fun _ => ⟨hPivValid, fun x hx => hRightSent x (hPR1.subset hx)⟩)
                                                  ?_ ?_
                                                · intro rightS endSlot hPRS hSRS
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
                                                    (hPost (left1 ++ piv :: rightS) endSlot hPermAll hSortAll)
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
                                              -- B63 -> B64
                                              simp only [Bool.false_eq_true, ↓reduceIte,
                                                show (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) &&& 1#64 != 0#64) = false by decide]
                                              exact Entails.trans (by sep_perm) (hB64 left1 right1 hPL1 hPR1)
                -- Dispatch from B12: leftmost = true goes straight to B61; leftmost = false goes to B60
                cases leftmost with
                | true =>
                  simp only [↓reduceIte]
                  exact Entails.trans (by sep_perm) hB61
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  -- B60: compare lt sentVal ys[0]
                  have ⟨hSV, hSL⟩ := hSent rfl
                  have h0LtY : 0 < ys.length := by omega
                  have hSentM16 : first + 0xfffffffffffffff0#64 = first - 16#64 := by bv_omega
                  prog_enter; prog_pure_n 2
                  refine Entails.trans (by simp only [sentP, Bool.false_eq_true, ↓reduceIte]; sep_perm :
                    (ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗
                      cmpMem ∗ IntroAlloca ab (last - 16#64) ∗ (sentP ∗ F)) ⊢
                    ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗
                      ptsTo first .full (pod16ListBytes ys) ∗ ptsToU64 compSlot dqComp cmpFn ∗
                      cmpMem ∗ IntroAlloca ab (last - 16#64) ∗ F) ?_
                  refine wpIntroOps_load_elem_lo (a := first - 16#64) (dq := dqSent) (x := sentVal)
                    (by simp [envGet, hSentM16]) ?_
                  prog_pure_n 2
                  refine wpIntroOps_load_elem_hi (a := first - 16#64) (dq := dqSent) (x := sentVal)
                    (by simp [envGet, hSentM16]) ?_
                  refine Entails.trans sep_pull3 ?_
                  refine wpIntroOps_load_u64 (a := compSlot) (dq := dqComp) (v := cmpFn)
                    (by simp [envGet]) ?_
                  refine Entails.trans sep_pull3 ?_
                  refine wpIntroOps_load_pod16_lo (i := 0) h0LtY (by omega) (by simp [envGet]) ?_
                  prog_pure_n 2
                  refine wpIntroOps_load_pod16_hi (i := 0) h0LtY (by omega)
                    (by simp [envGet, bv64_first_add_8_eq_idx0_hi_o]) ?_
                  refine Entails.trans sep_pull4 ?_
                  refine wpIntroOps_callInd_cmp hBase.indCmp (a := sentVal) (b := ys[0]'h0LtY)
                    (by simp [envGet]) (by simp [envGetList, envGet]) hSV
                    (hValidY _ (List.getElem_mem h0LtY)) fun r0 hr0 => ?_
                  prog_pure_n 4; prog_term; prog_term
                  rw [bv64_and1_eq_zero_iff hr0]
                  cases hcEq : lt sentVal (ys[0]'h0LtY) with
                  | true =>
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    exact Entails.trans (by simp only [sentP, Bool.false_eq_true, ↓reduceIte]; sep_perm) hB61
                  | false =>
                    -- B65: call __partition_with_equals_on_left -> B66 -> B2 -> B3 on ys'.drop r
                    simp only [Bool.not_false, ↓reduceIte]
                    prog_enter; prog_pure_n 6
                    refine wpOps_call_erased_rule arm64V4Arch ext _ ab _
                      (spec := V4CallSpec.ofCallSpecExact 3 3 1
                        (stdPartLeftPod16IndSpec lt valid cmpMem dqComp cmpFn ys cmpStack))
                      (F := ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗
                        IntroAlloca ab (last - 16#64) ∗ F)
                      (hDeepExt.partLeft ys) ?_ ?_
                    · simp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdPartLeftPod16IndSpec,
                        CallSpec.fn3, envGetList, envGet, List.getD, List.getElem?_cons_succ,
                        List.getElem?_cons_zero, Option.getD_some, matchGprList, List.map,
                        CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
                      refine Entails.trans (by sep_perm :
                        (cmpMem ∗ ptsTo first .full (pod16ListBytes ys) ∗
                          ptsToU64 compSlot dqComp cmpFn ∗
                          ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗
                          IntroAlloca ab (last - 16#64) ∗ F) ⊢
                        (ptsTo first .full (pod16ListBytes ys) ∗
                          ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ∗
                        (ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗
                          IntroAlloca ab (last - 16#64) ∗ F)) ?_
                      exact sepConj_mono_left _ (pure_sepConj_intro_left
                        ⟨hLastY, by omega, hValidY⟩ (Entails.refl _))
                    · intro plRets
                      simp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdPartLeftPod16IndSpec,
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
                                ys1[r - 1]'hr = ys[0]'h0 ∧ IsPartLeftResult lt ys1 (ys[0]'h0) r)⌝ ∗
                              (ptsTo first .full (pod16ListBytes ys1) ∗
                                ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
                                ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗
                                IntroAlloca ab (last - 16#64) ∗ F))
                            (by sep_perm) ?_
                          refine pure_sepConj_elim_left fun ⟨hr1, hrLe, hrPl, hP1, hPL⟩ => ?_
                          have hPerm1 : ys1.Perm xs := hP1.trans hPermY
                          have hLen1 : ys1.length = xs.length := hPerm1.length_eq
                          have hValid1 : ∀ x ∈ ys1, valid x := valid_of_perm_o hValid hPerm1
                          have ⟨hPivEq, hPartL⟩ := hPL h0LtY (by omega)
                          let piv : Pod16 := ys[0]'h0LtY
                          have hPivValid : valid piv := hValidY _ (List.getElem_mem h0LtY)
                          -- Split ys1 at r - 1 (for sentinel ys1[r - 1] = piv) and r (for ys1.drop r)
                          have hSplit := pod16Array_split3 first .full ys1 (r - 1) (by omega) (by omega)
                          have hRSub : r - 1 + 1 = r := by omega
                          rw [hRSub, hPivEq] at hSplit
                          have hSub16 : first + BitVec.ofNat 64 (16 * r) - 16#64 =
                              first + BitVec.ofNat 64 (16 * (r - 1)) := by
                            rw [show 16 * r = 16 * (r - 1) + 16 by omega]; bv_omega
                          -- B65 -> B66 -> B2 -> B3 on ys1.drop r
                          prog_pure_n 2; prog_term; prog_term
                          prog_enter; prog_pure_n 3; prog_term; prog_term
                          prog_enter; prog_pure_n 2; prog_term; prog_term
                          rw [hrPl, bv64_neg_depthState d']
                          have hRightLast : last =
                              (first + BitVec.ofNat 64 (16 * r)) +
                                BitVec.ofNat 64 (16 * (ys1.drop r).length) := by
                            rw [List.length_drop, hLast, ← hLen1]
                            exact bv64_last_sub_drop_16 first hrLe
                          refine Entails.trans
                            (by rw [hSplit, hSub16]; sep_perm :
                              (ptsTo first .full (pod16ListBytes ys1) ∗
                                ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
                                ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗
                                IntroAlloca ab (last - 16#64) ∗ F) ⊢
                              ptsTo (first + BitVec.ofNat 64 (16 * r)) .full (pod16ListBytes (ys1.drop r)) ∗
                                ptsTo ((first + BitVec.ofNat 64 (16 * r)) - 16#64) .full (pod16Bytes piv) ∗
                                ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
                                IntroAlloca ab (last - 16#64) ∗
                                (ptsTo first .full (pod16ListBytes (ys1.take (r - 1))) ∗
                                  ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗ F)) ?_
                          refine ih (ys1.drop r) (first + BitVec.ofNat 64 (16 * r)) last
                            compSlot 0#64 false .full piv d'
                            (ptsTo first .full (pod16ListBytes (ys1.take (r - 1))) ∗
                              ptsTo (first - 16#64) dqSent (pod16Bytes sentVal) ∗ F)
                            (by rw [List.length_drop]; omega) (by omega) (by omega)
                            hRightLast rfl
                            (fun x hx => hValid1 x (List.mem_of_mem_drop hx))
                            (fun _ => ⟨hPivValid, partLeft_right_sentinel_p16 hord hPartL⟩)
                            ?_ ?_
                          · intro rightS endSlot hPRS hSRS
                            have ⟨hPermAll, hSortAll⟩ := partLeft_join hord hPerm1 hSL hcEq
                              hPartL hPRS hSRS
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
                              (by rw [← hJoin, hSub16]; simp only [Bool.false_eq_true, ↓reduceIte]; sep_perm)
                              (hPost (ys1.take r ++ rightS) endSlot hPermAll hSortAll)
                          · intro rightS hPRS hSRS
                            have ⟨hPermAll, hSortAll⟩ := partLeft_join hord hPerm1 hSL hcEq
                              hPartL hPRS hSRS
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
                              (by rw [← hJoin, hSub16]; simp only [Bool.false_eq_true, ↓reduceIte]; sep_perm)
                              (hTail (ys1.take r ++ rightS) hPermAll hSortAll)
    · -- xs.length < 3: B4 -> (xs.length < 2 -> B103 | xs.length == 2 -> B5 -> B6 -> B73)
      refine entails_ite_false (by rw [hSubLen, bv64_len_sgt2 hLt48]; simp [hGe3]) ?_
      prog_enter; prog_term; prog_term
      by_cases hGe2 : 2 ≤ xs.length
      · refine entails_ite_true (by rw [hSubLen, bv64_len_uge2 hLt48]; simp [hGe2]) ?_
        have hEq2 : xs.length = 2 := by omega
        prog_enter; prog_pure_n 2; prog_term; prog_term
        refine entails_ite_false (by
          rw [hSubLen, bne, bv64_len_eq (by omega) (by omega)]; simp [hEq2]) ?_
        prog_enter; prog_term; prog_term
        refine Entails.trans (by sep_perm :
          (ptsTo first .full (pod16ListBytes xs) ∗ sentP ∗ ptsToU64 compSlot dqComp cmpFn ∗
            cmpMem ∗ IntroAlloca ab (last - 16#64) ∗ F) ⊢
          (ptsTo first .full (pod16ListBytes xs) ∗ ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
            IntroAlloca ab (last - 16#64) ∗ (sentP ∗ F))) ?_
        exact wpIntro_B73_sort2 hord hBase hEq2 hLast hValid fun ys hP hS =>
          Entails.trans (by sep_perm) (hPost ys (last - 16#64) hP hS)
      · refine entails_ite_false (by rw [hSubLen, bv64_len_uge2 hLt48]; simp [hGe2]) ?_
        have hSortSmall : SortedBy lt xs := by
          rcases xs with _ | ⟨x, _ | _⟩
          · simp [SortedBy]
          · exact sortedBy_singleton lt x
          · simp at hGe2
        exact wpIntro_B103 (hPost xs (last - 16#64) (List.Perm.refl xs) hSortSmall)

/-- Whole-function L2 WP for `stdIntrosortPod16Ind_l2` starting at entry block `B0`. -/
private theorem wpFn_stdIntrosortPod16Ind
    {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64}
    {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop} {cmpMem : SepProp}
    {dqComp : Dfrac} {cmpFn : BitVec 64} {cmpStack : Nat}
    {xs : List Pod16} {depth : Nat} {leftmost : Bool} {dqSent : Dfrac} {sentVal : Pod16}
    (hord : StrictWeakOrder lt)
    (hBase : IntrosortIndBaseExt ext ab lt valid cmpMem dqComp cmpFn cmpStack)
    (hDeep : 1 ≤ depth →
      IntrosortIndDeepExt ext (depth - 1) lt valid cmpMem dqComp cmpFn cmpStack)
    (args : List Val) :
    ((V4CallSpec.ofCallSpecExact 0 5 0
        (stdIntrosortPod16IndSpec lt valid cmpMem dqComp cmpFn xs depth leftmost dqSent sentVal cmpStack)).pre args ∗
      allocaRes stdIntrosortPod16Ind_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased ext { tlsBase := 0#64 } stdIntrosortPod16Ind_l2 ab
        (fun rets => |==> (allocaRes stdIntrosortPod16Ind_l2.allocas ab ∗
          (V4CallSpec.ofCallSpecExact 0 5 0
            (stdIntrosortPod16IndSpec lt valid cmpMem dqComp cmpFn xs depth leftmost dqSent sentVal cmpStack)).post args rets))
        (fun rets => |==>
          (V4CallSpec.ofCallSpecExact 0 5 0
            (stdIntrosortPod16IndSpec lt valid cmpMem dqComp cmpFn xs depth leftmost dqSent sentVal cmpStack)).post args rets)
        (fun out _ => onExit out) args := by
  dsimp only [wpFnTerm, V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdIntrosortPod16IndSpec,
    CallSpec.fn5_void]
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
          | int w2 compSlot =>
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
                            lmArg.getLsbD 0 = leftmost ∧ (∀ x ∈ xs, valid x) ∧
                            (leftmost = false → valid sentVal ∧ ∀ x ∈ xs, lt x sentVal = false)⌝ ∗
                          (if leftmost then emp else ptsTo (first - 16#64) dqSent (pod16Bytes sentVal)) ∗
                          ptsTo first .full (pod16ListBytes xs) ∗
                          ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ∗
                          allocaRes stdIntrosortPod16Ind_l2.allocas ab) ⊢
                        ⌜last = first + BitVec.ofNat 64 (16 * xs.length) ∧
                          depthArg = BitVec.ofNat 64 depth ∧ depth < 2 ^ 64 ∧
                          lmArg.getLsbD 0 = leftmost ∧ (∀ x ∈ xs, valid x) ∧
                          (leftmost = false → valid sentVal ∧ ∀ x ∈ xs, lt x sentVal = false)⌝ ∗
                        (allocaRes stdIntrosortPod16Ind_l2.allocas ab ∗
                          ptsTo first .full (pod16ListBytes xs) ∗
                          (if leftmost then emp else ptsTo (first - 16#64) dqSent (pod16Bytes sentVal)) ∗
                          ptsToU64 compSlot dqComp cmpFn ∗ cmpMem)) ?_
                      refine pure_sepConj_elim_left fun ⟨hLast, hDepthArg, hDepth64, hLm, hValid, hSent⟩ => ?_
                      subst hDepthArg
                      -- B0 -> B1 -> B2 -> B3
                      change _ ⊢ wpIntroBlk ext onExit ab _ _ 0 _
                      prog_enter; prog_pure_n 9; prog_term; prog_term
                      prog_enter; prog_pure_n 5
                      refine Entails.trans (sepConj_mono_left _ (allocaRes_intro_split ab)) ?_
                      refine Entails.trans (by sep_perm :
                        ((⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 8 ∗
                          ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 64 ∗
                          Temp16 (ab 0 + 80#64)) ∗
                          ptsTo first .full (pod16ListBytes xs) ∗
                          (if leftmost then emp else ptsTo (first - 16#64) dqSent (pod16Bytes sentVal)) ∗
                          ptsToU64 compSlot dqComp cmpFn ∗ cmpMem) ⊢
                        ptsToUninit (ab 0 + 8#64) 8 ∗
                          ((⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 8 ∗
                            ptsToUninit (ab 0 + 16#64) 64 ∗ Temp16 (ab 0 + 80#64)) ∗
                          ptsTo first .full (pod16ListBytes xs) ∗
                          (if leftmost then emp else ptsTo (first - 16#64) dqSent (pod16Bytes sentVal)) ∗
                          ptsToU64 compSlot dqComp cmpFn ∗ cmpMem)) ?_
                      refine wpIntroOps_store_u64_uninit (a := ab 0 + 8#64) (v := last - 16#64)
                        (by simp [envGet]) (by simp [envGet]) ?_
                      prog_term; prog_term
                      prog_enter; prog_pure_n 2; prog_term; prog_term
                      refine Entails.trans
                        (by rw [introAlloca_frame_lastSlot]; sep_perm :
                          (ptsToU64 (ab 0 + 8#64) .full (last - 16#64) ∗
                            ((⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 8 ∗
                              ptsToUninit (ab 0 + 16#64) 64 ∗ Temp16 (ab 0 + 80#64)) ∗
                            ptsTo first .full (pod16ListBytes xs) ∗
                            (if leftmost then emp else ptsTo (first - 16#64) dqSent (pod16Bytes sentVal)) ∗
                            ptsToU64 compSlot dqComp cmpFn ∗ cmpMem)) ⊢
                          ptsTo first .full (pod16ListBytes xs) ∗
                            (if leftmost then emp else ptsTo (first - 16#64) dqSent (pod16Bytes sentVal)) ∗
                            ptsToU64 compSlot dqComp cmpFn ∗ cmpMem ∗
                            IntroAlloca ab (last - 16#64) ∗ emp) ?_
                      have hLmZ : (BitVec.zeroExtend 64 (BitVec.truncate 32 lmArg)).getLsbD 0 = leftmost := by
                        rw [bv64_zext_trunc32_getLsbD0, hLm]
                      refine wpIntro_B3_loop hord hBase hDeep xs.length
                        xs first last compSlot (BitVec.zeroExtend 64 (BitVec.truncate 32 lmArg))
                        leftmost dqSent sentVal depth emp
                        (Nat.le_refl _) (Nat.le_refl _) hDepth64 hLast hLmZ hValid hSent ?_ ?_
                      · intro ys endSlot hP hS
                        dsimp only [matchGprList]
                        refine Entails.trans
                          (Q := (|==> allocaRes stdIntrosortPod16Ind_l2.allocas ab) ∗
                            (∃ₛ xs' : List Pod16, ⌜xs'.Perm xs ∧ SortedBy lt xs'⌝ ∗
                              (if leftmost then emp else ptsTo (first - 16#64) dqSent (pod16Bytes sentVal)) ∗
                              ptsTo first .full (pod16ListBytes xs') ∗
                              ptsToU64 compSlot dqComp cmpFn ∗ cmpMem)) ?_
                          (bupd_frame_r _ _)
                        refine Entails.trans (Q := IntroAlloca ab endSlot ∗
                            (ptsTo first .full (pod16ListBytes ys) ∗
                              (if leftmost then emp else ptsTo (first - 16#64) dqSent (pod16Bytes sentVal)) ∗
                              ptsToU64 compSlot dqComp cmpFn ∗ cmpMem))
                          (by sep_perm) ?_
                        refine sepConj_mono (allocaRes_of_introAlloca ab endSlot) ?_
                        refine Entails.trans ?_ (sepExists_intro _ ys)
                        exact pure_sepConj_intro_left ⟨hP, hS⟩ (by sep_perm)
                      · intro ys hP hS
                        dsimp only [matchGprList]
                        refine Entails.trans ?_ (bupd_intro _)
                        refine Entails.trans ?_ (sepExists_intro _ ys)
                        exact pure_sepConj_intro_left ⟨hP, hS⟩ (by sep_perm)

/-! ## 3. Cert 1/2 Tail-Alloca Bridge & Depth-Indexed `FnSpecAt` Induction -/

private theorem introsort_canon_id :
    stdIntrosortPod16IndCanonAtom.id = canonStdIntrosortPod16IndId := rfl

private theorem stdIntrosortPod16Ind_l1_noTls :
    fnUsesTlsBase stdIntrosortPod16Ind_l1 = false := by decide

private theorem stdIntrosortPod16Ind_l1_allocas_eq :
    stdIntrosortPod16Ind_l2.allocas = stdIntrosortPod16Ind_l1.allocas := by decide

private theorem stdIntrosortPod16Ind_l1_no_tailCall_nonTail :
    stdIntrosortPod16Ind_l1.blocks.all (fun b =>
      match b.term with
      | .tailCall sym _ _ => sym == 4 || sym == 5 || sym == 7
      | _ => true) = true := by decide

private theorem stdIntrosortPod16Ind_l1_no_call_tail :
    stdIntrosortPod16Ind_l1.blocks.all (fun b =>
      b.ops.all fun
      | .call sym _ _ => !(sym == 4 || sym == 5 || sym == 7)
      | _ => true) = true := by decide

private theorem stdIntrosortPod16Ind_ccTable_lookup_0 :
    stdIntrosortPod16Ind_ccTable.lookup 0 = some (aapcs64CallConv 5 0 0 0 false) := by decide
private theorem stdIntrosortPod16Ind_ccTable_lookup_1 :
    stdIntrosortPod16Ind_ccTable.lookup 1 = some (aapcs64CallConv 4 1 0 0 false) := by decide
private theorem stdIntrosortPod16Ind_ccTable_lookup_2 :
    stdIntrosortPod16Ind_ccTable.lookup 2 = some (aapcs64CallConv 3 2 0 0 false) := by decide
private theorem stdIntrosortPod16Ind_ccTable_lookup_3 :
    stdIntrosortPod16Ind_ccTable.lookup 3 = some (aapcs64CallConv 3 1 0 0 false) := by decide
private theorem stdIntrosortPod16Ind_ccTable_lookup_4 :
    stdIntrosortPod16Ind_ccTable.lookup 4 = some (aapcs64CallConv 5 0 0 0 false) := by decide
private theorem stdIntrosortPod16Ind_ccTable_lookup_5 :
    stdIntrosortPod16Ind_ccTable.lookup 5 = some (aapcs64CallConv 6 0 0 0 false) := by decide
private theorem stdIntrosortPod16Ind_ccTable_lookup_6 :
    stdIntrosortPod16Ind_ccTable.lookup 6 = some (aapcs64CallConv 4 0 0 0 false) := by decide
private theorem stdIntrosortPod16Ind_ccTable_lookup_7 :
    stdIntrosortPod16Ind_ccTable.lookup 7 = some (aapcs64CallConv 3 0 0 0 false) := by decide

private theorem stdIntrosortPod16Ind_hints_frameSize :
    stdIntrosortPod16Ind_hints.frameSize = 192 := rfl

private theorem fnSpecAt_ofCallSpecExact_mono {onExit : ProcessOutcome → Prop}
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

/-- Build the `ab`-dependent `Arm64EnvCtx` for `__introsort` at recursion depth `depth`:
    at `depth = 0` only base callees (`indCmp`, `sort4`, `sort5`, `siftDown`, `sortHeap`) are
    inhabited; at `depth = d' + 1` all 8 callees including recursive `__introsort` (`d'' ≤ d'`)
    are inhabited. -/
private def mkIntroEnvCtx
    (symAddr : SymId → BitVec 64)
    (lt : Pod16 → Pod16 → Bool) (valid : Pod16 → Prop) (cmpMem : SepProp)
    (dqComp : Dfrac) (cmpFn : BitVec 64) (cmpStack depth : Nat)
    (ab : AllocaId → BitVec 64) : Arm64EnvCtx :=
  { symAddr := symAddr
    callConvs := stdIntrosortPod16Ind_ccTable
    calls := fun sym cc spec =>
      (sym = 4 ∧ cc = 5 ∧ ∃ a0 a1 a2 a3 a4,
        spec = V4CallSpec.withTailAlloca stdIntrosortPod16Ind_l2.allocas ab
          (V4CallSpec.ofCallSpecExact 5 6 0
            (stdSort5Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 a4 cmpStack))) ∨
      (sym = 5 ∧ cc = 4 ∧ ∃ a0 a1 a2 a3,
        spec = V4CallSpec.withTailAlloca stdIntrosortPod16Ind_l2.allocas ab
          (V4CallSpec.ofCallSpecExact 4 5 0
            (stdSort4Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 cmpStack))) ∨
      (sym = 6 ∧ cc = 6 ∧ ∃ ys startIdx,
        spec = V4CallSpec.ofCallSpecExact 6 4 0
          (stdSiftDownPod16IndSpec lt valid cmpMem dqComp cmpFn ys startIdx cmpStack)) ∨
      (sym = 7 ∧ cc = 7 ∧ ∃ ys,
        spec = V4CallSpec.withTailAlloca stdIntrosortPod16Ind_l2.allocas ab
          (V4CallSpec.ofCallSpecExact 7 3 0
            (stdSortHeapPod16IndSpec lt valid cmpMem dqComp cmpFn ys cmpStack))) ∨
      (1 ≤ depth ∧ (
        (sym = 0 ∧ cc = 2 ∧ ∃ ys,
          spec = V4CallSpec.ofCallSpecExact 2 3 2
            (stdPartRightPod16IndSpec lt valid cmpMem dqComp cmpFn ys cmpStack)) ∨
        (sym = 1 ∧ cc = 3 ∧ ∃ ys,
          spec = V4CallSpec.ofCallSpecExact 3 3 1
            (stdInsSortIncPod16IndSpec lt valid cmpMem dqComp cmpFn ys cmpStack)) ∨
        (sym = 2 ∧ cc = 4 ∧ ∃ ys d' lm' dqS' sV', d' ≤ depth - 1 ∧
          spec = V4CallSpec.ofCallSpecExact 4 5 0
            (stdIntrosortPod16IndSpec lt valid cmpMem dqComp cmpFn ys d' lm' dqS' sV' cmpStack)) ∨
        (sym = 3 ∧ cc = 3 ∧ ∃ ys,
          spec = V4CallSpec.ofCallSpecExact 3 3 1
            (stdPartLeftPod16IndSpec lt valid cmpMem dqComp cmpFn ys cmpStack))))
    callsInd := fun pc cc spec =>
      pc = cmpFn ∧ cc = 1 ∧ spec = pod16IndCmpV4Spec 1 lt valid cmpMem cmpStack }

private theorem mkIntroEnvCtx_base
    (symAddr : SymId → BitVec 64)
    (lt : Pod16 → Pod16 → Bool) (valid : Pod16 → Prop) (cmpMem : SepProp)
    (dqComp : Dfrac) (cmpFn : BitVec 64) (cmpStack depth : Nat)
    (ab : AllocaId → BitVec 64) :
    IntrosortIndBaseExt (mkIntroEnvCtx symAddr lt valid cmpMem dqComp cmpFn cmpStack depth ab)
      ab lt valid cmpMem dqComp cmpFn cmpStack := by
  refine ⟨⟨rfl, rfl, rfl⟩,
    fun a0 a1 a2 a3 a4 => Or.inl ⟨rfl, rfl, a0, a1, a2, a3, a4, rfl⟩,
    fun a0 a1 a2 a3 => Or.inr (Or.inl ⟨rfl, rfl, a0, a1, a2, a3, rfl⟩),
    fun ys s => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ys, s, rfl⟩)),
    fun ys => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ys, rfl⟩)))⟩

private theorem mkIntroEnvCtx_deep
    (symAddr : SymId → BitVec 64)
    (lt : Pod16 → Pod16 → Bool) (valid : Pod16 → Prop) (cmpMem : SepProp)
    (dqComp : Dfrac) (cmpFn : BitVec 64) (cmpStack depth : Nat)
    (ab : AllocaId → BitVec 64) (hd : 1 ≤ depth) :
    IntrosortIndDeepExt (mkIntroEnvCtx symAddr lt valid cmpMem dqComp cmpFn cmpStack depth ab)
      (depth - 1) lt valid cmpMem dqComp cmpFn cmpStack := by
  refine ⟨
    fun ys => Or.inr (Or.inr (Or.inr (Or.inr ⟨hd, Or.inl ⟨rfl, rfl, ys, rfl⟩⟩))),
    fun ys => Or.inr (Or.inr (Or.inr (Or.inr ⟨hd, Or.inr (Or.inl ⟨rfl, rfl, ys, rfl⟩)⟩))),
    fun ys => Or.inr (Or.inr (Or.inr (Or.inr ⟨hd, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ys, rfl⟩))⟩))),
    fun ys d' lm' dqS' sV' hd' =>
      Or.inr (Or.inr (Or.inr (Or.inr ⟨hd, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ys, d', lm', dqS', sV', hd', rfl⟩))⟩)))⟩

/-- Core placement-generic `FnSpecAt` proof for `std::__1::__introsort` by strong induction on
    `depth`. -/
private theorem libcxx_std_introsort_pod16_ind_fnSpecAt_core
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {lt : Pod16 → Pod16 → Bool} (hord : StrictWeakOrder lt)
    (valid : Pod16 → Prop) (cmpMem : SepProp) (dqComp : Dfrac) (cmpFn : BitVec 64)
    (cmpStack : Nat)
    (introsortSym sort4Sym sort5Sym partLeftSym partRightSym insSortIncSym siftDownSym sortHeapSym : String)
    {real : CodeAtom}
    (hBytes : real.bytes = stdIntrosortPod16IndCanonAtom.bytes)
    (hRels : real.relocs = stdIntrosortPod16IndCanonAtom.relocs.map
      (remapReloc0 (sortIdMap1 canonStdIntrosortPod16IndId real.id)
        (pod16IndSymMap introsortSym sort4Sym sort5Sym partLeftSym partRightSym
          insSortIncSym siftDownSym sortHeapSym)))
    (hAlign : Nat.max real.align 4 % 4 = 0)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hSelfAddr : pl.symAddr introsortSym = pl.atomAddr real.id)
    (hWeakIntro : pl.isUndefWeakTarget (.sym introsortSym true) = false)
    (hWeakSort4 : pl.isUndefWeakTarget (.sym sort4Sym true) = false)
    (hWeakSort5 : pl.isUndefWeakTarget (.sym sort5Sym true) = false)
    (hWeakPartLeft : pl.isUndefWeakTarget (.sym partLeftSym true) = false)
    (hWeakPartRight : pl.isUndefWeakTarget (.sym partRightSym true) = false)
    (hWeakInsSortInc : pl.isUndefWeakTarget (.sym insSortIncSym true) = false)
    (hWeakSiftDown : pl.isUndefWeakTarget (.sym siftDownSym true) = false)
    (hWeakSortHeap : pl.isUndefWeakTarget (.sym sortHeapSym true) = false)
    (hCmp : ctx ⊢ FnSpecAt onExit cmpFn (pod16IndCmpSpec lt valid cmpMem cmpStack))
    (hSort4 : ∀ a0 a1 a2 a3,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort4Sym)
        (stdSort4Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 cmpStack))
    (hSort5 : ∀ a0 a1 a2 a3 a4,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort5Sym)
        (stdSort5Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 a4 cmpStack))
    (hPartLeft : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr partLeftSym)
        (stdPartLeftPod16IndSpec lt valid cmpMem dqComp cmpFn ys cmpStack))
    (hPartRight : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr partRightSym)
        (stdPartRightPod16IndSpec lt valid cmpMem dqComp cmpFn ys cmpStack))
    (hInsSortInc : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr insSortIncSym)
        (stdInsSortIncPod16IndSpec lt valid cmpMem dqComp cmpFn ys cmpStack))
    (hSiftDown : ∀ ys startIdx,
      ctx ⊢ FnSpecAt onExit (pl.symAddr siftDownSym)
        (stdSiftDownPod16IndSpec lt valid cmpMem dqComp cmpFn ys startIdx cmpStack))
    (hSortHeap : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sortHeapSym)
        (stdSortHeapPod16IndSpec lt valid cmpMem dqComp cmpFn ys cmpStack))
    (maxD : Nat) :
    ∀ (depth : Nat) (xs : List Pod16) (leftmost : Bool) (dqSent : Dfrac) (sentVal : Pod16),
      depth ≤ maxD →
      ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
        (stdIntrosortPod16IndSpec lt valid cmpMem dqComp cmpFn xs depth leftmost dqSent sentVal cmpStack) := by
  let idMap := sortIdMap1 canonStdIntrosortPod16IndId real.id
  let symMap := pod16IndSymMap introsortSym sort4Sym sort5Sym partLeftSym partRightSym
    insSortIncSym siftDownSym sortHeapSym
  let pl' := pullPlacement0 pl idMap symMap
  have hCode' : ctx ⊢ CodeAtomLoaded stdIntrosortPod16IndCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_retag0_match
      (by rw [introsort_canon_id]; simp [idMap, sortIdMap1]) rfl hAlign hBytes hRels (by decide))
  have hVen' : ctx ⊢ AtomVeneersLoaded stdIntrosortPod16IndCanonAtom pl' :=
    Entails.trans hVen (atomVeneersLoaded_of_retag0
      (by rw [introsort_canon_id]; simp [idMap, sortIdMap1]) hRels)
  have hAtomAddr : pl'.atomAddr stdIntrosortPod16IndCanonAtom.id = pl.atomAddr real.id := by
    simp [pl', pullPlacement0, introsort_canon_id, idMap, sortIdMap1]
  have hResolve : ∀ s : String,
      pl'.resolveTarget (.sym s true) 0 = pl.symAddr (symMap s) := by
    intro s
    simp [pl', pullPlacement0, LinkPlacement.resolveTarget]
  have hWeakMap : ∀ s : String,
      pl'.isUndefWeakTarget (.sym s true) = pl.isUndefWeakTarget (.sym (symMap s) true) := by
    intro s
    simp [pl', pullPlacement0, LinkPlacement.isUndefWeakTarget]
  have hMapIntro : symMap "__libcxx_pod16_ind_introsort" = introsortSym := rfl
  have hMapSort4 : symMap "__libcxx_pod16_ind_sort4" = sort4Sym := rfl
  have hMapSort5 : symMap "__libcxx_pod16_ind_sort5" = sort5Sym := rfl
  have hMapPartLeft : symMap "__libcxx_pod16_ind_part_left" = partLeftSym := rfl
  have hMapPartRight : symMap "__libcxx_pod16_ind_part_right" = partRightSym := rfl
  have hMapInsSortInc : symMap "__libcxx_pod16_ind_ins_sort_inc" = insSortIncSym := rfl
  have hMapSiftDown : symMap "__libcxx_pod16_ind_sift_down" = siftDownSym := rfl
  have hMapSortHeap : symMap "__libcxx_pod16_ind_sort_heap" = sortHeapSym := rfl
  have hSymAddrFn : SymId → BitVec 64 := fun _ => pl.atomAddr real.id
  have hPersL : arm64V4Arch.logic.Persistent ctx := ⟨SepPersistent.persistent⟩
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx hPersL
      stdIntrosortPod16Ind_l2 stdIntrosortPod16Ind_l1 :=
    L2.raiseFn_refines_term arm64V4Arch .erased ctx hPersL
      stdIntrosortPod16Ind_l1 L2.L2Hints.default
      (fun _ _ h => by cases h) (fun _ _ h => by simp [L2.L2Hints.default, L2.rawTableLookup] at h)
  induction maxD with
  | zero =>
    intro depth xs leftmost dqSent sentVal hdLe
    have hd0 : depth = 0 := by omega
    subst hd0
    let maxCS : Nat := 400 + cmpStack
    let envCtx := mkIntroEnvCtx hSymAddrFn lt valid cmpMem dqComp cmpFn cmpStack 0
    let calleeStack : Arm64AtomCalleeDesc → Nat := fun d =>
      if d.sym == 4 then 320 + cmpStack
      else if d.sym == 5 then 192 + cmpStack
      else if d.sym == 6 then 96 + cmpStack
      else if d.sym == 7 then 112 + cmpStack
      else 0
    have hLowerL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailAlloca onExit
      stdIntrosortPod16IndCanonAtom pl' ctx stdIntrosortPod16Ind_ccTable
      (aapcs64CallConv 5 0 0 0 false) stdIntrosortPod16Ind_hints stdIntrosortPod16Ind_l1
      envCtx maxCS calleeStack (fun _ => cmpStack)
      stdIntrosortPod16Ind_ccTable_lookup_0 (fun _ h => h) stdIntrosortPod16Ind_l1_noTls
      hCode' hVen' stdIntrosortPod16Ind_atom_ok
      (by
        intro d hd _
        simp only [stdIntrosortPod16Ind_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [calleeStack, maxCS] <;> omega)
      (by
        intro d hd _
        simp only [stdIntrosortPod16Ind_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [calleeStack, maxCS, stdIntrosortPod16Ind_hints_frameSize] <;> omega)
      (by
        intro d hd
        have hNotTail : d.isTail = false := by
          revert d hd; decide
        rw [hNotTail]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      (by
        intro ab desc calleeCc sig spec _ hHasCall hMem hLk hSig hCall
        simp only [stdIntrosortPod16Ind_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
        · rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
        · rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
        · rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
        · rcases hHasCall with ⟨b, hb, av, hop⟩
          have h1 := List.all_eq_true.mp (List.all_eq_true.mp stdIntrosortPod16Ind_l1_no_call_tail b hb)
            (.call 4 5 av) hop
          simp at h1
        · rcases hHasCall with ⟨b, hb, av, hop⟩
          have h1 := List.all_eq_true.mp (List.all_eq_true.mp stdIntrosortPod16Ind_l1_no_call_tail b hb)
            (.call 5 4 av) hop
          simp at h1
        · rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, ys, startIdx, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
          all_goals try simp at h
          rw [stdIntrosortPod16Ind_ccTable_lookup_6] at hLk; cases hLk
          refine ⟨by rw [hWeakMap, hMapSiftDown]; exact hWeakSiftDown, ?_⟩
          rw [hResolve, hMapSiftDown]
          exact fnSpecAt_ofCallSpecExact_mono rfl hSig rfl (by simp [calleeStack]) (hSiftDown ys startIdx)
        · rcases hHasCall with ⟨b, hb, av, hop⟩
          have h1 := List.all_eq_true.mp (List.all_eq_true.mp stdIntrosortPod16Ind_l1_no_call_tail b hb)
            (.call 7 7 av) hop
          simp at h1)
      (by
        intro ab desc calleeCc sig spec _ hHasTail hMem hLk hSig hCall
        simp only [stdIntrosortPod16Ind_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
        · rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
        · rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
        · rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
        · rcases hCall with ⟨_, _, a0, a1, a2, a3, a4, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          all_goals try simp at h
          rw [stdIntrosortPod16Ind_ccTable_lookup_5] at hLk; cases hLk
          refine ⟨V4CallSpec.ofCallSpecExact 5 6 0
              (stdSort5Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 a4 cmpStack),
            fun args => by rw [← stdIntrosortPod16Ind_l1_allocas_eq]; exact bupd_frame_r _ _,
            fun _ _ => Entails.refl _,
            by rw [hWeakMap, hMapSort5]; exact hWeakSort5, ?_⟩
          rw [hResolve, hMapSort5]
          exact fnSpecAt_ofCallSpecExact_mono rfl hSig rfl (by simp [calleeStack]) (hSort5 a0 a1 a2 a3 a4)
        · rcases hCall with ⟨h, _⟩ | ⟨_, _, a0, a1, a2, a3, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          all_goals try simp at h
          rw [stdIntrosortPod16Ind_ccTable_lookup_4] at hLk; cases hLk
          refine ⟨V4CallSpec.ofCallSpecExact 4 5 0
              (stdSort4Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 cmpStack),
            fun args => by rw [← stdIntrosortPod16Ind_l1_allocas_eq]; exact bupd_frame_r _ _,
            fun _ _ => Entails.refl _,
            by rw [hWeakMap, hMapSort4]; exact hWeakSort4, ?_⟩
          rw [hResolve, hMapSort4]
          exact fnSpecAt_ofCallSpecExact_mono rfl hSig rfl (by simp [calleeStack]) (hSort4 a0 a1 a2 a3)
        · rcases hHasTail with ⟨b, hb, av, ht⟩
          have h1 := List.all_eq_true.mp stdIntrosortPod16Ind_l1_no_tailCall_nonTail b hb
          rw [ht] at h1; simp at h1
        · rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, ys, rfl⟩ | ⟨h, _⟩
          all_goals try simp at h
          rw [stdIntrosortPod16Ind_ccTable_lookup_7] at hLk; cases hLk
          refine ⟨V4CallSpec.ofCallSpecExact 7 3 0
              (stdSortHeapPod16IndSpec lt valid cmpMem dqComp cmpFn ys cmpStack),
            fun args => by rw [← stdIntrosortPod16Ind_l1_allocas_eq]; exact bupd_frame_r _ _,
            fun _ _ => Entails.refl _,
            by rw [hWeakMap, hMapSortHeap]; exact hWeakSortHeap, ?_⟩
          rw [hResolve, hMapSortHeap]
          exact fnSpecAt_ofCallSpecExact_mono rfl hSig rfl (by simp [calleeStack]) (hSortHeap ys))
      (hIndCalls := by
        intro ab desc calleeCc targetPc spec _ hMem hLk hInd
        rcases hInd with ⟨rfl, hcc1, rfl⟩
        rw [hcc1, stdIntrosortPod16Ind_ccTable_lookup_1] at hLk; cases hLk
        have hFl : desc.flavor = .sysv := by revert desc hMem; decide
        rw [hFl]
        refine ⟨CallSig.c 4 1 cmpStack .sysv, callConvToCallSig?_aapcs64C 4 1 cmpStack .sysv (by omega) (by omega), ?_⟩
        exact fnSpecAt_ofCallSpecExact (ccId := 1) (nArgs := 4) (nRets := 1)
          (sn := cmpStack) rfl (Nat.le_refl _) hCmp)
    have hLowerL2 := Arm64AbiLowerSoundTermNoTpidrWithTailAlloca.of_refines
      stdIntrosortPod16Ind_l1_allocas_eq (Entails.refl ctx) hRef hLowerL1
    rw [hAtomAddr, stdIntrosortPod16Ind_hints_frameSize] at hLowerL2
    have hAbi := abiCallOk_of_abiLowerSoundTermNoTpidrWithTailAlloca
      (spec := V4CallSpec.ofCallSpecExact 0 5 0
        (stdIntrosortPod16IndSpec lt valid cmpMem dqComp cmpFn xs 0 leftmost dqSent sentVal cmpStack))
      hLowerL2
      (fun args ab _ => wpFn_stdIntrosortPod16Ind hord
        (mkIntroEnvCtx_base hSymAddrFn lt valid cmpMem dqComp cmpFn cmpStack 0 ab)
        (fun h => by omega) args)
    exact fnSpecAt_of_abiCallOk_ofCallSpecExact (ccId := 0) (nArgs := 5) (nRets := 0)
      (sn := pod16IndIntrosortStack 0 cmpStack) rfl (by simp [pod16IndIntrosortStack, maxCS]; omega) hAbi
  | succ d' ih =>
    intro depth xs leftmost dqSent sentVal hdLe
    by_cases hLePrev : depth ≤ d'
    · exact ih depth xs leftmost dqSent sentVal hLePrev
    · have hdEq : depth = d' + 1 := by omega
      subst hdEq
      let maxCS : Nat := 592 + 192 * d' + cmpStack
      let envCtx := mkIntroEnvCtx hSymAddrFn lt valid cmpMem dqComp cmpFn cmpStack (d' + 1)
      let calleeStack : Arm64AtomCalleeDesc → Nat := fun d =>
        if d.sym == 0 then 96 + cmpStack
        else if d.sym == 1 then 592 + cmpStack
        else if d.sym == 2 then 592 + 192 * d' + cmpStack
        else if d.sym == 3 then 80 + cmpStack
        else if d.sym == 4 then 320 + cmpStack
        else if d.sym == 5 then 192 + cmpStack
        else if d.sym == 6 then 96 + cmpStack
        else if d.sym == 7 then 112 + cmpStack
        else 0
      have hLowerL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailAlloca onExit
        stdIntrosortPod16IndCanonAtom pl' ctx stdIntrosortPod16Ind_ccTable
        (aapcs64CallConv 5 0 0 0 false) stdIntrosortPod16Ind_hints stdIntrosortPod16Ind_l1
        envCtx maxCS calleeStack (fun _ => cmpStack)
        stdIntrosortPod16Ind_ccTable_lookup_0 (fun _ h => h) stdIntrosortPod16Ind_l1_noTls
        hCode' hVen' stdIntrosortPod16Ind_atom_ok
        (by
          intro d hd _
          simp only [stdIntrosortPod16Ind_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [calleeStack, maxCS] <;> omega)
        (by
          intro d hd _
          simp only [stdIntrosortPod16Ind_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [calleeStack, maxCS, stdIntrosortPod16Ind_hints_frameSize] <;> omega)
        (by
          intro d hd
          have hNotTail : d.isTail = false := by revert d hd; decide
          rw [hNotTail]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
        (by
          intro ab desc calleeCc sig spec _ hHasCall hMem hLk hSig hCall
          simp only [stdIntrosortPod16Ind_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · -- sym 0: part_right
            rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hC⟩
            all_goals try simp at h
            rcases hC with ⟨_, _, ys, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
            all_goals try simp at h
            rw [stdIntrosortPod16Ind_ccTable_lookup_2] at hLk; cases hLk
            refine ⟨by rw [hWeakMap, hMapPartRight]; exact hWeakPartRight, ?_⟩
            rw [hResolve, hMapPartRight]
            exact fnSpecAt_ofCallSpecExact_mono rfl hSig rfl (by simp [calleeStack]) (hPartRight ys)
          · -- sym 1: ins_sort_inc
            rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hC⟩
            all_goals try simp at h
            rcases hC with ⟨h, _⟩ | ⟨_, _, ys, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
            all_goals try simp at h
            rw [stdIntrosortPod16Ind_ccTable_lookup_3] at hLk; cases hLk
            refine ⟨by rw [hWeakMap, hMapInsSortInc]; exact hWeakInsSortInc, ?_⟩
            rw [hResolve, hMapInsSortInc]
            exact fnSpecAt_ofCallSpecExact_mono rfl hSig rfl (by simp [calleeStack]) (hInsSortInc ys)
          · -- sym 2: recursive introsort (d'' ≤ d')
            rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hC⟩
            all_goals try simp at h
            rcases hC with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, ys, d'', lm'', dqS'', sV'', hd'', rfl⟩ | ⟨h, _⟩
            all_goals try simp at h
            rw [stdIntrosortPod16Ind_ccTable_lookup_4] at hLk; cases hLk
            refine ⟨by rw [hWeakMap, hMapIntro]; exact hWeakIntro, ?_⟩
            rw [hResolve, hMapIntro, hSelfAddr]
            exact fnSpecAt_ofCallSpecExact_mono rfl hSig rfl
              (by simp [calleeStack, pod16IndIntrosortStack]; omega)
              (ih d'' ys lm'' dqS'' sV'' (by omega))
          · -- sym 3: part_left
            rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hC⟩
            all_goals try simp at h
            rcases hC with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, ys, rfl⟩
            all_goals try simp at h
            rw [stdIntrosortPod16Ind_ccTable_lookup_3] at hLk; cases hLk
            refine ⟨by rw [hWeakMap, hMapPartLeft]; exact hWeakPartLeft, ?_⟩
            rw [hResolve, hMapPartLeft]
            exact fnSpecAt_ofCallSpecExact_mono rfl hSig rfl (by simp [calleeStack]) (hPartLeft ys)
          · rcases hHasCall with ⟨b, hb, av, hop⟩
            have h1 := List.all_eq_true.mp (List.all_eq_true.mp stdIntrosortPod16Ind_l1_no_call_tail b hb)
              (.call 4 5 av) hop
            simp at h1
          · rcases hHasCall with ⟨b, hb, av, hop⟩
            have h1 := List.all_eq_true.mp (List.all_eq_true.mp stdIntrosortPod16Ind_l1_no_call_tail b hb)
              (.call 5 4 av) hop
            simp at h1
          · -- sym 6: sift_down
            rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, ys, startIdx, rfl⟩ | ⟨h, _⟩ | ⟨_, hC⟩
            all_goals try simp at h
            · rw [stdIntrosortPod16Ind_ccTable_lookup_6] at hLk; cases hLk
              refine ⟨by rw [hWeakMap, hMapSiftDown]; exact hWeakSiftDown, ?_⟩
              rw [hResolve, hMapSiftDown]
              exact fnSpecAt_ofCallSpecExact_mono rfl hSig rfl (by simp [calleeStack]) (hSiftDown ys startIdx)
            · rcases hC with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
          · rcases hHasCall with ⟨b, hb, av, hop⟩
            have h1 := List.all_eq_true.mp (List.all_eq_true.mp stdIntrosortPod16Ind_l1_no_call_tail b hb)
              (.call 7 7 av) hop
            simp at h1)
        (by
          intro ab desc calleeCc sig spec _ hHasTail hMem hLk hSig hCall
          simp only [stdIntrosortPod16Ind_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rcases hHasTail with ⟨b, hb, av, ht⟩
            have h1 := List.all_eq_true.mp stdIntrosortPod16Ind_l1_no_tailCall_nonTail b hb
            rw [ht] at h1; simp at h1
          · rcases hHasTail with ⟨b, hb, av, ht⟩
            have h1 := List.all_eq_true.mp stdIntrosortPod16Ind_l1_no_tailCall_nonTail b hb
            rw [ht] at h1; simp at h1
          · rcases hHasTail with ⟨b, hb, av, ht⟩
            have h1 := List.all_eq_true.mp stdIntrosortPod16Ind_l1_no_tailCall_nonTail b hb
            rw [ht] at h1; simp at h1
          · rcases hHasTail with ⟨b, hb, av, ht⟩
            have h1 := List.all_eq_true.mp stdIntrosortPod16Ind_l1_no_tailCall_nonTail b hb
            rw [ht] at h1; simp at h1
          · rcases hCall with ⟨_, _, a0, a1, a2, a3, a4, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hC⟩
            all_goals try simp at h
            · rw [stdIntrosortPod16Ind_ccTable_lookup_5] at hLk; cases hLk
              refine ⟨V4CallSpec.ofCallSpecExact 5 6 0
                  (stdSort5Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 a4 cmpStack),
                fun args => by rw [← stdIntrosortPod16Ind_l1_allocas_eq]; exact bupd_frame_r _ _,
                fun _ _ => Entails.refl _,
                by rw [hWeakMap, hMapSort5]; exact hWeakSort5, ?_⟩
              rw [hResolve, hMapSort5]
              exact fnSpecAt_ofCallSpecExact_mono rfl hSig rfl (by simp [calleeStack]) (hSort5 a0 a1 a2 a3 a4)
            · rcases hC with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
          · rcases hCall with ⟨h, _⟩ | ⟨_, _, a0, a1, a2, a3, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hC⟩
            all_goals try simp at h
            · rw [stdIntrosortPod16Ind_ccTable_lookup_4] at hLk; cases hLk
              refine ⟨V4CallSpec.ofCallSpecExact 4 5 0
                  (stdSort4Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 cmpStack),
                fun args => by rw [← stdIntrosortPod16Ind_l1_allocas_eq]; exact bupd_frame_r _ _,
                fun _ _ => Entails.refl _,
                by rw [hWeakMap, hMapSort4]; exact hWeakSort4, ?_⟩
              rw [hResolve, hMapSort4]
              exact fnSpecAt_ofCallSpecExact_mono rfl hSig rfl (by simp [calleeStack]) (hSort4 a0 a1 a2 a3)
            · rcases hC with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
          · rcases hHasTail with ⟨b, hb, av, ht⟩
            have h1 := List.all_eq_true.mp stdIntrosortPod16Ind_l1_no_tailCall_nonTail b hb
            rw [ht] at h1; simp at h1
          · rcases hCall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, ys, rfl⟩ | ⟨_, hC⟩
            all_goals try simp at h
            · rw [stdIntrosortPod16Ind_ccTable_lookup_7] at hLk; cases hLk
              refine ⟨V4CallSpec.ofCallSpecExact 7 3 0
                  (stdSortHeapPod16IndSpec lt valid cmpMem dqComp cmpFn ys cmpStack),
                fun args => by rw [← stdIntrosortPod16Ind_l1_allocas_eq]; exact bupd_frame_r _ _,
                fun _ _ => Entails.refl _,
                by rw [hWeakMap, hMapSortHeap]; exact hWeakSortHeap, ?_⟩
              rw [hResolve, hMapSortHeap]
              exact fnSpecAt_ofCallSpecExact_mono rfl hSig rfl (by simp [calleeStack]) (hSortHeap ys)
            · rcases hC with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h)
        (hIndCalls := by
          intro ab desc calleeCc targetPc spec _ hMem hLk hInd
          rcases hInd with ⟨rfl, hcc1, rfl⟩
          rw [hcc1, stdIntrosortPod16Ind_ccTable_lookup_1] at hLk; cases hLk
          have hFl : desc.flavor = .sysv := by revert desc hMem; decide
          rw [hFl]
          refine ⟨CallSig.c 4 1 cmpStack .sysv, callConvToCallSig?_aapcs64C 4 1 cmpStack .sysv (by omega) (by omega), ?_⟩
          exact fnSpecAt_ofCallSpecExact (ccId := 1) (nArgs := 4) (nRets := 1)
            (sn := cmpStack) rfl (Nat.le_refl _) hCmp)
      have hLowerL2 := Arm64AbiLowerSoundTermNoTpidrWithTailAlloca.of_refines
        stdIntrosortPod16Ind_l1_allocas_eq (Entails.refl ctx) hRef hLowerL1
      rw [hAtomAddr, stdIntrosortPod16Ind_hints_frameSize] at hLowerL2
      have hAbi := abiCallOk_of_abiLowerSoundTermNoTpidrWithTailAlloca
        (spec := V4CallSpec.ofCallSpecExact 0 5 0
          (stdIntrosortPod16IndSpec lt valid cmpMem dqComp cmpFn xs (d' + 1) leftmost dqSent sentVal cmpStack))
        hLowerL2
        (fun args ab _ => wpFn_stdIntrosortPod16Ind hord
          (mkIntroEnvCtx_base hSymAddrFn lt valid cmpMem dqComp cmpFn cmpStack (d' + 1) ab)
          (fun hd => mkIntroEnvCtx_deep hSymAddrFn lt valid cmpMem dqComp cmpFn cmpStack (d' + 1) ab hd)
          args)
      exact fnSpecAt_of_abiCallOk_ofCallSpecExact (ccId := 0) (nArgs := 5) (nRets := 0)
        (sn := pod16IndIntrosortStack (d' + 1) cmpStack) rfl
        (by simp [pod16IndIntrosortStack, maxCS]; omega) hAbi

/-! ## 4. Exported Matchers, `FnSpecAt`, & `AbiCallOk` Theorems -/

/-- Decidable (`by decide`) matcher for `std::__1::__introsort<..., bool (*&)(T, T), T*, false>`
    parameterized by arbitrary downstream mangled symbol names for itself and its 7 callees. -/
@[expose] public def isStdIntrosortPod16IndAtomSym (atom : CodeAtom)
    (introsortSym : String := stdIntrosortPod16IndSym)
    (sort4Sym : String := stdSort4Pod16IndSym)
    (sort5Sym : String := stdSort5Pod16IndSym)
    (partLeftSym : String := stdPartLeftPod16IndSym)
    (partRightSym : String := stdPartRightPod16IndSym)
    (insSortIncSym : String := stdInsSortIncPod16IndSym)
    (siftDownSym : String := stdSiftDownPod16IndSym)
    (sortHeapSym : String := stdSortHeapPod16IndSym) : Bool :=
  let idMap := sortIdMap1 canonStdIntrosortPod16IndId atom.id
  let symMap := pod16IndSymMap introsortSym sort4Sym sort5Sym partLeftSym partRightSym
    insSortIncSym siftDownSym sortHeapSym
  atom.bytes == stdIntrosortPod16IndCanonAtom.bytes &&
  atom.relocs == stdIntrosortPod16IndCanonAtom.relocs.map (remapReloc0 idMap symMap) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Placement-generic `FnSpecAt` for `std::__1::__introsort<..., bool (*&)(T, T), T*, false>`
    parameterized by arbitrary downstream symbol names for itself and its 7 callees. -/
public theorem libcxx_std_introsort_pod16_ind_fnSpecAt_sym
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {lt : Pod16 → Pod16 → Bool} (hord : StrictWeakOrder lt)
    (valid : Pod16 → Prop) (cmpMem : SepProp) (dqComp : Dfrac) (cmpFn : BitVec 64)
    (xs : List Pod16) (depth : Nat) (leftmost : Bool) (dqSent : Dfrac) (sentVal : Pod16)
    (cmpStack : Nat)
    (introsortSym : String := stdIntrosortPod16IndSym)
    (sort4Sym : String := stdSort4Pod16IndSym)
    (sort5Sym : String := stdSort5Pod16IndSym)
    (partLeftSym : String := stdPartLeftPod16IndSym)
    (partRightSym : String := stdPartRightPod16IndSym)
    (insSortIncSym : String := stdInsSortIncPod16IndSym)
    (siftDownSym : String := stdSiftDownPod16IndSym)
    (sortHeapSym : String := stdSortHeapPod16IndSym)
    {real : CodeAtom}
    (hMatch : isStdIntrosortPod16IndAtomSym real introsortSym sort4Sym sort5Sym partLeftSym
      partRightSym insSortIncSym siftDownSym sortHeapSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hSelfAddr : pl.symAddr introsortSym = pl.atomAddr real.id)
    (hWeakIntro : pl.isUndefWeakTarget (.sym introsortSym true) = false)
    (hWeakSort4 : pl.isUndefWeakTarget (.sym sort4Sym true) = false)
    (hWeakSort5 : pl.isUndefWeakTarget (.sym sort5Sym true) = false)
    (hWeakPartLeft : pl.isUndefWeakTarget (.sym partLeftSym true) = false)
    (hWeakPartRight : pl.isUndefWeakTarget (.sym partRightSym true) = false)
    (hWeakInsSortInc : pl.isUndefWeakTarget (.sym insSortIncSym true) = false)
    (hWeakSiftDown : pl.isUndefWeakTarget (.sym siftDownSym true) = false)
    (hWeakSortHeap : pl.isUndefWeakTarget (.sym sortHeapSym true) = false)
    (hCmp : ctx ⊢ FnSpecAt onExit cmpFn (pod16IndCmpSpec lt valid cmpMem cmpStack))
    (hSort4 : ∀ a0 a1 a2 a3,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort4Sym)
        (stdSort4Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 cmpStack))
    (hSort5 : ∀ a0 a1 a2 a3 a4,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort5Sym)
        (stdSort5Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 a4 cmpStack))
    (hPartLeft : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr partLeftSym)
        (stdPartLeftPod16IndSpec lt valid cmpMem dqComp cmpFn ys cmpStack))
    (hPartRight : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr partRightSym)
        (stdPartRightPod16IndSpec lt valid cmpMem dqComp cmpFn ys cmpStack))
    (hInsSortInc : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr insSortIncSym)
        (stdInsSortIncPod16IndSpec lt valid cmpMem dqComp cmpFn ys cmpStack))
    (hSiftDown : ∀ ys startIdx,
      ctx ⊢ FnSpecAt onExit (pl.symAddr siftDownSym)
        (stdSiftDownPod16IndSpec lt valid cmpMem dqComp cmpFn ys startIdx cmpStack))
    (hSortHeap : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sortHeapSym)
        (stdSortHeapPod16IndSpec lt valid cmpMem dqComp cmpFn ys cmpStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stdIntrosortPod16IndSpec lt valid cmpMem dqComp cmpFn xs depth leftmost dqSent sentVal cmpStack) := by
  unfold isStdIntrosortPod16IndAtomSym at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  exact libcxx_std_introsort_pod16_ind_fnSpecAt_core hord valid cmpMem dqComp cmpFn cmpStack
    introsortSym sort4Sym sort5Sym partLeftSym partRightSym insSortIncSym siftDownSym sortHeapSym
    hMatch.1.1 hMatch.1.2 hMatch.2 hCode hVen hSelfAddr
    hWeakIntro hWeakSort4 hWeakSort5 hWeakPartLeft hWeakPartRight hWeakInsSortInc
    hWeakSiftDown hWeakSortHeap hCmp hSort4 hSort5 hPartLeft hPartRight hInsSortInc
    hSiftDown hSortHeap depth depth xs leftmost dqSent sentVal (Nat.le_refl _)

/-- Placement-generic `AbiCallOk` for `std::__1::__introsort<..., bool (*&)(T, T), T*, false>`
    parameterized by arbitrary downstream symbol names. -/
public theorem libcxx_std_introsort_pod16_ind_abi_ok_sym
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {lt : Pod16 → Pod16 → Bool} (hord : StrictWeakOrder lt)
    (valid : Pod16 → Prop) (cmpMem : SepProp) (dqComp : Dfrac) (cmpFn : BitVec 64)
    (xs : List Pod16) (depth : Nat) (leftmost : Bool) (dqSent : Dfrac) (sentVal : Pod16)
    (cmpStack : Nat)
    (introsortSym : String := stdIntrosortPod16IndSym)
    (sort4Sym : String := stdSort4Pod16IndSym)
    (sort5Sym : String := stdSort5Pod16IndSym)
    (partLeftSym : String := stdPartLeftPod16IndSym)
    (partRightSym : String := stdPartRightPod16IndSym)
    (insSortIncSym : String := stdInsSortIncPod16IndSym)
    (siftDownSym : String := stdSiftDownPod16IndSym)
    (sortHeapSym : String := stdSortHeapPod16IndSym)
    {real : CodeAtom}
    (hMatch : isStdIntrosortPod16IndAtomSym real introsortSym sort4Sym sort5Sym partLeftSym
      partRightSym insSortIncSym siftDownSym sortHeapSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hSelfAddr : pl.symAddr introsortSym = pl.atomAddr real.id)
    (hWeakIntro : pl.isUndefWeakTarget (.sym introsortSym true) = false)
    (hWeakSort4 : pl.isUndefWeakTarget (.sym sort4Sym true) = false)
    (hWeakSort5 : pl.isUndefWeakTarget (.sym sort5Sym true) = false)
    (hWeakPartLeft : pl.isUndefWeakTarget (.sym partLeftSym true) = false)
    (hWeakPartRight : pl.isUndefWeakTarget (.sym partRightSym true) = false)
    (hWeakInsSortInc : pl.isUndefWeakTarget (.sym insSortIncSym true) = false)
    (hWeakSiftDown : pl.isUndefWeakTarget (.sym siftDownSym true) = false)
    (hWeakSortHeap : pl.isUndefWeakTarget (.sym sortHeapSym true) = false)
    (hCmp : ctx ⊢ FnSpecAt onExit cmpFn (pod16IndCmpSpec lt valid cmpMem cmpStack))
    (hSort4 : ∀ a0 a1 a2 a3,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort4Sym)
        (stdSort4Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 cmpStack))
    (hSort5 : ∀ a0 a1 a2 a3 a4,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort5Sym)
        (stdSort5Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 a4 cmpStack))
    (hPartLeft : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr partLeftSym)
        (stdPartLeftPod16IndSpec lt valid cmpMem dqComp cmpFn ys cmpStack))
    (hPartRight : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr partRightSym)
        (stdPartRightPod16IndSpec lt valid cmpMem dqComp cmpFn ys cmpStack))
    (hInsSortInc : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr insSortIncSym)
        (stdInsSortIncPod16IndSpec lt valid cmpMem dqComp cmpFn ys cmpStack))
    (hSiftDown : ∀ ys startIdx,
      ctx ⊢ FnSpecAt onExit (pl.symAddr siftDownSym)
        (stdSiftDownPod16IndSpec lt valid cmpMem dqComp cmpFn ys startIdx cmpStack))
    (hSortHeap : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sortHeapSym)
        (stdSortHeapPod16IndSpec lt valid cmpMem dqComp cmpFn ys cmpStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stdIntrosortPod16IndSpec lt valid cmpMem dqComp cmpFn xs depth leftmost dqSent sentVal cmpStack).toAbiSpec
      .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_std_introsort_pod16_ind_fnSpecAt_sym hord valid cmpMem dqComp cmpFn xs depth leftmost
      dqSent sentVal cmpStack introsortSym sort4Sym sort5Sym partLeftSym partRightSym
      insSortIncSym siftDownSym sortHeapSym hMatch hCode hVen hSelfAddr
      hWeakIntro hWeakSort4 hWeakSort5 hWeakPartLeft hWeakPartRight hWeakInsSortInc
      hWeakSiftDown hWeakSortHeap hCmp hSort4 hSort5 hPartLeft hPartRight hInsSortInc
      hSiftDown hSortHeap)

/-- Placement-generic `FnSpecAt` for `std::__1::__introsort<..., bool (*&)(T, T), T*, false>`,
    matching `isStdIntrosortPod16IndAtom`. -/
public theorem libcxx_std_introsort_pod16_ind_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {lt : Pod16 → Pod16 → Bool} (hord : StrictWeakOrder lt)
    (valid : Pod16 → Prop) (cmpMem : SepProp) (dqComp : Dfrac) (cmpFn : BitVec 64)
    (xs : List Pod16) (depth : Nat) (leftmost : Bool) (dqSent : Dfrac) (sentVal : Pod16)
    (cmpStack : Nat)
    {real : CodeAtom}
    (hMatch : isStdIntrosortPod16IndAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hSelfAddr : pl.symAddr stdIntrosortPod16IndSym = pl.atomAddr real.id)
    (hWeakIntro : pl.isUndefWeakTarget (.sym stdIntrosortPod16IndSym true) = false)
    (hWeakSort4 : pl.isUndefWeakTarget (.sym stdSort4Pod16IndSym true) = false)
    (hWeakSort5 : pl.isUndefWeakTarget (.sym stdSort5Pod16IndSym true) = false)
    (hWeakPartLeft : pl.isUndefWeakTarget (.sym stdPartLeftPod16IndSym true) = false)
    (hWeakPartRight : pl.isUndefWeakTarget (.sym stdPartRightPod16IndSym true) = false)
    (hWeakInsSortInc : pl.isUndefWeakTarget (.sym stdInsSortIncPod16IndSym true) = false)
    (hWeakSiftDown : pl.isUndefWeakTarget (.sym stdSiftDownPod16IndSym true) = false)
    (hWeakSortHeap : pl.isUndefWeakTarget (.sym stdSortHeapPod16IndSym true) = false)
    (hCmp : ctx ⊢ FnSpecAt onExit cmpFn (pod16IndCmpSpec lt valid cmpMem cmpStack))
    (hSort4 : ∀ a0 a1 a2 a3,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdSort4Pod16IndSym)
        (stdSort4Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 cmpStack))
    (hSort5 : ∀ a0 a1 a2 a3 a4,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdSort5Pod16IndSym)
        (stdSort5Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 a4 cmpStack))
    (hPartLeft : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdPartLeftPod16IndSym)
        (stdPartLeftPod16IndSpec lt valid cmpMem dqComp cmpFn ys cmpStack))
    (hPartRight : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdPartRightPod16IndSym)
        (stdPartRightPod16IndSpec lt valid cmpMem dqComp cmpFn ys cmpStack))
    (hInsSortInc : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdInsSortIncPod16IndSym)
        (stdInsSortIncPod16IndSpec lt valid cmpMem dqComp cmpFn ys cmpStack))
    (hSiftDown : ∀ ys startIdx,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdSiftDownPod16IndSym)
        (stdSiftDownPod16IndSpec lt valid cmpMem dqComp cmpFn ys startIdx cmpStack))
    (hSortHeap : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdSortHeapPod16IndSym)
        (stdSortHeapPod16IndSpec lt valid cmpMem dqComp cmpFn ys cmpStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stdIntrosortPod16IndSpec lt valid cmpMem dqComp cmpFn xs depth leftmost dqSent sentVal cmpStack) :=
  libcxx_std_introsort_pod16_ind_fnSpecAt_sym hord valid cmpMem dqComp cmpFn xs depth leftmost
    dqSent sentVal cmpStack
    stdIntrosortPod16IndSym stdSort4Pod16IndSym stdSort5Pod16IndSym stdPartLeftPod16IndSym
    stdPartRightPod16IndSym stdInsSortIncPod16IndSym stdSiftDownPod16IndSym stdSortHeapPod16IndSym
    hMatch hCode hVen hSelfAddr
    hWeakIntro hWeakSort4 hWeakSort5 hWeakPartLeft hWeakPartRight hWeakInsSortInc
    hWeakSiftDown hWeakSortHeap hCmp hSort4 hSort5 hPartLeft hPartRight hInsSortInc
    hSiftDown hSortHeap

/-- Placement-generic `AbiCallOk` for `std::__1::__introsort<..., bool (*&)(T, T), T*, false>`. -/
public theorem libcxx_std_introsort_pod16_ind_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {lt : Pod16 → Pod16 → Bool} (hord : StrictWeakOrder lt)
    (valid : Pod16 → Prop) (cmpMem : SepProp) (dqComp : Dfrac) (cmpFn : BitVec 64)
    (xs : List Pod16) (depth : Nat) (leftmost : Bool) (dqSent : Dfrac) (sentVal : Pod16)
    (cmpStack : Nat)
    {real : CodeAtom}
    (hMatch : isStdIntrosortPod16IndAtom real = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hSelfAddr : pl.symAddr stdIntrosortPod16IndSym = pl.atomAddr real.id)
    (hWeakIntro : pl.isUndefWeakTarget (.sym stdIntrosortPod16IndSym true) = false)
    (hWeakSort4 : pl.isUndefWeakTarget (.sym stdSort4Pod16IndSym true) = false)
    (hWeakSort5 : pl.isUndefWeakTarget (.sym stdSort5Pod16IndSym true) = false)
    (hWeakPartLeft : pl.isUndefWeakTarget (.sym stdPartLeftPod16IndSym true) = false)
    (hWeakPartRight : pl.isUndefWeakTarget (.sym stdPartRightPod16IndSym true) = false)
    (hWeakInsSortInc : pl.isUndefWeakTarget (.sym stdInsSortIncPod16IndSym true) = false)
    (hWeakSiftDown : pl.isUndefWeakTarget (.sym stdSiftDownPod16IndSym true) = false)
    (hWeakSortHeap : pl.isUndefWeakTarget (.sym stdSortHeapPod16IndSym true) = false)
    (hCmp : ctx ⊢ FnSpecAt onExit cmpFn (pod16IndCmpSpec lt valid cmpMem cmpStack))
    (hSort4 : ∀ a0 a1 a2 a3,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdSort4Pod16IndSym)
        (stdSort4Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 cmpStack))
    (hSort5 : ∀ a0 a1 a2 a3 a4,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdSort5Pod16IndSym)
        (stdSort5Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 a4 cmpStack))
    (hPartLeft : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdPartLeftPod16IndSym)
        (stdPartLeftPod16IndSpec lt valid cmpMem dqComp cmpFn ys cmpStack))
    (hPartRight : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdPartRightPod16IndSym)
        (stdPartRightPod16IndSpec lt valid cmpMem dqComp cmpFn ys cmpStack))
    (hInsSortInc : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdInsSortIncPod16IndSym)
        (stdInsSortIncPod16IndSpec lt valid cmpMem dqComp cmpFn ys cmpStack))
    (hSiftDown : ∀ ys startIdx,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdSiftDownPod16IndSym)
        (stdSiftDownPod16IndSpec lt valid cmpMem dqComp cmpFn ys startIdx cmpStack))
    (hSortHeap : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr stdSortHeapPod16IndSym)
        (stdSortHeapPod16IndSpec lt valid cmpMem dqComp cmpFn ys cmpStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (stdIntrosortPod16IndSpec lt valid cmpMem dqComp cmpFn xs depth leftmost dqSent sentVal cmpStack).toAbiSpec
      .sysv :=
  abiCallOk_of_fnSpecAt_exact rfl
    (libcxx_std_introsort_pod16_ind_fnSpecAt hord valid cmpMem dqComp cmpFn xs depth leftmost
      dqSent sentVal cmpStack hMatch hCode hVen hSelfAddr
      hWeakIntro hWeakSort4 hWeakSort5 hWeakPartLeft hWeakPartRight hWeakInsSortInc
      hWeakSiftDown hWeakSortHeap hCmp hSort4 hSort5 hPartLeft hPartRight hInsSortInc
      hSiftDown hSortHeap)

/-- Top-level `leftmost = true` `FnSpecAt` corollary (`stdIntrosortPod16IndTopSpec`). -/
public theorem libcxx_std_introsort_pod16_ind_top_fnSpecAt_sym
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {lt : Pod16 → Pod16 → Bool} (hord : StrictWeakOrder lt)
    (valid : Pod16 → Prop) (cmpMem : SepProp) (dqComp : Dfrac) (cmpFn : BitVec 64)
    (xs : List Pod16) (depth : Nat) (cmpStack : Nat)
    (introsortSym : String := stdIntrosortPod16IndSym)
    (sort4Sym : String := stdSort4Pod16IndSym)
    (sort5Sym : String := stdSort5Pod16IndSym)
    (partLeftSym : String := stdPartLeftPod16IndSym)
    (partRightSym : String := stdPartRightPod16IndSym)
    (insSortIncSym : String := stdInsSortIncPod16IndSym)
    (siftDownSym : String := stdSiftDownPod16IndSym)
    (sortHeapSym : String := stdSortHeapPod16IndSym)
    {real : CodeAtom}
    (hMatch : isStdIntrosortPod16IndAtomSym real introsortSym sort4Sym sort5Sym partLeftSym
      partRightSym insSortIncSym siftDownSym sortHeapSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hSelfAddr : pl.symAddr introsortSym = pl.atomAddr real.id)
    (hWeakIntro : pl.isUndefWeakTarget (.sym introsortSym true) = false)
    (hWeakSort4 : pl.isUndefWeakTarget (.sym sort4Sym true) = false)
    (hWeakSort5 : pl.isUndefWeakTarget (.sym sort5Sym true) = false)
    (hWeakPartLeft : pl.isUndefWeakTarget (.sym partLeftSym true) = false)
    (hWeakPartRight : pl.isUndefWeakTarget (.sym partRightSym true) = false)
    (hWeakInsSortInc : pl.isUndefWeakTarget (.sym insSortIncSym true) = false)
    (hWeakSiftDown : pl.isUndefWeakTarget (.sym siftDownSym true) = false)
    (hWeakSortHeap : pl.isUndefWeakTarget (.sym sortHeapSym true) = false)
    (hCmp : ctx ⊢ FnSpecAt onExit cmpFn (pod16IndCmpSpec lt valid cmpMem cmpStack))
    (hSort4 : ∀ a0 a1 a2 a3,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort4Sym)
        (stdSort4Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 cmpStack))
    (hSort5 : ∀ a0 a1 a2 a3 a4,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sort5Sym)
        (stdSort5Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 a4 cmpStack))
    (hPartLeft : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr partLeftSym)
        (stdPartLeftPod16IndSpec lt valid cmpMem dqComp cmpFn ys cmpStack))
    (hPartRight : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr partRightSym)
        (stdPartRightPod16IndSpec lt valid cmpMem dqComp cmpFn ys cmpStack))
    (hInsSortInc : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr insSortIncSym)
        (stdInsSortIncPod16IndSpec lt valid cmpMem dqComp cmpFn ys cmpStack))
    (hSiftDown : ∀ ys startIdx,
      ctx ⊢ FnSpecAt onExit (pl.symAddr siftDownSym)
        (stdSiftDownPod16IndSpec lt valid cmpMem dqComp cmpFn ys startIdx cmpStack))
    (hSortHeap : ∀ ys,
      ctx ⊢ FnSpecAt onExit (pl.symAddr sortHeapSym)
        (stdSortHeapPod16IndSpec lt valid cmpMem dqComp cmpFn ys cmpStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (stdIntrosortPod16IndTopSpec lt valid cmpMem dqComp cmpFn xs depth cmpStack) := by
  refine Entails.trans
    (libcxx_std_introsort_pod16_ind_fnSpecAt_sym hord valid cmpMem dqComp cmpFn xs depth true
      .full (0#64, 0#64) cmpStack introsortSym sort4Sym sort5Sym partLeftSym partRightSym
      insSortIncSym siftDownSym sortHeapSym hMatch hCode hVen hSelfAddr
      hWeakIntro hWeakSort4 hWeakSort5 hWeakPartLeft hWeakPartRight hWeakInsSortInc
      hWeakSiftDown hWeakSortHeap hCmp hSort4 hSort5 hPartLeft hPartRight hInsSortInc
      hSiftDown hSortHeap) ?_
  refine fnSpecAt_mono ?_ ?_ (Nat.le_refl _) rfl rfl rfl
  · intro args
    simp only [stdIntrosortPod16IndSpec, stdIntrosortPod16IndTopSpec, CallSpec.fn5_void, ↓reduceIte]
    refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5⟩ => ?_
    exact pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, fun h => nomatch h⟩ (by sep_perm)
  · intro args rets
    simp only [stdIntrosortPod16IndSpec, stdIntrosortPod16IndTopSpec, CallSpec.fn5_void, ↓reduceIte]
    refine sepExists_elim fun xs' => ?_
    refine Entails.trans ?_ (sepExists_intro _ xs')
    refine pure_sepConj_elim_left fun h => ?_
    exact pure_sepConj_intro_left h (by sep_perm)

end VerifiedLibraries.Libcxx.Sort
