/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.V5
public import VerifiedLibraries.Libcxx.Proofs.Pure.Introsort
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16Defs
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16IndDefs
public import VerifiedLibraries.Libcxx.Generated.StdIntrosortPod16IndDecomp
import ProofLib.Arm64.IPM
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16V5Helpers

/-!
# Shared ProofLib V5 Helpers for `std::__1::__introsort` (16-Byte POD, Indirect Comparator)

Internal support module imported privately by `Pod16IndIntrosortSmall`, `Pod16IndIntrosortPivot`,
and `Pod16IndIntrosort`:
- `wpIntroBlk` / `wpIntroOps` shorthands over `arm64V4Arch` and `stdIntrosortPod16Ind_l2`
- 96-byte local stack frame invariant `IntroAlloca` (`[ab 0 + 8]` = `last - 16`, `[ab 0 + 80..96)` =
  16-byte swap scratch) with `allocaRes` conversion lemmas
- Callee contract predicates (`IntrosortIndBaseExt`, `IntrosortIndDeepExt`)
- Reusable `Pod16` load/store/swap/compare stepping helpers and pure `BitVec` / `List` lemmas.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Generated.StdIntrosortPod16IndDecomp

/-! ## 1. `wpBlockTerm` / `wpOps` Shorthands & Local Alloca Invariant -/

abbrev wpIntroBlk (ext : Arm64EnvCtx) (onExit : ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (blk : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm arm64V4Arch .erased ext { tlsBase := 0#64 }
    stdIntrosortPod16Ind_l2 ab post tailPost (fun o _ => onExit o) blk args

abbrev wpIntroOps (ext : Arm64EnvCtx) (onExit : ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (ops : List Op) (env : List Val)
    (k : List Val → SepProp) : SepProp :=
  wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab
    (fun o _ => onExit o) ops env k

/-- 16-byte stack swap scratch slot (`[ab 0 + 80..96)`): either uninitialized or holding a `Pod16`. -/
@[expose] def Temp16 (a : BitVec 64) : SepProp :=
  ptsToUninit a 16 ∨ₛ (∃ₛ v : Pod16, ptsTo a .full (pod16Bytes v))

theorem temp16_of_uninit (a : BitVec 64) : ptsToUninit a 16 ⊢ Temp16 a :=
  sepOr_intro_left _ _

theorem temp16_of_pod16 (a : BitVec 64) (v : Pod16) : ptsTo a .full (pod16Bytes v) ⊢ Temp16 a :=
  Entails.trans (sepExists_intro (fun v : Pod16 => ptsTo a .full (pod16Bytes v)) v)
    (sepOr_intro_right _ _)

theorem temp16_to_uninit (a : BitVec 64) : Temp16 a ⊢ |==> ptsToUninit a 16 := by
  unfold Temp16
  refine sepOr_elim (bupd_intro _) (sepExists_elim fun v => ?_)
  have h := bupd_reclaim_ptsTo (L := arm64V4Arch.logic) a (pod16Bytes v)
  rw [pod16Bytes_length] at h
  exact h

/-- Split 96-byte local alloca invariant for `stdIntrosortPod16Ind_l2`:
    - `[ab 0 .. ab 0 + 8)` uninitialized
    - `[ab 0 + 8 .. ab 0 + 16)` stores `lastM16 = last - 16`
    - `[ab 0 + 16 .. ab 0 + 80)` uninitialized
    - `[ab 0 + 80 .. ab 0 + 96)` 16-byte swap scratch (`x29 - 0x10`). -/
@[expose] def IntroAlloca (ab : AllocaId → BitVec 64) (lastM16 : BitVec 64) : SepProp :=
  ⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗
  ptsToUninit (ab 0) 8 ∗
  ptsToU64 (ab 0 + 8#64) .full lastM16 ∗
  ptsToUninit (ab 0 + 16#64) 64 ∗
  Temp16 (ab 0 + 80#64)

theorem stdIntrosortPod16Ind_l2_allocas :
    stdIntrosortPod16Ind_l2.allocas = [{ size := 96, align := 16 }] := by
  decide

theorem allocaRes_intro_eq (ab : AllocaId → BitVec 64) :
    allocaRes stdIntrosortPod16Ind_l2.allocas ab =
      (⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 96) ∗ emp := by
  rw [stdIntrosortPod16Ind_l2_allocas]
  simp [allocaRes, allocaResAux]

theorem allocaRes_intro_split (ab : AllocaId → BitVec 64) :
    allocaRes stdIntrosortPod16Ind_l2.allocas ab ⊢
      ⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗
      ptsToUninit (ab 0) 8 ∗
      ptsToUninit (ab 0 + 8#64) 8 ∗
      ptsToUninit (ab 0 + 16#64) 64 ∗
      Temp16 (ab 0 + 80#64) := by
  rw [allocaRes_intro_eq]
  refine Entails.trans (by sep_perm : ((⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 96) ∗ emp) ⊢
      ⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 96) ?_
  refine pure_sepConj_elim_left fun hB => ?_
  refine pure_sepConj_intro_left hB ?_
  have h1 := ptsToUninit_add (addr := ab 0) (m := 8) (n := 88) (by omega)
  have h2 := ptsToUninit_add (addr := ab 0 + 8#64) (m := 8) (n := 80) (by
    have : (ab 0 + 8#64).toNat = (ab 0).toNat + 8 := by bv_omega
    omega)
  have h3 := ptsToUninit_add (addr := ab 0 + 16#64) (m := 64) (n := 16) (by
    have : (ab 0 + 16#64).toNat = (ab 0).toNat + 16 := by bv_omega
    omega)
  have ha1 : ab 0 + BitVec.ofNat 64 8 = ab 0 + 8#64 := rfl
  have ha2 : ab 0 + 8#64 + BitVec.ofNat 64 8 = ab 0 + 16#64 := by bv_omega
  have ha3 : ab 0 + 16#64 + BitVec.ofNat 64 64 = ab 0 + 80#64 := by bv_omega
  rw [ha1] at h1; rw [ha2] at h2; rw [ha3] at h3
  rw [show (96 : Nat) = 8 + 88 by omega, h1, show (88 : Nat) = 8 + 80 by omega, h2,
    show (80 : Nat) = 64 + 16 by omega, h3]
  ipm enter as [h0, h8, h16, h80]
  ipm have [hT] consuming h80 by temp16_of_uninit (ab 0 + 80#64)
  ipm frame!

theorem allocaRes_of_introAlloca (ab : AllocaId → BitVec 64) (lastM16 : BitVec 64) :
    IntroAlloca ab lastM16 ⊢ |==> allocaRes stdIntrosortPod16Ind_l2.allocas ab := by
  unfold IntroAlloca
  rw [allocaRes_intro_eq]
  refine pure_sepConj_elim_left fun hB => ?_
  have hU8 : ptsToU64 (ab 0 + 8#64) .full lastM16 ⊢ |==> ptsToUninit (ab 0 + 8#64) 8 := by
    rw [ptsToU64]
    have h := bupd_reclaim_ptsTo (L := arm64V4Arch.logic) (ab 0 + 8#64) (Arm64.leBytes64 lastM16)
    simpa [Arm64.leBytes64] using h
  have h1 := ptsToUninit_add (addr := ab 0) (m := 8) (n := 88) (by omega)
  have h2 := ptsToUninit_add (addr := ab 0 + 8#64) (m := 8) (n := 80) (by
    have : (ab 0 + 8#64).toNat = (ab 0).toNat + 8 := by bv_omega
    omega)
  have h3 := ptsToUninit_add (addr := ab 0 + 16#64) (m := 64) (n := 16) (by
    have : (ab 0 + 16#64).toNat = (ab 0).toNat + 16 := by bv_omega
    omega)
  have ha1 : ab 0 + BitVec.ofNat 64 8 = ab 0 + 8#64 := rfl
  have ha2 : ab 0 + 8#64 + BitVec.ofNat 64 8 = ab 0 + 16#64 := by bv_omega
  have ha3 : ab 0 + 16#64 + BitVec.ofNat 64 64 = ab 0 + 80#64 := by bv_omega
  rw [ha1] at h1; rw [ha2] at h2; rw [ha3] at h3
  rw [show (96 : Nat) = 8 + 88 by omega, h1, show (88 : Nat) = 8 + 80 by omega, h2,
    show (80 : Nat) = 64 + 16 by omega, h3]
  refine Entails.trans
    (Q := (|==> ptsToUninit (ab 0 + 8#64) 8) ∗ (|==> ptsToUninit (ab 0 + 80#64) 16) ∗
      (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 16#64) 64))
    (by
      refine Entails.trans (by sep_perm)
        (sepConj_mono hU8 (sepConj_mono (temp16_to_uninit (ab 0 + 80#64)) (Entails.refl _)))) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  refine Entails.trans ?_ (Entails.of_eq (bupd_trans _))
  refine bupd_mono ?_
  refine Entails.trans (by sep_perm : (ptsToUninit (ab 0 + 8#64) 8 ∗
      ((|==> ptsToUninit (ab 0 + 80#64) 16) ∗ (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 16#64) 64))) ⊢
      (|==> ptsToUninit (ab 0 + 80#64) 16) ∗
        (ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 16#64) 64)) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  refine Entails.trans ?_
    (by sep_perm : ((⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗
      (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
        ptsToUninit (ab 0 + 16#64) 64 ∗ ptsToUninit (ab 0 + 80#64) 16)) ∗ emp) ⊢ _)
  refine Entails.trans ?_ (sepConj_mono_left emp (pure_sepConj_intro_left hB (Entails.refl _)))
  sep_perm

theorem introAlloca_frame_temp16 (ab : AllocaId → BitVec 64) (lastM16 : BitVec 64) :
    IntroAlloca ab lastM16 =
      Temp16 (ab 0 + 80#64) ∗
      (⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗
        ptsToUninit (ab 0) 8 ∗
        ptsToU64 (ab 0 + 8#64) .full lastM16 ∗
        ptsToUninit (ab 0 + 16#64) 64) := by
  unfold IntroAlloca; sep_perm

theorem introAlloca_frame_lastSlot (ab : AllocaId → BitVec 64) (lastM16 : BitVec 64) :
    IntroAlloca ab lastM16 =
      ptsToU64 (ab 0 + 8#64) .full lastM16 ∗
      (⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗
        ptsToUninit (ab 0) 8 ∗
        ptsToUninit (ab 0 + 16#64) 64 ∗
        Temp16 (ab 0 + 80#64)) := by
  unfold IntroAlloca; sep_perm

/-! ## 2. Callee Environment Contract Predicates -/

/-- Base callee contracts available at all depths (`d ≥ 0`): indirect comparator, tail-call
    `__sort4`/`__sort5`/`__sort_heap` (wrapped with `V4CallSpec.withTailAlloca`), and `__sift_down`. -/
structure IntrosortIndBaseExt (ext : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (lt : Pod16 → Pod16 → Bool) (valid : Pod16 → Prop) (cmpMem : SepProp)
    (dqComp : Dfrac) (cmpFn : BitVec 64) (cmpStack : Nat) : Prop where
  indCmp : ext.callsInd cmpFn 1 (pod16IndCmpV4Spec 1 lt valid cmpMem cmpStack)
  sort5 : ∀ a0 a1 a2 a3 a4 : Pod16,
    ext.calls 4 5 (V4CallSpec.withTailAlloca stdIntrosortPod16Ind_l2.allocas ab
      (V4CallSpec.ofCallSpecExact 5 6 0
        (stdSort5Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 a4 cmpStack)))
  sort4 : ∀ a0 a1 a2 a3 : Pod16,
    ext.calls 5 4 (V4CallSpec.withTailAlloca stdIntrosortPod16Ind_l2.allocas ab
      (V4CallSpec.ofCallSpecExact 4 5 0
        (stdSort4Pod16IndSpec lt valid cmpMem dqComp cmpFn a0 a1 a2 a3 cmpStack)))
  siftDown : ∀ (ys : List Pod16) (startIdx : Nat),
    ext.calls 6 6 (V4CallSpec.ofCallSpecExact 6 4 0
      (stdSiftDownPod16IndSpec lt valid cmpMem dqComp cmpFn ys startIdx cmpStack))
  sortHeap : ∀ ys : List Pod16,
    ext.calls 7 7 (V4CallSpec.withTailAlloca stdIntrosortPod16Ind_l2.allocas ab
      (V4CallSpec.ofCallSpecExact 7 3 0
        (stdSortHeapPod16IndSpec lt valid cmpMem dqComp cmpFn ys cmpStack)))

/-- Additional callee contracts available at depth `d ≥ 1` (partitioning, incomplete insertion sort,
    and recursive `__introsort` for all `d' < d`). -/
structure IntrosortIndDeepExt (ext : Arm64EnvCtx) (maxRecDepth : Nat)
    (lt : Pod16 → Pod16 → Bool) (valid : Pod16 → Prop) (cmpMem : SepProp)
    (dqComp : Dfrac) (cmpFn : BitVec 64) (cmpStack : Nat) : Prop where
  partRight : ∀ ys : List Pod16,
    ext.calls 0 2 (V4CallSpec.ofCallSpecExact 2 3 2
      (stdPartRightPod16IndSpec lt valid cmpMem dqComp cmpFn ys cmpStack))
  insSortInc : ∀ ys : List Pod16,
    ext.calls 1 3 (V4CallSpec.ofCallSpecExact 3 3 1
      (stdInsSortIncPod16IndSpec lt valid cmpMem dqComp cmpFn ys cmpStack))
  partLeft : ∀ ys : List Pod16,
    ext.calls 3 3 (V4CallSpec.ofCallSpecExact 3 3 1
      (stdPartLeftPod16IndSpec lt valid cmpMem dqComp cmpFn ys cmpStack))
  recIntro : ∀ (ys : List Pod16) (d' : Nat) (lm' : Bool) (dqS' : Dfrac) (sV' : Pod16),
    d' ≤ maxRecDepth →
    ext.calls 2 4 (V4CallSpec.ofCallSpecExact 4 5 0
      (stdIntrosortPod16IndSpec lt valid cmpMem dqComp cmpFn ys d' lm' dqS' sV' cmpStack))

/-! ## 3. Shared `BitVec` & `List` Pure Helpers -/

theorem bv64_and1_eq_of_getLsbD {r0 : BitVec 64} {b : Bool} (hr : r0.getLsbD 0 = b) :
    (r0 &&& 1#64) = if b then 1#64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  cases k with
  | zero => cases b <;> simp only [BitVec.getLsbD_and, hr] <;> decide
  | succ m =>
    have hm : (1#64).getLsbD (m + 1) = false := by
      simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]
    cases b <;> simp [hm]

theorem bv64_and1_eq_zero_iff {r0 : BitVec 64} {b : Bool} (hr : r0.getLsbD 0 = b) :
    ((r0 &&& 1#64) == 0#64) = !b := by
  rw [bv64_and1_eq_of_getLsbD hr]; cases b <;> decide

theorem bv64_and1_ne_zero_iff {r0 : BitVec 64} {b : Bool} (hr : r0.getLsbD 0 = b) :
    ((r0 &&& 1#64) != 0#64) = b := by
  rw [bv64_and1_eq_of_getLsbD hr]; cases b <;> decide

theorem bv64_zext_trunc32_getLsbD0 (v : BitVec 64) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 v)).getLsbD 0 = v.getLsbD 0 := by
  simp [BitVec.zeroExtend, BitVec.truncate]

theorem bv64_zext_trunc32_and1_getLsbD0 (v : BitVec 64) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 v &&& 1#32)).getLsbD 0 = v.getLsbD 0 := by
  simp [BitVec.zeroExtend, BitVec.truncate]

theorem bv64_zext_or0_trunc32_getLsbD0 (v : BitVec 64) :
    (BitVec.zeroExtend 64 (0#32 ||| BitVec.truncate 32 v)).getLsbD 0 = v.getLsbD 0 := by
  simp [BitVec.zeroExtend, BitVec.truncate]

theorem bv64_depth_zero_eq (d : Nat) (hd : d < 2 ^ 64) :
    (1#64 - BitVec.ofNat 64 d == 1#64) = decide (d = 0) := by
  by_cases h0 : d = 0
  · subst h0; decide
  · have hne : 1#64 - BitVec.ofNat 64 d ≠ 1#64 := by
      intro heq
      have h0' : BitVec.ofNat 64 d = 0#64 := by bv_omega
      have ht := congrArg BitVec.toNat h0'
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd] at ht
      omega
    simp [h0, beq_eq_false_iff_ne.mpr hne]

theorem bv64_neg_depthState (k : Nat) :
    0#64 - (1#64 - BitVec.ofNat 64 (k + 1)) = BitVec.ofNat 64 k := by
  have h : BitVec.ofNat 64 (k + 1) = BitVec.ofNat 64 k + 1#64 := by rw [BitVec.ofNat_add]
  rw [h]; bv_omega

theorem bv64_depthState_add1 (k : Nat) :
    1#64 - BitVec.ofNat 64 (k + 1) + 1#64 = 1#64 - BitVec.ofNat 64 k := by
  have h : BitVec.ofNat 64 (k + 1) = BitVec.ofNat 64 k + 1#64 := by rw [BitVec.ofNat_add]
  rw [h]; bv_omega

theorem bv64_len_uge2 {n : Nat} (hn : n < 2 ^ 48) :
    (2#64 : BitVec 64).ule (BitVec.ofNat 64 n) = decide (2 ≤ n) := by
  simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]

theorem bv64_len_sgt2 {n : Nat} (hn : n < 2 ^ 48) :
    (2#64 : BitVec 64).slt (BitVec.ofNat 64 n) = decide (3 ≤ n) := by
  have h1 : (BitVec.ofNat 64 n).toInt = (n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
    rw [ite_eq_left (by omega)]
  simp only [BitVec.slt, show (2#64 : BitVec 64).toInt = 2 by decide, h1]
  by_cases h : 3 ≤ n <;> simp [h] <;> omega

theorem bv64_len_sle23 {n : Nat} (hn : n < 2 ^ 48) :
    (BitVec.ofNat 64 n).sle 23#64 = decide (n ≤ 23) := by
  have h1 : (BitVec.ofNat 64 n).toInt = (n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
    rw [ite_eq_left (by omega)]
  simp only [BitVec.sle, show (23#64 : BitVec 64).toInt = 23 by decide, h1]
  by_cases h : n ≤ 23 <;> simp [h] <;> omega

theorem bv64_len_ult129 {n : Nat} (hn : n < 2 ^ 48) :
    (BitVec.ofNat 64 n).ult 0x81#64 = decide (n < 129) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]

theorem bv64_len_eq {n k : Nat} (hn : n < 2 ^ 64) (hk : k < 2 ^ 64) :
    (BitVec.ofNat 64 n == BitVec.ofNat 64 k) = decide (n = k) := by
  by_cases h : n = k
  · subst h; simp
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro heq
    have ht := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hk] at ht
    omega

theorem bv64_add_16_mul_eq_iff (first : BitVec 64) {i m : Nat}
    (hi : 16 * i < 2 ^ 64) (hm : 16 * m < 2 ^ 64) :
    (first + BitVec.ofNat 64 (16 * i) == first + BitVec.ofNat 64 (16 * m)) = decide (i = m) := by
  by_cases h : i = m
  · subst h; simp
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro heq
    have hsub : BitVec.ofNat 64 (16 * i) = BitVec.ofNat 64 (16 * m) := by bv_omega
    have ht := congrArg BitVec.toNat hsub
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hm] at ht
    omega

theorem bv64_16_mul_add_neg16 (base : BitVec 64) {i : Nat} (hi : 1 ≤ i) :
    base + BitVec.ofNat 64 (16 * i) + 0xfffffffffffffff0#64 = base + BitVec.ofNat 64 (16 * (i - 1)) := by
  rw [show 16 * i = 16 * (i - 1) + 16 by omega]; bv_omega

theorem bv64_16_mul_add_neg32 (base : BitVec 64) {i : Nat} (hi : 2 ≤ i) :
    base + BitVec.ofNat 64 (16 * i) + 0xffffffffffffffe0#64 = base + BitVec.ofNat 64 (16 * (i - 2)) := by
  rw [show 16 * i = 16 * (i - 2) + 32 by omega]; bv_omega

theorem bv64_16_mul_add_neg48 (base : BitVec 64) {i : Nat} (hi : 3 ≤ i) :
    base + BitVec.ofNat 64 (16 * i) + 0xffffffffffffffd0#64 = base + BitVec.ofNat 64 (16 * (i - 3)) := by
  rw [show 16 * i = 16 * (i - 3) + 48 by omega]; bv_omega

theorem bv64_last_sub_drop_16 (base : BitVec 64) {n k : Nat} (hk : k ≤ n) :
    base + BitVec.ofNat 64 (16 * n) =
      (base + BitVec.ofNat 64 (16 * k)) + BitVec.ofNat 64 (16 * (n - k)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * k + 16 * (n - k) = 16 * n by omega]

theorem bv64_lshr1_ofNat (n : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n) >>> 1 = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (show n / 2 < 2 ^ 64 by omega), Nat.shiftRight_eq_div_pow, Nat.pow_one]

theorem pod16Array_join2 (base : BitVec 64) (dq : Dfrac) (xs ys : List Pod16)
    (hBound : 16 * (xs.length + ys.length) ≤ 2 ^ 64) :
    ptsTo base dq (pod16ListBytes xs) ∗
      ptsTo (base + BitVec.ofNat 64 (16 * xs.length)) dq (pod16ListBytes ys) =
    ptsTo base dq (pod16ListBytes (xs ++ ys)) := by
  have h := pod16Array_split_at base dq (xs ++ ys) xs.length (by simp) (by simp; omega)
  simp only [List.take_left, List.drop_left] at h
  exact h.symm

theorem pod16Array_join3 (base : BitVec 64) (dq : Dfrac)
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

theorem ptsTo_pod16List_four (base : BitVec 64) (a0 a1 a2 a3 : Pod16) :
    ptsTo base .full (pod16ListBytes [a0, a1, a2, a3]) =
      ptsTo base .full (pod16Bytes a0) ∗ ptsTo (base + 16#64) .full (pod16Bytes a1) ∗
      ptsTo (base + 32#64) .full (pod16Bytes a2) ∗ ptsTo (base + 48#64) .full (pod16Bytes a3) := by
  have hlen : ∀ x : Pod16, (pod16Bytes x).length = 16 := pod16Bytes_length
  simp only [pod16ListBytes_cons, pod16ListBytes_nil, List.append_nil]
  rw [ptsTo_append (h := by simp [hlen]), hlen, ptsTo_append (h := by simp [hlen]), hlen,
    ptsTo_append (h := by simp [hlen]), hlen]
  rw [show base + 16#64 + 16#64 + 16#64 = base + 48#64 by bv_omega,
    show base + 16#64 + 16#64 = base + 32#64 by bv_omega]

theorem ptsTo_pod16List_five (base : BitVec 64) (a0 a1 a2 a3 a4 : Pod16) :
    ptsTo base .full (pod16ListBytes [a0, a1, a2, a3, a4]) =
      ptsTo base .full (pod16Bytes a0) ∗ ptsTo (base + 16#64) .full (pod16Bytes a1) ∗
      ptsTo (base + 32#64) .full (pod16Bytes a2) ∗ ptsTo (base + 48#64) .full (pod16Bytes a3) ∗
      ptsTo (base + 64#64) .full (pod16Bytes a4) := by
  have hlen : ∀ x : Pod16, (pod16Bytes x).length = 16 := pod16Bytes_length
  simp only [pod16ListBytes_cons, pod16ListBytes_nil, List.append_nil]
  rw [ptsTo_append (h := by simp [hlen]), hlen, ptsTo_append (h := by simp [hlen]), hlen,
    ptsTo_append (h := by simp [hlen]), hlen, ptsTo_append (h := by simp [hlen]), hlen]
  rw [show base + 16#64 + 16#64 + 16#64 + 16#64 = base + 64#64 by bv_omega,
    show base + 16#64 + 16#64 + 16#64 = base + 48#64 by bv_omega,
    show base + 16#64 + 16#64 = base + 32#64 by bv_omega]

theorem list_set_lo_hi_eq {xs : List Pod16} {i : Nat} (hi : i < xs.length) (v : Pod16) :
    (xs.set i (v.1, (xs[i]'hi).2)).set i
      (((xs.set i (v.1, (xs[i]'hi).2))[i]'(by rw [List.length_set]; exact hi)).1, v.2) =
    xs.set i v := by
  rw [List.getElem_set_self, List.set_set]

theorem list_swap_set_set {xs : List Pod16} {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    (xs.set i (xs[j]'hj)).set j (xs[i]'hi) = listSwap xs i j :=
  (listSwap_eq_set_set xs hi hj).symm

theorem entails_ite_true {P Q1 Q2 : SepProp} {c : Bool} (hc : c = true) (h : P ⊢ Q1) :
    P ⊢ (if c = true then Q1 else Q2) := by
  rw [hc]; exact h

theorem entails_ite_false {P Q1 Q2 : SepProp} {c : Bool} (hc : c = false) (h : P ⊢ Q2) :
    P ⊢ (if c = true then Q1 else Q2) := by
  rw [hc]; exact h

theorem sepExists_sepConj_elim_left {α : Sort _} {Φ : α → SepProp} {F Q : SepProp}
    (h : ∀ x, (Φ x ∗ F) ⊢ Q) : ((∃ₛ x, Φ x) ∗ F) ⊢ Q := by
  rw [sepExists_sepConj_left]; exact sepExists_elim h

theorem sep_pull2_end {A B : SepProp} : (A ∗ B) ⊢ B ∗ A := by sep_perm
theorem sep_pull2 {A B C : SepProp} : (A ∗ B ∗ C) ⊢ B ∗ A ∗ C := by sep_perm
theorem sep_pull3 {A B C D : SepProp} : (A ∗ B ∗ C ∗ D) ⊢ C ∗ A ∗ B ∗ D := by sep_perm
theorem sep_pull4 {A B C D E : SepProp} : (A ∗ B ∗ C ∗ D ∗ E) ⊢ D ∗ A ∗ B ∗ C ∗ E := by sep_perm
theorem sep_pull5 {A B C D E F : SepProp} : (A ∗ B ∗ C ∗ D ∗ E ∗ F) ⊢ E ∗ A ∗ B ∗ C ∗ D ∗ F := by
  sep_perm

/-! ## 4. Direct `arm64V4Arch` `wpOps` Stepping Helpers -/

/-- Step a `.w64` load of the low word (`+0`) of element `i` in `ptsTo base dq (pod16ListBytes xs)`. -/
theorem wpIntroOps_load_pod16_lo {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {base : BitVec 64} {dq : Dfrac} {xs : List Pod16} {i : Nat} {F : SepProp}
    (hi : i < xs.length) (hBound : 16 * xs.length ≤ 2 ^ 64)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 (16 * i))
    (hCont : (ptsTo base dq (pod16ListBytes xs) ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        rest (.int .w64 (xs[i]'hi).1 :: env) k) :
    (ptsTo base dq (pod16ListBytes xs) ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.load .w64 addrVar :: rest) env k :=
  wpOps_load_pod16_lo (A := arm64V4Arch) rfl hi hBound hAddr hCont

/-- Step a `.w64` load of the high word (`+8`) of element `i` in `ptsTo base dq (pod16ListBytes xs)`. -/
theorem wpIntroOps_load_pod16_hi {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {base : BitVec 64} {dq : Dfrac} {xs : List Pod16} {i : Nat} {F : SepProp}
    (hi : i < xs.length) (hBound : 16 * xs.length ≤ 2 ^ 64)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 (16 * i) + 8#64)
    (hCont : (ptsTo base dq (pod16ListBytes xs) ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        rest (.int .w64 (xs[i]'hi).2 :: env) k) :
    (ptsTo base dq (pod16ListBytes xs) ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.load .w64 addrVar :: rest) env k :=
  wpOps_load_pod16_hi (A := arm64V4Arch) rfl hi hBound hAddr hCont

/-- Step a `.w128` load of element `i` in `ptsTo base dq (pod16ListBytes xs)`. -/
theorem wpIntroOps_load_pod16_v128 {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {base : BitVec 64} {dq : Dfrac} {xs : List Pod16} {i : Nat} {F : SepProp}
    (hi : i < xs.length) (hBound : 16 * xs.length ≤ 2 ^ 64)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 (16 * i))
    (hCont : (ptsTo base dq (pod16ListBytes xs) ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        rest (.v128 (pod16ToU128 (xs[i]'hi)) :: env) k) :
    (ptsTo base dq (pod16ListBytes xs) ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.load .w128 addrVar :: rest) env k :=
  wpOps_load_pod16_v128 (A := arm64V4Arch) rfl hi hBound hAddr hCont

/-- Step a `.w128` store of `pod16ToU128 v` to element `i` in `ptsTo base .full (pod16ListBytes xs)`. -/
theorem wpIntroOps_store_pod16_v128 {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {base : BitVec 64} {xs : List Pod16} {i : Nat} {v : Pod16} {F : SepProp}
    (hi : i < xs.length) (hBound : 16 * xs.length ≤ 2 ^ 64)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 (16 * i))
    (hVal : envGet env valVar = .v128 (pod16ToU128 v))
    (hCont : (ptsTo base .full (pod16ListBytes (xs.set i v)) ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) rest env k) :
    (ptsTo base .full (pod16ListBytes xs) ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.store .w128 addrVar valVar :: rest) env k :=
  wpOps_store_pod16_v128 (A := arm64V4Arch) rfl hi hBound hAddr hVal hCont

/-- Step a `.w64` store of the low word (`+0`) of element `i`. -/
theorem wpIntroOps_store_pod16_lo {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {base : BitVec 64} {xs : List Pod16} {i : Nat} {lo' : BitVec 64} {F : SepProp}
    (hi : i < xs.length) (hBound : 16 * xs.length ≤ 2 ^ 64)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 (16 * i))
    (hVal : envGet env valVar = .int .w64 lo')
    (hCont : (ptsTo base .full (pod16ListBytes (xs.set i (lo', (xs[i]'hi).2))) ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) rest env k) :
    (ptsTo base .full (pod16ListBytes xs) ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.store .w64 addrVar valVar :: rest) env k :=
  wpOps_store_pod16_lo (A := arm64V4Arch) rfl hi hBound hAddr hVal hCont

/-- Step a `.w64` store of the high word (`+8`) of element `i`. -/
theorem wpIntroOps_store_pod16_hi {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {base : BitVec 64} {xs : List Pod16} {i : Nat} {hi' : BitVec 64} {F : SepProp}
    (hi : i < xs.length) (hBound : 16 * xs.length ≤ 2 ^ 64)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 (16 * i) + 8#64)
    (hVal : envGet env valVar = .int .w64 hi')
    (hCont : (ptsTo base .full (pod16ListBytes (xs.set i ((xs[i]'hi).1, hi'))) ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) rest env k) :
    (ptsTo base .full (pod16ListBytes xs) ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.store .w64 addrVar valVar :: rest) env k :=
  wpOps_store_pod16_hi (A := arm64V4Arch) rfl hi hBound hAddr hVal hCont

/-- Step a `.w64` load from `ptsToU64 a dq v`. -/
theorem wpIntroOps_load_u64 {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {ptrVar : VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    {a : BitVec 64} {dq : Dfrac} {v : BitVec 64} {F : SepProp}
    (hAddr : (envGet env ptrVar).as64 = a)
    (hCont : (ptsToU64 a dq v ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        rest (.int .w64 v :: env) k) :
    (ptsToU64 a dq v ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.load .w64 ptrVar :: rest) env k := by
  rw [ptsToU64] at hCont ⊢
  refine wpOps_load_ptsTo_erased (A := arm64V4Arch) (w := .w64) hAddr (by simp) ?_
  rw [val_decodeLE_leBytes64]
  exact hCont

/-- Step a `.w64` load of the low word of a standalone `ptsTo a dq (pod16Bytes x)`. -/
theorem wpIntroOps_load_elem_lo {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {ptrVar : VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    {a : BitVec 64} {dq : Dfrac} {x : Pod16} {F : SepProp}
    (hAddr : (envGet env ptrVar).as64 = a)
    (hCont : (ptsTo a dq (pod16Bytes x) ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        rest (.int .w64 x.1 :: env) k) :
    (ptsTo a dq (pod16Bytes x) ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.load .w64 ptrVar :: rest) env k := by
  rw [ptsToPod16_eq_pair64] at hCont ⊢
  refine Entails.trans (by sep_perm) ?_
  refine wpIntroOps_load_u64 hAddr ?_
  exact Entails.trans (by sep_perm) hCont

/-- Step a `.w64` load of the high word (`+8`) of a standalone `ptsTo a dq (pod16Bytes x)`. -/
theorem wpIntroOps_load_elem_hi {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {ptrVar : VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    {a : BitVec 64} {dq : Dfrac} {x : Pod16} {F : SepProp}
    (hAddr : (envGet env ptrVar).as64 = a + 8#64)
    (hCont : (ptsTo a dq (pod16Bytes x) ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        rest (.int .w64 x.2 :: env) k) :
    (ptsTo a dq (pod16Bytes x) ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.load .w64 ptrVar :: rest) env k := by
  rw [ptsToPod16_eq_pair64] at hCont ⊢
  refine Entails.trans (Q := ptsToU64 (a + 8#64) dq x.2 ∗ (ptsToU64 a dq x.1 ∗ F))
    (by sep_perm) ?_
  refine wpIntroOps_load_u64 hAddr ?_
  exact Entails.trans (by sep_perm) hCont

/-- Step a `.w128` store of `pod16ToU128 v` into `Temp16 a`, producing `ptsTo a .full (pod16Bytes v)`. -/
theorem wpIntroOps_store_temp16 {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {ptrVar valVar : VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    {a : BitVec 64} {v : Pod16} {F : SepProp}
    (hAddr : (envGet env ptrVar).as64 = a)
    (hVal : envGet env valVar = .v128 (pod16ToU128 v))
    (hCont : (ptsTo a .full (pod16Bytes v) ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) rest env k) :
    (Temp16 a ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.store .w128 ptrVar valVar :: rest) env k := by
  unfold Temp16
  rw [sepOr_sepConj_left]
  refine sepOr_elim ?_ ?_
  · refine wpOps_store_uninit_exact_pulled_erased (A := arm64V4Arch) (w := .w128)
      (a := a) (v := .v128 (pod16ToU128 v)) (F := F) rfl hAddr hVal ?_
    rw [show Val.encodeLE .w128 (.v128 (pod16ToU128 v)) = pod16Bytes v by
      simp [Val.encodeLE, leBytes128_pod16ToU128]]
    exact hCont
  · refine sepExists_sepConj_elim_left fun v0 => ?_
    refine wpOps_store_full_erased (A := arm64V4Arch) (w := .w128) hAddr (by simp [pod16Bytes_length]) ?_
    rw [hVal, show Val.encodeLE .w128 (.v128 (pod16ToU128 v)) = pod16Bytes v by
      simp [Val.encodeLE, leBytes128_pod16ToU128]]
    exact hCont

/-- Step a `.w128` load of `pod16ToU128 v` from `ptsTo a .full (pod16Bytes v)` and release back
    to `Temp16 a`. -/
theorem wpIntroOps_load_temp16_release {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {ptrVar : VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    {a : BitVec 64} {v : Pod16} {F : SepProp}
    (hAddr : (envGet env ptrVar).as64 = a)
    (hCont : (Temp16 a ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        rest (.v128 (pod16ToU128 v) :: env) k) :
    (ptsTo a .full (pod16Bytes v) ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.load .w128 ptrVar :: rest) env k := by
  rw [← leBytes128_pod16ToU128 v]
  refine wpOps_load_ptsTo_erased (A := arm64V4Arch) (w := .w128) hAddr (by simp) ?_
  rw [val_decodeLE_leBytes128, leBytes128_pod16ToU128]
  exact Entails.trans (sepConj_mono_left F (temp16_of_pod16 a v)) hCont

/-- Step an indirect comparator `callInd` on two `Pod16` values `a`, `b`, framing everything else. -/
theorem wpIntroOps_callInd_cmp {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {fnVar : VarId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    {lt : Pod16 → Pod16 → Bool} {valid : Pod16 → Prop} {cmpMem : SepProp}
    {cmpFn : BitVec 64} {cmpStack : Nat} {a b : Pod16} {F : SepProp}
    (hInd : ext.callsInd cmpFn 1 (pod16IndCmpV4Spec 1 lt valid cmpMem cmpStack))
    (hFn : (envGet env fnVar).as64 = cmpFn)
    (hArgs : envGetList env argVars =
      [.int .w64 a.1, .int .w64 a.2, .int .w64 b.1, .int .w64 b.2])
    (hva : valid a) (hvb : valid b)
    (hCont : ∀ r0 : BitVec 64, r0.getLsbD 0 = lt a b →
      (cmpMem ∗ F) ⊢
        wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
          rest (.int .w64 r0 :: env) k) :
    (cmpMem ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.callInd fnVar 1 argVars :: rest) env k := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  have hInd' : arm64V4Arch.hasCallInd ext (envGet env fnVar).as64 1
      (pod16IndCmpV4Spec 1 lt valid cmpMem cmpStack) := by
    rw [hFn]; exact hInd
  refine wpOps_callInd_mid (A := arm64V4Arch)
    (spec := pod16IndCmpV4Spec 1 lt valid cmpMem cmpStack) (F := F) hInd' ?_ ?_
  · rw [hArgs]
    dsimp only [pod16IndCmpV4Spec, V4CallSpec.ofCallSpecExact, mkV4GprSpec, pod16IndCmpSpec,
      CallSpec.fn4, matchGprList, List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
    exact sepConj_mono_left F (pure_sepConj_intro_left ⟨hva, hvb⟩ (Entails.refl _))
  · intro retVals
    rw [hArgs]
    dsimp only [pod16IndCmpV4Spec, V4CallSpec.ofCallSpecExact, mkV4GprSpec, pod16IndCmpSpec,
      CallSpec.fn4, matchGprList]
    rcases retVals with _ | ⟨v0, restR⟩
    · dsimp only [matchGprList]; exact pure_sepConj_elim_left (fun h : False => h.elim)
    · cases v0 with
      | int w r0 =>
        cases w with
        | w64 =>
          cases restR with
          | nil =>
            dsimp only [matchGprList, List.map, List.reverse_cons, List.reverse_nil, List.nil_append,
              List.singleton_append, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
            change ((⌜r0.getLsbD 0 = lt (a1, a2) (b1, b2)⌝ ∗ cmpMem) ∗ F) ⊢ _
            refine Entails.trans (Q := ⌜r0.getLsbD 0 = lt (a1, a2) (b1, b2)⌝ ∗ (cmpMem ∗ F)) (by sep_perm) ?_
            refine pure_sepConj_elim_left fun hr => ?_
            exact hCont r0 hr
          | cons _ _ =>
            dsimp only [matchGprList]; exact pure_sepConj_elim_left (fun h : False => h.elim)
        | _ => dsimp only [matchGprList]; exact pure_sepConj_elim_left (fun h : False => h.elim)
      | _ => dsimp only [matchGprList]; exact pure_sepConj_elim_left (fun h : False => h.elim)

/-- Return block `B103`: immediately discharges `wpIntroBlk ... 103 []` from `post []`. -/
theorem wpIntro_B103 {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp} {P : SepProp}
    (h : P ⊢ post []) :
    P ⊢ wpIntroBlk ext onExit ab post tailPost 103 [] := by
  prog_enter; prog_term; exact h

/-- Helper: `B103` return when `post []` is `|==> (allocaRes ... ab ∗ Q)`. -/
theorem wpIntro_B103_reclaim {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {lastM16 : BitVec 64} {P Q : SepProp}
    (hQ : P ⊢ Q)
    (hEq : post [] = |==> (allocaRes stdIntrosortPod16Ind_l2.allocas ab ∗ Q)) :
    (IntroAlloca ab lastM16 ∗ P) ⊢ wpIntroBlk ext onExit ab post tailPost 103 [] := by
  refine wpIntro_B103 ?_
  rw [hEq]
  refine Entails.trans (sepConj_mono (allocaRes_of_introAlloca ab lastM16) hQ) ?_
  exact bupd_frame_r _ _

end VerifiedLibraries.Libcxx.Sort

end
