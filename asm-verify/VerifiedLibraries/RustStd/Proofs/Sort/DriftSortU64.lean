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
import VerifiedLibraries.RustStd.Generated.Sort.DriftSortU64Decomp
import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortV5Helpers
import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortV5Helpers
import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortTop
import VerifiedLibraries.RustStd.Proofs.Sort.DriftSortU64Merge
import VerifiedLibraries.RustStd.Proofs.Sort.DriftSortU64Collapse
import VerifiedLibraries.RustStd.Proofs.Sort.DriftSortU64CreateRun

/-!
# `core::slice::sort::stable::drift::sort::<u64 / usize>` Proof (ProofLib V5)

Verifies `driftSortU64CanonAtom` (`299` instructions, `1196` bytes, `7` relocations:
`sqrt_approx`, `quicksort` ×4, `memcpy` ×2) on ProofLib V5 (Tier 0 `MidProg` over the
prebuilt L2 certificate `driftSortU64_l2` / `driftSortU64_lowerSoundWith`).

Exports both `eager = true` (depending only on `driftQuicksortSmallU64Spec`, breaking the
mutual recursion cycle with `quicksort`) and `eager = false` (depending only on
`driftQuicksortU64Spec`, since small-run quicksort at `B7` is unreachable when `eager = false`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Pure.Driftsort
open VerifiedLibraries.RustStd.Generated.Sort.DriftSortU64Decomp

private theorem driftRunStackInv_nil {eager : Bool} {scLen : Nat}
    {runsMem : List (BitVec 64)} {powersMem : List (BitVec 8)}
    (hr : runsMem.length = 66) (hp : powersMem.length = 66) :
    DriftRunStackInv (α := BitVec 64) BitVec.toNat eager scLen runsMem powersMem [] :=
  ⟨hr, hp, by simp, fun _ hi => by simp at hi, fun _ hi => by simp at hi,
   fun _ _ hi => by simp at hi, fun _ hi => by simp at hi, fun _ hi => by simp at hi⟩

private theorem bv64_shl3_top (n : Nat) (hn : n < 2 ^ 60) :
    BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 8 * n < 2 ^ 64)]
  omega

private theorem bv64_shl1_top (n : Nat) (hn : n < 2 ^ 62) :
    BitVec.ofNat 64 n <<< 1 = BitVec.ofNat 64 (2 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 * n < 2 ^ 64)]
  omega

private theorem bv64_x29_sub_74 (base : BitVec 64) :
    (base + 720#64) - 0x4a#64 = base + 646#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; congr 1

private theorem driftRunWord_lshr1 (rLen : Nat) (sorted : Bool) (hBound : rLen < 2 ^ 30) :
    driftRunWord rLen sorted >>> 1 = BitVec.ofNat 64 rLen := by
  apply BitVec.eq_of_toNat_eq
  cases sorted <;>
  · simp only [driftRunWord, ↓reduceIte, Bool.false_eq_true, BitVec.toNat_ushiftRight,
      BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : rLen < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 2 * rLen + 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 2 * rLen + 0 < 2 ^ 64)]
    omega

private theorem driftRunWord_lsb (rLen : Nat) (sorted : Bool) :
    ((driftRunWord rLen sorted &&& 1#64) != 0#64) = sorted := by
  have h := driftRunWord_bit0 (rLen := rLen) (rSorted := sorted)
  cases sorted <;> simp_all

private theorem bv32_qsort_limit_b64 (n : Nat) :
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

private theorem driftSortU64_reclaim_early (ab : AllocaId → BitVec 64)
    (v12 : BitVec 32) (ptr : BitVec 64) :
    (ptsToUninit (ab 0) 12 ∗
     ptsToU32 (ab 0 + 12#64) .full v12 ∗
     ptsToUninit (ab 0 + 16#64) 64 ∗
     ptsToU64 (ab 0 + 80#64) .full ptr ∗
     ptsToUninit (ab 0 + 88#64) 632) ⊢
    |==> ptsToUninit (ab 0) 720 := by
  have h1 := ProofLib.Arm64.V5.ptsToU32_to_uninit (ab 0 + 12#64) v12
  have h2 := ProofLib.Arm64.V5.ptsToU64_to_uninit (ab 0 + 80#64) ptr
  ipm enter as [hp0, h12, hp16, h80, hp88]
  ipm update h12 by h1
  ipm update h80 by h2
  ipm exit
  refine Entails.trans ?_ (bupd_intro _)
  have hSplit1 := ptsToUninit_split (ab 0) 12 708 (by omega)
  have hSplit2 := ptsToUninit_split (ab 0 + 12#64) 4 704 (by omega)
  have hSplit3 := ptsToUninit_split (ab 0 + 16#64) 64 640 (by omega)
  have hSplit4 := ptsToUninit_split (ab 0 + 80#64) 8 632 (by omega)
  have ha1 : (ab 0 + 12#64) + 4#64 = ab 0 + 16#64 := by rw [BitVec.add_assoc]; congr 1
  have ha2 : (ab 0 + 16#64) + 64#64 = ab 0 + 80#64 := by rw [BitVec.add_assoc]; congr 1
  have ha3 : (ab 0 + 80#64) + 8#64 = ab 0 + 88#64 := by rw [BitVec.add_assoc]; congr 1
  rw [ha1] at hSplit2; rw [ha2] at hSplit3; rw [ha3] at hSplit4
  have hFull : ptsToUninit (ab 0) 720 =
      (ptsToUninit (ab 0) 12 ∗ ptsToUninit (ab 0 + 12#64) 4 ∗ ptsToUninit (ab 0 + 16#64) 64 ∗
       ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 88#64) 632) := by
    rw [show (720 : Nat) = 12 + 708 from rfl, hSplit1,
        show (708 : Nat) = 4 + 704 from rfl, hSplit2,
        show (704 : Nat) = 64 + 640 from rfl, hSplit3,
        show (640 : Nat) = 8 + 632 from rfl, hSplit4]
  rw [hFull]; sep_perm

private theorem driftQuicksortU64StackNeed_mono {lim1 lim2 len1 len2 mcs : Nat}
    (hLim : lim1 ≤ lim2) (hLen : len1 ≤ len2) :
    driftQuicksortU64StackNeed lim1 len1 mcs ≤ driftQuicksortU64StackNeed lim2 len2 mcs := by
  dsimp only [driftQuicksortU64StackNeed]
  have hM := median3StackNeed_mono (Nat.div_le_div_right (c := 8) hLen)
  omega

/-- Epilogue handler (`B63 → B65`, calling `quicksort` at `B64` if `curRun.sorted = false`),
    reclaiming the entire 720-byte local stack frame into `post []`. -/
private theorem driftSortU64_blk63_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {eager : Bool} {mcs qsortStack : Nat}
    {ptr scratchPtr cmpPtr scale s48 s56 s72 s96 : BitVec 64}
    {xs0 : List (BitVec 64)}
    {scLen minGood : Nat}
    {runsMem : List (BitVec 64)} {powersMem : List (BitVec 8)}
    {curRun : DriftStackRun (BitVec 64)}
    (hExt : DriftSortMergeExtHyps P ext eager xs0.length mcs qsortStack)
    (hLen2 : 2 ≤ xs0.length) (hLenBound : xs0.length < 2 ^ 30)
    (hScMin : max (xs0.length - xs0.length / 2) 48 ≤ scLen) (hScBound : 8 * scLen ≤ 2 ^ 63)
    (hRunsLen : runsMem.length = 66) (hPowsLen : powersMem.length = 66)
    (hCurValid : DriftStackRunValid BitVec.toNat eager scLen curRun)
    (hOrigEq : curRun.orig = xs0)
    (hPostBupd : (|==> post []) ⊢ post [])
    (hDone : ∀ ys : List (BitVec 64),
      StableSortedByKey BitVec.toNat xs0 ys →
      (ptsToUninit (ab 0) 720 ∗
       ptsTo ptr .full (u64ListBytes ys) ∗
       ptsToUninit scratchPtr (8 * scLen)) ⊢ post []) :
    (ptsTo ptr .full (u64ListBytes curRun.cur) ∗
     ptsToUninit scratchPtr (8 * scLen) ∗
     driftSortU64Pads ab ∗
     driftSortU64FixedSlots ab ptr scratchPtr cmpPtr scale xs0.length scLen minGood eager ∗
     driftSortU64SpillSlots ab s48 s56 s72 s96 ∗
     ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
     ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem)) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
      driftSortU64_l2 ab post tailPost onExit 63
      [.int .w64 (BitVec.ofNat 64 scLen),
       .int .w64 (BitVec.ofNat 64 xs0.length),
       .int .w64 cmpPtr,
       .int .w64 (driftRunWord curRun.orig.length curRun.sorted)] := by
  have hLsb := driftRunWord_lsb curRun.orig.length curRun.sorted
  prog_enter
  prog_pure_n 4
  rw [hLsb]
  cases hSorted : curRun.sorted with
  | true =>
    dsimp only [wpOps]
    refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
      (cond := true) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
    simp only [↓reduceIte, envGetList, List.map, 
      ]
    prog_enter
    dsimp only [wpOps, wpTerm, envGetList, List.map]
    have hSt : StableSortedByKey BitVec.toNat xs0 curRun.cur := by
      rw [← hOrigEq]; exact hCurValid.2.1 hSorted
    have hRec := driftSortU64_frame_reclaim ab ptr scratchPtr cmpPtr scale s48 s56 s72 s96
      xs0.length scLen minGood eager runsMem powersMem hRunsLen hPowsLen
    refine Entails.trans ?_ (Entails.trans (bupd_mono (hDone curRun.cur hSt)) hPostBupd)
    refine Entails.trans ?_ (bupd_frame_r _ _)
    refine Entails.trans ?_ (sepConj_mono hRec (Entails.refl _))
    sep_perm
  | false =>
    dsimp only [wpOps]
    refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
      (cond := false) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
    simp only [Bool.false_eq_true, ↓reduceIte, envGetList, envGet, List.map, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    have ⟨hEagF, hCurEqOrig, hLeSc⟩ := hCurValid.2.2 hSorted
    rw [hOrigEq] at hCurEqOrig hLeSc
    rw [hCurEqOrig]
    dsimp only [driftSortU64FixedSlots]
    prog_enter
    prog_pure_n 3
    prog_load
    prog_pure_n 2
    prog_load
    prog_pure_n 16
    have hQs := hExt.hQsortLazy hEagF xs0 scLen (driftsortQsortMaxLimit xs0.length)
      (Nat.le_refl _) (Nat.le_refl _)
    have hLimLt : driftsortQsortMaxLimit xs0.length < 2 ^ 32 := by
      rw [driftsortQsortLimit_eq_two_mul_log2 (by omega) (by omega)]
      have hLog : Nat.log2 xs0.length < 64 := (Nat.log2_lt (by omega)).mpr (by omega)
      omega
    prog_ext_call! hQs => _
    · exact hExt.hP1
    · dsimp only [ABI.V2.CallSpec.a64, List.map, ABI.V2.CallSpec.listGetD, ABI.V2.AbiVal.as64,
        ancPivotU64Res]
      refine ⟨rfl, rfl, bv32_qsort_limit_b64 xs0.length, hLimLt, hLenBound, by omega, hScBound⟩
    · dsimp only [ABI.V2.CallSpec.a64, List.map, ABI.V2.CallSpec.listGetD, ABI.V2.AbiVal.as64,
        ancPivotU64Res]
      refine Entails.trans (by sep_perm) ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun ys => ?_
      refine Entails.trans (by rw [sepConj_assoc]; exact Entails.refl _) ?_
      refine pure_sepConj_elim_left fun hSt => ?_
      prog_steps_block
      have hRec := driftSortU64_frame_reclaim ab ptr scratchPtr cmpPtr scale s48 s56 s72 s96
        xs0.length scLen minGood eager runsMem powersMem hRunsLen hPowsLen
      refine Entails.trans ?_ (Entails.trans (bupd_mono (hDone ys hSt)) hPostBupd)
      refine Entails.trans ?_ (bupd_frame_r _ _)
      refine Entails.trans ?_ (sepConj_mono hRec (Entails.refl _))
      dsimp only [driftSortU64FixedSlots]
      refine Entails.trans (by sep_perm : _ ⊢ ⌜(0#64 : BitVec 64) = 0#64⌝ ∗ _)
        (pure_sepConj_elim_left fun _ => by sep_perm)

/-- `B39` handler: stores `curRunWord` into `runs[top]` and `power.truncate 8` into `powers[top]`,
    then jumps to `B63` if `len ≤ scanPos` or `B40` if `scanPos < len`. -/
private theorem driftSortU64_blk39_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {curRunWord powerWord nextRunWord cmpPtr : BitVec 64}
    {scLen len scanPos top : Nat}
    {runsMem : List (BitVec 64)} {powersMem : List (BitVec 8)}
    {F : SepProp}
    (hLenBound : len < 2 ^ 30) (hScanLe : scanPos ≤ len)
    (hRunsLen : runsMem.length = 66) (hPowsLen : powersMem.length = 66)
    (hTopLt : top < 66)
    (hCont63 : len ≤ scanPos →
      (ptsTo (ab 0 + 112#64) .full (u64ListBytes (runsMem.set top curRunWord)) ∗
       ptsTo (ab 0 + 646#64) .full (u8ListBytes (powersMem.set top (powerWord.truncate 8))) ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        driftSortU64_l2 ab post tailPost onExit 63
        [.int .w64 (BitVec.ofNat 64 scLen),
         .int .w64 (BitVec.ofNat 64 len),
         .int .w64 cmpPtr,
         .int .w64 curRunWord])
    (hCont40 : scanPos < len →
      (ptsTo (ab 0 + 112#64) .full (u64ListBytes (runsMem.set top curRunWord)) ∗
       ptsTo (ab 0 + 646#64) .full (u8ListBytes (powersMem.set top (powerWord.truncate 8))) ∗ F) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
        driftSortU64_l2 ab post tailPost onExit 40
        [.int .w64 (BitVec.ofNat 64 scLen),
         .int .w64 (ab 0 + 720#64),
         .int .w64 (BitVec.ofNat 64 len),
         .int .w64 cmpPtr,
         .int .w64 (BitVec.ofNat 64 scanPos),
         .int .w64 (BitVec.ofNat 64 top),
         .int .w64 nextRunWord]) :
    (ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
     ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem) ∗ F) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
      driftSortU64_l2 ab post tailPost onExit 39
      [.int .w64 (BitVec.ofNat 64 scLen),
       .int .w64 (ab 0 + 720#64),
       .int .w64 (BitVec.ofNat 64 len),
       .int .w64 cmpPtr,
       .int .w64 (BitVec.ofNat 64 scanPos),
       .int .w64 curRunWord,
       .int .w64 (BitVec.ofNat 64 top),
       .int .w64 powerWord,
       .int .w64 nextRunWord] := by
  prog_enter
  prog_pure_n 4
  have hShlTop := bv64_shl3_top top (by omega)
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗ _)
    (wpOps_store_u64List (base := ab 0 + 112#64) (xs := runsMem) (i := top) (v := curRunWord)
      (by simp [Val.as64, hShlTop]) rfl (by omega) ?_)
  prog_pure_n 4
  have hSub74 := bv64_x29_sub_74 (ab 0)
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem) ∗ _)
    (wpOps_store_u8List (base := ab 0 + 646#64) (xs := powersMem) (i := top) (v := powerWord.truncate 8)
      (by simp [Val.as64]) rfl (by omega) ?_)
  prog_pure_n 1
  have hCmp : (BitVec.ofNat 64 len).ule (BitVec.ofNat 64 scanPos) = decide (len ≤ scanPos) := by
    simp only [BitVec.ule, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : len < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : scanPos < 2 ^ 64)]
  rw [hCmp]
  by_cases hEnd : len ≤ scanPos
  · simp only [hEnd, decide_true]
    dsimp only [wpOps]
    refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
      (cond := true) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
    simp only [↓reduceIte, envGetList, envGet, List.map, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    refine Entails.trans ?_ (hCont63 hEnd)
    sep_perm
  · simp only [hEnd, decide_false]
    dsimp only [wpOps]
    refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
      (cond := false) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
    simp only [Bool.false_eq_true, ↓reduceIte, envGetList, envGet, List.map, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    refine Entails.trans ?_ (hCont40 (by omega))
    sep_perm

/-- Final run-stack collapse at `B8` (`scanPos = xs0.length`, `power = 0`):
    collapses all remaining stack runs down to a single full run covering `xs0` and exits via `B63`. -/
private theorem driftSortU64_blk8_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {eager : Bool} {mcs qsortStack : Nat}
    {ptr scratchPtr cmpPtr scale s48 s56 s72 s96 : BitVec 64}
    {xs0 : List (BitVec 64)}
    {scLen minGood : Nat}
    {runsMem : List (BitVec 64)} {powersMem : List (BitVec 8)}
    {st : List (DriftStackRun (BitVec 64) × Nat)}
    {curRun : DriftStackRun (BitVec 64)}
    (hExt : DriftSortMergeExtHyps P ext eager xs0.length mcs qsortStack)
    (hLen2 : 2 ≤ xs0.length) (hLenBound : xs0.length < 2 ^ 30)
    (hScMin : max (xs0.length - xs0.length / 2) 48 ≤ scLen) (hScBound : 8 * scLen ≤ 2 ^ 63)
    (hStInv : DriftRunStackInv BitVec.toNat eager scLen runsMem powersMem st)
    (hCurValid : DriftStackRunValid BitVec.toNat eager scLen curRun)
    (hOrigEq : driftStackRunsOrig st ++ curRun.orig = xs0)
    (hPostBupd : (|==> post []) ⊢ post [])
    (hDone : ∀ ys : List (BitVec 64),
      StableSortedByKey BitVec.toNat xs0 ys →
      (ptsToUninit (ab 0) 720 ∗
       ptsTo ptr .full (u64ListBytes ys) ∗
       ptsToUninit scratchPtr (8 * scLen)) ⊢ post []) :
    (ptsTo ptr .full (u64ListBytes (driftStackRunsCur st ++ curRun.cur)) ∗
     ptsToUninit scratchPtr (8 * scLen) ∗
     driftSortU64Pads ab ∗
     driftSortU64FixedSlots ab ptr scratchPtr cmpPtr scale xs0.length scLen minGood eager ∗
     driftSortU64SpillSlots ab s48 s56 s72 s96 ∗
     ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
     ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem)) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
      driftSortU64_l2 ab post tailPost onExit 8
      [.int .w64 (BitVec.ofNat 64 scLen),
       .int .w64 (ab 0 + 720#64),
       .int .w64 (BitVec.ofNat 64 xs0.length),
       .int .w64 cmpPtr,
       .int .w64 (BitVec.ofNat 64 xs0.length),
       .int .w64 (driftRunWord curRun.orig.length curRun.sorted),
       .int .w64 (BitVec.ofNat 64 (st.length + 1))] := by
  have hStLe := hStInv.length_le_63
  prog_enter
  prog_pure_n 4
  have hCmp2 : (2#64 : BitVec 64).ule (BitVec.ofNat 64 (st.length + 1)) =
      decide (1 ≤ st.length) := by
    simp only [BitVec.ule, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : st.length + 1 < 2 ^ 64)]
    by_cases h : 1 ≤ st.length <;> simp [h] <;> omega
  rw [hCmp2]
  by_cases hStPos : 1 ≤ st.length
  · simp only [hStPos, decide_true]
    dsimp only [wpOps]
    refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
      (cond := true) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
    simp only [↓reduceIte, envGetList, envGet, List.map, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    have hOrigTake : driftStackRunsOrig st ++ curRun.orig = xs0.take xs0.length := by
      simpa using hOrigEq
    have hDrop : xs0.drop xs0.length = [] := by simp
    refine Entails.trans ?_ (driftSortU64_collapse_wp hExt
      (ab := ab) (ptr := ptr) (scratchPtr := scratchPtr) (cmpPtr := cmpPtr) (scale := scale)
      (nextRunWord := 1#64) (s48 := s48) (s56 := s56) (s72 := s72) (s96 := s96)
      (xs0 := xs0) (scLen := scLen) (minGood := minGood) (scanPos := xs0.length) (power := 0)
      (runsMem := runsMem) (powersMem := powersMem) (st := st) (curRun := curRun)
      (F := driftSortU64Pads ab)
      hLenBound hScMin hScBound (by omega) hStPos hStInv hCurValid (Nat.le_refl _) hOrigTake ?_)
    · rw [hDrop, List.append_nil]; sep_perm
    · intro st' curRun' hStInv' hCurValid' hAllLt0 hOrigEq'
      -- `power = 0` forces `st' = []`!
      have hStNil : st' = [] := by
        cases st' with
        | nil => rfl
        | cons hd tl =>
          have h1 := hStInv'.pow_ge_succ 0 (by simp)
          have h2 := hAllLt0 0 (by simp)
          omega
      subst hStNil
      simp only [List.length_nil, Nat.zero_add, driftStackRunsOrig, driftStackRunsCur,
        List.map_nil, List.flatten_nil, List.nil_append, List.take_length, List.drop_length,
        List.append_nil] at hOrigEq' ⊢
      refine Entails.trans ?_ (driftSortU64_blk39_wp
        (curRunWord := driftRunWord curRun'.orig.length curRun'.sorted)
        (powerWord := BitVec.ofNat 64 0) (nextRunWord := 1#64) (cmpPtr := cmpPtr)
        (scLen := scLen) (len := xs0.length) (scanPos := xs0.length) (top := 1)
        (runsMem := runsMem) (powersMem := powersMem)
        (F := ptsTo ptr .full (u64ListBytes curRun'.cur) ∗
              ptsToUninit scratchPtr (8 * scLen) ∗
              driftSortU64Pads ab ∗
              driftSortU64FixedSlots ab ptr scratchPtr cmpPtr scale xs0.length scLen minGood eager ∗
              driftSortU64SpillSlots ab ((ptr - 8#64) + BitVec.ofNat 64 (8 * xs0.length))
                1#64 (BitVec.ofNat 64 xs0.length) (BitVec.ofNat 64 0))
        hLenBound (Nat.le_refl _) hStInv'.hruns_len hStInv'.hpow_len (by omega)
        (fun _ => by
          refine Entails.trans ?_ (driftSortU64_blk63_wp
            (scale := scale) (s48 := (ptr - 8#64) + BitVec.ofNat 64 (8 * xs0.length))
            (s56 := 1#64) (s72 := BitVec.ofNat 64 xs0.length) (s96 := BitVec.ofNat 64 0)
            (minGood := minGood)
            (runsMem := runsMem.set 1 (driftRunWord curRun'.orig.length curRun'.sorted))
            (powersMem := powersMem.set 1 ((BitVec.ofNat 64 0).truncate 8))
            hExt hLen2 hLenBound hScMin hScBound
            (by rw [List.length_set]; exact hStInv'.hruns_len)
            (by rw [List.length_set]; exact hStInv'.hpow_len) hCurValid' hOrigEq'
            hPostBupd hDone)
          sep_perm)
        (fun hLt => by omega))
      sep_perm
  · -- `st = []`, `top = 1`: `B9 → B39 → B63`
    have hStNil : st = [] := by cases st with | nil => rfl | cons _ _ => simp at hStPos
    subst hStNil
    simp only [List.length_nil, Nat.zero_add,
      driftStackRunsOrig, driftStackRunsCur, List.map_nil, List.flatten_nil,
      List.nil_append] at hOrigEq ⊢
    dsimp only [wpOps]
    refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
      (cond := false) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
    simp only [Bool.false_eq_true, ↓reduceIte, envGetList, envGet, List.map, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    prog_enter
    dsimp only [wpOps, wpTerm, envGetList, envGet, List.map, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    refine Entails.trans ?_ (driftSortU64_blk39_wp
      (curRunWord := driftRunWord curRun.orig.length curRun.sorted)
      (powerWord := 0#64) (nextRunWord := 1#64) (cmpPtr := cmpPtr)
      (scLen := scLen) (len := xs0.length) (scanPos := xs0.length) (top := 1)
      (runsMem := runsMem) (powersMem := powersMem)
      (F := ptsTo ptr .full (u64ListBytes curRun.cur) ∗
            ptsToUninit scratchPtr (8 * scLen) ∗
            driftSortU64Pads ab ∗
            driftSortU64FixedSlots ab ptr scratchPtr cmpPtr scale xs0.length scLen minGood eager ∗
            driftSortU64SpillSlots ab s48 s56 s72 s96)
      hLenBound (Nat.le_refl _) hStInv.hruns_len hStInv.hpow_len (by omega)
      (fun _ => by
        refine Entails.trans ?_ (driftSortU64_blk63_wp
          (scale := scale) (s48 := s48) (s56 := s56) (s72 := s72) (s96 := s96)
          (minGood := minGood)
          (runsMem := runsMem.set 1 (driftRunWord curRun.orig.length curRun.sorted))
          (powersMem := powersMem.set 1 ((0#64 : BitVec 64).truncate 8))
          hExt hLen2 hLenBound hScMin hScBound
          (by rw [List.length_set]; exact hStInv.hruns_len)
          (by rw [List.length_set]; exact hStInv.hpow_len) hCurValid hOrigEq
          hPostBupd hDone)
        sep_perm)
      (fun hLt => by omega))
    sep_perm

/-- Main outer powersort loop (`B5 → create_run → B14 → collapse → B39 → B40 → B41/B8 → B63`). -/
private theorem driftSortU64_outer_loop_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {eager : Bool} {mcs qsortStack : Nat}
    {ptr scratchPtr cmpPtr s48 s56 s72 s96 : BitVec 64}
    {xs0 : List (BitVec 64)}
    {scLen minGood : Nat}
    {runsMem : List (BitVec 64)} {powersMem : List (BitVec 8)}
    (hExt : DriftSortMergeExtHyps P ext eager xs0.length mcs qsortStack)
    (hQsortSmall : eager = true →
      ∀ (ys : List (BitVec 64)) (sc : Nat), ys.length ≤ 32 →
        ext.calls 1 2 (V4CallSpec.ofCallSpecExact 2 7 0 (driftQuicksortSmallU64Spec ys sc)))
    (hLen2 : 2 ≤ xs0.length) (hLenBound : xs0.length < 2 ^ 30)
    (hMinGoodPos : 1 ≤ minGood) (hMinGoodLeSc : minGood ≤ scLen)
    (hScMin : max (xs0.length - xs0.length / 2) 48 ≤ scLen) (hScBound : 8 * scLen ≤ 2 ^ 63)
    (hRunsLen : runsMem.length = 66) (hPowsLen : powersMem.length = 66)
    (hPostBupd : (|==> post []) ⊢ post [])
    (hDone : ∀ ys : List (BitVec 64),
      StableSortedByKey BitVec.toNat xs0 ys →
      (ptsToUninit (ab 0) 720 ∗
       ptsTo ptr .full (u64ListBytes ys) ∗
       ptsToUninit scratchPtr (8 * scLen)) ⊢ post []) :
    let scale := BitVec.ofNat 64 ((2 ^ 62 + xs0.length - 1) / xs0.length)
    (ptsTo ptr .full (u64ListBytes xs0) ∗
     ptsToUninit scratchPtr (8 * scLen) ∗
     driftSortU64Pads ab ∗
     driftSortU64FixedSlots ab ptr scratchPtr cmpPtr scale xs0.length scLen minGood eager ∗
     driftSortU64SpillSlots ab s48 s56 s72 s96 ∗
     ptsTo (ab 0 + 112#64) .full (u64ListBytes runsMem) ∗
     ptsTo (ab 0 + 646#64) .full (u8ListBytes powersMem)) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
      driftSortU64_l2 ab post tailPost onExit 5
      [.int .w64 (BitVec.ofNat 64 scLen),
       .int .w64 (ab 0 + 720#64),
       .int .w64 (BitVec.ofNat 64 xs0.length),
       .int .w64 cmpPtr,
       .int .w64 0#64,
       .int .w64 1#64,
       .int .w64 0#64,
       .int .w64 (BitVec.ofNat 64 xs0.length)] := by
  intro scale
  let LoopPre : Nat → List Val → SepProp := fun remLen args =>
    ∃ₛ (scanPos : Nat) (runsM : List (BitVec 64)) (powersM : List (BitVec 8))
       (t48 t56 t72 t96 : BitVec 64) (isInit : Bool),
    ⌜remLen = xs0.length - scanPos ∧ 1 ≤ remLen ∧ scanPos < xs0.length ∧
      runsM.length = 66 ∧ powersM.length = 66⌝ ∗
    (if isInit then
      ⌜scanPos = 0 ∧
        args = [.int .w64 (BitVec.ofNat 64 scLen),
                .int .w64 (ab 0 + 720#64),
                .int .w64 (BitVec.ofNat 64 xs0.length),
                .int .w64 cmpPtr,
                .int .w64 0#64,
                .int .w64 1#64,
                .int .w64 0#64,
                .int .w64 (BitVec.ofNat 64 xs0.length)]⌝ ∗
      ptsTo ptr .full (u64ListBytes xs0)
    else
      ∃ₛ (st : List (DriftStackRun (BitVec 64) × Nat)) (curRun : DriftStackRun (BitVec 64)),
      ⌜DriftRunStackInv BitVec.toNat eager scLen runsM powersM st ∧
        DriftStackRunValid BitVec.toNat eager scLen curRun ∧
        driftStackRunsOrig st ++ curRun.orig = xs0.take scanPos ∧
        args = [.int .w64 (BitVec.ofNat 64 scLen),
                .int .w64 (ab 0 + 720#64),
                .int .w64 (BitVec.ofNat 64 xs0.length),
                .int .w64 cmpPtr,
                .int .w64 (BitVec.ofNat 64 scanPos),
                .int .w64 (driftRunWord curRun.orig.length curRun.sorted),
                .int .w64 (BitVec.ofNat 64 (st.length + 1)),
                .int .w64 (BitVec.ofNat 64 (xs0.length - scanPos))]⌝ ∗
      ptsTo ptr .full (u64ListBytes (driftStackRunsCur st ++ curRun.cur ++ xs0.drop scanPos))) ∗
    ptsToUninit scratchPtr (8 * scLen) ∗
    driftSortU64Pads ab ∗
    driftSortU64FixedSlots ab ptr scratchPtr cmpPtr scale xs0.length scLen minGood eager ∗
    driftSortU64SpillSlots ab t48 t56 t72 t96 ∗
    ptsTo (ab 0 + 112#64) .full (u64ListBytes runsM) ∗
    ptsTo (ab 0 + 646#64) .full (u8ListBytes powersM)
  have hLoop := wpBlockTerm_loop_gen
    (A := progArch arm64V4Arch .erased P ext cfg onExit) (lm := .erased)
    (envCtx := ext) (cfg := cfg) (fn := driftSortU64_l2) (ab := ab)
    (post := post) (tailPost := tailPost) (onExit := onExit) 5 LoopPre (by
    intro remLen args ih
    dsimp only [LoopPre]
    refine sepExists_elim fun scanPos => sepExists_elim fun runsM => sepExists_elim fun powersM =>
      sepExists_elim fun t48 => sepExists_elim fun t56 => sepExists_elim fun t72 =>
      sepExists_elim fun t96 => sepExists_elim fun isInit =>
      pure_sepConj_elim_left fun ⟨hRemEq, hRemPos, hScanLt, hRL, hPL⟩ => ?_
    -- Shared B40 continuation: advances `(scanPos, top, curRun)` to `(scanPos + nextRun.orig.length, st'.length + 1, nextRun)`
    have hBlk40 : ∀ (st' : List (DriftStackRun (BitVec 64) × Nat))
        (nextRun : DriftStackRun (BitVec 64))
        (runsM' : List (BitVec 64)) (powersM' : List (BitVec 8))
        (u48 u56 u72 u96 : BitVec 64),
        DriftRunStackInv BitVec.toNat eager scLen runsM' powersM' st' →
        DriftStackRunValid BitVec.toNat eager scLen nextRun →
        driftStackRunsOrig st' = xs0.take scanPos →
        scanPos + nextRun.orig.length ≤ xs0.length →
        nextRun.orig = (xs0.drop scanPos).take nextRun.orig.length →
        (ptsTo ptr .full (u64ListBytes (driftStackRunsCur st' ++ nextRun.cur ++
            (xs0.drop scanPos).drop nextRun.orig.length)) ∗
         ptsToUninit scratchPtr (8 * scLen) ∗
         driftSortU64Pads ab ∗
         driftSortU64FixedSlots ab ptr scratchPtr cmpPtr scale xs0.length scLen minGood eager ∗
         driftSortU64SpillSlots ab u48 u56 u72 u96 ∗
         ptsTo (ab 0 + 112#64) .full (u64ListBytes runsM') ∗
         ptsTo (ab 0 + 646#64) .full (u8ListBytes powersM')) ⊢
        wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
          driftSortU64_l2 ab post tailPost onExit 40
          [.int .w64 (BitVec.ofNat 64 scLen),
           .int .w64 (ab 0 + 720#64),
           .int .w64 (BitVec.ofNat 64 xs0.length),
           .int .w64 cmpPtr,
           .int .w64 (BitVec.ofNat 64 scanPos),
           .int .w64 (BitVec.ofNat 64 st'.length),
           .int .w64 (driftRunWord nextRun.orig.length nextRun.sorted)] := by
      intro st' nextRun runsM' powersM' u48 u56 u72 u96 hStInv' hNextValid hStOrig hNextLe hNextTake
      have hNextPos : 1 ≤ nextRun.orig.length := hNextValid.1
      have hStLe63 := hStInv'.length_le_63
      prog_enter
      prog_pure_n 9
      have hLshr := driftRunWord_lshr1 nextRun.orig.length nextRun.sorted (by omega)
      have hScanNext : BitVec.ofNat 64 scanPos + BitVec.ofNat 64 nextRun.orig.length =
          BitVec.ofNat 64 (scanPos + nextRun.orig.length) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : scanPos < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : nextRun.orig.length < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : scanPos + nextRun.orig.length < 2 ^ 64)]
      have hTopNext : BitVec.ofNat 64 st'.length + 1#64 = BitVec.ofNat 64 (st'.length + 1) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : st'.length < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : st'.length + 1 < 2 ^ 64)]
      have hRemNext : BitVec.ofNat 64 xs0.length - BitVec.ofNat 64 (scanPos + nextRun.orig.length) =
          BitVec.ofNat 64 (xs0.length - (scanPos + nextRun.orig.length)) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : xs0.length < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : scanPos + nextRun.orig.length < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : xs0.length - (scanPos + nextRun.orig.length) < 2 ^ 64)]
        omega
      rw [hLshr, hScanNext, hTopNext, hRemNext]
      have hOrigCombined : driftStackRunsOrig st' ++ nextRun.orig =
          xs0.take (scanPos + nextRun.orig.length) := by
        have hSplit := (List.take_append_drop scanPos (xs0.take (scanPos + nextRun.orig.length))).symm
        rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take,
            show scanPos + nextRun.orig.length - scanPos = nextRun.orig.length by omega] at hSplit
        rw [hStOrig, hSplit, ← hNextTake]
      have hDropCombined : (xs0.drop scanPos).drop nextRun.orig.length =
          xs0.drop (scanPos + nextRun.orig.length) := by
        rw [List.drop_drop]
      have hCmpEnd : (BitVec.ofNat 64 xs0.length).ule
          (BitVec.ofNat 64 (scanPos + nextRun.orig.length)) =
          decide (xs0.length ≤ scanPos + nextRun.orig.length) := by
        simp only [BitVec.ule, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : xs0.length < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : scanPos + nextRun.orig.length < 2 ^ 64)]
      rw [hCmpEnd]
      by_cases hAllDone : xs0.length ≤ scanPos + nextRun.orig.length
      · have hEqLen : scanPos + nextRun.orig.length = xs0.length := by omega
        simp only [hAllDone, decide_true]
        dsimp only [wpOps]
        refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
          (cond := true) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
        simp only [↓reduceIte, envGetList, envGet, List.map, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        rw [hEqLen] at hOrigCombined hDropCombined ⊢
        simp only [List.take_length] at hOrigCombined
        rw [hDropCombined, List.drop_length, List.append_nil]
        exact driftSortU64_blk8_wp hExt hLen2 hLenBound hScMin hScBound
          hStInv' hNextValid hOrigCombined hPostBupd hDone
      · simp only [hAllDone, decide_false]
        dsimp only [wpOps]
        refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
          (cond := false) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
        simp only [Bool.false_eq_true, ↓reduceIte, envGetList, envGet, List.map, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        -- B41 → B5 (recursive step via `ih`)
        prog_enter
        dsimp only [wpOps, wpTerm, envGetList, envGet, List.map, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        let scanPos' := scanPos + nextRun.orig.length
        refine Entails.trans ?_ (ih (xs0.length - scanPos') _ (by omega))
        dsimp only [LoopPre]
        refine Entails.trans ?_ (sepExists_intro _ scanPos')
        refine Entails.trans ?_ (sepExists_intro _ runsM')
        refine Entails.trans ?_ (sepExists_intro _ powersM')
        refine Entails.trans ?_ (sepExists_intro _ u48)
        refine Entails.trans ?_ (sepExists_intro _ u56)
        refine Entails.trans ?_ (sepExists_intro _ u72)
        refine Entails.trans ?_ (sepExists_intro _ u96)
        refine Entails.trans ?_ (sepExists_intro _ false)
        refine Entails.trans ?_ (pure_sepConj_intro_left ⟨rfl, by omega, by omega,
          hStInv'.hruns_len, hStInv'.hpow_len⟩ (Entails.refl _))
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine Entails.trans ?_ (sepConj_mono (sepExists_intro _ st') (Entails.refl _))
        refine Entails.trans ?_ (sepConj_mono (sepExists_intro _ nextRun) (Entails.refl _))
        refine Entails.trans ?_ (sepConj_mono
          (pure_sepConj_intro_left ⟨hStInv', hNextValid, hOrigCombined, rfl⟩ (Entails.refl _))
          (Entails.refl _))
        rw [hDropCombined]; sep_perm
    -- Split `isInit = true` (first iteration: `top = 0, scanPos = 0`) vs `isInit = false` (`top ≥ 1`)
    cases isInit with
    | true =>
      simp only [↓reduceIte]
      refine Entails.trans (by rw [sepConj_assoc]; exact Entails.refl _) ?_
      refine pure_sepConj_elim_left fun ⟨hScan0, hArgs⟩ => ?_
      subst hScan0 hArgs
      have hCreate := driftSortU64_create_run_wp
        (cfg := cfg) (post := post) (tailPost := tailPost) (onExit := onExit)
        (ab := ab) (ptr := ptr) (scratchPtr := scratchPtr) (cmpPtr := cmpPtr) (scale := scale)
        (curRunWord := 1#64) (pref := []) (remSlice := xs0)
        (scLen := scLen) (minGood := minGood) (top := 0)
        (F := driftSortU64Pads ab ∗ driftSortU64SpillSlots ab t48 t56 t72 t96 ∗
              ptsTo (ab 0 + 112#64) .full (u64ListBytes runsM) ∗
              ptsTo (ab 0 + 646#64) .full (u8ListBytes powersM))
        hExt.hP1 hQsortSmall (by omega) (by simp; omega) hMinGoodPos hMinGoodLeSc
        (by omega) hScBound (fun nextRun hNextValid hNextLe hNextOrig => by
          simp only [List.length_nil, Nat.zero_add, List.nil_append] at *
          -- B14 with `top = 0`: `0 < 2` is true → B39 writes dummy `runs[0]`/`powers[0]` → B40!
          dsimp only [driftSortU64FixedSlots]
          prog_enter
          prog_pure_n 3; prog_load; prog_pure_n 12
          dsimp only [wpOps]
          refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
            (cond := true) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
          simp only [↓reduceIte, envGetList, envGet, List.map, List.getD,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
          refine Entails.trans ?_ (driftSortU64_blk39_wp
            (curRunWord := 1#64) (nextRunWord := driftRunWord nextRun.orig.length nextRun.sorted)
            (cmpPtr := cmpPtr) (scLen := scLen) (len := xs0.length) (scanPos := 0) (top := 0)
            (runsMem := runsM) (powersMem := powersM)
            (F := ptsTo ptr .full (u64ListBytes (nextRun.cur ++ xs0.drop nextRun.orig.length)) ∗
                  ptsToUninit scratchPtr (8 * scLen) ∗
                  driftSortU64Pads ab ∗
                  driftSortU64FixedSlots ab ptr scratchPtr cmpPtr scale xs0.length scLen minGood eager ∗
                  driftSortU64SpillSlots ab t48 t56 t72 t96)
            hLenBound (by omega) hRL hPL (by omega)
            (fun hGe => by omega)
            (fun _ => by
              have hP : ∀ (pw : BitVec 8),
                  (ptsTo (ab 0 + 112#64) .full (u64ListBytes (runsM.set 0 1#64)) ∗
                   ptsTo (ab 0 + 646#64) .full (u8ListBytes (powersM.set 0 pw)) ∗
                   (ptsTo ptr .full (u64ListBytes (nextRun.cur ++ xs0.drop nextRun.orig.length)) ∗
                    ptsToUninit scratchPtr (8 * scLen) ∗
                    driftSortU64Pads ab ∗
                    driftSortU64FixedSlots ab ptr scratchPtr cmpPtr scale xs0.length scLen minGood eager ∗
                    driftSortU64SpillSlots ab t48 t56 t72 t96)) ⊢ _ := fun pw => by
                refine Entails.trans ?_ (hBlk40 [] nextRun
                  (runsM.set 0 1#64) (powersM.set 0 pw) t48 t56 t72 t96
                  (driftRunStackInv_nil (by simp [hRL]) (by simp [hPL]))
                  hNextValid (by simp [driftStackRunsOrig]) (by omega) (by simpa using hNextOrig))
                simp only [driftStackRunsCur, List.map_nil, List.flatten_nil, List.nil_append, List.drop_zero]; sep_perm
              exact hP _))
          dsimp only [driftSortU64FixedSlots]; sep_perm)
      simp only [List.length_nil, Nat.zero_add, List.nil_append] at hCreate
      refine Entails.trans ?_ hCreate
      sep_perm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun st => ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun curRun => ?_
      refine Entails.trans (by rw [sepConj_assoc]; exact Entails.refl _) ?_
      refine pure_sepConj_elim_left fun ⟨hStInv, hCurValid, hOrigEq, hArgs⟩ => ?_
      subst hArgs
      have hPrefLen : (driftStackRunsCur st ++ curRun.cur).length = scanPos := by
        have h1 := hStInv.cur_length_eq_orig
        have h2 : curRun.cur.length = curRun.orig.length := by
          cases hS : curRun.sorted with
          | true => exact StableSortedByKey.length_eq (hCurValid.2.1 hS)
          | false => rw [(hCurValid.2.2 hS).2.1]
        have h3 := congrArg List.length hOrigEq
        simp only [List.length_append, List.length_take] at h3 ⊢; omega
      have hRemLenEq : (xs0.drop scanPos).length = xs0.length - scanPos := List.length_drop
      have hCurLeScan : curRun.orig.length ≤ scanPos := by
        have h3 := congrArg List.length hOrigEq
        simp only [List.length_append, List.length_take] at h3; omega
      have hCreate := driftSortU64_create_run_wp
        (cfg := cfg) (post := post) (tailPost := tailPost) (onExit := onExit)
        (ab := ab) (ptr := ptr) (scratchPtr := scratchPtr) (cmpPtr := cmpPtr) (scale := scale)
        (curRunWord := driftRunWord curRun.orig.length curRun.sorted)
        (pref := driftStackRunsCur st ++ curRun.cur) (remSlice := xs0.drop scanPos)
        (scLen := scLen) (minGood := minGood) (top := st.length + 1)
        (F := driftSortU64Pads ab ∗ driftSortU64SpillSlots ab t48 t56 t72 t96 ∗
              ptsTo (ab 0 + 112#64) .full (u64ListBytes runsM) ∗
              ptsTo (ab 0 + 646#64) .full (u8ListBytes powersM))
        hExt.hP1 hQsortSmall (by omega) (by omega) hMinGoodPos hMinGoodLeSc
        (by omega) hScBound (fun nextRun hNextValid hNextLe hNextOrig => by
          rw [hPrefLen, hRemLenEq, show scanPos + (xs0.length - scanPos) = xs0.length by omega]
          -- B14: compute powersort `power` using `powersort_power_eq`!
          dsimp only [driftSortU64FixedSlots]
          prog_enter
          prog_pure_n 3; prog_load; prog_pure_n 12
          have hShl1 := bv64_shl1_top scanPos (by omega)
          have hLshrCur := driftRunWord_lshr1 curRun.orig.length curRun.sorted (by omega)
          have hLshrNext := driftRunWord_lshr1 nextRun.orig.length nextRun.sorted (by omega)
          have hSubA : BitVec.ofNat 64 (2 * scanPos) - BitVec.ofNat 64 curRun.orig.length =
              BitVec.ofNat 64 (2 * scanPos - curRun.orig.length) := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : 2 * scanPos < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : curRun.orig.length < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 2 * scanPos - curRun.orig.length < 2 ^ 64)]
            omega
          have hAddB : BitVec.ofNat 64 (2 * scanPos) + BitVec.ofNat 64 nextRun.orig.length =
              BitVec.ofNat 64 (2 * scanPos + nextRun.orig.length) := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : 2 * scanPos < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : nextRun.orig.length < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 2 * scanPos + nextRun.orig.length < 2 ^ 64)]
          rw [hShl1, hLshrCur, hLshrNext, hSubA, hAddB]
          have hPow := powersort_power_eq (len := xs0.length) (scanPos := scanPos)
            (curLen := curRun.orig.length) (nextLen := nextRun.orig.length)
            hLen2 hLenBound hCurLeScan (by omega) hNextValid.1
          let pNat := ((BitVec.ofNat 64 (2 * scanPos + nextRun.orig.length) * scale) ^^^
              (BitVec.ofNat 64 (2 * scanPos - curRun.orig.length) * scale)).clz.toNat
          have hp1 : 1 ≤ pNat := hPow.1
          have hp63 : pNat ≤ 63 := hPow.2.1
          have hpEq : ((BitVec.ofNat 64 (2 * scanPos + nextRun.orig.length) * scale) ^^^
              (BitVec.ofNat 64 (2 * scanPos - curRun.orig.length) * scale)).clz =
              BitVec.ofNat 64 pNat := hPow.2.2
          have hClzBv : BitVec.ofNat 64 (bvClz ((BitVec.ofNat 64 (2 * scanPos + nextRun.orig.length) * scale) ^^^
              (BitVec.ofNat 64 (2 * scanPos - curRun.orig.length) * scale))) = BitVec.ofNat 64 pNat := by
            rw [← hpEq]; apply BitVec.eq_of_toNat_eq; rw [bvClz64_eq_clz_toNat]; simp
          rw [hClzBv]
          have hStLe := hStInv.length_le_63
          have hCmpTop : (BitVec.ofNat 64 (st.length + 1)).ult 2#64 = decide (st.length = 0) := by
            simp only [BitVec.ult, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : st.length + 1 < 2 ^ 64)]
            by_cases h : st.length = 0 <;> simp [h] <;> omega
          rw [hCmpTop]
          by_cases hStEmpty : st.length = 0
          · have hStNil : st = [] := List.eq_nil_of_length_eq_zero hStEmpty
            subst hStNil
            simp only [List.length_nil, decide_true] at *
            dsimp only [wpOps]
            refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
              (cond := true) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
            simp only [↓reduceIte, envGetList, envGet, List.map, List.getD,
              List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
            have hTrunc8 : (BitVec.ofNat 64 pNat).truncate 8 = BitVec.ofNat 8 pNat := by
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : pNat < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : pNat < 2 ^ 8)]
            refine Entails.trans ?_ (driftSortU64_blk39_wp
              (curRunWord := driftRunWord curRun.orig.length curRun.sorted)
              (powerWord := BitVec.ofNat 64 pNat)
              (nextRunWord := driftRunWord nextRun.orig.length nextRun.sorted)
              (cmpPtr := cmpPtr) (scLen := scLen) (len := xs0.length) (scanPos := scanPos) (top := 1)
              (runsMem := runsM) (powersMem := powersM)
              (F := ptsTo ptr .full (u64ListBytes ((driftStackRunsCur [] ++ curRun.cur) ++
                      nextRun.cur ++ (xs0.drop scanPos).drop nextRun.orig.length)) ∗
                    ptsToUninit scratchPtr (8 * scLen) ∗
                    driftSortU64Pads ab ∗
                    driftSortU64FixedSlots ab ptr scratchPtr cmpPtr scale xs0.length scLen minGood eager ∗
                    driftSortU64SpillSlots ab t48 t56 t72 t96)
              hLenBound (by omega) hRL hPL (by omega)
              (fun hGe => by omega)
              (fun _ => by
                rw [hTrunc8]
                have hPushed := hStInv.push hCurValid hp1 hp63 (fun _ hi => by simp at hi)
                simp only [List.length_nil, Nat.zero_add] at hPushed
                refine Entails.trans ?_ (hBlk40 [(curRun, pNat)] nextRun
                  (runsM.set 1 (driftRunWord curRun.orig.length curRun.sorted))
                  (powersM.set 1 (BitVec.ofNat 8 pNat)) t48 t56 t72 t96
                  hPushed hNextValid
                  (by simpa [driftStackRunsOrig] using hOrigEq) (by omega) hNextOrig)
                simp only [driftStackRunsCur, List.map_nil, List.flatten_nil, List.map_cons,
                  List.flatten_cons, List.nil_append, List.append_nil]; sep_perm))
            dsimp only [driftSortU64FixedSlots]; sep_perm
          · simp only [hStEmpty, decide_false]
            dsimp only [wpOps]
            refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
              (cond := false) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
            simp only [Bool.false_eq_true, ↓reduceIte, envGetList, envGet, List.map, List.getD,
              List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
            let xs0' := xs0.take scanPos ++ (nextRun.cur ++ (xs0.drop scanPos).drop nextRun.orig.length)
            have hNextCurLen : nextRun.cur.length = nextRun.orig.length := by
              cases hS : nextRun.sorted with
              | true => exact StableSortedByKey.length_eq (hNextValid.2.1 hS)
              | false => rw [(hNextValid.2.2 hS).2.1]
            have hLenXs0' : xs0'.length = xs0.length := by
              simp only [xs0', List.length_append, List.length_take, List.length_drop, hNextCurLen]
              omega
            have hTakeXs0' : xs0'.take scanPos = xs0.take scanPos := by
              simp only [xs0']
              rw [List.take_append_of_le_length (by simp [List.length_take]; omega)]
              simp [List.take_take]
            have hDropXs0' : xs0'.drop scanPos = nextRun.cur ++ (xs0.drop scanPos).drop nextRun.orig.length := by
              simp only [xs0']
              rw [List.drop_append_of_le_length (by simp [List.length_take]; omega)]
              simp []
            have hExt' : DriftSortMergeExtHyps P ext eager xs0'.length mcs qsortStack := by
              rw [hLenXs0']; exact hExt
            refine Entails.trans ?_ (driftSortU64_collapse_wp hExt'
              (ab := ab) (ptr := ptr) (scratchPtr := scratchPtr) (cmpPtr := cmpPtr) (scale := scale)
              (nextRunWord := driftRunWord nextRun.orig.length nextRun.sorted)
              (s48 := t48) (s56 := t56) (s72 := t72) (s96 := t96)
              (xs0 := xs0') (scLen := scLen) (minGood := minGood) (scanPos := scanPos) (power := pNat)
              (runsMem := runsM) (powersMem := powersM) (st := st) (curRun := curRun)
              (F := driftSortU64Pads ab)
              (by rw [hLenXs0']; exact hLenBound) (by rw [hLenXs0']; exact hScMin)
              hScBound hp63 (by omega) hStInv hCurValid (by omega)
              (by rw [hTakeXs0']; exact hOrigEq) ?_)
            · rw [hLenXs0', hDropXs0']
              have hAssoc : (driftStackRunsCur st ++ curRun.cur) ++ nextRun.cur ++
                  (xs0.drop scanPos).drop nextRun.orig.length =
                  driftStackRunsCur st ++ curRun.cur ++
                  (nextRun.cur ++ (xs0.drop scanPos).drop nextRun.orig.length) := by
                simp [List.append_assoc]
              rw [hAssoc]
              dsimp only [driftSortU64FixedSlots]; sep_perm
            · intro st' curRun' hStInv' hCurValid' hAllLtP hOrigEq'
              rw [hLenXs0', hDropXs0'] at *
              rw [hTakeXs0'] at hOrigEq'
              have hStLe' := hStInv'.length_le_63
              have hTrunc8 : (BitVec.ofNat 64 pNat).truncate 8 = BitVec.ofNat 8 pNat := by
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : pNat < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : pNat < 2 ^ 8)]
              refine Entails.trans ?_ (driftSortU64_blk39_wp
                (curRunWord := driftRunWord curRun'.orig.length curRun'.sorted)
                (powerWord := BitVec.ofNat 64 pNat)
                (nextRunWord := driftRunWord nextRun.orig.length nextRun.sorted)
                (cmpPtr := cmpPtr) (scLen := scLen) (len := xs0.length) (scanPos := scanPos)
                (top := st'.length + 1)
                (runsMem := runsM) (powersMem := powersM)
                (F := ptsTo ptr .full (u64ListBytes (driftStackRunsCur st' ++ curRun'.cur ++
                        (nextRun.cur ++ (xs0.drop scanPos).drop nextRun.orig.length))) ∗
                      ptsToUninit scratchPtr (8 * scLen) ∗
                      driftSortU64Pads ab ∗
                      driftSortU64FixedSlots ab ptr scratchPtr cmpPtr scale xs0.length scLen minGood eager ∗
                      driftSortU64SpillSlots ab ((ptr - 8#64) + BitVec.ofNat 64 (8 * scanPos))
                        (driftRunWord nextRun.orig.length nextRun.sorted)
                        (BitVec.ofNat 64 scanPos) (BitVec.ofNat 64 pNat))
                hLenBound (by omega) hStInv'.hruns_len hStInv'.hpow_len (by omega)
                (fun hGe => by omega)
                (fun _ => by
                  rw [hTrunc8]
                  have hPushed := hStInv'.push hCurValid' hp1 hp63 hAllLtP
                  have hOrigPush : driftStackRunsOrig (st' ++ [(curRun', pNat)]) = xs0.take scanPos := by
                    simpa [driftStackRunsOrig] using hOrigEq'
                  have hCurPush : driftStackRunsCur (st' ++ [(curRun', pNat)]) ++ nextRun.cur ++
                      (xs0.drop scanPos).drop nextRun.orig.length =
                      driftStackRunsCur st' ++ curRun'.cur ++
                      (nextRun.cur ++ (xs0.drop scanPos).drop nextRun.orig.length) := by
                    simp [driftStackRunsCur, List.append_assoc]
                  have h40 := hBlk40 (st' ++ [(curRun', pNat)]) nextRun
                    (runsM.set (st'.length + 1) (driftRunWord curRun'.orig.length curRun'.sorted))
                    (powersM.set (st'.length + 1) (BitVec.ofNat 8 pNat))
                    ((ptr - 8#64) + BitVec.ofNat 64 (8 * scanPos))
                    (driftRunWord nextRun.orig.length nextRun.sorted)
                    (BitVec.ofNat 64 scanPos) (BitVec.ofNat 64 pNat)
                    hPushed hNextValid hOrigPush (by omega) hNextOrig
                  simp only [List.length_append, List.length_singleton] at h40
                  refine Entails.trans ?_ h40
                  rw [hCurPush]; sep_perm))
              sep_perm)
      rw [hPrefLen, hRemLenEq, show scanPos + (xs0.length - scanPos) = xs0.length by omega] at hCreate
      refine Entails.trans ?_ hCreate
      sep_perm)
  refine Entails.trans ?_ (hLoop xs0.length _)
  dsimp only [LoopPre]
  refine Entails.trans ?_ (sepExists_intro _ (0 : Nat))
  refine Entails.trans ?_ (sepExists_intro _ runsMem)
  refine Entails.trans ?_ (sepExists_intro _ powersMem)
  refine Entails.trans ?_ (sepExists_intro _ s48)
  refine Entails.trans ?_ (sepExists_intro _ s56)
  refine Entails.trans ?_ (sepExists_intro _ s72)
  refine Entails.trans ?_ (sepExists_intro _ s96)
  refine Entails.trans ?_ (sepExists_intro _ true)
  refine Entails.trans ?_ (pure_sepConj_intro_left ⟨by omega, by omega, by omega, hRunsLen, hPowsLen⟩ (Entails.refl _))
  simp only [↓reduceIte]
  refine Entails.trans ?_ (sepConj_mono (pure_sepConj_intro_left ⟨trivial, trivial⟩ (Entails.refl _)) (Entails.refl _))
  sep_perm

private theorem matchGprList_succ_elim {n : Nat} {vs : List Val}
    {k : List (BitVec 64) → SepProp} {Q : SepProp}
    (h : ∀ (w : BitVec 64) (rest : List Val), vs = .int .w64 w :: rest →
      matchGprList n rest (fun ws => k (w :: ws)) ⊢ Q) :
    matchGprList (n + 1) vs k ⊢ Q := by
  have hFalse : (⌜False⌝ : SepProp) ⊢ Q :=
    Entails.trans (by sep_perm : (⌜False⌝ : SepProp) ⊢ ⌜False⌝ ∗ emp)
      (pure_sepConj_elim_left False.elim)
  cases vs with
  | nil => exact hFalse
  | cons v rest =>
    cases v with
    | int w x =>
      cases w with
      | w64 => exact h x rest rfl
      | _ => exact hFalse
    | _ => exact hFalse

/-- Complete unified `wpProgCall` proof for `drift::sort<u64/usize>` (`B0..B65`), parameterized
    by `eager : Bool`. -/
private theorem driftSortU64_wpProgCall
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {eager : Bool} {mcs qsortStack stackNeed : Nat}
    {xs0 : List (BitVec 64)} {scLen : Nat}
    (hSqrt : ext.calls 0 1 (V4CallSpec.ofCallSpecExact 1 1 1
      (CallSpec.ofAbiSpec (CallSig.c 1 1 0 .sysv) sqrtApproxSpec)))
    (hQsortSmall : eager = true →
      ∀ (ys : List (BitVec 64)) (sc : Nat), ys.length ≤ 32 →
        ext.calls 1 2 (V4CallSpec.ofCallSpecExact 2 7 0 (driftQuicksortSmallU64Spec ys sc)))
    (hQsortLazy : eager = false →
      ∀ (ys : List (BitVec 64)) (sc limit : Nat),
        ys.length ≤ xs0.length → limit ≤ driftsortQsortMaxLimit xs0.length →
        ext.calls 1 2 (V4CallSpec.ofCallSpecExact 2 7 0
          (driftQuicksortU64Spec ys sc none limit qsortStack)))
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ext.calls 2 3 (V4CallSpec.ofCallSpecExact 3 3 0 (ipnsortMemcpySpec dq dstBs srcBs mcs))) :
    let P := MidProg.add MidProg.empty 10 { fn := driftSortU64_l2, cc := 0 }
    ∀ args : List Val,
      (V4CallSpec.ofCallSpecExact 0 6 0 (driftSortU64Spec xs0 scLen eager stackNeed)).pre args ⊢
      wpProgCall arm64V4Arch .erased P ext cfg onExit 10 0 args
        ((V4CallSpec.ofCallSpecExact 0 6 0 (driftSortU64Spec xs0 scLen eager stackNeed)).post args) := by
  intro P args
  dsimp only [V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, driftSortU64Spec, CallSpec.fn6_void]
  refine matchGprList_succ_elim fun ptr r1 h1 => ?_; subst h1
  refine matchGprList_succ_elim fun lenV r2 h2 => ?_; subst h2
  refine matchGprList_succ_elim fun scratchPtr r3 h3 => ?_; subst h3
  refine matchGprList_succ_elim fun scCapV r4 h4 => ?_; subst h4
  refine matchGprList_succ_elim fun eagerV r5 h5 => ?_; subst h5
  refine matchGprList_succ_elim fun cmpPtr r6 h6 => ?_; subst h6
  refine Entails.trans matchGprList_0_elim (pure_sepConj_elim_left fun hR6 => ?_); subst hR6
  dsimp only [ABI.V2.CallSpec.a64, List.map, ABI.V2.CallSpec.listGetD, ABI.V2.AbiVal.as64]
  refine pure_sepConj_elim_left fun ⟨hLenV, hScV, hEagV, hLenBound, hScMin, hScBound⟩ => ?_
  · subst hLenV hScV hEagV
    have hP0 : P.fns 0 = none := by decide
    have hP1 : P.fns 1 = none := by decide
    have hP2 : P.fns 2 = none := by decide
    have hExt : DriftSortMergeExtHyps P ext eager xs0.length mcs qsortStack :=
      ⟨hP1, hP2, hMemcpy, hQsortLazy⟩
    prog_inline
    intro ab _
    have hAllocas : driftSortU64_l2.allocas = [{ size := 720, align := 16 }] := by decide
    rw [hAllocas]
    dsimp only [midAllocaRes, midAllocaResAux, allocaRes, matchGprList,
      ABI.V2.CallSpec.a64, List.map, ABI.V2.CallSpec.listGetD, ABI.V2.AbiVal.as64]
    let post : List Val → SepProp := fun rets =>
      |==> ((⌜(ab 0).toNat + 720 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 720 ∗ emp) ∗
        matchGprList 0 rets fun _ =>
          ∃ₛ ys : List (BitVec 64), ⌜StableSortedByKey BitVec.toNat xs0 ys⌝ ∗
            ptsTo ptr .full (u64ListBytes ys) ∗ ptsToUninit scratchPtr (8 * scLen))
    change ((ptsTo ptr .full (u64ListBytes xs0) ∗ ptsToUninit scratchPtr (8 * scLen)) ∗
        (⌜(ab 0).toNat + 720 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 720 ∗ emp)) ⊢
      wpFnTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg driftSortU64_l2 ab
        post post _ _
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 720 ≤ 2 ^ 64⌝ ∗
      (ptsTo ptr .full (u64ListBytes xs0) ∗ ptsToUninit scratchPtr (8 * scLen) ∗
       ptsToUninit (ab 0) 720)) (pure_sepConj_elim_left fun hAbBound => ?_)
    have hPostBupd : (|==> post []) ⊢ post [] := by
      dsimp only [post]; rw [AtomSep.bupd_trans]; exact Entails.refl _
    have hDone : ∀ ys : List (BitVec 64),
        StableSortedByKey BitVec.toNat xs0 ys →
        (ptsToUninit (ab 0) 720 ∗
         ptsTo ptr .full (u64ListBytes ys) ∗
         ptsToUninit scratchPtr (8 * scLen)) ⊢ post [] := by
      intro ys hSt
      dsimp only [post, matchGprList]
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans ?_ (sepConj_mono (pure_sepConj_intro_left hAbBound (Entails.refl _))
        (sepExists_intro _ ys))
      refine Entails.trans ?_ (sepConj_mono (Entails.refl _)
        (pure_sepConj_intro_left hSt (Entails.refl _)))
      sep_perm
    have hEnc32 : ∀ (a : BitVec 64) (v : BitVec 32),
        ptsTo a .full (Val.encodeLE .w32 (.int .w32 v)) = ptsToU32 a .full v := fun _ _ => rfl
    have hEnc64 : ∀ (a : BitVec 64) (v : BitVec 64),
        ptsTo a .full (Val.encodeLE .w64 (.int .w64 v)) = ptsToU64 a .full v := fun _ _ => rfl
    -- Split `ptsToUninit (ab 0) 720` into the B0 regions `[12, 4, 64, 8, 632]`
    have hSplit0 : ptsToUninit (ab 0) 720 =
        (ptsToUninit (ab 0) 12 ∗ ptsToUninit (ab 0 + 12#64) 4 ∗ ptsToUninit (ab 0 + 16#64) 64 ∗
         ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 88#64) 632) := by
      have s1 := ptsToUninit_split (ab 0) 12 708 (by omega)
      have s2 := ptsToUninit_split (ab 0 + 12#64) 4 704 (by omega)
      have s3 := ptsToUninit_split (ab 0 + 16#64) 64 640 (by omega)
      have s4 := ptsToUninit_split (ab 0 + 80#64) 8 632 (by omega)
      have ha1 : (ab 0 + 12#64) + 4#64 = ab 0 + 16#64 := by rw [BitVec.add_assoc]; congr 1
      have ha2 : (ab 0 + 16#64) + 64#64 = ab 0 + 80#64 := by rw [BitVec.add_assoc]; congr 1
      have ha3 : (ab 0 + 80#64) + 8#64 = ab 0 + 88#64 := by rw [BitVec.add_assoc]; congr 1
      rw [ha1] at s2; rw [ha2] at s3; rw [ha3] at s4
      rw [show (720 : Nat) = 12 + 708 from rfl, s1,
          show (708 : Nat) = 4 + 704 from rfl, s2,
          show (704 : Nat) = 64 + 640 from rfl, s3,
          show (640 : Nat) = 8 + 632 from rfl, s4]
    rw [hSplit0]
    -- Enter B0
    prog_enter
    prog_pure_n 4
    have hEagTrunc : (if eager = true then (1#64 : BitVec 64) else 0#64).truncate 32 =
        (if eager = true then (1#32 : BitVec 32) else 0#32) := by
      cases eager <;> decide
    rw [hEagTrunc]
    prog_store
    prog_pure_n 1
    prog_store
    rw [hEnc32, hEnc64]
    prog_pure_n 1
    have hCmp2 : (BitVec.ofNat 64 xs0.length).ult 2#64 = decide (xs0.length < 2) := by
      simp only [BitVec.ult, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : xs0.length < 2 ^ 64)]
    rw [hCmp2]
    by_cases hLt2 : xs0.length < 2
    · simp only [hLt2, decide_true]
      dsimp only [wpOps]
      refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
        (cond := true) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
      simp only [↓reduceIte, envGetList, List.map, 
        ]
      -- B65: early return (`xs0.length < 2`)
      prog_enter
      dsimp only [wpOps, wpTerm, envGetList, List.map]
      have hSt := stableSortedByKey_of_lt_two (key := BitVec.toNat) hLt2
      have hRec := driftSortU64_reclaim_early ab (if eager = true then 1#32 else 0#32) ptr
      refine Entails.trans ?_ (Entails.trans (bupd_mono (hDone xs0 hSt)) hPostBupd)
      refine Entails.trans ?_ (bupd_frame_r _ _)
      refine Entails.trans ?_ (sepConj_mono hRec (Entails.refl _))
      sep_perm
    · -- `2 ≤ xs0.length` → enter B1
      have hLen2 : 2 ≤ xs0.length := by omega
      simp only [hLt2, decide_false]
      dsimp only [wpOps]
      refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
        (cond := false) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
      simp only [Bool.false_eq_true, ↓reduceIte, envGetList, envGet, List.map, List.getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      -- Split `+16 (64)` into 8×8 and `+88 (632)` into `[8, 8, 8, 528, 6, 66, 8]`
      have hSplit16 : ptsToUninit (ab 0 + 16#64) 64 =
          (ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
           ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
           ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
           ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8) := by
        have s1 := ptsToUninit_split (ab 0 + 16#64) 8 56 (by omega)
        have s2 := ptsToUninit_split (ab 0 + 24#64) 8 48 (by omega)
        have s3 := ptsToUninit_split (ab 0 + 32#64) 8 40 (by omega)
        have s4 := ptsToUninit_split (ab 0 + 40#64) 8 32 (by omega)
        have s5 := ptsToUninit_split (ab 0 + 48#64) 8 24 (by omega)
        have s6 := ptsToUninit_split (ab 0 + 56#64) 8 16 (by omega)
        have s7 := ptsToUninit_split (ab 0 + 64#64) 8 8 (by omega)
        have a1 : (ab 0 + 16#64) + 8#64 = ab 0 + 24#64 := by rw [BitVec.add_assoc]; congr 1
        have a2 : (ab 0 + 24#64) + 8#64 = ab 0 + 32#64 := by rw [BitVec.add_assoc]; congr 1
        have a3 : (ab 0 + 32#64) + 8#64 = ab 0 + 40#64 := by rw [BitVec.add_assoc]; congr 1
        have a4 : (ab 0 + 40#64) + 8#64 = ab 0 + 48#64 := by rw [BitVec.add_assoc]; congr 1
        have a5 : (ab 0 + 48#64) + 8#64 = ab 0 + 56#64 := by rw [BitVec.add_assoc]; congr 1
        have a6 : (ab 0 + 56#64) + 8#64 = ab 0 + 64#64 := by rw [BitVec.add_assoc]; congr 1
        have a7 : (ab 0 + 64#64) + 8#64 = ab 0 + 72#64 := by rw [BitVec.add_assoc]; congr 1
        rw [a1] at s1; rw [a2] at s2; rw [a3] at s3; rw [a4] at s4; rw [a5] at s5; rw [a6] at s6; rw [a7] at s7
        rw [show ptsToUninit (ab 0 + 16#64) 64 = ptsToUninit (ab 0 + 16#64) (8 + 56) from rfl, s1,
            show ptsToUninit (ab 0 + 24#64) 56 = ptsToUninit (ab 0 + 24#64) (8 + 48) from rfl, s2,
            show ptsToUninit (ab 0 + 32#64) 48 = ptsToUninit (ab 0 + 32#64) (8 + 40) from rfl, s3,
            show ptsToUninit (ab 0 + 40#64) 40 = ptsToUninit (ab 0 + 40#64) (8 + 32) from rfl, s4,
            show ptsToUninit (ab 0 + 48#64) 32 = ptsToUninit (ab 0 + 48#64) (8 + 24) from rfl, s5,
            show ptsToUninit (ab 0 + 56#64) 24 = ptsToUninit (ab 0 + 56#64) (8 + 16) from rfl, s6,
            show ptsToUninit (ab 0 + 64#64) 16 = ptsToUninit (ab 0 + 64#64) (8 + 8) from rfl, s7]
      have hSplit88 : ptsToUninit (ab 0 + 88#64) 632 =
          (ptsToUninit (ab 0 + 88#64) 8 ∗ ptsToUninit (ab 0 + 96#64) 8 ∗
           ptsToUninit (ab 0 + 104#64) 8 ∗ ptsToUninit (ab 0 + 112#64) 528 ∗
           ptsToUninit (ab 0 + 640#64) 6 ∗ ptsToUninit (ab 0 + 646#64) 66 ∗
           ptsToUninit (ab 0 + 712#64) 8) := by
        have s1 := ptsToUninit_split (ab 0 + 88#64) 8 624 (by omega)
        have s2 := ptsToUninit_split (ab 0 + 96#64) 8 616 (by omega)
        have s3 := ptsToUninit_split (ab 0 + 104#64) 8 608 (by omega)
        have s4 := ptsToUninit_split (ab 0 + 112#64) 528 80 (by omega)
        have s5 := ptsToUninit_split (ab 0 + 640#64) 6 74 (by omega)
        have s6 := ptsToUninit_split (ab 0 + 646#64) 66 8 (by omega)
        have a1 : (ab 0 + 88#64) + 8#64 = ab 0 + 96#64 := by rw [BitVec.add_assoc]; congr 1
        have a2 : (ab 0 + 96#64) + 8#64 = ab 0 + 104#64 := by rw [BitVec.add_assoc]; congr 1
        have a3 : (ab 0 + 104#64) + 8#64 = ab 0 + 112#64 := by rw [BitVec.add_assoc]; congr 1
        have a4 : (ab 0 + 112#64) + 528#64 = ab 0 + 640#64 := by rw [BitVec.add_assoc]; congr 1
        have a5 : (ab 0 + 640#64) + 6#64 = ab 0 + 646#64 := by rw [BitVec.add_assoc]; congr 1
        have a6 : (ab 0 + 646#64) + 66#64 = ab 0 + 712#64 := by rw [BitVec.add_assoc]; congr 1
        rw [a1] at s1; rw [a2] at s2; rw [a3] at s3; rw [a4] at s4; rw [a5] at s5; rw [a6] at s6
        rw [show (632 : Nat) = 8 + 624 from rfl, s1, show (624 : Nat) = 8 + 616 from rfl, s2,
            show (616 : Nat) = 8 + 608 from rfl, s3, show (608 : Nat) = 528 + 80 from rfl, s4,
            show (80 : Nat) = 6 + 74 from rfl, s5, show (74 : Nat) = 66 + 8 from rfl, s6]
      rw [hSplit16, hSplit88]
      -- Shared B4 handler (after `minGood` is stored at `ab 0 + 40`)
      let scale := BitVec.ofNat 64 ((2 ^ 62 + xs0.length - 1) / xs0.length)
      have hBlk4 : ∀ (minGood : Nat), 1 ≤ minGood → minGood ≤ scLen →
          (ptsTo ptr .full (u64ListBytes xs0) ∗
           ptsToUninit scratchPtr (8 * scLen) ∗
           ptsToUninit (ab 0) 12 ∗
           ptsToU32 (ab 0 + 12#64) .full (if eager = true then 1#32 else 0#32) ∗
           ptsToU64 (ab 0 + 16#64) .full scale ∗
           ptsToUninit (ab 0 + 24#64) 8 ∗
           ptsToUninit (ab 0 + 32#64) 8 ∗
           ptsToU64 (ab 0 + 40#64) .full (BitVec.ofNat 64 minGood) ∗
           ptsToUninit (ab 0 + 48#64) 8 ∗
           ptsToUninit (ab 0 + 56#64) 8 ∗
           ptsToUninit (ab 0 + 64#64) 8 ∗
           ptsToUninit (ab 0 + 72#64) 8 ∗
           ptsToU64 (ab 0 + 80#64) .full ptr ∗
           ptsToU64 (ab 0 + 88#64) .full scratchPtr ∗
           ptsToUninit (ab 0 + 96#64) 8 ∗
           ptsToU64 (ab 0 + 104#64) .full (BitVec.ofNat 64 scLen) ∗
           ptsToUninit (ab 0 + 112#64) 528 ∗
           ptsToUninit (ab 0 + 640#64) 6 ∗
           ptsToUninit (ab 0 + 646#64) 66 ∗
           ptsToUninit (ab 0 + 712#64) 8) ⊢
          wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg
            driftSortU64_l2 ab post post onExit 4
            [.int .w64 (BitVec.ofNat 64 scLen),
             .int .w64 (ab 0 + 720#64),
             .int .w64 (BitVec.ofNat 64 xs0.length),
             .int .w64 cmpPtr] := by
        intro minGood hMgPos hMgLeSc
        prog_enter
        prog_pure_n 1
        -- Materialize the 4 spill slots + `runs[66]` + `powers[66]` right before `B4`'s load `[1]`!
        refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 48#64) 8 ∗ _)
          (wpOps_load_elim_uninit (addr := ab 0 + 48#64) (len := 8) fun bs48 hLen48 => ?_)
        obtain ⟨s48, hs48⟩ := u64List_of_bytes 1 bs48 hLen48
        refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 56#64) 8 ∗ _)
          (wpOps_load_elim_uninit (addr := ab 0 + 56#64) (len := 8) fun bs56 hLen56 => ?_)
        obtain ⟨s56, hs56⟩ := u64List_of_bytes 1 bs56 hLen56
        refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 72#64) 8 ∗ _)
          (wpOps_load_elim_uninit (addr := ab 0 + 72#64) (len := 8) fun bs72 hLen72 => ?_)
        obtain ⟨s72, hs72⟩ := u64List_of_bytes 1 bs72 hLen72
        refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 96#64) 8 ∗ _)
          (wpOps_load_elim_uninit (addr := ab 0 + 96#64) (len := 8) fun bs96 hLen96 => ?_)
        obtain ⟨s96, hs96⟩ := u64List_of_bytes 1 bs96 hLen96
        refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 112#64) 528 ∗ _)
          (wpOps_load_elim_uninit (addr := ab 0 + 112#64) (len := 528) fun bsRuns hLenRuns => ?_)
        obtain ⟨runsMem, hRunsLen, hRunsEq⟩ := u64List_of_bytes 66 bsRuns hLenRuns
        refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 646#64) 66 ∗ _)
          (wpOps_load_elim_uninit (addr := ab 0 + 646#64) (len := 66) fun powersMem hPowsLen => ?_)
        have hSingleU64 : ∀ (a : BitVec 64) (ws : List (BitVec 64)) (bs : List (BitVec 8)),
            ws.length = 1 ∧ u64ListBytes ws = bs →
            ∃ w : BitVec 64, ptsTo a .full bs = ptsToU64 a .full w := by
          intro a ws bs ⟨hL, hEq⟩
          match ws with
          | [w] =>
            refine ⟨w, ?_⟩
            rw [← hEq]; simp [u64ListBytes, ptsToU64]
          | [] | _ :: _ :: _ => simp at hL
        obtain ⟨v48, hv48⟩ := hSingleU64 (ab 0 + 48#64) s48 bs48 hs48
        obtain ⟨v56, hv56⟩ := hSingleU64 (ab 0 + 56#64) s56 bs56 hs56
        obtain ⟨v72, hv72⟩ := hSingleU64 (ab 0 + 72#64) s72 bs72 hs72
        obtain ⟨v96, hv96⟩ := hSingleU64 (ab 0 + 96#64) s96 bs96 hs96
        rw [hv48, hv56, hv72, hv96, ← hRunsEq]
        prog_load
        prog_pure_n 4
        prog_store
        prog_pure_n 3
        prog_store
        prog_pure_n 2
        prog_store
        rw [hEnc64, hEnc64, hEnc64]
        prog_pure_n 2
        have hUle0 : (BitVec.ofNat 64 xs0.length).ule 0#64 = false := by
          simp only [BitVec.ule, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : xs0.length < 2 ^ 64)]
          simp only [decide_eq_false_iff_not]; omega
        rw [hUle0]
        dsimp only [wpOps]
        refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
          (cond := false) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
        simp only [Bool.false_eq_true, ↓reduceIte, envGetList, envGet, List.map, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        refine Entails.trans ?_ (driftSortU64_outer_loop_wp
          (ab := ab) (ptr := ptr) (scratchPtr := scratchPtr) (cmpPtr := cmpPtr)
          (s48 := v48) (s56 := v56) (s72 := v72) (s96 := v96)
          (xs0 := xs0) (scLen := scLen) (minGood := minGood)
          (runsMem := runsMem) (powersMem := powersMem)
          hExt hQsortSmall hLen2 hLenBound hMgPos hMgLeSc hScMin hScBound
          hRunsLen hPowsLen hPostBupd hDone)
        dsimp only [driftSortU64Pads, driftSortU64FixedSlots, driftSortU64SpillSlots, u8ListBytes]
        sep_perm
      -- Execute B1
      prog_enter
      prog_pure_n 7
      prog_store
      prog_pure_n 1
      prog_store
      rw [hEnc64, hEnc64]
      prog_pure_n 7
      have hUdiv : evalBinOp BinOp.udiv W.w64 0x4000000000000000#64 (BitVec.ofNat 64 xs0.length) =
          0x4000000000000000#64 / BitVec.ofNat 64 xs0.length := by
        simp only [evalBinOp, BitVec.toNat_ofNat, W.bits,
          Nat.mod_eq_of_lt (by omega : xs0.length < 2 ^ 64)]
        split
        · rename_i hZ; simp only [beq_iff_eq] at hZ; omega
        · rfl
      have hScaleEq :
          (if ((0x4000000000000000#64 / BitVec.ofNat 64 xs0.length) * BitVec.ofNat 64 xs0.length ==
              0x4000000000000000#64) = true
           then 0x4000000000000000#64 / BitVec.ofNat 64 xs0.length
           else 0x4000000000000000#64 / BitVec.ofNat 64 xs0.length + 1#64) = scale := by
        have h := powersort_scale_eq (len := xs0.length) (by omega) (by omega)
        cases hB : ((0x4000000000000000#64 / BitVec.ofNat 64 xs0.length) *
            BitVec.ofNat 64 xs0.length == 0x4000000000000000#64) <;> simpa [hB, scale] using h
      rw [hUdiv, hScaleEq]
      prog_store
      rw [hEnc64]
      prog_pure_n 1
      have hGt4096 : (0x1000#64 : BitVec 64).ult (BitVec.ofNat 64 xs0.length) =
          decide (4096 < xs0.length) := by
        simp only [BitVec.ult, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : xs0.length < 2 ^ 64)]
      rw [hGt4096]
      by_cases hBig : 4096 < xs0.length
      · simp only [hBig, decide_true]
        dsimp only [wpOps]
        refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
          (cond := true) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
        simp only [↓reduceIte, envGetList, envGet, List.map, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        -- B3: call `sqrt_approx(len)`
        prog_enter
        prog_pure_n 2
        prog_ext_call! hSqrt => r0
        dsimp only [CallSpec.ofAbiSpec, sqrtApproxSpec, ABI.V2.CallSpec.a64, List.map,
            ABI.V2.CallSpec.listGetD, ABI.V2.AbiVal.as64]
        refine pure_sepConj_elim_left fun hR0 => ?_
        have hSqrtEq : r0 = Pure.sqrtApprox (BitVec.ofNat 64 xs0.length) := hR0
        subst hSqrtEq
        prog_pure_n 1; prog_load
        prog_pure_n 1; prog_store
        rw [hEnc64]
        dsimp only [wpOps, wpTerm, envGetList, envGet, List.map, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        have hBounds := sqrtApprox_bounds (BitVec.ofNat 64 xs0.length) (by
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : xs0.length < 2 ^ 64)]; omega)
        have hToNatLen : (BitVec.ofNat 64 xs0.length).toNat = xs0.length := by
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : xs0.length < 2 ^ 64)]
        rw [hToNatLen] at hBounds
        have hOfNat : BitVec.ofNat 64 (Pure.sqrtApprox (BitVec.ofNat 64 xs0.length)).toNat =
            Pure.sqrtApprox (BitVec.ofNat 64 xs0.length) := by
          simp [BitVec.ofNat_toNat]
        refine Entails.trans ?_ (hBlk4 (Pure.sqrtApprox (BitVec.ofNat 64 xs0.length)).toNat
          hBounds.1 (by omega))
        rw [hOfNat]; sep_perm
      · simp only [hBig, decide_false]
        dsimp only [wpOps]
        refine wpTerm_condBr_erased_eq (A := progArch arm64V4Arch .erased P ext cfg onExit)
          (cond := false) (inst := inferInstance) rfl rfl rfl rfl rfl ?_
        simp only [Bool.false_eq_true, ↓reduceIte, envGetList, envGet, List.map, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        -- B2: `minGood = min (len - len / 2) 64`
        prog_enter
        prog_pure_n 8
        have hMgSmall := minGood_small_eq hLen2 (by omega)
        rw [hMgSmall]
        prog_store
        rw [hEnc64]
        dsimp only [wpOps, wpTerm, envGetList, envGet, List.map, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        refine Entails.trans ?_ (hBlk4 (min (xs0.length - xs0.length / 2) 64)
          (by omega) (by omega))
        sep_perm

private def driftSortU64SymAddr (pl : LinkPlacement) (selfSym : SymId) : SymId → BitVec 64
  | 0 => pl.resolveTarget (.sym driftSymSqrtApprox false) 0
  | 1 => pl.resolveTarget (.sym driftSymQuicksort false) 0
  | 2 => pl.resolveTarget (.sym driftSymMemcpy false) 0
  | s => if s == selfSym then pl.atomAddr driftSortU64CanonAtom.id else 0#64

private theorem driftSortU64_canon_fnSpecAt_core
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (xs : List (BitVec 64)) (scLen mcs stackNeed : Nat) (eager : Bool)
    (hStack : driftSortU64StackNeed eager xs.length mcs ≤ stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded driftSortU64CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded driftSortU64CanonAtom pl)
    (hSqrt : AbiCallOk onExit (pl.resolveTarget (.sym driftSymSqrtApprox false) 0) ctx sqrtApproxSpec .sysv)
    (hQsortSmall : eager = true →
      ∀ (ys : List (BitVec 64)) (sc : Nat), ys.length ≤ 32 →
        ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymQuicksort false) 0)
          (driftQuicksortSmallU64Spec ys sc))
    (hQsortLazy : eager = false →
      ∀ (ys : List (BitVec 64)) (sc limit : Nat),
        ys.length ≤ xs.length → limit ≤ driftsortQsortMaxLimit xs.length →
        ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymQuicksort false) 0)
          (driftQuicksortU64Spec ys sc none limit (driftQuicksortU64StackNeed limit ys.length mcs)))
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymMemcpy false) 0)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr driftSortU64CanonAtom.id)
      (driftSortU64Spec xs scLen eager stackNeed) := by
  let selfSym : SymId := 10
  let qsortStack : Nat :=
    if eager then driftQuicksortSmallU64StackNeed
    else driftQuicksortU64StackNeed (driftsortQsortMaxLimit xs.length) xs.length mcs
  let maxCallee : Nat := max qsortStack mcs
  let stackOf : SymId → Nat
    | 0 => 0
    | 1 => qsortStack
    | 2 => mcs
    | _ => 816 + maxCallee
  have hEntryStackLe : 816 + maxCallee ≤ stackNeed := by
    cases eager
    · simp only [driftSortU64StackNeed, driftQuicksortU64StackNeed, driftSortEagerU64StackNeed,
        driftQuicksortSmallU64StackNeed, Bool.false_eq_true, ↓reduceIte, maxCallee, qsortStack] at hStack ⊢
      omega
    · simp only [driftSortU64StackNeed, driftSortEagerU64StackNeed,
        driftQuicksortSmallU64StackNeed, ↓reduceIte, maxCallee, qsortStack] at hStack ⊢
      omega
  let sqrtCallSpec : CallSpec := CallSpec.ofAbiSpec (CallSig.c 1 1 0 .sysv) sqrtApproxSpec
  have hSqrtFn : ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymSqrtApprox false) 0) sqrtCallSpec :=
    fnSpecAt_of_abiCallOk_ofAbiSpec (CallSig.c 1 1 0 .sysv) hSqrt
      (fun _ => rfl) (fun _ _ => rfl)
  let ext0 := Arm64EnvCtx.empty (driftSortU64SymAddr pl selfSym) driftSortU64_ccTable
  let ext1 := ext0.withCall 0 1 (V4CallSpec.ofCallSpecExact 1 1 1 sqrtCallSpec)
  let ext2 := ext1.withCallFam 2 3 (fun p : Dfrac × List (BitVec 8) × List (BitVec 8) =>
    V4CallSpec.ofCallSpecExact 3 3 0 (ipnsortMemcpySpec p.1 p.2.1 p.2.2 mcs))
  let ext : Arm64EnvCtx :=
    if eager then
      ext2.withCallFam 1 2 (fun p : { p : List (BitVec 64) × Nat // p.1.length ≤ 32 } =>
        V4CallSpec.ofCallSpecExact 2 7 0 (driftQuicksortSmallU64Spec p.1.1 p.1.2))
    else
      ext2.withCallFam 1 2 (fun p : { p : List (BitVec 64) × Nat × Nat //
          p.1.length ≤ xs.length ∧ p.2.2 ≤ driftsortQsortMaxLimit xs.length } =>
        V4CallSpec.ofCallSpecExact 2 7 0 (driftQuicksortU64Spec p.1.1 p.1.2.1 none p.1.2.2 qsortStack))
  have hCc0 : driftSortU64_ccTable.lookup 0 = some (aapcs64CallConv 6 0 0 0 false) := by decide
  have hCc1 : driftSortU64_ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false) := by decide
  have hCc2 : driftSortU64_ccTable.lookup 2 = some (aapcs64CallConv 7 0 0 0 false) := by decide
  have hCc3 : driftSortU64_ccTable.lookup 3 = some (aapcs64CallConv 3 0 0 0 false) := by decide
  have hExt0 : Arm64ExtSound onExit ctx ext0 stackOf .sysv :=
    arm64ExtSound_empty _ _ _
  have hExt1 : Arm64ExtSound onExit ctx ext1 stackOf .sysv :=
    arm64ExtSound_withCall_callSpec hExt0 hCc1 rfl (Nat.le_refl _)
      (by simpa [ext0, Arm64EnvCtx.empty, driftSortU64SymAddr] using hSqrtFn)
  have hExt2 : Arm64ExtSound onExit ctx ext2 stackOf .sysv :=
    arm64ExtSound_withCallFam_callSpec (sn := fun _ => mcs) hExt1 hCc3 (fun _ => rfl)
      (fun _ => Nat.le_refl _) (fun ⟨dq, dstBs, srcBs⟩ => by
        simpa [ext1, ext0, Arm64EnvCtx.empty, ProofLib.Arm64.V5.Arm64EnvCtx.withCall,
          driftSortU64SymAddr] using hMemcpy dq dstBs srcBs)
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    cases hE : eager with
    | true =>
      dsimp only [ext]; simp only [hE, ↓reduceIte]
      refine arm64ExtSound_withCallFam_callSpec
        (sn := fun _ => driftQuicksortSmallU64StackNeed) hExt2 hCc2 (fun _ => rfl)
        (fun _ => by simp [stackOf, qsortStack, hE]) (fun ⟨⟨ys, sc⟩, hLen⟩ => ?_)
      simpa [ext2, ext1, ext0, Arm64EnvCtx.empty, ProofLib.Arm64.V5.Arm64EnvCtx.withCall,
        Arm64EnvCtx.withCallFam, driftSortU64SymAddr] using hQsortSmall hE ys sc hLen
    | false =>
      dsimp only [ext]; simp only [hE, Bool.false_eq_true, ↓reduceIte]
      refine arm64ExtSound_withCallFam_callSpec
        (sn := fun _ => qsortStack) hExt2 hCc2 (fun _ => rfl)
        (fun _ => Nat.le_refl _) (fun ⟨⟨ys, sc, lim⟩, hLen, hLim⟩ => ?_)
      have hFn := hQsortLazy hE ys sc lim hLen hLim
      have hQEq : qsortStack = driftQuicksortU64StackNeed (driftsortQsortMaxLimit xs.length) xs.length mcs := by
        simp [qsortStack, hE]
      have hSnLe : driftQuicksortU64StackNeed lim ys.length mcs ≤ qsortStack := by
        rw [hQEq]; exact driftQuicksortU64StackNeed_mono hLim hLen
      have hFn' : ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymQuicksort false) 0)
          (driftQuicksortU64Spec ys sc none lim qsortStack) :=
        Entails.trans hFn (fnSpecAt_mono (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hSnLe)
      simpa [ext2, ext1, ext0, Arm64EnvCtx.empty, ProofLib.Arm64.V5.Arm64EnvCtx.withCall,
        Arm64EnvCtx.withCallFam, driftSortU64SymAddr] using hFn'
  have hExtSym : ext.symAddr = driftSortU64SymAddr pl selfSym := by
    cases hE : eager <;> simp [ext, hE, ext2, ext1, ext0,
      Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty]
  have hExtCC : ext.callConvs = driftSortU64_ccTable := by
    cases hE : eager <;> simp [ext, hE, ext2, ext1, ext0,
      Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty]
  have hCallSqrt : ext.calls 0 1 (V4CallSpec.ofCallSpecExact 1 1 1 sqrtCallSpec) := by
    cases hE : eager <;> simp [ext, hE, ext2, ext1,
      Arm64EnvCtx.withCallFam]
  have hCallMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ext.calls 2 3 (V4CallSpec.ofCallSpecExact 3 3 0 (ipnsortMemcpySpec dq dstBs srcBs mcs)) := by
    intro dq dstBs srcBs
    cases hE : eager <;>
    · simp only [ext, hE, Bool.false_eq_true, ↓reduceIte, ext2, Arm64EnvCtx.withCallFam]
      exact Or.inr (Or.inl ⟨trivial, trivial, ⟨(dq, dstBs, srcBs), rfl⟩⟩)
  have hCallSmall : eager = true →
      ∀ (ys : List (BitVec 64)) (sc : Nat), ys.length ≤ 32 →
        ext.calls 1 2 (V4CallSpec.ofCallSpecExact 2 7 0 (driftQuicksortSmallU64Spec ys sc)) := by
    intro hE ys sc hLen
    simp only [ext, hE, ↓reduceIte, Arm64EnvCtx.withCallFam]
    exact Or.inl ⟨trivial, trivial, ⟨⟨(ys, sc), hLen⟩, rfl⟩⟩
  have hCallLazy : eager = false →
      ∀ (ys : List (BitVec 64)) (sc limit : Nat),
        ys.length ≤ xs.length → limit ≤ driftsortQsortMaxLimit xs.length →
        ext.calls 1 2 (V4CallSpec.ofCallSpecExact 2 7 0
          (driftQuicksortU64Spec ys sc none limit qsortStack)) := by
    intro hE ys sc lim hLen hLim
    simp only [ext, hE, Bool.false_eq_true, ↓reduceIte, Arm64EnvCtx.withCallFam]
    exact Or.inl ⟨trivial, trivial, ⟨⟨(ys, sc, lim), hLen, hLim⟩, rfl⟩⟩
  have hSelfAddr : ext.symAddr selfSym = pl.atomAddr driftSortU64CanonAtom.id := by
    rw [hExtSym]; rfl
  rw [← hSelfAddr]
  refine fnSpecAt_of_callSpec_singleMidFn_noTpidr
    (ext := ext) (stackOf := stackOf) (sym := selfSym) (ccId := 0)
    (nArgs := 6) (nRets := 0) (sn := stackNeed) (fn := driftSortU64_l2)
    (spec := driftSortU64Spec xs scLen eager stackNeed)
    hExtSound (by rw [hExtCC]; exact hCc0) rfl (by exact hEntryStackLe) ?_
    (driftSortU64_wpProgCall hCallSqrt hCallSmall hCallLazy hCallMemcpy)
  intro envCtx hSymEq _ hCcEq hEnvCalls
  have hLowerWith := driftSortU64_lowerSoundWith onExit pl ctx envCtx maxCallee
    (fun d => stackOf d.sym) hCode hVen
    (fun d hd => by
      simp only [driftSortU64_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> simp only [stackOf, maxCallee] <;> omega)
    (fun desc calleeCc sig spec hMem hLk hSig hCall => by
      simp only [driftSortU64_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl
      · refine ⟨rfl, ?_⟩
        have hC := hEnvCalls 0 1 calleeCc sig spec (by rw [hExtCC]; exact hLk) hSig hCall
        simpa [hExtSym, driftSortU64SymAddr, driftSymSqrtApprox] using hC
      · refine ⟨rfl, ?_⟩
        have hC := hEnvCalls 1 2 calleeCc sig spec (by rw [hExtCC]; exact hLk) hSig hCall
        simpa [hExtSym, driftSortU64SymAddr, driftSymQuicksort] using hC
      · refine ⟨rfl, ?_⟩
        have hC := hEnvCalls 2 3 calleeCc sig spec (by rw [hExtCC]; exact hLk) hSig hCall
        simpa [hExtSym, driftSortU64SymAddr, driftSymMemcpy] using hC)
  have hAddrEq : ext.symAddr selfSym = pl.atomAddr driftSortU64CanonAtom.id := hSelfAddr
  have hCc0 : driftSortU64_cc = aapcs64CallConv 6 0 0 0 false := by decide
  have hStackEq : driftSortU64_hints.frameSize + maxCallee = stackOf selfSym := rfl
  rw [hAddrEq, ← hCc0, ← hStackEq]
  intro tp rb cap p t hsp hcap
  obtain ⟨ab, _, hR⟩ := hLowerWith tp rb cap p t hsp hcap
  exact ⟨ab, hR⟩

public section

/-- Canonical `FnSpecAt` contract for `core::slice::sort::stable::drift::sort<u64/usize>` with
    `eager = true` (depends only on small-slice `quicksort`, `sqrt_approx`, and `memcpy`). -/
public theorem ruststd_drift_sort_u64_eager_canon_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (xs : List (BitVec 64)) (scLen mcs stackNeed : Nat)
    (hStack : driftSortEagerU64StackNeed mcs ≤ stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded driftSortU64CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded driftSortU64CanonAtom pl)
    (hSqrt : AbiCallOk onExit (pl.resolveTarget (.sym driftSymSqrtApprox false) 0) ctx sqrtApproxSpec .sysv)
    (hQsortSmall : ∀ (ys : List (BitVec 64)) (sc : Nat), ys.length ≤ 32 →
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymQuicksort false) 0)
        (driftQuicksortSmallU64Spec ys sc))
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymMemcpy false) 0)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr driftSortU64CanonAtom.id)
      (driftSortU64Spec xs scLen true stackNeed) :=
  driftSortU64_canon_fnSpecAt_core xs scLen mcs stackNeed true hStack hCode hVen hSqrt
    (fun _ => hQsortSmall) (fun h => Bool.noConfusion h) hMemcpy

/-- Relocation-polymorphic `FnSpecAt` contract for `core::slice::sort::stable::drift::sort<u64/usize>`
    with `eager = true` (depends only on `driftQuicksortSmallU64Spec`, `sqrtApproxSpec`, and
    `ipnsortMemcpySpec`). -/
public theorem ruststd_drift_sort_u64_eager_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftSortTargets)
    (xs : List (BitVec 64)) (scLen mcs stackNeed : Nat)
    (hStack : driftSortEagerU64StackNeed mcs ≤ stackNeed)
    (hMatch : isDriftSortU64Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hSqrt : AbiCallOk onExit (pl.targetBase t.sqrtApproxTarget) ctx sqrtApproxSpec .sysv)
    (hQsortSmall : ∀ (ys : List (BitVec 64)) (sc : Nat), ys.length ≤ 32 →
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.quicksortTarget)
        (driftQuicksortSmallU64Spec ys sc))
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (driftSortU64Spec xs scLen true stackNeed) := by
  let pl' := driftPullPlacementTarget pl canonDriftSortU64AtomId atom.id t.symMap
  have hCode' : ctx ⊢ CodeAtomLoaded driftSortU64CanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_isDriftSortU64Atom hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded driftSortU64CanonAtom pl' :=
    Entails.trans hVen (atomVeneersLoaded_of_isDriftSortU64Atom hMatch)
  have hRes : ∀ (s : String), pl'.resolveTarget (.sym s false) 0 = pl.targetBase (t.symMap s) := by
    intro s; simp [pl']
  have hSqrt' : AbiCallOk onExit (pl'.resolveTarget (.sym driftSymSqrtApprox false) 0) ctx sqrtApproxSpec .sysv := by
    rw [hRes]; simpa [DriftSortTargets.symMap] using hSqrt
  have hQsort' : ∀ (ys : List (BitVec 64)) (sc : Nat), ys.length ≤ 32 →
      ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym driftSymQuicksort false) 0)
        (driftQuicksortSmallU64Spec ys sc) := by
    intro ys sc hLen
    rw [hRes]; simpa [DriftSortTargets.symMap, driftSymSqrtApprox, driftSymQuicksort] using
      hQsortSmall ys sc hLen
  have hMemcpy' : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym driftSymMemcpy false) 0)
        (ipnsortMemcpySpec dq dstBs srcBs mcs) := by
    intro dq dstBs srcBs
    rw [hRes]; simpa [DriftSortTargets.symMap, driftSymSqrtApprox, driftSymQuicksort,
      driftSymMemcpy] using hMemcpy dq dstBs srcBs
  have h := ruststd_drift_sort_u64_eager_canon_fnSpecAt (pl := pl') xs scLen mcs stackNeed
    hStack hCode' hVen' hSqrt' hQsort' hMemcpy'
  have hId : driftSortU64CanonAtom.id = canonDriftSortU64AtomId := rfl
  rw [hId, driftPullPlacementTarget_atomAddr_self] at h
  exact h

/-- Relocation-polymorphic `AbiCallOk` contract for `core::slice::sort::stable::drift::sort<u64/usize>`
    with `eager = true`. -/
public theorem ruststd_drift_sort_u64_eager_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftSortTargets)
    (xs : List (BitVec 64)) (scLen mcs stackNeed : Nat)
    (hStack : driftSortEagerU64StackNeed mcs ≤ stackNeed)
    (hMatch : isDriftSortU64Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hSqrt : AbiCallOk onExit (pl.targetBase t.sqrtApproxTarget) ctx sqrtApproxSpec .sysv)
    (hQsortSmall : ∀ (ys : List (BitVec 64)) (sc : Nat), ys.length ≤ 32 →
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.quicksortTarget)
        (driftQuicksortSmallU64Spec ys sc))
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (driftSortU64Spec xs scLen true stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt (ruststd_drift_sort_u64_eager_fnSpecAt atom t xs scLen mcs stackNeed
    hStack hMatch hCode hVen hSqrt hQsortSmall hMemcpy)

/-- Canonical `FnSpecAt` contract for `core::slice::sort::stable::drift::sort<u64/usize>` with
    `eager = false` (depends only on `driftQuicksortU64Spec`, `sqrtApproxSpec`, and
    `ipnsortMemcpySpec`). -/
public theorem ruststd_drift_sort_u64_lazy_canon_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (xs : List (BitVec 64)) (scLen mcs stackNeed : Nat)
    (hStack : driftSortU64StackNeed false xs.length mcs ≤ stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded driftSortU64CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded driftSortU64CanonAtom pl)
    (hSqrt : AbiCallOk onExit (pl.resolveTarget (.sym driftSymSqrtApprox false) 0) ctx sqrtApproxSpec .sysv)
    (hQsort : ∀ (ys : List (BitVec 64)) (sc limit : Nat),
      ys.length ≤ xs.length → limit ≤ driftsortQsortMaxLimit xs.length →
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymQuicksort false) 0)
        (driftQuicksortU64Spec ys sc none limit (driftQuicksortU64StackNeed limit ys.length mcs)))
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymMemcpy false) 0)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr driftSortU64CanonAtom.id)
      (driftSortU64Spec xs scLen false stackNeed) :=
  driftSortU64_canon_fnSpecAt_core xs scLen mcs stackNeed false hStack hCode hVen hSqrt
    (fun h => Bool.noConfusion h) (fun _ => hQsort) hMemcpy

/-- Relocation-polymorphic `FnSpecAt` contract for `core::slice::sort::stable::drift::sort<u64/usize>`
    with `eager = false`. -/
public theorem ruststd_drift_sort_u64_lazy_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftSortTargets)
    (xs : List (BitVec 64)) (scLen mcs stackNeed : Nat)
    (hStack : driftSortU64StackNeed false xs.length mcs ≤ stackNeed)
    (hMatch : isDriftSortU64Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hSqrt : AbiCallOk onExit (pl.targetBase t.sqrtApproxTarget) ctx sqrtApproxSpec .sysv)
    (hQsort : ∀ (ys : List (BitVec 64)) (sc limit : Nat),
      ys.length ≤ xs.length → limit ≤ driftsortQsortMaxLimit xs.length →
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.quicksortTarget)
        (driftQuicksortU64Spec ys sc none limit (driftQuicksortU64StackNeed limit ys.length mcs)))
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (driftSortU64Spec xs scLen false stackNeed) := by
  let pl' := driftPullPlacementTarget pl canonDriftSortU64AtomId atom.id t.symMap
  have hCode' : ctx ⊢ CodeAtomLoaded driftSortU64CanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_isDriftSortU64Atom hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded driftSortU64CanonAtom pl' :=
    Entails.trans hVen (atomVeneersLoaded_of_isDriftSortU64Atom hMatch)
  have hRes : ∀ (s : String), pl'.resolveTarget (.sym s false) 0 = pl.targetBase (t.symMap s) := by
    intro s; simp [pl']
  have hSqrt' : AbiCallOk onExit (pl'.resolveTarget (.sym driftSymSqrtApprox false) 0) ctx sqrtApproxSpec .sysv := by
    rw [hRes]; simpa [DriftSortTargets.symMap] using hSqrt
  have hQsort' : ∀ (ys : List (BitVec 64)) (sc limit : Nat),
      ys.length ≤ xs.length → limit ≤ driftsortQsortMaxLimit xs.length →
      ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym driftSymQuicksort false) 0)
        (driftQuicksortU64Spec ys sc none limit (driftQuicksortU64StackNeed limit ys.length mcs)) := by
    intro ys sc lim hLen hLim
    rw [hRes]; simpa [DriftSortTargets.symMap, driftSymSqrtApprox, driftSymQuicksort] using
      hQsort ys sc lim hLen hLim
  have hMemcpy' : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym driftSymMemcpy false) 0)
        (ipnsortMemcpySpec dq dstBs srcBs mcs) := by
    intro dq dstBs srcBs
    rw [hRes]; simpa [DriftSortTargets.symMap, driftSymSqrtApprox, driftSymQuicksort,
      driftSymMemcpy] using hMemcpy dq dstBs srcBs
  have h := ruststd_drift_sort_u64_lazy_canon_fnSpecAt (pl := pl') xs scLen mcs stackNeed
    hStack hCode' hVen' hSqrt' hQsort' hMemcpy'
  have hId : driftSortU64CanonAtom.id = canonDriftSortU64AtomId := rfl
  rw [hId, driftPullPlacementTarget_atomAddr_self] at h
  exact h

/-- Relocation-polymorphic `AbiCallOk` contract for `core::slice::sort::stable::drift::sort<u64/usize>`
    with `eager = false`. -/
public theorem ruststd_drift_sort_u64_lazy_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftSortTargets)
    (xs : List (BitVec 64)) (scLen mcs stackNeed : Nat)
    (hStack : driftSortU64StackNeed false xs.length mcs ≤ stackNeed)
    (hMatch : isDriftSortU64Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hSqrt : AbiCallOk onExit (pl.targetBase t.sqrtApproxTarget) ctx sqrtApproxSpec .sysv)
    (hQsort : ∀ (ys : List (BitVec 64)) (sc limit : Nat),
      ys.length ≤ xs.length → limit ≤ driftsortQsortMaxLimit xs.length →
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.quicksortTarget)
        (driftQuicksortU64Spec ys sc none limit (driftQuicksortU64StackNeed limit ys.length mcs)))
    (hMemcpy : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.memcpyTarget)
        (ipnsortMemcpySpec dq dstBs srcBs mcs)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (driftSortU64Spec xs scLen false stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt (ruststd_drift_sort_u64_lazy_fnSpecAt atom t xs scLen mcs stackNeed
    hStack hMatch hCode hVen hSqrt hQsort hMemcpy)

end

end VerifiedLibraries.RustStd.Sort
