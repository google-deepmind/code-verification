/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortDefs
public import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortScalarAtoms

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.RustStd.Proofs.Sort.DriftsortV5Helpers
import VerifiedLibraries.RustStd.Proofs.Sort.IpnsortV5Helpers
import VerifiedLibraries.RustStd.Proofs.Sort.DriftQuicksortU8Small
import VerifiedLibraries.RustStd.Proofs.Sort.DriftQuicksortU8Part
import VerifiedLibraries.RustStd.Generated.Sort.DriftQuicksortU8Decomp

/-!
# Rust `core::slice::sort::stable::quicksort::quicksort::<u8>` — ProofLib V5 Proofs

End-to-end placement-generic proofs for `stable::quicksort::<u8>` (456 insns, self-recursive,
frame `0x70 = 112` bytes), exporting:

1. **Small-only contract** (`ruststd_drift_quicksort_u8_small_fnSpecAt` / `_abi_ok`):
   satisfies `driftQuicksortSmallU8Spec` for `len ≤ 32`, requiring ONLY `sort8StableU8Spec`
   (no `median3_rec`, `memcpy`, `drift::sort`, or self-recursion).
2. **Full general recursive contract** (`ruststd_drift_quicksort_u8_fnSpecAt` / `_abi_ok`):
   satisfies `driftQuicksortU8Spec` via depth-indexed `arm64_wpProgCallN_rec_gen` +
   `Arm64ProgLinkedDepth`, composing `median3_rec`, `DriftQuicksortU8Small`, `DriftQuicksortU8Part`,
   self-recursive `quicksort`, and `drift::sort(eager = true)` fallback.
-/

set_option autoImplicit false

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure VerifiedLibraries.RustStd.Pure.Driftsort
open VerifiedLibraries.RustStd.Generated.Sort.DriftQuicksortU8Decomp

namespace VerifiedLibraries.RustStd.Sort

/-! ## 1. Pure & Alloca Helpers -/

private theorem driftsortMedian3Depth_mono : ∀ {n m : Nat}, n ≤ m →
    driftsortMedian3Depth n ≤ driftsortMedian3Depth m := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro m hnm
    unfold driftsortMedian3Depth
    dsimp only
    split
    · split <;> omega
    · split
      · omega
      · have hle : n / 8 ≤ m / 8 := Nat.div_le_div_right hnm
        have hlt : n / 8 < n := by omega
        have := ih (n / 8) hlt hle
        omega

private theorem median3StackNeed_mono' {n m : Nat} (hle : n ≤ m) :
    median3StackNeed n ≤ median3StackNeed m := by
  unfold median3StackNeed
  have := driftsortMedian3Depth_mono hle
  omega

private theorem dq8_ptsTo_of_len8 (addr : BitVec 64) (bs : List (BitVec 8)) (hLen : bs.length = 8) :
    ptsTo addr .full bs = ptsToU64 addr .full (AsmCore.word64OfBytesLE bs 0) := by
  have hEq : AsmCore.leBytes64 (AsmCore.word64OfBytesLE bs 0) = bs := by
    have h1 := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
    simpa [List.drop_zero, List.take_of_length_le (by omega : bs.length ≤ 8)] using h1
  change ptsTo addr .full bs = ptsTo addr .full (AsmCore.leBytes64 (AsmCore.word64OfBytesLE bs 0))
  rw [hEq]

private theorem dq8_u8Array_focus (ptr : BitVec 64) (dq : Dfrac) (xs : List (BitVec 8))
    {i : Nat} (hi : i < xs.length) (hBound : xs.length < 2 ^ 64) :
    ptsTo ptr dq (u8ListBytes xs) =
      ptsTo ptr dq (u8ListBytes (xs.take i)) ∗
      ptsTo (ptr + BitVec.ofNat 64 i) dq [xs[i]] ∗
      ptsTo (ptr + BitVec.ofNat 64 (i + 1)) dq (u8ListBytes (xs.drop (i + 1))) := by
  rw [u8Array_split_at ptr dq xs i (by omega) (by omega)]
  have hDrop : xs.drop i = xs[i] :: xs.drop (i + 1) := List.drop_eq_getElem_cons hi
  have hDropSp : ptsTo (ptr + BitVec.ofNat 64 i) dq (u8ListBytes (xs.drop i)) =
      ptsTo (ptr + BitVec.ofNat 64 i) dq [xs[i]] ∗
      ptsTo (ptr + BitVec.ofNat 64 (i + 1)) dq (u8ListBytes (xs.drop (i + 1))) := by
    rw [hDrop, show xs[i] :: xs.drop (i + 1) = [xs[i]] ++ xs.drop (i + 1) from rfl,
      u8ListBytes_append, AtomSep.ptsTo_append (by rw [u8ListBytes_length, u8ListBytes_length, List.length_singleton, List.length_drop]; omega)]
    have hAddr : ptr + BitVec.ofNat 64 i + BitVec.ofNat 64 (u8ListBytes [xs[i]]).length =
        ptr + BitVec.ofNat 64 (i + 1) := by
      rw [u8ListBytes_length, List.length_singleton]
      have h1 : BitVec.ofNat 64 (i + 1) = BitVec.ofNat 64 i + 1#64 := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [h1, BitVec.add_assoc]
    rw [hAddr]; rfl
  rw [hDropSp]

private theorem dq8_alloca16_split (ab : AllocaId → BitVec 64) :
    midAllocaRes arm64V4Arch.logic driftQuicksortU8_l2.allocas ab ⊢
      ⌜ab 0 + 12#64 ≠ 0#64⌝ ∗
      ptsToUninit (ab 0) 8 ∗
      ptsToUninit (ab 0 + 8#64) 4 ∗
      ptsToUninit (ab 0 + 12#64) 1 ∗
      ptsToUninit (ab 0 + 13#64) 3 := by
  have hAlloc : driftQuicksortU8_l2.allocas = [{ size := 16, align := 16 }] ∨
      driftQuicksortU8_l2.allocas = [{ size := 16, align := 8 }] ∨
      driftQuicksortU8_l2.allocas = [{ size := 16, align := 1 }] := by
    decide
  rcases hAlloc with hA | hA | hA <;> rw [hA, midAllocaRes_singleton] <;> (
    change (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗ emp) ⊢ _
    rw [sepConj_emp]
    refine pure_sepConj_elim_left fun _ => ?_
    refine Entails.trans (assert_pure_left (ptsToUninit_va_bound (addr := ab 0) (len := 16) (by omega))) ?_
    refine pure_sepConj_elim_left fun hVa => ?_
    have hNe0 : ab 0 + 12#64 ≠ 0#64 := by
      intro hEq
      have h1 := congrArg BitVec.toNat hEq
      unfold USER_VA_LIMIT at hVa
      rw [BitVec.toNat_add] at h1
      simp only [BitVec.toNat_ofNat] at h1
      rw [Nat.mod_eq_of_lt (by omega)] at h1
      omega
    refine Entails.trans (by sep_perm : ptsToUninit (ab 0) 16 ⊢ emp ∗ ptsToUninit (ab 0) 16) ?_
    refine sepConj_mono (pure_intro hNe0) ?_
    refine Entails.trans (ptsToUninit_split_ent (ab 0) 8 16 (by omega) (by omega)) ?_
    refine sepConj_mono Entails.rfl ?_
    refine Entails.trans (ptsToUninit_split_ent (ab 0 + 8#64) 4 8 (by omega) (by omega)) ?_
    refine sepConj_mono Entails.rfl ?_
    have h12 : ab 0 + 8#64 + 4#64 = ab 0 + 12#64 := by bv_omega
    rw [h12]
    refine Entails.trans (ptsToUninit_split_ent (ab 0 + 12#64) 1 4 (by omega) (by omega)) ?_
    have h13 : ab 0 + 12#64 + 1#64 = ab 0 + 13#64 := by bv_omega
    rw [h13]
    exact Entails.rfl)

private theorem dq8_alloca16_reclaim (ab : AllocaId → BitVec 64) (spill : BitVec 64) (piv : BitVec 8) :
    (ptsToU64 (ab 0) .full spill ∗
     ptsToUninit (ab 0 + 8#64) 4 ∗
     ptsTo (ab 0 + 12#64) .full [piv] ∗
     ptsToUninit (ab 0 + 13#64) 3) ⊢
      |==> midAllocaRes arm64V4Arch.logic driftQuicksortU8_l2.allocas ab := by
  have hAlloc : driftQuicksortU8_l2.allocas = [{ size := 16, align := 16 }] ∨
      driftQuicksortU8_l2.allocas = [{ size := 16, align := 8 }] ∨
      driftQuicksortU8_l2.allocas = [{ size := 16, align := 1 }] := by
    decide
  rcases hAlloc with hA | hA | hA <;> rw [hA, midAllocaRes_singleton] <;> (
    change _ ⊢ |==> (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗ emp)
    rw [sepConj_emp]
    have hSp : ptsToU64 (ab 0) .full spill ⊢ |==> ptsToUninit (ab 0) 8 :=
      AtomSep.ptsToU64_to_uninit (ab 0) spill
    have hPiv : ptsTo (ab 0 + 12#64) .full [piv] ⊢ |==> ptsToUninit (ab 0 + 12#64) 1 := by
      simpa [u8ListBytes] using ptsTo_u8List_to_uninit (ab 0 + 12#64) [piv]
    refine Entails.trans (sepConj_mono hSp (sepConj_mono Entails.rfl (sepConj_mono hPiv Entails.rfl))) ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ((|==> ptsToUninit (ab 0) 8) ∗ (|==> ptsToUninit (ab 0 + 12#64) 1)) ∗
      (ptsToUninit (ab 0 + 8#64) 4 ∗ ptsToUninit (ab 0 + 13#64) 3)) ?_
    refine Entails.trans (sepConj_mono (bupd_sepConj _ _) Entails.rfl) ?_
    refine Entails.trans (bupd_frame_r _ _) ?_
    refine bupd_mono ?_
    have h13 : ab 0 + 12#64 + 1#64 = ab 0 + 13#64 := by bv_omega
    have h12 : ab 0 + 8#64 + 4#64 = ab 0 + 12#64 := by bv_omega
    refine Entails.trans (by rw [h13]; sep_perm : _ ⊢
      ptsToUninit (ab 0) 8 ∗
      (ptsToUninit (ab 0 + 8#64) 4 ∗
       (ptsToUninit (ab 0 + 12#64) 1 ∗ ptsToUninit (ab 0 + 12#64 + 1#64) (4 - 1)))) ?_
    refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (ptsToUninit_merge_ent (ab 0 + 12#64) 1 4 (by omega) (by omega)))) ?_
    rw [← h12]
    refine Entails.trans (sepConj_mono Entails.rfl
      (ptsToUninit_merge_ent (ab 0 + 8#64) 4 8 (by omega) (by omega))) ?_
    refine Entails.trans (ptsToUninit_merge_ent (ab 0) 8 16 (by omega) (by omega)) ?_
    refine Entails.trans (assert_pure_left (ptsToUninit_va_bound (addr := ab 0) (len := 16) (by omega))) ?_
    refine pure_sepConj_elim_left fun hVa => ?_
    unfold USER_VA_LIMIT at hVa
    refine Entails.trans (by sep_perm : ptsToUninit (ab 0) 16 ⊢ emp ∗ ptsToUninit (ab 0) 16) ?_
    exact sepConj_mono (pure_intro (by omega)) Entails.rfl)

private theorem dq8_reclaim_scratch (scPtr : BitVec 64) (sc1 : List (BitVec 8))
    (n scLen : Nat) (h1Len : sc1.length = n) (hScCap : n ≤ scLen) (hScBound : scLen ≤ 2 ^ 63) :
    (ptsTo scPtr .full (u8ListBytes sc1) ∗ ptsToUninit (scPtr + BitVec.ofNat 64 n) (scLen - n)) ⊢
      |==> ptsToUninit scPtr scLen :=
  ptsToUninit_of_write_head scPtr scLen n (u8ListBytes sc1)
    (by rw [u8ListBytes_length]; exact h1Len) hScCap (by omega)

private theorem ancPivotU8Res_sub {anc : AncPivot 8} {xs sub : List (BitVec 8)} {x5 : BitVec 64}
    (hSub : ∀ x ∈ sub, x ∈ xs) :
    ancPivotU8Res anc xs x5 ⊢ ancPivotU8Res anc sub x5 := by
  cases anc with
  | none => exact Entails.rfl
  | some p =>
    rcases p with ⟨addr, dq, v⟩
    dsimp only [ancPivotU8Res]
    refine pure_sepConj_elim_left fun ⟨hx5, hne, hall⟩ => ?_
    refine Entails.trans (by sep_perm : ptsTo addr dq [v] ⊢ emp ∗ ptsTo addr dq [v]) ?_
    exact sepConj_mono (pure_intro ⟨hx5, hne, fun x hx => hall x (hSub x hx)⟩) Entails.rfl

private theorem dq8_fp_sub4 (ab : AllocaId → BitVec 64) :
    (ab 0 + 16#64) + 0xfffffffffffffffc#64 = ab 0 + 12#64 := by bv_omega

private theorem dq8_fp_minus4 (ab : AllocaId → BitVec 64) :
    (ab 0 + 16#64) - 4#64 = ab 0 + 12#64 := by bv_omega

private theorem bv64_zext32_trunc32_sub1 {k : Nat} (hk : k + 1 < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (k + 1)) - 1#32) = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_sub_of_le]
  · simp [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  · simp [BitVec.le_def, Nat.mod_eq_of_lt hk]

private theorem bv64_zext32_trunc32_self {k : Nat} (hk : k < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 k)) = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt hk]

private theorem bv64_add_sub_self (ptr : BitVec 64) (a : BitVec 64) :
    (ptr + a) - ptr = a := by bv_omega

/-! ## 2. Direct O(1) Call Steppers (`drift::sort` & self-recursive `quicksort`) -/

/-- Direct O(1) stepping lemma for external `drift::sort<u8>(eager = true)` (`sym = 4, cc = 30`). -/
private theorem dq8_driftSort_call {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {d : Nat} {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    {ptr scPtr cmp : BitVec 64} {xs : List (BitVec 8)} {scLen driftStack : Nat} {F : SepProp}
    (hP4 : P.fns 4 = none)
    (hDrift : ext.calls 4 30 (V4CallSpec.ofCallSpecExact 30 6 0
      (driftSortU8Spec xs scLen true driftStack)))
    (hArgs : envGetList env argVars =
      [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 xs.length),
       .int .w64 scPtr, .int .w64 (BitVec.ofNat 64 scLen),
       .int .w64 1#64, .int .w64 cmp])
    (hLen : xs.length < 2 ^ 30) (hScCap : max (xs.length - xs.length / 2) 48 ≤ scLen)
    (hScBound : scLen ≤ 2 ^ 63)
    (hCont : ∀ ys : List (BitVec 8), StableSortedByKey BitVec.toNat xs ys →
      (ptsTo ptr .full (u8ListBytes ys) ∗ ptsToUninit scPtr scLen ∗ F) ⊢
        wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit
          rest env k) :
    (ptsTo ptr .full (u8ListBytes xs) ∗ ptsToUninit scPtr scLen ∗ F) ⊢
      wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit
        (.call 4 30 argVars :: rest) env k := by
  dsimp only [wpOps, wpOp]
  rw [hArgs]
  let sp := V4CallSpec.ofCallSpecExact 30 6 0 (driftSortU8Spec xs scLen true driftStack)
  refine Entails.trans ?_ (arm64V4Arch.logic.sepExistsT_intro _ sp)
  have hCall : ∀ args : List Val, sp.pre args ⊢
      wpProgCallN arm64V4Arch .erased P ext cfg onExit d 4 30 args (sp.post args) := fun args =>
    wpProgCallN_ext (A := arm64V4Arch) hP4 hDrift (F := emp)
      (by change sp.pre args ⊢ sp.pre args ∗ emp; rw [sepConj_emp]; exact Entails.rfl)
      (fun _ => by change sp.post args _ ∗ emp ⊢ sp.post args _; rw [sepConj_emp]; exact Entails.rfl)
  refine Entails.trans (by sep_perm : _ ⊢
    emp ∗ (ptsTo ptr .full (u8ListBytes xs) ∗ ptsToUninit scPtr scLen) ∗ F) ?_
  refine sepConj_mono (pure_intro hCall) (sepConj_mono ?_ ?_)
  · dsimp only [sp, V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, driftSortU8Spec,
      CallSpec.fn6_void, CallSpec.fn6, CallSpec.a64, List.map, matchGprList]
    refine Entails.trans (by sep_perm : _ ⊢
      emp ∗ (ptsTo ptr .full (u8ListBytes xs) ∗ ptsToUninit scPtr scLen)) ?_
    exact sepConj_mono (pure_intro ⟨rfl, rfl, rfl, hLen, hScCap, hScBound⟩) Entails.rfl
  · refine arm64V4Arch.logic.sepForallT_intro fun rets => sepImp_intro ?_
    cases rets with
    | cons _ _ =>
      dsimp only [sp, V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, driftSortU8Spec,
        CallSpec.fn6_void, CallSpec.fn6, CallSpec.a64, List.map, matchGprList]
      refine Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ F) (pure_sepConj_elim_left False.elim)
    | nil =>
      dsimp only [sp, V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, driftSortU8Spec,
        CallSpec.fn6_void, CallSpec.fn6, CallSpec.a64, List.map, matchGprList, List.reverse]
      refine Entails.trans (by sep_perm : _ ⊢
        (∃ₛ ys : List (BitVec 8), ⌜StableSortedByKey BitVec.toNat xs ys⌝ ∗
          ptsTo ptr .full (u8ListBytes ys) ∗ ptsToUninit scPtr scLen) ∗ F) ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun ys => ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜StableSortedByKey BitVec.toNat xs ys⌝ ∗
        (ptsTo ptr .full (u8ListBytes ys) ∗ ptsToUninit scPtr scLen ∗ F)) ?_
      refine pure_sepConj_elim_left fun hSort => hCont ys hSort

/-- Direct O(1) stepping lemma for self-recursive `quicksort<u8>` (`sym = 0, cc = 35`). -/
private theorem dq8_self_call {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {d : Nat} {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    {Pre : SepProp} {Post : List Val → SepProp} {args : List Val} {F : SepProp}
    (hArgs : envGetList env argVars = args)
    (hCall : Pre ⊢ wpProgCallN arm64V4Arch .erased P ext cfg onExit d 0 35 args Post)
    (hCont : ∀ rets : List Val, (Post rets ∗ F) ⊢
      wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit
        rest (rets.reverse ++ env) k) :
    (Pre ∗ F) ⊢
      wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit
        (.call 0 35 argVars :: rest) env k := by
  dsimp only [wpOps, wpOp]
  rw [hArgs]
  let sp : V4CallSpec SepProp := {
    cc := 35
    pre := fun a => ⌜a = args⌝ ∗ Pre
    post := fun _ r => Post r
  }
  refine Entails.trans ?_ (arm64V4Arch.logic.sepExistsT_intro _ sp)
  have hCallSp : ∀ a : List Val, sp.pre a ⊢
      wpProgCallN arm64V4Arch .erased P ext cfg onExit d 0 35 a (sp.post a) := fun a =>
    pure_sepConj_elim_left fun hEq => by subst hEq; exact hCall
  refine Entails.trans (by sep_perm : _ ⊢ emp ∗ Pre ∗ F) ?_
  refine sepConj_mono (pure_intro hCallSp) (sepConj_mono ?_ ?_)
  · refine Entails.trans (by sep_perm : Pre ⊢ emp ∗ Pre) ?_
    exact sepConj_mono (pure_intro rfl) Entails.rfl
  · refine arm64V4Arch.logic.sepForallT_intro fun rets => sepImp_intro ?_
    refine Entails.trans (by sep_perm : _ ⊢ Post rets ∗ F) ?_
    exact hCont rets

/-! ## 3. Shared L2 Lowering Bridge & Symbol Address Map -/

private def dq8SymAddr (pl : LinkPlacement) (entrySym : SymId) (s : SymId) : BitVec 64 :=
  if s = entrySym then pl.atomAddr canonDriftQuicksortU8AtomId
  else match driftQuicksortU8_hints.callees.find? (fun d => d.sym == s) with
    | some d => pl.resolveTarget d.target d.addend
    | none => match driftQuicksortU8_hints.dataRefs.find? (fun d => d.sym == s) with
      | some d => pl.resolveTarget d.target d.addend - BitVec.ofInt 64 d.symAddend
      | none => match driftQuicksortU8_hints.syms.find? (fun d => d.sym == s) with
        | some d => pl.resolveTarget d.target d.addend
        | none => 0#64

private theorem dq8SymAddr_callees_ne (pl : LinkPlacement) (entrySym : SymId)
    (hNoEntry : ∀ d ∈ driftQuicksortU8_hints.callees, d.sym ≠ entrySym) :
    ∀ desc ∈ driftQuicksortU8_hints.callees,
      dq8SymAddr pl entrySym desc.sym = pl.resolveTarget desc.target desc.addend := by
  intro desc hMem
  have hUniq : ∀ d ∈ driftQuicksortU8_hints.callees,
      driftQuicksortU8_hints.callees.find? (fun x => x.sym == d.sym) = some d := by
    decide
  have hNe := hNoEntry desc hMem
  have hF := hUniq desc hMem
  simp [dq8SymAddr, hNe, hF]

private theorem dq8SymAddr_callees_self (pl : LinkPlacement)
    (hSelf : pl.resolveTarget (.sym driftSymQuicksort false) 0 = pl.atomAddr canonDriftQuicksortU8AtomId) :
    ∀ desc ∈ driftQuicksortU8_hints.callees,
      dq8SymAddr pl 0 desc.sym = pl.resolveTarget desc.target desc.addend := by
  intro desc hMem
  by_cases h0 : desc.sym = 0
  · have hSym0 : ∀ d ∈ driftQuicksortU8_hints.callees, d.sym = 0 →
        d.target = .sym driftSymQuicksort false ∧ d.addend = 0 := by
      decide
    obtain ⟨hT, hA⟩ := hSym0 desc hMem h0
    simp [dq8SymAddr, h0, hT, hA, hSelf]
  · have hUniq : ∀ d ∈ driftQuicksortU8_hints.callees,
        driftQuicksortU8_hints.callees.find? (fun x => x.sym == d.sym) = some d := by
      decide
    simp [dq8SymAddr, h0, hUniq desc hMem]

private theorem dq8SymAddr_dataRefs (pl : LinkPlacement) (entrySym : SymId)
    (hNoEntry : ∀ d ∈ driftQuicksortU8_hints.dataRefs, d.sym ≠ entrySym) :
    ∀ desc ∈ driftQuicksortU8_hints.dataRefs,
      dq8SymAddr pl entrySym desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by
  intro desc hMem
  have hOk : ∀ d ∈ driftQuicksortU8_hints.dataRefs,
      driftQuicksortU8_hints.callees.find? (fun x => x.sym == d.sym) = none ∧
      driftQuicksortU8_hints.dataRefs.find? (fun x => x.sym == d.sym) = some d := by
    decide
  obtain ⟨hNoC, hF⟩ := hOk desc hMem
  have hNe := hNoEntry desc hMem
  simp [dq8SymAddr, hNe, hNoC, hF, BitVec.sub_add_cancel]

private theorem dq8SymAddr_syms (pl : LinkPlacement) (entrySym : SymId)
    (hNoEntry : ∀ d ∈ driftQuicksortU8_hints.syms, d.sym ≠ entrySym) :
    ∀ desc ∈ driftQuicksortU8_hints.syms,
      dq8SymAddr pl entrySym desc.sym = pl.resolveTarget desc.target desc.addend := by
  intro desc hMem
  have hOk : ∀ d ∈ driftQuicksortU8_hints.syms,
      driftQuicksortU8_hints.callees.find? (fun x => x.sym == d.sym) = none ∧
      driftQuicksortU8_hints.dataRefs.find? (fun x => x.sym == d.sym) = none ∧
      driftQuicksortU8_hints.syms.find? (fun x => x.sym == d.sym) = some d := by
    decide
  obtain ⟨hNoC, hNoD, hF⟩ := hOk desc hMem
  have hNe := hNoEntry desc hMem
  simp [dq8SymAddr, hNe, hNoC, hNoD, hF]

private theorem dq8_callees_all_sysv :
    ∀ d ∈ driftQuicksortU8_hints.callees, d.flavor = .sysv := by decide

private theorem dq8_callees_ne_99 :
    ∀ d ∈ driftQuicksortU8_hints.callees, d.sym ≠ 99 := by decide

private theorem dq8_callees_in_relocs :
    ∀ d ∈ driftQuicksortU8_hints.callees,
      ∃ r ∈ driftQuicksortU8CanonAtom.relocs, r.target = d.target := by decide

private theorem dq8_noTpidr : checkAtomNoTpidr driftQuicksortU8CanonAtom driftQuicksortU8_hints = true := by
  decide +kernel

private theorem dq8_noJump26 :
    driftQuicksortU8CanonAtom.relocs.all (fun r => r.kind != .jump26) = true := by
  decide +kernel

private theorem dq8_l2_lowerSound
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [hCtxPers : SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {maxCalleeStack : Nat} {calleeStack : Arm64AtomCalleeDesc → Nat}
    (hCode : ctx ⊢ CodeAtomLoaded driftQuicksortU8CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded driftQuicksortU8CanonAtom pl)
    (hStackLe : ∀ d ∈ driftQuicksortU8_hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ driftQuicksortU8_hints.callees →
      rustStdCallConvTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ driftQuicksortU8_hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend)
    (hSyms : ∀ desc ∈ driftQuicksortU8_hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr driftQuicksortU8CanonAtom.id) ctx envCtx
      (aapcs64CallConv 7 0 0 0 false) (112 + maxCalleeStack) .sysv driftQuicksortU8_l2 := by
  have hL1 : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr driftQuicksortU8CanonAtom.id) ctx envCtx
      (aapcs64CallConv 7 0 0 0 false) (112 + maxCalleeStack) .sysv driftQuicksortU8_l1 := by
    have hWith := arm64AtomBridge_abiLowerSoundTermNoTpidrWith
      onExit driftQuicksortU8CanonAtom pl ctx rustStdCallConvTable
      (aapcs64CallConv 7 0 0 0 false) driftQuicksortU8_hints driftQuicksortU8_l1 envCtx
      maxCalleeStack calleeStack
      (by decide) (fun _ hl => hl) hCode hVen driftQuicksortU8_cert1 dq8_noTpidr
      hStackLe hCalls hDataRefs (by intro _ _ _ _ h; cases h) (by intro _ h; cases h) hSyms
      (Or.inr (Or.inl dq8_noJump26))
    exact hWith.forget
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx hCtxPers driftQuicksortU8_l2 driftQuicksortU8_l1 :=
    L2.checkRaise_sound_term arm64V4Arch .erased ctx hCtxPers
      driftQuicksortU8_l1 driftQuicksortU8_l2 (L2.L2Hints.canonical .erased)
      (L2.rodataCtxOk_nil _ _) (L2.rawTableConsistent_empty _) driftQuicksortU8_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (hPers := hCtxPers) (by decide) Entails.rfl hRef hL1

private theorem dq8_relocs_nonWeak_of_match {atom : CodeAtom} {pl : LinkPlacement}
    {t : DriftQuicksortTargets} (hMatch : isDriftQuicksortU8Atom atom t = true) :
    ∀ r ∈ driftQuicksortU8CanonAtom.relocs,
      (driftPullPlacementTarget pl canonDriftQuicksortU8AtomId atom.id t.symMap).isUndefWeakTarget
        r.target = false := by
  intro r hrMem
  simp only [isDriftQuicksortU8Atom, isDriftTargetMapAtom, Bool.and_eq_true, beq_iff_eq] at hMatch
  have hAllNw := hMatch.2
  rw [hMatch.1.1.2, List.all_map] at hAllNw
  have hrNw : driftTargetRefNonWeak (driftRemapRelocTarget t.symMap r).target = true :=
    (List.all_eq_true.mp hAllNw) r hrMem
  have hSym : ∃ s, r.target = .sym s false := by
    have hAllSym : driftQuicksortU8CanonAtom.relocs.all
        (fun x => match x.target with | .sym _ false => true | _ => false) = true := by decide
    have hx := (List.all_eq_true.mp hAllSym) r hrMem
    cases ht : r.target with
    | atom _ _ => simp [ht] at hx
    | sym s wk => cases wk <;> simp [ht] at hx; exact ⟨s, rfl⟩
  rcases hSym with ⟨s, hs⟩
  rw [hs]
  simp only [driftRemapRelocTarget, hs] at hrNw
  cases ht : t.symMap s with
  | atom _ _ => simp [LinkPlacement.isUndefWeakTarget]
  | sym s' wk =>
    cases wk with
    | true => simp [driftTargetRefNonWeak, ht] at hrNw
    | false => simp [LinkPlacement.isUndefWeakTarget]

/-! ## 4. Part A — Small-Slice Entry (`len ≤ 32`, Requires ONLY `sort8_stable`) -/

private theorem dq8_callees_sym_target :
    (∃ d ∈ driftQuicksortU8_hints.callees, d.sym = 1 ∧ d.target = .sym driftSymMedian3 false ∧ d.addend = 0) ∧
    (∃ d ∈ driftQuicksortU8_hints.callees, d.sym = 2 ∧ d.target = .sym driftSymSort8 false ∧ d.addend = 0) ∧
    (∃ d ∈ driftQuicksortU8_hints.callees, d.sym = 3 ∧ d.target = .sym driftSymMemcpy false ∧ d.addend = 0) ∧
    (∃ d ∈ driftQuicksortU8_hints.callees, d.sym = 4 ∧ d.target = .sym driftSymSort false ∧ d.addend = 0) := by
  decide

private theorem dq8_cc_lookups :
    rustStdCallConvTable.lookup 35 = some (aapcs64CallConv 7 0 0 0 false) ∧
    rustStdCallConvTable.lookup 21 = some (aapcs64CallConv 4 1 0 0 false) ∧
    rustStdCallConvTable.lookup 15 = some (aapcs64CallConv 3 0 0 0 false) ∧
    rustStdCallConvTable.lookup 30 = some (aapcs64CallConv 6 0 0 0 false) := by
  decide

private theorem dq8_elim_bupd_ops {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {d : Nat} {ab : AllocaId → BitVec 64} {ops : List Op} {env : List Val} {k : List Val → SepProp}
    (hOk : opsReachesLoadOrCall ops = true) :
    AtomSep.IPM.ElimBupd (wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d)
      .erased ext cfg ab onExit ops env k) := by
  induction ops generalizing env with
  | nil => simp [opsReachesLoadOrCall] at hOk
  | cons op rest ih =>
    cases op with
    | load w a =>
      exact ProofLib.Core.V5.instElimBupdWpOpsLoad
        (progArchN arm64V4Arch .erased P ext cfg onExit d) ext cfg ab onExit w a rest env k
    | call s c argVars =>
      exact ProofLib.Core.V5.instElimBupdWpOpsProgCallN
        arm64V4Arch P ext cfg ab onExit d s c argVars rest env k
    | pure pop argVars =>
      have hRest : opsReachesLoadOrCall rest = true := by simpa [opsReachesLoadOrCall] using hOk
      haveI := ih (env := evalCorePureOp ext.symAddr ab cfg.tlsBase pop (envGetList env argVars) :: env) hRest
      exact @ProofLib.Core.V5.instElimBupdWpOpsPure SepProp
        (progArchN arm64V4Arch .erased P ext cfg onExit d) ext cfg ab onExit pop argVars rest env k ‹_›
    | _ => simp [opsReachesLoadOrCall] at hOk

private theorem dq8_wpBlockTerm_elim_bupd {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {d : Nat} {fn : V4Fn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {blkId : BlockId} {args : List Val} {Q : SepProp}
    (hOk : (fn.blocks[blkId]?.map fun b => opsReachesLoadOrCall b.ops) = some true)
    (h : Q ⊢ wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
      fn ab post tailPost onExit blkId args) :
    (|==> Q) ⊢ wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
      fn ab post tailPost onExit blkId args := by
  cases hBlk : fn.blocks[blkId]? with
  | none => rw [hBlk] at hOk; simp at hOk
  | some blk =>
    rw [hBlk] at hOk; simp only [Option.map_some, Option.some.injEq] at hOk
    have hElim := dq8_elim_bupd_ops (P := P) (ext := ext) (cfg := cfg) (onExit := onExit) (d := d)
      (ab := ab) (ops := blk.ops) (env := args.reverse)
      (k := fun env' => wpTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext
        blkId (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
          fn ab post tailPost onExit) post tailPost blk.term env') hOk
    have hEq := wpBlockTerm_eq_step (A := progArchN arm64V4Arch .erased P ext cfg onExit d)
      .erased ext cfg fn ab post tailPost onExit blkId args
    dsimp only [wpBlockStep] at hEq
    rw [hBlk] at hEq
    dsimp only at hEq
    rw [(progArchN arm64V4Arch .erased P ext cfg onExit d).emitLeak_erased] at hEq
    change _ = emp ∗ _ at hEq
    rw [emp_sepConj] at hEq
    have hBupd : (|==> wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit
        blk.ops args.reverse (fun env' => wpTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext
          blkId (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
            fn ab post tailPost onExit) post tailPost blk.term env')) ⊢
        wpOps (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg ab onExit
          blk.ops args.reverse (fun env' => wpTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext
            blkId (wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
              fn ab post tailPost onExit) post tailPost blk.term env') := hElim.elim_bupd
    exact Entails.trans (bupd_mono h) (hEq ▸ hBupd)

private theorem dq8_unpack_gpr1 {args : List Val} {n : Nat} {f : List (BitVec 64) → SepProp} {R Q : SepProp}
    (hCont : ∀ v : BitVec 64, ∀ tl : List Val, args = .int .w64 v :: tl →
      (Bridges.matchGprList n tl (fun vs => f (v :: vs)) ∗ R) ⊢ Q) :
    (Bridges.matchGprList (n + 1) args f ∗ R) ⊢ Q := by
  cases args with
  | nil => exact pure_sepConj_elim_left False.elim
  | cons hd tl =>
    cases hd with
    | int w v =>
      cases w with
      | w64 => exact hCont v tl rfl
      | w8 | w16 | w32 => exact pure_sepConj_elim_left False.elim
    | bool _ | v128 _ => exact pure_sepConj_elim_left False.elim

private theorem dq8_unpack_gpr7 {args : List Val} {f : List (BitVec 64) → SepProp} {R Q : SepProp}
    (hCont : ∀ v0 v1 v2 v3 v4 v5 v6 : BitVec 64,
      args = [.int .w64 v0, .int .w64 v1, .int .w64 v2, .int .w64 v3,
              .int .w64 v4, .int .w64 v5, .int .w64 v6] →
      (f [v0, v1, v2, v3, v4, v5, v6] ∗ R) ⊢ Q) :
    (Bridges.matchGprList 7 args f ∗ R) ⊢ Q := by
  refine dq8_unpack_gpr1 fun v0 t0 h0 => ?_; subst h0
  refine dq8_unpack_gpr1 fun v1 t1 h1 => ?_; subst h1
  refine dq8_unpack_gpr1 fun v2 t2 h2 => ?_; subst h2
  refine dq8_unpack_gpr1 fun v3 t3 h3 => ?_; subst h3
  refine dq8_unpack_gpr1 fun v4 t4 h4 => ?_; subst h4
  refine dq8_unpack_gpr1 fun v5 t5 h5 => ?_; subst h5
  refine dq8_unpack_gpr1 fun v6 t6 h6 => ?_; subst h6
  cases t6 with
  | cons _ _ => exact pure_sepConj_elim_left False.elim
  | nil => exact hCont v0 v1 v2 v3 v4 v5 v6 rfl

/-- Canonical placement-generic `FnSpecAt` for `stable::quicksort<u8>` on small slices (`len ≤ 32`),
    requiring ONLY `sort8StableU8Spec` (no `median3_rec`, `memcpy`, `drift::sort`, or recursion). -/
public theorem ruststd_drift_quicksort_u8_small_canon_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (xs : List (BitVec 8)) (scLen : Nat)
    (stackNeed : Nat := driftQuicksortSmallU8StackNeed)
    (hStack : driftQuicksortSmallU8StackNeed ≤ stackNeed := by omega)
    (hCode : ctx ⊢ CodeAtomLoaded driftQuicksortU8CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded driftQuicksortU8CanonAtom pl)
    (hRelocNonWeak : ∀ r ∈ driftQuicksortU8CanonAtom.relocs, pl.isUndefWeakTarget r.target = false)
    (hSort8 : ∀ (dq : Dfrac) (sub : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymSort8 false) 0)
        (sort8StableU8Spec dq sub)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr canonDriftQuicksortU8AtomId)
      (driftQuicksortSmallU8Spec xs scLen stackNeed) := by
  have hCalleeNonWeak : ∀ d ∈ driftQuicksortU8_hints.callees, pl.isUndefWeakTarget d.target = false := by
    intro d hm; rcases dq8_callees_in_relocs d hm with ⟨r, hrm, hreq⟩
    rw [← hreq]; exact hRelocNonWeak r hrm
  let entrySym : SymId := 99
  let P : MidProg := MidProg.add MidProg.empty entrySym { fn := driftQuicksortU8_l2, cc := 35 }
  let ext : Arm64EnvCtx := {
    symAddr := dq8SymAddr pl entrySym
    calls := fun s cId sp =>
      s = 2 ∧ cId = 15 ∧ ∃ (dq : Dfrac) (sub : List (BitVec 8)),
        sp = V4CallSpec.ofCallSpecExact 15 3 0 (sort8StableU8Spec dq sub)
    callsInd := fun _ _ _ => False
    callConvs := rustStdCallConvTable
  }
  let stackOf : Nat → SymId → Nat := fun _ s => if s = entrySym then 112 else 0
  have hLinked : Arm64ProgLinkedDepth onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinkedDepth_single (sym := entrySym) (ccId := 35)
      (cc := aapcs64CallConv 7 0 0 0 false) (fn := driftQuicksortU8_l2) ?_ dq8_cc_lookups.1 ?_
    · intro d s cId c sig sp hCall hCc hSig
      rcases hCall with ⟨rfl, rfl, dq, sub, rfl⟩
      have hCcEq : c = aapcs64CallConv 3 0 0 0 false :=
        Option.some.inj (hCc.symm.trans dq8_cc_lookups.2.2.1)
      subst hCcEq
      have hSigEq : sig = CallSig.c 3 0 0 .sysv := by
        have hSt : stackOf d 2 = 0 := rfl
        rw [hSt] at hSig
        exact Option.some.inj (hSig.symm.trans rfl)
      subst hSigEq
      have hAddr2 : ext.symAddr 2 = pl.resolveTarget (.sym driftSymSort8 false) 0 := by
        rcases dq8_callees_sym_target.2.1 with ⟨desc, hM, hS2, hT2, hA2⟩
        have := dq8SymAddr_callees_ne pl entrySym dq8_callees_ne_99 desc hM
        simpa [ext, hS2, hT2, hA2] using this
      rw [hAddr2]
      exact fnSpecAt_ofCallSpecExact (by rfl) (Nat.le_refl _) (hSort8 dq sub)
    · intro d envCtx hSym _ hCc hEnvCalls
      have hStEntry : stackOf (d + 1) entrySym = 112 + 0 := rfl
      have hAddrEntry : ext.symAddr entrySym = pl.atomAddr driftQuicksortU8CanonAtom.id := rfl
      rw [hStEntry, hAddrEntry]
      refine dq8_l2_lowerSound (maxCalleeStack := 0) (calleeStack := fun _ => 0)
        hCode hVen (fun _ _ => Nat.le_refl _) ?_ ?_ ?_
      · intro desc calleeCc sig sp hMem hLookup hSig hC
        have hNeEntry : desc.sym ≠ entrySym := dq8_callees_ne_99 desc hMem
        have hStD : stackOf d desc.sym = 0 := by simp [stackOf, hNeEntry]
        have hFlav : desc.flavor = .sysv := dq8_callees_all_sysv desc hMem
        rw [hFlav] at hSig
        have hFn := hEnvCalls desc.sym desc.ccId calleeCc sig sp hLookup (by rw [hStD]; exact hSig) hC
        have hAddrEq : ext.symAddr desc.sym = pl.resolveTarget desc.target desc.addend :=
          dq8SymAddr_callees_ne pl entrySym dq8_callees_ne_99 desc hMem
        rw [hAddrEq] at hFn
        exact ⟨hCalleeNonWeak desc hMem, hFn⟩
      · intro desc hMem; rw [hSym]
        exact dq8SymAddr_dataRefs pl entrySym (by intro d hm; revert d hm; decide) desc hMem
      · intro desc hMem; rw [hSym]
        exact dq8SymAddr_syms pl entrySym (by intro d hm; revert d hm; decide) desc hMem
  let v4Spec := V4CallSpec.ofCallSpecExact 35 7 0 (driftQuicksortSmallU8Spec xs scLen stackNeed)
  have hWp : ∀ args : List Val, v4Spec.pre args ⊢
      wpProgCallN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o)
        1 entrySym 35 args (v4Spec.post args) := by
    intro args
    refine wpProgCallN_enter (A := arm64V4Arch) (mf := { fn := driftQuicksortU8_l2, cc := 35 })
      (by simp [P]) rfl fun ab _ => ?_
    dsimp only [v4Spec, V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec]
    refine dq8_unpack_gpr7 fun ptr len scPtr scCap lim64 ancPtr cmp hArgs => ?_
    subst hArgs
    dsimp only [driftQuicksortSmallU8Spec, CallSpec.fn7_void, CallSpec.fn7, CallSpec.a64, List.map]
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜len = BitVec.ofNat 64 xs.length ∧ xs.length ≤ 32 ∧
        scCap = BitVec.ofNat 64 scLen ∧
        (2 ≤ xs.length → xs.length + 16 ≤ scLen) ∧ scLen ≤ 2 ^ 63⌝ ∗
      (ptsTo ptr .full (u8ListBytes xs) ∗ ptsToUninit scPtr scLen ∗
       midAllocaRes arm64V4Arch.logic driftQuicksortU8_l2.allocas ab)) ?_
    refine pure_sepConj_elim_left fun ⟨hLenEq, hLenLe, hScCapEq, hScCap, hScBound⟩ => ?_
    subst hLenEq hScCapEq
    change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 0 _
    prog_steps
    have hLt33 : ¬ (33#64).ule (BitVec.ofNat 64 xs.length) = true := by
      simp only [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp only [hLt33, Bool.false_eq_true, ↓reduceIte]
    refine driftQuicksortU8_small_wp (P := P) (ext := ext) (cfg := { tlsBase := 0#64 })
      (onExit := fun o _ => onExit o) (d := 0) (ab := ab)
      (by simp [P, entrySym]) (fun dq sub => ⟨rfl, rfl, dq, sub, rfl⟩)
      (by change (|==> |==> _) ⊢ _; rw [bupd_trans]; exact Entails.rfl) ptr scPtr xs scLen
      (midAllocaRes arm64V4Arch.logic driftQuicksortU8_l2.allocas ab)
      hLenLe hScCap hScBound fun ys hSort => ?_
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans (by sep_perm : _ ⊢
      midAllocaRes arm64V4Arch.logic driftQuicksortU8_l2.allocas ab ∗
      (ptsTo ptr .full (u8ListBytes ys) ∗ ptsToUninit scPtr scLen)) ?_
    refine sepConj_mono Entails.rfl ?_
    dsimp only [v4Spec, V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec, driftQuicksortSmallU8Spec,
      CallSpec.fn7_void, CallSpec.fn7, CallSpec.a64, List.map, Bridges.matchGprList,
      CallSpec.listGetD, AbiVal.as64]
    refine Entails.trans ?_ (sepExists_intro _ ys)
    refine Entails.trans (by sep_perm : _ ⊢ emp ∗ (ptsTo ptr .full (u8ListBytes ys) ∗ ptsToUninit scPtr scLen)) ?_
    exact sepConj_mono (pure_intro hSort) Entails.rfl
  have hOk := abiCallOk_of_wpProgCallN_noTpidr hLinked (sym := entrySym) (ccId := 35)
    (cc := aapcs64CallConv 7 0 0 0 false) (sig := CallSig.c 7 0 112 .sysv)
    (spec := v4Spec) 1 dq8_cc_lookups.1 rfl hWp
  have hAddrEntry : ext.symAddr entrySym = pl.atomAddr canonDriftQuicksortU8AtomId := rfl
  rw [hAddrEntry] at hOk
  exact fnSpecAt_of_abiCallOk_ofCallSpecExact (by rfl) hStack hOk

/-- Placement-generic `FnSpecAt` for any `atom` matching `isDriftQuicksortU8Atom` on small slices
    (`len ≤ 32`), requiring ONLY `sort8StableU8Spec`. -/
public theorem ruststd_drift_quicksort_u8_small_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftQuicksortTargets)
    (xs : List (BitVec 8)) (scLen : Nat)
    (stackNeed : Nat := driftQuicksortSmallU8StackNeed)
    (hStack : driftQuicksortSmallU8StackNeed ≤ stackNeed := by omega)
    (hMatch : isDriftQuicksortU8Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hSort8 : ∀ (dq : Dfrac) (sub : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.sort8Target) (sort8StableU8Spec dq sub)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) (driftQuicksortSmallU8Spec xs scLen stackNeed) := by
  let pl' := driftPullPlacementTarget pl canonDriftQuicksortU8AtomId atom.id t.symMap
  have hCode' : ctx ⊢ CodeAtomLoaded driftQuicksortU8CanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_isDriftQuicksortU8Atom hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded driftQuicksortU8CanonAtom pl' :=
    Entails.trans hVen (atomVeneersLoaded_of_isDriftQuicksortU8Atom hMatch)
  have hSort8' : ∀ (dq : Dfrac) (sub : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym driftSymSort8 false) 0) (sort8StableU8Spec dq sub) := by
    intro dq sub
    have hEq : pl'.resolveTarget (.sym driftSymSort8 false) 0 = pl.targetBase t.sort8Target := by
      simp [pl', driftPullPlacementTarget, DriftQuicksortTargets.symMap, LinkPlacement.resolveTarget]
    rw [hEq]; exact hSort8 dq sub
  have hRes := ruststd_drift_quicksort_u8_small_canon_fnSpecAt xs scLen stackNeed hStack
    hCode' hVen' (dq8_relocs_nonWeak_of_match hMatch) hSort8'
  have hSelf : pl'.atomAddr canonDriftQuicksortU8AtomId = pl.atomAddr atom.id := by
    simp [pl', driftPullPlacementTarget]
  simpa [hSelf] using hRes

/-- Placement-generic `AbiCallOk` wrapper for `stable::quicksort<u8>` on small slices (`len ≤ 32`). -/
public theorem ruststd_drift_quicksort_u8_small_abi_ok
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftQuicksortTargets)
    (xs : List (BitVec 8)) (scLen : Nat)
    (stackNeed : Nat := driftQuicksortSmallU8StackNeed)
    (hStack : driftQuicksortSmallU8StackNeed ≤ stackNeed := by omega)
    (hMatch : isDriftQuicksortU8Atom atom t = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hSort8 : ∀ (dq : Dfrac) (sub : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.sort8Target) (sort8StableU8Spec dq sub)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (driftQuicksortSmallU8Spec xs scLen stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_drift_quicksort_u8_small_fnSpecAt atom t xs scLen stackNeed hStack hMatch hCode hVen hSort8)

/-! ## 5. Part B — Full General Recursive Quicksort (`blk 7` Loop + Depth Induction) -/

/-- Induction on `limit` for the tail-recursive quicksort loop at `blk 7`. -/
private theorem dq8_blk7_loop_wp
    {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {d : Nat} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (hP1 : P.fns 1 = none) (hP2 : P.fns 2 = none) (hP3 : P.fns 3 = none) (hP4 : P.fns 4 = none)
    (medStack mcs driftStack maxLen scLen : Nat)
    (scPtr : BitVec 64)
    (hMed3 : ∀ (ptr : BitVec 64) (sub : List (BitVec 8)), sub.length ≤ maxLen →
      ext.calls 1 21 (V4CallSpec.ofCallSpecExact 21 4 1
        (median3RecU8Spec .full ptr sub 0 (4 * (sub.length / 8)) (7 * (sub.length / 8))
          (sub.length / 8) medStack)))
    (hSort8 : ∀ (dq : Dfrac) (sub : List (BitVec 8)),
      ext.calls 2 15 (V4CallSpec.ofCallSpecExact 15 3 0 (sort8StableU8Spec dq sub)))
    (hMemcpy : ∀ (dstBs srcBs : List (BitVec 8)),
      ext.calls 3 15 (V4CallSpec.ofCallSpecExact 15 3 0 (ipnsortMemcpySpec .full dstBs srcBs mcs)))
    (hDrift : ∀ (sub : List (BitVec 8)), sub.length ≤ maxLen →
      ext.calls 4 30 (V4CallSpec.ofCallSpecExact 30 6 0
        (driftSortU8Spec sub scLen true driftStack)))
    (hSelf : ∀ (sub : List (BitVec 8)) (anc' : AncPivot 8) (lim' : Nat)
        (ptr' ancPtr' cmp' : BitVec 64),
      lim' < d → sub.length ≤ maxLen → lim' < 2 ^ 32 →
      (ptsTo ptr' .full (u8ListBytes sub) ∗ ptsToUninit scPtr scLen ∗
       ancPivotU8Res anc' sub ancPtr') ⊢
        wpProgCallN arm64V4Arch .erased P ext cfg onExit d 0 35
          [.int .w64 ptr', .int .w64 (BitVec.ofNat 64 sub.length),
           .int .w64 scPtr, .int .w64 (BitVec.ofNat 64 scLen),
           .int .w64 (BitVec.ofNat 64 lim'), .int .w64 ancPtr', .int .w64 cmp']
          (fun rets => ⌜rets = []⌝ ∗ ∃ₛ ys : List (BitVec 8),
            ⌜StableSortedByKey BitVec.toNat sub ys⌝ ∗
            ptsTo ptr' .full (u8ListBytes ys) ∗ ptsToUninit scPtr scLen ∗
            ancPivotU8Res anc' sub ancPtr'))
    (hPostBupd : (|==> post []) ⊢ post [])
    (hMaxLen : maxLen < 2 ^ 30) (hScCap : max maxLen 48 ≤ scLen) (hScBound : scLen ≤ 2 ^ 63)
    (hAbNe0 : ab 0 + 12#64 ≠ 0#64) :
    ∀ (limit : Nat) (ptr ancPtr cmp oldSpill : BitVec 64) (oldPiv : BitVec 8)
      (xs : List (BitVec 8)) (anc : AncPivot 8) (F : SepProp),
      limit ≤ d → limit < 2 ^ 32 → 33 ≤ xs.length → xs.length ≤ maxLen →
      (∀ (ys : List (BitVec 8)) (spill' : BitVec 64) (piv' : BitVec 8),
        StableSortedByKey BitVec.toNat xs ys →
        (ptsTo ptr .full (u8ListBytes ys) ∗
         ptsToUninit scPtr scLen ∗
         ancPivotU8Res anc xs ancPtr ∗
         ptsToU64 (ab 0) .full spill' ∗
         ptsTo (ab 0 + 12#64) .full [piv'] ∗ F) ⊢ post []) →
      (ptsTo ptr .full (u8ListBytes xs) ∗
       ptsToUninit scPtr scLen ∗
       ancPivotU8Res anc xs ancPtr ∗
       ptsToU64 (ab 0) .full oldSpill ∗
       ptsTo (ab 0 + 12#64) .full [oldPiv] ∗ F) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
          driftQuicksortU8_l2 ab post tailPost onExit
          7 [.int .w64 scPtr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 scLen),
             .int .w64 (scPtr - 1#64), .int .w64 (BitVec.ofNat 64 limit),
             .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 ancPtr,
             .int .w64 cmp, .int .w64 (ab 0 + 16#64)] := by
  intro limit
  induction limit with
  | zero =>
    intro ptr ancPtr cmp oldSpill oldPiv xs anc F _ _ hLenLo hLenHi hPost
    -- `limit = 0` → `blk 48` calls `drift::sort(eager = true)` → `blk 78` (`ret []`)
    prog_steps
    refine dq8_driftSort_call hP4 (hDrift xs hLenHi) rfl (by omega) (by omega) hScBound
      fun ys hSort => ?_
    prog_steps
    exact hPost ys oldSpill oldPiv hSort
  | succ k ihLim =>
    intro ptr ancPtr cmp oldSpill oldPiv xs anc F hLimD hLim32 hLenLo hLenHi hPost
    -- `limit = k + 1 ≠ 0` → `blk 8`
    prog_steps
    have hNe0 : ¬ (BitVec.truncate 32 (BitVec.ofNat 64 (k + 1)) == 0#32) = true := by
      simp only [beq_iff_eq]; intro hEq
      have h1 := congrArg BitVec.toNat hEq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k + 1 < 2 ^ 64), Nat.mod_eq_of_lt hLim32] at h1; omega
    simp only [hNe0, Bool.false_eq_true, ↓reduceIte]
    -- Pivot selection: `blk 8 → blk 11`
    refine driftQuicksortU8_choose_pivot_wp hP1 medStack scPtr ptr (BitVec.ofNat 64 scLen)
      (scPtr - 1#64) (BitVec.ofNat 64 (k + 1)) ancPtr cmp (ab 0 + 16#64) xs
      (ptsToUninit scPtr scLen ∗ ancPivotU8Res anc xs ancPtr ∗
       ptsToU64 (ab 0) .full oldSpill ∗ ptsTo (ab 0 + 12#64) .full [oldPiv] ∗ F)
      (hMed3 ptr xs hLenHi) hLenLo (by omega) fun pivIdx hPivLt => ?_
    -- Split `scPtr` and materialize `[scPtr .. scPtr + xs.length)` at `blk 11`
    have hScSplit : ptsToUninit scPtr scLen ⊢
        ptsToUninit scPtr xs.length ∗ ptsToUninit (scPtr + BitVec.ofNat 64 xs.length) (scLen - xs.length) :=
      ptsToUninit_split_ent scPtr xs.length scLen (by omega) (by omega)
    refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono hScSplit Entails.rfl)) ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToUninit scPtr xs.length ∗
      (ptsTo ptr .full (u8ListBytes xs) ∗
       ptsToUninit (scPtr + BitVec.ofNat 64 xs.length) (scLen - xs.length) ∗
       ancPivotU8Res anc xs ancPtr ∗
       ptsToU64 (ab 0) .full oldSpill ∗ ptsTo (ab 0 + 12#64) .full [oldPiv] ∗ F)) ?_
    refine dq8_wpBlockTerm_elim_uninit (by decide) fun sc0 hSc0Len => ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo ptr .full (u8ListBytes xs) ∗ ptsTo scPtr .full (u8ListBytes sc0) ∗
      ptsToUninit (scPtr + BitVec.ofNat 64 xs.length) (scLen - xs.length) ∗
      ancPivotU8Res anc xs ancPtr ∗
      ptsToU64 (ab 0) .full oldSpill ∗ ptsTo (ab 0 + 12#64) .full [oldPiv] ∗ F) ?_
    -- Execute `blk 11`: load `pivVal = xs[pivIdx]`, store at `ab 0 + 12`, compute `limit' = k`, `pivIdx`
    let pivVal := xs[pivIdx]
    have hFocus := dq8_u8Array_focus ptr .full xs hPivLt (by omega)
    rw [hFocus]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (ptr + BitVec.ofNat 64 pivIdx) .full [pivVal] ∗
      ptsTo (ab 0 + 12#64) .full [oldPiv] ∗
      (ptsTo ptr .full (u8ListBytes (xs.take pivIdx)) ∗
       ptsTo (ptr + BitVec.ofNat 64 (pivIdx + 1)) .full (u8ListBytes (xs.drop (pivIdx + 1))) ∗
       ptsTo scPtr .full (u8ListBytes sc0) ∗
       ptsToUninit (scPtr + BitVec.ofNat 64 xs.length) (scLen - xs.length) ∗
       ancPivotU8Res anc xs ancPtr ∗ ptsToU64 (ab 0) .full oldSpill ∗ F)) ?_
    prog_steps
    change (ptsTo (ab 0 + 12#64) .full [pivVal] ∗ _) ⊢ _
    -- Rejoin `xs`
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo ptr .full (u8ListBytes (xs.take pivIdx)) ∗
       ptsTo (ptr + BitVec.ofNat 64 pivIdx) .full [pivVal] ∗
       ptsTo (ptr + BitVec.ofNat 64 (pivIdx + 1)) .full (u8ListBytes (xs.drop (pivIdx + 1)))) ∗
      ptsTo scPtr .full (u8ListBytes sc0) ∗
      ptsToUninit (scPtr + BitVec.ofNat 64 xs.length) (scLen - xs.length) ∗
      ancPivotU8Res anc xs ancPtr ∗
      ptsToU64 (ab 0) .full oldSpill ∗ ptsTo (ab 0 + 12#64) .full [pivVal] ∗ F) ?_
    rw [← hFocus, bv64_zext32_trunc32_sub1 hLim32, bv64_add_sub_self]
    -- Shared continuation for `blk 31` (equal-to-ancestor partition, given `∀ x ∈ xs, pivVal ≤ x`)
    have doEqAnc : ∀ (scCur : List (BitVec 8)), scCur.length = xs.length →
        (∀ x ∈ xs, pivVal.toNat ≤ x.toNat) →
        (ptsTo ptr .full (u8ListBytes xs) ∗
         ptsTo scPtr .full (u8ListBytes scCur) ∗
         ptsToUninit (scPtr + BitVec.ofNat 64 xs.length) (scLen - xs.length) ∗
         ancPivotU8Res anc xs ancPtr ∗
         ptsToU64 (ab 0) .full oldSpill ∗ ptsTo (ab 0 + 12#64) .full [pivVal] ∗ F) ⊢
          wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
            driftQuicksortU8_l2 ab post tailPost onExit
            31 [.int .w64 scPtr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 scLen),
                .int .w64 (BitVec.ofNat 64 k), .int .w64 (BitVec.ofNat 64 xs.length),
                .int .w64 cmp, .int .w64 (BitVec.ofNat 64 pivIdx), .int .w64 (ab 0 + 16#64)] := by
      intro scCur hScCurL hAllGe
      refine Entails.trans (by sep_perm : _ ⊢
        ptsTo ptr .full (u8ListBytes xs) ∗
        ptsTo scPtr .full (u8ListBytes scCur) ∗
        ptsToU64 (ab 0) .full oldSpill ∗
        (ptsToUninit (scPtr + BitVec.ofNat 64 xs.length) (scLen - xs.length) ∗
         ancPivotU8Res anc xs ancPtr ∗ ptsTo (ab 0 + 12#64) .full [pivVal] ∗ F)) ?_
      refine driftQuicksortU8_eq_anc_part_wp hP3 mcs hMemcpy scPtr ptr (BitVec.ofNat 64 k) cmp
        (ab 0 + 16#64) xs scCur scLen pivIdx oldSpill
        (ptsToUninit (scPtr + BitVec.ofNat 64 xs.length) (scLen - xs.length) ∗
         ancPivotU8Res anc xs ancPtr ∗ ptsTo (ab 0 + 12#64) .full [pivVal] ∗ F)
        hPivLt (by omega) (by omega) hScBound hScCurL ?_ ?_
      · -- `rightWs = []` → `blk 78` (`ret []`)
        dsimp only
        intro hRNil sc1 h1Len
        let leftWs := sortFilterLe BitVec.toNat pivVal.toNat xs
        have hSortAll : StableSortedByKey BitVec.toNat xs leftWs := by
          have hGt : List.filter (fun x => decide (pivVal.toNat < x.toNat)) xs = [] := hRNil
          have h := StableSortedByKey.of_partition_le (key := BitVec.toNat) (xs := xs) (rs := [])
            pivVal.toNat hAllGe (by rw [hGt]; exact stableSortedByKey_of_lt_two (by simp))
          simpa [leftWs, sortFilterLe] using h
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo scPtr .full (u8ListBytes sc1) ∗
           ptsToUninit (scPtr + BitVec.ofNat 64 xs.length) (scLen - xs.length)) ∗
          (ptsTo ptr .full (u8ListBytes leftWs) ∗ ancPivotU8Res anc xs ancPtr ∗
           ptsToU64 (ab 0) .full cmp ∗ ptsTo (ab 0 + 12#64) .full [pivVal] ∗ F)) ?_
        refine Entails.trans (sepConj_mono (dq8_reclaim_scratch scPtr sc1 xs.length scLen h1Len (by omega) hScBound) Entails.rfl) ?_
        refine Entails.trans (bupd_frame_r _ _) ?_
        refine Entails.trans (bupd_mono ?_) hPostBupd
        refine Entails.trans (by sep_perm : _ ⊢
          ptsTo ptr .full (u8ListBytes leftWs) ∗ ptsToUninit scPtr scLen ∗
          ancPivotU8Res anc xs ancPtr ∗ ptsToU64 (ab 0) .full cmp ∗
          ptsTo (ab 0 + 12#64) .full [pivVal] ∗ F) ?_
        exact hPost leftWs cmp pivVal hSortAll
      · -- `1 ≤ rightWs.length` → `blk 46`
        dsimp only
        intro hRightPos sc1 h1Len
        let leftWs := sortFilterLe BitVec.toNat pivVal.toNat xs
        let rightWs := sortFilterGt BitVec.toNat pivVal.toNat xs
        have hLR : leftWs.length + rightWs.length = xs.length :=
          sortFilterLe_gt_len (key := BitVec.toNat) pivVal.toNat xs
        -- Reclaim scratch right at `blk 46` (which starts with pure ops + `.load .w64`)
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo scPtr .full (u8ListBytes sc1) ∗
           ptsToUninit (scPtr + BitVec.ofNat 64 xs.length) (scLen - xs.length)) ∗
          (ptsTo ptr .full (u8ListBytes (leftWs ++ rightWs)) ∗
           ptsToU64 (ab 0) .full cmp ∗
           ancPivotU8Res anc xs ancPtr ∗ ptsTo (ab 0 + 12#64) .full [pivVal] ∗ F)) ?_
        refine Entails.trans (sepConj_mono (dq8_reclaim_scratch scPtr sc1 xs.length scLen h1Len (by omega) hScBound) Entails.rfl) ?_
        refine Entails.trans (bupd_frame_r _ _) ?_
        refine dq8_wpBlockTerm_elim_bupd (by decide) ?_
        -- Split `leftWs ++ rightWs`
        have hAppSp : ptsTo ptr .full (u8ListBytes (leftWs ++ rightWs)) =
            ptsTo ptr .full (u8ListBytes leftWs) ∗
            ptsTo (ptr + BitVec.ofNat 64 leftWs.length) .full (u8ListBytes rightWs) := by
          rw [u8ListBytes_append, AtomSep.ptsTo_append (by rw [u8ListBytes_length, u8ListBytes_length]; omega),
            u8ListBytes_length]
        rw [hAppSp]
        -- Step `blk 46`
        refine Entails.trans (by sep_perm : _ ⊢
          ptsToU64 (ab 0) .full cmp ∗
          (ptsTo (ptr + BitVec.ofNat 64 leftWs.length) .full (u8ListBytes rightWs) ∗
           ptsToUninit scPtr scLen ∗
           ptsTo ptr .full (u8ListBytes leftWs) ∗
           ancPivotU8Res anc xs ancPtr ∗ ptsTo (ab 0 + 12#64) .full [pivVal] ∗ F)) ?_
        prog_steps
        split
        · -- `33 ≤ rightWs.length` → `blk 6 → blk 7` with `limit = k`, `anc = none`
          rename_i hGe33
          have hRGe33 : 33 ≤ rightWs.length := by
            simp only [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat] at hGe33
            change 33 % 2 ^ 64 ≤ rightWs.length % 2 ^ 64 at hGe33
            omega
          prog_steps_block
          refine Entails.trans (by sep_perm : _ ⊢
            ptsTo (ptr + BitVec.ofNat 64 leftWs.length) .full (u8ListBytes rightWs) ∗
            ptsToUninit scPtr scLen ∗
            emp ∗
            ptsToU64 (ab 0) .full cmp ∗ ptsTo (ab 0 + 12#64) .full [pivVal] ∗
            (ptsTo ptr .full (u8ListBytes leftWs) ∗ ancPivotU8Res anc xs ancPtr ∗ F)) ?_
          refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
            (sepConj_mono (pure_intro rfl : emp ⊢ ancPivotU8Res none rightWs 0#64) Entails.rfl))) ?_
          refine ihLim (ptr + BitVec.ofNat 64 leftWs.length) 0#64 cmp cmp pivVal rightWs none
            (ptsTo ptr .full (u8ListBytes leftWs) ∗ ancPivotU8Res anc xs ancPtr ∗ F)
            (by omega) (by omega) hRGe33 (by omega) fun rs spill' piv' hSortR => ?_
          have hSortAll : StableSortedByKey BitVec.toNat xs (leftWs ++ rs) :=
            StableSortedByKey.of_partition_le pivVal.toNat hAllGe hSortR
          have hRejoin : ptsTo ptr .full (u8ListBytes (leftWs ++ rs)) =
              ptsTo ptr .full (u8ListBytes leftWs) ∗
              ptsTo (ptr + BitVec.ofNat 64 leftWs.length) .full (u8ListBytes rs) := by
            rw [u8ListBytes_append,
              AtomSep.ptsTo_append (by rw [u8ListBytes_length, u8ListBytes_length, hSortR.length_eq]; omega),
              u8ListBytes_length]
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsTo ptr .full (u8ListBytes leftWs) ∗
             ptsTo (ptr + BitVec.ofNat 64 leftWs.length) .full (u8ListBytes rs)) ∗
            ptsToUninit scPtr scLen ∗ ancPivotU8Res anc xs ancPtr ∗
            ptsToU64 (ab 0) .full spill' ∗ ptsTo (ab 0 + 12#64) .full [piv'] ∗ F) ?_
          rw [← hRejoin]
          exact hPost (leftWs ++ rs) spill' piv' hSortAll
        · -- `rightWs.length < 33` → `blk 47 → blk 1` (`small_wp`)
          rename_i hLt33
          have hRLt33 : rightWs.length ≤ 32 := by
            simp only [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat] at hLt33
            change ¬ 33 % 2 ^ 64 ≤ rightWs.length % 2 ^ 64 at hLt33
            omega
          prog_steps_block
          refine Entails.trans (by sep_perm : _ ⊢
            ptsTo (ptr + BitVec.ofNat 64 leftWs.length) .full (u8ListBytes rightWs) ∗
            ptsToUninit scPtr scLen ∗
            (ptsTo ptr .full (u8ListBytes leftWs) ∗ ancPivotU8Res anc xs ancPtr ∗
             ptsToU64 (ab 0) .full cmp ∗ ptsTo (ab 0 + 12#64) .full [pivVal] ∗ F)) ?_
          refine driftQuicksortU8_small_wp hP2 hSort8 hPostBupd
            (ptr + BitVec.ofNat 64 leftWs.length) scPtr rightWs scLen _ hRLt33
            (by intro _; omega) hScBound fun rs hSortR => ?_
          have hSortAll : StableSortedByKey BitVec.toNat xs (leftWs ++ rs) :=
            StableSortedByKey.of_partition_le pivVal.toNat hAllGe hSortR
          have hRejoin : ptsTo ptr .full (u8ListBytes (leftWs ++ rs)) =
              ptsTo ptr .full (u8ListBytes leftWs) ∗
              ptsTo (ptr + BitVec.ofNat 64 leftWs.length) .full (u8ListBytes rs) := by
            rw [u8ListBytes_append,
              AtomSep.ptsTo_append (by rw [u8ListBytes_length, u8ListBytes_length, hSortR.length_eq]; omega),
              u8ListBytes_length]
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsTo ptr .full (u8ListBytes leftWs) ∗
             ptsTo (ptr + BitVec.ofNat 64 leftWs.length) .full (u8ListBytes rs)) ∗
            ptsToUninit scPtr scLen ∗ ancPivotU8Res anc xs ancPtr ∗
            ptsToU64 (ab 0) .full cmp ∗ ptsTo (ab 0 + 12#64) .full [pivVal] ∗ F) ?_
          rw [← hRejoin]
          exact hPost (leftWs ++ rs) cmp pivVal hSortAll
    -- Shared continuation for `blk 13` (normal `< pivVal` vs `≥ pivVal` partition)
    have doNormal :
        (ptsTo ptr .full (u8ListBytes xs) ∗
         ptsTo scPtr .full (u8ListBytes sc0) ∗
         ptsToUninit (scPtr + BitVec.ofNat 64 xs.length) (scLen - xs.length) ∗
         ancPivotU8Res anc xs ancPtr ∗
         ptsToU64 (ab 0) .full oldSpill ∗ ptsTo (ab 0 + 12#64) .full [pivVal] ∗ F) ⊢
          wpBlockTerm (progArchN arm64V4Arch .erased P ext cfg onExit d) .erased ext cfg
            driftQuicksortU8_l2 ab post tailPost onExit
            13 [.int .w64 scPtr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 scLen),
                .int .w64 (scPtr - 1#64), .int .w64 (BitVec.ofNat 64 k),
                .int .w64 (BitVec.ofNat 64 xs.length), .int .w64 ancPtr,
                .int .w64 cmp, .int .w64 (BitVec.ofNat 64 pivIdx), .int .w64 (ab 0 + 16#64)] := by
      refine driftQuicksortU8_normal_part_wp hP3 mcs hMemcpy scPtr ptr (BitVec.ofNat 64 k)
        ancPtr cmp (ab 0 + 16#64) xs sc0 scLen pivIdx _ hPivLt (by omega) (by omega) hScBound hSc0Len
        fun sc1 h1Len => ?_
      let leftWs := sortFilterLt BitVec.toNat pivVal.toNat xs
      let rightWs := sortFilterGe BitVec.toNat pivVal.toNat xs
      have hLR : leftWs.length + rightWs.length = xs.length :=
        sortFilterLt_ge_len (key := BitVec.toNat) pivVal.toNat xs
      prog_steps
      split
      · -- `leftWs.length = 0` → `blk 31` (`doEqAnc`!)
        rename_i hL0
        have hLeftZero : leftWs.length = 0 := by
          simp only [beq_iff_eq] at hL0
          have h1 := congrArg BitVec.toNat hL0
          simp only [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by simpa [leftWs, pivVal] using show leftWs.length < 2 ^ 64 by omega)] at h1
          exact h1
        have ⟨hLNil, hREq, hAllGe⟩ := sortFilterLt_nil_imp_ge_eq hLeftZero
        have hEqXs : leftWs ++ rightWs = xs := by
          dsimp only [leftWs, rightWs]; rw [hLNil, hREq]; rfl
        rw [hEqXs]
        exact doEqAnc sc1 h1Len hAllGe
      · -- `leftWs.length ≠ 0` → `blk 28 → blk 29` (self-recursive call on `rightWs`, tail on `leftWs`)
        rename_i hLNe0
        have hNotLt : ¬ (BitVec.ofNat 64 xs.length).ult (BitVec.ofNat 64 leftWs.length) = true := by
          simp only [BitVec.ult_iff_lt, BitVec.lt_def, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        prog_steps
        refine (ite_eq_right_of_eq_false _ _ (eq_false (show ¬ _ from hNotLt))).symm ▸ ?_
        -- Reclaim scratch right at `blk 29` (reaches `.call 0 35`)
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo scPtr .full (u8ListBytes sc1) ∗
           ptsToUninit (scPtr + BitVec.ofNat 64 xs.length) (scLen - xs.length)) ∗
          (ptsTo ptr .full (u8ListBytes (leftWs ++ rightWs)) ∗
           ancPivotU8Res anc xs ancPtr ∗
           ptsToU64 (ab 0) .full oldSpill ∗ ptsTo (ab 0 + 12#64) .full [pivVal] ∗ F)) ?_
        refine Entails.trans (sepConj_mono (dq8_reclaim_scratch scPtr sc1 xs.length scLen h1Len (by omega) hScBound) Entails.rfl) ?_
        refine Entails.trans (bupd_frame_r _ _) ?_
        refine dq8_wpBlockTerm_elim_bupd (by decide) ?_
        -- Split `leftWs ++ rightWs`
        have hAppSp : ptsTo ptr .full (u8ListBytes (leftWs ++ rightWs)) =
            ptsTo ptr .full (u8ListBytes leftWs) ∗
            ptsTo (ptr + BitVec.ofNat 64 leftWs.length) .full (u8ListBytes rightWs) := by
          rw [u8ListBytes_append, AtomSep.ptsTo_append (by rw [u8ListBytes_length, u8ListBytes_length]; omega),
            u8ListBytes_length]
        rw [hAppSp]
        -- Build `ancPivotU8Res (some (ab 0 + 12, .full, pivVal)) rightWs (ab 0 + 12)`
        have hRightGe : ∀ x ∈ rightWs, pivVal.toNat ≤ x.toNat := by
          intro x hx; simp only [rightWs, sortFilterGe, List.mem_filter, decide_eq_true_eq] at hx
          exact hx.2
        -- Step `blk 29` up to `.call 0 35`
        prog_steps
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo (ptr + BitVec.ofNat 64 leftWs.length) .full (u8ListBytes rightWs) ∗
           ptsToUninit scPtr scLen ∗
           (emp ∗ ptsTo (ab 0 + 12#64) .full [pivVal])) ∗
          (ptsTo ptr .full (u8ListBytes leftWs) ∗ ancPivotU8Res anc xs ancPtr ∗
           ptsToU64 (ab 0) .full oldSpill ∗ F)) ?_
        refine Entails.trans (sepConj_mono (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (sepConj_mono
            (pure_intro ⟨rfl, hAbNe0, hRightGe⟩ :
              emp ⊢ ⌜ab 0 + 12#64 = ab 0 + 12#64 ∧ ab 0 + 12#64 ≠ 0#64 ∧ ∀ x ∈ rightWs, pivVal.toNat ≤ x.toNat⌝)
            Entails.rfl))) Entails.rfl) ?_
        refine dq8_self_call
          (by simp [envGetList]; refine ⟨rfl, rfl, ?_⟩; apply BitVec.eq_of_toNat_eq; simp; omega)
          (hSelf rightWs (some (ab 0 + 12#64, .full, pivVal)) k
            (ptr + BitVec.ofNat 64 leftWs.length) (ab 0 + 12#64) cmp
            (by omega) (by omega) (by omega)) fun rets => ?_
        refine Entails.trans (by sep_perm : _ ⊢
          ⌜rets = []⌝ ∗
          ((∃ₛ rs : List (BitVec 8), ⌜StableSortedByKey BitVec.toNat rightWs rs⌝ ∗
            ptsTo (ptr + BitVec.ofNat 64 leftWs.length) .full (u8ListBytes rs) ∗
            ptsToUninit scPtr scLen ∗
            ancPivotU8Res (some (ab 0 + 12#64, .full, pivVal)) rightWs (ab 0 + 12#64)) ∗
           (ptsTo ptr .full (u8ListBytes leftWs) ∗ ancPivotU8Res anc xs ancPtr ∗
            ptsToU64 (ab 0) .full oldSpill ∗ F))) ?_
        refine pure_sepConj_elim_left fun hRets => ?_
        subst hRets
        rw [sepExists_sepConj_left]
        refine sepExists_elim fun rs => ?_
        dsimp only [ancPivotU8Res]
        refine Entails.trans (by sep_perm : _ ⊢
          ⌜StableSortedByKey BitVec.toNat rightWs rs⌝ ∗
          (⌜ab 0 + 12#64 = ab 0 + 12#64 ∧ ab 0 + 12#64 ≠ 0#64 ∧ ∀ x ∈ rightWs, pivVal.toNat ≤ x.toNat⌝ ∗
           (ptsTo ptr .full (u8ListBytes leftWs) ∗
            ptsToUninit scPtr scLen ∗
            ancPivotU8Res anc xs ancPtr ∗
            ptsToU64 (ab 0) .full oldSpill ∗
            ptsTo (ab 0 + 12#64) .full [pivVal] ∗
            ptsTo (ptr + BitVec.ofNat 64 leftWs.length) .full (u8ListBytes rs) ∗ F))) ?_
        refine pure_sepConj_elim_left fun hSortR => ?_
        refine pure_sepConj_elim_left fun _ => ?_
        have hRsLen : rs.length = rightWs.length := hSortR.length_eq
        -- Finish `blk 29` after `.call 0 35`: branch on `33 ≤ leftWs.length`
        prog_steps
        split
        · -- `33 ≤ leftWs.length` → tail loop back to `blk 7` on `leftWs` with SAME `anc`!
          rename_i hGe33
          have hLGe33 : 33 ≤ leftWs.length := by
            simp only [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat] at hGe33
            change 33 % 2 ^ 64 ≤ leftWs.length % 2 ^ 64 at hGe33
            omega
          have hLeftSub : ∀ x ∈ leftWs, x ∈ xs := fun x hx =>
            (List.mem_filter.mp hx).1
          -- Extract `anc`'s pure bound on `xs` so we can pass `ancPivotU8Res anc leftWs ancPtr` and restore `xs`
          cases anc with
          | none =>
            refine ihLim ptr ancPtr cmp oldSpill pivVal leftWs none
              (ptsTo (ptr + BitVec.ofNat 64 leftWs.length) .full (u8ListBytes rs) ∗ F)
              (by omega) (by omega) hLGe33 (by omega) fun ls spill' piv' hSortL => ?_
            have hLsLen : ls.length = leftWs.length := hSortL.length_eq
            have hSortAll : StableSortedByKey BitVec.toNat xs (ls ++ rs) :=
              StableSortedByKey.of_partition_lt pivVal.toNat hSortL hSortR
            have hRejoin : ptsTo ptr .full (u8ListBytes (ls ++ rs)) =
                ptsTo ptr .full (u8ListBytes ls) ∗
                ptsTo (ptr + BitVec.ofNat 64 leftWs.length) .full (u8ListBytes rs) := by
              rw [u8ListBytes_append, AtomSep.ptsTo_append (by rw [u8ListBytes_length, u8ListBytes_length]; omega),
                u8ListBytes_length, hLsLen]
            refine Entails.trans (by sep_perm : _ ⊢
              (ptsTo ptr .full (u8ListBytes ls) ∗
               ptsTo (ptr + BitVec.ofNat 64 leftWs.length) .full (u8ListBytes rs)) ∗
              ptsToUninit scPtr scLen ∗ ancPivotU8Res none xs ancPtr ∗
              ptsToU64 (ab 0) .full spill' ∗ ptsTo (ab 0 + 12#64) .full [piv'] ∗ F) ?_
            rw [← hRejoin]
            exact hPost (ls ++ rs) spill' piv' hSortAll
          | some p =>
            rcases p with ⟨aAddr, aDq, aVal⟩
            dsimp only [ancPivotU8Res]
            refine Entails.trans (by sep_perm : _ ⊢
              ⌜ancPtr = aAddr ∧ aAddr ≠ 0#64 ∧ ∀ x ∈ xs, aVal.toNat ≤ x.toNat⌝ ∗
              (ptsTo ptr .full (u8ListBytes leftWs) ∗ ptsToUninit scPtr scLen ∗
               (emp ∗ ptsTo aAddr aDq [aVal]) ∗
               ptsToU64 (ab 0) .full oldSpill ∗ ptsTo (ab 0 + 12#64) .full [pivVal] ∗
               (ptsTo (ptr + BitVec.ofNat 64 leftWs.length) .full (u8ListBytes rs) ∗ F))) ?_
            refine pure_sepConj_elim_left fun ⟨hAx, hANe, hAAll⟩ => ?_
            refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
              (sepConj_mono (sepConj_mono
                (pure_intro ⟨hAx, hANe, fun x hx => hAAll x (hLeftSub x hx)⟩ :
                  emp ⊢ ⌜ancPtr = aAddr ∧ aAddr ≠ 0#64 ∧ ∀ x ∈ leftWs, aVal.toNat ≤ x.toNat⌝)
                Entails.rfl) Entails.rfl))) ?_
            refine ihLim ptr ancPtr cmp oldSpill pivVal leftWs (some (aAddr, aDq, aVal))
              (ptsTo (ptr + BitVec.ofNat 64 leftWs.length) .full (u8ListBytes rs) ∗ F)
              (by omega) (by omega) hLGe33 (by omega) fun ls spill' piv' hSortL => ?_
            have hLsLen : ls.length = leftWs.length := hSortL.length_eq
            have hSortAll : StableSortedByKey BitVec.toNat xs (ls ++ rs) :=
              StableSortedByKey.of_partition_lt pivVal.toNat hSortL hSortR
            have hRejoin : ptsTo ptr .full (u8ListBytes (ls ++ rs)) =
                ptsTo ptr .full (u8ListBytes ls) ∗
                ptsTo (ptr + BitVec.ofNat 64 leftWs.length) .full (u8ListBytes rs) := by
              rw [u8ListBytes_append, AtomSep.ptsTo_append (by rw [u8ListBytes_length, u8ListBytes_length]; omega),
                u8ListBytes_length, hLsLen]
            dsimp only [ancPivotU8Res]
            refine Entails.trans (by sep_perm : _ ⊢
              (ptsTo ptr .full (u8ListBytes ls) ∗
               ptsTo (ptr + BitVec.ofNat 64 leftWs.length) .full (u8ListBytes rs)) ∗
              ptsToUninit scPtr scLen ∗
              (emp ∗ ptsTo aAddr aDq [aVal]) ∗
              ptsToU64 (ab 0) .full spill' ∗ ptsTo (ab 0 + 12#64) .full [piv'] ∗ F) ?_
            rw [← hRejoin]
            refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
              (sepConj_mono (sepConj_mono
                (pure_intro ⟨hAx, hANe, hAAll⟩ :
                  emp ⊢ ⌜ancPtr = aAddr ∧ aAddr ≠ 0#64 ∧ ∀ x ∈ xs, aVal.toNat ≤ x.toNat⌝)
                Entails.rfl) Entails.rfl))) ?_
            exact hPost (ls ++ rs) spill' piv' hSortAll
        · -- `leftWs.length < 33` → `blk 30 → blk 1` (`small_wp`)
          rename_i hLt33
          have hLLt33 : leftWs.length ≤ 32 := by
            simp only [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat] at hLt33
            change ¬ 33 % 2 ^ 64 ≤ leftWs.length % 2 ^ 64 at hLt33
            omega
          prog_steps_block
          refine driftQuicksortU8_small_wp hP2 hSort8 hPostBupd
            ptr scPtr leftWs scLen _ hLLt33 (by intro _; omega) hScBound fun ls hSortL => ?_
          have hLsLen : ls.length = leftWs.length := hSortL.length_eq
          have hSortAll : StableSortedByKey BitVec.toNat xs (ls ++ rs) :=
            StableSortedByKey.of_partition_lt pivVal.toNat hSortL hSortR
          have hRejoin : ptsTo ptr .full (u8ListBytes (ls ++ rs)) =
              ptsTo ptr .full (u8ListBytes ls) ∗
              ptsTo (ptr + BitVec.ofNat 64 leftWs.length) .full (u8ListBytes rs) := by
            rw [u8ListBytes_append, AtomSep.ptsTo_append (by rw [u8ListBytes_length, u8ListBytes_length]; omega),
              u8ListBytes_length, hLsLen]
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsTo ptr .full (u8ListBytes ls) ∗
             ptsTo (ptr + BitVec.ofNat 64 leftWs.length) .full (u8ListBytes rs)) ∗
            ptsToUninit scPtr scLen ∗ ancPivotU8Res anc xs ancPtr ∗
            ptsToU64 (ab 0) .full oldSpill ∗ ptsTo (ab 0 + 12#64) .full [pivVal] ∗ F) ?_
          rw [← hRejoin]
          exact hPost (ls ++ rs) oldSpill pivVal hSortAll
    -- Back at `blk 11`'s branch on `ancPtr == 0#64`
    split
    · -- `ancPtr = 0#64` → `blk 13` (`doNormal`)
      exact doNormal
    · -- `ancPtr ≠ 0#64` → `blk 12`: load `*ancPtr` and compare with `pivVal`
      rename_i hAncNe0
      cases anc with
      | none =>
        dsimp only [ancPivotU8Res]
        refine Entails.trans (by sep_perm : _ ⊢ ⌜ancPtr = 0#64⌝ ∗ _) ?_
        refine pure_sepConj_elim_left fun hEq0 => ?_
        exfalso; apply hAncNe0; simp [hEq0]
      | some p =>
        rcases p with ⟨aAddr, aDq, aVal⟩
        dsimp only [ancPivotU8Res]
        refine Entails.trans (by sep_perm : _ ⊢
          ⌜ancPtr = aAddr ∧ aAddr ≠ 0#64 ∧ ∀ x ∈ xs, aVal.toNat ≤ x.toNat⌝ ∗
          (ptsTo aAddr aDq [aVal] ∗
           (ptsTo ptr .full (u8ListBytes xs) ∗ ptsTo scPtr .full (u8ListBytes sc0) ∗
            ptsToUninit (scPtr + BitVec.ofNat 64 xs.length) (scLen - xs.length) ∗
            ptsToU64 (ab 0) .full oldSpill ∗ ptsTo (ab 0 + 12#64) .full [pivVal] ∗ F))) ?_
        refine pure_sepConj_elim_left fun ⟨hAx, hANe, hAAll⟩ => ?_
        rcases hAx with rfl
        prog_steps
        -- Reconstruct `ancPivotU8Res (some (ancPtr, aDq, aVal)) xs ancPtr`
        refine Entails.trans (by sep_perm : _ ⊢
          ptsTo ptr .full (u8ListBytes xs) ∗ ptsTo scPtr .full (u8ListBytes sc0) ∗
          ptsToUninit (scPtr + BitVec.ofNat 64 xs.length) (scLen - xs.length) ∗
          (emp ∗ ptsTo ancPtr aDq [aVal]) ∗
          ptsToU64 (ab 0) .full oldSpill ∗ ptsTo (ab 0 + 12#64) .full [pivVal] ∗ F) ?_
        refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (sepConj_mono (sepConj_mono
            (pure_intro ⟨rfl, hANe, hAAll⟩ : emp ⊢ ⌜ancPtr = ancPtr ∧ ancPtr ≠ 0#64 ∧ ∀ x ∈ xs, aVal.toNat ≤ x.toNat⌝)
            Entails.rfl) Entails.rfl)))) ?_
        split
        · -- `pivVal ≤ aVal` → `∀ x ∈ xs, pivVal ≤ x` → `blk 31` (`doEqAnc`)
          rename_i hPivLeAnc
          have hPivLeA : pivVal.toNat ≤ aVal.toNat := by
            simp only [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_setWidth] at hPivLeAnc
            have := pivVal.isLt; have := aVal.isLt; omega
          exact doEqAnc sc0 hSc0Len fun x hx => Nat.le_trans hPivLeA (hAAll x hx)
        · -- `aVal < pivVal` → `blk 13` (`doNormal`)
          exact doNormal

/-- Canonical placement-generic `FnSpecAt` for full recursive `stable::quicksort<u8>`. -/
public theorem ruststd_drift_quicksort_u8_canon_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (xs : List (BitVec 8)) (scLen : Nat) (anc : AncPivot 8)
    (limit mcs stackNeed : Nat)
    (hStack : driftQuicksortU8StackNeed limit xs.length mcs ≤ stackNeed)
    (hCode : ctx ⊢ CodeAtomLoaded driftQuicksortU8CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded driftQuicksortU8CanonAtom pl)
    (hSelf : pl.resolveTarget (.sym driftSymQuicksort false) 0 = pl.atomAddr canonDriftQuicksortU8AtomId)
    (hRelocNonWeak : ∀ r ∈ driftQuicksortU8CanonAtom.relocs, pl.isUndefWeakTarget r.target = false)
    (hSort8 : ∀ (dq : Dfrac) (sub : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymSort8 false) 0)
        (sort8StableU8Spec dq sub))
    (hMed3 : ∀ (dq : Dfrac) (base : BitVec 64) (sub : List (BitVec 8)) (iA iB iC n : Nat),
      n ≤ xs.length / 8 →
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymMedian3 false) 0)
        (median3RecU8Spec dq base sub iA iB iC n (median3StackNeed n)))
    (hMemcpy : ∀ (dq : Dfrac) (dst src : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymMemcpy false) 0)
        (ipnsortMemcpySpec dq dst src mcs))
    (hDriftEager : ∀ (sub : List (BitVec 8)), sub.length ≤ xs.length →
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymSort false) 0)
        (driftSortU8Spec sub scLen true (driftSortEagerU8StackNeed mcs))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr canonDriftQuicksortU8AtomId)
      (driftQuicksortU8Spec xs scLen anc limit stackNeed) := by
  have hCalleeNonWeak : ∀ d ∈ driftQuicksortU8_hints.callees, pl.isUndefWeakTarget d.target = false := by
    intro d hm; rcases dq8_callees_in_relocs d hm with ⟨r, hrm, hreq⟩
    rw [← hreq]; exact hRelocNonWeak r hrm
  let maxLen := xs.length
  let medStack := median3StackNeed (maxLen / 8)
  let driftStack := driftSortEagerU8StackNeed mcs
  let baseStack := max driftStack medStack
  let P : MidProg := MidProg.add MidProg.empty 0 { fn := driftQuicksortU8_l2, cc := 35 }
  let ext : Arm64EnvCtx := {
    symAddr := dq8SymAddr pl 0
    calls := fun s cId sp =>
      (s = 1 ∧ cId = 21 ∧ ∃ (ptr : BitVec 64) (sub : List (BitVec 8)),
        sub.length ≤ maxLen ∧
        sp = V4CallSpec.ofCallSpecExact 21 4 1
          (median3RecU8Spec .full ptr sub 0 (4 * (sub.length / 8)) (7 * (sub.length / 8))
            (sub.length / 8) medStack)) ∨
      (s = 2 ∧ cId = 15 ∧ ∃ (dq : Dfrac) (sub : List (BitVec 8)),
        sp = V4CallSpec.ofCallSpecExact 15 3 0 (sort8StableU8Spec dq sub)) ∨
      (s = 3 ∧ cId = 15 ∧ ∃ (dstBs srcBs : List (BitVec 8)),
        sp = V4CallSpec.ofCallSpecExact 15 3 0 (ipnsortMemcpySpec .full dstBs srcBs mcs)) ∨
      (s = 4 ∧ cId = 30 ∧ ∃ (sub : List (BitVec 8)), sub.length ≤ maxLen ∧
        sp = V4CallSpec.ofCallSpecExact 30 6 0 (driftSortU8Spec sub scLen true driftStack))
    callsInd := fun _ _ _ => False
    callConvs := rustStdCallConvTable
  }
  let stackOf : Nat → SymId → Nat := fun d s =>
    if s = 0 then 112 * d + baseStack
    else if s = 1 then medStack
    else if s = 2 then sort8StableStackNeed
    else if s = 3 then mcs
    else if s = 4 then driftStack
    else 0
  have hMcsLeBase : mcs ≤ baseStack := by
    simp only [baseStack, driftStack, driftSortEagerU8StackNeed]; omega
  have hMedLeBase : medStack ≤ baseStack := Nat.le_max_right _ _
  have hDriftLeBase : driftStack ≤ baseStack := Nat.le_max_left _ _
  have hLinked : Arm64ProgLinkedDepth onExit ctx P ext stackOf .sysv := by
    refine arm64ProgLinkedDepth_single (sym := 0) (ccId := 35)
      (cc := aapcs64CallConv 7 0 0 0 false) (fn := driftQuicksortU8_l2) ?_ dq8_cc_lookups.1 ?_
    · intro d s cId c sig sp hCall hCc hSig
      rcases hCall with ⟨rfl, rfl, ptr, sub, hSubLe, rfl⟩ | ⟨rfl, rfl, dq, sub, rfl⟩ |
        ⟨rfl, rfl, dstBs, srcBs, rfl⟩ | ⟨rfl, rfl, sub, hSubLe, rfl⟩
      · -- `sym 1`: `median3_rec<u8>`
        have hCcEq : c = aapcs64CallConv 4 1 0 0 false := Option.some.inj (hCc.symm.trans dq8_cc_lookups.2.1)
        subst hCcEq
        have hSigEq : sig = CallSig.c 4 1 medStack .sysv := by
          have hSt : stackOf d 1 = medStack := rfl
          rw [hSt] at hSig; exact Option.some.inj (hSig.symm.trans rfl)
        subst hSigEq
        have hAddr : ext.symAddr 1 = pl.resolveTarget (.sym driftSymMedian3 false) 0 := by
          rcases dq8_callees_sym_target.1 with ⟨desc, hm, hs, ht, ha⟩
          simpa [ext, hs, ht, ha] using dq8SymAddr_callees_self pl hSelf desc hm
        rw [hAddr]
        have hNLe : sub.length / 8 ≤ maxLen / 8 := Nat.div_le_div_right hSubLe
        have hMedW : ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym driftSymMedian3 false) 0)
            (median3RecU8Spec .full ptr sub 0 (4 * (sub.length / 8)) (7 * (sub.length / 8))
              (sub.length / 8) medStack) :=
          Entails.trans (hMed3 .full ptr sub 0 (4 * (sub.length / 8)) (7 * (sub.length / 8))
            (sub.length / 8) hNLe)
            (fnSpecAt_conseq
              (fun args => by
                refine Entails.trans (by sep_perm : _ ⊢ _ ∗ emp) ?_
                exact sepConj_mono Entails.rfl (arm64V4Arch.logic.sepForallT_intro fun _ =>
                  sepImp_intro (by rw [emp_sepConj]; exact Entails.rfl)))
              (median3StackNeed_mono' hNLe) rfl rfl rfl)
        exact fnSpecAt_ofCallSpecExact (by rfl) (Nat.le_refl _) hMedW
      · -- `sym 2`: `sort8_stable<u8>`
        have hCcEq : c = aapcs64CallConv 3 0 0 0 false := Option.some.inj (hCc.symm.trans dq8_cc_lookups.2.2.1)
        subst hCcEq
        have hSigEq : sig = CallSig.c 3 0 sort8StableStackNeed .sysv := by
          have hSt : stackOf d 2 = sort8StableStackNeed := rfl
          rw [hSt] at hSig; exact Option.some.inj (hSig.symm.trans rfl)
        subst hSigEq
        have hAddr : ext.symAddr 2 = pl.resolveTarget (.sym driftSymSort8 false) 0 := by
          rcases dq8_callees_sym_target.2.1 with ⟨desc, hm, hs, ht, ha⟩
          simpa [ext, hs, ht, ha] using dq8SymAddr_callees_self pl hSelf desc hm
        rw [hAddr]
        exact fnSpecAt_ofCallSpecExact (by rfl) (Nat.le_refl _) (hSort8 dq sub)
      · -- `sym 3`: `memcpy`
        have hCcEq : c = aapcs64CallConv 3 0 0 0 false := Option.some.inj (hCc.symm.trans dq8_cc_lookups.2.2.1)
        subst hCcEq
        have hSigEq : sig = CallSig.c 3 0 mcs .sysv := by
          have hSt : stackOf d 3 = mcs := rfl
          rw [hSt] at hSig; exact Option.some.inj (hSig.symm.trans rfl)
        subst hSigEq
        have hAddr : ext.symAddr 3 = pl.resolveTarget (.sym driftSymMemcpy false) 0 := by
          rcases dq8_callees_sym_target.2.2.1 with ⟨desc, hm, hs, ht, ha⟩
          simpa [ext, hs, ht, ha] using dq8SymAddr_callees_self pl hSelf desc hm
        rw [hAddr]
        exact fnSpecAt_ofCallSpecExact (by rfl) (Nat.le_refl _) (hMemcpy .full dstBs srcBs)
      · -- `sym 4`: `drift::sort<u8>(eager = true)`
        have hCcEq : c = aapcs64CallConv 6 0 0 0 false := Option.some.inj (hCc.symm.trans dq8_cc_lookups.2.2.2)
        subst hCcEq
        have hSigEq : sig = CallSig.c 6 0 driftStack .sysv := by
          have hSt : stackOf d 4 = driftStack := rfl
          rw [hSt] at hSig; exact Option.some.inj (hSig.symm.trans rfl)
        subst hSigEq
        have hAddr : ext.symAddr 4 = pl.resolveTarget (.sym driftSymSort false) 0 := by
          rcases dq8_callees_sym_target.2.2.2 with ⟨desc, hm, hs, ht, ha⟩
          simpa [ext, hs, ht, ha] using dq8SymAddr_callees_self pl hSelf desc hm
        rw [hAddr]
        exact fnSpecAt_ofCallSpecExact (by rfl) (Nat.le_refl _) (hDriftEager sub hSubLe)
    · intro d envCtx hSym _ hCc hEnvCalls
      have hStStep : stackOf (d + 1) 0 = 112 + stackOf d 0 := by simp [stackOf]; omega
      have hAddr0 : ext.symAddr 0 = pl.atomAddr driftQuicksortU8CanonAtom.id := rfl
      rw [hStStep, hAddr0]
      refine dq8_l2_lowerSound (maxCalleeStack := stackOf d 0)
        (calleeStack := fun desc => stackOf d desc.sym) hCode hVen ?_ ?_ ?_ ?_
      · intro desc _
        simp only [stackOf]
        by_cases h0 : desc.sym = 0
        · simp [h0]
        · by_cases h1 : desc.sym = 1
          · simp [h1]; omega
          · by_cases h2 : desc.sym = 2
            · simp [h2, sort8StableStackNeed]
            · by_cases h3 : desc.sym = 3
              · simp [h3]; omega
              · by_cases h4 : desc.sym = 4
                · simp [h4]; omega
                · simp [h0, h1, h2, h3, h4]
      · intro desc calleeCc sig sp hMem hLookup hSig hC
        have hFlav : desc.flavor = .sysv := dq8_callees_all_sysv desc hMem
        rw [hFlav] at hSig
        have hFn := hEnvCalls desc.sym desc.ccId calleeCc sig sp hLookup hSig hC
        have hAddrEq : ext.symAddr desc.sym = pl.resolveTarget desc.target desc.addend :=
          dq8SymAddr_callees_self pl hSelf desc hMem
        rw [hAddrEq] at hFn
        exact ⟨hCalleeNonWeak desc hMem, hFn⟩
      · intro desc hMem; rw [hSym]
        exact dq8SymAddr_dataRefs pl 0 (by intro d hm; revert d hm; decide) desc hMem
      · intro desc hMem; rw [hSym]
        exact dq8SymAddr_syms pl 0 (by intro d hm; revert d hm; decide) desc hMem
  -- Depth-indexed self-recursive proof via induction on `d`
  have hRecAll : ∀ (d : Nat) (sub : List (BitVec 8)) (anc' : AncPivot 8) (lim' : Nat)
      (ptr scPtr x4 x5 cmp : BitVec 64),
      lim' ≤ d → lim' < 2 ^ 32 →
      sub.length ≤ maxLen → maxLen < 2 ^ 30 →
      max maxLen 48 ≤ scLen → scLen ≤ 2 ^ 63 →
      x4.truncate 32 = BitVec.ofNat 32 lim' →
      (ptsTo ptr .full (u8ListBytes sub) ∗ ptsToUninit scPtr scLen ∗ ancPivotU8Res anc' sub x5) ⊢
        wpProgCallN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o)
          (d + 1) 0 35
          [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 sub.length),
           .int .w64 scPtr, .int .w64 (BitVec.ofNat 64 scLen),
           .int .w64 x4, .int .w64 x5, .int .w64 cmp]
          (fun rets => ⌜rets = []⌝ ∗ ∃ₛ ys : List (BitVec 8),
            ⌜StableSortedByKey BitVec.toNat sub ys⌝ ∗
            ptsTo ptr .full (u8ListBytes ys) ∗ ptsToUninit scPtr scLen ∗
            ancPivotU8Res anc' sub x5) := by
    intro d
    induction d with
    | zero =>
      intro sub anc' lim' ptr scPtr x4 x5 cmp hLimD hLim32 hSubLe hMaxLt hScCap hScBound hX4
      refine wpProgCallN_enter_uninit (A := arm64V4Arch) (mf := { fn := driftQuicksortU8_l2, cc := 35 })
        (by simp [P]) rfl fun ab _ => ?_
      refine Entails.trans (sepConj_mono Entails.rfl (dq8_alloca16_split ab)) ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜ab 0 + 12#64 ≠ 0#64⌝ ∗
        (ptsToUninit (ab 0) 8 ∗
         (ptsToUninit (ab 0 + 12#64) 1 ∗
          (ptsToUninit (ab 0 + 8#64) 4 ∗ ptsToUninit (ab 0 + 13#64) 3 ∗
           ptsTo ptr .full (u8ListBytes sub) ∗ ptsToUninit scPtr scLen ∗ ancPivotU8Res anc' sub x5)))) ?_
      refine pure_sepConj_elim_left fun hAbNe0 => ?_
      refine uninitBupd_materialize arm64V4Arch.logic (ab 0) 8 _ _ fun bsSpill hSpLen => ?_
      change (ptsTo (ab 0) .full bsSpill ∗ _) ⊢ _
      rw [dq8_ptsTo_of_len8 (ab 0) bsSpill hSpLen]
      refine Entails.trans (by sep_perm : _ ⊢
        ptsToUninit (ab 0 + 12#64) 1 ∗
        (ptsToU64 (ab 0) .full (AsmCore.word64OfBytesLE bsSpill 0) ∗
         ptsToUninit (ab 0 + 8#64) 4 ∗ ptsToUninit (ab 0 + 13#64) 3 ∗
         ptsTo ptr .full (u8ListBytes sub) ∗ ptsToUninit scPtr scLen ∗ ancPivotU8Res anc' sub x5)) ?_
      refine uninitBupd_materialize arm64V4Arch.logic (ab 0 + 12#64) 1 _ _ fun bsPiv hPivLen => ?_
      rcases bsPiv with _ | ⟨oldPiv, _ | ⟨_, _⟩⟩
      · simp at hPivLen
      · refine entails_uninitBupd_intro arm64V4Arch.logic _ _ ?_
        change (ptsTo (ab 0 + 12#64) .full [oldPiv] ∗ _) ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 0 _
        prog_steps
        split
        · -- `33 ≤ sub.length` → `blk 5 → blk 6 → blk 7` with `limit = 0`!
          rename_i hGe33
          have hSubGe33 : 33 ≤ sub.length := by
            simp only [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat] at hGe33
            omega
          prog_steps_block
          prog_steps_block
          have hLim0 : lim' = 0 := by omega
          subst hLim0
          rw [hX4, show BitVec.zeroExtend 64 (BitVec.ofNat 32 0) = BitVec.ofNat 64 0 from rfl]
          refine Entails.trans (by sep_perm : _ ⊢
            ptsTo ptr .full (u8ListBytes sub) ∗ ptsToUninit scPtr scLen ∗
            ancPivotU8Res anc' sub x5 ∗
            ptsToU64 (ab 0) .full (AsmCore.word64OfBytesLE bsSpill 0) ∗
            ptsTo (ab 0 + 12#64) .full [oldPiv] ∗
            (ptsToUninit (ab 0 + 8#64) 4 ∗ ptsToUninit (ab 0 + 13#64) 3)) ?_
          refine dq8_blk7_loop_wp (d := 0) (by simp [P]) (by simp [P]) (by simp [P]) (by simp [P])
            medStack mcs driftStack maxLen scLen scPtr
            (fun p s hL => Or.inl ⟨rfl, rfl, p, s, hL, rfl⟩)
            (fun dq s => Or.inr (Or.inl ⟨rfl, rfl, dq, s, rfl⟩))
            (fun dst src => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, dst, src, rfl⟩)))
            (fun s hL => Or.inr (Or.inr (Or.inr ⟨rfl, rfl, s, hL, rfl⟩)))
            (fun _ _ _ _ _ _ hLt => by omega)
            (by change (|==> |==> _) ⊢ _; rw [bupd_trans]; exact Entails.rfl) hMaxLt hScCap hScBound hAbNe0
            0 ptr x5 cmp (AsmCore.word64OfBytesLE bsSpill 0) oldPiv sub anc' _
            (Nat.le_refl _) hLim32 hSubGe33 hSubLe fun ys spill' piv' hSort => ?_
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsToU64 (ab 0) .full spill' ∗ ptsToUninit (ab 0 + 8#64) 4 ∗
             ptsTo (ab 0 + 12#64) .full [piv'] ∗ ptsToUninit (ab 0 + 13#64) 3) ∗
            (ptsTo ptr .full (u8ListBytes ys) ∗ ptsToUninit scPtr scLen ∗ ancPivotU8Res anc' sub x5)) ?_
          refine Entails.trans (sepConj_mono (dq8_alloca16_reclaim ab spill' piv') Entails.rfl) ?_
          refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
          refine sepConj_mono Entails.rfl ?_
          refine Entails.trans (by sep_perm : _ ⊢ emp ∗ (ptsTo ptr .full (u8ListBytes ys) ∗ ptsToUninit scPtr scLen ∗ ancPivotU8Res anc' sub x5)) ?_
          refine sepConj_mono (pure_intro rfl) (Entails.trans ?_ (sepExists_intro _ ys))
          refine Entails.trans (by sep_perm : _ ⊢ emp ∗ (ptsTo ptr .full (u8ListBytes ys) ∗ ptsToUninit scPtr scLen ∗ ancPivotU8Res anc' sub x5)) ?_
          exact sepConj_mono (pure_intro hSort) Entails.rfl
        · -- `sub.length < 33` → `blk 1` (`small_wp`)
          rename_i hLt33
          have hSubLt33 : sub.length ≤ 32 := by
            simp only [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat] at hLt33
            rw [Nat.mod_eq_of_lt (by omega)] at hLt33; omega
          refine Entails.trans (by sep_perm : _ ⊢
            ptsTo ptr .full (u8ListBytes sub) ∗ ptsToUninit scPtr scLen ∗
            (ancPivotU8Res anc' sub x5 ∗
             ptsToU64 (ab 0) .full (AsmCore.word64OfBytesLE bsSpill 0) ∗
             ptsTo (ab 0 + 12#64) .full [oldPiv] ∗
             ptsToUninit (ab 0 + 8#64) 4 ∗ ptsToUninit (ab 0 + 13#64) 3)) ?_
          refine driftQuicksortU8_small_wp (d := 0) (by simp [P])
            (fun dq s => Or.inr (Or.inl ⟨rfl, rfl, dq, s, rfl⟩)) (by change (|==> |==> _) ⊢ _; rw [bupd_trans]; exact Entails.rfl)
            ptr scPtr sub scLen _ hSubLt33 (by intro _; omega) hScBound fun ys hSort => ?_
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsToU64 (ab 0) .full (AsmCore.word64OfBytesLE bsSpill 0) ∗
             ptsToUninit (ab 0 + 8#64) 4 ∗
             ptsTo (ab 0 + 12#64) .full [oldPiv] ∗ ptsToUninit (ab 0 + 13#64) 3) ∗
            (ptsTo ptr .full (u8ListBytes ys) ∗ ptsToUninit scPtr scLen ∗ ancPivotU8Res anc' sub x5)) ?_
          refine Entails.trans (sepConj_mono (dq8_alloca16_reclaim ab _ oldPiv) Entails.rfl) ?_
          refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
          refine sepConj_mono Entails.rfl ?_
          refine Entails.trans (by sep_perm : _ ⊢ emp ∗ (ptsTo ptr .full (u8ListBytes ys) ∗ ptsToUninit scPtr scLen ∗ ancPivotU8Res anc' sub x5)) ?_
          refine sepConj_mono (pure_intro rfl) (Entails.trans ?_ (sepExists_intro _ ys))
          refine Entails.trans (by sep_perm : _ ⊢ emp ∗ (ptsTo ptr .full (u8ListBytes ys) ∗ ptsToUninit scPtr scLen ∗ ancPivotU8Res anc' sub x5)) ?_
          exact sepConj_mono (pure_intro hSort) Entails.rfl
      · simp at hPivLen
    | succ d' ihD =>
      intro sub anc' lim' ptr scPtr x4 x5 cmp hLimD hLim32 hSubLe hMaxLt hScCap hScBound hX4
      refine wpProgCallN_enter_uninit (A := arm64V4Arch) (mf := { fn := driftQuicksortU8_l2, cc := 35 })
        (by simp [P]) rfl fun ab _ => ?_
      refine Entails.trans (sepConj_mono Entails.rfl (dq8_alloca16_split ab)) ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜ab 0 + 12#64 ≠ 0#64⌝ ∗
        (ptsToUninit (ab 0) 8 ∗
         (ptsToUninit (ab 0 + 12#64) 1 ∗
          (ptsToUninit (ab 0 + 8#64) 4 ∗ ptsToUninit (ab 0 + 13#64) 3 ∗
           ptsTo ptr .full (u8ListBytes sub) ∗ ptsToUninit scPtr scLen ∗ ancPivotU8Res anc' sub x5)))) ?_
      refine pure_sepConj_elim_left fun hAbNe0 => ?_
      refine uninitBupd_materialize arm64V4Arch.logic (ab 0) 8 _ _ fun bsSpill hSpLen => ?_
      change (ptsTo (ab 0) .full bsSpill ∗ _) ⊢ _
      rw [dq8_ptsTo_of_len8 (ab 0) bsSpill hSpLen]
      refine Entails.trans (by sep_perm : _ ⊢
        ptsToUninit (ab 0 + 12#64) 1 ∗
        (ptsToU64 (ab 0) .full (AsmCore.word64OfBytesLE bsSpill 0) ∗
         ptsToUninit (ab 0 + 8#64) 4 ∗ ptsToUninit (ab 0 + 13#64) 3 ∗
         ptsTo ptr .full (u8ListBytes sub) ∗ ptsToUninit scPtr scLen ∗ ancPivotU8Res anc' sub x5)) ?_
      refine uninitBupd_materialize arm64V4Arch.logic (ab 0 + 12#64) 1 _ _ fun bsPiv hPivLen => ?_
      rcases bsPiv with _ | ⟨oldPiv, _ | ⟨_, _⟩⟩
      · simp at hPivLen
      · refine entails_uninitBupd_intro arm64V4Arch.logic _ _ ?_
        change (ptsTo (ab 0 + 12#64) .full [oldPiv] ∗ _) ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 0 _
        prog_steps
        split
        · -- `33 ≤ sub.length` → `blk 5 → blk 6 → blk 7` with `limit = lim'`
          rename_i hGe33
          have hSubGe33 : 33 ≤ sub.length := by
            simp only [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat] at hGe33
            omega
          prog_steps_block
          prog_steps_block
          have hZextLim : BitVec.zeroExtend 64 (BitVec.truncate 32 x4) = BitVec.ofNat 64 lim' := by
            rw [hX4]; apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hLim32, Nat.mod_eq_of_lt (by omega : lim' < 2 ^ 64)]
          rw [hZextLim]
          refine Entails.trans (by sep_perm : _ ⊢
            ptsTo ptr .full (u8ListBytes sub) ∗ ptsToUninit scPtr scLen ∗
            ancPivotU8Res anc' sub x5 ∗
            ptsToU64 (ab 0) .full (AsmCore.word64OfBytesLE bsSpill 0) ∗
            ptsTo (ab 0 + 12#64) .full [oldPiv] ∗
            (ptsToUninit (ab 0 + 8#64) 4 ∗ ptsToUninit (ab 0 + 13#64) 3)) ?_
          refine dq8_blk7_loop_wp (d := d' + 1) (by simp [P]) (by simp [P]) (by simp [P]) (by simp [P])
            medStack mcs driftStack maxLen scLen scPtr
            (fun p s hL => Or.inl ⟨rfl, rfl, p, s, hL, rfl⟩)
            (fun dq s => Or.inr (Or.inl ⟨rfl, rfl, dq, s, rfl⟩))
            (fun dst src => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, dst, src, rfl⟩)))
            (fun s hL => Or.inr (Or.inr (Or.inr ⟨rfl, rfl, s, hL, rfl⟩)))
            (fun sub2 anc2 lim2 ptr2 ancPtr2 cmp2 hLim2Lt hSub2Le hLim2_32 =>
              ihD sub2 anc2 lim2 ptr2 scPtr (BitVec.ofNat 64 lim2) ancPtr2 cmp2
                (by omega) hLim2_32 hSub2Le hMaxLt hScCap hScBound
                (by apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt hLim2_32]))
            (by change (|==> |==> _) ⊢ _; rw [bupd_trans]; exact Entails.rfl) hMaxLt hScCap hScBound hAbNe0
            lim' ptr x5 cmp (AsmCore.word64OfBytesLE bsSpill 0) oldPiv sub anc' _
            hLimD hLim32 hSubGe33 hSubLe fun ys spill' piv' hSort => ?_
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsToU64 (ab 0) .full spill' ∗ ptsToUninit (ab 0 + 8#64) 4 ∗
             ptsTo (ab 0 + 12#64) .full [piv'] ∗ ptsToUninit (ab 0 + 13#64) 3) ∗
            (ptsTo ptr .full (u8ListBytes ys) ∗ ptsToUninit scPtr scLen ∗ ancPivotU8Res anc' sub x5)) ?_
          refine Entails.trans (sepConj_mono (dq8_alloca16_reclaim ab spill' piv') Entails.rfl) ?_
          refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
          refine sepConj_mono Entails.rfl ?_
          refine Entails.trans (by sep_perm : _ ⊢ emp ∗ (ptsTo ptr .full (u8ListBytes ys) ∗ ptsToUninit scPtr scLen ∗ ancPivotU8Res anc' sub x5)) ?_
          refine sepConj_mono (pure_intro rfl) (Entails.trans ?_ (sepExists_intro _ ys))
          refine Entails.trans (by sep_perm : _ ⊢ emp ∗ (ptsTo ptr .full (u8ListBytes ys) ∗ ptsToUninit scPtr scLen ∗ ancPivotU8Res anc' sub x5)) ?_
          exact sepConj_mono (pure_intro hSort) Entails.rfl
        · -- `sub.length < 33` → `blk 1` (`small_wp`)
          rename_i hLt33
          have hSubLt33 : sub.length ≤ 32 := by
            simp only [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat] at hLt33
            rw [Nat.mod_eq_of_lt (by omega)] at hLt33; omega
          refine Entails.trans (by sep_perm : _ ⊢
            ptsTo ptr .full (u8ListBytes sub) ∗ ptsToUninit scPtr scLen ∗
            (ancPivotU8Res anc' sub x5 ∗
             ptsToU64 (ab 0) .full (AsmCore.word64OfBytesLE bsSpill 0) ∗
             ptsTo (ab 0 + 12#64) .full [oldPiv] ∗
             ptsToUninit (ab 0 + 8#64) 4 ∗ ptsToUninit (ab 0 + 13#64) 3)) ?_
          refine driftQuicksortU8_small_wp (d := d' + 1) (by simp [P])
            (fun dq s => Or.inr (Or.inl ⟨rfl, rfl, dq, s, rfl⟩)) (by change (|==> |==> _) ⊢ _; rw [bupd_trans]; exact Entails.rfl)
            ptr scPtr sub scLen _ hSubLt33 (by intro _; omega) hScBound fun ys hSort => ?_
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsToU64 (ab 0) .full (AsmCore.word64OfBytesLE bsSpill 0) ∗
             ptsToUninit (ab 0 + 8#64) 4 ∗
             ptsTo (ab 0 + 12#64) .full [oldPiv] ∗ ptsToUninit (ab 0 + 13#64) 3) ∗
            (ptsTo ptr .full (u8ListBytes ys) ∗ ptsToUninit scPtr scLen ∗ ancPivotU8Res anc' sub x5)) ?_
          refine Entails.trans (sepConj_mono (dq8_alloca16_reclaim ab _ oldPiv) Entails.rfl) ?_
          refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
          refine sepConj_mono Entails.rfl ?_
          refine Entails.trans (by sep_perm : _ ⊢ emp ∗ (ptsTo ptr .full (u8ListBytes ys) ∗ ptsToUninit scPtr scLen ∗ ancPivotU8Res anc' sub x5)) ?_
          refine sepConj_mono (pure_intro rfl) (Entails.trans ?_ (sepExists_intro _ ys))
          refine Entails.trans (by sep_perm : _ ⊢ emp ∗ (ptsTo ptr .full (u8ListBytes ys) ∗ ptsToUninit scPtr scLen ∗ ancPivotU8Res anc' sub x5)) ?_
          exact sepConj_mono (pure_intro hSort) Entails.rfl
      · simp at hPivLen
  -- Instantiate at `d = limit` (`maxD = limit + 1`)
  let v4Spec := V4CallSpec.ofCallSpecExact 35 7 0 (driftQuicksortU8Spec xs scLen anc limit stackNeed)
  have hWp : ∀ args : List Val, v4Spec.pre args ⊢
      wpProgCallN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o)
        (limit + 1) 0 35 args (v4Spec.post args) := by
    intro args
    dsimp only [v4Spec, V4CallSpec.ofCallSpecExact, Bridges.mkV4GprSpec]
    refine Entails.trans (by rw [sepConj_emp]; exact Entails.rfl : _ ⊢ _ ∗ emp) ?_
    refine dq8_unpack_gpr7 fun ptr len scPtr scCap x4 x5 cmp hArgs => ?_
    subst hArgs
    rw [sepConj_emp]
    dsimp only [driftQuicksortU8Spec, CallSpec.fn7_void, CallSpec.fn7, CallSpec.a64, List.map]
    refine pure_sepConj_elim_left fun ⟨hLenEq, hScCapEq, hX4, hLim32, hMaxLt, hScCap, hScBound⟩ => ?_
    subst hLenEq hScCapEq
    refine Entails.trans (hRecAll limit xs anc limit ptr scPtr x4 x5 cmp
      (Nat.le_refl _) hLim32 (Nat.le_refl _) hMaxLt hScCap hScBound hX4) ?_
    refine wpProgCallN_mono_k (A := arm64V4Arch) _ _ _ _ _ _ (fun rets => ?_) _ _ _
    cases rets with
    | cons _ _ => exact pure_sepConj_elim_left (fun h => by cases h)
    | nil =>
      refine pure_sepConj_elim_left fun _ => ?_
      dsimp only [List.reverse, Bridges.matchGprList]
      exact Entails.rfl
  have hOk := abiCallOk_of_wpProgCallN_noTpidr hLinked (sym := 0) (ccId := 35)
    (cc := aapcs64CallConv 7 0 0 0 false)
    (sig := CallSig.c 7 0 (stackOf (limit + 1) 0) .sysv)
    (spec := v4Spec) (limit + 1) dq8_cc_lookups.1 rfl hWp
  have hAddr0 : ext.symAddr 0 = pl.atomAddr canonDriftQuicksortU8AtomId := rfl
  rw [hAddr0] at hOk
  have hStackEq : stackOf (limit + 1) 0 = driftQuicksortU8StackNeed limit xs.length mcs := by
    simp [stackOf, baseStack, driftStack, medStack, maxLen, driftQuicksortU8StackNeed]
  rw [hStackEq] at hOk
  exact fnSpecAt_of_abiCallOk_ofCallSpecExact (by rfl) hStack hOk

/-- Placement-generic `FnSpecAt` for any `atom` matching `isDriftQuicksortU8Atom`. -/
public theorem ruststd_drift_quicksort_u8_fnSpecAt
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftQuicksortTargets)
    (xs : List (BitVec 8)) (scLen : Nat) (anc : AncPivot 8)
    (limit mcs stackNeed : Nat)
    (hStack : driftQuicksortU8StackNeed limit xs.length mcs ≤ stackNeed)
    (hMatch : isDriftQuicksortU8Atom atom t = true)
    (hSelf : pl.targetBase t.quicksortTarget = pl.atomAddr atom.id)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hSort8 : ∀ (dq : Dfrac) (sub : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.sort8Target) (sort8StableU8Spec dq sub))
    (hMed3 : ∀ (dq : Dfrac) (base : BitVec 64) (sub : List (BitVec 8)) (iA iB iC n : Nat),
      n ≤ xs.length / 8 →
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.median3Target)
        (median3RecU8Spec dq base sub iA iB iC n (median3StackNeed n)))
    (hMemcpy : ∀ (dq : Dfrac) (dst src : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.memcpyTarget) (ipnsortMemcpySpec dq dst src mcs))
    (hDriftEager : ∀ (sub : List (BitVec 8)), sub.length ≤ xs.length →
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.driftSortTarget)
        (driftSortU8Spec sub scLen true (driftSortEagerU8StackNeed mcs))) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (driftQuicksortU8Spec xs scLen anc limit stackNeed) := by
  let pl' := driftPullPlacementTarget pl canonDriftQuicksortU8AtomId atom.id t.symMap
  have hCode' : ctx ⊢ CodeAtomLoaded driftQuicksortU8CanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_isDriftQuicksortU8Atom hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded driftQuicksortU8CanonAtom pl' :=
    Entails.trans hVen (atomVeneersLoaded_of_isDriftQuicksortU8Atom hMatch)
  have hSelf' : pl'.resolveTarget (.sym driftSymQuicksort false) 0 =
      pl'.atomAddr canonDriftQuicksortU8AtomId := by
    simp [pl', driftPullPlacementTarget, DriftQuicksortTargets.symMap, LinkPlacement.resolveTarget,
      driftSymQuicksort, driftSymSort8, driftSymMedian3, driftSymMemcpy, hSelf]
  have hSort8' : ∀ (dq : Dfrac) (sub : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym driftSymSort8 false) 0)
        (sort8StableU8Spec dq sub) := by
    intro dq sub
    have hEq : pl'.resolveTarget (.sym driftSymSort8 false) 0 = pl.targetBase t.sort8Target := by
      simp [pl', driftPullPlacementTarget, DriftQuicksortTargets.symMap, LinkPlacement.resolveTarget]
    rw [hEq]; exact hSort8 dq sub
  have hMed3' : ∀ (dq : Dfrac) (base : BitVec 64) (sub : List (BitVec 8)) (iA iB iC n : Nat),
      n ≤ xs.length / 8 →
      ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym driftSymMedian3 false) 0)
        (median3RecU8Spec dq base sub iA iB iC n (median3StackNeed n)) := by
    intro dq base sub iA iB iC n hn
    have hEq : pl'.resolveTarget (.sym driftSymMedian3 false) 0 = pl.targetBase t.median3Target := by
      simp [pl', driftPullPlacementTarget, DriftQuicksortTargets.symMap, LinkPlacement.resolveTarget,
        driftSymMedian3, driftSymSort8]
    rw [hEq]; exact hMed3 dq base sub iA iB iC n hn
  have hMemcpy' : ∀ (dq : Dfrac) (dst src : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym driftSymMemcpy false) 0)
        (ipnsortMemcpySpec dq dst src mcs) := by
    intro dq dst src
    have hEq : pl'.resolveTarget (.sym driftSymMemcpy false) 0 = pl.targetBase t.memcpyTarget := by
      simp [pl', driftPullPlacementTarget, DriftQuicksortTargets.symMap, LinkPlacement.resolveTarget,
        driftSymMemcpy, driftSymMedian3, driftSymSort8]
    rw [hEq]; exact hMemcpy dq dst src
  have hDrift' : ∀ (sub : List (BitVec 8)), sub.length ≤ xs.length →
      ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym driftSymSort false) 0)
        (driftSortU8Spec sub scLen true (driftSortEagerU8StackNeed mcs)) := by
    intro sub hSub
    have hEq : pl'.resolveTarget (.sym driftSymSort false) 0 = pl.targetBase t.driftSortTarget := by
      simp [pl', driftPullPlacementTarget, DriftQuicksortTargets.symMap, LinkPlacement.resolveTarget,
        driftSymSort, driftSymQuicksort, driftSymMemcpy, driftSymMedian3, driftSymSort8]
    rw [hEq]; exact hDriftEager sub hSub
  have hRes := ruststd_drift_quicksort_u8_canon_fnSpecAt xs scLen anc limit mcs stackNeed hStack
    hCode' hVen' hSelf' (dq8_relocs_nonWeak_of_match hMatch) hSort8' hMed3' hMemcpy' hDrift'
  have hAtomEq : pl'.atomAddr canonDriftQuicksortU8AtomId = pl.atomAddr atom.id := by
    simp [pl', driftPullPlacementTarget]
  simpa [hAtomEq] using hRes

/-- Placement-generic `AbiCallOk` wrapper for full recursive `stable::quicksort<u8>`. -/
public theorem ruststd_drift_quicksort_u8_abi_ok
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (t : DriftQuicksortTargets)
    (xs : List (BitVec 8)) (scLen : Nat) (anc : AncPivot 8)
    (limit mcs stackNeed : Nat)
    (hStack : driftQuicksortU8StackNeed limit xs.length mcs ≤ stackNeed)
    (hMatch : isDriftQuicksortU8Atom atom t = true)
    (hSelf : pl.targetBase t.quicksortTarget = pl.atomAddr atom.id)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hSort8 : ∀ (dq : Dfrac) (sub : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.sort8Target) (sort8StableU8Spec dq sub))
    (hMed3 : ∀ (dq : Dfrac) (base : BitVec 64) (sub : List (BitVec 8)) (iA iB iC n : Nat),
      n ≤ xs.length / 8 →
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.median3Target)
        (median3RecU8Spec dq base sub iA iB iC n (median3StackNeed n)))
    (hMemcpy : ∀ (dq : Dfrac) (dst src : List (BitVec 8)),
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.memcpyTarget) (ipnsortMemcpySpec dq dst src mcs))
    (hDriftEager : ∀ (sub : List (BitVec 8)), sub.length ≤ xs.length →
      ctx ⊢ FnSpecAt onExit (pl.targetBase t.driftSortTarget)
        (driftSortU8Spec sub scLen true (driftSortEagerU8StackNeed mcs))) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (driftQuicksortU8Spec xs scLen anc limit stackNeed).toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt
    (ruststd_drift_quicksort_u8_fnSpecAt atom t xs scLen anc limit mcs stackNeed hStack hMatch
      hSelf hCode hVen hSort8 hMed3 hMemcpy hDriftEager)

end VerifiedLibraries.RustStd.Sort
