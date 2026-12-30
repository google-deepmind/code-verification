/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics

/-!
# ProofLib V5 Overlapping & Mixed Uninitialized Load Regression Tests

Tests `uninitBupd`-wrapped `wpOp ... (.load ...)` rules, `ElimBupd`/`ElimUninit` propagation
across `.pure`/`.undef`/`.load`, `prog_materialize` before loads, `prog_load_uninit` prefix loads,
and `prog_load` / `prog_load_mixed` on mixed `ptsTo + ptsToUninit` and `ptsToUninit + ptsTo`
ranges (including consecutive overlapping `.w128`, `.w64`, and `.w32` loads over uninitialized
stack payload tails).
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Testing.V5.OverlappingUninitLoadTests

open AsmCore.Process (ProcessOutcome)
open AtomSep AtomSep.IPM
open ProofLib.V4 ProofLib.Arm64.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V5

private abbrev OnExit := ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop

private def testEnv : Arm64EnvCtx :=
  Arm64EnvCtx.empty (fun s => 0x2000#64 + BitVec.ofNat 64 (s * 0x40))
    (arm64CallConvTableOf
      [(0, aapcs64CallConv 1 1 0 0 false)])

/-! ## 1. Consecutive Overlapping `.w128` Loads Over a 25-Byte Uninitialized Stack Tail -/

/-- Two consecutive overlapping `.w128` loads over `[ab 0 + 32, ab 0 + 57)`:
    1. `Op.load .w128 (ab 0 + 32)` reads `[32..48)` from `ptsToUninit (ab 0 + 32) 25`,
       leaving `[32..48)` initialized and `[48..57)` uninitialized (9 bytes).
    2. `Op.load .w128 (ab 0 + 41)` reads `[41..57)` spanning 7 initialized bytes `[41..48)`
       plus 9 uninitialized bytes `[48..57)`. -/
private def opsOverlap128 : List Op :=
  [ .pure (.allocaAddr 0 32) [],
    .load .w128 0,
    .pure (.allocaAddr 0 41) [],
    .load .w128 0 ]

/-- Test 1a: Automatic `prog_steps` discharges consecutive overlapping `.w128` loads over
    `[ab 0 + 32, ab 0 + 57)` via `prog_load_uninit` (prefix) + `prog_load_mixed` (exact tail),
    producing a single merged `ptsTo (ab 0 + 32#64) .full (bs16 ++ bs9)`. -/
theorem test_overlap_w128_25B_auto
    (ab : AllocaId → BitVec 64)
    (onExit : OnExit)
    (k : List Val → SepProp)
    (hPost : ∀ (bs16 : List (BitVec 8)) (bs9 : List (BitVec 8)),
      bs16.length = 16 → bs9.length = 9 →
      (ptsTo (ab 0 + 32#64) .full (bs16 ++ bs9) ⊢
        k (Val.decodeLE .w128 (bs16.drop 9 ++ bs9) ::
          Val.int .w64 (ab 0 + 41#64) ::
          Val.decodeLE .w128 bs16 ::
          Val.int .w64 (ab 0 + 32#64) :: []))) :
    ptsToUninit (ab 0 + 32#64) 25 ⊢
      wpOps arm64V4Arch .erased testEnv { tlsBase := 0#64 } ab onExit opsOverlap128 [] k := by
  dsimp only [opsOverlap128]
  prog_steps
  rename_i bs16 hLen16 bs9 hLen9
  exact Entails.trans (by sep_perm) (hPost bs16 bs9 hLen16 hLen9)

/-- Test 1b: Explicit `prog_materialize` right before the second overlapping `.w128` load
    (exercising `ElimUninit` on `wpOps ... (.load ...)` directly). -/
theorem test_overlap_w128_25B_manual_materialize
    (ab : AllocaId → BitVec 64)
    (onExit : OnExit)
    (k : List Val → SepProp)
    (hPost : ∀ (bs16 : List (BitVec 8)) (bs9 : List (BitVec 8)),
      bs16.length = 16 → bs9.length = 9 →
      (ptsTo (ab 0 + 32#64) .full (bs16 ++ bs9) ⊢
        k (Val.decodeLE .w128 (bs16.drop 9 ++ bs9) ::
          Val.int .w64 (ab 0 + 41#64) ::
          Val.decodeLE .w128 bs16 ::
          Val.int .w64 (ab 0 + 32#64) :: []))) :
    ptsToUninit (ab 0 + 32#64) 25 ⊢
      wpOps arm64V4Arch .erased testEnv { tlsBase := 0#64 } ab onExit opsOverlap128 [] k := by
  dsimp only [opsOverlap128]
  prog_pure
  prog_load_uninit
  rename_i bs16 hLen16
  prog_pure
  -- Now at `Op.load .w128 (ab 0 + 41)` with `ptsTo (ab 0 + 32) .full bs16 ∗ ptsToUninit (ab 0 + 32 + 16) 9`.
  -- Materialize the 9-byte uninitialized tail right before the `.load` via `prog_materialize`.
  prog_materialize (ab 0 + 32#64 + BitVec.ofNat 64 16)
  intro bs9 hLen9
  have hJoin1 : (ptsTo (ab 0 + 32#64 + BitVec.ofNat 64 16) .full bs9 ∗ ptsTo (ab 0 + 32#64) .full bs16) ⊢
      (ptsTo (ab 0 + 32#64) .full (bs16.take 9) ∗ ptsTo (ab 0 + 41#64) .full (bs16.drop 9 ++ bs9)) := by
    have hCat : (ptsTo (ab 0 + 32#64) .full bs16 ∗ ptsTo (ab 0 + 32#64 + BitVec.ofNat 64 16) .full bs9) ⊢
        ptsTo (ab 0 + 32#64) .full (bs16 ++ bs9) := by
      have hA : ab 0 + 32#64 + BitVec.ofNat 64 bs16.length = ab 0 + 32#64 + BitVec.ofNat 64 16 := by
        rw [hLen16]
      rw [← hA]
      exact Entails.of_eq (ptsTo_append (addr := ab 0 + 32#64) (dq := .full) (bs1 := bs16) (bs2 := bs9) (by omega)).symm
    have hSplit : ptsTo (ab 0 + 32#64) .full (bs16 ++ bs9) ⊢
        (ptsTo (ab 0 + 32#64) .full (bs16.take 9) ∗ ptsTo (ab 0 + 41#64) .full (bs16.drop 9 ++ bs9)) := by
      have hEq : bs16.take 9 ++ (bs16.drop 9 ++ bs9) = bs16 ++ bs9 := by
        rw [← List.append_assoc, List.take_append_drop]
      have hT : (bs16.take 9).length = 9 := by simp [hLen16]
      have hA : ab 0 + 32#64 + BitVec.ofNat 64 (bs16.take 9).length = ab 0 + 41#64 := by
        rw [hT]; bv_omega
      rw [← hEq, ← hA]
      exact Entails.of_eq (ptsTo_append (addr := ab 0 + 32#64) (dq := .full)
        (bs1 := bs16.take 9) (bs2 := bs16.drop 9 ++ bs9) (by simp [hLen16, hLen9]))
    exact Entails.trans (by sep_perm) (Entails.trans hCat hSplit)
  refine Entails.trans (by sep_perm :
    (ptsTo (ab 0 + 32#64 + BitVec.ofNat 64 16) .full bs9 ∗ ptsTo (ab 0 + 32#64) .full bs16 ∗ emp) ⊢
    ((ptsTo (ab 0 + 32#64 + BitVec.ofNat 64 16) .full bs9 ∗ ptsTo (ab 0 + 32#64) .full bs16) ∗ emp)) ?_
  refine Entails.trans (sepConj_mono_left _ hJoin1) ?_
  have hSliceLen : (bs16.drop 9 ++ bs9).length = 16 := by simp [hLen16, hLen9]
  prog_load
  have hT : (bs16.take 9).length = 9 := by simp [hLen16]
  have hA : ab 0 + 32#64 + BitVec.ofNat 64 (bs16.take 9).length = ab 0 + 41#64 := by
    rw [hT]; bv_omega
  have hEq : bs16.take 9 ++ (bs16.drop 9 ++ bs9) = bs16 ++ bs9 := by
    rw [← List.append_assoc, List.take_append_drop]
  have hBack : (ptsTo (ab 0 + 32#64) .full (bs16.take 9) ∗
      ptsTo (ab 0 + 41#64) .full (bs16.drop 9 ++ bs9)) ⊢
      ptsTo (ab 0 + 32#64) .full (bs16 ++ bs9) := by
    rw [← hA, ← hEq]
    exact Entails.of_eq (ptsTo_append (addr := ab 0 + 32#64) (dq := .full)
      (bs1 := bs16.take 9) (bs2 := bs16.drop 9 ++ bs9) (by simp [hLen16, hLen9])).symm
  exact Entails.trans (by sep_perm) (Entails.trans hBack (hPost bs16 bs9 hLen16 hLen9))

/-- Test 1c: End-to-end `MidProg` function with a 64-byte stack alloca (`allocas := [{ size := 64, align := 16 }]`)
    copying the 25-byte uninitialized stack payload tail `[ab 0 + 32, ab 0 + 57)` into
    `[dst, dst + 25)` via two consecutive overlapping `.w128` loads and stores, then reclaiming
    the full 64-byte stack alloca. -/
private def fnCopyUninitTail25 : V4Fn where
  cc := 0
  allocas := [{ size := 64, align := 16 }]
  entry := 0
  blocks :=
    [ { params := [.int .w64]                              -- [dst]
        ops :=
          [ .pure (.allocaAddr 0 32) [],                   -- [ab0+32, dst]
            .load .w128 0,                                 -- [v0, ab0+32, dst]
            .pure (.allocaAddr 0 41) [],                   -- [ab0+41, v0, ab0+32, dst]
            .load .w128 0,                                 -- [v1, ab0+41, v0, ab0+32, dst]
            .store .w128 4 2,                              -- store v0 to dst
            .pure (.const .w64 9#64) [],                   -- [9, v1, ab0+41, v0, ab0+32, dst]
            .pure (.bin .add .w64) [5, 0],                 -- [dst+9, 9, v1, ab0+41, v0, ab0+32, dst]
            .store .w128 0 2 ]                             -- store v1 to dst+9
        term := .ret [6] } ]

private def progCopyUninitTail25 : MidProg where
  fns := fun s => if s == 0 then some { fn := fnCopyUninitTail25, cc := 0 } else none

theorem test_midprog_copy_uninit_tail25
    (dst : BitVec 64)
    (onExit : OnExit)
    (k : List Val → SepProp) :
    (ptsToUninit dst 25 ∗ (∀ₛ bs : List (BitVec 8), ⌜bs.length = 25⌝ -∗ ptsTo dst .full bs -∗ k [.int .w64 dst])) ⊢
      wpProgCall arm64V4Arch .erased progCopyUninitTail25 testEnv { tlsBase := 0#64 } onExit
        0 0 [.int .w64 dst] k := by
  refine wpProgCall_enter (A := arm64V4Arch)
    (mf := { fn := fnCopyUninitTail25, cc := 0 }) rfl rfl fun ab _ => ?_
  dsimp only [midAllocaRes, midAllocaResAux, fnCopyUninitTail25]
  change ((ptsToUninit dst 25 ∗ (∀ₛ bs : List (BitVec 8), ⌜bs.length = 25⌝ -∗ ptsTo dst .full bs -∗ k [.int .w64 dst])) ∗
      (⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 64 ∗ emp)) ⊢ _
  -- Split the 64-byte alloca into `[0..32)`, `[32..57)` (25B tail), `[57..64)`.
  have hSplitAlloca : ptsToUninit (ab 0) 64 ⊢
      (ptsToUninit (ab 0) 32 ∗ ptsToUninit (ab 0 + 32#64) 25 ∗ ptsToUninit (ab 0 + 57#64) 7) := by
    have h1 : ptsToUninit (ab 0) 64 ⊢ (ptsToUninit (ab 0) 32 ∗ ptsToUninit (ab 0 + 32#64) 32) :=
      Entails.of_eq (ptsToUninit_split (ab 0) 32 32 (by omega))
    have h2 : ptsToUninit (ab 0 + 32#64) 32 ⊢
        (ptsToUninit (ab 0 + 32#64) 25 ∗ ptsToUninit (ab 0 + 57#64) 7) := by
      have hA : ab 0 + 32#64 + BitVec.ofNat 64 25 = ab 0 + 57#64 := by bv_omega
      rw [← hA]
      exact Entails.of_eq (ptsToUninit_split (ab 0 + 32#64) 25 7 (by omega))
    exact Entails.trans h1 (sepConj_mono_right _ h2)
  -- Split `ptsToUninit dst 25` into `[0..16)` and `[16..25)`.
  have hSplitDst : ptsToUninit dst 25 ⊢ (ptsToUninit dst 16 ∗ ptsToUninit (dst + 16#64) 9) :=
    Entails.of_eq (ptsToUninit_split dst 16 9 (by omega))
  refine Entails.trans (sepConj_mono (sepConj_mono_left _ hSplitDst)
    (sepConj_mono_right _ (sepConj_mono_left _ hSplitAlloca))) ?_
  prog_steps
  -- After both overlapping loads + first 16B store, `ab 0 + 32` is already a single merged
  -- `ptsTo (ab 0 + 32#64) .full (bs16 ++ bs9)`. Prepare `[dst+9..dst+25)` for the second 16B store.
  rename_i bs16 hLen16 bs9 hLen9
  have hEnc16 : Val.encodeLE .w128 (Val.decodeLE .w128 bs16) = bs16 :=
    Val.encodeLE_decodeLE .w128 hLen16
  rw [hEnc16]
  have hDstPrep : (ptsTo dst .full bs16 ∗ ptsToUninit (dst + 16#64) 9) ⊢
      |==> (ptsTo dst .full (bs16.take 9) ∗ ptsToUninit (dst + 9#64) 16) := by
    have hT : (bs16.take 9).length = 9 := by simp [hLen16]
    have hD : (bs16.drop 9).length = 7 := by simp [hLen16]
    have hA9 : dst + BitVec.ofNat 64 (bs16.take 9).length = dst + 9#64 := by rw [hT]
    have hS : ptsTo dst .full bs16 ⊢
        (ptsTo dst .full (bs16.take 9) ∗ ptsTo (dst + 9#64) .full (bs16.drop 9)) := by
      have hTakeDrop : bs16.take 9 ++ bs16.drop 9 = bs16 := List.take_append_drop 9 bs16
      rw [← hA9]
      exact Entails.trans (Entails.of_eq (congrArg (ptsTo dst .full) hTakeDrop.symm))
        (Entails.of_eq (ptsTo_append (addr := dst) (dq := .full) (bs1 := bs16.take 9) (bs2 := bs16.drop 9) (by omega)))
    have hU7 : ptsTo (dst + 9#64) .full (bs16.drop 9) ⊢ |==> ptsToUninit (dst + 9#64) 7 := by
      rw [← hD]; exact AtomSep.ptsTo_uninit_of_full (dst + 9#64) (bs16.drop 9)
    have hM16 : (ptsToUninit (dst + 9#64) 7 ∗ ptsToUninit (dst + 16#64) 9) ⊢
        ptsToUninit (dst + 9#64) 16 := by
      have hA16 : dst + 9#64 + BitVec.ofNat 64 7 = dst + 16#64 := by bv_omega
      rw [← hA16]
      exact Entails.of_eq (ptsToUninit_split (dst + 9#64) 7 9 (by omega)).symm
    refine Entails.trans (sepConj_mono_left _ hS) ?_
    refine Entails.trans (by sep_perm :
      ((ptsTo dst .full (bs16.take 9) ∗ ptsTo (dst + 9#64) .full (bs16.drop 9)) ∗ ptsToUninit (dst + 16#64) 9) ⊢
      (ptsTo dst .full (bs16.take 9) ∗ (ptsTo (dst + 9#64) .full (bs16.drop 9) ∗ ptsToUninit (dst + 16#64) 9))) ?_
    refine Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ hU7)
      (Entails.trans (bupd_frame_r _ _) (bupd_mono hM16)))) ?_
    exact bupd_frame_l _ _
  refine Entails.trans (by sep_perm :
    _ ⊢ ((ptsTo dst .full bs16 ∗ ptsToUninit (dst + 16#64) 9) ∗
      ((∀ₛ bs : List (BitVec 8), ⌜bs.length = 25⌝ -∗ ptsTo dst .full bs -∗ k [.int .w64 dst]) ∗
        ⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32 ∗
        ptsTo (ab 0 + 32#64) .full (bs16 ++ bs9) ∗ ptsToUninit (ab 0 + 57#64) 7 ∗ emp))) ?_
  refine Entails.trans (sepConj_mono_left _ hDstPrep) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  refine Entails.trans (bupd_mono ?_)
    (instElimBupdWpOpsStore (progArch arm64V4Arch .erased progCopyUninitTail25 testEnv { tlsBase := 0#64 } onExit)
      testEnv { tlsBase := 0#64 } ab onExit .w128 0 2 [] _ _).elim_bupd
  prog_steps
  -- Reclaim the 64-byte alloca and reassemble `[dst, dst + 25)` into `ptsTo dst .full (bs16 ++ bs9)`.
  have hEnc2 : Val.encodeLE .w128 (Val.decodeLE .w128 (bs16.drop 9 ++ bs9)) = bs16.drop 9 ++ bs9 :=
    Val.encodeLE_decodeLE .w128 (by simp [hLen16, hLen9])
  rw [hEnc2]
  have hDstDone : (ptsTo dst .full (bs16.take 9) ∗ ptsTo (dst + 9#64) .full (bs16.drop 9 ++ bs9)) ⊢
      ptsTo dst .full (bs16 ++ bs9) := by
    have hT : (bs16.take 9).length = 9 := by simp [hLen16]
    have hA : dst + BitVec.ofNat 64 (bs16.take 9).length = dst + 9#64 := by rw [hT]
    have hEq : bs16.take 9 ++ (bs16.drop 9 ++ bs9) = bs16 ++ bs9 := by
      rw [← List.append_assoc, List.take_append_drop]
    rw [← hA, ← hEq]
    exact Entails.of_eq (ptsTo_append (addr := dst) (dq := .full)
      (bs1 := bs16.take 9) (bs2 := bs16.drop 9 ++ bs9) (by simp [hLen16, hLen9])).symm
  have hAllocaBack : (ptsToUninit (ab 0) 32 ∗ ptsTo (ab 0 + 32#64) .full (bs16 ++ bs9) ∗
      ptsToUninit (ab 0 + 57#64) 7) ⊢
      |==> ptsToUninit (ab 0) 64 := by
    have hU25 : ptsTo (ab 0 + 32#64) .full (bs16 ++ bs9) ⊢ |==> ptsToUninit (ab 0 + 32#64) 25 := by
      have hL : (bs16 ++ bs9).length = 25 := by simp [hLen16, hLen9]
      rw [← hL]; exact AtomSep.ptsTo_uninit_of_full (ab 0 + 32#64) (bs16 ++ bs9)
    have hM32 : (ptsToUninit (ab 0 + 32#64) 25 ∗ ptsToUninit (ab 0 + 57#64) 7) ⊢
        ptsToUninit (ab 0 + 32#64) 32 := by
      have hA : ab 0 + 32#64 + BitVec.ofNat 64 25 = ab 0 + 57#64 := by bv_omega
      rw [← hA]; exact Entails.of_eq (ptsToUninit_split (ab 0 + 32#64) 25 7 (by omega)).symm
    have hM64 : (ptsToUninit (ab 0) 32 ∗ ptsToUninit (ab 0 + 32#64) 32) ⊢
        ptsToUninit (ab 0) 64 :=
      Entails.of_eq (ptsToUninit_split (ab 0) 32 32 (by omega)).symm
    refine Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ hU25)
      (Entails.trans (bupd_frame_r _ _) (bupd_mono hM32)))) ?_
    exact Entails.trans (bupd_frame_l _ _) (bupd_mono hM64)
  refine Entails.trans (by sep_perm :
    _ ⊢ ((ptsToUninit (ab 0) 32 ∗ ptsTo (ab 0 + 32#64) .full (bs16 ++ bs9) ∗
          ptsToUninit (ab 0 + 57#64) 7) ∗
        (⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗ emp ∗
          ((∀ₛ bs : List (BitVec 8), ⌜bs.length = 25⌝ -∗ ptsTo dst .full bs -∗ k [.int .w64 dst]) ∗
            (ptsTo dst .full (bs16.take 9) ∗ ptsTo (dst + 9#64) .full (bs16.drop 9 ++ bs9)))))) ?_
  refine Entails.trans (sepConj_mono_left _ hAllocaBack) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  refine Entails.trans (by sep_perm :
    _ ⊢ ((⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 64 ∗ emp) ∗
        ((∀ₛ bs : List (BitVec 8), ⌜bs.length = 25⌝ -∗ ptsTo dst .full bs -∗ k [.int .w64 dst]) ∗
          (ptsTo dst .full (bs16.take 9) ∗ ptsTo (dst + 9#64) .full (bs16.drop 9 ++ bs9))))) ?_
  refine sepConj_mono_right _ ?_
  refine Entails.trans (sepConj_mono_right _ hDstDone) ?_
  have hLen25 : (bs16 ++ bs9).length = 25 := by simp [hLen16, hLen9]
  refine Entails.trans (sepConj_mono_left _ (sepForall_elim _ (bs16 ++ bs9))) ?_
  refine Entails.trans (sepConj_mono_left _
    (Entails.trans (pure_sepConj_intro_right hLen25 (Entails.refl _)) (sepImp_mp _ _))) ?_
  exact sepImp_mp _ _

/-! ## 2. Overlapping `.w64` and `.w32` Mixed `ptsTo + ptsToUninit` Loads (Exact & Non-Exact Tail) -/

/-- Overlapping `.w64` loads over a 16-byte uninitialized buffer (`[0..8)` then `[4..12)`),
    leaving 4 trailing uninitialized bytes `[12..16)` (non-exact tail case). -/
theorem test_overlap_w64_nonexact_tail
    (base : BitVec 64)
    (onExit : OnExit)
    (k : List Val → SepProp)
    (hPost : ∀ (bs8 : List (BitVec 8)) (bs4 : List (BitVec 8)),
      bs8.length = 8 → bs4.length = 4 →
      (ptsTo base .full (bs8 ++ bs4) ∗ ptsToUninit (base + 12#64) 4) ⊢
        k (Val.decodeLE .w64 (bs8.drop 4 ++ bs4) ::
          Val.int .w64 (base + 4#64) ::
          Val.int .w64 4#64 ::
          Val.decodeLE .w64 bs8 ::
          Val.int .w64 base :: [])) :
    ptsToUninit base 16 ⊢
      wpOps arm64V4Arch .erased testEnv { tlsBase := 0#64 } (fun _ => 0#64) onExit
        [ .load .w64 0,
          .pure (.const .w64 4#64) [],
          .pure (.bin .add .w64) [2, 0],
          .load .w64 0 ]
        [.int .w64 base] k := by
  prog_steps
  rename_i bs8 hLen8 bs4 hLen4
  have hL4 : bs4.length = 4 := by omega
  have hRemLen : 8 - (4 + 8 - bs8.length) = 4 := by omega
  have hAddr : base + BitVec.ofNat 64 8 + BitVec.ofNat 64 (4 + 8 - bs8.length) = base + 12#64 := by
    rw [hLen8]; bv_omega
  rw [hRemLen, hAddr]
  exact Entails.trans (by sep_perm) (hPost bs8 bs4 hLen8 hL4)

/-- Overlapping `.w32` loads over a 6-byte uninitialized buffer (`[0..4)` then `[2..6)`). -/
theorem test_overlap_w32_exact_tail
    (base : BitVec 64)
    (onExit : OnExit)
    (k : List Val → SepProp)
    (hPost : ∀ (bs4 : List (BitVec 8)) (bs2 : List (BitVec 8)),
      bs4.length = 4 → bs2.length = 2 →
      ptsTo base .full (bs4 ++ bs2) ⊢
        k (Val.decodeLE .w32 (bs4.drop 2 ++ bs2) ::
          Val.int .w64 (base + 2#64) ::
          Val.int .w64 2#64 ::
          Val.decodeLE .w32 bs4 ::
          Val.int .w64 base :: [])) :
    ptsToUninit base 6 ⊢
      wpOps arm64V4Arch .erased testEnv { tlsBase := 0#64 } (fun _ => 0#64) onExit
        [ .load .w32 0,
          .pure (.const .w64 2#64) [],
          .pure (.bin .add .w64) [2, 0],
          .load .w32 0 ]
        [.int .w64 base] k := by
  prog_steps
  rename_i bs4 hLen4 bs2 hLen2
  exact Entails.trans (by sep_perm) (hPost bs4 bs2 hLen4 hLen2)

/-! ## 3. Mirror Mixed `ptsToUninit + ptsTo` Loads (Uninitialized Prefix + Initialized Suffix) -/

/-- `.w128` load spanning 6 uninitialized prefix bytes `[base, base + 6)` and 10 initialized
    suffix bytes `[base + 6, base + 16)` (exact prefix, solved via `prog_load_mixed`). -/
theorem test_mixed_uninit_ptsTo_w128_exact
    (base : BitVec 64) (bs10 : List (BitVec 8)) (hLen10 : bs10.length = 10)
    (onExit : OnExit)
    (k : List Val → SepProp)
    (hPost : ∀ (bs6 : List (BitVec 8)), bs6.length = 6 →
      ptsTo base .full (bs6 ++ bs10) ⊢
        k (Val.decodeLE .w128 (bs6 ++ bs10) :: Val.int .w64 base :: [])) :
    (ptsToUninit base 6 ∗ ptsTo (base + 6#64) .full bs10) ⊢
      wpOps arm64V4Arch .erased testEnv { tlsBase := 0#64 } (fun _ => 0#64) onExit
        [ .load .w128 0 ] [.int .w64 base] k := by
  prog_load_mixed
  rename_i bs6 hLen6
  have hTake : bs10.take 10 = bs10 := List.take_of_length_le (by omega)
  rw [hTake]
  exact Entails.trans (by sep_perm) (hPost bs6 hLen6)

/-- `.w64` load at `base + 4` spanning 3 uninitialized bytes `[base + 4, base + 7)` (inside
    `ptsToUninit base 7`) plus 5 initialized bytes `[base + 7, base + 12)` (non-exact prefix,
    leaving `ptsToUninit base 4` untouched). -/
theorem test_mixed_uninit_ptsTo_w64_nonexact_prefix
    (base : BitVec 64) (bs5 : List (BitVec 8)) (hLen5 : bs5.length = 5)
    (onExit : OnExit)
    (k : List Val → SepProp)
    (hPost : ∀ (bs3 : List (BitVec 8)), bs3.length = 3 →
      (ptsToUninit base 4 ∗ ptsTo (base + 4#64) .full (bs3 ++ bs5)) ⊢
        k (Val.decodeLE .w64 (bs3 ++ bs5) :: Val.int .w64 (base + 4#64) :: [])) :
    (ptsToUninit base 7 ∗ ptsTo (base + 7#64) .full bs5) ⊢
      wpOps arm64V4Arch .erased testEnv { tlsBase := 0#64 } (fun _ => 0#64) onExit
        [ .load .w64 0 ] [.int .w64 (base + 4#64)] k := by
  prog_load
  rename_i bs3 hLen3
  have hTake : bs5.take 5 = bs5 := List.take_of_length_le (by omega)
  rw [hTake]
  exact Entails.trans (by sep_perm) (hPost bs3 hLen3)

/-! ## 4. `ElimUninit` / `ElimBupd` Propagation Across `.pure` and `.undef` Into `.load` -/

/-- `prog_materialize` works across leading `.pure` and `.undef` ops before an `Op.load`. -/
theorem test_elim_uninit_through_pure_undef_load
    (base uAddr : BitVec 64)
    (onExit : OnExit)
    (k : List Val → SepProp)
    (hPost : ∀ (bs4 : List (BitVec 8)) (u : Val), bs4.length = 4 →
      (ptsTo uAddr .full bs4 ∗ ptsTo base .full [0#8, 1#8, 2#8, 3#8]) ⊢
        k (Val.decodeLE .w32 [0#8, 1#8, 2#8, 3#8] :: u :: Val.int .w64 0#64 :: Val.int .w64 base :: [])) :
    (ptsToUninit uAddr 4 ∗ ptsTo base .full [0#8, 1#8, 2#8, 3#8]) ⊢
      wpOps arm64V4Arch .erased testEnv { tlsBase := 0#64 } (fun _ => 0#64) onExit
        [ .pure (.const .w64 0#64) [],
          .undef (.int .w64),
          .load .w32 2 ]
        [.int .w64 base] k := by
  prog_materialize uAddr
  intro bs4 hLen4
  prog_steps
  rename_i u _
  exact Entails.trans (by sep_perm) (hPost bs4 u hLen4)

/-- `wpFnTerm_elim_uninit` lifts `ElimUninit` across a `V4Fn` entry block starting with `.pure` + `.load`. -/
private def fnPureLoad : V4Fn where
  cc := 0
  allocas := []
  entry := 0
  blocks :=
    [ { params := [.int .w64]
        ops := [ .pure (.const .w64 0#64) [], .load .w32 1 ]
        term := .ret [0] } ]

theorem test_wpFnTerm_elim_uninit
    (base uAddr : BitVec 64)
    (onExit : OnExit)
    (kRet kTail : List Val → SepProp)
    (hPost : ∀ (bs4 : List (BitVec 8)), bs4.length = 4 →
      (ptsTo uAddr .full bs4 ∗ ptsTo base .full [0#8, 1#8, 2#8, 3#8]) ⊢
        kRet [Val.decodeLE .w32 [0#8, 1#8, 2#8, 3#8]]) :
    (ptsToUninit uAddr 4 ∗ ptsTo base .full [0#8, 1#8, 2#8, 3#8]) ⊢
      wpFnTerm arm64V4Arch .erased testEnv { tlsBase := 0#64 } fnPureLoad (fun _ => 0#64)
        kRet kTail onExit [.int .w64 base] := by
  let blk0 : V4Block :=
    { params := [.int .w64], ops := [ .pure (.const .w64 0#64) [], .load .w32 1 ], term := .ret [0] }
  haveI : @ElimUninit SepProp arm64V4Arch.logic
      (wpOps arm64V4Arch .erased testEnv { tlsBase := 0#64 } (fun _ => 0#64) onExit
        blk0.ops [.int .w64 base].reverse fun env' =>
          wpTerm arm64V4Arch .erased testEnv fnPureLoad.entry
            (wpBlockTerm arm64V4Arch .erased testEnv { tlsBase := 0#64 } fnPureLoad (fun _ => 0#64) kRet kTail onExit)
            kRet kTail blk0.term env') :=
    instElimUninitArm64WpOpsPure testEnv { tlsBase := 0#64 } (fun _ => 0#64) onExit
      (.const .w64 0#64) [] [.load .w32 1] [.int .w64 base] _
  refine wpFnTerm_elim_uninit (A := arm64V4Arch) (fn := fnPureLoad)
    uAddr 4 (ptsTo base .full [0#8, 1#8, 2#8, 3#8]) (blk := blk0) rfl fun bs4 hLen4 => ?_
  dsimp only [wpFnTerm, fnPureLoad]
  prog_steps
  exact Entails.trans (by sep_perm) (hPost bs4 hLen4)

/-! ## 5. Fresh Stack Alloca (`allocas := [16]`): `Op.store .w8` Followed by `Op.load .w64` -/

/-- Function with a fresh 16-byte stack alloca (`allocas := [16]`) that stores 1 byte (`Op.store .w8`)
    at `ab 0` and immediately loads an overlapping 64-bit word (`Op.load .w64`) from `ab 0`,
    returning the loaded 64-bit word. -/
private def fnStoreW8LoadW64 : V4Fn where
  cc := 0
  allocas := [{ size := 16, align := 16 }]
  entry := 0
  blocks :=
    [ { params := [.int .w8]
        ops :=
          [ .pure (.allocaAddr 0 0) [],
            .store .w8 0 1,
            .load .w64 0 ]
        term := .ret [0] } ]

private def progStoreW8LoadW64 : MidProg where
  fns := fun s => if s == 0 then some { fn := fnStoreW8LoadW64, cc := 0 } else none

/-- Test 5a: Enters via `wpProgCall_enter_uninit`, materializes the fresh stack alloca at `ab 0`
    immediately via `prog_materialize (ab 0)` BEFORE `Op.store .w8` (with zero manual
    `dsimp only [midAllocaRes, midAllocaResAux]`), then peels `uninitBupd` + enters via
    `prog_enter` and steps `Op.store .w8` + `Op.load .w64` via `v5_vcgen_block` + `prog_reclaim`,
    verifying the loaded 64-bit word carries the stored low byte `b` and the 7 materialized
    padding bytes. -/
theorem test_fresh_alloca_store_w8_load_w64_prog_materialize
    (b : BitVec 8)
    (onExit : OnExit)
    (k : List Val → SepProp) :
    (∀ₛ pad : List (BitVec 8), ⌜pad.length = 7⌝ -∗ k [Val.decodeLE .w64 (b :: pad)]) ⊢
      wpProgCall arm64V4Arch .erased progStoreW8LoadW64 testEnv { tlsBase := 0#64 } onExit
        0 0 [.int .w8 b] k := by
  refine wpProgCall_enter_uninit (A := arm64V4Arch)
    (mf := { fn := fnStoreW8LoadW64, cc := 0 }) rfl rfl fun ab _ => ?_
  prog_materialize (ab 0)
  intro bs16 hLen16
  prog_enter
  prog_steps
  v5_vcgen_block
  have hSetLen : (bs16.set 0 b).length = 16 := by simp [hLen16]
  prog_reclaim
  have hPadLen : ((bs16.drop 1).take 7).length = 7 := by simp [hLen16]
  have hWordEq : Val.int .w64 (AsmCore.word64OfBytesLE (bs16.set 0 b) 0) =
      Val.decodeLE .w64 (b :: (bs16.drop 1).take 7) := by
    have hDec : Val.decodeLE .w64 (b :: (bs16.drop 1).take 7) =
        Val.int .w64 (AsmCore.word64OfBytesLE (b :: (bs16.drop 1).take 7) 0) := by
      simp [Val.decodeLE, AsmCore.word64OfBytesLE]
    rw [hDec]
    apply congrArg (Val.int .w64)
    rcases bs16 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals simp_all [AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE]
  rw [hWordEq]
  refine Entails.trans (sepConj_elim_left _ _) ?_
  refine Entails.trans (sepForall_elim _ ((bs16.drop 1).take 7)) ?_
  exact Entails.trans (pure_sepConj_intro_right hPadLen (Entails.refl _)) (sepImp_mp _ _)

/-- Test 5b: Enters via `wpProgCall_enter` and steps `Op.store .w8` + mixed `Op.load .w64`
    automatically via `v5_vcgen` without manual `prog_materialize`. -/
theorem test_fresh_alloca_store_w8_load_w64_vcgen
    (b : BitVec 8)
    (onExit : OnExit)
    (k : List Val → SepProp) :
    (∀ₛ pad : List (BitVec 8), ⌜pad.length = 7⌝ -∗ k [Val.decodeLE .w64 (b :: pad)]) ⊢
      wpProgCall arm64V4Arch .erased progStoreW8LoadW64 testEnv { tlsBase := 0#64 } onExit
        0 0 [.int .w8 b] k := by
  refine wpProgCall_enter (A := arm64V4Arch)
    (mf := { fn := fnStoreW8LoadW64, cc := 0 }) rfl rfl fun ab _ => ?_
  v5_vcgen
  prog_reclaim
  rename_i bsU hLenU
  have hPadLen : bsU.length = 7 := by
    simpa [Val.encodeLE] using hLenU
  have hBytes : List.drop 0 (Val.encodeLE .w8 (.int .w8 b)) ++ bsU = b :: bsU := by
    simp [Val.encodeLE, Val.asInt]
  rw [hBytes]
  refine Entails.trans (sepConj_elim_left _ _) ?_
  refine Entails.trans (sepForall_elim _ bsU) ?_
  exact Entails.trans (pure_sepConj_intro_right hPadLen (Entails.refl _)) (sepImp_mp _ _)

/-- info: '_private.ProofLib.Arm64.Testing.V5.OverlappingUninitLoadTests.0.ProofLib.Arm64.Testing.V5.OverlappingUninitLoadTests.test_fresh_alloca_store_w8_load_w64_prog_materialize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms test_fresh_alloca_store_w8_load_w64_prog_materialize

/-- info: '_private.ProofLib.Arm64.Testing.V5.OverlappingUninitLoadTests.0.ProofLib.Arm64.Testing.V5.OverlappingUninitLoadTests.test_fresh_alloca_store_w8_load_w64_vcgen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms test_fresh_alloca_store_w8_load_w64_vcgen

end ProofLib.Arm64.Testing.V5.OverlappingUninitLoadTests
