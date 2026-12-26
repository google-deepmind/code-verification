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
public import VerifiedLibraries.Libcxx.Proofs.Pure.StableSort
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.StableSortAtoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.StableSortDefs
public import VerifiedLibraries.Libcxx.Generated.StdStableSortMov64Sp3Decomp
import ProofLib.Arm64.IPM

/-!
# ProofLib V5 Tier-0 Body Proof for `std::__1::__stable_sort<Movable64Sp3>`

Proves `wpFnTerm` for `stdStableSortMov64Sp3_l2` over `arm64V4Arch`, covering:
- Base cases (`len < 2`, `len = 2` with `cmp` + `iter_swap`).
- Unbuffered divide-and-conquer (`len > buffSize`): two recursive `__stable_sort` calls
  followed by the tail-alloc `__inplace_merge` tail call.
- Buffered merge sort (`len ≤ buffSize`): two `__stable_sort_move` calls into scratch
  `[buff, buff + 64 * len)`, inlined `__merge_move_assign` (main loop + right/left tail
  copy loops), and `~unique_ptr<T, __destruct_n&>` cleanup + buffer reclaim.

This module is imported privately by `StableSort.lean` so generated L2 IR and `ProofLib.Arm64.V5`
remain invisible to downstream importers.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Pure.StableSort
open VerifiedLibraries.Libcxx.Runtime.Sort
open VerifiedLibraries.Libcxx.Generated.StdStableSortMov64Sp3Decomp

/-! ## 1. BitVector & 128-Bit Pair Memory Helpers -/

private theorem bv64_add_64_mul (base : BitVec 64) (a b : Nat) :
    base + BitVec.ofNat 64 (64 * a) + BitVec.ofNat 64 (64 * b) =
      base + BitVec.ofNat 64 (64 * (a + b)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [← Nat.add_mod, ← Nat.mul_add]

private theorem bv64_add_64_mul_succ (base : BitVec 64) (i : Nat) :
    base + BitVec.ofNat 64 (64 * i) + 64#64 =
      base + BitVec.ofNat 64 (64 * (i + 1)) := by
  simpa using bv64_add_64_mul base i 1

theorem bv64_mul_64_eq_shl6 (n : Nat) :
    BitVec.ofNat 64 n <<< (6 : Nat) = BitVec.ofNat 64 (64 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have h64 : (2 : Nat) ^ 6 = 64 := by decide
  rw [h64, Nat.mul_comm 64 n, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem bv64_ushr1_ofNat (n : Nat) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> (1 : Nat) = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (show n / 2 < 2 ^ 64 by omega),
      Nat.shiftRight_eq_div_pow]

theorem bv64_sub_ofNat_le (a b : Nat) (hba : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by
    rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega)]; exact hba)]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show a - b < 2 ^ 64 by omega)]

theorem bv64_ne_add_64_mul (p : BitVec 64) {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 56) :
    p ≠ p + BitVec.ofNat 64 (64 * n) := by
  intro hEq
  have hSub : BitVec.ofNat 64 (64 * n) = 0#64 := by bv_omega
  have hNat := congrArg BitVec.toNat hSub
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 64 * n < 2 ^ 64 by omega)] at hNat
  have h0 : (0#64).toNat = 0 := rfl
  omega

theorem bv64_and1_eq0_iff_lsb0 (r : BitVec 64) :
    ((r &&& 1#64) == 0#64) = !(r.getLsbD 0) := by
  have h1lsb0 : (1#64).getLsbD 0 = true := by decide
  have h1lsb_gt : ∀ i : Fin 64, i.val ≠ 0 → (1#64).getLsbD i.val = false := by decide
  by_cases h : r.getLsbD 0 = true
  · have hne : (r &&& 1#64) ≠ 0#64 := by
      intro heq
      have h0 := congrArg (fun x => x.getLsbD 0) heq
      rw [BitVec.getLsbD_and, h, h1lsb0, BitVec.getLsbD_zero] at h0
      cases h0
    rw [beq_eq_false_iff_ne.mpr hne, h]; rfl
  · simp only [Bool.not_eq_true] at h
    have heq : (r &&& 1#64) = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases hi0 : i = 0
      · subst hi0; rw [h, Bool.false_and]
      · rw [h1lsb_gt ⟨i, hi⟩ hi0, Bool.and_false]
    rw [beq_iff_eq.mpr heq, h]; rfl

theorem ptsToU64_pair_eq_v128 (p : BitVec 64) (lo hi : BitVec 64) :
    (ptsToU64 p .full lo ∗ ptsToU64 (p + 8#64) .full hi) =
      ptsTo p .full (leBytes128 (hi ++ lo)) := by
  unfold ptsToU64
  rw [leBytes128_append64 hi lo]
  have h := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes64 lo) (bs2 := leBytes64 hi) (by rw [leBytes64_len, leBytes64_len]; omega)
  simpa [leBytes64_len] using h.symm

theorem ptsToV128_zero_eq_u64_pair (p : BitVec 64) :
    ptsTo p .full (leBytes128 0#128) =
      (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 0#64) := by
  have h0 : (0#64 ++ 0#64 : BitVec 128) = 0#128 := by decide
  rw [← h0, ptsToU64_pair_eq_v128]

theorem bv64_add_off_add8 (p : BitVec 64) (a b : Nat) (h : a + 8 = b) :
    (p + BitVec.ofNat 64 a) + 8#64 = p + BitVec.ofNat 64 b := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [← Nat.add_mod, h]

theorem bv64_add24_8 (p : BitVec 64) : (p + 24#64) + 8#64 = p + 32#64 := by bv_omega
theorem bv64_add40_8 (p : BitVec 64) : (p + 40#64) + 8#64 = p + 48#64 := by bv_omega

theorem ptsToU64_pair_assoc_v128 (p : BitVec 64) (lo hi : BitVec 64) (R : SepProp) :
    (ptsToU64 p .full lo ∗ ptsToU64 (p + 8#64) .full hi ∗ R) =
      (ptsTo p .full (leBytes128 (hi ++ lo)) ∗ R) := by
  rw [← sepConj_assoc, ptsToU64_pair_eq_v128]

theorem ptsToU64_pair24_assoc_v128 (p lo hi : BitVec 64) (R : SepProp) :
    (ptsToU64 (p + 24#64) .full lo ∗ ptsToU64 (p + 32#64) .full hi ∗ R) =
      (ptsTo (p + 24#64) .full (leBytes128 (hi ++ lo)) ∗ R) := by
  rw [← bv64_add24_8 p, ptsToU64_pair_assoc_v128]

theorem ptsToU64_pair40_assoc_v128 (p lo hi : BitVec 64) (R : SepProp) :
    (ptsToU64 (p + 40#64) .full lo ∗ ptsToU64 (p + 48#64) .full hi ∗ R) =
      (ptsTo (p + 40#64) .full (leBytes128 (hi ++ lo)) ∗ R) := by
  rw [← bv64_add40_8 p, ptsToU64_pair_assoc_v128]

private theorem ptsToU64_uninit (p v : BitVec 64) :
    ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 := by
  simpa [ptsToU64, leBytes64] using ptsTo_uninit_of_full p (leBytes64 v)

private theorem mov64Sp3MovedAt_unpack (p : BitVec 64) :
    Movable64Sp3MovedAt p ⊢
      ∃ₛ p0 w2 p3 p5 : BitVec 64, ∃ₛ w7 : BitVec 32,
        ptsToU64 p .full p0 ∗ ptsToU64 (p + 8#64) .full 0#64 ∗
        ptsToU64 (p + 16#64) .full w2 ∗ ptsToU64 (p + 24#64) .full p3 ∗
        ptsToU64 (p + 32#64) .full 0#64 ∗ ptsToU64 (p + 40#64) .full p5 ∗
        ptsToU64 (p + 48#64) .full 0#64 ∗ ptsToU32 (p + 56#64) .full w7 ∗
        ptsToUninit (p + 60#64) 4 := by
  unfold Movable64Sp3MovedAt Movable64Sp3Val.isMovedFrom Movable64Sp3At
  ipm enter as [⟨pure d, pure hd, h⟩]
  rcases hd with ⟨hc0, hc3, hc5⟩
  ipm goal exists d.p0, d.w2, d.p3, d.p5, d.w7
  ipm exit
  rw [hc0, hc3, hc5]
  exact sepConj_elim_right _ _

/-- Repack the 13 concrete memory atoms produced by an inlined `Movable64Sp3` move-assignment
    (`*dst = std::move(*src)`) back into `Movable64Sp3At dst y ∗ Movable64Sp3MovedAt src`. -/
private theorem mov64Sp3_repack_assign (dst src : BitVec 64) (y : Movable64Sp3Val) :
    (ptsTo (dst + 56#64) .full (Val.encodeLE .w32 (.int .w32 y.w7)) ∗
     ptsTo (dst + 48#64) .full (Val.encodeLE .w64 (.int .w64 y.c5)) ∗
     ptsTo (dst + 40#64) .full (Val.encodeLE .w64 (.int .w64 y.p5)) ∗
     ptsTo (src + 40#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
     ptsTo (dst + 32#64) .full (Val.encodeLE .w64 (.int .w64 y.c3)) ∗
     ptsTo (dst + 24#64) .full (Val.encodeLE .w64 (.int .w64 y.p3)) ∗
     ptsTo (src + 24#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
     ptsTo (dst + 16#64) .full (Val.encodeLE .w64 (.int .w64 y.w2)) ∗
     ptsTo (dst + 8#64) .full (Val.encodeLE .w64 (.int .w64 y.c0)) ∗
     ptsTo dst .full (Val.encodeLE .w64 (.int .w64 y.p0)) ∗
     ptsTo src .full (leBytes128 0#128) ∗
     ptsToUninit (dst + 60#64) 4 ∗
     ptsToU64 (src + 16#64) .full y.w2 ∗
     ptsToU32 (src + 56#64) .full y.w7 ∗
     ptsToUninit (src + 60#64) 4) ⊢
      Movable64Sp3At dst y ∗ Movable64Sp3MovedAt src := by
  have hS : (ptsTo src .full (leBytes128 0#128) ∗
      ptsToU64 (src + 16#64) .full y.w2 ∗
      ptsTo (src + 24#64) .full (leBytes128 0#128) ∗
      ptsTo (src + 40#64) .full (leBytes128 0#128) ∗
      ptsToU32 (src + 56#64) .full y.w7 ∗
      ptsToUninit (src + 60#64) 4) ⊢ Movable64Sp3MovedAt src := by
    refine Entails.trans ?_ (mov64Sp3MovedAt_of_at src y.movedFrom (mov64Sp3Val_movedFrom_isMovedFrom y))
    unfold Movable64Sp3At Movable64Sp3Val.movedFrom
    rw [ptsToV128_zero_eq_u64_pair src, ptsToV128_zero_eq_u64_pair (src + 24#64),
        ptsToV128_zero_eq_u64_pair (src + 40#64), bv64_add24_8 src, bv64_add40_8 src]
    sep_perm
  have hEnc64 : ∀ v : BitVec 64, Val.encodeLE .w64 (.int .w64 v) = leBytes64 v := fun _ => rfl
  have hEnc32 : ∀ v : BitVec 32, Val.encodeLE .w32 (.int .w32 v) = leBytes32 v := fun _ => rfl
  have hEnc128 : Val.encodeLE .w128 (.v128 0#128) = leBytes128 0#128 := rfl
  simp only [hEnc64, hEnc32, hEnc128]
  ipm enter as [dw7, dc5, dp5, sc5, dc3, dp3, sc3, dw2, dc0, dp0, sc0, dpad, sw2, sw7, spad]
  ipm have hSrcM consuming [sc0, sw2, sc3, sc5, sw7, spad] by hS
  ipm goal split left [dp0, dc0, dw2, dp3, dc3, dp5, dc5, dw7, dpad]
  · unfold Movable64Sp3At ptsToU64 ptsToU32; ipm frame!
  · ipm goal exact hSrcM

/-! ## 2. Direct `arm64V4Arch` Tail-Call Stepper -/

theorem wpTerm_arm64_tailCall_gpr0 {envCtx : Arm64EnvCtx} {blkId : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {env : List Val}
    {Pre F : SepProp} {nArgs : Nat} {preFn : List (BitVec 64) → SepProp}
    {postFn : List (BitVec 64) → List (BitVec 64) → SepProp}
    {xs : List (BitVec 64)}
    (hCall : envCtx.calls sym cc (mkV4GprSpec cc nArgs 0 preFn postFn))
    (hArgs : envGetList env argVars = xs.map (Val.int .w64))
    (hLen : xs.length = nArgs)
    (hPre : Pre ⊢ preFn xs ∗ F)
    (hCont : (postFn xs [] ∗ F) ⊢ tailPost []) :
    Pre ⊢ wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.tailCall sym cc argVars) env := by
  dsimp only [wpTerm]
  refine Entails.trans ?_ (sepExists_intro _ (mkV4GprSpec cc nArgs 0 preFn postFn))
  refine pure_sepConj_intro_left hCall ?_
  dsimp only [mkV4GprSpec]
  rw [hArgs, matchGprList_map_w64 hLen]
  refine Entails.trans hPre (sepConj_mono_right _ ?_)
  refine sepForall_intro fun rets => sepImp_intro ?_
  refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
  rw [matchGprList_map_w64 hLen]
  exact matchGprList_sep_elim0 (R := F) (Q := tailPost) hCont

/-! ## 3. Environment Context for `stdStableSortMov64Sp3_l2` -/

theorem stdStableSortMov64Sp3_l2_allocas :
    stdStableSortMov64Sp3_l2.allocas = [{ size := 96, align := 16 }] := by
  decide

/-- Exact 96-byte local stack frame layout at `blk 7` right before the `__inplace_merge` tail
    call: `[ab 0, +16)` uninit, `[ab 0 + 16, +8)` = `last`, `[ab 0 + 24, +8)` = `first`,
    `[ab 0 + 32, +64)` uninit, plus the VA bound `(ab 0).toNat + 96 ≤ 2 ^ 64`. -/
@[expose] def stableSortTailFrame (ab : AllocaId → BitVec 64) (first last : BitVec 64) : SepProp :=
  ptsToUninit (ab 0) 16 ∗
  ptsToU64 (ab 0 + 16#64) .full last ∗
  ptsToU64 (ab 0 + 24#64) .full first ∗
  ptsToUninit (ab 0 + 32#64) 64 ∗
  ⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝

theorem stableSortTailFrame_to_allocaRes (ab : AllocaId → BitVec 64) (first last : BitVec 64) :
    stableSortTailFrame ab first last ⊢ |==> allocaRes stdStableSortMov64Sp3_l2.allocas ab := by
  rw [stdStableSortMov64Sp3_l2_allocas]
  unfold allocaRes allocaResAux stableSortTailFrame
  simp only [allocaResAux, sepConj_emp]
  ipm enter as [h0, h1, h2, h3, pure hB]
  ipm update hu1 consuming h1 by (ptsToU64_uninit (ab 0 + 16#64) last)
  ipm update hu2 consuming h2 by (ptsToU64_uninit (ab 0 + 24#64) first)
  ipm update intro
  have hMerge :
      (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
       ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 64) =
      ptsToUninit (ab 0) 96 := by
    rw [← sepConj_assoc, ← ptsToUninit_add (addr := ab 0) (m := 16) (n := 8) (by omega),
        ← sepConj_assoc, ← ptsToUninit_add (addr := ab 0) (m := 24) (n := 8) (by omega),
        ← ptsToUninit_add (addr := ab 0) (m := 32) (n := 64) (by omega)]
  ipm goal split
  · exact hB
  · rw [← hMerge]; ipm frame!

/-- Tail-alloc wrapper around `stdInplaceMergeMov64Sp3Spec` carrying `stableSortTailFrame ab`. -/
@[expose] def tailInplaceMergeV4Spec
    (ab : AllocaId → BitVec 64) (first last : BitVec 64)
    (lt : Movable64Sp3Val → Movable64Sp3Val → Bool)
    (valid : Movable64Sp3Val → Prop) (cmpMem : SepProp)
    (cmpStack depth buffSize : Nat)
    (ys1 ys2 : List Movable64Sp3Val) : V4CallSpec SepProp :=
  mkV4GprSpec 3 7 0
    (fun xs => stableSortTailFrame ab first last ∗
      (stdInplaceMergeMov64Sp3Spec lt valid cmpMem cmpStack depth buffSize ys1 ys2).pre
        (xs.map AbiVal.gpr))
    (fun xs _ =>
      (stdInplaceMergeMov64Sp3Spec lt valid cmpMem cmpStack depth buffSize ys1 ys2).post
        (xs.map AbiVal.gpr) [])

/-- Direct `Arm64EnvCtx` for `stdStableSortMov64Sp3_l2` at recursion depth `depth`. -/
@[expose] def stableSortEnvCtx
    (lt : Movable64Sp3Val → Movable64Sp3Val → Bool)
    (valid : Movable64Sp3Val → Prop) (cmpMem : SepProp)
    (cmpStack depth buffSize : Nat)
    (ab : AllocaId → BitVec 64) : Arm64EnvCtx where
  symAddr := fun _ => 0#64
  calls := fun sym cc spec =>
    (sym = 0 ∧ cc = 1 ∧ ∃ eA eB,
      spec = movable64Sp3CmpV4Spec 1 lt valid cmpMem cmpStack eA eB) ∨
    (sym = 1 ∧ cc = 2 ∧ ∃ p1 p2 e1 e2,
      spec = V4CallSpec.ofCallSpecExact 2 2 0
        (stdIterSwapMov64Sp3Spec .full .full p1 p2 e1 e2)) ∨
    (sym = 2 ∧ cc = 0 ∧ ∃ d' ys, d' < depth ∧
      spec = V4CallSpec.ofCallSpecExact 0 5 0
        (stdStableSortMov64Sp3Spec lt valid cmpMem cmpStack d' buffSize ys)) ∨
    (sym = 3 ∧ cc = 3 ∧ ∃ first last ys1 ys2,
      spec = tailInplaceMergeV4Spec ab first last lt valid cmpMem cmpStack depth buffSize ys1 ys2) ∨
    (sym = 4 ∧ cc = 4 ∧ ∃ d' ys, d' < depth ∧
      spec = V4CallSpec.ofCallSpecExact 4 4 0
        (stdStableSortMoveMov64Sp3Spec lt valid cmpMem cmpStack d' ys)) ∨
    (sym = 5 ∧ cc = 5 ∧ ∃ bufPtr countPtr n,
      spec = V4CallSpec.ofCallSpecExact 5 1 0
        (stdDestructNMov64Sp3Spec bufPtr countPtr .full n))
  callsInd := fun _ _ _ => False

/-! ## 4. Cleanup Epilogue (`blk 39 -> blk 1`) & Tail-Copy Loops (`blk 29`, `blk 38`) -/

/-- Shorthand for `wpBlockTerm` on `stdStableSortMov64Sp3_l2`. -/
abbrev wpSortBlk
    (onExit : ProcessOutcome → Prop)
    (lt : Movable64Sp3Val → Movable64Sp3Val → Bool)
    (valid : Movable64Sp3Val → Prop) (cmpMem : SepProp)
    (cmpStack depth buffSize : Nat)
    (ab : AllocaId → BitVec 64)
    (first buff : BitVec 64) (xs : List Movable64Sp3Val)
    (blkId : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm arm64V4Arch .erased
    (stableSortEnvCtx lt valid cmpMem cmpStack depth buffSize ab)
    { tlsBase := 0#64 } stdStableSortMov64Sp3_l2 ab
    (fun rets => |==> (allocaRes stdStableSortMov64Sp3_l2.allocas ab ∗
      matchGprList 0 rets fun _ =>
        Movable64Sp3Array first (stableSort lt xs) ∗
        ptsToUninit buff (64 * buffSize) ∗
        cmpMem))
    (fun rets => |==> (matchGprList 0 rets fun _ =>
        Movable64Sp3Array first (stableSort lt xs) ∗
        ptsToUninit buff (64 * buffSize) ∗
        cmpMem))
    (fun o _ => onExit o) blkId args

private theorem tail_frame_reclaim_7 (ab : AllocaId → BitVec 64)
    (v16 v24 : BitVec 64) (hB : (ab 0).toNat + 96 ≤ 2 ^ 64) :
    (ptsToUninit (ab 0) 8 ∗
     ptsToUninit (ab 0 + 8#64) 8 ∗
     ptsToU64 (ab 0 + 16#64) .full v16 ∗
     ptsToU64 (ab 0 + 24#64) .full v24 ∗
     ptsToUninit (ab 0 + 32#64) 8 ∗
     ptsToUninit (ab 0 + 40#64) 8 ∗
     ptsToUninit (ab 0 + 48#64) 48) ⊢
      |==> allocaRes stdStableSortMov64Sp3_l2.allocas ab := by
  refine Entails.trans ?_ (stableSortTailFrame_to_allocaRes ab v24 v16)
  unfold stableSortTailFrame
  have h16 : ptsToUninit (ab 0) 16 = (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8) :=
    ptsToUninit_add (addr := ab 0) (m := 8) (n := 8) (by omega)
  have h64 : ptsToUninit (ab 0 + 32#64) 64 =
      (ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
       ptsToUninit (ab 0 + 48#64) 48) := by
    have h48 : (ab 0 + 32#64) + 16#64 = ab 0 + 48#64 := by bv_omega
    rw [← sepConj_assoc, ← bv64_add_off_add8 (ab 0) 32 40 (by omega),
        ← ptsToUninit_add (addr := ab 0 + 32#64) (m := 8) (n := 8) (by omega),
        ← h48, ← ptsToUninit_add (addr := ab 0 + 32#64) (m := 16) (n := 48) (by omega)]
  rw [h16, h64]
  ipm enter as [a0, a8, a16, a24, a32, a40, a48]
  ipm goal split left [a0, a8]; · ipm frame!
  ipm goal split left [a16]; · ipm goal exact a16
  ipm goal split left [a24]; · ipm goal exact a24
  ipm goal split left [a32, a40, a48]; · ipm frame!
  ipm exit; exact Entails.trans (affine_elim _) (pure_intro hB)

private theorem buffered_frame_reclaim (ab : AllocaId → BitVec 64)
    (v8 v16 v24 v32 v40 : BitVec 64) (hB : (ab 0).toNat + 96 ≤ 2 ^ 64) :
    (ptsToUninit (ab 0) 8 ∗
     ptsToU64 (ab 0 + 8#64) .full v8 ∗
     ptsToU64 (ab 0 + 16#64) .full v16 ∗
     ptsToU64 (ab 0 + 24#64) .full v24 ∗
     ptsToU64 (ab 0 + 32#64) .full v32 ∗
     ptsToU64 (ab 0 + 40#64) .full v40 ∗
     ptsToUninit (ab 0 + 48#64) 48) ⊢
      |==> allocaRes stdStableSortMov64Sp3_l2.allocas ab := by
  rw [stdStableSortMov64Sp3_l2_allocas]
  unfold allocaRes allocaResAux
  simp only [allocaResAux, sepConj_emp]
  ipm enter as [h0, h1, h2, h3, h4, h5, h6]
  ipm update hu1 consuming h1 by (ptsToU64_uninit (ab 0 + 8#64) v8)
  ipm update hu2 consuming h2 by (ptsToU64_uninit (ab 0 + 16#64) v16)
  ipm update hu3 consuming h3 by (ptsToU64_uninit (ab 0 + 24#64) v24)
  ipm update hu4 consuming h4 by (ptsToU64_uninit (ab 0 + 32#64) v32)
  ipm update hu5 consuming h5 by (ptsToU64_uninit (ab 0 + 40#64) v40)
  ipm update intro
  have hMerge :
      (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
       ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
       ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
       ptsToUninit (ab 0 + 48#64) 48) =
      ptsToUninit (ab 0) 96 := by
    rw [← sepConj_assoc, ← ptsToUninit_add (addr := ab 0) (m := 8) (n := 8) (by omega),
        ← sepConj_assoc, ← ptsToUninit_add (addr := ab 0) (m := 16) (n := 8) (by omega),
        ← sepConj_assoc, ← ptsToUninit_add (addr := ab 0) (m := 24) (n := 8) (by omega),
        ← sepConj_assoc, ← ptsToUninit_add (addr := ab 0) (m := 32) (n := 8) (by omega),
        ← sepConj_assoc, ← ptsToUninit_add (addr := ab 0) (m := 40) (n := 8) (by omega),
        ← ptsToUninit_add (addr := ab 0) (m := 48) (n := 48) (by omega)]
  ipm goal split
  · exact hB
  · rw [← hMerge]; ipm frame!

theorem wp_blk39_epilogue
    {onExit : ProcessOutcome → Prop}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp}
    {cmpStack depth buffSize : Nat}
    {ab : AllocaId → BitVec 64}
    {first last buff : BitVec 64} {xs : List Movable64Sp3Val}
    (hLenLe : xs.length ≤ buffSize) (hBuffLt : buffSize < 2 ^ 56) (hBuffNz : buff ≠ 0#64) :
    (ptsToUninit (ab 0) 8 ∗
     ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 xs.length) ∗
     ptsToU64 (ab 0 + 16#64) .full last ∗
     ptsToU64 (ab 0 + 24#64) .full first ∗
     ptsToU64 (ab 0 + 32#64) .full buff ∗
     ptsToU64 (ab 0 + 40#64) .full (ab 0 + 8#64) ∗
     ptsToUninit (ab 0 + 48#64) 48 ∗
     ⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗
     Movable64Sp3Array first (stableSort lt xs) ∗
     Movable64Sp3MovedArray buff xs.length ∗
     ptsToUninit (buff + BitVec.ofNat 64 (64 * xs.length)) (64 * (buffSize - xs.length)) ∗
     cmpMem) ⊢
      wpSortBlk onExit lt valid cmpMem cmpStack depth buffSize ab first buff xs 39 [] := by
  unfold wpSortBlk
  prog_enter
  prog_steps_block
  have hCall5 : (stableSortEnvCtx lt valid cmpMem cmpStack depth buffSize ab).calls 5 5
      (V4CallSpec.ofCallSpecExact 5 1 0
        (stdDestructNMov64Sp3Spec buff (ab 0 + 8#64) .full xs.length)) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, buff, ab 0 + 8#64, xs.length, rfl⟩))))
  refine wpOps_call_mkV4GprSpec_void_erased
    (F := ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 16#64) .full last ∗
          ptsToU64 (ab 0 + 24#64) .full first ∗ ptsToUninit (ab 0 + 48#64) 48 ∗
          ⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗
          Movable64Sp3Array first (stableSort lt xs) ∗
          ptsToUninit (buff + BitVec.ofNat 64 (64 * xs.length)) (64 * (buffSize - xs.length)) ∗
          cmpMem)
    (argBvs := [ab 0 + 32#64]) hCall5 (by rfl) rfl ?_ ?_
  · dsimp only [stdDestructNMov64Sp3Spec, CallSpec.fn1_void, CallSpec.a64, CallSpec.listGetD,
      AbiVal.as64, List.map]
    simp only [hBuffNz, ↓reduceIte, bv64_add_off_add8 (ab 0) 32 40 (by omega)]
    ipm enter as [h0, h8, h16, h24, h32, h40, h48, pure hB, hArr, hMov, hRem, hCmp]
    ipm goal split left [h32, h40, h8, hMov]
    · ipm goal split
      · omega
      · ipm frame!
    · ipm frame!
  · dsimp only [stdDestructNMov64Sp3Spec, CallSpec.fn1_void, CallSpec.a64, CallSpec.listGetD,
      AbiVal.as64, List.map]
    simp only [hBuffNz, ↓reduceIte, bv64_add_off_add8 (ab 0) 32 40 (by omega)]
    prog_steps_block
    dsimp only [matchGprList]
    ipm enter as [[h32, h40, h8, hMov], [h0, h16, h24, h48, pure hB, hArr, hRem, hCmp]]
    ipm update hBufPfx consuming hMov by (mov64Sp3MovedArray_to_uninit buff xs.length (by omega))
    ipm update hFrame consuming [h0, h8, h16, h24, h32, h40, h48] by
      (buffered_frame_reclaim ab (BitVec.ofNat 64 xs.length) last first 0#64 (ab 0 + 8#64) hB)
    ipm update intro
    have hBufAll : (ptsToUninit buff (64 * xs.length) ∗
        ptsToUninit (buff + BitVec.ofNat 64 (64 * xs.length)) (64 * (buffSize - xs.length))) =
        ptsToUninit buff (64 * buffSize) :=
      (ptsToUninit_mov64Sp3_split_at buff xs.length buffSize hLenLe (by omega)).symm
    ipm goal split left [hFrame]; · ipm goal exact hFrame
    ipm goal split left [hArr]; · ipm goal exact hArr
    ipm goal split left [hBufPfx, hRem]
    · rw [← hBufAll]; ipm frame!
    · ipm goal exact hCmp

/-- Right tail-copy body loop (`blk 32 -> 34 -> 36 -> 31 -> 32 / 39`). -/
theorem wp_blk32_right_tail_body
    {onExit : ProcessOutcome → Prop}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp}
    {cmpStack depth buffSize : Nat}
    {ab : AllocaId → BitVec 64}
    {first buff : BitVec 64} {xs : List Movable64Sp3Val}
    (dst src : BitVec 64) (y : Movable64Sp3Val) (ys : List Movable64Sp3Val)
    (R : SepProp)
    (hLen : (y :: ys).length < 2 ^ 56)
    (hDone : (Movable64Sp3Array dst (y :: ys) ∗
              Movable64Sp3MovedArray src (y :: ys).length ∗ R) ⊢
      wpSortBlk onExit lt valid cmpMem cmpStack depth buffSize ab first buff xs 39 []) :
    (Movable64Sp3MovedArray dst (y :: ys).length ∗
     Movable64Sp3Array src (y :: ys) ∗
     R) ⊢
      wpSortBlk onExit lt valid cmpMem cmpStack depth buffSize ab first buff xs 32
        [.int .w64 dst, .int .w64 src, .int .w64 (src + BitVec.ofNat 64 (64 * (y :: ys).length))] := by
  induction ys generalizing dst src y R with
  | nil =>
    rw [List.length_singleton, mov64Sp3MovedArray_succ, mov64Sp3MovedArray_zero, sepConj_emp,
        mov64Sp3Array_singleton]
    unfold Movable64Sp3At wpSortBlk
    refine Entails.trans (sepConj_mono_left _ (mov64Sp3MovedAt_unpack dst)) ?_
    simp only [sepExists_sepConj_left]
    refine sepExists_elim fun dp0v => sepExists_elim fun dw2v => sepExists_elim fun dp3v =>
      sepExists_elim fun dp5v => sepExists_elim fun dw7v => ?_
    prog_enter; prog_steps
    rw [ptsToU64_pair24_assoc_v128 src]; prog_steps
    rw [ptsToU64_pair40_assoc_v128 src]; prog_steps
    prog_branch
    · rw [mov64Sp3Array_singleton, List.length_singleton,
          mov64Sp3MovedArray_succ, mov64Sp3MovedArray_zero, sepConj_emp] at hDone
      refine Entails.trans ?_ hDone
      ipm enter as [dw7, dc5, dp5, sc5, dc3, dp3, sc3, dw2, dc0, dp0, sc0, dpad, [sw2, sw7, spad], hR]
      ipm have [hD, hS] consuming [dw7, dc5, dp5, sc5, dc3, dp3, sc3, dw2, dc0, dp0, sc0, dpad, sw2, sw7, spad] by
        (mov64Sp3_repack_assign dst src y)
      ipm frame!
    · exfalso; simp at *
  | cons y' ys' ih =>
    have hLenNext : (y' :: ys').length < 2 ^ 56 := by simp at hLen ⊢; omega
    have hEndEq : src + BitVec.ofNat 64 (64 * (y :: y' :: ys').length) =
        (src + 64#64) + BitVec.ofNat 64 (64 * (y' :: ys').length) := by
      simpa [List.length_cons, Nat.add_comm] using
        (bv64_add_64_mul src 1 (y' :: ys').length).symm
    have hNe' : src + 64#64 ≠ (src + 64#64) + BitVec.ofNat 64 (64 * (y' :: ys').length) :=
      bv64_ne_add_64_mul (src + 64#64) (by simp) hLenNext
    rw [hEndEq, List.length_cons, Nat.add_comm (y' :: ys').length 1,
        mov64Sp3MovedArray_append, mov64Sp3MovedArray_succ, mov64Sp3MovedArray_zero, sepConj_emp,
        mov64Sp3Array_cons]
    unfold Movable64Sp3At wpSortBlk
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (mov64Sp3MovedAt_unpack dst))) ?_
    simp only [sepExists_sepConj_left]
    refine sepExists_elim fun dp0v => sepExists_elim fun dw2v => sepExists_elim fun dp3v =>
      sepExists_elim fun dp5v => sepExists_elim fun dw7v => ?_
    prog_enter; prog_steps
    rw [ptsToU64_pair24_assoc_v128 src]; prog_steps
    rw [ptsToU64_pair40_assoc_v128 src]; prog_steps
    prog_branch
    have hStep := ih (dst + 64#64) (src + 64#64) y'
      (Movable64Sp3At dst y ∗ Movable64Sp3MovedAt src ∗ R) hLenNext
      (by
        refine Entails.trans ?_ hDone
        rw [mov64Sp3Array_cons dst y (y' :: ys'),
            show (y :: y' :: ys').length = (y' :: ys').length + 1 from rfl,
            mov64Sp3MovedArray_succ]
        ipm enter as [a1, a2, [a3, a4, a5]]; ipm frame!)
    refine Entails.trans ?_ hStep
    ipm enter as [dw7, dc5, dp5, sc5, dc3, dp3, sc3, dw2, dc0, dp0, sc0, [dpad, hDstRest], [[sw2, sw7, spad], hSrcRest], hR]
    ipm have [hD, hS] consuming [dw7, dc5, dp5, sc5, dc3, dp3, sc3, dw2, dc0, dp0, sc0, dpad, sw2, sw7, spad] by
      (mov64Sp3_repack_assign dst src y)
    ipm frame!

/-- Right tail-copy entry (`blk 29`). -/
theorem wp_blk29_right_tail
    {onExit : ProcessOutcome → Prop}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp}
    {cmpStack depth buffSize : Nat}
    {ab : AllocaId → BitVec 64}
    {first buff : BitVec 64} {xs : List Movable64Sp3Val}
    (dst src : BitVec 64) (ys : List Movable64Sp3Val) (R : SepProp)
    (hLen : ys.length < 2 ^ 56)
    (hDone : (Movable64Sp3Array dst ys ∗ Movable64Sp3MovedArray src ys.length ∗ R) ⊢
      wpSortBlk onExit lt valid cmpMem cmpStack depth buffSize ab first buff xs 39 []) :
    (Movable64Sp3MovedArray dst ys.length ∗ Movable64Sp3Array src ys ∗ R) ⊢
      wpSortBlk onExit lt valid cmpMem cmpStack depth buffSize ab first buff xs 29
        [.int .w64 dst, .int .w64 src, .int .w64 (src + BitVec.ofNat 64 (64 * ys.length))] := by
  cases ys with
  | nil =>
    unfold wpSortBlk
    prog_enter; prog_steps_block
    prog_branch
    prog_steps_block
    simpa [Movable64Sp3Array, mov64Sp3MovedArray_zero] using hDone
  | cons y ys' =>
    have hNe : src ≠ src + BitVec.ofNat 64 (64 * (y :: ys').length) :=
      bv64_ne_add_64_mul src (by simp) hLen
    unfold wpSortBlk
    prog_enter; prog_steps_block
    prog_branch
    exact wp_blk32_right_tail_body dst src y ys' R hLen hDone

/-- Left tail-copy body loop (`blk 41 -> 43 -> 45 -> 40 -> 41 / 39`). -/
theorem wp_blk41_left_tail_body
    {onExit : ProcessOutcome → Prop}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp}
    {cmpStack depth buffSize : Nat}
    {ab : AllocaId → BitVec 64}
    {first buff : BitVec 64} {xs : List Movable64Sp3Val}
    (dst src : BitVec 64) (y : Movable64Sp3Val) (ys : List Movable64Sp3Val)
    (R : SepProp)
    (hLen : (y :: ys).length < 2 ^ 56)
    (hDone : (Movable64Sp3Array dst (y :: ys) ∗
              Movable64Sp3MovedArray src (y :: ys).length ∗ R) ⊢
      wpSortBlk onExit lt valid cmpMem cmpStack depth buffSize ab first buff xs 39 []) :
    (Movable64Sp3MovedArray dst (y :: ys).length ∗
     Movable64Sp3Array src (y :: ys) ∗
     R) ⊢
      wpSortBlk onExit lt valid cmpMem cmpStack depth buffSize ab first buff xs 41
        [.int .w64 dst, .int .w64 src, .int .w64 (src + BitVec.ofNat 64 (64 * (y :: ys).length))] := by
  induction ys generalizing dst src y R with
  | nil =>
    rw [List.length_singleton, mov64Sp3MovedArray_succ, mov64Sp3MovedArray_zero, sepConj_emp,
        mov64Sp3Array_singleton]
    unfold Movable64Sp3At wpSortBlk
    refine Entails.trans (sepConj_mono_left _ (mov64Sp3MovedAt_unpack dst)) ?_
    simp only [sepExists_sepConj_left]
    refine sepExists_elim fun dp0v => sepExists_elim fun dw2v => sepExists_elim fun dp3v =>
      sepExists_elim fun dp5v => sepExists_elim fun dw7v => ?_
    prog_enter; prog_steps
    rw [ptsToU64_pair24_assoc_v128 src]; prog_steps
    rw [ptsToU64_pair40_assoc_v128 src]; prog_steps
    prog_branch
    · rw [mov64Sp3Array_singleton, List.length_singleton,
          mov64Sp3MovedArray_succ, mov64Sp3MovedArray_zero, sepConj_emp] at hDone
      refine Entails.trans ?_ hDone
      ipm enter as [dw7, dc5, dp5, sc5, dc3, dp3, sc3, dw2, dc0, dp0, sc0, dpad, [sw2, sw7, spad], hR]
      ipm have [hD, hS] consuming [dw7, dc5, dp5, sc5, dc3, dp3, sc3, dw2, dc0, dp0, sc0, dpad, sw2, sw7, spad] by
        (mov64Sp3_repack_assign dst src y)
      ipm frame!
    · exfalso; simp at *
  | cons y' ys' ih =>
    have hLenNext : (y' :: ys').length < 2 ^ 56 := by simp at hLen ⊢; omega
    have hEndEq : src + BitVec.ofNat 64 (64 * (y :: y' :: ys').length) =
        (src + 64#64) + BitVec.ofNat 64 (64 * (y' :: ys').length) := by
      simpa [List.length_cons, Nat.add_comm] using
        (bv64_add_64_mul src 1 (y' :: ys').length).symm
    have hNe' : src + 64#64 ≠ (src + 64#64) + BitVec.ofNat 64 (64 * (y' :: ys').length) :=
      bv64_ne_add_64_mul (src + 64#64) (by simp) hLenNext
    rw [hEndEq, List.length_cons, Nat.add_comm (y' :: ys').length 1,
        mov64Sp3MovedArray_append, mov64Sp3MovedArray_succ, mov64Sp3MovedArray_zero, sepConj_emp,
        mov64Sp3Array_cons]
    unfold Movable64Sp3At wpSortBlk
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (mov64Sp3MovedAt_unpack dst))) ?_
    simp only [sepExists_sepConj_left]
    refine sepExists_elim fun dp0v => sepExists_elim fun dw2v => sepExists_elim fun dp3v =>
      sepExists_elim fun dp5v => sepExists_elim fun dw7v => ?_
    prog_enter; prog_steps
    rw [ptsToU64_pair24_assoc_v128 src]; prog_steps
    rw [ptsToU64_pair40_assoc_v128 src]; prog_steps
    prog_branch
    have hStep := ih (dst + 64#64) (src + 64#64) y'
      (Movable64Sp3At dst y ∗ Movable64Sp3MovedAt src ∗ R) hLenNext
      (by
        refine Entails.trans ?_ hDone
        rw [mov64Sp3Array_cons dst y (y' :: ys'),
            show (y :: y' :: ys').length = (y' :: ys').length + 1 from rfl,
            mov64Sp3MovedArray_succ]
        ipm enter as [a1, a2, [a3, a4, a5]]; ipm frame!)
    refine Entails.trans ?_ hStep
    ipm enter as [dw7, dc5, dp5, sc5, dc3, dp3, sc3, dw2, dc0, dp0, sc0, [dpad, hDstRest], [[sw2, sw7, spad], hSrcRest], hR]
    ipm have [hD, hS] consuming [dw7, dc5, dp5, sc5, dc3, dp3, sc3, dw2, dc0, dp0, sc0, dpad, sw2, sw7, spad] by
      (mov64Sp3_repack_assign dst src y)
    ipm frame!

/-- Left tail-copy entry (`blk 38`). -/
theorem wp_blk38_left_tail
    {onExit : ProcessOutcome → Prop}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp}
    {cmpStack depth buffSize : Nat}
    {ab : AllocaId → BitVec 64}
    {first buff : BitVec 64} {xs : List Movable64Sp3Val}
    (dst src : BitVec 64) (ys : List Movable64Sp3Val) (R : SepProp)
    (hLen : ys.length < 2 ^ 56)
    (hDone : (Movable64Sp3Array dst ys ∗ Movable64Sp3MovedArray src ys.length ∗ R) ⊢
      wpSortBlk onExit lt valid cmpMem cmpStack depth buffSize ab first buff xs 39 []) :
    (Movable64Sp3MovedArray dst ys.length ∗ Movable64Sp3Array src ys ∗ R) ⊢
      wpSortBlk onExit lt valid cmpMem cmpStack depth buffSize ab first buff xs 38
        [.int .w64 dst, .int .w64 src, .int .w64 (src + BitVec.ofNat 64 (64 * ys.length))] := by
  cases ys with
  | nil =>
    unfold wpSortBlk
    prog_enter; prog_steps_block
    prog_branch
    simpa [Movable64Sp3Array, mov64Sp3MovedArray_zero] using hDone
  | cons y ys' =>
    have hNe : src ≠ src + BitVec.ofNat 64 (64 * (y :: ys').length) :=
      bv64_ne_add_64_mul src (by simp) hLen
    unfold wpSortBlk
    prog_enter; prog_steps_block
    prog_branch
    exact wp_blk41_left_tail_body dst src y ys' R hLen hDone

/-! ## 5. Main Inlined Merge Loop (`blk 13 -> 14 -> (15..21 | 22..26..11) -> 12`) -/

/-- Main merge loop at `blk 13`: merges non-empty left suffix `x1 :: xs1` at `p1` and right suffix
    `ys2` at `p2` into moved-from `[dst, dst + 64 * (1 + xs1.length + ys2.length))`, leaving both
    input ranges moved-from and jumping to `blk 39`. -/
theorem wp_blk13_merge_loop
    {onExit : ProcessOutcome → Prop}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp}
    {cmpStack depth buffSize : Nat}
    {ab : AllocaId → BitVec 64}
    {first buff : BitVec 64} {xs : List Movable64Sp3Val}
    (n : Nat) :
    ∀ (dst p1 p2 : BitVec 64) (x1 : Movable64Sp3Val)
      (xs1 ys2 : List Movable64Sp3Val) (R : SepProp),
      (x1 :: xs1).length + ys2.length = n →
      n < 2 ^ 56 →
      (∀ z ∈ x1 :: xs1, valid z) →
      (∀ z ∈ ys2, valid z) →
      ((Movable64Sp3Array dst (stableMerge lt (x1 :: xs1) ys2) ∗
        Movable64Sp3MovedArray p1 (x1 :: xs1).length ∗
        Movable64Sp3MovedArray p2 ys2.length ∗
        cmpMem ∗ R) ⊢
        wpSortBlk onExit lt valid cmpMem cmpStack depth buffSize ab first buff xs 39 []) →
      (Movable64Sp3MovedArray dst n ∗
       Movable64Sp3Array p1 (x1 :: xs1) ∗
       Movable64Sp3Array p2 ys2 ∗
       cmpMem ∗ R) ⊢
        wpSortBlk onExit lt valid cmpMem cmpStack depth buffSize ab first buff xs 13
          [.int .w64 dst, .int .w64 p2, .int .w64 p1,
           .int .w64 (p2 + BitVec.ofNat 64 (64 * ys2.length)),
           .int .w64 (p1 + BitVec.ofNat 64 (64 * (x1 :: xs1).length))] := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro dst p1 p2 x1 xs1 ys2 R hSum hNlt hVal1 hVal2 hDone
    cases ys2 with
    | nil =>
      have hSum1 : (x1 :: xs1).length = n := by simpa using hSum
      unfold wpSortBlk
      prog_enter; prog_steps_block
      prog_branch
      rw [← hSum1]
      have hLeft := wp_blk38_left_tail (onExit := onExit) (lt := lt) (valid := valid)
        (cmpMem := cmpMem) (cmpStack := cmpStack) (depth := depth) (buffSize := buffSize)
        (ab := ab) (first := first) (buff := buff) (xs := xs)
        dst p1 (x1 :: xs1) (cmpMem ∗ R) (by omega)
        (by
          refine Entails.trans ?_ hDone
          rw [stableMerge_nil_right, List.length_nil, mov64Sp3MovedArray_zero]
          ipm enter as [a1, a2, [a3, a4]]; ipm frame!)
      refine Entails.trans ?_ hLeft
      simp only [Movable64Sp3Array]
      ipm enter as [a1, a2, a3, a4, a5]; ipm frame!
    | cons y2 xs2 =>
      have hNe2 : p2 ≠ p2 + BitVec.ofNat 64 (64 * (y2 :: xs2).length) :=
        bv64_ne_add_64_mul p2 (by simp) (by simp at hSum ⊢; omega)
      unfold wpSortBlk
      prog_enter; prog_steps_block
      prog_branch
      · prog_enter; prog_steps_block
        have hCall0 : (stableSortEnvCtx lt valid cmpMem cmpStack depth buffSize ab).calls 0 1
            (movable64Sp3CmpV4Spec 1 lt valid cmpMem cmpStack y2 x1) :=
          Or.inl ⟨rfl, rfl, y2, x1, rfl⟩
        refine wpOps_call_mkV4GprSpec_ret64_erased
          (F := Movable64Sp3MovedArray dst n ∗
                Movable64Sp3Array (p1 + 64#64) xs1 ∗
                Movable64Sp3Array (p2 + 64#64) xs2 ∗ R)
          (argBvs := [p2, p1]) hCall0 (by rfl) rfl ?_ ?_
        · dsimp only [movable64Sp3CmpSpec, CallSpec.fn2, CallSpec.a64, CallSpec.listGetD,
            AbiVal.as64, List.map]
          rw [mov64Sp3Array_cons p1 x1 xs1, mov64Sp3Array_cons p2 y2 xs2]
          ipm enter as [hDst, [hX1, hXs1], [hY2, hXs2], hCmp, hR]
          ipm goal split left [hY2, hX1, hCmp]
          · ipm goal split
            · exact ⟨hVal2 y2 (List.mem_cons_self ..), hVal1 x1 (List.mem_cons_self ..)⟩
            · ipm frame!
          · ipm frame!
        · intro r0
          dsimp only [movable64Sp3CmpSpec, CallSpec.fn2, CallSpec.a64, CallSpec.listGetD,
            AbiVal.as64, List.map]
          rw [sepConj_assoc]
          refine pure_sepConj_elim_left fun hCmpRes => ?_
          have hBit : ((r0 &&& 1#64) == 0#64) = !(lt y2 x1) := by
            rw [bv64_and1_eq0_iff_lsb0, hCmpRes]
          prog_steps_block
          rw [hBit]
          prog_branch
          · -- `lt y2 x1 = false`: `blk 22 -> 24 -> 26 -> 11 -> 12` (move `x1` from `p1` to `dst`)
            rename_i hNotLt
            have hLtF : lt y2 x1 = false := by simpa using hNotLt
            have hNpos : 1 ≤ n := by simp at hSum; omega
            have hDstSplit : Movable64Sp3MovedArray dst n =
                (Movable64Sp3MovedAt dst ∗ Movable64Sp3MovedArray (dst + 64#64) (n - 1)) := by
              have h := mov64Sp3MovedArray_succ dst (n - 1)
              rwa [Nat.sub_add_cancel hNpos] at h
            rw [hDstSplit]
            refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_left _ (mov64Sp3MovedAt_unpack dst)))) ?_
            simp only [sepExists_sepConj_left, sepExists_sepConj_right]
            refine sepExists_elim fun dp0v => sepExists_elim fun dw2v => sepExists_elim fun dp3v =>
              sepExists_elim fun dp5v => sepExists_elim fun dw7v => ?_
            unfold Movable64Sp3At
            prog_enter; prog_steps
            rw [ptsToU64_pair24_assoc_v128 p1]; prog_steps
            rw [ptsToU64_pair40_assoc_v128 p1]; prog_steps
            cases xs1 with
            | nil =>
              have hEnd1 : p1 + BitVec.ofNat 64 (64 * [x1].length) = p1 + 64#64 := by simp
              rw [hEnd1]; simp only [beq_self_eq_true, ↓reduceIte]
              have hRight := wp_blk29_right_tail (onExit := onExit) (lt := lt) (valid := valid)
                (cmpMem := cmpMem) (cmpStack := cmpStack) (depth := depth) (buffSize := buffSize)
                (ab := ab) (first := first) (buff := buff) (xs := xs)
                (dst + 64#64) p2 (y2 :: xs2)
                (Movable64Sp3At dst x1 ∗ Movable64Sp3MovedAt p1 ∗ cmpMem ∗ R)
                (by simp at hSum ⊢; omega)
                (by
                  refine Entails.trans ?_ hDone
                  simp only [stableMerge, hLtF, Bool.false_eq_true, ↓reduceIte,
                    stableMerge_nil_left, mov64Sp3Array_cons, List.length_singleton,
                    mov64Sp3MovedArray_succ, mov64Sp3MovedArray_zero, sepConj_emp]
                  ipm enter as [a1, a2, [a3, a4, a5, a6]]; ipm frame!)
              refine Entails.trans ?_ hRight
              have hN1 : n - 1 = (y2 :: xs2).length := by simp at hSum ⊢; omega
              rw [hN1, mov64Sp3Array_cons p2 y2 xs2, mov64Sp3Array_nil]
              ipm enter as [dw7, dc5, dp5, sc5, dc3, dp3, sc3, dw2, dc0, dp0, sc0,
                [hY2, [sw2, sw7, spad], hCmp], [[dpad, hDstRest], hXs1Nil, hXs2, hR]]
              ipm have [hD, hS] consuming [dw7, dc5, dp5, sc5, dc3, dp3, sc3, dw2, dc0, dp0, sc0, dpad, sw2, sw7, spad] by
                (mov64Sp3_repack_assign dst p1 x1)
              unfold Movable64Sp3At; ipm frame!
            | cons x1' xs1' =>
              have hEnd1 : p1 + BitVec.ofNat 64 (64 * (x1 :: x1' :: xs1').length) =
                  (p1 + 64#64) + BitVec.ofNat 64 (64 * (x1' :: xs1').length) := by
                simpa [List.length_cons, Nat.add_comm] using
                  (bv64_add_64_mul p1 1 (x1' :: xs1').length).symm
              have hNe1 : p1 + 64#64 ≠ (p1 + 64#64) + BitVec.ofNat 64 (64 * (x1' :: xs1').length) :=
                bv64_ne_add_64_mul (p1 + 64#64) (by simp) (by simp at hSum ⊢; omega)
              rw [hEnd1, beq_eq_false_iff_ne.mpr hNe1]; simp only [Bool.false_eq_true, ↓reduceIte]
              have hRec := ih (n - 1) (by omega)
                (dst + 64#64) (p1 + 64#64) p2 x1' xs1' (y2 :: xs2)
                (Movable64Sp3At dst x1 ∗ Movable64Sp3MovedAt p1 ∗ R)
                (by simp at hSum ⊢; omega) (by omega)
                (fun z hz => hVal1 z (List.mem_cons_of_mem x1 hz)) hVal2
                (by
                  refine Entails.trans ?_ hDone
                  simp only [stableMerge, hLtF, Bool.false_eq_true, ↓reduceIte]
                  rw [mov64Sp3Array_cons dst x1 _,
                      show (x1 :: x1' :: xs1').length = (x1' :: xs1').length + 1 from rfl,
                      mov64Sp3MovedArray_succ]
                  ipm enter as [a1, a2, a3, a4, [a5, a6, a7]]; ipm frame!)
              refine Entails.trans ?_ hRec
              rw [mov64Sp3Array_cons p2 y2 xs2]
              ipm enter as [dw7, dc5, dp5, sc5, dc3, dp3, sc3, dw2, dc0, dp0, sc0,
                [hY2, [sw2, sw7, spad], hCmp], [[dpad, hDstRest], hXs1, hXs2, hR]]
              ipm have [hD, hS] consuming [dw7, dc5, dp5, sc5, dc3, dp3, sc3, dw2, dc0, dp0, sc0, dpad, sw2, sw7, spad] by
                (mov64Sp3_repack_assign dst p1 x1)
              unfold Movable64Sp3At; ipm frame!
          · -- `lt y2 x1 = true`: `blk 15 -> 17 -> 19 -> 21 -> 12` (move `y2` from `p2` to `dst`)
            rename_i hLtRaw
            have hLtT : lt y2 x1 = true := by
              cases h : lt y2 x1
              · exfalso; simp [h] at hLtRaw
              · rfl
            have hNpos : 1 ≤ n := by simp at hSum; omega
            have hDstSplit : Movable64Sp3MovedArray dst n =
                (Movable64Sp3MovedAt dst ∗ Movable64Sp3MovedArray (dst + 64#64) (n - 1)) := by
              have h := mov64Sp3MovedArray_succ dst (n - 1)
              rwa [Nat.sub_add_cancel hNpos] at h
            have hNe1 : p1 ≠ p1 + BitVec.ofNat 64 (64 * (x1 :: xs1).length) :=
              bv64_ne_add_64_mul p1 (by simp) (by simp at hSum ⊢; omega)
            rw [hDstSplit]
            refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_left _ (mov64Sp3MovedAt_unpack dst)))) ?_
            simp only [sepExists_sepConj_left, sepExists_sepConj_right]
            refine sepExists_elim fun dp0v => sepExists_elim fun dw2v => sepExists_elim fun dp3v =>
              sepExists_elim fun dp5v => sepExists_elim fun dw7v => ?_
            unfold Movable64Sp3At
            prog_enter; prog_steps
            rw [ptsToU64_pair24_assoc_v128 p2]; prog_steps
            rw [ptsToU64_pair40_assoc_v128 p2]; prog_steps
            rw [beq_eq_false_iff_ne.mpr hNe1]; simp only [Bool.false_eq_true, ↓reduceIte]
            have hEnd2 : p2 + BitVec.ofNat 64 (64 * (y2 :: xs2).length) =
                (p2 + 64#64) + BitVec.ofNat 64 (64 * xs2.length) := by
              simpa [List.length_cons, Nat.add_comm] using
                (bv64_add_64_mul p2 1 xs2.length).symm
            rw [hEnd2]
            have hRec := ih (n - 1) (by omega)
              (dst + 64#64) p1 (p2 + 64#64) x1 xs1 xs2
              (Movable64Sp3At dst y2 ∗ Movable64Sp3MovedAt p2 ∗ R)
              (by simp at hSum ⊢; omega) (by omega) hVal1
              (fun z hz => hVal2 z (List.mem_cons_of_mem y2 hz))
              (by
                refine Entails.trans ?_ hDone
                simp only [stableMerge, hLtT, ↓reduceIte]
                rw [mov64Sp3Array_cons dst y2 _,
                    show (y2 :: xs2).length = xs2.length + 1 from rfl,
                    mov64Sp3MovedArray_succ]
                ipm enter as [a1, a2, a3, a4, [a5, a6, a7]]; ipm frame!)
            refine Entails.trans ?_ hRec
            rw [mov64Sp3Array_cons p1 x1 xs1]
            ipm enter as [dw7, dc5, dp5, sc5, dc3, dp3, sc3, dw2, dc0, dp0, sc0,
              [[sw2, sw7, spad], hX1, hCmp], [[dpad, hDstRest], hXs1, hXs2, hR]]
            ipm have [hD, hS] consuming [dw7, dc5, dp5, sc5, dc3, dp3, sc3, dw2, dc0, dp0, sc0, dpad, sw2, sw7, spad] by
              (mov64Sp3_repack_assign dst p2 y2)
            unfold Movable64Sp3At; ipm frame!

/-! ## 6. Main Function Body `wp_stdStableSortMov64Sp3` -/

/-- Full ProofLib V5 Tier-0 `wpFnTerm` proof for `stdStableSortMov64Sp3_l2`. -/
theorem wp_stdStableSortMov64Sp3
    {onExit : ProcessOutcome → Prop}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    (hord : StrictWeakOrder lt)
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp}
    {cmpStack depth buffSize : Nat}
    {xs : List Movable64Sp3Val}
    (args : List Val) (ab : AllocaId → BitVec 64) :
    ((V4CallSpec.ofCallSpecExact 0 5 0
        (stdStableSortMov64Sp3Spec lt valid cmpMem cmpStack depth buffSize xs)).pre args ∗
      allocaRes stdStableSortMov64Sp3_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased
        (stableSortEnvCtx lt valid cmpMem cmpStack depth buffSize ab)
        { tlsBase := 0#64 } stdStableSortMov64Sp3_l2 ab
        (fun rets => |==> (allocaRes stdStableSortMov64Sp3_l2.allocas ab ∗
          (V4CallSpec.ofCallSpecExact 0 5 0
            (stdStableSortMov64Sp3Spec lt valid cmpMem cmpStack depth buffSize xs)).post args rets))
        (fun rets => |==>
          (V4CallSpec.ofCallSpecExact 0 5 0
            (stdStableSortMov64Sp3Spec lt valid cmpMem cmpStack depth buffSize xs)).post args rets)
        (fun o _ => onExit o) args := by
  dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdStableSortMov64Sp3Spec, CallSpec.fn5_void]
  refine matchGprList_sep_elim (n := 5) args _ _
    (fun a => wpFnTerm arm64V4Arch .erased
      (stableSortEnvCtx lt valid cmpMem cmpStack depth buffSize ab)
      { tlsBase := 0#64 } stdStableSortMov64Sp3_l2 ab
      (fun rets => |==> (allocaRes stdStableSortMov64Sp3_l2.allocas ab ∗
        matchGprList 5 a fun xs_1 => matchGprList 0 rets fun _ =>
          Movable64Sp3Array (CallSpec.a64 (xs_1.map AbiVal.gpr) 0) (stableSort lt xs) ∗
          ptsToUninit (CallSpec.a64 (xs_1.map AbiVal.gpr) 3) (64 * buffSize) ∗ cmpMem))
      (fun rets => |==> (matchGprList 5 a fun xs_1 => matchGprList 0 rets fun _ =>
          Movable64Sp3Array (CallSpec.a64 (xs_1.map AbiVal.gpr) 0) (stableSort lt xs) ∗
          ptsToUninit (CallSpec.a64 (xs_1.map AbiVal.gpr) 3) (64 * buffSize) ∗ cmpMem))
      (fun o _ => onExit o) a)
    fun argBvs hArgLen => ?_
  rcases argBvs with _ | ⟨first, _ | ⟨last, _ | ⟨lenArg, _ | ⟨buff, _ | ⟨buffSizeArg, _ | _⟩⟩⟩⟩⟩
  all_goals try (simp at hArgLen)
  dsimp only [CallSpec.a64, CallSpec.listGetD, AbiVal.as64, List.map, matchGprList]
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hLast, hLenArg, hBuffArg, hLenLt, hBuffLt, hDepth, hBuffOk, hValid⟩ => ?_
  subst hLast; subst hLenArg; subst hBuffArg
  have hSplit96 : ptsToUninit (ab 0) 96 =
      (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
       ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
       ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
       ptsToUninit (ab 0 + 48#64) 48) := by
    rw [← sepConj_assoc, ← ptsToUninit_add (addr := ab 0) (m := 8) (n := 8) (by omega),
        ← sepConj_assoc, ← ptsToUninit_add (addr := ab 0) (m := 16) (n := 8) (by omega),
        ← sepConj_assoc, ← ptsToUninit_add (addr := ab 0) (m := 24) (n := 8) (by omega),
        ← sepConj_assoc, ← ptsToUninit_add (addr := ab 0) (m := 32) (n := 8) (by omega),
        ← sepConj_assoc, ← ptsToUninit_add (addr := ab 0) (m := 40) (n := 8) (by omega),
        ← ptsToUninit_add (addr := ab 0) (m := 48) (n := 48) (by omega)]
  have hSplit16 : ptsToUninit (ab 0) 16 =
      (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8) :=
    ptsToUninit_add (addr := ab 0) (m := 8) (n := 8) (by omega)
  have hSplit64 : ptsToUninit (ab 0 + 32#64) 64 =
      (ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
       ptsToUninit (ab 0 + 48#64) 48) := by
    have h48 : (ab 0 + 32#64) + 16#64 = ab 0 + 48#64 := by bv_omega
    rw [← sepConj_assoc, ← bv64_add_off_add8 (ab 0) 32 40 (by omega),
        ← ptsToUninit_add (addr := ab 0 + 32#64) (m := 8) (n := 8) (by omega),
        ← h48, ← ptsToUninit_add (addr := ab 0 + 32#64) (m := 16) (n := 48) (by omega)]
  conv =>
    lhs
    rw [stdStableSortMov64Sp3_l2_allocas]
    unfold allocaRes allocaResAux
    simp only [allocaResAux, sepConj_emp]
    rw [hSplit96]
  refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hAbBound => ?_
  prog_enter
  prog_steps_block
  by_cases hLt2 : xs.length < 2
  · -- Case 1: `xs.length < 2` (`0` or `1` elements) -> `blk 1`
    have hGe2F : BitVec.ult (BitVec.ofNat 64 xs.length) 2#64 = true := by
      simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show xs.length < 2 ^ 64 by omega)]
      omega
    prog_branch
    prog_steps_block
    dsimp only [matchGprList]
    have hSortEq : stableSort lt xs = xs := by
      rcases xs with _ | ⟨a, _ | _⟩
      · rfl
      · rfl
      · simp only [List.length_cons] at hLt2; omega
    rw [hSortEq]
    have hEnc64 : ∀ v : BitVec 64, Val.encodeLE .w64 (.int .w64 v) = leBytes64 v := fun _ => rfl
    simp only [hEnc64]
    ipm enter as [h24, h16, [h0, h8, h32, h40, h48], [hArr, hBuf, hCmp]]
    ipm update hFrame consuming [h0, h8, h16, h24, h32, h40, h48] by
      (tail_frame_reclaim_7 ab (first + BitVec.ofNat 64 (64 * xs.length)) first hAbBound)
    ipm update intro; ipm frame!
  · -- `xs.length ≥ 2`: enter `blk 2`
    have hGe2T : BitVec.ult (BitVec.ofNat 64 xs.length) 2#64 = false := by
      simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show xs.length < 2 ^ 64 by omega)]
      omega
    prog_branch
    · prog_enter; prog_steps_block
      by_cases hEq2 : xs.length = 2
      · -- Case 2: `xs.length = 2` (`xs = [a, b]`) -> `blk 3`
        rcases xs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
        all_goals try (simp at hEq2)
        prog_branch
        prog_enter; prog_steps_block
        have hSub64 : first + 128#64 - 64#64 = first + 64#64 := by bv_omega
        have hSub64' : first + BitVec.ofNat 64 (64 * [a, b].length) - 64#64 = first + 64#64 :=
          hSub64
        have hEnc64 : ∀ v : BitVec 64, Val.encodeLE .w64 (.int .w64 v) = leBytes64 v := fun _ => rfl
        have hCall0 : (stableSortEnvCtx lt valid cmpMem cmpStack depth buffSize ab).calls 0 1
            (movable64Sp3CmpV4Spec 1 lt valid cmpMem cmpStack b a) :=
          Or.inl ⟨rfl, rfl, b, a, rfl⟩
        refine wpOps_call_mkV4GprSpec_ret64_erased
          (F := ptsToU64 (ab 0 + 16#64) .full (first + 64#64) ∗
                ptsToU64 (ab 0 + 24#64) .full first ∗
                ptsToUninit buff (64 * buffSize) ∗
                ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
                ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
                ptsToUninit (ab 0 + 48#64) 48)
          (argBvs := [first + 64#64, first]) hCall0
          (by simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
                List.getElem?_cons_succ, Option.getD_some, hSub64']) rfl ?_ ?_
        · dsimp only [movable64Sp3CmpSpec, CallSpec.fn2, CallSpec.a64, CallSpec.listGetD,
            AbiVal.as64, List.map]
          rw [mov64Sp3Array_cons, mov64Sp3Array_singleton, hSub64']
          simp only [hEnc64]
          ipm enter as [h16, h24, [h0, h8, h32, h40, h48], [[hA, hB], hBuf, hCmp]]
          ipm goal split left [hB, hA, hCmp]
          · ipm goal split
            · exact ⟨hValid b (by simp), hValid a (by simp)⟩
            · ipm frame!
          · unfold ptsToU64; ipm frame!
        · intro r0
          dsimp only [movable64Sp3CmpSpec, CallSpec.fn2, CallSpec.a64, CallSpec.listGetD,
            AbiVal.as64, List.map]
          rw [sepConj_assoc]
          refine pure_sepConj_elim_left fun hCmpRes => ?_
          have hBit : ((r0 &&& 1#64) == 0#64) = !(lt b a) := by
            rw [bv64_and1_eq0_iff_lsb0, hCmpRes]
          prog_steps_block
          rw [hBit]
          prog_branch
          · -- `lt b a = false`: return `[a, b]`
            rename_i hNotLt
            have hLtF : lt b a = false := by simpa using hNotLt
            prog_steps_block
            dsimp only [matchGprList]
            have hSortEq : stableSort lt [a, b] = [a, b] := by
              rw [stableSort_pair, hLtF]; rfl
            rw [hSortEq, mov64Sp3Array_cons, mov64Sp3Array_singleton]
            ipm enter as [[hB, hA, hCmp], [h16, h24, hBuf, h0, h8, h32, h40, h48]]
            ipm update hFrame consuming [h0, h8, h16, h24, h32, h40, h48] by
              (tail_frame_reclaim_7 ab (first + 64#64) first hAbBound)
            ipm update intro; ipm frame!
          · -- `lt b a = true`: `blk 4` calls `iter_swap(ab 0 + 24, ab 0 + 16)`
            rename_i hLtRaw
            have hLtT : lt b a = true := by
              cases h : lt b a
              · exfalso; simp [h] at hLtRaw
              · rfl
            prog_enter; prog_steps_block
            have hCall1 : (stableSortEnvCtx lt valid cmpMem cmpStack depth buffSize ab).calls 1 2
                (V4CallSpec.ofCallSpecExact 2 2 0
                  (stdIterSwapMov64Sp3Spec .full .full first (first + 64#64) a b)) :=
              Or.inr (Or.inl ⟨rfl, rfl, first, first + 64#64, a, b, rfl⟩)
            refine wpOps_call_mkV4GprSpec_void_erased
              (F := cmpMem ∗ ptsToUninit buff (64 * buffSize) ∗
                    ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
                    ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
                    ptsToUninit (ab 0 + 48#64) 48)
              (argBvs := [ab 0 + 24#64, ab 0 + 16#64]) hCall1 (by rfl) rfl ?_ ?_
            · dsimp only [stdIterSwapMov64Sp3Spec, CallSpec.fn2_void, CallSpec.a64,
                CallSpec.listGetD, AbiVal.as64, List.map]
              ipm enter as [[hB, hA, hCmp], [h16, h24, hBuf, h0, h8, h32, h40, h48]]
              ipm frame!
            · dsimp only [stdIterSwapMov64Sp3Spec, CallSpec.fn2_void, CallSpec.a64,
                CallSpec.listGetD, AbiVal.as64, List.map]
              prog_steps_block
              dsimp only [matchGprList]
              have hSortEq : stableSort lt [a, b] = [b, a] := by
                rw [stableSort_pair, hLtT]; rfl
              rw [hSortEq, mov64Sp3Array_cons, mov64Sp3Array_singleton]
              ipm enter as [[h24, h16, hFirst, hSecond], [hCmp, hBuf, h0, h8, h32, h40, h48]]
              ipm update hFrame consuming [h0, h8, h16, h24, h32, h40, h48] by
                (tail_frame_reclaim_7 ab (first + 64#64) first hAbBound)
              ipm update intro; ipm frame!
      · -- Case 3: `xs.length ≥ 3` -> `blk 5 -> blk 6`
        have hGe3 : 3 ≤ xs.length := by omega
        have hDepthPos : 0 < depth := by
          cases depth with
          | zero => simp at hDepth; omega
          | succ _ => omega
        obtain ⟨d', rfl⟩ : ∃ d', depth = d' + 1 := ⟨depth - 1, by omega⟩
        have hNe2 : (BitVec.ofNat 64 xs.length == 2#64) = false := by
          rw [beq_eq_false_iff_ne]
          intro hEq
          have hNat := congrArg BitVec.toNat hEq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show xs.length < 2 ^ 64 by omega)] at hNat
          have h2 : (2#64).toNat = 2 := rfl
          omega
        prog_branch
        · prog_enter; prog_steps_block
          have hPosS : BitVec.sle (BitVec.ofNat 64 xs.length) 0#64 = false := by
            rw [BitVec.sle_eq_decide]
            have htoInt : (BitVec.ofNat 64 xs.length).toInt = (xs.length : Int) := by
              rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (show xs.length < 2 ^ 64 by omega)]
              simp [show 2 * xs.length < 2 ^ 64 by omega]
            rw [htoInt]; exact decide_eq_false (by have h0i : (0#64).toInt = 0 := rfl; rw [h0i]; omega)
          prog_branch
          · -- Enter `blk 6`: `l2 = xs.length / 2`, compare `xs.length <=s buffSize`
            prog_enter; prog_steps_block
            let l2 : Nat := xs.length / 2
            have hl2Le : l2 ≤ xs.length := Nat.div_le_self _ _
            have hl2Pos : 1 ≤ l2 := by omega
            have hl2Pow : l2 ≤ 2 ^ d' := by
              have : 2 ^ (d' + 1) = 2 * 2 ^ d' := by rw [Nat.pow_succ]; omega
              dsimp only [l2]; omega
            have hrPow : xs.length - l2 ≤ 2 ^ d' := by
              have : 2 ^ (d' + 1) = 2 * 2 ^ d' := by rw [Nat.pow_succ]; omega
              dsimp only [l2]; omega
            have hMidEq : (first + BitVec.ofNat 64 (64 * l2)) + BitVec.ofNat 64 (64 * (xs.length - l2)) =
                first + BitVec.ofNat 64 (64 * xs.length) := by
              rw [bv64_add_64_mul, Nat.add_sub_cancel' hl2Le]
            have hSleIff : BitVec.sle (BitVec.ofNat 64 xs.length) (BitVec.ofNat 64 buffSize) =
                decide (xs.length ≤ buffSize) := by
              rw [BitVec.sle_eq_decide]
              have h1 : (BitVec.ofNat 64 xs.length).toInt = (xs.length : Int) := by
                rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (show xs.length < 2 ^ 64 by omega)]
                simp [show 2 * xs.length < 2 ^ 64 by omega]
              have h2 : (BitVec.ofNat 64 buffSize).toInt = (buffSize : Int) := by
                rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (show buffSize < 2 ^ 64 by omega)]
                simp [show 2 * buffSize < 2 ^ 64 by omega]
              simp [h1, h2]
            rw [hSleIff]
            by_cases hBuffEnough : xs.length ≤ buffSize
            · -- Case 3b: `xs.length ≤ buffSize` (buffered merge sort -> `blk 9`)
              prog_branch
              · prog_enter; prog_steps_block
                have hShr : BitVec.ofNat 64 xs.length >>> (1 : Nat) = BitVec.ofNat 64 l2 :=
                  bv64_ushr1_ofNat xs.length (by omega)
                have hShl : BitVec.ofNat 64 l2 <<< (6 : Nat) = BitVec.ofNat 64 (64 * l2) :=
                  bv64_mul_64_eq_shl6 l2
                have hEnc64 : ∀ v : BitVec 64, Val.encodeLE .w64 (.int .w64 v) = leBytes64 v := fun _ => rfl
                have hBuffPos : 0 < buffSize := by omega
                have ⟨hBuffNzNat, hBuffFit⟩ := hBuffOk hBuffPos
                have hBuffNz : buff ≠ 0#64 := by
                  intro h0; subst h0; simp at hBuffNzNat
                -- First `__stable_sort_move` call on `xs.take l2`
                have hCall4L : (stableSortEnvCtx lt valid cmpMem cmpStack (d' + 1) buffSize ab).calls 4 4
                    (V4CallSpec.ofCallSpecExact 4 4 0
                      (stdStableSortMoveMov64Sp3Spec lt valid cmpMem cmpStack d' (xs.take l2))) :=
                  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, d', xs.take l2, by omega, rfl⟩))))
                conv =>
                  lhs
                  rw [mov64Sp3Array_split_at first xs l2 hl2Le,
                      ptsToUninit_mov64Sp3_split_at buff xs.length buffSize hBuffEnough (by omega),
                      ptsToUninit_mov64Sp3_split_at buff l2 xs.length hl2Le (by omega)]
                refine wpOps_call_mkV4GprSpec_void_erased
                  (F := ptsToU64 (ab 0 + 32#64) .full buff ∗
                        ptsToU64 (ab 0 + 40#64) .full (ab 0 + 8#64) ∗
                        ptsToU64 (ab 0 + 8#64) .full 0#64 ∗
                        ptsToU64 (ab 0 + 24#64) .full first ∗
                        ptsToU64 (ab 0 + 16#64) .full (first + BitVec.ofNat 64 (64 * xs.length)) ∗
                        Movable64Sp3Array (first + BitVec.ofNat 64 (64 * l2)) (xs.drop l2) ∗
                        ptsToUninit (buff + BitVec.ofNat 64 (64 * l2)) (64 * (xs.length - l2)) ∗
                        ptsToUninit (buff + BitVec.ofNat 64 (64 * xs.length)) (64 * (buffSize - xs.length)) ∗
                        ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 48#64) 48)
                  (argBvs := [first, first + BitVec.ofNat 64 (64 * l2), BitVec.ofNat 64 l2, buff])
                  hCall4L
                  (by simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
                        List.getElem?_cons_succ, Option.getD_some, hShr, hShl, BitVec.add_comm]) rfl ?_ ?_
                · dsimp only [stdStableSortMoveMov64Sp3Spec, CallSpec.fn4_void, CallSpec.a64,
                    CallSpec.listGetD, AbiVal.as64, List.map]
                  have hTakeLen : (xs.take l2).length = l2 := by simp [Nat.min_eq_left hl2Le]
                  simp only [hEnc64]
                  ipm enter as [h40, h32, h8, h24, h16, [h0, h48], [[hArrL, hArrR], [[hBufL, hBufR], hBufTail], hCmp]]
                  ipm goal split left [hArrL, hBufL, hCmp]
                  · ipm goal split
                    · rw [hTakeLen]
                      exact ⟨rfl, rfl, by omega, hl2Pow, fun _ => ⟨hBuffNzNat, by omega⟩,
                        fun z hz => hValid z (List.mem_of_mem_take hz)⟩
                    · rw [hTakeLen]; ipm frame!
                  · unfold ptsToU64; ipm frame!
                · dsimp only [stdStableSortMoveMov64Sp3Spec, CallSpec.fn4_void, CallSpec.a64,
                    CallSpec.listGetD, AbiVal.as64, List.map]
                  have hTakeLen : (xs.take l2).length = l2 := by simp [Nat.min_eq_left hl2Le]
                  rw [hTakeLen]
                  prog_steps_block
                  -- Second `__stable_sort_move` call on `xs.drop l2`
                  have hCall4R : (stableSortEnvCtx lt valid cmpMem cmpStack (d' + 1) buffSize ab).calls 4 4
                      (V4CallSpec.ofCallSpecExact 4 4 0
                        (stdStableSortMoveMov64Sp3Spec lt valid cmpMem cmpStack d' (xs.drop l2))) :=
                    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, d', xs.drop l2, by omega, rfl⟩))))
                  have hSubL2 : BitVec.ofNat 64 xs.length - BitVec.ofNat 64 l2 =
                      BitVec.ofNat 64 (xs.length - l2) := bv64_sub_ofNat_le xs.length l2 hl2Le (by omega)
                  have hBuffR_toNat : (buff + BitVec.ofNat 64 (64 * l2)).toNat = buff.toNat + 64 * l2 := by
                    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                        Nat.mod_eq_of_lt (show 64 * l2 < 2 ^ 64 by omega),
                        Nat.mod_eq_of_lt (by omega)]
                  refine wpOps_call_mkV4GprSpec_void_erased
                    (F := ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 l2) ∗
                          Movable64Sp3MovedArray first l2 ∗
                          Movable64Sp3Array buff (stableSort lt (xs.take l2)) ∗
                          ptsToU64 (ab 0 + 32#64) .full buff ∗
                          ptsToU64 (ab 0 + 40#64) .full (ab 0 + 8#64) ∗
                          ptsToU64 (ab 0 + 24#64) .full first ∗
                          ptsToU64 (ab 0 + 16#64) .full (first + BitVec.ofNat 64 (64 * xs.length)) ∗
                          ptsToUninit (buff + BitVec.ofNat 64 (64 * xs.length)) (64 * (buffSize - xs.length)) ∗
                          ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 48#64) 48)
                    (argBvs := [first + BitVec.ofNat 64 (64 * l2),
                                first + BitVec.ofNat 64 (64 * xs.length),
                                BitVec.ofNat 64 (xs.length - l2),
                                buff + BitVec.ofNat 64 (64 * l2)])
                    hCall4R
                    (by simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
                          List.getElem?_cons_succ, Option.getD_some, hShr, hShl, hSubL2,
                          BitVec.add_comm (BitVec.ofNat 64 (64 * l2)) first]) rfl ?_ ?_
                  · dsimp only [stdStableSortMoveMov64Sp3Spec, CallSpec.fn4_void, CallSpec.a64,
                      CallSpec.listGetD, AbiVal.as64, List.map]
                    have hDropLen : (xs.drop l2).length = xs.length - l2 := List.length_drop ..
                    rw [hShr]
                    simp only [hEnc64]
                    ipm enter as [h8, [hMovL, hSortL, hCmp], [h32, h40, h24, h16, hArrR, hBufR, hBufTail, h0, h48]]
                    ipm goal split left [hArrR, hBufR, hCmp]
                    · ipm goal split
                      · rw [hDropLen]
                        exact ⟨hMidEq.symm, rfl, by omega, hrPow,
                          fun _ => ⟨by omega, by omega⟩,
                          fun z hz => hValid z (List.mem_of_mem_drop hz)⟩
                      · rw [hDropLen]; ipm frame!
                    · unfold ptsToU64; ipm frame!
                  · dsimp only [stdStableSortMoveMov64Sp3Spec, CallSpec.fn4_void, CallSpec.a64,
                      CallSpec.listGetD, AbiVal.as64, List.map]
                    have hDropLen : (xs.drop l2).length = xs.length - l2 := List.length_drop ..
                    rw [hDropLen]
                    prog_steps_block
                    have hL2Ne0 : (BitVec.ofNat 64 l2 == 0#64) = false := by
                      rw [beq_eq_false_iff_ne]; intro h0
                      have hNat := congrArg BitVec.toNat h0
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show l2 < 2 ^ 64 by omega)] at hNat
                      have hz : (0#64).toNat = 0 := rfl; omega
                    rw [hShr, hL2Ne0]; simp only [Bool.false_eq_true, ↓reduceIte]
                    prog_enter; prog_steps_block
                    have hys1Len : (stableSort lt (xs.take l2)).length = l2 := by
                      rw [stableSort_length, List.length_take, Nat.min_eq_left hl2Le]
                    have hys2Len : (stableSort lt (xs.drop l2)).length = xs.length - l2 := by
                      rw [stableSort_length, List.length_drop]
                    cases hYs1 : stableSort lt (xs.take l2) with
                    | nil => rw [hYs1] at hys1Len; simp at hys1Len; omega
                    | cons x1 xs1 =>
                      rw [hYs1] at hys1Len
                      have hBuffEnd2 : buff + (BitVec.ofNat 64 xs.length <<< (6 : Nat)) =
                          (buff + BitVec.ofNat 64 (64 * l2)) +
                            BitVec.ofNat 64 (64 * (stableSort lt (xs.drop l2)).length) := by
                        rw [bv64_mul_64_eq_shl6, hys2Len, bv64_add_64_mul, Nat.add_sub_cancel' hl2Le]
                      have hBuffEnd1 : buff + BitVec.ofNat 64 (64 * l2) =
                          buff + BitVec.ofNat 64 (64 * (x1 :: xs1).length) := by rw [hys1Len]
                      have hMergeLoop := wp_blk13_merge_loop (onExit := onExit) (lt := lt)
                        (valid := valid) (cmpMem := cmpMem) (cmpStack := cmpStack)
                        (depth := d' + 1) (buffSize := buffSize) (ab := ab)
                        (first := first) (buff := buff) (xs := xs) xs.length
                        first buff (buff + BitVec.ofNat 64 (64 * l2))
                        x1 xs1 (stableSort lt (xs.drop l2))
                        (ptsToUninit (ab 0) 8 ∗
                         ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 xs.length) ∗
                         ptsToU64 (ab 0 + 16#64) .full (first + BitVec.ofNat 64 (64 * xs.length)) ∗
                         ptsToU64 (ab 0 + 24#64) .full first ∗
                         ptsToU64 (ab 0 + 32#64) .full buff ∗
                         ptsToU64 (ab 0 + 40#64) .full (ab 0 + 8#64) ∗
                         ptsToUninit (ab 0 + 48#64) 48 ∗
                         ptsToUninit (buff + BitVec.ofNat 64 (64 * xs.length)) (64 * (buffSize - xs.length)))
                        (by omega) hLenLt
                        (fun z hz => hValid z (List.mem_of_mem_take (stableSort_mem.mp (by rw [hYs1]; exact hz))))
                        (fun z hz => hValid z (List.mem_of_mem_drop (stableSort_mem.mp hz)))
                        (by
                          have hMergeEq : stableMerge lt (x1 :: xs1) (stableSort lt (xs.drop l2)) =
                              stableSort lt xs := by
                            rw [← hYs1, stableSort_take_drop_merge hord]
                          rw [hMergeEq]
                          refine Entails.trans ?_
                            (wp_blk39_epilogue (onExit := onExit) (lt := lt) (valid := valid)
                              (cmpMem := cmpMem) (cmpStack := cmpStack) (depth := d' + 1)
                              (buffSize := buffSize) (ab := ab) (first := first)
                              (last := first + BitVec.ofNat 64 (64 * xs.length))
                              (buff := buff) (xs := xs) hBuffEnough hBuffLt hBuffNz)
                          rw [hys1Len, hys2Len,
                              mov64Sp3MovedArray_split_at buff l2 xs.length hl2Le]
                          ipm enter as [hArr, hML, hMR, hCmp, [h0, h8, h16, h24, h32, h40, h48, hTail]]
                          ipm goal split left [h0]; · ipm goal exact h0
                          ipm goal split left [h8]; · ipm goal exact h8
                          ipm goal split left [h16]; · ipm goal exact h16
                          ipm goal split left [h24]; · ipm goal exact h24
                          ipm goal split left [h32]; · ipm goal exact h32
                          ipm goal split left [h40]; · ipm goal exact h40
                          ipm goal split left [h48]; · ipm goal exact h48
                          ipm goal split; · exact hAbBound
                          ipm frame!)
                      have hArgEq :
                          [Val.int .w64 first,
                           Val.int .w64 (buff + (BitVec.ofNat 64 l2 <<< (6 : Nat))),
                           Val.int .w64 buff,
                           Val.int .w64 (buff + (BitVec.ofNat 64 xs.length <<< (6 : Nat))),
                           Val.int .w64 (buff + (BitVec.ofNat 64 l2 <<< (6 : Nat)))] =
                          [Val.int .w64 first,
                           Val.int .w64 (buff + BitVec.ofNat 64 (64 * l2)),
                           Val.int .w64 buff,
                           Val.int .w64 ((buff + BitVec.ofNat 64 (64 * l2)) +
                             BitVec.ofNat 64 (64 * (stableSort lt (xs.drop l2)).length)),
                           Val.int .w64 (buff + BitVec.ofNat 64 (64 * (x1 :: xs1).length))] := by
                        rw [hShl, hBuffEnd2, hBuffEnd1]
                      change _ ⊢ wpSortBlk onExit lt valid cmpMem cmpStack (d' + 1) buffSize ab
                        first buff xs 13 _
                      rw [hArgEq]
                      refine Entails.trans ?_ hMergeLoop
                      rw [mov64Sp3MovedArray_split_at first l2 xs.length hl2Le]
                      simp only [hEnc64]
                      ipm enter as [h8, [hMovR, hSortR, hCmp],
                        [hMovL, hSortL, h32, h40, h24, h16, hTail, h0, h48]]
                      unfold ptsToU64; ipm frame!
            · -- Case 3a: `xs.length > buffSize` (unbuffered divide-and-conquer -> `blk 7`)
              prog_branch
              prog_enter; prog_steps_block
              have hShr : BitVec.ofNat 64 xs.length >>> (1 : Nat) = BitVec.ofNat 64 l2 :=
                bv64_ushr1_ofNat xs.length (by omega)
              have hShl : BitVec.ofNat 64 l2 <<< (6 : Nat) = BitVec.ofNat 64 (64 * l2) :=
                bv64_mul_64_eq_shl6 l2
              have hEnc64 : ∀ v : BitVec 64, Val.encodeLE .w64 (.int .w64 v) = leBytes64 v := fun _ => rfl
              -- First recursive `__stable_sort` call on `xs.take l2`
              have hCall2L : (stableSortEnvCtx lt valid cmpMem cmpStack (d' + 1) buffSize ab).calls 2 0
                  (V4CallSpec.ofCallSpecExact 0 5 0
                    (stdStableSortMov64Sp3Spec lt valid cmpMem cmpStack d' buffSize (xs.take l2))) :=
                Or.inr (Or.inr (Or.inl ⟨rfl, rfl, d', xs.take l2, by omega, rfl⟩))
              conv => lhs; rw [mov64Sp3Array_split_at first xs l2 hl2Le]
              refine wpOps_call_mkV4GprSpec_void_erased
                (F := ptsToU64 (ab 0 + 24#64) .full first ∗
                      ptsToU64 (ab 0 + 16#64) .full (first + BitVec.ofNat 64 (64 * xs.length)) ∗
                      Movable64Sp3Array (first + BitVec.ofNat 64 (64 * l2)) (xs.drop l2) ∗
                      ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
                      ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
                      ptsToUninit (ab 0 + 48#64) 48)
                (argBvs := [first, first + BitVec.ofNat 64 (64 * l2), BitVec.ofNat 64 l2,
                            buff, BitVec.ofNat 64 buffSize])
                hCall2L
                (by simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
                      List.getElem?_cons_succ, Option.getD_some, hShr, hShl, BitVec.add_comm]) rfl ?_ ?_
              · dsimp only [stdStableSortMov64Sp3Spec, CallSpec.fn5_void, CallSpec.a64,
                  CallSpec.listGetD, AbiVal.as64, List.map]
                have hTakeLen : (xs.take l2).length = l2 := by simp [Nat.min_eq_left hl2Le]
                simp only [hEnc64]
                ipm enter as [h24, h16, [h0, h8, h32, h40, h48], [[hArrL, hArrR], hBuf, hCmp]]
                ipm goal split left [hArrL, hBuf, hCmp]
                · ipm goal split
                  · rw [hTakeLen]
                    exact ⟨rfl, rfl, trivial, by omega, hBuffLt, hl2Pow, hBuffOk,
                      fun z hz => hValid z (List.mem_of_mem_take hz)⟩
                  · ipm frame!
                · unfold ptsToU64; ipm frame!
              · dsimp only [stdStableSortMov64Sp3Spec, CallSpec.fn5_void, CallSpec.a64,
                  CallSpec.listGetD, AbiVal.as64, List.map]
                prog_steps_block
                -- Second recursive `__stable_sort` call on `xs.drop l2`
                have hCall2R : (stableSortEnvCtx lt valid cmpMem cmpStack (d' + 1) buffSize ab).calls 2 0
                    (V4CallSpec.ofCallSpecExact 0 5 0
                      (stdStableSortMov64Sp3Spec lt valid cmpMem cmpStack d' buffSize (xs.drop l2))) :=
                  Or.inr (Or.inr (Or.inl ⟨rfl, rfl, d', xs.drop l2, by omega, rfl⟩))
                have hSubL2 : BitVec.ofNat 64 xs.length - BitVec.ofNat 64 l2 =
                    BitVec.ofNat 64 (xs.length - l2) := bv64_sub_ofNat_le xs.length l2 hl2Le (by omega)
                refine wpOps_call_mkV4GprSpec_void_erased
                  (F := Movable64Sp3Array first (stableSort lt (xs.take l2)) ∗
                        ptsToU64 (ab 0 + 24#64) .full first ∗
                        ptsToU64 (ab 0 + 16#64) .full (first + BitVec.ofNat 64 (64 * xs.length)) ∗
                        ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
                        ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 8 ∗
                        ptsToUninit (ab 0 + 48#64) 48)
                  (argBvs := [first + BitVec.ofNat 64 (64 * l2),
                              first + BitVec.ofNat 64 (64 * xs.length),
                              BitVec.ofNat 64 (xs.length - l2),
                              buff, BitVec.ofNat 64 buffSize])
                  hCall2R
                  (by simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
                        List.getElem?_cons_succ, Option.getD_some, hShr, hShl, hSubL2, BitVec.add_comm]) rfl ?_ ?_
                · dsimp only [stdStableSortMov64Sp3Spec, CallSpec.fn5_void, CallSpec.a64,
                    CallSpec.listGetD, AbiVal.as64, List.map]
                  have hDropLen : (xs.drop l2).length = xs.length - l2 := List.length_drop ..
                  ipm enter as [[hSortL, hBuf, hCmp], [h24, h16, hArrR, h0, h8, h32, h40, h48]]
                  ipm goal split left [hArrR, hBuf, hCmp]
                  · ipm goal split
                    · rw [hDropLen]
                      exact ⟨hMidEq.symm, rfl, rfl, by omega, hBuffLt, hrPow, hBuffOk,
                        fun z hz => hValid z (List.mem_of_mem_drop hz)⟩
                    · ipm frame!
                  · ipm frame!
                · dsimp only [stdStableSortMov64Sp3Spec, CallSpec.fn5_void, CallSpec.a64,
                    CallSpec.listGetD, AbiVal.as64, List.map]
                  prog_steps_block
                  -- Tail call to `__inplace_merge` (`sym 3, cc 3`) carrying `stableSortTailFrame`
                  let ys1 := stableSort lt (xs.take l2)
                  let ys2 := stableSort lt (xs.drop l2)
                  have hys1Len : ys1.length = l2 := by
                    simp [ys1, stableSort_length, List.length_take, Nat.min_eq_left hl2Le]
                  have hys2Len : ys2.length = xs.length - l2 := by
                    simp [ys2, stableSort_length, List.length_drop]
                  have hCall3 : (stableSortEnvCtx lt valid cmpMem cmpStack (d' + 1) buffSize ab).calls 3 3
                      (tailInplaceMergeV4Spec ab first (first + BitVec.ofNat 64 (64 * xs.length))
                        lt valid cmpMem cmpStack (d' + 1) buffSize ys1 ys2) :=
                    Or.inr (Or.inr (Or.inr (Or.inl
                      ⟨rfl, rfl, first, first + BitVec.ofNat 64 (64 * xs.length), ys1, ys2, rfl⟩)))
                  refine wpTerm_arm64_tailCall_gpr0 (F := emp)
                    (xs := [first, first + BitVec.ofNat 64 (64 * l2),
                            first + BitVec.ofNat 64 (64 * xs.length),
                            BitVec.ofNat 64 l2, BitVec.ofNat 64 (xs.length - l2),
                            buff, BitVec.ofNat 64 buffSize])
                    hCall3
                    (by simp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
                          List.getElem?_cons_succ, Option.getD_some, hShr, hShl, hSubL2, BitVec.add_comm]) rfl ?_ ?_
                  · dsimp only [stdInplaceMergeMov64Sp3Spec, CallSpec.fn7_void, CallSpec.a64,
                      CallSpec.listGetD, AbiVal.as64, List.map]
                    rw [hys1Len, hys2Len, Nat.add_sub_cancel' hl2Le, mov64Sp3Array_append, hys1Len]
                    ipm enter as [[hSortR, hBuf, hCmp], [hSortL, h24, h16, h0, h8, h32, h40, h48]]
                    ipm goal split left [h0, h8, h16, h24, h32, h40, h48, hSortL, hSortR, hBuf, hCmp]
                    · ipm goal split left [h0, h8, h16, h24, h32, h40, h48]
                      · unfold stableSortTailFrame
                        rw [hSplit16, hSplit64]
                        ipm goal split left [h0, h8]; · ipm frame!
                        ipm goal split left [h16]; · ipm goal exact h16
                        ipm goal split left [h24]; · ipm goal exact h24
                        ipm goal split left [h32, h40, h48]; · ipm frame!
                        ipm exit; exact Entails.trans (affine_elim _) (pure_intro hAbBound)
                      · ipm goal split
                        · refine ⟨rfl, rfl, rfl, rfl, rfl, hLenLt, hBuffLt,
                            by have : 2 ^ (d' + 2) = 2 * 2 ^ (d' + 1) := by rw [Nat.pow_succ]; omega
                               omega,
                            fun hbp => by
                              have ⟨hnz, _⟩ := hBuffOk hbp
                              intro h0; subst h0; simp at hnz,
                            stableSort_sorted hord _, stableSort_sorted hord _,
                            fun z hz => hValid z (List.mem_of_mem_take (stableSort_mem.mp hz)),
                            fun z hz => hValid z (List.mem_of_mem_drop (stableSort_mem.mp hz))⟩
                        · ipm frame!
                    · ipm frame
                  · dsimp only [stdInplaceMergeMov64Sp3Spec, CallSpec.fn7_void, CallSpec.a64,
                      CallSpec.listGetD, AbiVal.as64, List.map, matchGprList]
                    have hMergeEq : stableMerge lt ys1 ys2 = stableSort lt xs :=
                      stableSort_take_drop_merge hord xs l2
                    rw [hMergeEq, sepConj_emp]
                    exact bupd_intro _

end VerifiedLibraries.Libcxx.Sort

end
