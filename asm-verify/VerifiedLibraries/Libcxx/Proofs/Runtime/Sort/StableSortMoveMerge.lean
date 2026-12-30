/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.V5
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.StableSortAtoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.StableSortDefs
public import VerifiedLibraries.Libcxx.Generated.StdStableSortMoveMov64Sp3Decomp
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.StableSortMoveCommon

/-!
# ProofLib V5 Proof of `std::__1::__stable_sort_move` Recursive Merge-Move (`len > 8`, `blk 33..48`)

Internal proof module (imported **privately** by `StableSortMove.lean`). Proves `blk33_ok`:
1. Recursive `__stable_sort` on `[first, mid)` and `[mid, last)` at depth `depth - 1`.
2. Two-way merge-move-construct loop (`blk 36 -> 37/38 -> 39 -> 40/43`).
3. Drain-right (`blk 44 -> 45 -> 48 -> 49`) and drain-left (`blk 47 -> 48 -> 49`) loops.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Pure.StableSort
open VerifiedLibraries.Libcxx.Runtime.Sort
open VerifiedLibraries.Libcxx.Generated.StdStableSortMoveMov64Sp3Decomp

private theorem bv64_ushr1_ofNat {n : Nat} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> 1 = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (show n / 2 < 2 ^ 64 by omega), Nat.shiftRight_eq_div_pow,
    Nat.pow_one]

private theorem bv64_shl6_ofNat {n : Nat} (hn : 64 * n < 2 ^ 64) :
    BitVec.ofNat 64 n <<< 6 = BitVec.ofNat 64 (64 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt hn, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bv64_add_64_eq_end_iff {p : BitVec 64} {n : Nat} (hn : n + 1 < 2 ^ 56) :
    (p + 64#64 == p + BitVec.ofNat 64 (64 * (n + 1))) = decide (n = 0) := by
  have h1 : p + 64#64 = p + BitVec.ofNat 64 (64 * 1) := by bv_omega
  rw [h1, bv64_add_64_mul_eq_iff (by omega) hn]
  by_cases h : n = 0 <;> simp [h]

private theorem bv64_ne_end_pos {p : BitVec 64} {n : Nat} (hpos : 0 < n) (hn : n < 2 ^ 56) :
    (p == p + BitVec.ofNat 64 (64 * n)) = false := by
  have h0 : p = p + BitVec.ofNat 64 (64 * 0) := by bv_omega
  conv => lhs; arg 1; rw [h0]
  rw [bv64_add_64_mul_eq_iff (by omega) hn]
  simp [Nat.ne_of_lt hpos]

private theorem mov64Sp3_move_close (src dst : BitVec 64) (e : Movable64Sp3Val) :
    (ptsTo (dst + 56#64) .full (Val.encodeLE .w32 (.int .w32 e.w7)) ∗
     ptsTo (src + 40#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
     ptsTo (dst + 48#64) .full (Val.encodeLE .w64 (.int .w64 e.c5)) ∗
     ptsTo (dst + 40#64) .full (Val.encodeLE .w64 (.int .w64 e.p5)) ∗
     ptsTo (src + 24#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
     ptsTo (dst + 32#64) .full (Val.encodeLE .w64 (.int .w64 e.c3)) ∗
     ptsTo (dst + 24#64) .full (Val.encodeLE .w64 (.int .w64 e.p3)) ∗
     ptsTo (dst + 16#64) .full (Val.encodeLE .w64 (.int .w64 e.w2)) ∗
     ptsTo src .full (leBytes128 0#128) ∗
     ptsTo (dst + 8#64) .full (leBytes64 e.c0) ∗
     ptsTo dst .full (leBytes64 e.p0) ∗
     ptsToU64 (src + 16#64) .full e.w2 ∗
     ptsToU32 (src + 56#64) .full e.w7 ∗
     ptsToUninit (src + 60#64) 4 ∗
     ptsToUninit (dst + 60#64) 4) =
    (Movable64Sp3At src e.movedFrom ∗ Movable64Sp3At dst e) := by
  simp only [ptsTo_encodeLE_w64_eq, ptsTo_encodeLE_w32_eq, val_encodeLE_w128_eq,
    ptsTo_leBytes128_zero src,
    ptsTo_leBytes128_zero_off src (by decide : 24#64 + 8#64 = 32#64),
    ptsTo_leBytes128_zero_off src (by decide : 40#64 + 8#64 = 48#64)]
  unfold Movable64Sp3At Movable64Sp3Val.movedFrom ptsToU64
  sep_perm

private theorem mov64Sp3_move_close_r (src dst : BitVec 64) (e : Movable64Sp3Val) (R : SepProp) :
    (Movable64Sp3At src e.movedFrom ∗ Movable64Sp3At dst e ∗ R) =
    (ptsTo (dst + 56#64) .full (Val.encodeLE .w32 (.int .w32 e.w7)) ∗
     ptsTo (src + 40#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
     ptsTo (dst + 48#64) .full (Val.encodeLE .w64 (.int .w64 e.c5)) ∗
     ptsTo (dst + 40#64) .full (Val.encodeLE .w64 (.int .w64 e.p5)) ∗
     ptsTo (src + 24#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
     ptsTo (dst + 32#64) .full (Val.encodeLE .w64 (.int .w64 e.c3)) ∗
     ptsTo (dst + 24#64) .full (Val.encodeLE .w64 (.int .w64 e.p3)) ∗
     ptsTo (dst + 16#64) .full (Val.encodeLE .w64 (.int .w64 e.w2)) ∗
     ptsTo src .full (leBytes128 0#128) ∗
     ptsTo (dst + 8#64) .full (leBytes64 e.c0) ∗
     ptsTo dst .full (leBytes64 e.p0) ∗
     ptsToU64 (src + 16#64) .full e.w2 ∗
     ptsToU32 (src + 56#64) .full e.w7 ∗
     ptsToUninit (src + 60#64) 4 ∗
     ptsToUninit (dst + 60#64) 4 ∗ R) := by
  rw [← sepConj_assoc, ← mov64Sp3_move_close src dst e]
  sep_perm

/-- `blk 48`: store final guard count `cnt` to `[ab 0 + 24]` and jump to `blk 49`. -/
private theorem blk48_ok {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp}
    {cmpStack depth : Nat} {ab : AllocaId → BitVec 64}
    {Q : SepProp} {post : List Val → SepProp} (hPost : post [] = (|==> Q))
    (guardPtr oldCnt cnt : BitVec 64) :
    GuardStack ab guardPtr oldCnt ∗ (ptsToUninit (ab 0) 32 -∗ |==> Q) ⊢
      (stableSortMoveCtx onExit symAddr lt valid cmpMem cmpStack depth ab post).wpBlk 48
        [.int .w64 (ab 0 + 32#64), .int .w64 cnt] := by
  unfold GuardStack
  prog_steps_block
  refine Entails.trans ?_ (blk49_bupd_ok hPost guardPtr cnt)
  refine Entails.of_eq ?_
  unfold GuardStack; rw [ptsTo_encodeLE_w64_eq]; sep_perm

/-- `blk 44 -> 45 -> 48 -> 49`: drain non-empty right slice `remR` into `outPtr`. -/
private theorem blk44_ok {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp}
    {cmpStack depth : Nat} {ab : AllocaId → BitVec 64}
    {Q : SepProp} {post : List Val → SepProp} (hPost : post [] = (|==> Q))
    (guardPtr : BitVec 64) :
    ∀ (remR : List Movable64Sp3Val) (rPtr outPtr oldCnt cnt : BitVec 64),
      0 < remR.length → remR.length < 2 ^ 56 →
      GuardStack ab guardPtr oldCnt ∗
      Movable64Sp3Array rPtr remR ∗
      ptsToUninit outPtr (64 * remR.length) ∗
      (ptsToUninit (ab 0) 32 ∗ Movable64Sp3MovedArray rPtr remR.length ∗
        Movable64Sp3Array outPtr remR -∗ |==> Q) ⊢
        (stableSortMoveCtx onExit symAddr lt valid cmpMem cmpStack depth ab post).wpBlk 44
          [.int .w64 outPtr, .int .w64 (rPtr + BitVec.ofNat 64 (64 * remR.length)),
           .int .w64 (ab 0 + 32#64), .int .w64 rPtr, .int .w64 cnt] := by
  intro remR
  induction remR with
  | nil => intro _ _ _ _ hpos; simp at hpos
  | cons e rest ih =>
    intro rPtr outPtr oldCnt cnt _ hBound
    let W := ptsToUninit (ab 0) 32 ∗ Movable64Sp3MovedArray rPtr (rest.length + 1) ∗
      Movable64Sp3Array outPtr (e :: rest) -∗ |==> Q
    have hPreEq :
        GuardStack ab guardPtr oldCnt ∗ Movable64Sp3Array rPtr (e :: rest) ∗
        ptsToUninit outPtr (64 * (rest.length + 1)) ∗ W =
        (ptsToU64 rPtr .full e.p0 ∗ ptsToU64 (rPtr + 8#64) .full e.c0 ∗
         ptsToU64 (rPtr + 16#64) .full e.w2 ∗ ptsToU64 (rPtr + 24#64) .full e.p3 ∗
         ptsToU64 (rPtr + 32#64) .full e.c3 ∗ ptsToU64 (rPtr + 40#64) .full e.p5 ∗
         ptsToU64 (rPtr + 48#64) .full e.c5 ∗ ptsToU32 (rPtr + 56#64) .full e.w7 ∗
         ptsToUninit (rPtr + 60#64) 4) ∗
        (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 8 ∗
         ptsToUninit (outPtr + 16#64) 8 ∗ ptsToUninit (outPtr + 24#64) 8 ∗
         ptsToUninit (outPtr + 32#64) 8 ∗ ptsToUninit (outPtr + 40#64) 8 ∗
         ptsToUninit (outPtr + 48#64) 8 ∗ ptsToUninit (outPtr + 56#64) 4 ∗
         ptsToUninit (outPtr + 60#64) 4) ∗
        GuardStack ab guardPtr oldCnt ∗
        Movable64Sp3Array (rPtr + 64#64) rest ∗
        ptsToUninit (outPtr + 64#64) (64 * rest.length) ∗ W := by
      rw [mov64Sp3Array_cons, mov64Sp3At_open8 rPtr e,
          ptsToUninit_mov64Sp3_succ outPtr rest.length (by simp at hBound; omega),
          ptsToUninit64_split8 outPtr]
      sep_perm
    refine Entails.trans (Entails.of_eq hPreEq) ?_
    prog_steps_block
    rw [ptsToU64_pair_off_r rPtr (by decide : 24#64 + 8#64 = 32#64)]
    prog_steps_block
    rw [ptsToU64_pair_off_r rPtr (by decide : 40#64 + 8#64 = 48#64)]
    prog_steps_block
    have hCmp : (rPtr + 64#64 != rPtr + BitVec.ofNat 64 (64 * (e :: rest).length)) =
        !decide (rest.length = 0) := by
      simp only [bne, List.length_cons, bv64_add_64_eq_end_iff (by simpa using hBound)]
    rw [hCmp]
    cases rest with
    | nil =>
      simp only [List.length_nil, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      refine Entails.trans ?_ (blk48_ok hPost guardPtr oldCnt (cnt + 1#64))
      refine Entails.trans (Entails.of_eq (Q := GuardStack ab guardPtr oldCnt ∗
          (Movable64Sp3At rPtr e.movedFrom ∗ Movable64Sp3At outPtr e ∗ W)) ?_)
        (sepConj_mono_right _ (sepImp_intro ?_))
      · rw [mov64Sp3_move_close_r rPtr outPtr e]
        simp only [Movable64Sp3Array, Nat.mul_zero, ptsToUninit_zero, emp_sepConj]
        sep_perm
      · refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _
            (mov64Sp3MovedArray_of_single rPtr e.movedFrom (mov64Sp3Val_movedFrom_isMovedFrom e)))) ?_
        refine Entails.trans (Entails.of_eq (by
          rw [mov64Sp3Array_singleton]; sep_perm) : _ ⊢
          W ∗ (ptsToUninit (ab 0) 32 ∗ Movable64Sp3MovedArray rPtr 1 ∗
            Movable64Sp3Array outPtr [e])) ?_
        exact sepImp_elim (Entails.refl _)
    | cons e' rest' =>
      simp only [List.length_cons, Nat.add_one_ne_zero, decide_false, Bool.not_false, ↓reduceIte]
      have hEnd : rPtr + BitVec.ofNat 64 (64 * (rest'.length + 1 + 1)) =
          (rPtr + 64#64) + BitVec.ofNat 64 (64 * (rest'.length + 1)) := by
        have h1 : 64 * (rest'.length + 1 + 1) = 64 + 64 * (rest'.length + 1) := by omega
        rw [h1]; bv_omega
      rw [hEnd]
      refine Entails.trans ?_ (ih (rPtr + 64#64) (outPtr + 64#64) oldCnt (cnt + 1#64)
        (by simp) (by simp only [List.length_cons] at hBound ⊢; omega))
      refine Entails.trans (Entails.of_eq (Q :=
          GuardStack ab guardPtr oldCnt ∗
          Movable64Sp3Array (rPtr + 64#64) (e' :: rest') ∗
          ptsToUninit (outPtr + 64#64) (64 * (rest'.length + 1)) ∗
          (Movable64Sp3At rPtr e.movedFrom ∗ Movable64Sp3At outPtr e ∗ W)) ?_)
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))))
      · rw [mov64Sp3_move_close_r rPtr outPtr e]
        sep_perm
      · have hCons := mov64Sp3MovedArray_cons_at rPtr e.movedFrom (rest'.length + 1)
            (mov64Sp3Val_movedFrom_isMovedFrom e)
        refine Entails.trans (Entails.of_eq (by sep_perm) : _ ⊢
          (Movable64Sp3At rPtr e.movedFrom ∗ Movable64Sp3MovedArray (rPtr + 64#64) (rest'.length + 1)) ∗
          (ptsToUninit (ab 0) 32 ∗ Movable64Sp3At outPtr e ∗
            Movable64Sp3Array (outPtr + 64#64) (e' :: rest') ∗ W)) ?_
        refine Entails.trans (sepConj_mono_left _ hCons) ?_
        refine Entails.trans (Entails.of_eq (by
          rw [mov64Sp3Array_cons outPtr e (e' :: rest')]; sep_perm) : _ ⊢
          W ∗ (ptsToUninit (ab 0) 32 ∗ Movable64Sp3MovedArray rPtr (rest'.length + 1 + 1) ∗
            Movable64Sp3Array outPtr (e :: e' :: rest'))) ?_
        exact sepImp_elim (Entails.refl _)

/-- `blk 47 -> 48 -> 49`: drain non-empty left slice `remL` into `outPtr`. -/
private theorem blk47_ok {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp}
    {cmpStack depth : Nat} {ab : AllocaId → BitVec 64}
    {Q : SepProp} {post : List Val → SepProp} (hPost : post [] = (|==> Q))
    (guardPtr : BitVec 64) :
    ∀ (remL : List Movable64Sp3Val) (lPtr outPtr oldCnt cnt : BitVec 64),
      0 < remL.length → remL.length < 2 ^ 56 →
      GuardStack ab guardPtr oldCnt ∗
      Movable64Sp3Array lPtr remL ∗
      ptsToUninit outPtr (64 * remL.length) ∗
      (ptsToUninit (ab 0) 32 ∗ Movable64Sp3MovedArray lPtr remL.length ∗
        Movable64Sp3Array outPtr remL -∗ |==> Q) ⊢
        (stableSortMoveCtx onExit symAddr lt valid cmpMem cmpStack depth ab post).wpBlk 47
          [.int .w64 outPtr, .int .w64 lPtr, .int .w64 (ab 0 + 32#64), .int .w64 cnt,
           .int .w64 (lPtr + BitVec.ofNat 64 (64 * remL.length))] := by
  intro remL
  induction remL with
  | nil => intro _ _ _ _ hpos; simp at hpos
  | cons e rest ih =>
    intro lPtr outPtr oldCnt cnt _ hBound
    let W := ptsToUninit (ab 0) 32 ∗ Movable64Sp3MovedArray lPtr (rest.length + 1) ∗
      Movable64Sp3Array outPtr (e :: rest) -∗ |==> Q
    have hPreEq :
        GuardStack ab guardPtr oldCnt ∗ Movable64Sp3Array lPtr (e :: rest) ∗
        ptsToUninit outPtr (64 * (rest.length + 1)) ∗ W =
        (ptsToU64 lPtr .full e.p0 ∗ ptsToU64 (lPtr + 8#64) .full e.c0 ∗
         ptsToU64 (lPtr + 16#64) .full e.w2 ∗ ptsToU64 (lPtr + 24#64) .full e.p3 ∗
         ptsToU64 (lPtr + 32#64) .full e.c3 ∗ ptsToU64 (lPtr + 40#64) .full e.p5 ∗
         ptsToU64 (lPtr + 48#64) .full e.c5 ∗ ptsToU32 (lPtr + 56#64) .full e.w7 ∗
         ptsToUninit (lPtr + 60#64) 4) ∗
        (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 8 ∗
         ptsToUninit (outPtr + 16#64) 8 ∗ ptsToUninit (outPtr + 24#64) 8 ∗
         ptsToUninit (outPtr + 32#64) 8 ∗ ptsToUninit (outPtr + 40#64) 8 ∗
         ptsToUninit (outPtr + 48#64) 8 ∗ ptsToUninit (outPtr + 56#64) 4 ∗
         ptsToUninit (outPtr + 60#64) 4) ∗
        GuardStack ab guardPtr oldCnt ∗
        Movable64Sp3Array (lPtr + 64#64) rest ∗
        ptsToUninit (outPtr + 64#64) (64 * rest.length) ∗ W := by
      rw [mov64Sp3Array_cons, mov64Sp3At_open8 lPtr e,
          ptsToUninit_mov64Sp3_succ outPtr rest.length (by simp at hBound; omega),
          ptsToUninit64_split8 outPtr]
      sep_perm
    refine Entails.trans (Entails.of_eq hPreEq) ?_
    prog_steps_block
    rw [ptsToU64_pair_off_r lPtr (by decide : 24#64 + 8#64 = 32#64)]
    prog_steps_block
    rw [ptsToU64_pair_off_r lPtr (by decide : 40#64 + 8#64 = 48#64)]
    prog_steps_block
    have hCmp : (lPtr + 64#64 != lPtr + BitVec.ofNat 64 (64 * (e :: rest).length)) =
        !decide (rest.length = 0) := by
      simp only [bne, List.length_cons, bv64_add_64_eq_end_iff (by simpa using hBound)]
    rw [hCmp]
    cases rest with
    | nil =>
      simp only [List.length_nil, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans ?_ (blk48_ok hPost guardPtr oldCnt (cnt + 1#64))
      refine Entails.trans (Entails.of_eq (Q := GuardStack ab guardPtr oldCnt ∗
          (Movable64Sp3At lPtr e.movedFrom ∗ Movable64Sp3At outPtr e ∗ W)) ?_)
        (sepConj_mono_right _ (sepImp_intro ?_))
      · rw [mov64Sp3_move_close_r lPtr outPtr e]
        simp only [Movable64Sp3Array, Nat.mul_zero, ptsToUninit_zero, emp_sepConj]
        sep_perm
      · refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _
            (mov64Sp3MovedArray_of_single lPtr e.movedFrom (mov64Sp3Val_movedFrom_isMovedFrom e)))) ?_
        refine Entails.trans (Entails.of_eq (by
          rw [mov64Sp3Array_singleton]; sep_perm) : _ ⊢
          W ∗ (ptsToUninit (ab 0) 32 ∗ Movable64Sp3MovedArray lPtr 1 ∗
            Movable64Sp3Array outPtr [e])) ?_
        exact sepImp_elim (Entails.refl _)
    | cons e' rest' =>
      simp only [List.length_cons, Nat.add_one_ne_zero, decide_false, Bool.not_false, ↓reduceIte]
      have hEnd : lPtr + BitVec.ofNat 64 (64 * (rest'.length + 1 + 1)) =
          (lPtr + 64#64) + BitVec.ofNat 64 (64 * (rest'.length + 1)) := by
        have h1 : 64 * (rest'.length + 1 + 1) = 64 + 64 * (rest'.length + 1) := by omega
        rw [h1]; bv_omega
      rw [hEnd]
      refine Entails.trans ?_ (ih (lPtr + 64#64) (outPtr + 64#64) oldCnt (cnt + 1#64)
        (by simp) (by simp only [List.length_cons] at hBound ⊢; omega))
      refine Entails.trans (Entails.of_eq (Q :=
          GuardStack ab guardPtr oldCnt ∗
          Movable64Sp3Array (lPtr + 64#64) (e' :: rest') ∗
          ptsToUninit (outPtr + 64#64) (64 * (rest'.length + 1)) ∗
          (Movable64Sp3At lPtr e.movedFrom ∗ Movable64Sp3At outPtr e ∗ W)) ?_)
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))))
      · rw [mov64Sp3_move_close_r lPtr outPtr e]
        sep_perm
      · have hCons := mov64Sp3MovedArray_cons_at lPtr e.movedFrom (rest'.length + 1)
            (mov64Sp3Val_movedFrom_isMovedFrom e)
        refine Entails.trans (Entails.of_eq (by sep_perm) : _ ⊢
          (Movable64Sp3At lPtr e.movedFrom ∗ Movable64Sp3MovedArray (lPtr + 64#64) (rest'.length + 1)) ∗
          (ptsToUninit (ab 0) 32 ∗ Movable64Sp3At outPtr e ∗
            Movable64Sp3Array (outPtr + 64#64) (e' :: rest') ∗ W)) ?_
        refine Entails.trans (sepConj_mono_left _ hCons) ?_
        refine Entails.trans (Entails.of_eq (by
          rw [mov64Sp3Array_cons outPtr e (e' :: rest')]; sep_perm) : _ ⊢
          W ∗ (ptsToUninit (ab 0) 32 ∗ Movable64Sp3MovedArray lPtr (rest'.length + 1 + 1) ∗
            Movable64Sp3Array outPtr (e :: e' :: rest'))) ?_
        exact sepImp_elim (Entails.refl _)

/-- `blk 36 -> 37/38 -> 39 -> 40/43`: two-way merge-move-construct loop on non-empty `remL, remR`. -/
private theorem blk36_ok {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp}
    {cmpStack depth : Nat} {ab : AllocaId → BitVec 64}
    {Q : SepProp} {post : List Val → SepProp} (hPost : post [] = (|==> Q))
    (guardPtr : BitVec 64) :
    ∀ (n : Nat) (remL remR : List Movable64Sp3Val) (outPtr lPtr rPtr cnt : BitVec 64),
      remL.length + remR.length = n →
      0 < remL.length → 0 < remR.length →
      remL.length < 2 ^ 56 → remR.length < 2 ^ 56 →
      (∀ x ∈ remL, valid x) → (∀ y ∈ remR, valid y) →
      GuardStack ab guardPtr cnt ∗
      Movable64Sp3Array lPtr remL ∗
      Movable64Sp3Array rPtr remR ∗
      ptsToUninit outPtr (64 * (remL.length + remR.length)) ∗
      cmpMem ∗
      (ptsToUninit (ab 0) 32 ∗
        Movable64Sp3MovedArray lPtr remL.length ∗
        Movable64Sp3MovedArray rPtr remR.length ∗
        Movable64Sp3Array outPtr (stableMerge lt remL remR) ∗ cmpMem -∗ |==> Q) ⊢
        (stableSortMoveCtx onExit symAddr lt valid cmpMem cmpStack depth ab post).wpBlk 36
          [.int .w64 outPtr, .int .w64 lPtr,
           .int .w64 (rPtr + BitVec.ofNat 64 (64 * remR.length)),
           .int .w64 (ab 0 + 32#64), .int .w64 rPtr,
           .int .w64 (lPtr + BitVec.ofNat 64 (64 * remL.length))] := by
  intro n
  induction n with
  | zero => intro remL _ _ _ _ _ hn hL; omega
  | succ n ih =>
    intro remL remR outPtr lPtr rPtr cnt hSum hLPos hRPos hLB hRB hValL hValR
    cases remL with
    | nil => simp at hLPos
    | cons l ls =>
      cases remR with
      | nil => simp at hRPos
      | cons r rs =>
        let W := ptsToUninit (ab 0) 32 ∗
          Movable64Sp3MovedArray lPtr (ls.length + 1) ∗
          Movable64Sp3MovedArray rPtr (rs.length + 1) ∗
          Movable64Sp3Array outPtr (stableMerge lt (l :: ls) (r :: rs)) ∗ cmpMem -∗ |==> Q
        have hSplitPre :
            GuardStack ab guardPtr cnt ∗
            Movable64Sp3Array lPtr (l :: ls) ∗
            Movable64Sp3Array rPtr (r :: rs) ∗
            ptsToUninit outPtr (64 * (ls.length + 1 + (rs.length + 1))) ∗ cmpMem ∗ W =
            Movable64Sp3At rPtr r ∗ Movable64Sp3At lPtr l ∗ cmpMem ∗
            (GuardStack ab guardPtr cnt ∗
             Movable64Sp3Array (lPtr + 64#64) ls ∗
             Movable64Sp3Array (rPtr + 64#64) rs ∗
             ptsToUninit outPtr 64 ∗
             ptsToUninit (outPtr + 64#64) (64 * (ls.length + rs.length + 1)) ∗ W) := by
          rw [mov64Sp3Array_cons lPtr l ls, mov64Sp3Array_cons rPtr r rs,
              show 64 * (ls.length + 1 + (rs.length + 1)) =
                64 * ((ls.length + rs.length + 1) + 1) by omega,
              ptsToUninit_mov64Sp3_succ outPtr (ls.length + rs.length + 1) (by simp at hLB hRB; omega)]
          sep_perm
        refine Entails.trans (Entails.of_eq hSplitPre) ?_
        prog_steps_block
        refine wpMove_call_cmp rPtr lPtr r l (by simp [envGetList, envGet])
          (hValR r (List.mem_cons_self ..)) (hValL l (List.mem_cons_self ..)) fun r0 hRes => ?_
        prog_steps_block
        rw [ssm_bv64_and1_eq_zero_iff r0 (lt r l) hRes]
        cases hLt : lt r l
        · -- `lt r l = false`: `blk 38 -> 39`, move `l` into `outPtr`
          simp only [Bool.not_false, ↓reduceIte]
          have hOpenL :
              Movable64Sp3At rPtr r ∗ Movable64Sp3At lPtr l ∗ cmpMem ∗
              (GuardStack ab guardPtr cnt ∗
               Movable64Sp3Array (lPtr + 64#64) ls ∗
               Movable64Sp3Array (rPtr + 64#64) rs ∗
               ptsToUninit outPtr 64 ∗
               ptsToUninit (outPtr + 64#64) (64 * (ls.length + rs.length + 1)) ∗ W) =
              (ptsToU64 lPtr .full l.p0 ∗ ptsToU64 (lPtr + 8#64) .full l.c0 ∗
               ptsToU64 (lPtr + 16#64) .full l.w2 ∗ ptsToU64 (lPtr + 24#64) .full l.p3 ∗
               ptsToU64 (lPtr + 32#64) .full l.c3 ∗ ptsToU64 (lPtr + 40#64) .full l.p5 ∗
               ptsToU64 (lPtr + 48#64) .full l.c5 ∗ ptsToU32 (lPtr + 56#64) .full l.w7 ∗
               ptsToUninit (lPtr + 60#64) 4) ∗
              (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 8 ∗
               ptsToUninit (outPtr + 16#64) 8 ∗ ptsToUninit (outPtr + 24#64) 8 ∗
               ptsToUninit (outPtr + 32#64) 8 ∗ ptsToUninit (outPtr + 40#64) 8 ∗
               ptsToUninit (outPtr + 48#64) 8 ∗ ptsToUninit (outPtr + 56#64) 4 ∗
               ptsToUninit (outPtr + 60#64) 4) ∗
              (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full guardPtr ∗
               ptsToU64 (ab 0 + 16#64) .full (ab 0 + 24#64) ∗ ptsToU64 (ab 0 + 24#64) .full cnt) ∗
              Movable64Sp3At rPtr r ∗ Movable64Sp3Array (rPtr + 64#64) rs ∗
              Movable64Sp3Array (lPtr + 64#64) ls ∗
              ptsToUninit (outPtr + 64#64) (64 * (ls.length + rs.length + 1)) ∗ cmpMem ∗ W := by
            rw [mov64Sp3At_open8 lPtr l, ptsToUninit64_split8 outPtr]
            unfold GuardStack; sep_perm
          refine Entails.trans (Entails.of_eq hOpenL) ?_
          prog_steps_block
          rw [ptsToU64_pair_off_r lPtr (by decide : 24#64 + 8#64 = 32#64)]
          prog_steps_block
          rw [ptsToU64_pair_off_r lPtr (by decide : 40#64 + 8#64 = 48#64)]
          prog_steps_block
          prog_steps_block
          have hLCmp : (lPtr + 64#64 == lPtr + BitVec.ofNat 64 (64 * (l :: ls).length)) =
              decide (ls.length = 0) := by
            simp only [List.length_cons, bv64_add_64_eq_end_iff (by simpa using hLB)]
          rw [hLCmp]
          cases ls with
          | nil =>
            simp only [List.length_nil, decide_true, ↓reduceIte]
            prog_steps_block
            rw [bv64_ne_end_pos (by omega) (by simp at hRB; omega)]
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine Entails.trans ?_ (blk44_ok hPost guardPtr (r :: rs) rPtr (outPtr + 64#64)
              (cnt + 1#64) (cnt + 1#64) (by simp) (by simpa using hRB))
            refine Entails.trans (Entails.of_eq (Q :=
                GuardStack ab guardPtr (cnt + 1#64) ∗
                Movable64Sp3Array rPtr (r :: rs) ∗
                ptsToUninit (outPtr + 64#64) (64 * (rs.length + 1)) ∗
                (Movable64Sp3At lPtr l.movedFrom ∗ Movable64Sp3At outPtr l ∗ cmpMem ∗ W)) ?_)
              (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))))
            · rw [mov64Sp3_move_close_r lPtr outPtr l, mov64Sp3Array_cons rPtr r rs]
              unfold GuardStack
              simp only [Nat.zero_add, Movable64Sp3Array, emp_sepConj, ptsTo_encodeLE_w64_eq]
              sep_perm
            · have hM1 := mov64Sp3MovedArray_of_single lPtr l.movedFrom (mov64Sp3Val_movedFrom_isMovedFrom l)
              refine Entails.trans (Entails.of_eq (by sep_perm) : _ ⊢
                Movable64Sp3At lPtr l.movedFrom ∗
                (ptsToUninit (ab 0) 32 ∗ Movable64Sp3MovedArray rPtr (rs.length + 1) ∗
                  Movable64Sp3At outPtr l ∗ Movable64Sp3Array (outPtr + 64#64) (r :: rs) ∗
                  cmpMem ∗ W)) ?_
              refine Entails.trans (sepConj_mono_left _ hM1) ?_
              have hMerge : stableMerge lt [l] (r :: rs) = l :: r :: rs := by
                simp [stableMerge, hLt]
              refine Entails.trans (Entails.of_eq (by
                rw [hMerge, mov64Sp3Array_cons outPtr l (r :: rs)]; sep_perm) : _ ⊢
                W ∗ (ptsToUninit (ab 0) 32 ∗ Movable64Sp3MovedArray lPtr 1 ∗
                  Movable64Sp3MovedArray rPtr (rs.length + 1) ∗
                  Movable64Sp3Array outPtr (stableMerge lt [l] (r :: rs)) ∗ cmpMem)) ?_
              exact sepImp_elim (Entails.refl _)
          | cons l' ls' =>
            simp only [List.length_cons, Nat.add_one_ne_zero, decide_false, Bool.false_eq_true,
              ↓reduceIte]
            prog_steps_block
            have hRNe : (rPtr != rPtr + BitVec.ofNat 64 (64 * (rs.length + 1))) = true := by
              rw [bne, bv64_ne_end_pos (p := rPtr) (n := rs.length + 1) (by omega)
                (by simp only [List.length_cons] at hRB; omega)]; rfl
            rw [hRNe]
            simp only [↓reduceIte]
            have hMid' : lPtr + BitVec.ofNat 64 (64 * (ls'.length + 1 + 1)) =
                (lPtr + 64#64) + BitVec.ofNat 64 (64 * (l' :: ls').length) := by
              have h1 : 64 * (ls'.length + 1 + 1) = 64 + 64 * (l' :: ls').length := by simp; omega
              rw [h1]; bv_omega
            rw [hMid']
            refine Entails.trans ?_ (ih (l' :: ls') (r :: rs) (outPtr + 64#64) (lPtr + 64#64) rPtr
              (cnt + 1#64) (by simp only [List.length_cons] at hSum ⊢; omega) (by simp) (by simp)
              (by simp only [List.length_cons] at hLB ⊢; omega) (by simpa using hRB)
              (fun x hx => hValL x (List.mem_cons_of_mem l hx)) hValR)
            refine Entails.trans (Entails.of_eq (Q :=
                GuardStack ab guardPtr (cnt + 1#64) ∗
                Movable64Sp3Array (lPtr + 64#64) (l' :: ls') ∗
                Movable64Sp3Array rPtr (r :: rs) ∗
                ptsToUninit (outPtr + 64#64) (64 * ((l' :: ls').length + (r :: rs).length)) ∗
                cmpMem ∗
                (Movable64Sp3At lPtr l.movedFrom ∗ Movable64Sp3At outPtr l ∗ W)) ?_)
              (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))))))
            · rw [mov64Sp3_move_close_r lPtr outPtr l, mov64Sp3Array_cons rPtr r rs]
              unfold GuardStack
              simp only [List.length_cons, ptsTo_encodeLE_w64_eq]
              have hLenEq : ls'.length + 1 + rs.length + 1 = ls'.length + 1 + (rs.length + 1) := by omega
              rw [hLenEq]; sep_perm
            · have hCons := mov64Sp3MovedArray_cons_at lPtr l.movedFrom (ls'.length + 1)
                (mov64Sp3Val_movedFrom_isMovedFrom l)
              have hMerge : stableMerge lt (l :: l' :: ls') (r :: rs) =
                  l :: stableMerge lt (l' :: ls') (r :: rs) := by
                simp [stableMerge, hLt]
              refine Entails.trans (Entails.of_eq (by sep_perm) : _ ⊢
                (Movable64Sp3At lPtr l.movedFrom ∗ Movable64Sp3MovedArray (lPtr + 64#64) (ls'.length + 1)) ∗
                (ptsToUninit (ab 0) 32 ∗ Movable64Sp3MovedArray rPtr (rs.length + 1) ∗
                  Movable64Sp3At outPtr l ∗
                  Movable64Sp3Array (outPtr + 64#64) (stableMerge lt (l' :: ls') (r :: rs)) ∗
                  cmpMem ∗ W)) ?_
              refine Entails.trans (sepConj_mono_left _ hCons) ?_
              refine Entails.trans (Entails.of_eq (by
                rw [hMerge, mov64Sp3Array_cons outPtr l]; sep_perm) : _ ⊢
                W ∗ (ptsToUninit (ab 0) 32 ∗ Movable64Sp3MovedArray lPtr (ls'.length + 1 + 1) ∗
                  Movable64Sp3MovedArray rPtr (rs.length + 1) ∗
                  Movable64Sp3Array outPtr (stableMerge lt (l :: l' :: ls') (r :: rs)) ∗ cmpMem)) ?_
              exact sepImp_elim (Entails.refl _)
        · -- `lt r l = true`: `blk 37 -> 39`, move `r` into `outPtr`
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hOpenR :
              Movable64Sp3At rPtr r ∗ Movable64Sp3At lPtr l ∗ cmpMem ∗
              (GuardStack ab guardPtr cnt ∗
               Movable64Sp3Array (lPtr + 64#64) ls ∗
               Movable64Sp3Array (rPtr + 64#64) rs ∗
               ptsToUninit outPtr 64 ∗
               ptsToUninit (outPtr + 64#64) (64 * (ls.length + rs.length + 1)) ∗ W) =
              (ptsToU64 rPtr .full r.p0 ∗ ptsToU64 (rPtr + 8#64) .full r.c0 ∗
               ptsToU64 (rPtr + 16#64) .full r.w2 ∗ ptsToU64 (rPtr + 24#64) .full r.p3 ∗
               ptsToU64 (rPtr + 32#64) .full r.c3 ∗ ptsToU64 (rPtr + 40#64) .full r.p5 ∗
               ptsToU64 (rPtr + 48#64) .full r.c5 ∗ ptsToU32 (rPtr + 56#64) .full r.w7 ∗
               ptsToUninit (rPtr + 60#64) 4) ∗
              (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 8 ∗
               ptsToUninit (outPtr + 16#64) 8 ∗ ptsToUninit (outPtr + 24#64) 8 ∗
               ptsToUninit (outPtr + 32#64) 8 ∗ ptsToUninit (outPtr + 40#64) 8 ∗
               ptsToUninit (outPtr + 48#64) 8 ∗ ptsToUninit (outPtr + 56#64) 4 ∗
               ptsToUninit (outPtr + 60#64) 4) ∗
              (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full guardPtr ∗
               ptsToU64 (ab 0 + 16#64) .full (ab 0 + 24#64) ∗ ptsToU64 (ab 0 + 24#64) .full cnt) ∗
              Movable64Sp3At lPtr l ∗ Movable64Sp3Array (lPtr + 64#64) ls ∗
              Movable64Sp3Array (rPtr + 64#64) rs ∗
              ptsToUninit (outPtr + 64#64) (64 * (ls.length + rs.length + 1)) ∗ cmpMem ∗ W := by
            rw [mov64Sp3At_open8 rPtr r, ptsToUninit64_split8 outPtr]
            unfold GuardStack; sep_perm
          refine Entails.trans (Entails.of_eq hOpenR) ?_
          prog_steps_block
          rw [ptsToU64_pair_off_r rPtr (by decide : 24#64 + 8#64 = 32#64)]
          prog_steps_block
          rw [ptsToU64_pair_off_r rPtr (by decide : 40#64 + 8#64 = 48#64)]
          prog_steps_block
          prog_steps_block
          rw [bv64_ne_end_pos (by omega) (by simp at hLB; omega)]
          simp only [Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          have hRCmp : (rPtr + 64#64 != rPtr + BitVec.ofNat 64 (64 * (r :: rs).length)) =
              !decide (rs.length = 0) := by
            simp only [bne, List.length_cons, bv64_add_64_eq_end_iff (by simpa using hRB)]
          rw [hRCmp]
          cases rs with
          | nil =>
            simp only [List.length_nil, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            prog_steps_block
            refine Entails.trans ?_ (blk47_ok hPost guardPtr (l :: ls) lPtr (outPtr + 64#64)
              (cnt + 1#64) (cnt + 1#64) (by simp) (by simpa using hLB))
            refine Entails.trans (Entails.of_eq (Q :=
                GuardStack ab guardPtr (cnt + 1#64) ∗
                Movable64Sp3Array lPtr (l :: ls) ∗
                ptsToUninit (outPtr + 64#64) (64 * (ls.length + 1)) ∗
                (Movable64Sp3At rPtr r.movedFrom ∗ Movable64Sp3At outPtr r ∗ cmpMem ∗ W)) ?_)
              (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))))
            · rw [mov64Sp3_move_close_r rPtr outPtr r, mov64Sp3Array_cons lPtr l ls]
              unfold GuardStack
              simp only [Nat.add_zero, Movable64Sp3Array, emp_sepConj, ptsTo_encodeLE_w64_eq]
              sep_perm
            · have hM1 := mov64Sp3MovedArray_of_single rPtr r.movedFrom (mov64Sp3Val_movedFrom_isMovedFrom r)
              refine Entails.trans (Entails.of_eq (by sep_perm) : _ ⊢
                Movable64Sp3At rPtr r.movedFrom ∗
                (ptsToUninit (ab 0) 32 ∗ Movable64Sp3MovedArray lPtr (ls.length + 1) ∗
                  Movable64Sp3At outPtr r ∗ Movable64Sp3Array (outPtr + 64#64) (l :: ls) ∗
                  cmpMem ∗ W)) ?_
              refine Entails.trans (sepConj_mono_left _ hM1) ?_
              have hMerge : stableMerge lt (l :: ls) [r] = r :: l :: ls := by
                simp [stableMerge, hLt]
              refine Entails.trans (Entails.of_eq (by
                rw [hMerge, mov64Sp3Array_cons outPtr r (l :: ls)]; sep_perm) : _ ⊢
                W ∗ (ptsToUninit (ab 0) 32 ∗ Movable64Sp3MovedArray lPtr (ls.length + 1) ∗
                  Movable64Sp3MovedArray rPtr 1 ∗
                  Movable64Sp3Array outPtr (stableMerge lt (l :: ls) [r]) ∗ cmpMem)) ?_
              exact sepImp_elim (Entails.refl _)
          | cons r' rs' =>
            simp only [List.length_cons, Nat.add_one_ne_zero, decide_false, Bool.not_false,
              ↓reduceIte]
            have hEnd' : rPtr + BitVec.ofNat 64 (64 * (rs'.length + 1 + 1)) =
                (rPtr + 64#64) + BitVec.ofNat 64 (64 * (r' :: rs').length) := by
              have h1 : 64 * (rs'.length + 1 + 1) = 64 + 64 * (r' :: rs').length := by simp; omega
              rw [h1]; bv_omega
            rw [hEnd']
            refine Entails.trans ?_ (ih (l :: ls) (r' :: rs') (outPtr + 64#64) lPtr (rPtr + 64#64)
              (cnt + 1#64) (by simp only [List.length_cons] at hSum ⊢; omega) (by simp) (by simp)
              (by simpa using hLB) (by simp only [List.length_cons] at hRB ⊢; omega)
              hValL (fun y hy => hValR y (List.mem_cons_of_mem r hy)))
            refine Entails.trans (Entails.of_eq (Q :=
                GuardStack ab guardPtr (cnt + 1#64) ∗
                Movable64Sp3Array lPtr (l :: ls) ∗
                Movable64Sp3Array (rPtr + 64#64) (r' :: rs') ∗
                ptsToUninit (outPtr + 64#64) (64 * ((l :: ls).length + (r' :: rs').length)) ∗
                cmpMem ∗
                (Movable64Sp3At rPtr r.movedFrom ∗ Movable64Sp3At outPtr r ∗ W)) ?_)
              (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))))))
            · rw [mov64Sp3_move_close_r rPtr outPtr r, mov64Sp3Array_cons lPtr l ls]
              unfold GuardStack
              simp only [List.length_cons, ptsTo_encodeLE_w64_eq]
              have hLenEq : ls.length + (rs'.length + 1) + 1 = ls.length + 1 + (rs'.length + 1) := by omega
              rw [hLenEq]; sep_perm
            · have hCons := mov64Sp3MovedArray_cons_at rPtr r.movedFrom (rs'.length + 1)
                (mov64Sp3Val_movedFrom_isMovedFrom r)
              have hMerge : stableMerge lt (l :: ls) (r :: r' :: rs') =
                  r :: stableMerge lt (l :: ls) (r' :: rs') := by
                simp [stableMerge, hLt]
              refine Entails.trans (Entails.of_eq (by sep_perm) : _ ⊢
                (Movable64Sp3At rPtr r.movedFrom ∗ Movable64Sp3MovedArray (rPtr + 64#64) (rs'.length + 1)) ∗
                (ptsToUninit (ab 0) 32 ∗ Movable64Sp3MovedArray lPtr (ls.length + 1) ∗
                  Movable64Sp3At outPtr r ∗
                  Movable64Sp3Array (outPtr + 64#64) (stableMerge lt (l :: ls) (r' :: rs')) ∗
                  cmpMem ∗ W)) ?_
              refine Entails.trans (sepConj_mono_left _ hCons) ?_
              refine Entails.trans (Entails.of_eq (by
                rw [hMerge, mov64Sp3Array_cons outPtr r]; sep_perm) : _ ⊢
                W ∗ (ptsToUninit (ab 0) 32 ∗ Movable64Sp3MovedArray lPtr (ls.length + 1) ∗
                  Movable64Sp3MovedArray rPtr (rs'.length + 1 + 1) ∗
                  Movable64Sp3Array outPtr (stableMerge lt (l :: ls) (r :: r' :: rs')) ∗ cmpMem)) ?_
              exact sepImp_elim (Entails.refl _)

/-- `blk 33`: `len > 8` recursive `__stable_sort` on both halves + merge-move-construct into `buff`. -/
theorem blk33_ok {onExit : ProcessOutcome → Prop} {symAddr : SymId → BitVec 64}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp}
    {cmpStack depth : Nat} {ab : AllocaId → BitVec 64}
    {Q : SepProp} {post : List Val → SepProp} (hPost : post [] = (|==> Q))
    (hord : StrictWeakOrder lt)
    (first buff : BitVec 64) (xs : List Movable64Sp3Val)
    (hGt8 : 8 < xs.length) (hBound : xs.length < 2 ^ 56) (hDepth : xs.length ≤ 2 ^ depth)
    (hBuff : 0 < buff.toNat ∧ buff.toNat + 64 * xs.length ≤ 2 ^ 64)
    (hVal : ∀ x ∈ xs, valid x) :
    ptsToUninit (ab 0) 32 ∗
    Movable64Sp3Array first xs ∗
    ptsToUninit buff (64 * xs.length) ∗ cmpMem ∗
    (ptsToUninit (ab 0) 32 ∗ Movable64Sp3MovedArray first xs.length ∗
      Movable64Sp3Array buff (stableSort lt xs) ∗ cmpMem -∗ |==> Q) ⊢
      (stableSortMoveCtx onExit symAddr lt valid cmpMem cmpStack depth ab post).wpBlk 33
        [.int .w64 (BitVec.ofNat 64 xs.length), .int .w64 buff, .int .w64 first,
         .int .w64 (first + BitVec.ofNat 64 (64 * xs.length)), .int .w64 (ab 0 + 32#64)] := by
  let l2 := xs.length / 2
  let xs1 := xs.take l2
  let xs2 := xs.drop l2
  have hl2Pos : 4 ≤ l2 := by omega
  have hl2Len1 : xs1.length = l2 := by simp [xs1, l2]; omega
  have hl2Len2 : xs2.length = xs.length - l2 := by simp [xs2, l2]
  have hDepthPos : 1 ≤ depth := by
    cases depth with
    | zero => simp at hDepth; omega
    | succ d => omega
  have hPow2 : 2 ^ depth = 2 * 2 ^ (depth - 1) := by
    conv => lhs; rw [show depth = (depth - 1) + 1 by omega, Nat.pow_succ]
    omega
  have hLe1 : xs1.length ≤ 2 ^ (depth - 1) := by omega
  have hLe2 : xs2.length ≤ 2 ^ (depth - 1) := by omega
  have hUshr : BitVec.ofNat 64 xs.length >>> 1 = BitVec.ofNat 64 l2 :=
    bv64_ushr1_ofNat (by omega)
  have hShl : BitVec.ofNat 64 l2 <<< 6 = BitVec.ofNat 64 (64 * l2) :=
    bv64_shl6_ofNat (by omega)
  let mid := first + BitVec.ofNat 64 (64 * l2)
  let buffMid := buff + BitVec.ofNat 64 (64 * l2)
  let W := ptsToUninit (ab 0) 32 ∗ Movable64Sp3MovedArray first xs.length ∗
    Movable64Sp3Array buff (stableSort lt xs) ∗ cmpMem -∗ |==> Q
  have hSplitArr : Movable64Sp3Array first xs =
      (Movable64Sp3Array first xs1 ∗ Movable64Sp3Array mid xs2) :=
    mov64Sp3Array_split_at first xs l2 (by omega)
  have hSplitBuff : ptsToUninit buff (64 * xs.length) =
      (ptsToUninit buff (64 * l2) ∗ ptsToUninit buffMid (64 * (xs.length - l2))) :=
    ptsToUninit_mov64Sp3_split_at buff l2 xs.length (by omega) (by omega)
  have hPreEq :
      ptsToUninit (ab 0) 32 ∗ Movable64Sp3Array first xs ∗ ptsToUninit buff (64 * xs.length) ∗
      cmpMem ∗ W =
      Movable64Sp3Array first xs1 ∗ ptsToUninit buff (64 * l2) ∗ cmpMem ∗
      (Movable64Sp3Array mid xs2 ∗ ptsToUninit buffMid (64 * (xs.length - l2)) ∗
       ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 16 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗ W) := by
    rw [hSplitArr, hSplitBuff, ptsToUninit32_split_guard (ab 0)]
    sep_perm
  refine Entails.trans (Entails.of_eq hPreEq) ?_
  prog_steps_block
  rw [hUshr, hShl]
  have hMidAdd : BitVec.ofNat 64 (64 * l2) + first = mid := BitVec.add_comm _ _
  refine wpMove_call_sort (depth - 1) (by omega) l2 first mid (BitVec.ofNat 64 l2) buff
    (BitVec.ofNat 64 l2) xs1
    (by simp [envGetList, envGet, hMidAdd])
    ⟨by simp [mid, hl2Len1], by simp [hl2Len1], rfl, by omega, by omega, hLe1,
     fun _ => ⟨hBuff.1, by omega⟩, fun y hy => hVal y (List.mem_of_mem_take hy)⟩ ?_
  prog_steps_block
  have hSubLen : BitVec.ofNat 64 xs.length - BitVec.ofNat 64 l2 =
      BitVec.ofNat 64 (xs.length - l2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have h1 : xs.length < 2 ^ 64 := by omega
    have h2 : l2 < 2 ^ 64 := by omega
    have h3 : xs.length - l2 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3]
    rw [show 2 ^ 64 - l2 + xs.length = 2 ^ 64 + (xs.length - l2) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt h3]
  have hBuffMidToNat : buffMid.toNat = buff.toNat + 64 * l2 := by
    dsimp only [buffMid]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
  refine Entails.trans (Entails.of_eq (by sep_perm) : _ ⊢
    Movable64Sp3Array mid xs2 ∗ ptsToUninit buffMid (64 * (xs.length - l2)) ∗ cmpMem ∗
    (Movable64Sp3Array first (stableSort lt xs1) ∗ ptsToUninit buff (64 * l2) ∗
     ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 16 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗ W)) ?_
  refine wpMove_call_sort (depth - 1) (by omega) (xs.length - l2) mid
    (first + BitVec.ofNat 64 (64 * xs.length)) (BitVec.ofNat 64 (xs.length - l2))
    buffMid (BitVec.ofNat 64 (xs.length - l2)) xs2
    (by simp [envGetList, envGet, hMidAdd, hSubLen, buffMid])
    ⟨by dsimp only [mid]; rw [hl2Len2, bv64_add_64_mul_add]; congr 2; omega,
     by simp [hl2Len2], rfl, by omega, by omega, hLe2,
     fun _ => ⟨by omega, by omega⟩, fun y hy => hVal y (List.mem_of_mem_drop hy)⟩ ?_
  prog_steps_block
  have hNe0 : (BitVec.ofNat 64 (64 * l2) == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro heq
    have hnat := congrArg BitVec.toNat heq
    have hlt64 : 64 * l2 < 2 ^ 64 := by omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hnat
    have hz : (0#64 : BitVec 64).toNat = 0 := rfl
    omega
  simp only [hNe0, Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  have hNeMid : (first + BitVec.ofNat 64 (64 * xs.length) == BitVec.ofNat 64 (64 * l2) + first) = false := by
    rw [hMidAdd, beq_eq_false_iff_ne]
    exact bv64_add_64_mul_ne hBound (by omega) (by omega)
  simp only [hNeMid, Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  let s1 := stableSort lt xs1
  let s2 := stableSort lt xs2
  have hs1Len : s1.length = l2 := by rw [stableSort_length, hl2Len1]
  have hs2Len : s2.length = xs.length - l2 := by rw [stableSort_length, hl2Len2]
  have hLastEq : first + BitVec.ofNat 64 (64 * xs.length) = mid + BitVec.ofNat 64 (64 * s2.length) := by
    dsimp only [mid]; rw [hs2Len, bv64_add_64_mul_add]; congr 2; omega
  have hMidEq : BitVec.ofNat 64 (64 * l2) + first = mid := hMidAdd
  rw [hLastEq, hMidEq]
  have hArgs36 :
      [Val.int .w64 buff, Val.int .w64 first,
       Val.int .w64 (mid + BitVec.ofNat 64 (64 * s2.length)),
       Val.int .w64 (ab 0 + 32#64), Val.int .w64 mid, Val.int .w64 mid] =
      [Val.int .w64 buff, Val.int .w64 first,
       Val.int .w64 (mid + BitVec.ofNat 64 (64 * s2.length)),
       Val.int .w64 (ab 0 + 32#64), Val.int .w64 mid,
       Val.int .w64 (first + BitVec.ofNat 64 (64 * s1.length))] := by
    simp [mid, hs1Len]
  rw [hArgs36]
  have hOff16 : ab 0 + 8#64 + 8#64 = ab 0 + 16#64 := by bv_omega
  rw [hOff16]
  have hMergeEq : stableMerge lt s1 s2 = stableSort lt xs :=
    stableSort_take_drop_merge hord xs l2
  refine Entails.trans ?_ (blk36_ok hPost buff xs.length s1 s2 buff first mid 0#64
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun x hx => hVal x (List.mem_of_mem_take ((stableSort_mem).mp hx)))
    (fun y hy => hVal y (List.mem_of_mem_drop ((stableSort_mem).mp hy))))
  have hTo36 :
      ptsTo (ab 0 + 16#64) .full (leBytes64 (ab 0 + 24#64)) ∗
      ptsTo (ab 0 + 8#64) .full (leBytes64 buff) ∗
      ptsTo (ab 0 + 24#64) .full (leBytes64 0#64) ∗
      Movable64Sp3Array mid s2 ∗ ptsToUninit buffMid (64 * (xs.length - l2)) ∗
      cmpMem ∗ Movable64Sp3Array first s1 ∗ ptsToUninit buff (64 * l2) ∗
      ptsToUninit (ab 0) 8 ∗ W =
      GuardStack ab buff 0#64 ∗
      Movable64Sp3Array first s1 ∗
      Movable64Sp3Array mid s2 ∗
      ptsToUninit buff (64 * (s1.length + s2.length)) ∗ cmpMem ∗ W := by
    rw [show s1.length + s2.length = xs.length by omega, hSplitBuff]
    unfold GuardStack ptsToU64; sep_perm
  refine Entails.trans (Entails.of_eq hTo36) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))))
  rw [hMergeEq]
  have hJoinMoved : Movable64Sp3MovedArray first s1.length ∗ Movable64Sp3MovedArray mid s2.length =
      Movable64Sp3MovedArray first xs.length := by
    rw [hs1Len, hs2Len, ← mov64Sp3MovedArray_append first l2 (xs.length - l2),
        Nat.add_sub_cancel' (by omega)]
  refine Entails.trans (Entails.of_eq (by
    rw [← hJoinMoved]; sep_perm) : _ ⊢
    W ∗ (ptsToUninit (ab 0) 32 ∗ Movable64Sp3MovedArray first xs.length ∗
      Movable64Sp3Array buff (stableSort lt xs) ∗ cmpMem)) ?_
  exact sepImp_elim (Entails.refl _)

end VerifiedLibraries.Libcxx.Sort

end
