/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import VerifiedLibraries.Libcxx.Proofs.Pure.Deque
public import VerifiedLibraries.Libcxx.Proofs.Containers.ElemRep
import ProofLib.Arm64.Sep.Tactics

set_option autoImplicit false

/-!
# Parametric LLVM `libc++` `std::__1::deque<T>` Separation-Logic Representations (`VerifiedLibraries.Libcxx.Proofs.Containers.DequeAt`)

Higher-order, allocator- and element-parametric separation-logic representations for LLVM `libc++`
ABI v1 (`_LIBCPP_ABI_VERSION = 1`, 64-bit little-endian) `std::__1::deque<T>`:
- `CxxSplitBufferPtrsAt`: backing `std::__split_buffer<T*>` map pointer array with front/back
  uninitialized spare capacity and block-pointer focus/push/pop lemmas.
- `CxxDequeBlockSlotAt`: ownership of one fixed-capacity `elemSize * dequeBlockCap elemSize` block
  with leading/trailing uninitialized slots and `CxxElemsAt` active slice.
- `CxxDequeBlocksAt`: recursive multi-block ownership aligned with `Pure.Deque` chunking, with
  `CxxFocus` random access and front/back push/pop/block-growth framing lemmas.
- `CxxDequeAtRaw` & `CxxDequeAt`: 48-byte `std::__1::deque<T>` header plus map and blocks, with
  empty construction, `CxxFocus` element/front/back accessors, and monotonicity.
-/

public section

namespace VerifiedLibraries.Libcxx

open AtomSep
open VerifiedLibraries.Libcxx.Pure

/-! ## Private Arithmetic, List, & Separation Helpers -/

private theorem bv64_add_ofNat_add (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem length_flatMap_leBytes64 (bs : List (BitVec 64)) :
    (bs.flatMap AsmCore.leBytes64).length = 8 * bs.length := by
  induction bs with
  | nil => simp
  | cons _ _ ih => simp only [List.flatMap_cons, List.length_append, length_leBytes64, List.length_cons, ih]; omega

private theorem div_sub_add_one {a B : Nat} (hB : 0 < B) (hge : B ≤ a) :
    a / B = (a - B) / B + 1 := by
  have h : a = (a - B) + B := by omega
  conv => lhs; rw [h]
  exact Nat.add_div_right (a - B) hB

private theorem mod_sub_eq {a B : Nat} (hge : B ≤ a) : a % B = (a - B) % B := by
  have h : a = (a - B) + B := by omega
  conv => lhs; rw [h]
  exact Nat.add_mod_right (a - B) B

private theorem dequeBlockIdx_sub {B s i : Nat} (hB : 0 < B) (hge : B ≤ s) :
    dequeBlockIdx B s i = dequeBlockIdx B (s - B) i + 1 := by
  unfold dequeBlockIdx
  have hsub : s + i - B = s - B + i := by omega
  rw [div_sub_add_one hB (by omega), hsub]

private theorem dequeSlotIdx_sub {B s i : Nat} (hge : B ≤ s) :
    dequeSlotIdx B s i = dequeSlotIdx B (s - B) i := by
  unfold dequeSlotIdx
  have hsub : s + i - B = s - B + i := by omega
  rw [mod_sub_eq (by omega), hsub]

private theorem ptsToUninit_split_at (p : BitVec 64) (s a b : Nat) (h264 : s * (a + b) ≤ 2 ^ 64) :
    ptsToUninit p (s * (a + b)) =
      (ptsToUninit p (s * a) ∗ ptsToUninit (p + BitVec.ofNat 64 (s * a)) (s * b)) := by
  rw [Nat.mul_add] at h264 ⊢
  exact ptsToUninit_add h264

private theorem ptsToUninit_split_first (p : BitVec 64) (s n : Nat) (hn : 0 < n) (h264 : s * n ≤ 2 ^ 64) :
    ptsToUninit p (s * n) =
      (ptsToUninit p s ∗ ptsToUninit (p + BitVec.ofNat 64 s) (s * (n - 1))) := by
  have h : n = 1 + (n - 1) := by omega
  have hsp := ptsToUninit_split_at p s 1 (n - 1) (by rw [← h]; exact h264)
  rw [← h, Nat.mul_one] at hsp
  exact hsp

private theorem ptsToUninit_split_last (p : BitVec 64) (s n : Nat) (hn : 0 < n) (h264 : s * n ≤ 2 ^ 64) :
    ptsToUninit p (s * n) =
      (ptsToUninit p (s * (n - 1)) ∗ ptsToUninit (p + BitVec.ofNat 64 (s * (n - 1))) s) := by
  have h : n = (n - 1) + 1 := by omega
  have hsp := ptsToUninit_split_at p s (n - 1) 1 (by rw [← h]; exact h264)
  rw [← h, Nat.mul_one] at hsp
  exact hsp

private theorem list_decomp_at {α : Type} (xs : List α) {k : Nat} (hk : k < xs.length) :
    xs = xs.take k ++ [xs[k]'hk] ++ xs.drop (k + 1) := by
  have h1 := (List.take_append_drop k xs).symm
  rw [List.drop_eq_getElem_cons hk] at h1
  exact h1.trans (by simp)

private theorem list_take_set_of_lt {α : Type} (xs : List α) {i n : Nat} (h : i < n) (y : α) :
    (xs.set i y).take n = (xs.take n).set i y := by
  induction xs generalizing i n with
  | nil => simp
  | cons a rest ih =>
    cases n with
    | zero => omega
    | succ m =>
      cases i with
      | zero => simp
      | succ j => simp only [List.set_cons_succ, List.take_succ_cons]; exact congrArg (a :: ·) (ih (by omega))

private theorem list_take_set_of_ge {α : Type} (xs : List α) {i n : Nat} (h : n ≤ i) (y : α) :
    (xs.set i y).take n = xs.take n := by
  induction xs generalizing i n with
  | nil => simp
  | cons a rest ih =>
    cases n with
    | zero => simp
    | succ m =>
      cases i with
      | zero => omega
      | succ j => simp only [List.set_cons_succ, List.take_succ_cons]; exact congrArg (a :: ·) (ih (by omega))

private theorem list_drop_set_of_lt {α : Type} (xs : List α) {i n : Nat} (h : i < n) (y : α) :
    (xs.set i y).drop n = xs.drop n := by
  induction xs generalizing i n with
  | nil => simp
  | cons a rest ih =>
    cases n with
    | zero => omega
    | succ m =>
      cases i with
      | zero => simp
      | succ j => simp only [List.set_cons_succ, List.drop_succ_cons]; exact ih (by omega)

private theorem list_drop_set_of_ge {α : Type} (xs : List α) {i n : Nat} (h : n ≤ i) (y : α) :
    (xs.set i y).drop n = (xs.drop n).set (i - n) y := by
  induction xs generalizing i n with
  | nil => simp
  | cons a rest ih =>
    cases n with
    | zero => simp
    | succ m =>
      cases i with
      | zero => omega
      | succ j => simp only [List.set_cons_succ, List.drop_succ_cons, Nat.succ_sub_succ_eq_sub]; exact ih (by omega)

private theorem cxxFocus_map {C₁ C₂ T : Type} {elemRep : BitVec 64 → T → SepProp}
    {cRep₁ : C₁ → SepProp} {cRep₂ : C₂ → SepProp} {upd₁ : T → C₁} {upd₂ : T → C₂}
    {p : BitVec 64} {x : T} {R : SepProp}
    (h : ∀ y, (cRep₁ (upd₁ y) ∗ R) ⊢ cRep₂ (upd₂ y)) :
    (CxxFocus elemRep cRep₁ upd₁ p x ∗ R) ⊢ CxxFocus elemRep cRep₂ upd₂ p x := by
  refine CxxFocus.intro (R := (∀ₛ y, elemRep p y -∗ cRep₁ (upd₁ y)) ∗ R)
    (by unfold CxxFocus; sep_perm) fun y =>
    Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left R (CxxFocus.close elemRep cRep₁ upd₁ p y)) (h y))

private theorem frame_forall_wand {T : Type} {A R : SepProp} {B C Q : T → SepProp}
    (h : ∀ x, (C x ∗ R) ⊢ Q x) :
    ((A ∗ (∀ₛ x, B x -∗ C x)) ∗ R) ⊢ A ∗ (∀ₛ x, B x -∗ Q x) := by
  refine Entails.trans (by sep_perm : _ ⊢ A ∗ ((∀ₛ x, B x -∗ C x) ∗ R))
    (sepConj_mono_right A (sepForall_intro fun x => sepImp_intro ?_))
  refine Entails.trans (by sep_perm : _ ⊢ (B x ∗ (∀ₛ y, B y -∗ C y)) ∗ R)
    (Entails.trans (sepConj_mono_left R
      (Entails.trans (sepConj_mono_right _ (sepForall_elim _ x)) (sepImp_mp_symm _ _))) (h x))

private theorem frame_wand {A B C R Q : SepProp} (h : (C ∗ R) ⊢ Q) :
    ((A ∗ (B -∗ C)) ∗ R) ⊢ A ∗ (B -∗ Q) := by
  refine Entails.trans (by sep_perm : _ ⊢ A ∗ ((B -∗ C) ∗ R))
    (sepConj_mono_right A (sepImp_intro ?_))
  exact Entails.trans (by sep_perm : _ ⊢ (B ∗ (B -∗ C)) ∗ R)
    (Entails.trans (sepConj_mono_left R (sepImp_mp_symm B C)) h)

/-! ## 1. Split-Buffer Pointer Map (`CxxSplitBufferPtrsAt`) -/

/-- Backing pointer buffer (`std::__split_buffer<T*>`) of a `std::__1::deque<T>`: either empty
    (`mapCap = 0`, `mapFirst = 0#64`) or owning `block mapFirst (8 * mapCap)` partitioned into
    `frontSpare` uninitialized prefix slots, `blocks.length` active 8-byte block pointers, and
    `mapCap - frontSpare - blocks.length` uninitialized suffix slots. -/
@[expose] def CxxSplitBufferPtrsAt (block : BitVec 64 → Nat → SepProp)
    (mapFirst : BitVec 64) (mapCap frontSpare : Nat) (blocks : List (BitVec 64)) : SepProp :=
  if mapCap = 0 then
    ⌜mapFirst = 0#64 ∧ frontSpare = 0 ∧ blocks = []⌝
  else
    ⌜mapFirst ≠ 0#64 ∧ frontSpare + blocks.length ≤ mapCap ∧
      mapFirst.toNat + 8 * mapCap ≤ 2 ^ 64⌝ ∗
    block mapFirst (8 * mapCap) ∗
    ptsToUninit mapFirst (8 * frontSpare) ∗
    ptsTo (mapFirst + BitVec.ofNat 64 (8 * frontSpare)) .full
      (blocks.flatMap AsmCore.leBytes64) ∗
    ptsToUninit (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length)))
      (8 * (mapCap - frontSpare - blocks.length))

/-- Covariance of `CxxSplitBufferPtrsAt` in `block`. -/
theorem cxxSplitBufferPtrsAt_mono {block₁ block₂ : BitVec 64 → Nat → SepProp}
    (hblock : ∀ p n, block₁ p n ⊢ block₂ p n)
    (mapFirst : BitVec 64) (mapCap frontSpare : Nat) (blocks : List (BitVec 64)) :
    CxxSplitBufferPtrsAt block₁ mapFirst mapCap frontSpare blocks ⊢
      CxxSplitBufferPtrsAt block₂ mapFirst mapCap frontSpare blocks := by
  unfold CxxSplitBufferPtrsAt; split
  · exact Entails.rfl
  · exact sepConj_mono_right _ (sepConj_mono_left _ (hblock mapFirst (8 * mapCap)))

/-- Empty map buffer (`mapCap = 0`, `mapFirst = 0#64`). -/
theorem cxxSplitBufferPtrsAt_empty (block : BitVec 64 → Nat → SepProp) :
    emp ⊢ CxxSplitBufferPtrsAt block 0#64 0 0 [] := by
  unfold CxxSplitBufferPtrsAt; simp only [↓reduceIte]
  exact pure_intro ⟨trivial, trivial, trivial⟩

/-- Focus active block pointer `k < blocks.length` at map slot `frontSpare + k`, returning a
    read-only closing wand back to `CxxSplitBufferPtrsAt`. -/
theorem cxxSplitBufferPtrsAt_focus_block {block : BitVec 64 → Nat → SepProp}
    {mapFirst : BitVec 64} {mapCap frontSpare : Nat}
    {blocks : List (BitVec 64)} {k : Nat} (hk : k < blocks.length) :
    CxxSplitBufferPtrsAt block mapFirst mapCap frontSpare blocks ⊢
      ptsToU64 (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + k))) .full (blocks[k]'hk) ∗
      (ptsToU64 (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + k))) .full (blocks[k]'hk) -∗
        CxxSplitBufferPtrsAt block mapFirst mapCap frontSpare blocks) := by
  unfold CxxSplitBufferPtrsAt
  by_cases hcap : mapCap = 0
  · subst hcap; simp only [↓reduceIte]; exact pure_elim fun ⟨_, _, hnil⟩ => by subst hnil; cases hk
  · simp only [hcap, ↓reduceIte]
    refine pure_sepConj_elim_left fun hpure => ?_
    have htk : (blocks.take k).length = k := by rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)]
    have hflat : blocks.flatMap AsmCore.leBytes64 =
        (blocks.take k).flatMap AsmCore.leBytes64 ++ AsmCore.leBytes64 (blocks[k]'hk) ++
        (blocks.drop (k + 1)).flatMap AsmCore.leBytes64 := by
      conv => lhs; rw [list_decomp_at blocks hk]
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have h12 : ((blocks.take k).flatMap AsmCore.leBytes64).length +
        (AsmCore.leBytes64 (blocks[k]'hk)).length ≤ 2 ^ 64 := by
      rw [length_flatMap_leBytes64, htk, length_leBytes64]; omega
    have h123 : ((blocks.take k).flatMap AsmCore.leBytes64 ++ AsmCore.leBytes64 (blocks[k]'hk)).length +
        ((blocks.drop (k + 1)).flatMap AsmCore.leBytes64).length ≤ 2 ^ 64 := by
      rw [← List.length_append, ← hflat, length_flatMap_leBytes64]; omega
    have hsplit :
        ptsTo (mapFirst + BitVec.ofNat 64 (8 * frontSpare)) .full (blocks.flatMap AsmCore.leBytes64) =
        (ptsTo (mapFirst + BitVec.ofNat 64 (8 * frontSpare)) .full ((blocks.take k).flatMap AsmCore.leBytes64) ∗
         ptsToU64 (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + k))) .full (blocks[k]'hk) ∗
         ptsTo (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + k + 1))) .full
           ((blocks.drop (k + 1)).flatMap AsmCore.leBytes64)) := by
      rw [hflat, ptsTo_append h123, ptsTo_append h12, List.length_append, length_flatMap_leBytes64,
        htk, length_leBytes64, bv64_add_ofNat_add, bv64_add_ofNat_add, sepConj_assoc]
      have ha1 : 8 * frontSpare + 8 * k = 8 * (frontSpare + k) := by omega
      have ha2 : 8 * frontSpare + (8 * k + 8) = 8 * (frontSpare + k + 1) := by omega
      rw [ha1, ha2]; rfl
    rw [hsplit]
    let slot := ptsToU64 (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + k))) .full (blocks[k]'hk)
    refine Entails.trans (by sep_perm : _ ⊢ slot ∗ (block mapFirst (8 * mapCap) ∗
      ptsToUninit mapFirst (8 * frontSpare) ∗
      ptsTo (mapFirst + BitVec.ofNat 64 (8 * frontSpare)) .full ((blocks.take k).flatMap AsmCore.leBytes64) ∗
      ptsTo (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + k + 1))) .full
        ((blocks.drop (k + 1)).flatMap AsmCore.leBytes64) ∗
      ptsToUninit (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length)))
        (8 * (mapCap - frontSpare - blocks.length)))) ?_
    exact sepConj_mono_right slot (sepImp_intro (pure_sepConj_intro_left hpure (by sep_perm)))

/-- Consume one back-spare map slot (`frontSpare + blocks.length < mapCap`) to append `newBlk`
    at the back of `blocks`. -/
theorem cxxSplitBufferPtrsAt_push_back_block {block : BitVec 64 → Nat → SepProp}
    {mapFirst : BitVec 64} {mapCap frontSpare : Nat} {blocks : List (BitVec 64)}
    (hspare : frontSpare + blocks.length < mapCap) :
    CxxSplitBufferPtrsAt block mapFirst mapCap frontSpare blocks ⊢
      ptsToUninit (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length))) 8 ∗
      (∀ₛ newBlk,
        ptsToU64 (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length))) .full newBlk -∗
        CxxSplitBufferPtrsAt block mapFirst mapCap frontSpare (blocks ++ [newBlk])) := by
  have hcap : mapCap ≠ 0 := by omega
  unfold CxxSplitBufferPtrsAt; simp only [hcap, ↓reduceIte]
  refine pure_sepConj_elim_left fun hpure => ?_
  have hsp := ptsToUninit_split_first
    (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length))) 8
    (mapCap - frontSpare - blocks.length) (by omega) (by omega)
  rw [bv64_add_ofNat_add] at hsp
  have hsub : mapCap - frontSpare - blocks.length - 1 = mapCap - frontSpare - (blocks.length + 1) := by omega
  have haddr : 8 * (frontSpare + blocks.length) + 8 = 8 * (frontSpare + (blocks.length + 1)) := by omega
  rw [hsub, haddr] at hsp
  rw [hsp]
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToUninit (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length))) 8 ∗
        (block mapFirst (8 * mapCap) ∗ ptsToUninit mapFirst (8 * frontSpare) ∗
         ptsTo (mapFirst + BitVec.ofNat 64 (8 * frontSpare)) .full (blocks.flatMap AsmCore.leBytes64) ∗
         ptsToUninit (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + (blocks.length + 1))))
           (8 * (mapCap - frontSpare - (blocks.length + 1))))) ?_
  refine sepConj_mono_right _ (sepForall_intro fun newBlk => sepImp_intro ?_)
  simp only [List.length_append, List.length_singleton, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  have happ : (blocks.flatMap AsmCore.leBytes64).length + (AsmCore.leBytes64 newBlk).length ≤ 2 ^ 64 := by
    rw [length_flatMap_leBytes64, length_leBytes64]; omega
  rw [ptsTo_append happ, length_flatMap_leBytes64, bv64_add_ofNat_add]
  have hm : 8 * frontSpare + 8 * blocks.length = 8 * (frontSpare + blocks.length) := by omega
  rw [hm]
  exact pure_sepConj_intro_left ⟨hpure.1, by omega, hpure.2.2⟩ (by unfold ptsToU64; sep_perm)

/-- Consume one front-spare map slot (`0 < frontSpare`) to prepend `newBlk` to `blocks`. -/
theorem cxxSplitBufferPtrsAt_push_front_block {block : BitVec 64 → Nat → SepProp}
    {mapFirst : BitVec 64} {mapCap frontSpare : Nat} {blocks : List (BitVec 64)}
    (hspare : 0 < frontSpare) :
    CxxSplitBufferPtrsAt block mapFirst mapCap frontSpare blocks ⊢
      ptsToUninit (mapFirst + BitVec.ofNat 64 (8 * (frontSpare - 1))) 8 ∗
      (∀ₛ newBlk,
        ptsToU64 (mapFirst + BitVec.ofNat 64 (8 * (frontSpare - 1))) .full newBlk -∗
        CxxSplitBufferPtrsAt block mapFirst mapCap (frontSpare - 1) (newBlk :: blocks)) := by
  unfold CxxSplitBufferPtrsAt
  by_cases hcap : mapCap = 0
  · subst hcap; simp only [↓reduceIte]; exact pure_elim fun ⟨_, h0, _⟩ => by omega
  · simp only [hcap, ↓reduceIte]
    refine pure_sepConj_elim_left fun hpure => ?_
    rw [ptsToUninit_split_last mapFirst 8 frontSpare hspare (by omega)]
    refine Entails.trans (by sep_perm :
      _ ⊢ ptsToUninit (mapFirst + BitVec.ofNat 64 (8 * (frontSpare - 1))) 8 ∗
          (block mapFirst (8 * mapCap) ∗ ptsToUninit mapFirst (8 * (frontSpare - 1)) ∗
           ptsTo (mapFirst + BitVec.ofNat 64 (8 * frontSpare)) .full (blocks.flatMap AsmCore.leBytes64) ∗
           ptsToUninit (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length)))
             (8 * (mapCap - frontSpare - blocks.length)))) ?_
    refine sepConj_mono_right _ (sepForall_intro fun newBlk => sepImp_intro ?_)
    simp only [List.length_cons, List.flatMap_cons]
    refine pure_sepConj_intro_left ⟨hpure.1, by omega, hpure.2.2⟩ ?_
    have hcons : (AsmCore.leBytes64 newBlk).length + (blocks.flatMap AsmCore.leBytes64).length ≤ 2 ^ 64 := by
      rw [length_leBytes64, length_flatMap_leBytes64]; omega
    rw [ptsTo_append hcons, length_leBytes64, bv64_add_ofNat_add]
    have h1 : 8 * (frontSpare - 1) + 8 = 8 * frontSpare := by omega
    have h2 : frontSpare - 1 + (blocks.length + 1) = frontSpare + blocks.length := by omega
    have h3 : mapCap - (frontSpare - 1) - (blocks.length + 1) = mapCap - frontSpare - blocks.length := by omega
    rw [h1, h2, h3]; unfold ptsToU64; sep_perm

/-- Release the front map slot holding `b0` back into the front-spare uninitialized region
    (`frontSpare + 1`). -/
theorem cxxSplitBufferPtrsAt_pop_front_block {block : BitVec 64 → Nat → SepProp}
    {mapFirst : BitVec 64} {mapCap frontSpare : Nat} {b0 : BitVec 64} {rest : List (BitVec 64)} :
    CxxSplitBufferPtrsAt block mapFirst mapCap frontSpare (b0 :: rest) ⊢
      |==> CxxSplitBufferPtrsAt block mapFirst mapCap (frontSpare + 1) rest := by
  unfold CxxSplitBufferPtrsAt
  by_cases hcap : mapCap = 0
  · subst hcap; simp only [↓reduceIte]; exact pure_elim fun ⟨_, _, hnil⟩ => by cases hnil
  · simp only [hcap, ↓reduceIte]
    refine pure_sepConj_elim_left fun hpure => ?_
    simp only [List.length_cons, List.flatMap_cons] at hpure ⊢
    have hcons : (AsmCore.leBytes64 b0).length + (rest.flatMap AsmCore.leBytes64).length ≤ 2 ^ 64 := by
      rw [length_leBytes64, length_flatMap_leBytes64]; omega
    rw [ptsTo_append hcons, length_leBytes64, bv64_add_ofNat_add]
    have h1 : 8 * frontSpare + 8 = 8 * (frontSpare + 1) := by omega
    rw [h1]
    have h0_u := AtomSep.ptsToU64_to_uninit (mapFirst + BitVec.ofNat 64 (8 * frontSpare)) b0
    refine Entails.trans (by sep_perm :
      _ ⊢ ptsTo (mapFirst + BitVec.ofNat 64 (8 * frontSpare)) .full (AsmCore.leBytes64 b0) ∗
          (block mapFirst (8 * mapCap) ∗ ptsToUninit mapFirst (8 * frontSpare) ∗
           ptsTo (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + 1))) .full (rest.flatMap AsmCore.leBytes64) ∗
           ptsToUninit (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + (rest.length + 1))))
             (8 * (mapCap - frontSpare - (rest.length + 1))))) ?_
    refine Entails.trans (sepConj_mono_left _ h0_u) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
    refine pure_sepConj_intro_left ⟨hpure.1, by omega, hpure.2.2⟩ ?_
    have hsp := ptsToUninit_split_last mapFirst 8 (frontSpare + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hsp
    have h2 : frontSpare + 1 + rest.length = frontSpare + (rest.length + 1) := by omega
    have h3 : mapCap - (frontSpare + 1) - rest.length = mapCap - frontSpare - (rest.length + 1) := by omega
    rw [hsp, h2, h3]; sep_perm

/-- Release the last map slot holding `bLast` back into the back-spare uninitialized region. -/
theorem cxxSplitBufferPtrsAt_pop_back_block {block : BitVec 64 → Nat → SepProp}
    {mapFirst : BitVec 64} {mapCap frontSpare : Nat} {init : List (BitVec 64)} {bLast : BitVec 64} :
    CxxSplitBufferPtrsAt block mapFirst mapCap frontSpare (init ++ [bLast]) ⊢
      |==> CxxSplitBufferPtrsAt block mapFirst mapCap frontSpare init := by
  unfold CxxSplitBufferPtrsAt
  by_cases hcap : mapCap = 0
  · subst hcap; simp only [↓reduceIte]; exact pure_elim fun ⟨_, _, hnil⟩ => by simp at hnil
  · simp only [hcap, ↓reduceIte]
    refine pure_sepConj_elim_left fun hpure => ?_
    simp only [List.length_append, List.length_singleton, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil] at hpure ⊢
    have happ : (init.flatMap AsmCore.leBytes64).length + (AsmCore.leBytes64 bLast).length ≤ 2 ^ 64 := by
      rw [length_flatMap_leBytes64, length_leBytes64]; omega
    rw [ptsTo_append happ, length_flatMap_leBytes64, bv64_add_ofNat_add]
    have h1 : 8 * frontSpare + 8 * init.length = 8 * (frontSpare + init.length) := by omega
    rw [h1]
    have hlast_u := AtomSep.ptsToU64_to_uninit (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + init.length))) bLast
    refine Entails.trans (by sep_perm :
      _ ⊢ ptsTo (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + init.length))) .full (AsmCore.leBytes64 bLast) ∗
          (block mapFirst (8 * mapCap) ∗ ptsToUninit mapFirst (8 * frontSpare) ∗
           ptsTo (mapFirst + BitVec.ofNat 64 (8 * frontSpare)) .full (init.flatMap AsmCore.leBytes64) ∗
           ptsToUninit (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + (init.length + 1))))
             (8 * (mapCap - frontSpare - (init.length + 1))))) ?_
    refine Entails.trans (sepConj_mono_left _ hlast_u) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
    refine pure_sepConj_intro_left ⟨hpure.1, by omega, hpure.2.2⟩ ?_
    have hsp := ptsToUninit_split_first
      (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + init.length))) 8
      (mapCap - frontSpare - init.length) (by omega) (by omega)
    rw [bv64_add_ofNat_add] at hsp
    have h2 : 8 * (frontSpare + init.length) + 8 = 8 * (frontSpare + (init.length + 1)) := by omega
    have h3 : mapCap - frontSpare - init.length - 1 = mapCap - frontSpare - (init.length + 1) := by omega
    rw [h2, h3] at hsp
    rw [hsp]; sep_perm

/-- Reclaim a non-empty-capacity `CxxSplitBufferPtrsAt` (`mapCap ≠ 0`) back into its raw
    allocator `block` and full `8 * mapCap`-byte uninitialized region via `|==>`. -/
theorem cxxSplitBufferPtrsAt_reclaim_full {block : BitVec 64 → Nat → SepProp}
    {mapFirst : BitVec 64} {mapCap frontSpare : Nat} {blocks : List (BitVec 64)}
    (hcap : mapCap ≠ 0) :
    CxxSplitBufferPtrsAt block mapFirst mapCap frontSpare blocks ⊢
      |==> (block mapFirst (8 * mapCap) ∗ ptsToUninit mapFirst (8 * mapCap)) := by
  unfold CxxSplitBufferPtrsAt; simp only [hcap, ↓reduceIte]
  refine pure_sepConj_elim_left fun ⟨_, hle, hbnd⟩ => ?_
  have hu := AtomSep.ptsTo_uninit_of_full
    (mapFirst + BitVec.ofNat 64 (8 * frontSpare)) (blocks.flatMap AsmCore.leBytes64)
  rw [length_flatMap_leBytes64] at hu
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsTo (mapFirst + BitVec.ofNat 64 (8 * frontSpare)) .full (blocks.flatMap AsmCore.leBytes64) ∗
        (block mapFirst (8 * mapCap) ∗ ptsToUninit mapFirst (8 * frontSpare) ∗
         ptsToUninit (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length)))
           (8 * (mapCap - frontSpare - blocks.length)))) ?_
  refine Entails.trans (sepConj_mono_left _ hu) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
  have h1 := ptsToUninit_split_at mapFirst 8 frontSpare blocks.length (by omega)
  have h2 := ptsToUninit_split_at mapFirst 8 (frontSpare + blocks.length)
    (mapCap - frontSpare - blocks.length) (by omega)
  have hsum : frontSpare + blocks.length + (mapCap - frontSpare - blocks.length) = mapCap := by omega
  rw [hsum] at h2
  rw [h2, h1]; sep_perm

/-- Reclaim `CxxSplitBufferPtrsAt` back into its raw allocator `block` and full `8 * mapCap`-byte
    uninitialized region whenever `mapFirst ≠ 0#64`. -/
theorem cxxSplitBufferPtrsAt_reclaim_full_of_ne {block : BitVec 64 → Nat → SepProp}
    {mapFirst : BitVec 64} {mapCap frontSpare : Nat} {blocks : List (BitVec 64)}
    (hne : mapFirst ≠ 0#64) :
    CxxSplitBufferPtrsAt block mapFirst mapCap frontSpare blocks ⊢
      |==> (block mapFirst (8 * mapCap) ∗ ptsToUninit mapFirst (8 * mapCap)) := by
  by_cases hcap : mapCap = 0
  · subst hcap; unfold CxxSplitBufferPtrsAt; simp only [↓reduceIte]
    exact pure_elim fun ⟨h0, _, _⟩ => absurd h0 hne
  · exact cxxSplitBufferPtrsAt_reclaim_full hcap

/-- Construct an empty `CxxSplitBufferPtrsAt` at any `frontSpare ≤ mapCap` (`0 < mapCap`) from a
    freshly allocated `8 * mapCap`-byte buffer. -/
theorem cxxSplitBufferPtrsAt_fresh {block : BitVec 64 → Nat → SepProp}
    {mapFirst : BitVec 64} {mapCap frontSpare : Nat}
    (hcap : mapCap ≠ 0) (hne : mapFirst ≠ 0#64)
    (hfront : frontSpare ≤ mapCap) (hbnd : mapFirst.toNat + 8 * mapCap ≤ 2 ^ 64) :
    (block mapFirst (8 * mapCap) ∗ ptsToUninit mapFirst (8 * mapCap)) ⊢
      CxxSplitBufferPtrsAt block mapFirst mapCap frontSpare [] := by
  unfold CxxSplitBufferPtrsAt
  simp only [hcap, ↓reduceIte, List.length_nil, Nat.add_zero, Nat.sub_zero, List.flatMap_nil, ptsTo_nil]
  have hsp := ptsToUninit_split_at mapFirst 8 frontSpare (mapCap - frontSpare) (by omega)
  rw [Nat.add_sub_of_le hfront] at hsp
  rw [hsp]
  exact pure_sepConj_intro_left ⟨hne, hfront, hbnd⟩ (by sep_perm)

/-- Expose the contiguous subrange `[lo, hi)` enclosing `[frontSpare, frontSpare + blocks.length)`
    inside `CxxSplitBufferPtrsAt` as its uninitialized prefix/suffix plus initialized `blocks`
    bytes, returning a closing wand that accepts any `fullBs` of length `8 * (hi - lo)` containing
    `blocks.flatMap leBytes64` at slot offset `frontSpare' - lo` and restores `CxxSplitBufferPtrsAt`
    at `frontSpare'` via `|==>`. -/
theorem cxxSplitBufferPtrsAt_materialize_range {block : BitVec 64 → Nat → SepProp}
    {mapFirst : BitVec 64} {mapCap frontSpare lo hi : Nat} {blocks : List (BitVec 64)}
    (hcap : mapCap ≠ 0) (hlo : lo ≤ frontSpare)
    (hmid : frontSpare + blocks.length ≤ hi) (hhi : hi ≤ mapCap) :
    CxxSplitBufferPtrsAt block mapFirst mapCap frontSpare blocks ⊢
      ⌜mapFirst ≠ 0#64 ∧ frontSpare + blocks.length ≤ mapCap ∧
        mapFirst.toNat + 8 * mapCap ≤ 2 ^ 64⌝ ∗
      ptsToUninit (mapFirst + BitVec.ofNat 64 (8 * lo)) (8 * (frontSpare - lo)) ∗
      ptsTo (mapFirst + BitVec.ofNat 64 (8 * frontSpare)) .full (blocks.flatMap AsmCore.leBytes64) ∗
      ptsToUninit (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length)))
        (8 * (hi - frontSpare - blocks.length)) ∗
      (∀ₛ (frontSpare' : Nat) (fullBs : List (BitVec 8)),
        ⌜lo ≤ frontSpare' ∧ frontSpare' + blocks.length ≤ hi ∧
          fullBs.length = 8 * (hi - lo) ∧
          AtomSep.Pure.readSlice fullBs (8 * (frontSpare' - lo)) (8 * blocks.length) =
            blocks.flatMap AsmCore.leBytes64⌝ -∗
        ptsTo (mapFirst + BitVec.ofNat 64 (8 * lo)) .full fullBs -∗
        |==> CxxSplitBufferPtrsAt block mapFirst mapCap frontSpare' blocks) := by
  unfold CxxSplitBufferPtrsAt; simp only [hcap, ↓reduceIte]
  refine pure_sepConj_elim_left fun hpure => ?_
  have hpre := ptsToUninit_split_at mapFirst 8 lo (frontSpare - lo) (by omega)
  rw [Nat.add_sub_of_le hlo] at hpre
  have hsuf := ptsToUninit_split_at
    (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length))) 8
    (hi - frontSpare - blocks.length) (mapCap - hi) (by omega)
  rw [bv64_add_ofNat_add] at hsuf
  have hsum1 : (hi - frontSpare - blocks.length) + (mapCap - hi) =
      mapCap - frontSpare - blocks.length := by omega
  have haddr1 : 8 * (frontSpare + blocks.length) + 8 * (hi - frontSpare - blocks.length) = 8 * hi := by
    omega
  rw [hsum1, haddr1] at hsuf
  rw [hpre, hsuf]
  refine pure_sepConj_intro_left hpure ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToUninit (mapFirst + BitVec.ofNat 64 (8 * lo)) (8 * (frontSpare - lo)) ∗
        ptsTo (mapFirst + BitVec.ofNat 64 (8 * frontSpare)) .full (blocks.flatMap AsmCore.leBytes64) ∗
        ptsToUninit (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length)))
          (8 * (hi - frontSpare - blocks.length)) ∗
        (block mapFirst (8 * mapCap) ∗ ptsToUninit mapFirst (8 * lo) ∗
         ptsToUninit (mapFirst + BitVec.ofNat 64 (8 * hi)) (8 * (mapCap - hi)))) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepForall_intro fun frontSpare' => sepForall_intro fun fullBs => sepImp_intro ?_)))
  rw [sepConj_comm]
  refine pure_sepConj_elim_left fun ⟨hlo', hhi', hlen, hread⟩ => sepImp_intro ?_
  let off := 8 * (frontSpare' - lo)
  let len := 8 * blocks.length
  have hdecomp : fullBs = fullBs.take off ++ AtomSep.Pure.readSlice fullBs off len ++
      fullBs.drop (off + len) := by
    rw [AtomSep.Pure.readSlice_eq_drop_take, List.append_assoc]
    have hd : fullBs.drop (off + len) = (fullBs.drop off).drop len := by
      rw [List.drop_drop]
    rw [hd, List.take_append_drop, List.take_append_drop]
  have htake_len : (fullBs.take off).length = off := by rw [List.length_take]; omega
  have hdrop_len : (fullBs.drop (off + len)).length = 8 * (hi - frontSpare' - blocks.length) := by
    rw [List.length_drop]; omega
  have h12 : (fullBs.take off).length + (blocks.flatMap AsmCore.leBytes64).length ≤ 2 ^ 64 := by
    rw [htake_len, length_flatMap_leBytes64]; omega
  have h123 : (fullBs.take off ++ blocks.flatMap AsmCore.leBytes64).length +
      (fullBs.drop (off + len)).length ≤ 2 ^ 64 := by
    rw [List.length_append, htake_len, length_flatMap_leBytes64, hdrop_len]; omega
  have hpts : ptsTo (mapFirst + BitVec.ofNat 64 (8 * lo)) .full fullBs =
      (ptsTo (mapFirst + BitVec.ofNat 64 (8 * lo)) .full (fullBs.take off) ∗
       ptsTo (mapFirst + BitVec.ofNat 64 (8 * frontSpare')) .full (blocks.flatMap AsmCore.leBytes64) ∗
       ptsTo (mapFirst + BitVec.ofNat 64 (8 * (frontSpare' + blocks.length))) .full
         (fullBs.drop (off + len))) := by
    conv => lhs; rw [hdecomp, hread]
    rw [ptsTo_append h123, ptsTo_append h12, List.length_append, htake_len,
      length_flatMap_leBytes64, bv64_add_ofNat_add, bv64_add_ofNat_add, sepConj_assoc]
    have ha1 : 8 * lo + off = 8 * frontSpare' := by omega
    have ha2 : 8 * lo + (off + 8 * blocks.length) = 8 * (frontSpare' + blocks.length) := by omega
    rw [ha1, ha2]
  rw [hpts]
  have hu1 := AtomSep.ptsTo_uninit_of_full (mapFirst + BitVec.ofNat 64 (8 * lo)) (fullBs.take off)
  have hu2 := AtomSep.ptsTo_uninit_of_full
    (mapFirst + BitVec.ofNat 64 (8 * (frontSpare' + blocks.length))) (fullBs.drop (off + len))
  rw [htake_len] at hu1
  rw [hdrop_len] at hu2
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsTo (mapFirst + BitVec.ofNat 64 (8 * lo)) .full (fullBs.take off) ∗
        (ptsTo (mapFirst + BitVec.ofNat 64 (8 * (frontSpare' + blocks.length))) .full
          (fullBs.drop (off + len)) ∗
         (block mapFirst (8 * mapCap) ∗ ptsToUninit mapFirst (8 * lo) ∗
          ptsTo (mapFirst + BitVec.ofNat 64 (8 * frontSpare')) .full (blocks.flatMap AsmCore.leBytes64) ∗
          ptsToUninit (mapFirst + BitVec.ofNat 64 (8 * hi)) (8 * (mapCap - hi))))) ?_
  refine Entails.trans (sepConj_mono_left _ hu1) (Entails.trans (bupd_frame_r _ _) ?_)
  refine Entails.trans (bupd_mono (Entails.trans (by sep_perm :
    _ ⊢ ptsTo (mapFirst + BitVec.ofNat 64 (8 * (frontSpare' + blocks.length))) .full
          (fullBs.drop (off + len)) ∗
        (ptsToUninit (mapFirst + BitVec.ofNat 64 (8 * lo)) off ∗
         block mapFirst (8 * mapCap) ∗ ptsToUninit mapFirst (8 * lo) ∗
         ptsTo (mapFirst + BitVec.ofNat 64 (8 * frontSpare')) .full (blocks.flatMap AsmCore.leBytes64) ∗
         ptsToUninit (mapFirst + BitVec.ofNat 64 (8 * hi)) (8 * (mapCap - hi))))
    (Entails.trans (sepConj_mono_left _ hu2) (bupd_frame_r _ _))))
    (Entails.trans (Entails.of_eq (bupd_trans _)) (bupd_mono ?_))
  refine pure_sepConj_intro_left ⟨hpure.1, by omega, hpure.2.2⟩ ?_
  have hpre' := ptsToUninit_split_at mapFirst 8 lo (frontSpare' - lo) (by omega)
  rw [Nat.add_sub_of_le hlo'] at hpre'
  have hsuf' := ptsToUninit_split_at
    (mapFirst + BitVec.ofNat 64 (8 * (frontSpare' + blocks.length))) 8
    (hi - frontSpare' - blocks.length) (mapCap - hi) (by omega)
  rw [bv64_add_ofNat_add] at hsuf'
  have hsum2 : (hi - frontSpare' - blocks.length) + (mapCap - hi) =
      mapCap - frontSpare' - blocks.length := by omega
  have haddr2 : 8 * (frontSpare' + blocks.length) + 8 * (hi - frontSpare' - blocks.length) = 8 * hi := by
    omega
  rw [hsum2, haddr2] at hsuf'
  rw [hpre', hsuf']; sep_perm

/-- Shift `CxxSplitBufferPtrsAt` left by `shift` slots (`0 < shift ≤ frontSpare`) via an in-buffer
    `memmove` (`memmoveInBufSpec` at `base := mapFirst + 8 * (frontSpare - shift)`, `dstOff := 0`,
    `srcOff := 8 * shift`, `n := 8 * blocks.length`). -/
theorem cxxSplitBufferPtrsAt_shift_left {block : BitVec 64 → Nat → SepProp}
    {mapFirst : BitVec 64} {mapCap frontSpare shift : Nat} {blocks : List (BitVec 64)}
    (hpos : 0 < shift) (hshift : shift ≤ frontSpare) :
    CxxSplitBufferPtrsAt block mapFirst mapCap frontSpare blocks ⊢
      ⌜mapFirst ≠ 0#64 ∧ frontSpare + blocks.length ≤ mapCap ∧
        mapFirst.toNat + 8 * mapCap ≤ 2 ^ 64⌝ ∗
      ptsToUninit (mapFirst + BitVec.ofNat 64 (8 * (frontSpare - shift))) (8 * shift) ∗
      ptsTo (mapFirst + BitVec.ofNat 64 (8 * frontSpare)) .full (blocks.flatMap AsmCore.leBytes64) ∗
      (∀ₛ (pad : List (BitVec 8)), ⌜pad.length = 8 * shift⌝ -∗
        ptsTo (mapFirst + BitVec.ofNat 64 (8 * (frontSpare - shift))) .full
          (AtomSep.Pure.writeSlice (pad ++ blocks.flatMap AsmCore.leBytes64) 0
            (AtomSep.Pure.readSlice (pad ++ blocks.flatMap AsmCore.leBytes64)
              (8 * shift) (8 * blocks.length))) -∗
        |==> CxxSplitBufferPtrsAt block mapFirst mapCap (frontSpare - shift) blocks) := by
  by_cases hcap : mapCap = 0
  · subst hcap; unfold CxxSplitBufferPtrsAt; simp only [↓reduceIte]
    exact pure_elim fun ⟨_, h0, _⟩ => by omega
  · have hbound_ent : CxxSplitBufferPtrsAt block mapFirst mapCap frontSpare blocks ⊢
        ⌜frontSpare + blocks.length ≤ mapCap⌝ ∗
          CxxSplitBufferPtrsAt block mapFirst mapCap frontSpare blocks := by
      unfold CxxSplitBufferPtrsAt; simp only [hcap, ↓reduceIte]
      exact pure_sepConj_elim_left fun hpure =>
        pure_sepConj_intro_left hpure.2.1 (pure_sepConj_intro_left hpure Entails.rfl)
    refine Entails.trans hbound_ent (pure_sepConj_elim_left fun hhi => ?_)
    have hmat := cxxSplitBufferPtrsAt_materialize_range (block := block) (mapFirst := mapFirst)
      (mapCap := mapCap) (frontSpare := frontSpare) (lo := frontSpare - shift)
      (hi := frontSpare + blocks.length) (blocks := blocks) hcap (by omega) (Nat.le_refl _) hhi
    refine Entails.trans hmat ?_
    have hsub1 : frontSpare - (frontSpare - shift) = shift := by omega
    have hsub2 : frontSpare + blocks.length - frontSpare - blocks.length = 0 := by omega
    rw [hsub1, hsub2, Nat.mul_zero, ptsToUninit_zero, emp_sepConj]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine sepForall_intro fun pad => sepImp_intro ?_
    rw [sepConj_comm]
    refine pure_sepConj_elim_left fun hpad => sepImp_intro ?_
    let bs := blocks.flatMap AsmCore.leBytes64
    let res := AtomSep.Pure.writeSlice (pad ++ bs) 0
      (AtomSep.Pure.readSlice (pad ++ bs) (8 * shift) (8 * blocks.length))
    have hread_src : AtomSep.Pure.readSlice (pad ++ bs) (8 * shift) (8 * blocks.length) = bs := by
      rw [AtomSep.Pure.readSlice_append_right (by omega), hpad, Nat.sub_self,
        ← length_flatMap_leBytes64 blocks, AtomSep.Pure.readSlice_full]
    have hlen_res : res.length = 8 * (frontSpare + blocks.length - (frontSpare - shift)) := by
      change (AtomSep.Pure.writeSlice (pad ++ bs) 0 _).length = _
      rw [hread_src, AtomSep.Pure.writeSlice_length (by rw [List.length_append, hpad, length_flatMap_leBytes64]; omega),
        List.length_append, hpad, length_flatMap_leBytes64]; omega
    have hread_res : AtomSep.Pure.readSlice res (8 * (frontSpare - shift - (frontSpare - shift)))
        (8 * blocks.length) = bs := by
      rw [Nat.sub_self, Nat.mul_zero]
      change AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice (pad ++ bs) 0 _) 0 (8 * blocks.length) = bs
      rw [hread_src, ← length_flatMap_leBytes64 blocks]
      exact AtomSep.Pure.readSlice_writeSlice_same (by rw [List.length_append, hpad]; omega)
    refine Entails.trans (sepConj_mono_left _ (sepForall_elim _ (frontSpare - shift))) ?_
    refine Entails.trans (sepConj_mono_left _ (sepForall_elim _ res)) ?_
    refine Entails.trans (sepConj_mono_left _
      (Entails.trans (pure_sepConj_intro_left ⟨Nat.le_refl _, by omega, hlen_res, hread_res⟩ Entails.rfl)
        (sepImp_mp_symm _ _))) ?_
    rw [sepConj_comm]; exact sepImp_mp_symm _ _

/-- Shift `CxxSplitBufferPtrsAt` right by `shift` slots (`0 < shift`,
    `frontSpare + blocks.length + shift ≤ mapCap`) via an in-buffer `memmove` (`memmoveInBufSpec`
    at `base := mapFirst + 8 * frontSpare`, `dstOff := 8 * shift`, `srcOff := 0`,
    `n := 8 * blocks.length`). -/
theorem cxxSplitBufferPtrsAt_shift_right {block : BitVec 64 → Nat → SepProp}
    {mapFirst : BitVec 64} {mapCap frontSpare shift : Nat} {blocks : List (BitVec 64)}
    (hpos : 0 < shift) (hshift : frontSpare + blocks.length + shift ≤ mapCap) :
    CxxSplitBufferPtrsAt block mapFirst mapCap frontSpare blocks ⊢
      ⌜mapFirst ≠ 0#64 ∧ frontSpare + blocks.length ≤ mapCap ∧
        mapFirst.toNat + 8 * mapCap ≤ 2 ^ 64⌝ ∗
      ptsTo (mapFirst + BitVec.ofNat 64 (8 * frontSpare)) .full (blocks.flatMap AsmCore.leBytes64) ∗
      ptsToUninit (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length))) (8 * shift) ∗
      (∀ₛ (pad : List (BitVec 8)), ⌜pad.length = 8 * shift⌝ -∗
        ptsTo (mapFirst + BitVec.ofNat 64 (8 * frontSpare)) .full
          (AtomSep.Pure.writeSlice (blocks.flatMap AsmCore.leBytes64 ++ pad) (8 * shift)
            (AtomSep.Pure.readSlice (blocks.flatMap AsmCore.leBytes64 ++ pad)
              0 (8 * blocks.length))) -∗
        |==> CxxSplitBufferPtrsAt block mapFirst mapCap (frontSpare + shift) blocks) := by
  have hcap : mapCap ≠ 0 := by omega
  have hmat := cxxSplitBufferPtrsAt_materialize_range (block := block) (mapFirst := mapFirst)
    (mapCap := mapCap) (frontSpare := frontSpare) (lo := frontSpare)
    (hi := frontSpare + blocks.length + shift) (blocks := blocks) hcap (Nat.le_refl _) (by omega) hshift
  refine Entails.trans hmat ?_
  have hsub1 : frontSpare - frontSpare = 0 := Nat.sub_self _
  have hsub2 : frontSpare + blocks.length + shift - frontSpare - blocks.length = shift := by omega
  rw [hsub1, hsub2, Nat.mul_zero, ptsToUninit_zero, emp_sepConj]
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  refine sepForall_intro fun pad => sepImp_intro ?_
  rw [sepConj_comm]
  refine pure_sepConj_elim_left fun hpad => sepImp_intro ?_
  let bs := blocks.flatMap AsmCore.leBytes64
  let res := AtomSep.Pure.writeSlice (bs ++ pad) (8 * shift)
    (AtomSep.Pure.readSlice (bs ++ pad) 0 (8 * blocks.length))
  have hread_src : AtomSep.Pure.readSlice (bs ++ pad) 0 (8 * blocks.length) = bs := by
    have hbs : bs.length = 8 * blocks.length := length_flatMap_leBytes64 blocks
    rw [← hbs, AtomSep.Pure.readSlice_append_left (by omega), AtomSep.Pure.readSlice_full]
  have hlen_res : res.length = 8 * (frontSpare + blocks.length + shift - frontSpare) := by
    change (AtomSep.Pure.writeSlice (bs ++ pad) (8 * shift) _).length = _
    rw [hread_src, AtomSep.Pure.writeSlice_length (by rw [List.length_append, hpad, length_flatMap_leBytes64]; omega),
      List.length_append, hpad, length_flatMap_leBytes64]; omega
  have hread_res : AtomSep.Pure.readSlice res (8 * (frontSpare + shift - frontSpare))
      (8 * blocks.length) = bs := by
    have hss : frontSpare + shift - frontSpare = shift := by omega
    rw [hss]
    change AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice (bs ++ pad) (8 * shift) _) (8 * shift) (8 * blocks.length) = bs
    rw [hread_src, ← length_flatMap_leBytes64 blocks]
    exact AtomSep.Pure.readSlice_writeSlice_same (by rw [List.length_append, hpad]; omega)
  refine Entails.trans (sepConj_mono_left _ (sepForall_elim _ (frontSpare + shift))) ?_
  refine Entails.trans (sepConj_mono_left _ (sepForall_elim _ res)) ?_
  refine Entails.trans (sepConj_mono_left _
    (Entails.trans (pure_sepConj_intro_left ⟨by omega, by omega, hlen_res, hread_res⟩ Entails.rfl)
      (sepImp_mp_symm _ _))) ?_
  rw [sepConj_comm]; exact sepImp_mp_symm _ _

/-- Full 32-byte `std::__1::__split_buffer<T*>` representation at `ptr`, owning the four pointer
    header fields `{__first_, __begin_, __end_, __end_cap_}` at `ptr + 0/8/16/24` plus the backing
    map buffer `CxxSplitBufferPtrsAt block mapFirst mapCap frontSpare blocks`. -/
@[expose] def CxxSplitBufferAt (block : BitVec 64 → Nat → SepProp)
    (ptr mapFirst : BitVec 64) (mapCap frontSpare : Nat) (blocks : List (BitVec 64)) : SepProp :=
  ⌜ptr ≠ 0#64 ∧ ptr.toNat % 8 = 0 ∧ ptr.toNat + 32 ≤ 2 ^ 64⌝ ∗
  ptsToU64 ptr .full mapFirst ∗
  ptsToU64 (ptr + 8#64) .full (mapFirst + BitVec.ofNat 64 (8 * frontSpare)) ∗
  ptsToU64 (ptr + 16#64) .full (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length))) ∗
  ptsToU64 (ptr + 24#64) .full (mapFirst + BitVec.ofNat 64 (8 * mapCap)) ∗
  CxxSplitBufferPtrsAt block mapFirst mapCap frontSpare blocks

/-- Covariance of `CxxSplitBufferAt` in `block`. -/
theorem cxxSplitBufferAt_mono {block₁ block₂ : BitVec 64 → Nat → SepProp}
    (hblock : ∀ p n, block₁ p n ⊢ block₂ p n)
    (ptr mapFirst : BitVec 64) (mapCap frontSpare : Nat) (blocks : List (BitVec 64)) :
    CxxSplitBufferAt block₁ ptr mapFirst mapCap frontSpare blocks ⊢
      CxxSplitBufferAt block₂ ptr mapFirst mapCap frontSpare blocks := by
  unfold CxxSplitBufferAt
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (cxxSplitBufferPtrsAt_mono hblock _ _ _ _)))))

/-! ## 2. Single Fixed-Capacity Deque Block (`CxxDequeBlockSlotAt`) -/

/-- Ownership of one fixed-capacity deque block at `blkPtr` (`elemSize * dequeBlockCap elemSize`
    bytes), partitioned into `lead` leading uninitialized elements, active `chunk`, and
    `dequeBlockCap elemSize - lead - chunk.length` trailing uninitialized elements. -/
@[expose] def CxxDequeBlockSlotAt {α : Type}
    (block : BitVec 64 → Nat → SepProp) (elemSize : Nat) (elemRep : BitVec 64 → α → SepProp)
    (blkPtr : BitVec 64) (lead : Nat) (chunk : List α) : SepProp :=
  let B := dequeBlockCap elemSize
  ⌜0 < elemSize ∧ lead + chunk.length ≤ B ∧ blkPtr.toNat + elemSize * B ≤ 2 ^ 64⌝ ∗
  block blkPtr (elemSize * B) ∗
  ptsToUninit blkPtr (elemSize * lead) ∗
  CxxElemsAt elemSize elemRep (blkPtr + BitVec.ofNat 64 (elemSize * lead)) chunk ∗
  ptsToUninit (blkPtr + BitVec.ofNat 64 (elemSize * (lead + chunk.length)))
    (elemSize * (B - lead - chunk.length))

/-- Covariance of `CxxDequeBlockSlotAt` in `block` and `elemRep`. -/
theorem cxxDequeBlockSlotAt_mono {α : Type}
    {block₁ block₂ : BitVec 64 → Nat → SepProp} {elemSize : Nat}
    {elemRep₁ elemRep₂ : BitVec 64 → α → SepProp}
    (hblock : ∀ p n, block₁ p n ⊢ block₂ p n) (helem : ∀ p x, elemRep₁ p x ⊢ elemRep₂ p x)
    (blkPtr : BitVec 64) (lead : Nat) (chunk : List α) :
    CxxDequeBlockSlotAt block₁ elemSize elemRep₁ blkPtr lead chunk ⊢
      CxxDequeBlockSlotAt block₂ elemSize elemRep₂ blkPtr lead chunk := by
  unfold CxxDequeBlockSlotAt
  exact sepConj_mono_right _ (sepConj_mono (hblock _ _)
    (sepConj_mono_right _ (sepConj_mono_left _ (cxxElemsAt_mono helem _ chunk))))

/-- Initialize an empty `CxxDequeBlockSlotAt` at any split point `lead ≤ dequeBlockCap elemSize`
    from a freshly allocated uninitialized block. -/
theorem cxxDequeBlockSlotAt_empty_intro {α : Type}
    {block : BitVec 64 → Nat → SepProp} {elemSize : Nat} {elemRep : BitVec 64 → α → SepProp}
    {blkPtr : BitVec 64} {lead : Nat}
    (hpos : 0 < elemSize) (hlead : lead ≤ dequeBlockCap elemSize)
    (hbnd : blkPtr.toNat + elemSize * dequeBlockCap elemSize ≤ 2 ^ 64) :
    (block blkPtr (elemSize * dequeBlockCap elemSize) ∗
      ptsToUninit blkPtr (elemSize * dequeBlockCap elemSize)) ⊢
      CxxDequeBlockSlotAt block elemSize elemRep blkPtr lead ([] : List α) := by
  unfold CxxDequeBlockSlotAt
  simp only [List.length_nil, Nat.add_zero, Nat.sub_zero, cxxElemsAt_nil, emp_sepConj]
  have hsp := ptsToUninit_split_at blkPtr elemSize lead (dequeBlockCap elemSize - lead)
    (by rw [Nat.add_sub_of_le hlead]; omega)
  rw [Nat.add_sub_of_le hlead] at hsp
  rw [hsp]
  exact pure_sepConj_intro_left ⟨hpos, hlead, hbnd⟩ (by sep_perm)

/-- Reclaim an empty `CxxDequeBlockSlotAt` back into its raw allocator `block` and full
    uninitialized byte region. -/
theorem cxxDequeBlockSlotAt_empty_reclaim {α : Type}
    {block : BitVec 64 → Nat → SepProp} {elemSize : Nat} {elemRep : BitVec 64 → α → SepProp}
    {blkPtr : BitVec 64} {lead : Nat} :
    CxxDequeBlockSlotAt block elemSize elemRep blkPtr lead ([] : List α) ⊢
      block blkPtr (elemSize * dequeBlockCap elemSize) ∗
      ptsToUninit blkPtr (elemSize * dequeBlockCap elemSize) := by
  unfold CxxDequeBlockSlotAt
  simp only [List.length_nil, Nat.add_zero, Nat.sub_zero, cxxElemsAt_nil, emp_sepConj]
  refine pure_sepConj_elim_left fun ⟨_, hlead, hbnd⟩ => ?_
  have hsp := ptsToUninit_split_at blkPtr elemSize lead (dequeBlockCap elemSize - lead)
    (by rw [Nat.add_sub_of_le hlead]; omega)
  rw [Nat.add_sub_of_le hlead] at hsp
  rw [hsp]; sep_perm

/-- Reposition the split point `lead ↦ lead'` of an empty `CxxDequeBlockSlotAt`. -/
theorem cxxDequeBlockSlotAt_empty_relead {α : Type}
    {block : BitVec 64 → Nat → SepProp} {elemSize : Nat} {elemRep : BitVec 64 → α → SepProp}
    {blkPtr : BitVec 64} {lead lead' : Nat}
    (hlead' : lead' ≤ dequeBlockCap elemSize) :
    CxxDequeBlockSlotAt block elemSize elemRep blkPtr lead ([] : List α) ⊢
      CxxDequeBlockSlotAt block elemSize elemRep blkPtr lead' ([] : List α) := by
  unfold CxxDequeBlockSlotAt
  simp only [List.length_nil, Nat.add_zero, Nat.sub_zero, cxxElemsAt_nil, emp_sepConj]
  refine pure_sepConj_elim_left fun ⟨hpos, hlead, hbnd⟩ => ?_
  have h1 := ptsToUninit_split_at blkPtr elemSize lead (dequeBlockCap elemSize - lead)
    (by rw [Nat.add_sub_of_le hlead]; omega)
  have h2 := ptsToUninit_split_at blkPtr elemSize lead' (dequeBlockCap elemSize - lead')
    (by rw [Nat.add_sub_of_le hlead']; omega)
  rw [Nat.add_sub_of_le hlead] at h1
  rw [Nat.add_sub_of_le hlead'] at h2
  refine pure_sepConj_intro_left ⟨hpos, hlead', hbnd⟩ ?_
  have heq : (ptsToUninit blkPtr (elemSize * lead) ∗
      ptsToUninit (blkPtr + BitVec.ofNat 64 (elemSize * lead))
        (elemSize * (dequeBlockCap elemSize - lead))) =
      (ptsToUninit blkPtr (elemSize * lead') ∗
      ptsToUninit (blkPtr + BitVec.ofNat 64 (elemSize * lead'))
        (elemSize * (dequeBlockCap elemSize - lead'))) := h1.symm.trans h2
  rw [heq]; exact Entails.rfl

/-- Focus element `j < chunk.length` of a `CxxDequeBlockSlotAt` as a `CxxFocus`. -/
theorem cxxDequeBlockSlotAt_lookup_acc {α : Type}
    {block : BitVec 64 → Nat → SepProp} {elemSize : Nat} {elemRep : BitVec 64 → α → SepProp}
    {blkPtr : BitVec 64} {lead : Nat} {chunk : List α} {j : Nat} (hj : j < chunk.length) :
    CxxDequeBlockSlotAt block elemSize elemRep blkPtr lead chunk ⊢
      CxxFocus elemRep (CxxDequeBlockSlotAt block elemSize elemRep blkPtr lead)
        (chunk.set j) (blkPtr + BitVec.ofNat 64 (elemSize * (lead + j))) (chunk[j]'hj) := by
  unfold CxxDequeBlockSlotAt
  refine pure_sepConj_elim_left fun hpure => ?_
  have haddr : blkPtr + BitVec.ofNat 64 (elemSize * lead) + BitVec.ofNat 64 (elemSize * j) =
      blkPtr + BitVec.ofNat 64 (elemSize * (lead + j)) := by rw [bv64_add_ofNat_add, Nat.mul_add]
  refine Entails.trans (by sep_perm :
    _ ⊢ CxxElemsAt elemSize elemRep (blkPtr + BitVec.ofNat 64 (elemSize * lead)) chunk ∗
        (block blkPtr (elemSize * dequeBlockCap elemSize) ∗ ptsToUninit blkPtr (elemSize * lead) ∗
         ptsToUninit (blkPtr + BitVec.ofNat 64 (elemSize * (lead + chunk.length)))
           (elemSize * (dequeBlockCap elemSize - lead - chunk.length)))) ?_
  refine Entails.trans
    (sepConj_mono_left _ (cxxElemsAt_lookup_acc elemSize elemRep _ chunk j hj)) ?_
  rw [haddr]
  refine cxxFocus_map fun y => ?_
  simp only [List.length_set]
  exact pure_sepConj_intro_left hpure (by sep_perm)

/-- Expose the trailing uninitialized slot at `lead + chunk.length` (when
    `lead + chunk.length < dequeBlockCap elemSize`) with a wand appending `x` to `chunk`. -/
theorem cxxDequeBlockSlotAt_focus_back {α : Type}
    {block : BitVec 64 → Nat → SepProp} {elemSize : Nat} {elemRep : BitVec 64 → α → SepProp}
    {blkPtr : BitVec 64} {lead : Nat} {chunk : List α}
    (hlt : lead + chunk.length < dequeBlockCap elemSize) :
    CxxDequeBlockSlotAt block elemSize elemRep blkPtr lead chunk ⊢
      ptsToUninit (blkPtr + BitVec.ofNat 64 (elemSize * (lead + chunk.length))) elemSize ∗
      (∀ₛ x,
        elemRep (blkPtr + BitVec.ofNat 64 (elemSize * (lead + chunk.length))) x -∗
        CxxDequeBlockSlotAt block elemSize elemRep blkPtr lead (chunk ++ [x])) := by
  unfold CxxDequeBlockSlotAt
  refine pure_sepConj_elim_left fun ⟨hpos, _, hbnd⟩ => ?_
  have hleB : elemSize * (dequeBlockCap elemSize - lead - chunk.length) ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.mul_le_mul_left elemSize (by omega : dequeBlockCap elemSize - lead - chunk.length ≤ dequeBlockCap elemSize)) (by omega)
  have hsp := ptsToUninit_split_first
    (blkPtr + BitVec.ofNat 64 (elemSize * (lead + chunk.length))) elemSize
    (dequeBlockCap elemSize - lead - chunk.length) (by omega) hleB
  rw [bv64_add_ofNat_add] at hsp
  have hnext : elemSize * (lead + chunk.length) + elemSize = elemSize * (lead + (chunk.length + 1)) := by
    rw [← Nat.add_assoc, ← Nat.mul_succ]
  have hsub : dequeBlockCap elemSize - lead - chunk.length - 1 =
      dequeBlockCap elemSize - lead - (chunk.length + 1) := by omega
  rw [hnext, hsub] at hsp
  rw [hsp]
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToUninit (blkPtr + BitVec.ofNat 64 (elemSize * (lead + chunk.length))) elemSize ∗
        (block blkPtr (elemSize * dequeBlockCap elemSize) ∗ ptsToUninit blkPtr (elemSize * lead) ∗
         CxxElemsAt elemSize elemRep (blkPtr + BitVec.ofNat 64 (elemSize * lead)) chunk ∗
         ptsToUninit (blkPtr + BitVec.ofNat 64 (elemSize * (lead + (chunk.length + 1))))
           (elemSize * (dequeBlockCap elemSize - lead - (chunk.length + 1))))) ?_
  refine sepConj_mono_right _ (sepForall_intro fun x => sepImp_intro ?_)
  simp only [List.length_append, List.length_singleton]
  rw [cxxElemsAt_snoc, bv64_add_ofNat_add, ← Nat.mul_add]
  exact pure_sepConj_intro_left ⟨hpos, by omega, hbnd⟩ (by sep_perm)

/-- Expose the leading uninitialized slot at `lead - 1` (when `0 < lead`) with a wand
    prepending `x` to `chunk` and shifting `lead` to `lead - 1`. -/
theorem cxxDequeBlockSlotAt_focus_front {α : Type}
    {block : BitVec 64 → Nat → SepProp} {elemSize : Nat} {elemRep : BitVec 64 → α → SepProp}
    {blkPtr : BitVec 64} {lead : Nat} {chunk : List α} (hpos : 0 < lead) :
    CxxDequeBlockSlotAt block elemSize elemRep blkPtr lead chunk ⊢
      ptsToUninit (blkPtr + BitVec.ofNat 64 (elemSize * (lead - 1))) elemSize ∗
      (∀ₛ x,
        elemRep (blkPtr + BitVec.ofNat 64 (elemSize * (lead - 1))) x -∗
        CxxDequeBlockSlotAt block elemSize elemRep blkPtr (lead - 1) (x :: chunk)) := by
  unfold CxxDequeBlockSlotAt
  refine pure_sepConj_elim_left fun ⟨hepos, hle, hbnd⟩ => ?_
  have hleB : elemSize * lead ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.mul_le_mul_left elemSize (by omega : lead ≤ dequeBlockCap elemSize)) (by omega)
  rw [ptsToUninit_split_last blkPtr elemSize lead hpos hleB]
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToUninit (blkPtr + BitVec.ofNat 64 (elemSize * (lead - 1))) elemSize ∗
        (block blkPtr (elemSize * dequeBlockCap elemSize) ∗ ptsToUninit blkPtr (elemSize * (lead - 1)) ∗
         CxxElemsAt elemSize elemRep (blkPtr + BitVec.ofNat 64 (elemSize * lead)) chunk ∗
         ptsToUninit (blkPtr + BitVec.ofNat 64 (elemSize * (lead + chunk.length)))
           (elemSize * (dequeBlockCap elemSize - lead - chunk.length)))) ?_
  refine sepConj_mono_right _ (sepForall_intro fun x => sepImp_intro ?_)
  simp only [List.length_cons, cxxElemsAt_cons, bv64_add_ofNat_add]
  refine pure_sepConj_intro_left ⟨hepos, by omega, hbnd⟩ ?_
  have h1 : elemSize * (lead - 1) + elemSize = elemSize * lead := by
    rw [← Nat.mul_succ]; congr 1; omega
  have h2 : lead - 1 + (chunk.length + 1) = lead + chunk.length := by omega
  have h3 : dequeBlockCap elemSize - (lead - 1) - (chunk.length + 1) =
      dequeBlockCap elemSize - lead - chunk.length := by omega
  rw [h1, h2, h3]; sep_perm

/-- Pop the front element `x` from a non-empty `CxxDequeBlockSlotAt`, returning a wand that
    accepts reclaimed uninitialized storage at `lead` and advances `lead` to `lead + 1`. -/
theorem cxxDequeBlockSlotAt_pop_front {α : Type}
    {block : BitVec 64 → Nat → SepProp} {elemSize : Nat} {elemRep : BitVec 64 → α → SepProp}
    {blkPtr : BitVec 64} {lead : Nat} {x : α} {rest : List α} :
    CxxDequeBlockSlotAt block elemSize elemRep blkPtr lead (x :: rest) ⊢
      elemRep (blkPtr + BitVec.ofNat 64 (elemSize * lead)) x ∗
      (ptsToUninit (blkPtr + BitVec.ofNat 64 (elemSize * lead)) elemSize -∗
        CxxDequeBlockSlotAt block elemSize elemRep blkPtr (lead + 1) rest) := by
  unfold CxxDequeBlockSlotAt
  refine pure_sepConj_elim_left fun ⟨hepos, hle, hbnd⟩ => ?_
  simp only [List.length_cons, cxxElemsAt_cons, bv64_add_ofNat_add] at hle ⊢
  rw [← Nat.mul_succ]
  refine Entails.trans (by sep_perm :
    _ ⊢ elemRep (blkPtr + BitVec.ofNat 64 (elemSize * lead)) x ∗
        (block blkPtr (elemSize * dequeBlockCap elemSize) ∗ ptsToUninit blkPtr (elemSize * lead) ∗
         CxxElemsAt elemSize elemRep (blkPtr + BitVec.ofNat 64 (elemSize * (lead + 1))) rest ∗
         ptsToUninit (blkPtr + BitVec.ofNat 64 (elemSize * (lead + (rest.length + 1))))
           (elemSize * (dequeBlockCap elemSize - lead - (rest.length + 1))))) ?_
  refine sepConj_mono_right _ (sepImp_intro ?_)
  refine pure_sepConj_intro_left ⟨hepos, by omega, hbnd⟩ ?_
  have hleB : elemSize * (lead + 1) ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.mul_le_mul_left elemSize (by omega : lead + 1 ≤ dequeBlockCap elemSize)) (by omega)
  have hsp := ptsToUninit_split_last blkPtr elemSize (lead + 1) (by omega) hleB
  simp only [Nat.add_sub_cancel] at hsp
  have h2 : lead + 1 + rest.length = lead + (rest.length + 1) := by omega
  have h3 : dequeBlockCap elemSize - (lead + 1) - rest.length =
      dequeBlockCap elemSize - lead - (rest.length + 1) := by omega
  rw [hsp, h2, h3]; sep_perm

/-- Pop the back element `x` from `CxxDequeBlockSlotAt ... (init ++ [x])`, returning a wand that
    accepts reclaimed uninitialized storage at `lead + init.length`. -/
theorem cxxDequeBlockSlotAt_pop_back {α : Type}
    {block : BitVec 64 → Nat → SepProp} {elemSize : Nat} {elemRep : BitVec 64 → α → SepProp}
    {blkPtr : BitVec 64} {lead : Nat} {init : List α} {x : α} :
    CxxDequeBlockSlotAt block elemSize elemRep blkPtr lead (init ++ [x]) ⊢
      elemRep (blkPtr + BitVec.ofNat 64 (elemSize * (lead + init.length))) x ∗
      (ptsToUninit (blkPtr + BitVec.ofNat 64 (elemSize * (lead + init.length))) elemSize -∗
        CxxDequeBlockSlotAt block elemSize elemRep blkPtr lead init) := by
  unfold CxxDequeBlockSlotAt
  refine pure_sepConj_elim_left fun ⟨hepos, hle, hbnd⟩ => ?_
  simp only [List.length_append, List.length_singleton] at hle ⊢
  rw [cxxElemsAt_snoc, bv64_add_ofNat_add, ← Nat.mul_add]
  refine Entails.trans (by sep_perm :
    _ ⊢ elemRep (blkPtr + BitVec.ofNat 64 (elemSize * (lead + init.length))) x ∗
        (block blkPtr (elemSize * dequeBlockCap elemSize) ∗ ptsToUninit blkPtr (elemSize * lead) ∗
         CxxElemsAt elemSize elemRep (blkPtr + BitVec.ofNat 64 (elemSize * lead)) init ∗
         ptsToUninit (blkPtr + BitVec.ofNat 64 (elemSize * (lead + (init.length + 1))))
           (elemSize * (dequeBlockCap elemSize - lead - (init.length + 1))))) ?_
  refine sepConj_mono_right _ (sepImp_intro ?_)
  refine pure_sepConj_intro_left ⟨hepos, by omega, hbnd⟩ ?_
  have hleB : elemSize * (dequeBlockCap elemSize - lead - init.length) ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.mul_le_mul_left elemSize (by omega : dequeBlockCap elemSize - lead - init.length ≤ dequeBlockCap elemSize)) (by omega)
  have hsp := ptsToUninit_split_first
    (blkPtr + BitVec.ofNat 64 (elemSize * (lead + init.length))) elemSize
    (dequeBlockCap elemSize - lead - init.length) (by omega) hleB
  rw [bv64_add_ofNat_add] at hsp
  have hnext : elemSize * (lead + init.length) + elemSize = elemSize * (lead + (init.length + 1)) := by
    rw [← Nat.add_assoc, ← Nat.mul_succ]
  have hsub : dequeBlockCap elemSize - lead - init.length - 1 =
      dequeBlockCap elemSize - lead - (init.length + 1) := by omega
  rw [hnext, hsub] at hsp
  rw [hsp]; sep_perm

private theorem cxxDequeBlockSlotAt_elemSize_pos {α : Type}
    {block : BitVec 64 → Nat → SepProp} {elemSize : Nat} {elemRep : BitVec 64 → α → SepProp}
    {blkPtr : BitVec 64} {lead : Nat} {chunk : List α} :
    CxxDequeBlockSlotAt block elemSize elemRep blkPtr lead chunk ⊢
      ⌜0 < elemSize⌝ ∗ CxxDequeBlockSlotAt block elemSize elemRep blkPtr lead chunk := by
  unfold CxxDequeBlockSlotAt
  exact pure_sepConj_elim_left fun hpure =>
    pure_sepConj_intro_left hpure.1 (pure_sepConj_intro_left hpure Entails.rfl)

/-! ## 3. Multi-Block Ownership (`CxxDequeBlocksAt`) -/

/-- Recursive ownership of all active `std::__1::deque<T>` data blocks `blocks`, starting at
    logical element offset `startIdx`, aligned with `Pure.dequeBlockChunks`. -/
def CxxDequeBlocksAt {α : Type}
    (block : BitVec 64 → Nat → SepProp) (elemSize : Nat) (elemRep : BitVec 64 → α → SepProp) :
    Nat → List (BitVec 64) → List α → SepProp
  | startIdx, [], xs => ⌜startIdx = 0 ∧ xs = []⌝
  | startIdx, b :: rest, xs =>
    let B := dequeBlockCap elemSize
    if B ≤ startIdx then
      CxxDequeBlockSlotAt block elemSize elemRep b B ([] : List α) ∗
      CxxDequeBlocksAt block elemSize elemRep (startIdx - B) rest xs
    else
      let takeN := min (B - startIdx) xs.length
      CxxDequeBlockSlotAt block elemSize elemRep b startIdx (xs.take takeN) ∗
      CxxDequeBlocksAt block elemSize elemRep 0 rest (xs.drop takeN)

@[simp] theorem cxxDequeBlocksAt_nil {α : Type}
    (block : BitVec 64 → Nat → SepProp) (elemSize : Nat) (elemRep : BitVec 64 → α → SepProp)
    (startIdx : Nat) (xs : List α) :
    CxxDequeBlocksAt block elemSize elemRep startIdx [] xs = ⌜startIdx = 0 ∧ xs = []⌝ := by
  conv => lhs; unfold CxxDequeBlocksAt

theorem cxxDequeBlocksAt_cons {α : Type}
    (block : BitVec 64 → Nat → SepProp) (elemSize : Nat) (elemRep : BitVec 64 → α → SepProp)
    (startIdx : Nat) (b : BitVec 64) (rest : List (BitVec 64)) (xs : List α) :
    CxxDequeBlocksAt block elemSize elemRep startIdx (b :: rest) xs =
      (if dequeBlockCap elemSize ≤ startIdx then
         CxxDequeBlockSlotAt block elemSize elemRep b (dequeBlockCap elemSize) ([] : List α) ∗
         CxxDequeBlocksAt block elemSize elemRep (startIdx - dequeBlockCap elemSize) rest xs
       else
         CxxDequeBlockSlotAt block elemSize elemRep b startIdx
           (xs.take (min (dequeBlockCap elemSize - startIdx) xs.length)) ∗
         CxxDequeBlocksAt block elemSize elemRep 0 rest
           (xs.drop (min (dequeBlockCap elemSize - startIdx) xs.length))) := by
  conv => lhs; unfold CxxDequeBlocksAt

@[simp] theorem cxxDequeBlocksAt_cons_skip {α : Type}
    (block : BitVec 64 → Nat → SepProp) (elemSize : Nat) (elemRep : BitVec 64 → α → SepProp)
    {startIdx : Nat} (hge : dequeBlockCap elemSize ≤ startIdx)
    (b : BitVec 64) (rest : List (BitVec 64)) (xs : List α) :
    CxxDequeBlocksAt block elemSize elemRep startIdx (b :: rest) xs =
      (CxxDequeBlockSlotAt block elemSize elemRep b (dequeBlockCap elemSize) ([] : List α) ∗
       CxxDequeBlocksAt block elemSize elemRep (startIdx - dequeBlockCap elemSize) rest xs) := by
  rw [cxxDequeBlocksAt_cons]; simp only [hge, ↓reduceIte]

@[simp] theorem cxxDequeBlocksAt_cons_take {α : Type}
    (block : BitVec 64 → Nat → SepProp) (elemSize : Nat) (elemRep : BitVec 64 → α → SepProp)
    {startIdx : Nat} (hlt : startIdx < dequeBlockCap elemSize)
    (b : BitVec 64) (rest : List (BitVec 64)) (xs : List α) :
    CxxDequeBlocksAt block elemSize elemRep startIdx (b :: rest) xs =
      (CxxDequeBlockSlotAt block elemSize elemRep b startIdx
         (xs.take (min (dequeBlockCap elemSize - startIdx) xs.length)) ∗
       CxxDequeBlocksAt block elemSize elemRep 0 rest
         (xs.drop (min (dequeBlockCap elemSize - startIdx) xs.length))) := by
  rw [cxxDequeBlocksAt_cons]
  have hnot : ¬ dequeBlockCap elemSize ≤ startIdx := by omega
  simp only [hnot, ↓reduceIte]

/-- Covariance of `CxxDequeBlocksAt` in `block` and `elemRep`. -/
theorem cxxDequeBlocksAt_mono {α : Type}
    {block₁ block₂ : BitVec 64 → Nat → SepProp} {elemSize : Nat}
    {elemRep₁ elemRep₂ : BitVec 64 → α → SepProp}
    (hblock : ∀ p n, block₁ p n ⊢ block₂ p n) (helem : ∀ p x, elemRep₁ p x ⊢ elemRep₂ p x) :
    ∀ (startIdx : Nat) (blocks : List (BitVec 64)) (xs : List α),
      CxxDequeBlocksAt block₁ elemSize elemRep₁ startIdx blocks xs ⊢
        CxxDequeBlocksAt block₂ elemSize elemRep₂ startIdx blocks xs
  | _, [], _ => by simp only [cxxDequeBlocksAt_nil]; exact Entails.rfl
  | startIdx, b :: rest, xs => by
    by_cases hge : dequeBlockCap elemSize ≤ startIdx
    · rw [cxxDequeBlocksAt_cons_skip _ _ _ hge, cxxDequeBlocksAt_cons_skip _ _ _ hge]
      exact sepConj_mono (cxxDequeBlockSlotAt_mono hblock helem _ _ _)
        (cxxDequeBlocksAt_mono hblock helem _ rest xs)
    · have hlt : startIdx < dequeBlockCap elemSize := by omega
      rw [cxxDequeBlocksAt_cons_take _ _ _ hlt, cxxDequeBlocksAt_cons_take _ _ _ hlt]
      exact sepConj_mono (cxxDequeBlockSlotAt_mono hblock helem _ _ _)
        (cxxDequeBlocksAt_mono hblock helem 0 rest _)

/-- Focus logical element `i < xs.length` inside `CxxDequeBlocksAt` as a `CxxFocus` at
    `blocks[(startIdx + i) / B]! + elemSize * ((startIdx + i) % B)`. -/
theorem cxxDequeBlocksAt_lookup_acc {α : Type}
    {block : BitVec 64 → Nat → SepProp} {elemSize : Nat} {elemRep : BitVec 64 → α → SepProp} :
    ∀ (startIdx : Nat) (blocks : List (BitVec 64)) (xs : List α) {i : Nat} (hi : i < xs.length),
      CxxDequeBlocksAt block elemSize elemRep startIdx blocks xs ⊢
        CxxFocus elemRep (CxxDequeBlocksAt block elemSize elemRep startIdx blocks) (xs.set i)
          (blocks[dequeBlockIdx (dequeBlockCap elemSize) startIdx i]! +
            BitVec.ofNat 64 (elemSize * dequeSlotIdx (dequeBlockCap elemSize) startIdx i))
          (xs[i]'hi)
  | _, [], _, _, hi => by rw [cxxDequeBlocksAt_nil]; exact pure_elim fun ⟨_, h⟩ => by subst h; cases hi
  | startIdx, b :: rest, xs, i, hi => by
    by_cases hge : dequeBlockCap elemSize ≤ startIdx
    · rw [cxxDequeBlocksAt_cons_skip _ _ _ hge]
      refine Entails.trans (sepConj_mono_left _ cxxDequeBlockSlotAt_elemSize_pos) ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hepos => ?_
      rw [dequeBlockIdx_sub (dequeBlockCap_pos hepos) hge, dequeSlotIdx_sub hge, List.getElem!_cons_succ]
      refine Entails.trans (Entails.of_eq (sepConj_comm _ _))
        (Entails.trans (sepConj_mono_left _ (cxxDequeBlocksAt_lookup_acc _ rest xs hi))
          (cxxFocus_map fun y => by rw [cxxDequeBlocksAt_cons_skip _ _ _ hge]; sep_perm))
    · have hlt : startIdx < dequeBlockCap elemSize := by omega
      rw [cxxDequeBlocksAt_cons_take _ _ _ hlt]
      by_cases hit : i < min (dequeBlockCap elemSize - startIdx) xs.length
      · have hsi : startIdx + i < dequeBlockCap elemSize := by omega
        have hi_take : i < (xs.take (min (dequeBlockCap elemSize - startIdx) xs.length)).length := by
          rw [List.length_take]; omega
        rw [show dequeBlockIdx (dequeBlockCap elemSize) startIdx i = 0 from Nat.div_eq_of_lt hsi,
          show dequeSlotIdx (dequeBlockCap elemSize) startIdx i = startIdx + i from Nat.mod_eq_of_lt hsi,
          List.getElem!_cons_zero]
        refine Entails.trans (sepConj_mono_left _ (cxxDequeBlockSlotAt_lookup_acc hi_take)) ?_
        rw [List.getElem_take]
        refine cxxFocus_map fun y => ?_
        rw [cxxDequeBlocksAt_cons_take _ _ _ hlt]
        simp only [List.length_set]
        rw [list_take_set_of_lt xs hit y, list_drop_set_of_lt xs hit y]
        exact Entails.rfl
      · have hge_take : min (dequeBlockCap elemSize - startIdx) xs.length ≤ i := by omega
        have hbi : dequeBlockCap elemSize ≤ startIdx + i := by omega
        have htake_eq : min (dequeBlockCap elemSize - startIdx) xs.length =
            dequeBlockCap elemSize - startIdx := by omega
        have hi' : i - min (dequeBlockCap elemSize - startIdx) xs.length <
            (xs.drop (min (dequeBlockCap elemSize - startIdx) xs.length)).length := by
          rw [List.length_drop]; omega
        have hsub : startIdx + i - dequeBlockCap elemSize =
            0 + (i - min (dequeBlockCap elemSize - startIdx) xs.length) := by omega
        have hdiv : dequeBlockIdx (dequeBlockCap elemSize) startIdx i =
            dequeBlockIdx (dequeBlockCap elemSize) 0
              (i - min (dequeBlockCap elemSize - startIdx) xs.length) + 1 := by
          unfold dequeBlockIdx; rw [div_sub_add_one (by omega) hbi, hsub]
        have hmod : dequeSlotIdx (dequeBlockCap elemSize) startIdx i =
            dequeSlotIdx (dequeBlockCap elemSize) 0
              (i - min (dequeBlockCap elemSize - startIdx) xs.length) := by
          unfold dequeSlotIdx; rw [mod_sub_eq hbi, hsub]
        rw [hdiv, hmod, List.getElem!_cons_succ]
        refine Entails.trans (Entails.of_eq (sepConj_comm _ _))
          (Entails.trans (sepConj_mono_left _ (cxxDequeBlocksAt_lookup_acc 0 rest _ hi')) ?_)
        have hget : (xs.drop (min (dequeBlockCap elemSize - startIdx) xs.length))[
            i - min (dequeBlockCap elemSize - startIdx) xs.length]'hi' = xs[i]'hi := by
          rw [List.getElem_drop]; congr 1; omega
        rw [hget]
        refine cxxFocus_map fun y => ?_
        rw [cxxDequeBlocksAt_cons_take _ _ _ hlt]
        simp only [List.length_set]
        rw [list_take_set_of_ge xs hge_take y, list_drop_set_of_ge xs hge_take y]
        sep_perm

/-- Expose the next back spare slot when `startIdx + xs.length < B * blocks.length`, returning a
    wand that accepts `elemRep` for any `x` and appends `x` to `xs`. -/
theorem cxxDequeBlocksAt_focus_back {α : Type}
    {block : BitVec 64 → Nat → SepProp} {elemSize : Nat} {elemRep : BitVec 64 → α → SepProp} :
    ∀ (startIdx : Nat) (blocks : List (BitVec 64)) (xs : List α),
      startIdx + xs.length < dequeBlockCap elemSize * blocks.length →
      CxxDequeBlocksAt block elemSize elemRep startIdx blocks xs ⊢
        ptsToUninit
          (blocks[dequeBlockIdx (dequeBlockCap elemSize) startIdx xs.length]! +
            BitVec.ofNat 64 (elemSize * dequeSlotIdx (dequeBlockCap elemSize) startIdx xs.length))
          elemSize ∗
        (∀ₛ x,
          elemRep
            (blocks[dequeBlockIdx (dequeBlockCap elemSize) startIdx xs.length]! +
              BitVec.ofNat 64 (elemSize * dequeSlotIdx (dequeBlockCap elemSize) startIdx xs.length))
            x -∗
          CxxDequeBlocksAt block elemSize elemRep startIdx blocks (xs ++ [x]))
  | _, [], _, hspare => by simp only [List.length_nil, Nat.mul_zero] at hspare; omega
  | startIdx, b :: rest, xs, hspare => by
    have hB : 0 < dequeBlockCap elemSize := by
      cases h : dequeBlockCap elemSize <;> simp_all
    by_cases hge : dequeBlockCap elemSize ≤ startIdx
    · rw [cxxDequeBlocksAt_cons_skip _ _ _ hge]
      have hspare' : (startIdx - dequeBlockCap elemSize) + xs.length <
          dequeBlockCap elemSize * rest.length := by
        simp only [List.length_cons, Nat.mul_add, Nat.mul_one] at hspare; omega
      rw [dequeBlockIdx_sub hB hge, dequeSlotIdx_sub hge, List.getElem!_cons_succ]
      refine Entails.trans (Entails.of_eq (sepConj_comm _ _))
        (Entails.trans (sepConj_mono_left _ (cxxDequeBlocksAt_focus_back _ rest xs hspare'))
          (frame_forall_wand fun x => by rw [cxxDequeBlocksAt_cons_skip _ _ _ hge]; sep_perm))
    · have hlt : startIdx < dequeBlockCap elemSize := by omega
      rw [cxxDequeBlocksAt_cons_take _ _ _ hlt]
      by_cases hfit : startIdx + xs.length < dequeBlockCap elemSize
      · have hmin0 : min (dequeBlockCap elemSize - startIdx) xs.length = xs.length := by omega
        rw [hmin0, List.take_length, List.drop_length,
          show dequeBlockIdx (dequeBlockCap elemSize) startIdx xs.length = 0 from Nat.div_eq_of_lt hfit,
          show dequeSlotIdx (dequeBlockCap elemSize) startIdx xs.length = startIdx + xs.length from
            Nat.mod_eq_of_lt hfit, List.getElem!_cons_zero]
        refine Entails.trans (sepConj_mono_left _ (cxxDequeBlockSlotAt_focus_back hfit))
          (frame_forall_wand fun x => ?_)
        rw [cxxDequeBlocksAt_cons_take _ _ _ hlt]
        have hmin1 : min (dequeBlockCap elemSize - startIdx) (xs ++ [x]).length = (xs ++ [x]).length := by
          simp only [List.length_append, List.length_singleton]; omega
        rw [hmin1, List.take_length, List.drop_length]; exact Entails.rfl
      · have hbi : dequeBlockCap elemSize ≤ startIdx + xs.length := by omega
        have hmin0 : min (dequeBlockCap elemSize - startIdx) xs.length =
            dequeBlockCap elemSize - startIdx := by omega
        have hle_len : dequeBlockCap elemSize - startIdx ≤ xs.length := by omega
        rw [hmin0]
        have hspare' : 0 + (xs.drop (dequeBlockCap elemSize - startIdx)).length <
            dequeBlockCap elemSize * rest.length := by
          simp only [List.length_drop, List.length_cons, Nat.mul_add, Nat.mul_one] at hspare ⊢; omega
        have hsub : startIdx + xs.length - dequeBlockCap elemSize =
            0 + (xs.drop (dequeBlockCap elemSize - startIdx)).length := by
          rw [List.length_drop]; omega
        have hdiv : dequeBlockIdx (dequeBlockCap elemSize) startIdx xs.length =
            dequeBlockIdx (dequeBlockCap elemSize) 0
              (xs.drop (dequeBlockCap elemSize - startIdx)).length + 1 := by
          unfold dequeBlockIdx; rw [div_sub_add_one hB hbi, hsub]
        have hmod : dequeSlotIdx (dequeBlockCap elemSize) startIdx xs.length =
            dequeSlotIdx (dequeBlockCap elemSize) 0
              (xs.drop (dequeBlockCap elemSize - startIdx)).length := by
          unfold dequeSlotIdx; rw [mod_sub_eq hbi, hsub]
        rw [hdiv, hmod, List.getElem!_cons_succ]
        refine Entails.trans (Entails.of_eq (sepConj_comm _ _))
          (Entails.trans (sepConj_mono_left _ (cxxDequeBlocksAt_focus_back 0 rest _ hspare'))
            (frame_forall_wand fun x => ?_))
        rw [cxxDequeBlocksAt_cons_take _ _ _ hlt]
        have hmin1 : min (dequeBlockCap elemSize - startIdx) (xs ++ [x]).length =
            dequeBlockCap elemSize - startIdx := by
          simp only [List.length_append, List.length_singleton]; omega
        rw [hmin1, List.take_append_of_le_length hle_len, List.drop_append_of_le_length hle_len]
        sep_perm

/-- Append an empty block slot to the back of `CxxDequeBlocksAt`, increasing total capacity by
    `dequeBlockCap elemSize`. -/
theorem cxxDequeBlocksAt_append_empty {α : Type}
    {block : BitVec 64 → Nat → SepProp} {elemSize : Nat} {elemRep : BitVec 64 → α → SepProp}
    {bNew : BitVec 64} :
    ∀ (startIdx : Nat) (blocks : List (BitVec 64)) (xs : List α),
      (CxxDequeBlocksAt block elemSize elemRep startIdx blocks xs ∗
        CxxDequeBlockSlotAt block elemSize elemRep bNew 0 ([] : List α)) ⊢
        CxxDequeBlocksAt block elemSize elemRep startIdx (blocks ++ [bNew]) xs
  | startIdx, [], xs => by
    rw [List.nil_append, cxxDequeBlocksAt_nil]
    refine pure_sepConj_elim_left fun ⟨h0, hnil⟩ => ?_
    subst h0 hnil
    refine Entails.trans cxxDequeBlockSlotAt_elemSize_pos (pure_sepConj_elim_left fun hepos => ?_)
    rw [cxxDequeBlocksAt_cons_take _ _ _ (dequeBlockCap_pos hepos)]
    simp only [List.length_nil, Nat.min_zero, List.take_zero, List.drop_zero, cxxDequeBlocksAt_nil]
    exact Entails.trans (by sep_perm : _ ⊢ _ ∗ emp)
      (sepConj_mono_right _ (pure_intro ⟨trivial, trivial⟩))
  | startIdx, b :: rest, xs => by
    rw [List.cons_append]
    by_cases hge : dequeBlockCap elemSize ≤ startIdx
    · rw [cxxDequeBlocksAt_cons_skip _ _ _ hge, cxxDequeBlocksAt_cons_skip _ _ _ hge]
      exact Entails.trans (by sep_perm)
        (sepConj_mono_right _ (cxxDequeBlocksAt_append_empty _ rest xs))
    · have hlt : startIdx < dequeBlockCap elemSize := by omega
      rw [cxxDequeBlocksAt_cons_take _ _ _ hlt, cxxDequeBlocksAt_cons_take _ _ _ hlt]
      exact Entails.trans (by sep_perm)
        (sepConj_mono_right _ (cxxDequeBlocksAt_append_empty 0 rest _))

/-- Prepend a leading empty block slot (`lead = dequeBlockCap elemSize`) to `CxxDequeBlocksAt`
    at `startIdx = 0`, shifting `startIdx` to `dequeBlockCap elemSize` ready for `push_front`. -/
theorem cxxDequeBlocksAt_prepend_empty {α : Type}
    {block : BitVec 64 → Nat → SepProp} {elemSize : Nat} {elemRep : BitVec 64 → α → SepProp}
    {blocks : List (BitVec 64)} {xs : List α} {bNew : BitVec 64} :
    (CxxDequeBlockSlotAt block elemSize elemRep bNew (dequeBlockCap elemSize) ([] : List α) ∗
      CxxDequeBlocksAt block elemSize elemRep 0 blocks xs) ⊢
      CxxDequeBlocksAt block elemSize elemRep (dequeBlockCap elemSize) (bNew :: blocks) xs := by
  rw [cxxDequeBlocksAt_cons_skip _ _ _ (Nat.le_refl _), Nat.sub_self]; exact Entails.rfl

/-- Pop the front element `x` from `CxxDequeBlocksAt ... (x :: rest)`, returning a wand that
    accepts reclaimed storage for `x` and advances `startIdx` to `startIdx + 1`. -/
theorem cxxDequeBlocksAt_pop_front_keep {α : Type}
    {block : BitVec 64 → Nat → SepProp} {elemSize : Nat} {elemRep : BitVec 64 → α → SepProp} :
    ∀ (startIdx : Nat) (blocks : List (BitVec 64)) (x : α) (rest : List α),
      CxxDequeBlocksAt block elemSize elemRep startIdx blocks (x :: rest) ⊢
        elemRep
          (blocks[startIdx / dequeBlockCap elemSize]! +
            BitVec.ofNat 64 (elemSize * (startIdx % dequeBlockCap elemSize)))
          x ∗
        (ptsToUninit
          (blocks[startIdx / dequeBlockCap elemSize]! +
            BitVec.ofNat 64 (elemSize * (startIdx % dequeBlockCap elemSize)))
          elemSize -∗
          CxxDequeBlocksAt block elemSize elemRep (startIdx + 1) blocks rest)
  | _, [], _, _ => by rw [cxxDequeBlocksAt_nil]; exact pure_elim fun ⟨_, h⟩ => by cases h
  | startIdx, b :: bs, x, rest => by
    by_cases hge : dequeBlockCap elemSize ≤ startIdx
    · rw [cxxDequeBlocksAt_cons_skip _ _ _ hge]
      refine Entails.trans (sepConj_mono_left _ cxxDequeBlockSlotAt_elemSize_pos) ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hepos => ?_
      rw [div_sub_add_one (dequeBlockCap_pos hepos) hge, mod_sub_eq hge, List.getElem!_cons_succ]
      refine Entails.trans (Entails.of_eq (sepConj_comm _ _))
        (Entails.trans (sepConj_mono_left _ (cxxDequeBlocksAt_pop_front_keep _ bs x rest))
          (frame_wand ?_))
      have hge1 : dequeBlockCap elemSize ≤ startIdx + 1 := by omega
      have hsub1 : startIdx + 1 - dequeBlockCap elemSize = startIdx - dequeBlockCap elemSize + 1 := by omega
      rw [cxxDequeBlocksAt_cons_skip _ _ _ hge1, hsub1]; sep_perm
    · have hlt : startIdx < dequeBlockCap elemSize := by omega
      rw [cxxDequeBlocksAt_cons_take _ _ _ hlt]
      have hmin : min (dequeBlockCap elemSize - startIdx) (x :: rest).length =
          min (dequeBlockCap elemSize - (startIdx + 1)) rest.length + 1 := by
        simp only [List.length_cons]; omega
      rw [hmin, List.take_succ_cons, List.drop_succ_cons, Nat.div_eq_of_lt hlt,
        Nat.mod_eq_of_lt hlt, List.getElem!_cons_zero]
      refine Entails.trans (sepConj_mono_left _ cxxDequeBlockSlotAt_pop_front) (frame_wand ?_)
      by_cases hlt1 : startIdx + 1 < dequeBlockCap elemSize
      · rw [cxxDequeBlocksAt_cons_take _ _ _ hlt1]; exact Entails.rfl
      · have heqB : startIdx + 1 = dequeBlockCap elemSize := by omega
        rw [heqB, Nat.sub_self, Nat.zero_min, List.take_zero, List.drop_zero,
          cxxDequeBlocksAt_cons_skip _ _ _ (Nat.le_refl _), Nat.sub_self]
        exact Entails.rfl

/-- Pop the front element `x` from `CxxDequeBlocksAt ... (x :: rest)` under `startIdx < 2 * B`:
    when `startIdx + 1 < 2 * B` the wand restores `startIdx + 1` on `blocks`; when
    `startIdx + 1 = 2 * B` the wand reclaims the now-empty head block `b0` (`block ∗ ptsToUninit`)
    and shifts `startIdx` back to `B` on the tail `bs`. -/
theorem cxxDequeBlocksAt_pop_front {α : Type}
    {block : BitVec 64 → Nat → SepProp} {elemSize : Nat} {elemRep : BitVec 64 → α → SepProp}
    {startIdx : Nat} {blocks : List (BitVec 64)} {x : α} {rest : List α}
    (hlt : startIdx < 2 * dequeBlockCap elemSize) :
    CxxDequeBlocksAt block elemSize elemRep startIdx blocks (x :: rest) ⊢
      elemRep
        (blocks[startIdx / dequeBlockCap elemSize]! +
          BitVec.ofNat 64 (elemSize * (startIdx % dequeBlockCap elemSize)))
        x ∗
      (ptsToUninit
        (blocks[startIdx / dequeBlockCap elemSize]! +
          BitVec.ofNat 64 (elemSize * (startIdx % dequeBlockCap elemSize)))
        elemSize -∗
        if startIdx + 1 < 2 * dequeBlockCap elemSize then
          CxxDequeBlocksAt block elemSize elemRep (startIdx + 1) blocks rest
        else
          ∃ₛ b0 bs, ⌜blocks = b0 :: bs⌝ ∗
            block b0 (elemSize * dequeBlockCap elemSize) ∗
            ptsToUninit b0 (elemSize * dequeBlockCap elemSize) ∗
            CxxDequeBlocksAt block elemSize elemRep (dequeBlockCap elemSize) bs rest) := by
  refine Entails.trans (cxxDequeBlocksAt_pop_front_keep startIdx blocks x rest) ?_
  by_cases hstep : startIdx + 1 < 2 * dequeBlockCap elemSize
  · simp only [hstep, ↓reduceIte]; exact Entails.rfl
  · simp only [hstep, ↓reduceIte]
    refine sepConj_mono_right _ (sepImp_mono Entails.rfl ?_)
    cases blocks with
    | nil => rw [cxxDequeBlocksAt_nil]; exact pure_elim fun ⟨h0, _⟩ => by omega
    | cons b0 bs =>
      have hgeB : dequeBlockCap elemSize ≤ startIdx + 1 := by omega
      have hsubB : startIdx + 1 - dequeBlockCap elemSize = dequeBlockCap elemSize := by omega
      rw [cxxDequeBlocksAt_cons_skip _ _ _ hgeB, hsubB]
      refine Entails.trans (sepConj_mono_left _ cxxDequeBlockSlotAt_empty_reclaim) ?_
      refine Entails.trans ?_ (sepExists_intro _ b0)
      refine Entails.trans ?_ (sepExists_intro _ bs)
      exact pure_sepConj_intro_left rfl (by sep_perm)

/-- Pop the back element `x` from `CxxDequeBlocksAt ... (init ++ [x])`, returning a wand that
    accepts reclaimed storage for `x` and restores `init`. -/
theorem cxxDequeBlocksAt_pop_back {α : Type}
    {block : BitVec 64 → Nat → SepProp} {elemSize : Nat} {elemRep : BitVec 64 → α → SepProp} :
    ∀ (startIdx : Nat) (blocks : List (BitVec 64)) (init : List α) (x : α),
      CxxDequeBlocksAt block elemSize elemRep startIdx blocks (init ++ [x]) ⊢
        elemRep
          (blocks[dequeBlockIdx (dequeBlockCap elemSize) startIdx init.length]! +
            BitVec.ofNat 64 (elemSize * dequeSlotIdx (dequeBlockCap elemSize) startIdx init.length))
          x ∗
        (ptsToUninit
          (blocks[dequeBlockIdx (dequeBlockCap elemSize) startIdx init.length]! +
            BitVec.ofNat 64 (elemSize * dequeSlotIdx (dequeBlockCap elemSize) startIdx init.length))
          elemSize -∗
          CxxDequeBlocksAt block elemSize elemRep startIdx blocks init)
  | _, [], _, _ => by rw [cxxDequeBlocksAt_nil]; exact pure_elim fun ⟨_, h⟩ => by simp at h
  | startIdx, b :: bs, init, x => by
    by_cases hge : dequeBlockCap elemSize ≤ startIdx
    · rw [cxxDequeBlocksAt_cons_skip _ _ _ hge]
      refine Entails.trans (sepConj_mono_left _ cxxDequeBlockSlotAt_elemSize_pos) ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hepos => ?_
      rw [dequeBlockIdx_sub (dequeBlockCap_pos hepos) hge, dequeSlotIdx_sub hge, List.getElem!_cons_succ]
      refine Entails.trans (Entails.of_eq (sepConj_comm _ _))
        (Entails.trans (sepConj_mono_left _ (cxxDequeBlocksAt_pop_back _ bs init x))
          (frame_wand (by rw [cxxDequeBlocksAt_cons_skip _ _ _ hge]; sep_perm)))
    · have hlt : startIdx < dequeBlockCap elemSize := by omega
      rw [cxxDequeBlocksAt_cons_take _ _ _ hlt]
      by_cases hfit : startIdx + init.length < dequeBlockCap elemSize
      · have hmin1 : min (dequeBlockCap elemSize - startIdx) (init ++ [x]).length = (init ++ [x]).length := by
          simp only [List.length_append, List.length_singleton]; omega
        rw [hmin1, List.take_length, List.drop_length,
          show dequeBlockIdx (dequeBlockCap elemSize) startIdx init.length = 0 from Nat.div_eq_of_lt hfit,
          show dequeSlotIdx (dequeBlockCap elemSize) startIdx init.length = startIdx + init.length from
            Nat.mod_eq_of_lt hfit, List.getElem!_cons_zero]
        refine Entails.trans (sepConj_mono_left _ cxxDequeBlockSlotAt_pop_back) (frame_wand ?_)
        rw [cxxDequeBlocksAt_cons_take _ _ _ hlt]
        have hmin0 : min (dequeBlockCap elemSize - startIdx) init.length = init.length := by omega
        rw [hmin0, List.take_length, List.drop_length]; exact Entails.rfl
      · have hbi : dequeBlockCap elemSize ≤ startIdx + init.length := by omega
        have hle_len : dequeBlockCap elemSize - startIdx ≤ init.length := by omega
        have hmin1 : min (dequeBlockCap elemSize - startIdx) (init ++ [x]).length =
            dequeBlockCap elemSize - startIdx := by
          simp only [List.length_append, List.length_singleton]; omega
        rw [hmin1, List.take_append_of_le_length hle_len, List.drop_append_of_le_length hle_len]
        have hsub : startIdx + init.length - dequeBlockCap elemSize =
            0 + (init.drop (dequeBlockCap elemSize - startIdx)).length := by
          rw [List.length_drop]; omega
        have hdiv : dequeBlockIdx (dequeBlockCap elemSize) startIdx init.length =
            dequeBlockIdx (dequeBlockCap elemSize) 0
              (init.drop (dequeBlockCap elemSize - startIdx)).length + 1 := by
          unfold dequeBlockIdx; rw [div_sub_add_one (by omega) hbi, hsub]
        have hmod : dequeSlotIdx (dequeBlockCap elemSize) startIdx init.length =
            dequeSlotIdx (dequeBlockCap elemSize) 0
              (init.drop (dequeBlockCap elemSize - startIdx)).length := by
          unfold dequeSlotIdx; rw [mod_sub_eq hbi, hsub]
        rw [hdiv, hmod, List.getElem!_cons_succ]
        refine Entails.trans (Entails.of_eq (sepConj_comm _ _))
          (Entails.trans (sepConj_mono_left _ (cxxDequeBlocksAt_pop_back 0 bs _ x))
            (frame_wand ?_))
        rw [cxxDequeBlocksAt_cons_take _ _ _ hlt]
        have hmin0 : min (dequeBlockCap elemSize - startIdx) init.length =
            dequeBlockCap elemSize - startIdx := by omega
        rw [hmin0]; sep_perm

/-- Expose the leading spare slot at `((startIdx - 1) / B, (startIdx - 1) % B)` when
    `0 < startIdx`, returning a wand that accepts `elemRep` for any `x` and prepends `x`. -/
theorem cxxDequeBlocksAt_push_front_spare {α : Type}
    {block : BitVec 64 → Nat → SepProp} {elemSize : Nat} {elemRep : BitVec 64 → α → SepProp} :
    ∀ (startIdx : Nat) (blocks : List (BitVec 64)) (xs : List α),
      0 < startIdx →
      CxxDequeBlocksAt block elemSize elemRep startIdx blocks xs ⊢
        ptsToUninit
          (blocks[(startIdx - 1) / dequeBlockCap elemSize]! +
            BitVec.ofNat 64 (elemSize * ((startIdx - 1) % dequeBlockCap elemSize)))
          elemSize ∗
        (∀ₛ x,
          elemRep
            (blocks[(startIdx - 1) / dequeBlockCap elemSize]! +
              BitVec.ofNat 64 (elemSize * ((startIdx - 1) % dequeBlockCap elemSize)))
            x -∗
          CxxDequeBlocksAt block elemSize elemRep (startIdx - 1) blocks (x :: xs))
  | _, [], _, hpos => by rw [cxxDequeBlocksAt_nil]; exact pure_elim fun ⟨h0, _⟩ => by omega
  | startIdx, b :: rest, xs, hpos => by
    by_cases hgt : dequeBlockCap elemSize < startIdx
    · have hge : dequeBlockCap elemSize ≤ startIdx := by omega
      rw [cxxDequeBlocksAt_cons_skip _ _ _ hge]
      refine Entails.trans (sepConj_mono_left _ cxxDequeBlockSlotAt_elemSize_pos) ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hepos => ?_
      have hsub1 : startIdx - 1 - dequeBlockCap elemSize = startIdx - dequeBlockCap elemSize - 1 := by omega
      rw [div_sub_add_one (dequeBlockCap_pos hepos) (by omega), mod_sub_eq (by omega),
        hsub1, List.getElem!_cons_succ]
      refine Entails.trans (Entails.of_eq (sepConj_comm _ _))
        (Entails.trans (sepConj_mono_left _ (cxxDequeBlocksAt_push_front_spare _ rest xs (by omega)))
          (frame_forall_wand fun x => by
            rw [cxxDequeBlocksAt_cons_skip _ _ _ (by omega : dequeBlockCap elemSize ≤ startIdx - 1), hsub1]
            sep_perm))
    · by_cases heq : startIdx = dequeBlockCap elemSize
      · subst heq
        rw [cxxDequeBlocksAt_cons_skip _ _ _ (Nat.le_refl _), Nat.sub_self]
        refine Entails.trans (sepConj_mono_left _ cxxDequeBlockSlotAt_elemSize_pos) ?_
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun hepos => ?_
        have hB := dequeBlockCap_pos hepos
        have hlt1 : dequeBlockCap elemSize - 1 < dequeBlockCap elemSize := by omega
        rw [Nat.div_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt1, List.getElem!_cons_zero]
        refine Entails.trans (sepConj_mono_left _ (cxxDequeBlockSlotAt_focus_front hB))
          (frame_forall_wand fun x => ?_)
        rw [cxxDequeBlocksAt_cons_take _ _ _ hlt1]
        have hmin1 : min (dequeBlockCap elemSize - (dequeBlockCap elemSize - 1)) (x :: xs).length = 1 := by
          simp only [List.length_cons]; omega
        rw [hmin1]; simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
        exact Entails.rfl
      · have hlt : startIdx < dequeBlockCap elemSize := by omega
        have hlt1 : startIdx - 1 < dequeBlockCap elemSize := by omega
        rw [cxxDequeBlocksAt_cons_take _ _ _ hlt, Nat.div_eq_of_lt hlt1,
          Nat.mod_eq_of_lt hlt1, List.getElem!_cons_zero]
        refine Entails.trans (sepConj_mono_left _ (cxxDequeBlockSlotAt_focus_front hpos))
          (frame_forall_wand fun x => ?_)
        rw [cxxDequeBlocksAt_cons_take _ _ _ hlt1]
        have hmin1 : min (dequeBlockCap elemSize - (startIdx - 1)) (x :: xs).length =
            min (dequeBlockCap elemSize - startIdx) xs.length + 1 := by
          simp only [List.length_cons]; omega
        rw [hmin1, List.take_succ_cons, List.drop_succ_cons]; exact Entails.rfl

/-- Reclaim a trailing empty block `bLast` from `CxxDequeBlocksAt` when all live elements fit in
    `blocks`. -/
theorem cxxDequeBlocksAt_drop_back_empty {α : Type}
    {block : BitVec 64 → Nat → SepProp} {elemSize : Nat} {elemRep : BitVec 64 → α → SepProp}
    {bLast : BitVec 64} :
    ∀ (startIdx : Nat) (blocks : List (BitVec 64)) (xs : List α),
      startIdx + xs.length ≤ dequeBlockCap elemSize * blocks.length →
      CxxDequeBlocksAt block elemSize elemRep startIdx (blocks ++ [bLast]) xs ⊢
        CxxDequeBlocksAt block elemSize elemRep startIdx blocks xs ∗
        block bLast (elemSize * dequeBlockCap elemSize) ∗
        ptsToUninit bLast (elemSize * dequeBlockCap elemSize)
  | startIdx, [], xs, hbound => by
    simp only [List.length_nil, Nat.mul_zero] at hbound
    have h0 : startIdx = 0 := by omega
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h0 hnil
    rw [List.nil_append, cxxDequeBlocksAt_nil]
    by_cases hB0 : dequeBlockCap elemSize = 0
    · rw [cxxDequeBlocksAt_cons_skip _ _ _ (by omega)]
      refine Entails.trans (sepConj_mono_left _ cxxDequeBlockSlotAt_elemSize_pos) ?_
      rw [sepConj_assoc]
      exact pure_sepConj_elim_left fun hepos => absurd hB0 (Nat.ne_of_gt (dequeBlockCap_pos hepos))
    · rw [cxxDequeBlocksAt_cons_take _ _ _ (by omega : 0 < dequeBlockCap elemSize)]
      simp only [List.length_nil, Nat.min_zero, List.take_zero, List.drop_zero, cxxDequeBlocksAt_nil]
      exact Entails.trans (sepConj_mono_left _ cxxDequeBlockSlotAt_empty_reclaim) (by sep_perm)
  | startIdx, b :: rest, xs, hbound => by
    rw [List.cons_append]
    by_cases hge : dequeBlockCap elemSize ≤ startIdx
    · rw [cxxDequeBlocksAt_cons_skip _ _ _ hge, cxxDequeBlocksAt_cons_skip _ _ _ hge]
      have hbound' : (startIdx - dequeBlockCap elemSize) + xs.length ≤
          dequeBlockCap elemSize * rest.length := by
        simp only [List.length_cons, Nat.mul_add, Nat.mul_one] at hbound; omega
      exact Entails.trans (sepConj_mono_right _ (cxxDequeBlocksAt_drop_back_empty _ rest xs hbound'))
        (by sep_perm)
    · have hlt : startIdx < dequeBlockCap elemSize := by omega
      rw [cxxDequeBlocksAt_cons_take _ _ _ hlt, cxxDequeBlocksAt_cons_take _ _ _ hlt]
      have hbound' : 0 + (xs.drop (min (dequeBlockCap elemSize - startIdx) xs.length)).length ≤
          dequeBlockCap elemSize * rest.length := by
        simp only [List.length_drop, List.length_cons, Nat.mul_add, Nat.mul_one] at hbound ⊢; omega
      exact Entails.trans (sepConj_mono_right _ (cxxDequeBlocksAt_drop_back_empty 0 rest _ hbound'))
        (by sep_perm)

/-- Rotate a leading empty block `b0` (`dequeBlockCap elemSize ≤ startIdx`) from the front of
    `CxxDequeBlocksAt` to the back, shifting `startIdx` down by `dequeBlockCap elemSize`. -/
theorem cxxDequeBlocksAt_rotate_front_empty {α : Type}
    {block : BitVec 64 → Nat → SepProp} {elemSize : Nat} {elemRep : BitVec 64 → α → SepProp}
    {startIdx : Nat} {b0 : BitVec 64} {rest : List (BitVec 64)} {xs : List α}
    (hge : dequeBlockCap elemSize ≤ startIdx) :
    CxxDequeBlocksAt block elemSize elemRep startIdx (b0 :: rest) xs ⊢
      CxxDequeBlocksAt block elemSize elemRep (startIdx - dequeBlockCap elemSize) (rest ++ [b0]) xs := by
  rw [cxxDequeBlocksAt_cons_skip _ _ _ hge]
  refine Entails.trans (sepConj_mono_left _ (cxxDequeBlockSlotAt_empty_relead (Nat.zero_le _))) ?_
  exact Entails.trans (by sep_perm) (cxxDequeBlocksAt_append_empty _ rest xs)

/-! ## 4. Full `std::__1::deque<T>` Representations (`CxxDequeAtRaw` & `CxxDequeAt`) -/

/-- Full 48-byte LLVM `libc++` ABI v1 `std::__1::deque<T>` ownership at `ptr` with exposed map
    pointer `mapFirst`, map capacity `mapCap`, leading map spare slots `frontSpare`, logical
    offset `startIdx`, and active block list `blocks`. -/
def CxxDequeAtRaw {α : Type}
    (block : BitVec 64 → Nat → SepProp) (elemSize : Nat) (elemRep : BitVec 64 → α → SepProp)
    (ptr mapFirst : BitVec 64) (mapCap frontSpare startIdx : Nat)
    (blocks : List (BitVec 64)) (xs : List α) : SepProp :=
  ⌜ptr ≠ 0#64 ∧ ptr.toNat % 8 = 0 ∧ ptr.toNat + DEQUE_OBJ_SIZE ≤ 2 ^ 64 ∧
    0 < elemSize ∧ xs.length < 2 ^ 64 ∧
    DequeLayoutWf (dequeBlockCap elemSize) mapCap frontSpare blocks.length startIdx xs.length⌝ ∗
  ptsToU64 ptr .full mapFirst ∗
  ptsToU64 (ptr + 8#64) .full (mapFirst + BitVec.ofNat 64 (8 * frontSpare)) ∗
  ptsToU64 (ptr + 16#64) .full (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length))) ∗
  ptsToU64 (ptr + 24#64) .full (mapFirst + BitVec.ofNat 64 (8 * mapCap)) ∗
  ptsToU64 (ptr + 32#64) .full (BitVec.ofNat 64 startIdx) ∗
  ptsToU64 (ptr + 40#64) .full (BitVec.ofNat 64 xs.length) ∗
  CxxSplitBufferPtrsAt block mapFirst mapCap frontSpare blocks ∗
  CxxDequeBlocksAt block elemSize elemRep startIdx blocks xs

/-- Existential LLVM `libc++` ABI v1 `std::__1::deque<T>` ownership at `ptr`, hiding internal
    map pointer, map capacity, spare offset, start offset, and block pointers. -/
def CxxDequeAt {α : Type}
    (block : BitVec 64 → Nat → SepProp) (elemSize : Nat) (elemRep : BitVec 64 → α → SepProp)
    (ptr : BitVec 64) (xs : List α) : SepProp :=
  ∃ₛ (mapFirst : BitVec 64) (mapCap frontSpare startIdx : Nat) (blocks : List (BitVec 64)),
    CxxDequeAtRaw block elemSize elemRep ptr mapFirst mapCap frontSpare startIdx blocks xs

/-- Definitional unfolding lemma for `CxxDequeAtRaw`. -/
theorem cxxDequeAtRaw_eq {α : Type}
    (block : BitVec 64 → Nat → SepProp) (elemSize : Nat) (elemRep : BitVec 64 → α → SepProp)
    (ptr mapFirst : BitVec 64) (mapCap frontSpare startIdx : Nat)
    (blocks : List (BitVec 64)) (xs : List α) :
    CxxDequeAtRaw block elemSize elemRep ptr mapFirst mapCap frontSpare startIdx blocks xs =
      (⌜ptr ≠ 0#64 ∧ ptr.toNat % 8 = 0 ∧ ptr.toNat + DEQUE_OBJ_SIZE ≤ 2 ^ 64 ∧
        0 < elemSize ∧ xs.length < 2 ^ 64 ∧
        DequeLayoutWf (dequeBlockCap elemSize) mapCap frontSpare blocks.length startIdx xs.length⌝ ∗
       ptsToU64 ptr .full mapFirst ∗
       ptsToU64 (ptr + 8#64) .full (mapFirst + BitVec.ofNat 64 (8 * frontSpare)) ∗
       ptsToU64 (ptr + 16#64) .full (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length))) ∗
       ptsToU64 (ptr + 24#64) .full (mapFirst + BitVec.ofNat 64 (8 * mapCap)) ∗
       ptsToU64 (ptr + 32#64) .full (BitVec.ofNat 64 startIdx) ∗
       ptsToU64 (ptr + 40#64) .full (BitVec.ofNat 64 xs.length) ∗
       CxxSplitBufferPtrsAt block mapFirst mapCap frontSpare blocks ∗
       CxxDequeBlocksAt block elemSize elemRep startIdx blocks xs) := by
  unfold CxxDequeAtRaw; rfl

/-- Definitional unfolding lemma for `CxxDequeAt`. -/
theorem cxxDequeAt_eq {α : Type}
    (block : BitVec 64 → Nat → SepProp) (elemSize : Nat) (elemRep : BitVec 64 → α → SepProp)
    (ptr : BitVec 64) (xs : List α) :
    CxxDequeAt block elemSize elemRep ptr xs =
      (∃ₛ (mapFirst : BitVec 64) (mapCap frontSpare startIdx : Nat) (blocks : List (BitVec 64)),
        CxxDequeAtRaw block elemSize elemRep ptr mapFirst mapCap frontSpare startIdx blocks xs) := by
  unfold CxxDequeAt; rfl

/-- Pack `CxxDequeAtRaw` into existential `CxxDequeAt`. -/
theorem cxxDequeAt_of_raw {α : Type}
    {block : BitVec 64 → Nat → SepProp} {elemSize : Nat} {elemRep : BitVec 64 → α → SepProp}
    {ptr mapFirst : BitVec 64} {mapCap frontSpare startIdx : Nat}
    {blocks : List (BitVec 64)} {xs : List α} :
    CxxDequeAtRaw block elemSize elemRep ptr mapFirst mapCap frontSpare startIdx blocks xs ⊢
      CxxDequeAt block elemSize elemRep ptr xs := by
  rw [cxxDequeAt_eq]
  refine Entails.trans ?_ (sepExists_intro _ mapFirst)
  refine Entails.trans ?_ (sepExists_intro _ mapCap)
  refine Entails.trans ?_ (sepExists_intro _ frontSpare)
  refine Entails.trans ?_ (sepExists_intro _ startIdx)
  exact sepExists_intro
    (fun bs => CxxDequeAtRaw block elemSize elemRep ptr mapFirst mapCap frontSpare startIdx bs xs)
    blocks

/-- Unpack existential `CxxDequeAt` into `CxxDequeAtRaw`. -/
theorem cxxDequeAt_elim {α : Type}
    {block : BitVec 64 → Nat → SepProp} {elemSize : Nat} {elemRep : BitVec 64 → α → SepProp}
    {ptr : BitVec 64} {xs : List α} {Q : SepProp}
    (h : ∀ mapFirst mapCap frontSpare startIdx blocks,
      CxxDequeAtRaw block elemSize elemRep ptr mapFirst mapCap frontSpare startIdx blocks xs ⊢ Q) :
    CxxDequeAt block elemSize elemRep ptr xs ⊢ Q := by
  rw [cxxDequeAt_eq]
  exact sepExists_elim fun a => sepExists_elim fun b => sepExists_elim fun c =>
    sepExists_elim fun d => sepExists_elim fun e => h a b c d e

/-- Covariance of `CxxDequeAtRaw` in `block` and `elemRep`. -/
theorem cxxDequeAtRaw_mono {α : Type}
    {block₁ block₂ : BitVec 64 → Nat → SepProp} {elemSize : Nat}
    {elemRep₁ elemRep₂ : BitVec 64 → α → SepProp}
    (hblock : ∀ p n, block₁ p n ⊢ block₂ p n) (helem : ∀ p x, elemRep₁ p x ⊢ elemRep₂ p x)
    (ptr mapFirst : BitVec 64) (mapCap frontSpare startIdx : Nat)
    (blocks : List (BitVec 64)) (xs : List α) :
    CxxDequeAtRaw block₁ elemSize elemRep₁ ptr mapFirst mapCap frontSpare startIdx blocks xs ⊢
      CxxDequeAtRaw block₂ elemSize elemRep₂ ptr mapFirst mapCap frontSpare startIdx blocks xs := by
  rw [cxxDequeAtRaw_eq, cxxDequeAtRaw_eq]
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono (cxxSplitBufferPtrsAt_mono hblock _ _ _ _)
        (cxxDequeBlocksAt_mono hblock helem _ _ _))))))))

/-- Covariance of `CxxDequeAt` in `block` and `elemRep`. -/
theorem cxxDequeAt_mono {α : Type}
    {block₁ block₂ : BitVec 64 → Nat → SepProp} {elemSize : Nat}
    {elemRep₁ elemRep₂ : BitVec 64 → α → SepProp}
    (hblock : ∀ p n, block₁ p n ⊢ block₂ p n) (helem : ∀ p x, elemRep₁ p x ⊢ elemRep₂ p x)
    (ptr : BitVec 64) (xs : List α) :
    CxxDequeAt block₁ elemSize elemRep₁ ptr xs ⊢ CxxDequeAt block₂ elemSize elemRep₂ ptr xs :=
  cxxDequeAt_elim fun _ _ _ _ _ =>
    Entails.trans (cxxDequeAtRaw_mono hblock helem _ _ _ _ _ _ _) cxxDequeAt_of_raw

/-- Split `CxxDequeAtRaw` into its embedded 32-byte `__map_` (`CxxSplitBufferAt`), the trailing
    `__start_` and `__size_` fields, `CxxDequeBlocksAt`, and the pure layout/alignment guards. -/
theorem cxxDequeAtRaw_split_map {α : Type}
    {block : BitVec 64 → Nat → SepProp} {elemSize : Nat} {elemRep : BitVec 64 → α → SepProp}
    {ptr mapFirst : BitVec 64} {mapCap frontSpare startIdx : Nat}
    {blocks : List (BitVec 64)} {xs : List α} :
    CxxDequeAtRaw block elemSize elemRep ptr mapFirst mapCap frontSpare startIdx blocks xs ⊢
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 8 = 0 ∧ ptr.toNat + DEQUE_OBJ_SIZE ≤ 2 ^ 64 ∧
        0 < elemSize ∧ xs.length < 2 ^ 64 ∧
        DequeLayoutWf (dequeBlockCap elemSize) mapCap frontSpare blocks.length startIdx xs.length⌝ ∗
      CxxSplitBufferAt block ptr mapFirst mapCap frontSpare blocks ∗
      ptsToU64 (ptr + 32#64) .full (BitVec.ofNat 64 startIdx) ∗
      ptsToU64 (ptr + 40#64) .full (BitVec.ofNat 64 xs.length) ∗
      CxxDequeBlocksAt block elemSize elemRep startIdx blocks xs := by
  rw [cxxDequeAtRaw_eq]; unfold CxxSplitBufferAt
  refine pure_sepConj_elim_left fun hpure => ?_
  have h32 : ptr.toNat + 32 ≤ 2 ^ 64 := by
    have := hpure.2.2.1; unfold DEQUE_OBJ_SIZE at this; omega
  refine pure_sepConj_intro_left hpure ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 ptr .full mapFirst ∗
         ptsToU64 (ptr + 8#64) .full (mapFirst + BitVec.ofNat 64 (8 * frontSpare)) ∗
         ptsToU64 (ptr + 16#64) .full (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length))) ∗
         ptsToU64 (ptr + 24#64) .full (mapFirst + BitVec.ofNat 64 (8 * mapCap)) ∗
         CxxSplitBufferPtrsAt block mapFirst mapCap frontSpare blocks) ∗
        (ptsToU64 (ptr + 32#64) .full (BitVec.ofNat 64 startIdx) ∗
         ptsToU64 (ptr + 40#64) .full (BitVec.ofNat 64 xs.length) ∗
         CxxDequeBlocksAt block elemSize elemRep startIdx blocks xs)) ?_
  exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨hpure.1, hpure.2.1, h32⟩ Entails.rfl)

/-- Reassemble `CxxDequeAtRaw` from its embedded `CxxSplitBufferAt`, `__start_`, `__size_`,
    `CxxDequeBlocksAt`, and the pure deque layout/header guards. -/
theorem cxxDequeAtRaw_of_split_map {α : Type}
    {block : BitVec 64 → Nat → SepProp} {elemSize : Nat} {elemRep : BitVec 64 → α → SepProp}
    {ptr mapFirst : BitVec 64} {mapCap frontSpare startIdx : Nat}
    {blocks : List (BitVec 64)} {xs : List α}
    (hbnd : ptr.toNat + DEQUE_OBJ_SIZE ≤ 2 ^ 64)
    (hpos : 0 < elemSize) (hlen : xs.length < 2 ^ 64)
    (hwf : DequeLayoutWf (dequeBlockCap elemSize) mapCap frontSpare blocks.length startIdx xs.length) :
    (CxxSplitBufferAt block ptr mapFirst mapCap frontSpare blocks ∗
      ptsToU64 (ptr + 32#64) .full (BitVec.ofNat 64 startIdx) ∗
      ptsToU64 (ptr + 40#64) .full (BitVec.ofNat 64 xs.length) ∗
      CxxDequeBlocksAt block elemSize elemRep startIdx blocks xs) ⊢
      CxxDequeAtRaw block elemSize elemRep ptr mapFirst mapCap frontSpare startIdx blocks xs := by
  rw [cxxDequeAtRaw_eq]; unfold CxxSplitBufferAt
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜ptr ≠ 0#64 ∧ ptr.toNat % 8 = 0 ∧ ptr.toNat + 32 ≤ 2 ^ 64⌝ ∗
        (ptsToU64 ptr .full mapFirst ∗
         ptsToU64 (ptr + 8#64) .full (mapFirst + BitVec.ofNat 64 (8 * frontSpare)) ∗
         ptsToU64 (ptr + 16#64) .full (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length))) ∗
         ptsToU64 (ptr + 24#64) .full (mapFirst + BitVec.ofNat 64 (8 * mapCap)) ∗
         ptsToU64 (ptr + 32#64) .full (BitVec.ofNat 64 startIdx) ∗
         ptsToU64 (ptr + 40#64) .full (BitVec.ofNat 64 xs.length) ∗
         CxxSplitBufferPtrsAt block mapFirst mapCap frontSpare blocks ∗
         CxxDequeBlocksAt block elemSize elemRep startIdx blocks xs)) ?_
  exact pure_sepConj_elim_left fun ⟨hne, hal, _⟩ =>
    pure_sepConj_intro_left ⟨hne, hal, hbnd, hpos, hlen, hwf⟩ Entails.rfl

/-- Default-constructed empty `std::__1::deque<T>` from six zero-initialized 8-byte header words. -/
theorem cxxDequeAt_empty {α : Type}
    {block : BitVec 64 → Nat → SepProp} {elemSize : Nat} {elemRep : BitVec 64 → α → SepProp}
    {ptr : BitVec 64} (hne : ptr ≠ 0#64) (hal : ptr.toNat % 8 = 0)
    (hbnd : ptr.toNat + DEQUE_OBJ_SIZE ≤ 2 ^ 64) (hpos : 0 < elemSize) :
    (ptsToU64 ptr .full 0#64 ∗ ptsToU64 (ptr + 8#64) .full 0#64 ∗
      ptsToU64 (ptr + 16#64) .full 0#64 ∗ ptsToU64 (ptr + 24#64) .full 0#64 ∗
      ptsToU64 (ptr + 32#64) .full 0#64 ∗ ptsToU64 (ptr + 40#64) .full 0#64) ⊢
      CxxDequeAt block elemSize elemRep ptr ([] : List α) := by
  refine Entails.trans ?_
    (cxxDequeAt_of_raw (mapFirst := 0#64) (mapCap := 0) (frontSpare := 0) (startIdx := 0) (blocks := []))
  rw [cxxDequeAtRaw_eq, cxxDequeBlocksAt_nil]
  simp only [List.length_nil, Nat.add_zero, Nat.mul_zero, BitVec.add_zero]
  refine pure_sepConj_intro_left ⟨hne, hal, hbnd, hpos, by omega, deque_empty_wf (dequeBlockCap_pos hpos)⟩ ?_
  have htail : emp ⊢ CxxSplitBufferPtrsAt block 0#64 0 0 [] ∗ ⌜True ∧ True⌝ :=
    Entails.trans (by sep_perm : emp ⊢ emp ∗ emp)
      (sepConj_mono (cxxSplitBufferPtrsAt_empty block) (pure_intro ⟨trivial, trivial⟩))
  exact Entails.trans (by sep_perm :
    _ ⊢ ptsToU64 ptr .full 0#64 ∗ ptsToU64 (ptr + 8#64) .full 0#64 ∗
        ptsToU64 (ptr + 16#64) .full 0#64 ∗ ptsToU64 (ptr + 24#64) .full 0#64 ∗
        ptsToU64 (ptr + 32#64) .full 0#64 ∗ ptsToU64 (ptr + 40#64) .full 0#64 ∗ emp)
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ htail))))))

/-- Focus logical element `i < xs.length` inside `CxxDequeAtRaw` as a `CxxFocus`. -/
theorem cxxDequeAtRaw_lookup_acc {α : Type}
    {block : BitVec 64 → Nat → SepProp} {elemSize : Nat} {elemRep : BitVec 64 → α → SepProp}
    {ptr mapFirst : BitVec 64} {mapCap frontSpare startIdx : Nat}
    {blocks : List (BitVec 64)} {xs : List α} (i : Nat) (hi : i < xs.length) :
    CxxDequeAtRaw block elemSize elemRep ptr mapFirst mapCap frontSpare startIdx blocks xs ⊢
      CxxFocus elemRep
        (CxxDequeAtRaw block elemSize elemRep ptr mapFirst mapCap frontSpare startIdx blocks)
        (xs.set i)
        (blocks[dequeBlockIdx (dequeBlockCap elemSize) startIdx i]! +
          BitVec.ofNat 64 (elemSize * dequeSlotIdx (dequeBlockCap elemSize) startIdx i))
        (xs[i]'hi) := by
  rw [cxxDequeAtRaw_eq]
  refine pure_sepConj_elim_left fun hpure => ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ CxxDequeBlocksAt block elemSize elemRep startIdx blocks xs ∗
        (ptsToU64 ptr .full mapFirst ∗
         ptsToU64 (ptr + 8#64) .full (mapFirst + BitVec.ofNat 64 (8 * frontSpare)) ∗
         ptsToU64 (ptr + 16#64) .full (mapFirst + BitVec.ofNat 64 (8 * (frontSpare + blocks.length))) ∗
         ptsToU64 (ptr + 24#64) .full (mapFirst + BitVec.ofNat 64 (8 * mapCap)) ∗
         ptsToU64 (ptr + 32#64) .full (BitVec.ofNat 64 startIdx) ∗
         ptsToU64 (ptr + 40#64) .full (BitVec.ofNat 64 xs.length) ∗
         CxxSplitBufferPtrsAt block mapFirst mapCap frontSpare blocks)) ?_
  refine Entails.trans (sepConj_mono_left _ (cxxDequeBlocksAt_lookup_acc startIdx blocks xs hi))
    (cxxFocus_map fun y => ?_)
  rw [cxxDequeAtRaw_eq]; simp only [List.length_set]
  exact pure_sepConj_intro_left hpure (by sep_perm)

/-- Focus logical element `i < xs.length` inside existential `CxxDequeAt` as a `CxxFocus`. -/
theorem cxxDequeAt_lookup_acc {α : Type}
    {block : BitVec 64 → Nat → SepProp} {elemSize : Nat} {elemRep : BitVec 64 → α → SepProp}
    {ptr : BitVec 64} {xs : List α} (i : Nat) (hi : i < xs.length) :
    CxxDequeAt block elemSize elemRep ptr xs ⊢
      ∃ₛ (elemPtr : BitVec 64),
        CxxFocus elemRep (CxxDequeAt block elemSize elemRep ptr) (xs.set i) elemPtr (xs[i]'hi) :=
  cxxDequeAt_elim fun _ _ _ _ _ =>
    Entails.trans (cxxDequeAtRaw_lookup_acc i hi)
      (Entails.trans (CxxFocus.mono_container fun _ => cxxDequeAt_of_raw)
        (sepExists_intro (fun p => CxxFocus elemRep (CxxDequeAt block elemSize elemRep ptr) (xs.set i) p (xs[i]'hi)) _))

/-- Focus the front element (`index 0`) of a non-empty `CxxDequeAt`. -/
theorem cxxDequeAt_front_acc {α : Type}
    {block : BitVec 64 → Nat → SepProp} {elemSize : Nat} {elemRep : BitVec 64 → α → SepProp}
    {ptr : BitVec 64} {x : α} {rest : List α} :
    CxxDequeAt block elemSize elemRep ptr (x :: rest) ⊢
      ∃ₛ (elemPtr : BitVec 64),
        CxxFocus elemRep (CxxDequeAt block elemSize elemRep ptr) (fun x' => x' :: rest) elemPtr x := by
  have hupd : (x :: rest).set 0 = (fun x' => x' :: rest) := by funext x'; rfl
  have h := cxxDequeAt_lookup_acc (block := block) (elemSize := elemSize) (elemRep := elemRep)
    (ptr := ptr) (xs := x :: rest) 0 (Nat.zero_lt_succ rest.length)
  rw [List.getElem_cons_zero, hupd] at h; exact h

/-- Focus the back element (`index init.length`) of `CxxDequeAt ... (init ++ [x])`. -/
theorem cxxDequeAt_back_acc {α : Type}
    {block : BitVec 64 → Nat → SepProp} {elemSize : Nat} {elemRep : BitVec 64 → α → SepProp}
    {ptr : BitVec 64} {init : List α} {x : α} :
    CxxDequeAt block elemSize elemRep ptr (init ++ [x]) ⊢
      ∃ₛ (elemPtr : BitVec 64),
        CxxFocus elemRep (CxxDequeAt block elemSize elemRep ptr) (fun x' => init ++ [x']) elemPtr x := by
  have hi : init.length < (init ++ [x]).length := by simp
  have hget : (init ++ [x])[init.length]'hi = x := by simp
  have hupd : (init ++ [x]).set init.length = (fun x' => init ++ [x']) := by
    funext x'; induction init <;> simp [*]
  have h := cxxDequeAt_lookup_acc (block := block) (elemSize := elemSize) (elemRep := elemRep)
    (ptr := ptr) (xs := init ++ [x]) init.length hi
  rw [hget, hupd] at h; exact h

end VerifiedLibraries.Libcxx
