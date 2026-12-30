/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.RustStd.Proofs.Focus
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecOwn
public import VerifiedLibraries.RustStd.Proofs.Containers.ElemRep

/-!
# Bitwise-Relocatable Element Ownership (`VerifiedLibraries.RustStd.Proofs.Containers.SplitElemRep`)

Splits a Rust element's spatial ownership into address-independent inline bytes (`bytes x w`,
length `layout.elemSize`) and separated non-contiguous heap ownership (`heapOwn x w`):
1. `SplitElemRep` typeclass, `elemRep`, `move_bytes`, and pack/unpack lemmas;
2. Alignment-parametric `RustSplitVecBufOwn`, `RustSplitRawVecAt`, `RustSplitVecAtPtr`, `RustSplitVecAt`;
3. Six uniform bitwise-relocatable combinators (`relocate`, `memmove_insert`, `memmove_remove`,
   `append`, `swap`, `reclaim_copy` / `DropElemStep`) valid for all `Copy` and nested `Drop` types;
4. Builders & instances: `ofCopy` (scalar & fixed-byte types), `ofRustHOVec`, `ofRustSplitVec`,
   `ofRustBox`, `ofRustString`, `prod`, and `comap`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep

/-! ## 1. `SplitElemRep` Typeclass & Core Pack/Unpack -/

/-- Bitwise-relocatable Rust element representation separating a fixed-size inline byte image
    (`bytes x w`, independent of inline address) from separated heap ownership (`heapOwn x w`). -/
class SplitElemRep (T : Type) where
  layout    : RawVecLayout
  valid     : layout.ValidPow2
  Witness   : Type
  wf        : T → Witness → Prop
  bytes     : T → Witness → List (BitVec 8)
  heapOwn   : T → Witness → SepProp
  bytes_len : ∀ x w, wf x w → (bytes x w).length = layout.elemSize

/-- Spatial ownership of a single `SplitElemRep` element `x : T` stored inline at `p`. -/
@[expose] def SplitElemRep.elemRep {T : Type} [r : SplitElemRep T] (p : BitVec 64) (x : T) : SepProp :=
  ∃ₛ w : r.Witness, ⌜r.wf x w⌝ ∗ ptsTo p .full (r.bytes x w) ∗ r.heapOwn x w

/-- Extract the inline bytes of a single `SplitElemRep` element for bitwise move to any `dst`. -/
theorem SplitElemRep.move_bytes {T : Type} [r : SplitElemRep T] (src : BitVec 64) (x : T) :
    r.elemRep src x ⊢
      ∃ₛ bs : List (BitVec 8), ⌜bs.length = r.layout.elemSize⌝ ∗ ptsTo src .full bs ∗
        (∀ₛ dst, ptsTo dst .full bs -∗ r.elemRep dst x) := by
  unfold SplitElemRep.elemRep
  refine sepExists_elim fun w => pure_sepConj_elim_left fun hwf => ?_
  refine Entails.trans ?_ (sepExists_intro _ (r.bytes x w))
  refine pure_sepConj_intro_left (r.bytes_len x w hwf)
    (sepConj_mono_right _ (sepForall_intro fun dst => sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ w)
  exact pure_sepConj_intro_left hwf (by sep_perm)

/-- Pairwise witness well-formedness over `xs` and `ws`. -/
@[expose] def SplitElemRep.listWf {T : Type} [r : SplitElemRep T] : List T → List r.Witness → Prop
  | [], [] => True
  | x :: xs, w :: ws => r.wf x w ∧ listWf xs ws
  | _, _ => False

/-- Contiguous inline byte concatenation of `xs` under witness list `ws`. -/
@[expose] def SplitElemRep.flatBytes {T : Type} [r : SplitElemRep T] :
    List T → List r.Witness → List (BitVec 8)
  | x :: xs, w :: ws => r.bytes x w ++ flatBytes xs ws
  | _, _ => []

/-- Separated non-contiguous heap ownership of `xs` under witness list `ws`. -/
@[expose] def SplitElemRep.heapOwnList {T : Type} [r : SplitElemRep T] :
    List T → List r.Witness → SepProp
  | [], [] => emp
  | x :: xs, w :: ws => r.heapOwn x w ∗ heapOwnList xs ws
  | _, _ => ⌜False⌝

theorem SplitElemRep.flatBytes_length {T : Type} [r : SplitElemRep T]
    (xs : List T) (ws : List r.Witness) (hwf : r.listWf xs ws) :
    (r.flatBytes xs ws).length = r.layout.elemSize * xs.length := by
  induction xs generalizing ws with
  | nil => cases ws <;> first | rfl | exact False.elim hwf
  | cons x rest ih =>
    cases ws with
    | nil => exact False.elim hwf
    | cons w ws' =>
      obtain ⟨hw, hrest⟩ := hwf; dsimp only [SplitElemRep.flatBytes]
      rw [List.length_append, r.bytes_len x w hw, ih ws' hrest, List.length_cons, Nat.mul_succ]; omega

private theorem sep_exists_pure_pull_r {α : Sort _} {P Q : SepProp}
    {p : α → Prop} {Φ : α → SepProp}
    (hk : ∀ a, p a → (P ∗ Φ a) ⊢ Q) : (P ∗ ∃ₛ a, ⌜p a⌝ ∗ Φ a) ⊢ Q := by
  rw [sepConj_comm, sepExists_sepConj_left]
  refine sepExists_elim fun a => ?_
  rw [sepConj_assoc]
  exact pure_sepConj_elim_left fun hp => Entails.trans (by sep_perm) (hk a hp)

private theorem sep_wand_ptsTo (dst : BitVec 64) (bs : List (BitVec 8)) (Q : BitVec 64 → SepProp) :
    (ptsTo dst .full bs ∗ (∀ₛ d, ptsTo d .full bs -∗ Q d)) ⊢ Q dst :=
  Entails.trans (sepConj_mono_right _ (sepForall_elim _ dst)) (sepImp_mp_symm _ _)

/-- Unpack `RustElemsAt r.layout.elemSize r.elemRep ptr xs` into contiguous inline bytes
    `ptsTo ptr .full (r.flatBytes xs ws)` separated from `r.heapOwnList xs ws`. -/
theorem rustElemsAt_splitElemRep_unpack {T : Type} [r : SplitElemRep T]
    (ptr : BitVec 64) (xs : List T) (h264 : r.layout.elemSize * xs.length ≤ 2 ^ 64) :
    RustElemsAt r.layout.elemSize r.elemRep ptr xs ⊢
      ∃ₛ ws : List r.Witness,
        ⌜r.listWf xs ws ∧ (r.flatBytes xs ws).length = r.layout.elemSize * xs.length⌝ ∗
        ptsTo ptr .full (r.flatBytes xs ws) ∗ r.heapOwnList xs ws := by
  induction xs generalizing ptr with
  | nil =>
    refine Entails.trans ?_ (sepExists_intro _ [])
    refine pure_sepConj_intro_left ⟨trivial, rfl⟩ ?_
    simp only [RustElemsAt_nil, SplitElemRep.flatBytes, SplitElemRep.heapOwnList,
      ptsTo_nil, emp_sepConj]; exact Entails.rfl
  | cons x rest ih =>
    rw [List.length_cons, Nat.mul_succ] at h264; rw [RustElemsAt_cons]
    refine Entails.trans (sepConj_mono_right _ (ih _ (by omega))) ?_
    unfold SplitElemRep.elemRep; rw [sepExists_sepConj_left]
    refine sepExists_elim fun w => ?_; rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hw => ?_
    refine sep_exists_pure_pull_r fun ws ⟨hrest_wf, hrest_len⟩ => ?_
    have hlen_w := r.bytes_len x w hw
    have happ_le : (r.bytes x w).length + (r.flatBytes rest ws).length ≤ 2 ^ 64 := by omega
    have hcons_len : (r.flatBytes (x :: rest) (w :: ws)).length = r.layout.elemSize * (x :: rest).length := by
      dsimp only [SplitElemRep.flatBytes]; rw [List.length_append, hlen_w, hrest_len, List.length_cons, Nat.mul_succ]; omega
    refine Entails.trans ?_ (sepExists_intro _ (w :: ws))
    refine pure_sepConj_intro_left ⟨⟨hw, hrest_wf⟩, hcons_len⟩ ?_
    dsimp only [SplitElemRep.flatBytes, SplitElemRep.heapOwnList]
    rw [ptsTo_append happ_le, hlen_w]; sep_perm

/-- Repack contiguous inline bytes and `r.heapOwnList` at ANY address `ptr` into `RustElemsAt`. -/
theorem rustElemsAt_splitElemRep_pack {T : Type} [r : SplitElemRep T]
    (ptr : BitVec 64) (xs : List T) (ws : List r.Witness)
    (hwf : r.listWf xs ws) (h264 : r.layout.elemSize * xs.length ≤ 2 ^ 64) :
    (ptsTo ptr .full (r.flatBytes xs ws) ∗ r.heapOwnList xs ws) ⊢
      RustElemsAt r.layout.elemSize r.elemRep ptr xs := by
  induction xs generalizing ptr ws with
  | nil =>
    cases ws with
    | nil => dsimp only [SplitElemRep.flatBytes, SplitElemRep.heapOwnList]; rw [ptsTo_nil, emp_sepConj, RustElemsAt_nil]; exact Entails.rfl
    | cons _ _ => exact False.elim hwf
  | cons x rest ih =>
    cases ws with
    | nil => exact False.elim hwf
    | cons w ws' =>
      obtain ⟨hw, hrest_wf⟩ := hwf; rw [List.length_cons, Nat.mul_succ] at h264
      have hlen_w := r.bytes_len x w hw; have hlen_rest := r.flatBytes_length rest ws' hrest_wf
      have happ_le : (r.bytes x w).length + (r.flatBytes rest ws').length ≤ 2 ^ 64 := by omega
      dsimp only [SplitElemRep.flatBytes, SplitElemRep.heapOwnList]
      rw [ptsTo_append happ_le, hlen_w, RustElemsAt_cons]
      have h1 : (ptsTo ptr .full (r.bytes x w) ∗ r.heapOwn x w) ⊢ r.elemRep ptr x := by
        unfold SplitElemRep.elemRep
        refine Entails.trans ?_ (sepExists_intro _ w)
        exact pure_sepConj_intro_left hw Entails.rfl
      exact Entails.trans (by sep_perm) (sepConj_mono h1 (ih _ ws' hrest_wf (by omega)))

/-! ## 2. Alignment-Parametric `RustSplitVec*` Predicates -/

/-- Alignment-parametric heap-buffer ownership for `RawVec<T>` / `Vec<T>` over `[SplitElemRep T]`,
    carrying `ptr.toNat % 16 = 0 ∧ ptr.toNat % r.layout.elemAlign = 0` when `0 < cap`. -/
@[expose] def RustSplitVecBufOwn {T : Type} [r : SplitElemRep T]
    (block : BitVec 64 → Nat → SepProp) (cap : Nat) (ptr : BitVec 64) (xs : List T)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SepProp :=
  ⌜xs.length ≤ cap ∧ r.layout.elemSize * cap ≤ maxReq ∧ ptr ≠ 0#64 ∧ ptr.toNat < 2 ^ 63 ∧
    (0 < cap → ptr.toNat % 16 = 0 ∧ ptr.toNat % r.layout.elemAlign = 0 ∧
      ptr.toNat + r.layout.elemSize * cap ≤ USER_VA_LIMIT ∧
      ptr.toNat + r.layout.elemSize * cap ≤ 2 ^ 64)⌝ ∗
  if 0 < cap then
    RustElemsAt r.layout.elemSize r.elemRep ptr xs ∗
    ptsToUninit (ptr + BitVec.ofNat 64 (r.layout.elemSize * xs.length))
      (r.layout.elemSize * (cap - xs.length)) ∗
    block ptr (r.layout.elemSize * cap)
  else ⌜xs = []⌝

/-- Alignment-parametric 16-byte `RawVec<T>` struct `[cap, ptr]` over `[SplitElemRep T]`. -/
@[expose] def RustSplitRawVecAt {T : Type} [r : SplitElemRep T] (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (cap : Nat) (ptr : BitVec 64) (xs : List T)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SepProp :=
  ⌜selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
  ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (selfPtr + 8#64) .full ptr ∗
  RustSplitVecBufOwn block cap ptr xs maxReq

/-- Alignment-parametric 24-byte `Vec<T>` struct `[cap, ptr, len]` with exposed `(cap, ptr)`. -/
@[expose] def RustSplitVecAtPtr {T : Type} [r : SplitElemRep T] (block : BitVec 64 → Nat → SepProp)
    (vecPtr : BitVec 64) (cap : Nat) (ptr : BitVec 64) (xs : List T)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SepProp :=
  ⌜vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
  ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full ptr ∗
  ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 xs.length) ∗ RustSplitVecBufOwn block cap ptr xs maxReq

/-- Alignment-parametric existential-`(cap, ptr)` 24-byte `Vec<T>` over `[SplitElemRep T]`. -/
@[expose] def RustSplitVecAt {T : Type} [r : SplitElemRep T] (block : BitVec 64 → Nat → SepProp)
    (vecPtr : BitVec 64) (xs : List T) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SepProp :=
  ∃ₛ (cap : Nat) (ptr : BitVec 64), RustSplitVecAtPtr block vecPtr cap ptr xs maxReq

@[simp] theorem RustSplitVecBufOwn.zero_eq {T : Type} [r : SplitElemRep T]
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (xs : List T) (maxReq : Nat) :
    RustSplitVecBufOwn block 0 ptr xs maxReq =
      (⌜xs.length ≤ 0 ∧ 0 ≤ maxReq ∧ ptr ≠ 0#64 ∧ ptr.toNat < 2 ^ 63 ∧
        (0 < 0 → ptr.toNat % 16 = 0 ∧ ptr.toNat % r.layout.elemAlign = 0 ∧
          ptr.toNat + 0 ≤ USER_VA_LIMIT ∧ ptr.toNat + 0 ≤ 2 ^ 64)⌝ ∗ ⌜xs = []⌝) := by
  unfold RustSplitVecBufOwn; simp only [Nat.mul_zero, Nat.lt_irrefl, ↓reduceIte]

theorem RustSplitVecBufOwn.pos_eq {T : Type} [r : SplitElemRep T]
    {block : BitVec 64 → Nat → SepProp} {cap : Nat} (hpos : 0 < cap) (ptr : BitVec 64) (xs : List T) {maxReq : Nat} :
    RustSplitVecBufOwn block cap ptr xs maxReq =
      (⌜xs.length ≤ cap ∧ r.layout.elemSize * cap ≤ maxReq ∧ ptr ≠ 0#64 ∧ ptr.toNat < 2 ^ 63 ∧
        (0 < cap → ptr.toNat % 16 = 0 ∧ ptr.toNat % r.layout.elemAlign = 0 ∧
          ptr.toNat + r.layout.elemSize * cap ≤ USER_VA_LIMIT ∧ ptr.toNat + r.layout.elemSize * cap ≤ 2 ^ 64)⌝ ∗
       RustElemsAt r.layout.elemSize r.elemRep ptr xs ∗
       ptsToUninit (ptr + BitVec.ofNat 64 (r.layout.elemSize * xs.length)) (r.layout.elemSize * (cap - xs.length)) ∗
       block ptr (r.layout.elemSize * cap)) := by
  unfold RustSplitVecBufOwn; simp only [hpos, ↓reduceIte]

theorem RustSplitVecBufOwn.new_dangling {T : Type} [r : SplitElemRep T] (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64 := BitVec.ofNat 64 r.layout.elemAlign)
    (hptr_nz : ptr ≠ 0#64 := by
      intro h; have h1 := r.valid.elemAlign_pos; have h2 := r.valid.2.1.le_max
      have hz : ptr.toNat = 0 := by rw [h]; rfl
      simp [BitVec.toNat_ofNat] at hz; omega)
    (hptr_lt : ptr.toNat < 2 ^ 63 := by have h2 := r.valid.2.1.le_max; simp [BitVec.toNat_ofNat]; omega)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : emp ⊢ RustSplitVecBufOwn (T := T) block 0 ptr [] maxReq := by
  rw [RustSplitVecBufOwn.zero_eq]
  exact pure_sepConj_intro_left ⟨Nat.le_refl 0, Nat.zero_le maxReq, hptr_nz, hptr_lt, fun h => absurd h (Nat.lt_irrefl 0)⟩ (pure_intro rfl)

theorem RustSplitVecBufOwn.of_alloc {T : Type} [r : SplitElemRep T] (block : BitVec 64 → Nat → SepProp)
    {cap : Nat} {ptr : BitVec 64} {maxReq : Nat} (hcap : 0 < cap) (hne : ptr ≠ 0#64) (hal16 : ptr.toNat % 16 = 0)
    (hal : ptr.toNat % r.layout.elemAlign = 0) (hreq : r.layout.elemSize * cap ≤ maxReq)
    (hva : ptr.toNat + r.layout.elemSize * cap ≤ USER_VA_LIMIT) :
    (ptsToUninit ptr (r.layout.elemSize * cap) ∗ block ptr (r.layout.elemSize * cap)) ⊢
      RustSplitVecBufOwn (T := T) block cap ptr [] maxReq := by
  rw [RustSplitVecBufOwn.pos_eq hcap]
  have hlt63 := AtomSep.ABI.Rust.user_va_lt_two_pow_63 hva
  have hbnd64 : ptr.toNat + r.layout.elemSize * cap ≤ 2 ^ 64 := Nat.le_trans hva (by decide)
  refine pure_sepConj_intro_left ⟨Nat.zero_le _, hreq, hne, hlt63, fun _ => ⟨hal16, hal, hva, hbnd64⟩⟩ ?_
  simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero, RustElemsAt_nil, emp_sepConj, BitVec.add_zero]; exact Entails.rfl

theorem RustSplitVecBufOwn.toRustHOVecBufOwn {T : Type} [r : SplitElemRep T] {block : BitVec 64 → Nat → SepProp}
    {cap : Nat} {ptr : BitVec 64} {xs : List T} {maxReq : Nat} :
    RustSplitVecBufOwn block cap ptr xs maxReq ⊢ RustHOVecBufOwn block r.layout.elemSize r.elemRep cap ptr xs maxReq := by
  by_cases hcap : 0 < cap
  · rw [RustSplitVecBufOwn.pos_eq hcap, RustHOVecBufOwn.pos_eq hcap]
    refine pure_sepConj_elim_left fun ⟨hlen, hreq, hne, _, hok⟩ => ?_
    obtain ⟨hal16, _, hva, _⟩ := hok hcap; have hva_lt : USER_VA_LIMIT < 2 ^ 63 := by decide
    exact pure_sepConj_intro_left ⟨hlen, hreq, hne, hal16, by omega⟩ Entails.rfl
  · obtain rfl : cap = 0 := by omega
    rw [RustSplitVecBufOwn.zero_eq, RustHOVecBufOwn.zero_eq]
    refine pure_sepConj_elim_left fun ⟨_, _, hne, hlt, _⟩ => pure_elim fun hxs => pure_intro ⟨hxs, hne, hlt⟩

theorem RustSplitVecAtPtr.split_rawVec {T : Type} [r : SplitElemRep T] {block : BitVec 64 → Nat → SepProp}
    {vecPtr : BitVec 64} {cap : Nat} {ptr : BitVec 64} {xs : List T} {maxReq : Nat} :
    RustSplitVecAtPtr block vecPtr cap ptr xs maxReq ⊢
      (⌜vecPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗ RustSplitRawVecAt block vecPtr cap ptr xs maxReq ∗
       ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 xs.length)) := by
  unfold RustSplitVecAtPtr RustSplitRawVecAt
  refine pure_sepConj_elim_left fun ⟨hne, hal, hbnd⟩ => pure_sepConj_intro_left hbnd ?_
  exact Entails.trans (by sep_perm) (sepConj_mono (pure_sepConj_intro_left ⟨hne, hal, by omega⟩ Entails.rfl) Entails.rfl)

theorem RustSplitVecAtPtr.of_rawVec {T : Type} [r : SplitElemRep T] {block : BitVec 64 → Nat → SepProp}
    {vecPtr : BitVec 64} {cap : Nat} {ptr : BitVec 64} {xs : List T} {maxReq : Nat} (hbnd : vecPtr.toNat + 24 ≤ 2 ^ 64) :
    (RustSplitRawVecAt block vecPtr cap ptr xs maxReq ∗ ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 xs.length)) ⊢
      RustSplitVecAtPtr block vecPtr cap ptr xs maxReq := by
  unfold RustSplitVecAtPtr RustSplitRawVecAt; rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hne, hal, _⟩ => pure_sepConj_intro_left ⟨hne, hal, hbnd⟩ (Entails.of_eq (by sep_perm))

/-! ## 3. Six Uniform Bitwise-Relocatable Array Combinators -/

/-- **Combinator 1 (Relocate / `realloc` / `memcpy`)**: expose the contiguous inline byte array of
    `xs` at `src` with a wand rebuilding `RustElemsAt` at any `dst` without touching `heapOwn`. -/
theorem rustElemsAt_splitElemRep_relocate {T : Type} [r : SplitElemRep T]
    (src : BitVec 64) (xs : List T) (h264 : r.layout.elemSize * xs.length ≤ 2 ^ 64) :
    RustElemsAt r.layout.elemSize r.elemRep src xs ⊢
      ∃ₛ bs : List (BitVec 8), ⌜bs.length = r.layout.elemSize * xs.length⌝ ∗ ptsTo src .full bs ∗
        (∀ₛ dst, ptsTo dst .full bs -∗ RustElemsAt r.layout.elemSize r.elemRep dst xs) := by
  refine Entails.trans (rustElemsAt_splitElemRep_unpack src xs h264)
    (sepExists_elim fun ws => pure_sepConj_elim_left fun ⟨hwf, hlen⟩ => ?_)
  refine Entails.trans ?_ (sepExists_intro _ (r.flatBytes xs ws))
  refine pure_sepConj_intro_left hlen (sepConj_mono_right _ (sepForall_intro fun dst => sepImp_intro ?_))
  exact Entails.trans (by sep_perm) (rustElemsAt_splitElemRep_pack dst xs ws hwf h264)

/-- Lift any byte-level `RustVecBufOwnAligned` buffer operation uniformly to `RustSplitVecBufOwn`. -/
theorem rustSplitVecBufOwn_relocate_wand {T : Type} [r : SplitElemRep T]
    (block : BitVec 64 → Nat → SepProp) (cap : Nat) (ptr : BitVec 64) (xs : List T)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) :
    RustSplitVecBufOwn block cap ptr xs maxReq ⊢
      ∃ₛ bs : List (BitVec 8), ⌜bs.length = r.layout.elemSize * xs.length⌝ ∗
        RustVecBufOwnAligned block r.layout.elemAlign r.layout.elemSize cap ptr bs maxReq ∗
        (∀ₛ newCap newPtr,
          RustVecBufOwnAligned block r.layout.elemAlign r.layout.elemSize newCap newPtr bs maxReq -∗
          RustSplitVecBufOwn block newCap newPtr xs maxReq) := by
  by_cases hcap : 0 < cap
  · rw [RustSplitVecBufOwn.pos_eq hcap]
    refine pure_sepConj_elim_left fun ⟨hlen, hreq, hne, hlt, hok⟩ => ?_
    obtain ⟨_, _, _, hbnd64⟩ := hok hcap
    have h264 : r.layout.elemSize * xs.length ≤ 2 ^ 64 := by have := Nat.mul_le_mul_left r.layout.elemSize hlen; omega
    refine Entails.trans (sepConj_mono_left _ (rustElemsAt_splitElemRep_relocate ptr xs h264)) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun bs => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hbs_len => ?_
    have hsub : r.layout.elemSize * cap - bs.length = r.layout.elemSize * (cap - xs.length) := by rw [hbs_len, ← Nat.mul_sub]
    refine Entails.trans ?_ (sepExists_intro _ bs)
    refine pure_sepConj_intro_left hbs_len ?_
    have hbuf : (ptsTo ptr .full bs ∗
        ptsToUninit (ptr + BitVec.ofNat 64 (r.layout.elemSize * xs.length)) (r.layout.elemSize * (cap - xs.length)) ∗
        block ptr (r.layout.elemSize * cap)) ⊢
        RustVecBufOwnAligned block r.layout.elemAlign r.layout.elemSize cap ptr bs maxReq := by
      rw [RustVecBufOwnAligned.pos_eq hcap, hsub, hbs_len]
      exact pure_sepConj_intro_left
        ⟨Nat.mul_le_mul_left _ hlen, hreq, hne, hlt, hok⟩ Entails.rfl
    refine Entails.trans (by sep_perm) (sepConj_mono hbuf ?_)
    refine sepForall_intro fun newCap => sepForall_intro fun newPtr => sepImp_intro ?_
    by_cases hnc : 0 < newCap
    · rw [RustVecBufOwnAligned.pos_eq hnc, RustSplitVecBufOwn.pos_eq hnc, sepConj_comm, sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hblen, hreq', hne', hlt', hok'⟩ => ?_
      have hxs_le : xs.length ≤ newCap := by rw [hbs_len] at hblen; exact Nat.le_of_mul_le_mul_left hblen r.valid.elemSize_pos
      have hsub' : r.layout.elemSize * newCap - bs.length = r.layout.elemSize * (newCap - xs.length) := by rw [hbs_len, ← Nat.mul_sub]
      refine pure_sepConj_intro_left ⟨hxs_le, hreq', hne', hlt', hok'⟩ ?_
      rw [hsub', hbs_len]
      exact Entails.trans (by sep_perm)
        (sepConj_mono_left _ (sep_wand_ptsTo newPtr bs (fun d => RustElemsAt r.layout.elemSize r.elemRep d xs)))
    · obtain rfl : newCap = 0 := by omega
      rw [RustVecBufOwnAligned.zero_eq, RustSplitVecBufOwn.zero_eq, sepConj_comm, sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨_, hreq', hne', hlt', hok'⟩ => ?_
      refine pure_sepConj_elim_left fun hbs0 => ?_
      have hxs0 : xs = [] := by
        have hl : r.layout.elemSize * xs.length = 0 := by rw [← hbs_len, hbs0]; rfl
        rcases Nat.mul_eq_zero.mp hl with h | h
        · have := r.valid.elemSize_pos; omega
        · exact List.eq_nil_of_length_eq_zero h
      subst hxs0; exact pure_sepConj_intro_left ⟨Nat.le_refl 0, hreq', hne', hlt', hok'⟩ (pure_intro rfl)
  · obtain rfl : cap = 0 := by omega
    rw [RustSplitVecBufOwn.zero_eq]
    refine pure_sepConj_elim_left fun ⟨_, hreq, hne, hlt, hok⟩ => pure_elim fun hxs => ?_
    subst hxs; refine Entails.trans ?_ (sepExists_intro _ [])
    refine pure_sepConj_intro_left (by simp) (Entails.trans (Entails.of_eq (emp_sepConj _).symm) (sepConj_mono ?_ ?_))
    · rw [RustVecBufOwnAligned.zero_eq]; exact pure_sepConj_intro_left ⟨Nat.le_refl 0, hreq, hne, hlt, hok⟩ (pure_intro rfl)
    · refine sepForall_intro fun newCap => sepForall_intro fun newPtr => sepImp_intro ?_; rw [emp_sepConj]
      by_cases hnc : 0 < newCap
      · rw [RustVecBufOwnAligned.pos_eq hnc, RustSplitVecBufOwn.pos_eq hnc]
        refine pure_sepConj_elim_left fun ⟨_, hreq', hne', hlt', hok'⟩ =>
          pure_sepConj_intro_left ⟨Nat.zero_le _, hreq', hne', hlt', hok'⟩ ?_
        simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero, ptsTo_nil, RustElemsAt_nil, emp_sepConj]; exact Entails.rfl
      · obtain rfl : newCap = 0 := by omega
        rw [RustVecBufOwnAligned.zero_eq, RustSplitVecBufOwn.zero_eq]
        refine pure_sepConj_elim_left fun hp => pure_elim fun _ =>
          pure_sepConj_intro_left ⟨Nat.le_refl 0, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩ (pure_intro rfl)

/-- **Combinator 2 (`memmove` Insert)**: expose `xs.drop idx` as inline bytes so shifting right by
    `elemSize` and writing `val` at `idx` yields `RustElemsAt ... (xs.take idx ++ [val] ++ xs.drop idx)`. -/
theorem rustElemsAt_splitElemRep_memmove_insert {T : Type} [r : SplitElemRep T]
    (base : BitVec 64) (xs : List T) (idx : Nat) (hidx : idx ≤ xs.length)
    (h264 : r.layout.elemSize * (xs.length - idx) ≤ 2 ^ 64) :
    RustElemsAt r.layout.elemSize r.elemRep base xs ⊢
      ∃ₛ bs_suf : List (BitVec 8), ⌜bs_suf.length = r.layout.elemSize * (xs.length - idx)⌝ ∗
        ptsTo (base + BitVec.ofNat 64 (r.layout.elemSize * idx)) .full bs_suf ∗
        (∀ₛ val : T,
          (r.elemRep (base + BitVec.ofNat 64 (r.layout.elemSize * idx)) val ∗
           ptsTo (base + BitVec.ofNat 64 (r.layout.elemSize * (idx + 1))) .full bs_suf) -∗
          RustElemsAt r.layout.elemSize r.elemRep base (xs.take idx ++ [val] ++ xs.drop idx)) := by
  have hdrop_len : (xs.drop idx).length = xs.length - idx := List.length_drop
  have htake_len : (xs.take idx).length = idx := List.length_take_of_le hidx
  rw [RustElemsAt_split_at r.layout.elemSize r.elemRep base xs idx hidx]
  refine Entails.trans (sepConj_mono_right _
    (rustElemsAt_splitElemRep_relocate _ (xs.drop idx) (by rw [hdrop_len]; exact h264))) ?_
  rw [hdrop_len]; refine sep_exists_pure_pull_r fun bs_suf hlen => ?_
  refine Entails.trans ?_ (sepExists_intro _ bs_suf)
  refine pure_sepConj_intro_left hlen
    (Entails.trans (by sep_perm) (sepConj_mono_right _ (sepForall_intro fun val => sepImp_intro ?_)))
  rw [RustElemsAt_append, RustElemsAt_snoc]; simp only [List.length_append, List.length_singleton, htake_len]
  exact Entails.trans (by sep_perm)
    (sepConj_mono_right _ (sep_wand_ptsTo (base + BitVec.ofNat 64 (r.layout.elemSize * (idx + 1))) bs_suf
      (fun d => RustElemsAt r.layout.elemSize r.elemRep d (xs.drop idx))))

/-- **Combinator 3 (`memmove` Remove)**: extract `xs[idx]` and expose `xs.drop (idx + 1)` as inline
    bytes so shifting left by `elemSize` closes into `RustElemsAt ... (xs.eraseIdx idx)`. -/
theorem rustElemsAt_splitElemRep_memmove_remove {T : Type} [r : SplitElemRep T]
    (base : BitVec 64) (xs : List T) (idx : Nat) (hi : idx < xs.length)
    (h264 : r.layout.elemSize * (xs.length - (idx + 1)) ≤ 2 ^ 64) :
    RustElemsAt r.layout.elemSize r.elemRep base xs ⊢
      ∃ₛ bs_suf : List (BitVec 8), ⌜bs_suf.length = r.layout.elemSize * (xs.length - (idx + 1))⌝ ∗
        r.elemRep (base + BitVec.ofNat 64 (r.layout.elemSize * idx)) (xs[idx]'hi) ∗
        ptsTo (base + BitVec.ofNat 64 (r.layout.elemSize * (idx + 1))) .full bs_suf ∗
        (ptsTo (base + BitVec.ofNat 64 (r.layout.elemSize * idx)) .full bs_suf -∗
          RustElemsAt r.layout.elemSize r.elemRep base (xs.eraseIdx idx)) := by
  have htake_len : (xs.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hi)
  have hdrop_len : (xs.drop (idx + 1)).length = xs.length - (idx + 1) := List.length_drop
  have hdecomp : xs = xs.take idx ++ [xs[idx]'hi] ++ xs.drop (idx + 1) := by
    have hd := List.drop_eq_getElem_cons hi
    calc xs = xs.take idx ++ xs.drop idx := (List.take_append_drop idx xs).symm
      _ = xs.take idx ++ [xs[idx]'hi] ++ xs.drop (idx + 1) := by rw [hd]; simp
  conv => lhs; rw [hdecomp]
  rw [RustElemsAt_append, RustElemsAt_snoc]; simp only [List.length_append, List.length_singleton, htake_len]
  refine Entails.trans (sepConj_mono_right _
    (rustElemsAt_splitElemRep_relocate _ (xs.drop (idx + 1)) (by rw [hdrop_len]; exact h264))) ?_
  rw [hdrop_len]; refine sep_exists_pure_pull_r fun bs_suf hlen => ?_
  refine Entails.trans ?_ (sepExists_intro _ bs_suf)
  refine pure_sepConj_intro_left hlen
    (Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))))
  rw [List.eraseIdx_eq_take_drop_succ, RustElemsAt_append, htake_len]
  exact Entails.trans (by sep_perm)
    (sepConj_mono_right _ (sep_wand_ptsTo (base + BitVec.ofNat 64 (r.layout.elemSize * idx)) bs_suf
      (fun d => RustElemsAt r.layout.elemSize r.elemRep d (xs.drop (idx + 1)))))

/-- **Combinator 4 (Bulk Append)**: relocate `ys` from `src` into spare capacity at
    `base + elemSize * xs.length` to produce `RustElemsAt ... base (xs ++ ys)`. -/
theorem rustElemsAt_splitElemRep_append {T : Type} [r : SplitElemRep T]
    (base src : BitVec 64) (xs ys : List T) (h264 : r.layout.elemSize * ys.length ≤ 2 ^ 64) :
    (RustElemsAt r.layout.elemSize r.elemRep base xs ∗
      RustElemsAt r.layout.elemSize r.elemRep src ys) ⊢
      ∃ₛ bs_y : List (BitVec 8), ⌜bs_y.length = r.layout.elemSize * ys.length⌝ ∗ ptsTo src .full bs_y ∗
        (ptsTo (base + BitVec.ofNat 64 (r.layout.elemSize * xs.length)) .full bs_y -∗
          RustElemsAt r.layout.elemSize r.elemRep base (xs ++ ys)) := by
  refine Entails.trans (sepConj_mono_right _ (rustElemsAt_splitElemRep_relocate src ys h264)) ?_
  refine sep_exists_pure_pull_r fun bs_y hlen => ?_
  refine Entails.trans ?_ (sepExists_intro _ bs_y)
  refine pure_sepConj_intro_left hlen (Entails.trans (by sep_perm) (sepConj_mono_right _ (sepImp_intro ?_)))
  rw [RustElemsAt_append]
  exact Entails.trans (by sep_perm)
    (sepConj_mono_right _ (sep_wand_ptsTo (base + BitVec.ofNat 64 (r.layout.elemSize * xs.length)) bs_y
      (fun d => RustElemsAt r.layout.elemSize r.elemRep d ys)))

/-- Pure list-element swap at indices `i` and `j`. -/
@[expose] def listSwap {α : Type} (xs : List α) (i j : Nat)
    (hi : i < xs.length) (hj : j < xs.length) : List α :=
  (xs.set i (xs[j]'hj)).set j (xs[i]'hi)

/-- **Combinator 5 (Inline-Byte Swap)**: focus `i < j < xs.length` via `ContainerFocus2`, expose
    their inline bytes, and close after exchanging them into `RustElemsAt ... (listSwap xs i j _ _)`. -/
theorem rustElemsAt_splitElemRep_swap {T : Type} [r : SplitElemRep T]
    (base : BitVec 64) (xs : List T) {i j : Nat} (hij : i < j) (hj : j < xs.length) :
    RustElemsAt r.layout.elemSize r.elemRep base xs ⊢
      ∃ₛ (bs_i bs_j : List (BitVec 8)),
        ⌜bs_i.length = r.layout.elemSize ∧ bs_j.length = r.layout.elemSize⌝ ∗
        ptsTo (base + BitVec.ofNat 64 (r.layout.elemSize * i)) .full bs_i ∗
        ptsTo (base + BitVec.ofNat 64 (r.layout.elemSize * j)) .full bs_j ∗
        ((ptsTo (base + BitVec.ofNat 64 (r.layout.elemSize * i)) .full bs_j ∗
          ptsTo (base + BitVec.ofNat 64 (r.layout.elemSize * j)) .full bs_i) -∗
          RustElemsAt r.layout.elemSize r.elemRep base (listSwap xs i j (Nat.lt_trans hij hj) hj)) := by
  refine Entails.trans (rustElemsAt_lookup2_acc r.layout.elemSize r.elemRep base xs hij hj) ?_
  unfold ContainerFocus2
  refine Entails.trans (sepConj_mono (r.move_bytes _ _) (sepConj_mono (r.move_bytes _ _) Entails.rfl)) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun bs_i => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hlen_i => ?_
  rw [sepConj_comm (ptsTo _ _ _ ∗ _), sepConj_assoc, sepConj_comm (sepExists _)]
  refine sep_exists_pure_pull_r fun bs_j hlen_j => ?_
  refine Entails.trans ?_ (sepExists_intro _ bs_i)
  refine Entails.trans ?_ (sepExists_intro _ bs_j)
  refine pure_sepConj_intro_left ⟨hlen_i, hlen_j⟩
    (Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))))
  refine Entails.trans (Entails.trans (by sep_perm)
    (sepConj_mono
      (sep_wand_ptsTo (base + BitVec.ofNat 64 (r.layout.elemSize * i)) bs_j (fun d => r.elemRep d (xs[j]'hj)))
      (sepConj_mono
        (sep_wand_ptsTo (base + BitVec.ofNat 64 (r.layout.elemSize * j)) bs_i
          (fun d => r.elemRep d (xs[i]'(Nat.lt_trans hij hj))))
        Entails.rfl))) ?_
  unfold listSwap
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
    (Entails.trans (sepForall_elim _ (xs[j]'hj)) (sepForall_elim _ (xs[i]'(Nat.lt_trans hij hj)))))) ?_
  rw [sepConj_left_comm]
  exact Entails.trans (sepConj_mono_right _ (sepImp_mp_symm _ _)) (sepImp_mp_symm _ _)

/-- **Combinator 6a (`Copy` Element Reclaim)**: reclaim any `heapOwn = emp` element via `|==>`. -/
theorem SplitElemRep.reclaim_copy {T : Type} [r : SplitElemRep T]
    (hcopy : ∀ x w, r.heapOwn x w = emp) (p : BitVec 64) (x : T) :
    r.elemRep p x ⊢ |==> ptsToUninit p r.layout.elemSize := by
  unfold SplitElemRep.elemRep
  refine sepExists_elim fun w => pure_sepConj_elim_left fun hwf => ?_
  rw [hcopy x w, sepConj_emp, ← r.bytes_len x w hwf]; exact ptsTo_uninit_of_full p (r.bytes x w)

/-- **Combinator 6b (`Copy` Buffer Reclaim)**: reclaim a live `RustSplitVecBufOwn` (`0 < cap`)
    for any `Copy` `SplitElemRep` back to `ptsToUninit ptr (elemSize * cap) ∗ block`. -/
theorem rustSplitVecBufOwn_reclaim_copy {T : Type} [r : SplitElemRep T]
    {block : BitVec 64 → Nat → SepProp} {cap : Nat} {ptr : BitVec 64} {xs : List T} {maxReq : Nat}
    (hcap : 0 < cap) (hcopy : ∀ x w, r.heapOwn x w = emp) :
    RustSplitVecBufOwn block cap ptr xs maxReq ⊢
      |==> (⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % r.layout.elemAlign = 0 ∧
          r.layout.elemSize * cap ≤ maxReq ∧ ptr.toNat + r.layout.elemSize * cap ≤ USER_VA_LIMIT ∧
          ptr.toNat + r.layout.elemSize * cap ≤ 2 ^ 64⌝ ∗
        ptsToUninit ptr (r.layout.elemSize * cap) ∗ block ptr (r.layout.elemSize * cap)) := by
  rw [RustSplitVecBufOwn.pos_eq hcap]
  refine pure_sepConj_elim_left fun ⟨hlen, hreq, hne, _, hok⟩ => ?_
  obtain ⟨hal16, hal, hva, hbnd64⟩ := hok hcap
  have h264_len : r.layout.elemSize * xs.length ≤ 2 ^ 64 := by have := Nat.mul_le_mul_left r.layout.elemSize hlen; omega
  have hsum : r.layout.elemSize * cap = r.layout.elemSize * xs.length + r.layout.elemSize * (cap - xs.length) := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' hlen]
  have h264_cap : r.layout.elemSize * xs.length + r.layout.elemSize * (cap - xs.length) ≤ 2 ^ 64 := by rw [← hsum]; omega
  refine Entails.trans (sepConj_mono_left _ (RustElemsAt_to_ptsToUninit (SplitElemRep.reclaim_copy hcopy) ptr xs h264_len)) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono (pure_sepConj_intro_left ⟨hne, hal16, hal, hreq, hva, hbnd64⟩ ?_))
  rw [hsum, ptsToUninit_add h264_cap]; sep_perm

/-- **Combinator 6c (`DropElemStep`)**: unified per-element drop capability for `Vec<T>` covering
    zero-cost `Copy` reclamation (`copy`) and real `drop_in_place<T>` callbacks (`dropFn`). -/
inductive DropElemStep {B T : Type} [r : SplitElemRep T]
    (onExit : ProcessOutcome → Prop) (ctx : SepProp) (Heap : B → SepProp) :
    (B → T → B) → Nat → Prop where
  | copy (hcopy : ∀ x w, r.heapOwn x w = emp) : DropElemStep onExit ctx Heap (fun b _ => b) 0
  | dropFn (dropPc : BitVec 64) (afterElemDrop : B → T → B) (dropStackNeed : Nat)
      (call_ok : ∀ (b : B) (p : BitVec 64) (x : T),
        AbiCallOk onExit dropPc ctx
          { stackNeed := dropStackNeed
            pre := fun rb => ⌜rb.x0 = p⌝ ∗ r.elemRep p x ∗ Heap b
            post := fun _ _ => ptsToUninit p r.layout.elemSize ∗ Heap (afterElemDrop b x) }) :
      DropElemStep onExit ctx Heap afterElemDrop dropStackNeed

/-- Pool state after dropping every element of `xs` in order. -/
@[expose] def DropElemStep.afterList {B T : Type} (afterElemDrop : B → T → B) (b : B) (xs : List T) : B :=
  xs.foldl afterElemDrop b

/-- Lift a `DropAtomContract` over a fixed `pool` into `DropElemStep` over `Unit`. -/
theorem DropElemStep.ofDropAtomContract {T : Type} [r : SplitElemRep T]
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} {dropPc : BitVec 64} {pool : SepProp} {stackNeed : Nat}
    (h : DropAtomContract r.layout.elemSize r.elemRep onExit ctx dropPc pool stackNeed) :
    DropElemStep (B := Unit) (T := T) onExit ctx (fun _ => pool) (fun _ _ => ()) stackNeed :=
  DropElemStep.dropFn dropPc (fun _ _ => ()) stackNeed fun _ p x => h.call_ok p x

/-! ## 4. Reusable Builders & Instances -/

/-- Build a `SplitElemRep T` for any fixed-size `Copy` type with byte encoder `encode`. -/
@[expose, instance_reducible] def SplitElemRep.ofCopy {T : Type} (L : RawVecLayout) (hL : L.ValidPow2)
    (encode : T → List (BitVec 8)) (henc : ∀ x, (encode x).length = L.elemSize) : SplitElemRep T :=
  ⟨L, hL, Unit, fun _ _ => True, fun x _ => encode x, fun _ _ => emp, fun x _ _ => henc x⟩

theorem SplitElemRep.ofCopy_to_ptsTo {T : Type} (L : RawVecLayout) (hL : L.ValidPow2)
    (encode : T → List (BitVec 8)) (henc : ∀ x, (encode x).length = L.elemSize) (p : BitVec 64) (x : T) :
    (SplitElemRep.ofCopy L hL encode henc).elemRep p x ⊢ ptsTo p .full (encode x) := by
  unfold SplitElemRep.elemRep SplitElemRep.ofCopy; dsimp only []
  refine sepExists_elim fun _ => pure_sepConj_elim_left fun _ => by rw [sepConj_emp]; exact Entails.rfl
theorem SplitElemRep.ofCopy_of_ptsTo {T : Type} (L : RawVecLayout) (hL : L.ValidPow2)
    (encode : T → List (BitVec 8)) (henc : ∀ x, (encode x).length = L.elemSize) (p : BitVec 64) (x : T) :
    ptsTo p .full (encode x) ⊢ (SplitElemRep.ofCopy L hL encode henc).elemRep p x := by
  unfold SplitElemRep.elemRep SplitElemRep.ofCopy; dsimp only []
  refine Entails.trans ?_ (sepExists_intro _ ()); exact pure_sepConj_intro_left trivial (by rw [sepConj_emp]; exact Entails.rfl)
instance instSplitElemRepBitVec8 : SplitElemRep (BitVec 8) := SplitElemRep.ofCopy ⟨1, 1⟩ (by decide) (fun b => [b]) (fun _ => rfl)
instance instSplitElemRepUInt8 : SplitElemRep UInt8 := SplitElemRep.ofCopy ⟨1, 1⟩ (by decide) (fun b => [b.toBitVec]) (fun _ => rfl)
instance instSplitElemRepBitVec32 : SplitElemRep (BitVec 32) := SplitElemRep.ofCopy ⟨4, 4⟩ (by decide) Arm64.leBytes32 AtomSep.Pure.leBytes32_length
instance instSplitElemRepUInt32 : SplitElemRep UInt32 := SplitElemRep.ofCopy ⟨4, 4⟩ (by decide) (fun x => Arm64.leBytes32 x.toBitVec) (fun x => AtomSep.Pure.leBytes32_length x.toBitVec)
instance instSplitElemRepBitVec64 : SplitElemRep (BitVec 64) := SplitElemRep.ofCopy ⟨8, 8⟩ (by decide) Arm64.leBytes64 AtomSep.Pure.leBytes64_length
instance instSplitElemRepUInt64 : SplitElemRep UInt64 := SplitElemRep.ofCopy ⟨8, 8⟩ (by decide) (fun x => Arm64.leBytes64 x.toBitVec) (fun x => AtomSep.Pure.leBytes64_length x.toBitVec)
instance instSplitElemRepInt64 : SplitElemRep Int64 := SplitElemRep.ofCopy ⟨8, 8⟩ (by decide) (fun x => Arm64.leBytes64 x.toBitVec) (fun x => AtomSep.Pure.leBytes64_length x.toBitVec)
instance instSplitElemRepBitVec128 : SplitElemRep (BitVec 128) := SplitElemRep.ofCopy ⟨16, 16⟩ (by decide) Arm64.leBytes128 AtomSep.Pure.leBytes128_length

/-- Fixed-size byte array `{ bs : List (BitVec 8) // bs.length = L.elemSize }` (any valid pow2 alignment). -/
@[expose, instance_reducible] def SplitElemRep.ofFixedBytes (L : RawVecLayout) (hL : L.ValidPow2) :
    SplitElemRep { bs : List (BitVec 8) // bs.length = L.elemSize } := SplitElemRep.ofCopy L hL Subtype.val Subtype.property
/-- Fixed-size `Vector (BitVec 8) L.elemSize` (any valid pow2 alignment). -/
@[expose, instance_reducible] def SplitElemRep.ofVectorBytes (L : RawVecLayout) (hL : L.ValidPow2) :
    SplitElemRep (Vector (BitVec 8) L.elemSize) := SplitElemRep.ofCopy L hL (fun v => v.toList) (fun v => by simp)
/-- Nested `Vec<T>` (`RustHOVecBufOwn`) as a 24-byte `SplitElemRep` element (`Vec<Vec<T>>`). -/
@[expose, instance_reducible] def SplitElemRep.ofRustHOVec {T : Type} (block : BitVec 64 → Nat → SepProp) (elemSize : Nat)
    (_helem : 1 ≤ elemSize) (elemRep : BitVec 64 → T → SepProp) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SplitElemRep (List T) :=
  ⟨⟨8, 24⟩, by decide, Nat × BitVec 64, fun _ _ => True,
   fun xs w => Arm64.leBytes64 (BitVec.ofNat 64 w.1) ++ Arm64.leBytes64 w.2 ++ Arm64.leBytes64 (BitVec.ofNat 64 xs.length),
   fun xs w => RustHOVecBufOwn block elemSize elemRep w.1 w.2 xs maxReq, fun _ _ _ => by simp⟩
/-- Nested alignment-parametric `Vec<T>` (`RustSplitVecBufOwn`) as a 24-byte `SplitElemRep`. -/
@[expose, instance_reducible] def SplitElemRep.ofRustSplitVec {T : Type} [SplitElemRep T]
    (block : BitVec 64 → Nat → SepProp) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SplitElemRep (List T) :=
  ⟨⟨8, 24⟩, by decide, Nat × BitVec 64, fun _ _ => True,
   fun xs w => Arm64.leBytes64 (BitVec.ofNat 64 w.1) ++ Arm64.leBytes64 w.2 ++ Arm64.leBytes64 (BitVec.ofNat 64 xs.length),
   fun xs w => RustSplitVecBufOwn (T := T) block w.1 w.2 xs maxReq, fun _ _ _ => by simp⟩
/-- `Box<T>` (`RustBoxAt`) as an 8-byte `SplitElemRep` element (`align = 8`). -/
@[expose, instance_reducible] def SplitElemRep.ofRustBox {T : Type} (block : BitVec 64 → Nat → SepProp) (elemSize : Nat)
    (elemRep : BitVec 64 → T → SepProp) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SplitElemRep T :=
  ⟨⟨8, 8⟩, by decide, BitVec 64, fun _ _ => True, fun _ ptr => Arm64.leBytes64 ptr,
   fun x ptr => RustBoxAt block elemSize elemRep ptr x maxReq, fun _ _ _ => AtomSep.Pure.leBytes64_length _⟩
/-- `String` (`Vec<u8>` via `RustVecU8BufOwn`) as a 24-byte `SplitElemRep` element. -/
@[expose, instance_reducible] def SplitElemRep.ofRustString (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SplitElemRep (List (BitVec 8)) :=
  ⟨⟨8, 24⟩, by decide, Nat × BitVec 64, fun _ _ => True,
   fun bs w => Arm64.leBytes64 (BitVec.ofNat 64 w.1) ++ Arm64.leBytes64 w.2 ++ Arm64.leBytes64 (BitVec.ofNat 64 bs.length),
   fun bs w => RustVecU8BufOwn block w.1 w.2 bs maxReq, fun _ _ _ => by simp⟩
/-- Combine two `SplitElemRep`s at non-overlapping offsets `off₁`, `off₂` inside composite layout `L`. -/
@[expose, instance_reducible] def SplitElemRep.prod {A B : Type} (r₁ : SplitElemRep A) (r₂ : SplitElemRep B)
    (L : RawVecLayout) (hL : L.ValidPow2) (off₁ off₂ : Nat)
    (hsep : off₁ + r₁.layout.elemSize ≤ off₂) (hfit : off₂ + r₂.layout.elemSize ≤ L.elemSize) : SplitElemRep (A × B) :=
  ⟨L, hL, r₁.Witness × r₂.Witness × List (BitVec 8) × List (BitVec 8) × List (BitVec 8),
   fun x w => r₁.wf x.1 w.1 ∧ r₂.wf x.2 w.2.1 ∧ w.2.2.1.length = off₁ ∧
     w.2.2.2.1.length = off₂ - (off₁ + r₁.layout.elemSize) ∧ w.2.2.2.2.length = L.elemSize - (off₂ + r₂.layout.elemSize),
   fun x w => w.2.2.1 ++ r₁.bytes x.1 w.1 ++ w.2.2.2.1 ++ r₂.bytes x.2 w.2.1 ++ w.2.2.2.2,
   fun x w => r₁.heapOwn x.1 w.1 ∗ r₂.heapOwn x.2 w.2.1,
   fun x w ⟨hw1, hw2, hp0, hp1, hp2⟩ => by
     simp only [List.length_append, r₁.bytes_len x.1 w.1 hw1, r₂.bytes_len x.2 w.2.1 hw2, hp0, hp1, hp2]; omega⟩
/-- Contravariantly transport a `SplitElemRep A` to a user struct `B` along injective projection `proj : B → A`. -/
@[expose, instance_reducible] def SplitElemRep.comap {A B : Type} (r : SplitElemRep A) (proj : B → A) (_hinj : Function.Injective proj) : SplitElemRep B :=
  ⟨r.layout, r.valid, r.Witness, fun b w => r.wf (proj b) w, fun b w => r.bytes (proj b) w,
   fun b w => r.heapOwn (proj b) w, fun b w hwf => r.bytes_len (proj b) w hwf⟩

end VerifiedLibraries.RustStd

end
