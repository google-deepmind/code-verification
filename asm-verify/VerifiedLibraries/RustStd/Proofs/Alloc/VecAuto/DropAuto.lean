/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import ProofLib.Arm64
public import ProofLib.Arm64.V5
public import VerifiedLibraries.RustStd.Proofs.Alloc.AlignedPoolOps
public import VerifiedLibraries.RustStd.Proofs.Alloc.VecAuto.Core
public import VerifiedLibraries.RustStd.Proofs.Alloc.VecAuto.Tactics

/-!
# Uniform ProofLib V5 `Vec<T>` Drop Automation (`VerifiedLibraries.RustStd.Proofs.Alloc.VecAuto.DropAuto`)

Uniform, zero-TCB ProofLib V5 drop infrastructure and tactics for `RawVec<T>::drop` and
`drop_glue<Vec<T>>` across both `Copy` layouts (pow2, non-pow2 `3 B`/`24 B`, over-aligned `32 B`,
`2048 B`) and nested `Drop` element types (`Box<u64>`, `Vec<u32>`, `String`, composite structs):
1. Pure & spatial drop-loop lemmas (`DropElemStep.afterList_{nil,cons}`, `ptsToUninit_join_step`,
   `ptsToUninit_join_tail`, `rustSplitVecBufOwn_reclaim_copy` glue, `SplitElemRep` element unpacks);
2. Parametric `Arm64EnvCtx.withCallFam` builders + `Arm64ExtSound` proofs for loop-varying drop
   callees (`withDropElemFam`, `withRustDeallocFam`, `withRawVecDeallocInnerFam`,
   `withRawVecDropOnlyFam`, `withNoopDropFam`);
3. `rust_vec_drop_auto` and `rust_vec_drop_loop_auto` V5 tactics over `wpBlockTerm_loop_gen`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.VecAuto

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd

/-! ## 1. Pure & Spatial Drop-Loop Lemmas -/

@[simp] theorem DropElemStep.afterList_nil {B T : Type} (f : B → T → B) (b : B) :
    DropElemStep.afterList f b [] = b := rfl

@[simp] theorem DropElemStep.afterList_cons {B T : Type} (f : B → T → B) (b : B)
    (x : T) (xs : List T) :
    DropElemStep.afterList f b (x :: xs) = DropElemStep.afterList f (f b x) xs := rfl

/-- Join a newly-reclaimed element slot `ptsToUninit cur elemSize` with the reclaimed tail
    `ptsToUninit (cur + elemSize) restBytes`. -/
theorem ptsToUninit_join_step {cur : BitVec 64} {elemSize restBytes : Nat}
    (hbnd : elemSize + restBytes ≤ 2 ^ 64) :
    (ptsToUninit cur elemSize ∗ ptsToUninit (cur + BitVec.ofNat 64 elemSize) restBytes) ⊢
      ptsToUninit cur (elemSize + restBytes) := by
  rw [ptsToUninit_add hbnd]; exact Entails.rfl

/-- Join reclaimed active elements `ptsToUninit ptr (elemSize * len)` with the spare tail
    `ptsToUninit (ptr + elemSize * len) (elemSize * (cap - len))` into the full capacity buffer. -/
theorem ptsToUninit_join_tail {ptr : BitVec 64} {elemSize len cap : Nat}
    (hlen : len ≤ cap) (hbnd : elemSize * cap ≤ 2 ^ 64) :
    (ptsToUninit ptr (elemSize * len) ∗
     ptsToUninit (ptr + BitVec.ofNat 64 (elemSize * len)) (elemSize * (cap - len))) ⊢
      ptsToUninit ptr (elemSize * cap) := by
  have hsum : elemSize * cap = elemSize * len + elemSize * (cap - len) := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' hlen]
  have hbnd' : elemSize * len + elemSize * (cap - len) ≤ 2 ^ 64 := by omega
  rw [hsum, ptsToUninit_add hbnd']; exact Entails.rfl

/-- When `len = 0` and `0 < cap`, `RustSplitVecBufOwn` already exposes `ptsToUninit ptr (elemSize * cap) ∗ block`. -/
theorem rustSplitVecBufOwn_empty_to_uninit {T : Type} [r : SplitElemRep T]
    {block : BitVec 64 → Nat → SepProp} {cap : Nat} {ptr : BitVec 64} {maxReq : Nat}
    (hcap : 0 < cap) :
    RustSplitVecBufOwn (T := T) block cap ptr [] maxReq ⊢
      (⌜r.layout.elemSize * cap ≤ maxReq ∧ ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
        ptr.toNat % r.layout.elemAlign = 0 ∧ ptr.toNat + r.layout.elemSize * cap ≤ USER_VA_LIMIT ∧
        ptr.toNat + r.layout.elemSize * cap ≤ 2 ^ 64⌝ ∗
       ptsToUninit ptr (r.layout.elemSize * cap) ∗ block ptr (r.layout.elemSize * cap)) := by
  rw [RustSplitVecBufOwn.pos_eq hcap]
  refine pure_sepConj_elim_left fun ⟨_, hreq, hne, _, hok⟩ => ?_
  obtain ⟨hal16, hal, hva, hbnd64⟩ := hok hcap
  refine pure_sepConj_intro_left ⟨hreq, hne, hal16, hal, hva, hbnd64⟩ ?_
  simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero, RustElemsAt_nil, emp_sepConj, BitVec.add_zero]
  exact Entails.rfl

/-- Split a non-empty `RustElemsAt` into head element and shifted tail. -/
theorem rustElemsAt_drop_cons {T : Type} [r : SplitElemRep T]
    (cur : BitVec 64) (x : T) (rest : List T) :
    RustElemsAt r.layout.elemSize r.elemRep cur (x :: rest) =
      (r.elemRep cur x ∗ RustElemsAt r.layout.elemSize r.elemRep
        (cur + BitVec.ofNat 64 r.layout.elemSize) rest) :=
  RustElemsAt_cons r.layout.elemSize r.elemRep cur x rest

/-- Unpack a `SplitElemRep.ofRustBox` element at `p` for inlined `Box<T>` drop loops:
    exposes `ptsToU64 p .full boxPtr ∗ RustBoxAt block elemSize elemRep boxPtr x maxReq`. -/
theorem splitElemRep_box_unpack {T : Type} {block : BitVec 64 → Nat → SepProp}
    {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp} {maxReq : Nat}
    (p : BitVec 64) (x : T) :
    (SplitElemRep.ofRustBox block elemSize elemRep maxReq).elemRep p x ⊢
      ∃ₛ boxPtr : BitVec 64,
        ptsToU64 p .full boxPtr ∗ RustBoxAt block elemSize elemRep boxPtr x maxReq := by
  unfold SplitElemRep.elemRep SplitElemRep.ofRustBox; dsimp only []
  refine sepExists_elim fun boxPtr => pure_sepConj_elim_left fun _ => ?_
  refine Entails.trans ?_ (sepExists_intro _ boxPtr)
  unfold ptsToU64; exact Entails.rfl

/-- Unpack a `SplitElemRep.ofRustSplitVec` element at `p` into its 3 u64 header fields `[cap, ptr, len]`
    and inner `RustSplitVecBufOwn` for inlined `Vec<Vec<T>>` drop loops. -/
theorem splitElemRep_vec_unpack {T : Type} [r : SplitElemRep T]
    {block : BitVec 64 → Nat → SepProp} {maxReq : Nat} (p : BitVec 64) (xs : List T) :
    (SplitElemRep.ofRustSplitVec (T := T) block maxReq).elemRep p xs ⊢
      ∃ₛ (vcap : Nat) (vptr : BitVec 64),
        ptsToU64 p .full (BitVec.ofNat 64 vcap) ∗
        ptsToU64 (p + 8#64) .full vptr ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 xs.length) ∗
        RustSplitVecBufOwn (T := T) block vcap vptr xs maxReq := by
  unfold SplitElemRep.elemRep SplitElemRep.ofRustSplitVec; dsimp only []
  refine sepExists_elim fun w => pure_sepConj_elim_left fun _ => ?_
  refine Entails.trans ?_ (sepExists_intro _ w.1)
  refine Entails.trans ?_ (sepExists_intro _ w.2)
  have h1 : ptsTo p .full
      (Arm64.leBytes64 (BitVec.ofNat 64 w.1) ++ Arm64.leBytes64 w.2 ++
        Arm64.leBytes64 (BitVec.ofNat 64 xs.length)) =
      (ptsToU64 p .full (BitVec.ofNat 64 w.1) ∗ ptsToU64 (p + 8#64) .full w.2 ∗
       ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 xs.length)) := by
    rw [List.append_assoc, ptsTo_append (by simp), ptsTo_append (by simp)]
    simp only [AtomSep.Pure.leBytes64_length]
    have h16 : (p + 8#64) + 8#64 = p + 16#64 := by bv_omega
    rw [h16]; unfold ptsToU64; rfl
  rw [h1]; sep_perm

/-- Unpack a `SplitElemRep.ofRustString` element at `p` into its 3 u64 header fields `[cap, ptr, len]`
    and inner `RustVecU8BufOwn`. -/
theorem splitElemRep_string_unpack {block : BitVec 64 → Nat → SepProp} {maxReq : Nat}
    (p : BitVec 64) (bs : List (BitVec 8)) :
    (SplitElemRep.ofRustString block maxReq).elemRep p bs ⊢
      ∃ₛ (scap : Nat) (sptr : BitVec 64),
        ptsToU64 p .full (BitVec.ofNat 64 scap) ∗
        ptsToU64 (p + 8#64) .full sptr ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        RustVecU8BufOwn block scap sptr bs maxReq := by
  unfold SplitElemRep.elemRep SplitElemRep.ofRustString; dsimp only []
  refine sepExists_elim fun w => pure_sepConj_elim_left fun _ => ?_
  refine Entails.trans ?_ (sepExists_intro _ w.1)
  refine Entails.trans ?_ (sepExists_intro _ w.2)
  have h1 : ptsTo p .full
      (Arm64.leBytes64 (BitVec.ofNat 64 w.1) ++ Arm64.leBytes64 w.2 ++
        Arm64.leBytes64 (BitVec.ofNat 64 bs.length)) =
      (ptsToU64 p .full (BitVec.ofNat 64 w.1) ∗ ptsToU64 (p + 8#64) .full w.2 ∗
       ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length)) := by
    rw [List.append_assoc, ptsTo_append (by simp), ptsTo_append (by simp)]
    simp only [AtomSep.Pure.leBytes64_length]
    have h16 : (p + 8#64) + 8#64 = p + 16#64 := by bv_omega
    rw [h16]; unfold ptsToU64; rfl
  rw [h1]; sep_perm

/-- Unpack `RustSplitVecAtPtr` into its 3 u64 header fields `[cap, ptr, len]` and `RustSplitVecBufOwn`. -/
theorem rustSplitVecAtPtr_unpack {T : Type} [r : SplitElemRep T]
    {block : BitVec 64 → Nat → SepProp} {vecPtr ptr : BitVec 64} {cap : Nat} {xs : List T} {maxReq : Nat} :
    RustSplitVecAtPtr (T := T) block vecPtr cap ptr xs maxReq ⊢
      (⌜vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
        xs.length ≤ cap ∧ r.layout.elemSize * cap ≤ maxReq ∧ ptr ≠ 0#64 ∧ ptr.toNat < 2 ^ 63 ∧
        (0 < cap → ptr.toNat % 16 = 0 ∧ ptr.toNat % r.layout.elemAlign = 0 ∧
          ptr.toNat + r.layout.elemSize * cap ≤ USER_VA_LIMIT ∧
          ptr.toNat + r.layout.elemSize * cap ≤ 2 ^ 64)⌝ ∗
       ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
       ptsToU64 (vecPtr + 8#64) .full ptr ∗
       ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 xs.length) ∗
       RustElemsAt r.layout.elemSize r.elemRep ptr xs ∗
       (if 0 < cap then ptsToUninit (ptr + BitVec.ofNat 64 (r.layout.elemSize * xs.length))
          (r.layout.elemSize * (cap - xs.length)) ∗ block ptr (r.layout.elemSize * cap) else emp)) := by
  unfold RustSplitVecAtPtr
  refine pure_sepConj_elim_left fun ⟨h1, h2, h3⟩ => ?_
  by_cases hcap : cap = 0
  · subst hcap
    rw [RustSplitVecBufOwn.zero_eq]
    refine Entails.trans (Q := (⌜xs.length ≤ 0 ∧ 0 ≤ maxReq ∧ ptr ≠ 0#64 ∧ ptr.toNat < 2 ^ 63 ∧
      (0 < 0 → ptr.toNat % 16 = 0 ∧ ptr.toNat % r.layout.elemAlign = 0 ∧ ptr.toNat + 0 ≤ USER_VA_LIMIT ∧
        ptr.toNat + 0 ≤ 2 ^ 64)⌝ ∗ ⌜xs = []⌝) ∗
      (ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full ptr ∗
       ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 xs.length))) (by sep_perm) ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hl, hm, hp, h63, hok⟩ => ?_
    refine pure_sepConj_elim_left fun hxs => ?_; subst hxs
    refine pure_sepConj_intro_left ⟨h1, h2, h3, hl, by simp, hp, h63, fun h => absurd h (Nat.lt_irrefl 0)⟩ ?_
    simp only [RustElemsAt_nil, Nat.lt_irrefl, ↓reduceIte, sepConj_emp]; exact Entails.rfl
  · have hpos : 0 < cap := by omega
    rw [RustSplitVecBufOwn.pos_eq hpos]
    refine Entails.trans (Q := (⌜xs.length ≤ cap ∧ r.layout.elemSize * cap ≤ maxReq ∧ ptr ≠ 0#64 ∧
      ptr.toNat < 2 ^ 63 ∧ (0 < cap → ptr.toNat % 16 = 0 ∧ ptr.toNat % r.layout.elemAlign = 0 ∧
        ptr.toNat + r.layout.elemSize * cap ≤ USER_VA_LIMIT ∧ ptr.toNat + r.layout.elemSize * cap ≤ 2 ^ 64)⌝ ∗
      RustElemsAt r.layout.elemSize r.elemRep ptr xs ∗
      ptsToUninit (ptr + BitVec.ofNat 64 (r.layout.elemSize * xs.length)) (r.layout.elemSize * (cap - xs.length)) ∗
      block ptr (r.layout.elemSize * cap)) ∗
      (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full ptr ∗
       ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 xs.length))) (by sep_perm) ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hl, hm, hp, h63, hok⟩ => ?_
    refine pure_sepConj_intro_left ⟨h1, h2, h3, hl, hm, hp, h63, hok⟩ ?_
    simp only [hpos, ↓reduceIte]; sep_perm

/-- Reclaim a `RustVecU8BufOwn` (e.g. `String` / `Vec<u8>`) into uninitialized buffer bytes + block when `cap > 0`. -/
theorem rustVecU8BufOwn_to_uninit {block : BitVec 64 → Nat → SepProp} {cap : Nat} {ptr : BitVec 64}
    {bs : List (BitVec 8)} {maxReq : Nat} :
    RustVecU8BufOwn block cap ptr bs maxReq ⊢
      |==> (⌜bs.length ≤ cap ∧ cap ≤ maxReq ∧ ptr ≠ 0#64 ∧ ptr.toNat < 2 ^ 63 ∧
        (0 < cap → ptr.toNat % 16 = 0 ∧ ptr.toNat + cap ≤ USER_VA_LIMIT ∧ ptr.toNat + cap ≤ 2 ^ 64)⌝ ∗
        (if 0 < cap then ptsToUninit ptr cap ∗ block ptr cap else emp)) := by
  by_cases hcap : cap = 0
  · subst hcap; unfold RustVecU8BufOwn
    refine pure_sepConj_elim_left fun ⟨hl, hm, hp, h63, _⟩ => ?_
    simp only [Nat.lt_irrefl, ↓reduceIte]
    rw [← sepConj_emp (⌜bs = []⌝)]
    refine pure_sepConj_elim_left fun _ => ?_
    have h0 : (emp : SepProp) ⊢ (⌜bs.length ≤ 0 ∧ 0 ≤ maxReq ∧ ptr ≠ 0#64 ∧ ptr.toNat < 2 ^ 63 ∧
        (False → ptr.toNat % 16 = 0 ∧ ptr.toNat + 0 ≤ USER_VA_LIMIT ∧ ptr.toNat + 0 ≤ 2 ^ 64)⌝ ∗ emp) :=
      pure_sepConj_intro_left ⟨hl, by simp, hp, h63, fun h => False.elim h⟩ Entails.rfl
    exact Entails.trans h0 (bupd_intro _)
  · have hpos : 0 < cap := by omega
    unfold RustVecU8BufOwn
    refine pure_sepConj_elim_left fun ⟨hl, hm, hp, h63, hok⟩ => ?_
    simp only [hpos, ↓reduceIte, Nat.one_mul] at hl hm hok ⊢
    obtain ⟨h16, hva, h64⟩ := hok trivial
    refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full ptr bs)) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    refine pure_sepConj_intro_left ⟨hl, by omega, hp, h63, fun _ => ⟨h16, hva, h64⟩⟩ ?_
    refine Entails.trans (Q := (ptsToUninit ptr bs.length ∗
      ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ∗ block ptr cap) (by sep_perm) ?_
    have hbnd : bs.length + (cap - bs.length) ≤ 2 ^ 64 := by omega
    have hEq : ptsToUninit ptr cap = (ptsToUninit ptr bs.length ∗
        ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length)) := by
      have hAdd := ptsToUninit_add (addr := ptr) hbnd
      rwa [Nat.add_sub_cancel' (by omega)] at hAdd
    rw [hEq]; exact Entails.rfl

/-- Reclaim a `RustBoxAt block 8 (ptsToU64 · .full ·)` into `ptsToUninit boxPtr 8 ∗ block boxPtr 8`. -/
theorem rustBoxAt_u64_to_uninit {block : BitVec 64 → Nat → SepProp} {boxPtr : BitVec 64}
    {x : UInt64} {maxReq : Nat} :
    RustBoxAt block 8 (fun p v => ptsToU64 p .full v.toBitVec) boxPtr x maxReq ⊢
      |==> (ptsToUninit boxPtr 8 ∗ block boxPtr 8) := by
  unfold RustBoxAt
  refine pure_sepConj_elim_left fun _ => ?_
  refine Entails.trans (sepConj_mono_left _ (AtomSep.ptsToU64_to_uninit boxPtr x.toBitVec)) (bupd_frame_r _ _)

/-- Reclaim a `Copy` `RustSplitVecBufOwn` into uninitialized buffer bytes + block when `cap > 0`. -/
theorem rustSplitVecBufOwn_copy_to_uninit {T : Type} [r : SplitElemRep T]
    {block : BitVec 64 → Nat → SepProp} {cap : Nat} {ptr : BitVec 64} {xs : List T} {maxReq : Nat}
    (hcopy : ∀ x w, r.heapOwn x w = emp) :
    RustSplitVecBufOwn (T := T) block cap ptr xs maxReq ⊢
      |==> (⌜r.layout.elemSize * cap ≤ maxReq ∧ ptr ≠ 0#64 ∧ ptr.toNat < 2 ^ 63 ∧
        (0 < cap → ptr.toNat % 16 = 0 ∧ ptr.toNat % r.layout.elemAlign = 0 ∧
          ptr.toNat + r.layout.elemSize * cap ≤ USER_VA_LIMIT ∧
          ptr.toNat + r.layout.elemSize * cap ≤ 2 ^ 64)⌝ ∗
        (if 0 < cap then ptsToUninit ptr (r.layout.elemSize * cap) ∗ block ptr (r.layout.elemSize * cap) else emp)) := by
  by_cases hcap : cap = 0
  · subst hcap; rw [RustSplitVecBufOwn.zero_eq]
    refine pure_sepConj_elim_left fun ⟨_, _, hp, h63, _⟩ => ?_
    rw [← sepConj_emp (⌜xs = []⌝)]; refine pure_sepConj_elim_left fun _ => ?_
    simp only [Nat.lt_irrefl, ↓reduceIte]
    exact Entails.trans (pure_sepConj_intro_left ⟨by simp, hp, h63, fun h => False.elim h⟩ Entails.rfl) (bupd_intro _)
  · have hpos : 0 < cap := by omega
    refine Entails.trans (rustSplitVecBufOwn_reclaim_copy hpos hcopy) (bupd_mono ?_)
    refine pure_sepConj_elim_left fun ⟨hp, h16, hal, hreq, hva, h64⟩ => ?_
    simp only [hpos, ↓reduceIte]
    exact pure_sepConj_intro_left
      ⟨hreq, hp, AtomSep.ABI.Rust.user_va_lt_two_pow_63 hva, fun _ => ⟨h16, hal, hva, h64⟩⟩ Entails.rfl

/-- Reclaim three contiguous u64 slots `[+0, +8, +16]` into `ptsToUninit p 24`. -/
theorem ptsToU64_3_to_uninit24 (p a b c : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b ∗ ptsToU64 (p + 16#64) .full c) ⊢
      |==> ptsToUninit p 24 := by
  refine Entails.trans (sepConj_mono (AtomSep.ptsToU64_to_uninit p a)
    (sepConj_mono (AtomSep.ptsToU64_to_uninit (p + 8#64) b) (AtomSep.ptsToU64_to_uninit (p + 16#64) c))) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
  have h1 : ptsToUninit p 24 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 16) := by
    simpa using ptsToUninit_add (addr := p) (m := 8) (n := 16) (by decide)
  have h2 : ptsToUninit (p + 8#64) 16 = (ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) := by
    simpa [show (p + 8#64) + 8#64 = p + 16#64 by bv_omega] using
      ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 8) (by decide)
  rw [h1, h2]; exact Entails.rfl

/-- Join `[0..24)` uninit, `[24..48)` uninit, and `[48..56)` u64 into `ptsToUninit p 56`. -/
theorem ptsToUninit24_24_u64_to_uninit56 (p t : BitVec 64) :
    (ptsToUninit p 24 ∗ ptsToUninit (p + 24#64) 24 ∗ ptsToU64 (p + 48#64) .full t) ⊢
      |==> ptsToUninit p 56 := by
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (AtomSep.ptsToU64_to_uninit (p + 48#64) t))) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
  have h1 : ptsToUninit p 56 = (ptsToUninit p 24 ∗ ptsToUninit (p + 24#64) 32) := by
    simpa using ptsToUninit_add (addr := p) (m := 24) (n := 32) (by decide)
  have h2 : ptsToUninit (p + 24#64) 32 = (ptsToUninit (p + 24#64) 24 ∗ ptsToUninit (p + 48#64) 8) := by
    simpa [show (p + 24#64) + 24#64 = p + 48#64 by bv_omega] using
      ptsToUninit_add (addr := p + 24#64) (m := 24) (n := 8) (by decide)
  rw [h1, h2]; exact Entails.rfl

/-! ## 2. Parametric `Arm64EnvCtx.withCallFam` Builders for Stateful Drop Loops -/

/-- Index type for parametric `___rust_dealloc(ptr, size, align)` calls inside drop loops. -/
structure DeallocFamIdx (B : Type) where
  b : B
  ptr : BitVec 64
  size : Nat
  align : Nat
  hpos : 0 < size
  hal : IsPow2Align align
  hle : align ≤ size

/-- Register a parametric `___rust_dealloc` family onto `env` for loop-varying deallocations. -/
@[expose] def withRustDeallocFam {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : AlignedRawVecPoolOps B onExit pl) (env : Arm64EnvCtx) (sym : SymId) (ccId : CallConvId)
    (nRets : Nat := 0) : Arm64EnvCtx :=
  env.withCallFam (α := DeallocFamIdx B) sym ccId fun idx =>
    mkV4GprSpec ccId 3 nRets
      (fun xs => match xs with
        | [p, sz, al] =>
            ⌜p = idx.ptr ∧ sz = BitVec.ofNat 64 idx.size ∧ al = BitVec.ofNat 64 idx.align ∧
              0 < idx.size ∧ IsPow2Align idx.align ∧ idx.align ≤ idx.size⌝ ∗
            ptsToUninit idx.ptr idx.size ∗ ops.Block idx.ptr idx.size ∗ ops.Heap idx.b
        | _ => ⌜False⌝)
      (fun _ _ => ops.Heap (ops.afterDealloc idx.b idx.size))

theorem arm64ExtSound_withRustDeallocFam {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {sym : SymId} {ccId : CallConvId}
    (ops : AlignedRawVecPoolOps B onExit pl) (hCtx : ctx ⊢ ops.Ctx) (nRets : Nat := 0)
    (hPrev : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (hAddr : ext.symAddr sym = pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc")
    (hCc : ext.callConvs.lookup ccId = some (aapcs64CallConv 3 nRets 0 0 false))
    (hStack : ops.deallocStackNeed ≤ stackOf sym) (hR : nRets ≤ 8 := by omega) :
    Arm64ExtSound onExit ctx (withRustDeallocFam ops ext sym ccId nRets) stackOf .sysv := by
  unfold withRustDeallocFam
  refine arm64ExtSound_withCallFam_abiCallOk_gpr
    (abiSpec := fun idx : DeallocFamIdx B =>
      rustDeallocAlignedPoolSpec ops.Heap ops.Block ops.deallocStackNeed ops.afterDealloc
        idx.b idx.ptr idx.size idx.align)
    hPrev hCc (fun _ => hStack)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun idx => by
      rw [hAddr]
      exact AbiCallOk.mono_ctx hCtx (ops.rust_dealloc_ok idx.b idx.ptr idx.size idx.align idx.hpos idx.hal idx.hle))
    (by omega) hR

/-- Register a parametric per-element `drop_in_place<T>(p)` family from `DropElemStep.dropFn`
    (varying `(b, p, x)` across every loop iteration!). -/
@[expose] def withDropElemFam {B T : Type} [r : SplitElemRep T] {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : AlignedRawVecPoolOps B onExit pl) (afterElemDrop : B → T → B)
    (env : Arm64EnvCtx) (sym : SymId) (ccId : CallConvId) (nRets : Nat := 0) : Arm64EnvCtx :=
  env.withCallFam (α := B × BitVec 64 × T) sym ccId fun ⟨b, p, x⟩ =>
    mkV4GprSpec ccId 1 nRets
      (fun xs => match xs with
        | [a0] => ⌜a0 = p⌝ ∗ r.elemRep p x ∗ ops.Heap b
        | _ => ⌜False⌝)
      (fun _ _ => ptsToUninit p r.layout.elemSize ∗ ops.Heap (afterElemDrop b x))

theorem arm64ExtSound_withDropElemFam {B T : Type} [r : SplitElemRep T]
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {sym : SymId} {ccId : CallConvId}
    (ops : AlignedRawVecPoolOps B onExit pl) (afterElemDrop : B → T → B) (dropStackNeed : Nat)
    (nRets : Nat := 0)
    (hPrev : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (hCc : ext.callConvs.lookup ccId = some (aapcs64CallConv 1 nRets 0 0 false))
    (hStack : dropStackNeed ≤ stackOf sym)
    (hDrop : ∀ (b : B) (p : BitVec 64) (x : T),
      AbiCallOk onExit (ext.symAddr sym) ctx
        { stackNeed := dropStackNeed
          pre := fun rb => ⌜rb.x0 = p⌝ ∗ r.elemRep p x ∗ ops.Heap b
          post := fun _ _ => ptsToUninit p r.layout.elemSize ∗ ops.Heap (afterElemDrop b x) } .sysv)
    (hR : nRets ≤ 8 := by omega) :
    Arm64ExtSound onExit ctx (withDropElemFam ops afterElemDrop ext sym ccId nRets) stackOf .sysv := by
  unfold withDropElemFam
  refine arm64ExtSound_withCallFam_abiCallOk_gpr
    (abiSpec := fun ⟨b, p, x⟩ =>
      { stackNeed := dropStackNeed
        pre := fun rb => ⌜rb.x0 = p⌝ ∗ r.elemRep p x ∗ ops.Heap b
        post := fun _ _ => ptsToUninit p r.layout.elemSize ∗ ops.Heap (afterElemDrop b x) })
    hPrev hCc (fun _ => hStack)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun ⟨b, p, x⟩ => hDrop b p x) (by omega) hR

/-- Register a parametric `RawVecInner::deallocate(self, align, size)` family onto `env`
    (used by `-Os` outlined `drop_glue<Vec<T>>` for BOTH element loops and outer tail-calls!). -/
@[expose] def withRawVecDeallocInnerFam {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : AlignedRawVecPoolOps B onExit pl) (env : Arm64EnvCtx) (sym : SymId) (ccId : CallConvId)
    (nRets : Nat := 0) : Arm64EnvCtx :=
  env.withCallFam (α := RawVecLayout × BitVec 64 × BitVec 64 × Nat × B) sym ccId fun ⟨L, selfPtr, ptr, cap, b⟩ =>
    mkV4GprSpec ccId 3 nRets
      (fun xs => match xs with
        | [x0, x1, x2] =>
            ⌜x0 = selfPtr ∧ x1 = BitVec.ofNat 64 L.elemAlign ∧ x2 = BitVec.ofNat 64 L.elemSize ∧
              L.ValidPow2 ∧ L.elemSize * cap ≤ 2 ^ 62⌝ ∗
            ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (selfPtr + 8#64) .full ptr ∗
            (if 0 < cap then ptsToUninit ptr (L.elemSize * cap) ∗ ops.Block ptr (L.elemSize * cap) else emp) ∗
            ops.Heap b
        | _ => ⌜False⌝)
      (fun _ _ =>
        ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (selfPtr + 8#64) .full ptr ∗
        ops.Heap (if cap = 0 then b else ops.afterDealloc b (L.elemSize * cap)))

theorem arm64ExtSound_withRawVecDeallocInnerFam {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {sym : SymId} {ccId : CallConvId}
    (ops : AlignedRawVecPoolOps B onExit pl) (frameStack : Nat) (nRets : Nat := 0)
    (hPrev : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (hCc : ext.callConvs.lookup ccId = some (aapcs64CallConv 3 nRets 0 0 false))
    (hStack : frameStack + ops.deallocStackNeed ≤ stackOf sym)
    (hDealloc : ∀ (L : RawVecLayout) (selfPtr ptr : BitVec 64) (cap : Nat) (b : B),
      AbiCallOk onExit (ext.symAddr sym) ctx
        (rawVecDeallocateInnerSpec ops L selfPtr ptr cap b frameStack) .sysv)
    (hR : nRets ≤ 8 := by omega) :
    Arm64ExtSound onExit ctx (withRawVecDeallocInnerFam ops ext sym ccId nRets) stackOf .sysv := by
  unfold withRawVecDeallocInnerFam
  refine arm64ExtSound_withCallFam_abiCallOk_gpr
    (abiSpec := fun ⟨L, selfPtr, ptr, cap, b⟩ =>
      rawVecDeallocateInnerSpec ops L selfPtr ptr cap b frameStack)
    hPrev hCc (fun _ => hStack)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun ⟨L, selfPtr, ptr, cap, b⟩ => hDealloc L selfPtr ptr cap b) (by omega) hR

/-- Register a parametric `RawVec<T>::drop(self)` family onto `env` (1-arg `x0 = self`). -/
@[expose] def withRawVecDropOnlyFam {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : AlignedRawVecPoolOps B onExit pl) (L : RawVecLayout)
    (env : Arm64EnvCtx) (sym : SymId) (ccId : CallConvId) (nRets : Nat := 0) : Arm64EnvCtx :=
  env.withCallFam (α := BitVec 64 × BitVec 64 × Nat × B) sym ccId fun ⟨selfPtr, ptr, cap, b⟩ =>
    mkV4GprSpec ccId 1 nRets
      (fun xs => match xs with
        | [x0] =>
            ⌜x0 = selfPtr ∧ L.ValidPow2 ∧ L.elemSize * cap ≤ 2 ^ 62⌝ ∗
            ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (selfPtr + 8#64) .full ptr ∗
            (if 0 < cap then ptsToUninit ptr (L.elemSize * cap) ∗ ops.Block ptr (L.elemSize * cap) else emp) ∗
            ops.Heap b
        | _ => ⌜False⌝)
      (fun _ _ =>
        ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (selfPtr + 8#64) .full ptr ∗
        ops.Heap (if cap = 0 then b else ops.afterDealloc b (L.elemSize * cap)))

theorem arm64ExtSound_withRawVecDropOnlyFam {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {sym : SymId} {ccId : CallConvId}
    (ops : AlignedRawVecPoolOps B onExit pl) (L : RawVecLayout) (frameStack : Nat) (nRets : Nat := 0)
    (hPrev : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (hCc : ext.callConvs.lookup ccId = some (aapcs64CallConv 1 nRets 0 0 false))
    (hStack : frameStack + ops.deallocStackNeed ≤ stackOf sym)
    (hDrop : ∀ (selfPtr ptr : BitVec 64) (cap : Nat) (b : B),
      AbiCallOk onExit (ext.symAddr sym) ctx
        (rawVecDropOnlySpec ops L selfPtr ptr cap b frameStack) .sysv)
    (hR : nRets ≤ 8 := by omega) :
    Arm64ExtSound onExit ctx (withRawVecDropOnlyFam ops L ext sym ccId nRets) stackOf .sysv := by
  unfold withRawVecDropOnlyFam
  refine arm64ExtSound_withCallFam_abiCallOk_gpr
    (abiSpec := fun ⟨selfPtr, ptr, cap, b⟩ =>
      rawVecDropOnlySpec ops L selfPtr ptr cap b frameStack)
    hPrev hCc (fun _ => hStack)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun ⟨selfPtr, ptr, cap, b⟩ => hDrop selfPtr ptr cap b) (by omega) hR

/-- Register a no-op drop hook (`Vec<Copy>::drop` when emitted as `ret`, with `nArgs ∈ {0, 1}`). -/
@[expose] def withNoopDropCall (env : Arm64EnvCtx) (sym : SymId) (ccId : CallConvId)
    (nArgs : Nat := 1) (nRets : Nat := 0) : Arm64EnvCtx :=
  env.withCall sym ccId (mkV4GprSpec ccId nArgs nRets (fun _ => emp) (fun _ _ => emp))

theorem arm64ExtSound_withNoopDropCall {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {sym : SymId} {ccId : CallConvId}
    (sn : Nat) (nArgs : Nat := 1) (nRets : Nat := 0) (hPrev : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (hCc : ext.callConvs.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false))
    (hStack : sn ≤ stackOf sym)
    (hNoop : AbiCallOk onExit (ext.symAddr sym) ctx (noopDropAbiSpec sn) .sysv)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    Arm64ExtSound onExit ctx (withNoopDropCall ext sym ccId nArgs nRets) stackOf .sysv :=
  arm64ExtSound_withCall hPrev hCc
    (callConvToCallSig?_aapcs64C nArgs nRets (stackOf sym) .sysv hA hR)
    (FnSpecAt.ofAbiCallOk hStack (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hNoop)

/-- One-shot single-function `AbiCallOk` wrapper over a parametric `withCallFam` `Arm64EnvCtx`. -/
theorem abiCallOk_of_dropFn_fam {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {abPred : (AllocaId → BitVec 64) → Prop}
    (sym : SymId) (ccId : CallConvId) (nArgs nRets : Nat) (fn : V4Fn) {abiSpec : AbiSpec}
    (preFn : List (BitVec 64) → SepProp) (postFn : List (BitVec 64) → List (BitVec 64) → SepProp)
    (hExt : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (hCc : ext.callConvs.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false))
    (hStack : stackOf sym ≤ abiSpec.stackNeed)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ preFn (aapcs64GprVals nArgs rb))
    (hPost : ∀ rb rb' : MachineRegs, postFn (aapcs64GprVals nArgs rb) (aapcs64GprVals nRets rb') ⊢ abiSpec.post rb rb')
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) .sysv = some sig →
        envCtx.calls s cId sp → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit (ext.symAddr sym) ctx envCtx
        (aapcs64CallConv nArgs nRets 0 0 false) (stackOf sym) .sysv abPred fn)
    (hWp : ∀ xs : List (BitVec 64), xs.length = nArgs → (ctx ∗ preFn xs) ⊢
      wpProgCall arm64V4Arch .erased (MidProg.add MidProg.empty sym { fn, cc := ccId, abPred }) ext
        { tlsBase := 0#64 } (fun o _ => onExit o) sym ccId (xs.map (Val.int .w64))
        (fun rets => matchGprList nRets rets (postFn xs)))
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    AbiCallOk onExit (ext.symAddr sym) ctx abiSpec .sysv :=
  abiCallOk_of_wpProgCall_gpr
    (Arm64ProgLinked.add (arm64ProgLinked_empty hExt) hCc hLower)
    hCc hStack preFn postFn hPre hPost hWp hA hR

/-! ## 3. Reusable Drop-Loop Lemmas & Uniform V5 Drop Tactics -/

theorem bv64_drop_sub1 {n : Nat} (h1 : 1 ≤ n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
    Nat.mod_eq_of_lt (show n - 1 < 2 ^ 64 by omega)]
  omega

theorem bv64_drop_step (ptr : BitVec 64) (sz k : Nat) :
    (ptr + BitVec.ofNat 64 (sz * k)) + BitVec.ofNat 64 sz = ptr + BitVec.ofNat 64 (sz * (k + 1)) := by
  rw [Nat.mul_add, Nat.mul_one, ← bv64_ofNat_add_ofNat]; bv_omega

theorem ptsToUninit_join_elem {ptr : BitVec 64} {sz k : Nat} (hbnd : sz * (k + 1) ≤ 2 ^ 64) :
    (ptsToUninit ptr (sz * k) ∗ ptsToUninit (ptr + BitVec.ofNat 64 (sz * k)) sz) ⊢
      ptsToUninit ptr (sz * (k + 1)) := by
  have hmul : sz * (k + 1) = sz * k + sz := by rw [Nat.mul_add, Nat.mul_one]
  rw [hmul, ptsToUninit_add (by omega)]; exact Entails.rfl

theorem drop_cap_le_62 {sz cap : Nat} {ptr : BitVec 64}
    (hok : 0 < cap → ptr.toNat + sz * cap ≤ USER_VA_LIMIT) : sz * cap ≤ 2 ^ 62 := by
  by_cases hc : cap = 0
  · subst hc; omega
  · exact Nat.le_trans (by omega) (Nat.le_trans (hok (by omega)) (by decide))

theorem dropElemStep_afterList_const {B T : Type} (b : B) (xs : List T) :
    DropElemStep.afterList (fun b _ => b) b xs = b := by
  induction xs with | nil => rfl | cons _ _ ih => exact ih

/-- Discharge `hStackLe` for `lowerSoundWith` on drop-glue atoms using `stackOf`. -/
syntax "drop_auto_stack_le" ident : tactic
/-- Discharge `hLowerCalls` for `lowerSoundWith` on drop-glue atoms using `hEnvCalls`. -/
syntax "drop_auto_lower_calls" ident "," ident : tactic
/-- Uniform ProofLib V5 tactic for non-looping `RawVec<T>::drop` and `Copy` `drop_glue<Vec<T>>`. -/
syntax "rust_vec_drop_auto" : tactic
/-- Uniform ProofLib V5 drop-loop tactic over `wpBlockTerm_loop_gen`. -/
syntax "rust_vec_drop_loop_auto" : tactic

macro_rules
  | `(tactic| drop_auto_stack_le $hints:ident) =>
    `(tactic| (
      intro d hd; simp only [$hints:ident, List.mem_cons, List.not_mem_nil, or_false] at hd
      repeat' (rcases hd with hEq | hd)
      all_goals (
        try subst hEq; try subst hd
        dsimp only []
        simp +zetaDelta only [Nat.max_def]
        first | omega | (split <;> (first | omega | (split <;> omega))))))
  | `(tactic| drop_auto_lower_calls $hEnvCalls:ident, $hints:ident) =>
    `(tactic| (
      intro d c sig sp hd hCc hSig hCall
      simp only [$hints:ident, List.mem_cons, List.not_mem_nil, or_false] at hd
      repeat' (rcases hd with hEq | hd)
      all_goals (
        try subst hEq; try subst hd
        dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, LinkPlacement.isUndefWeakTarget] at hCc hSig hCall ⊢
        refine ⟨rfl, ?_⟩
        rw [show (BitVec.ofInt 64 0) = 0#64 from rfl, BitVec.add_zero]
        refine $hEnvCalls:ident _ _ c sig sp hCc ?_ hCall
        exact hSig)))
  | `(tactic| rust_vec_drop_auto) =>
    `(tactic| (prog_inline; intro _ _; vec_auto_drive))
  | `(tactic| rust_vec_drop_loop_auto) =>
    `(tactic| (prog_steps_block; try vec_auto_branch; try vec_auto_drive))

end VerifiedLibraries.RustStd.VecAuto

end
