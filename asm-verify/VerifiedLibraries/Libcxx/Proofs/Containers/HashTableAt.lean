/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.Sep.Array
public import VerifiedLibraries.Libcxx.Proofs.Pure.HashTable
public import VerifiedLibraries.Libcxx.Proofs.Pure.HashTableOps
public import VerifiedLibraries.Libcxx.Proofs.Containers.ElemRep

import ProofLib.Arm64.Sep.Tactics

set_option autoImplicit false

/-!
# Parametric LLVM `libc++` `<__hash_table>` Separation-Logic Representations (`VerifiedLibraries.Libcxx.Proofs.Containers.HashTableAt`)

Higher-order, allocator- and element-parametric separation-logic representations for LLVM `libc++`
ABI v1 (`_LIBCPP_ABI_VERSION = 1`, 64-bit little-endian) `std::__1::__hash_table`:
1. Layout constants (`HASH_TABLE_OBJ_SIZE`, `HASH_NODE_HDR_SIZE`, `HASH_NODE_SV_PREFIX_SIZE`).
2. Parametric chain, bucket-list, raw, and existential hash-table predicates (`CxxHashNodeHdrAt`,
   `CxxHashNodeAt`, `CxxHashPrefixAt`, `CxxHashChainAt`, `CxxBucketListAt`, `CxxHashTableRawAt`,
   `CxxHashTableAt`) with `CxxFocus` ramified-frame lookup/update lemmas.
3. High-level container specializations (`CxxUnorderedSetAt`, `CxxUnorderedMapAt`,
   `CxxUnorderedMultiMapAt`) and `CxxHashContract` / `CxxEqContract` integration.
4. Rehash & lookup chain views: key-agnostic header-only chains (`HashPrefixHdrOwn`,
   `HashChainHdrOwn`, permutation-invariant `CxxHashPayloadsAt`) for `__do_rehash<true>`, and
   `std::string_view`-keyed chains (`HashNodeRo`, `HashNodeRoFields`, `HashPrefixSvOwn`,
   `HashChainSvOwn`, `HashSegRo`, `HashChainRo`, `hashChainFindRo`) for `__do_rehash<false>`
   and `find`.
-/

public section

namespace VerifiedLibraries.Libcxx

open AtomSep
open Arm64.Process
open VerifiedLibraries.Libcxx.Pure

/-! ## Private List & Separation Helpers -/

private theorem list_decomp_at {T : Type} (xs : List T) {i : Nat} (hi : i < xs.length) :
    xs = xs.take i ++ [xs[i]'hi] ++ xs.drop (i + 1) := by
  have h1 := (List.take_append_drop i xs).symm
  rw [List.drop_eq_getElem_cons hi] at h1
  exact h1.trans (by simp)

private theorem list_set_decomp_at {T : Type} (xs : List T) {i : Nat}
    (hi : i < xs.length) (x' : T) :
    xs.set i x' = xs.take i ++ [x'] ++ xs.drop (i + 1) := by
  induction xs generalizing i with
  | nil => cases hi
  | cons y ys ih =>
    cases i with
    | zero => simp
    | succ k =>
      simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      exact congrArg (y :: ·) (ih (by simpa using hi))

private theorem list_map_set_eq {α β : Type} (f : α → β) (xs : List α) {i : Nat}
    (hi : i < xs.length) {y : α} (hfy : f y = f (xs[i]'hi)) :
    (xs.set i y).map f = xs.map f := by
  induction xs generalizing i with
  | nil => cases hi
  | cons a rest ih =>
    cases i with
    | zero => simp only [List.set_cons_zero, List.map_cons, List.getElem_cons_zero] at hfy ⊢; rw [hfy]
    | succ k =>
      simp only [List.set_cons_succ, List.map_cons]
      exact congrArg (f a :: ·) (ih (by simpa using hi) (by simpa using hfy))

private theorem hashLastPtr_set_same_ptr {α : Type} (sentinel : BitVec 64)
    (ns : List (CxxHashEntry α)) {i : Nat} (hi : i < ns.length) (v' : α) :
    hashLastPtr sentinel (ns.set i { ns[i]'hi with val := v' }) CxxHashEntry.ptr =
      hashLastPtr sentinel ns CxxHashEntry.ptr := by
  rw [list_set_decomp_at ns hi, hashLastPtr_append, hashLastPtr_append, hashLastPtr_singleton]
  conv => rhs; rw [list_decomp_at ns hi, hashLastPtr_append, hashLastPtr_append, hashLastPtr_singleton]

private theorem hashBucketsWf_set_same_val {α : Type} {bc sentinel : BitVec 64}
    {buckets : List (BitVec 64)} {ns : List (CxxHashEntry α)} {i : Nat}
    (hi : i < ns.length) (v' : α)
    (hwf : HashBucketsWf bc sentinel buckets ns CxxHashEntry.ptr CxxHashEntry.hash) :
    HashBucketsWf bc sentinel buckets (ns.set i { ns[i]'hi with val := v' })
      CxxHashEntry.ptr CxxHashEntry.hash := by
  let ns' := ns.set i { ns[i]'hi with val := v' }
  have hmap : ns'.map (fun e => (e.ptr, e.hash)) = ns.map (fun e => (e.ptr, e.hash)) :=
    list_map_set_eq _ ns hi rfl
  have h1 := hashBucketsWf_map (fun e : CxxHashEntry α => (e.ptr, e.hash))
    (p2 := Prod.fst) (h2 := Prod.snd) (fun _ _ => ⟨rfl, rfl⟩) hwf
  rw [← hmap] at h1
  refine ⟨h1.1, fun b hb => ?_⟩
  rcases h1.2 b hb with ⟨hzero, hnz⟩
  refine ⟨fun hz n hn => hzero hz (n.ptr, n.hash) (List.mem_map_of_mem hn), fun hne => ?_⟩
  rcases hnz hne with ⟨preM, midM, sufM, heq, hmidNe, hmidB, hpsB, hbp⟩
  let pre := ns'.take preM.length
  let mid := (ns'.drop preM.length).take midM.length
  let suf := ns'.drop (preM.length + midM.length)
  have hpreMap : pre.map (fun e => (e.ptr, e.hash)) = preM := by
    dsimp only [pre]; rw [List.map_take, heq, List.append_assoc, List.take_left]
  have hmidMap : mid.map (fun e => (e.ptr, e.hash)) = midM := by
    dsimp only [mid]; rw [List.map_take, List.map_drop, heq, List.append_assoc, List.drop_left, List.take_left]
  have hsufMap : suf.map (fun e => (e.ptr, e.hash)) = sufM := by
    dsimp only [suf]; rw [List.map_drop, heq, ← List.length_append, List.drop_left]
  refine ⟨pre, mid, suf, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [pre, mid, suf]
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  · intro hnil; apply hmidNe; rw [← hmidMap, hnil]; rfl
  · intro n hn; exact hmidB (n.ptr, n.hash) (hmidMap ▸ List.mem_map_of_mem hn)
  · intro n hn
    apply hpsB (n.ptr, n.hash)
    rw [← hpreMap, ← hsufMap, ← List.map_append]; exact List.mem_map_of_mem hn
  · rw [hbp, ← hpreMap, hashLastPtr_map]

private theorem hashConsistentWith_set_same_key {K V : Type} {hashFn : K → BitVec 64}
    {ns : List (CxxHashEntry (K × V))} {i : Nat} (hi : i < ns.length) (v' : V)
    (hcons : HashConsistentWith hashFn (fun e => e.val.1) CxxHashEntry.hash ns) :
    HashConsistentWith hashFn (fun e => e.val.1) CxxHashEntry.hash
      (ns.set i { ns[i]'hi with val := ((ns[i]'hi).val.1, v') }) := by
  intro n hn
  rcases List.getElem_of_mem hn with ⟨j, hj, rfl⟩
  by_cases hji : j = i
  · subst hji
    simpa [List.getElem_set_self] using hcons (ns[j]'hi) (List.getElem_mem hi)
  · have hj' : j < ns.length := by simpa using hj
    simpa [List.getElem_set_ne (Ne.symm hji)] using hcons (ns[j]'hj') (List.getElem_mem hj')

private theorem equalKeysContiguous_set_same_key {K V : Type}
    {ns : List (CxxHashEntry (K × V))} {i : Nat} (hi : i < ns.length) (v' : V)
    (heqc : EqualKeysContiguous (fun e => e.val.1) ns) :
    EqualKeysContiguous (fun e => e.val.1)
      (ns.set i { ns[i]'hi with val := ((ns[i]'hi).val.1, v') }) := by
  have hkey : ∀ (m : Nat) (hm : m < ns.length),
      ((ns.set i { ns[i]'hi with val := ((ns[i]'hi).val.1, v') })[m]'(by simpa using hm)).val.1 =
        (ns[m]'hm).val.1 := by
    intro m hm
    by_cases hmi : m = i
    · subst hmi; simp [List.getElem_set_self]
    · simp [List.getElem_set_ne (Ne.symm hmi)]
  intro a b c ha hb hc hab hbc heq
  have ha' : a < ns.length := by simpa using ha
  have hb' : b < ns.length := by simpa using hb
  have hc' : c < ns.length := by simpa using hc
  dsimp only at heq ⊢
  rw [hkey b hb', hkey a ha']
  rw [hkey a ha', hkey c hc'] at heq
  exact heqc a b c ha' hb' hc' hab hbc heq

private theorem pack_pad4 (addr : BitVec 64) (pad : List (BitVec 8)) (hpad : pad.length = 4) :
    ptsTo addr .full pad ⊢ (∃ₛ p : List (BitVec 8), ⌜p.length = 4⌝ ∗ ptsTo addr .full p) :=
  Entails.trans (pure_sepConj_intro_left hpad Entails.rfl)
    (sepExists_intro (fun p : List (BitVec 8) => ⌜p.length = 4⌝ ∗ ptsTo addr .full p) pad)

/-! ## 1. Layout Constants -/

/-- Byte size of LLVM `libc++` `std::__1::__hash_table` (`+0` bucketsPtr, `+8` bc,
    `+16` firstNode sentinel, `+24` size, `+32` mlf [4B], `+36` pad [4B]). -/
@[expose] def HASH_TABLE_OBJ_SIZE : Nat := 40

/-- Byte size of LLVM `libc++` hash-node header (`+0` next, `+8` hash). -/
@[expose] def HASH_NODE_HDR_SIZE : Nat := 16

/-- Byte size of the `std::string_view`-keyed hash-node prefix
    (`+0` next, `+8` hash, `+16` keyPtr, `+24` keyLen). -/
@[expose] def HASH_NODE_SV_PREFIX_SIZE : Nat := 32

/-! ## 2. Parametric `<__hash_table>` Container Predicates -/

/-- Head pointer of a hash-table node list (`0#64` when empty, otherwise `ptrOf` the first node). -/
@[expose] def hashHeadPtr {α : Type} (ptrOf : α → BitVec 64) : List α → BitVec 64
  | [] => 0#64
  | n :: _ => ptrOf n

@[simp] theorem hashHeadPtr_nil {α : Type} (ptrOf : α → BitVec 64) :
    hashHeadPtr ptrOf ([] : List α) = 0#64 := rfl

@[simp] theorem hashHeadPtr_cons {α : Type} (ptrOf : α → BitVec 64) (n : α) (rest : List α) :
    hashHeadPtr ptrOf (n :: rest) = ptrOf n := rfl

/-- 16-byte LLVM `libc++` hash-node link & cached-hash header (`+0` next, `+8` hash). -/
@[expose] def CxxHashNodeHdrAt (nodePtr nextPtr hash : BitVec 64)
    (dqNext dqHash : Dfrac := .full) : SepProp :=
  ptsToU64 nodePtr dqNext nextPtr ∗ ptsToU64 (nodePtr + 8#64) dqHash hash

/-- Complete ownership of one LLVM `libc++` hash-table node at `nodePtr`: non-null pointer,
    16-byte header (`+0` next, `+8` hash), payload `elemRep (nodePtr + valOff) v`, and allocator
    token `nodeBlock nodePtr`. -/
@[expose] def CxxHashNodeAt {α : Type} (valOff : BitVec 64)
    (elemRep : BitVec 64 → α → SepProp) (nodeBlock : BitVec 64 → SepProp)
    (nodePtr nextPtr hash : BitVec 64) (v : α) : SepProp :=
  ⌜nodePtr ≠ 0#64⌝ ∗ CxxHashNodeHdrAt nodePtr nextPtr hash .full .full ∗
  elemRep (nodePtr + valOff) v ∗ nodeBlock nodePtr

/-- Parametric mutable hash-table chain prefix starting at `prevPtr`: owns `.full` `next` link
    at `prevPtr` and all internal links/hashes/payloads/blocks, leaving
    `[hashLastPtr prevPtr ns CxxHashEntry.ptr]` unowned so it splits cleanly over `++`. -/
@[expose] def CxxHashPrefixAt {α : Type} (valOff : BitVec 64)
    (elemRep : BitVec 64 → α → SepProp) (nodeBlock : BitVec 64 → SepProp)
    (prevPtr : BitVec 64) : List (CxxHashEntry α) → SepProp
  | [] => emp
  | n :: rest =>
    ptsToU64 prevPtr .full n.ptr ∗ ptsToU64 (n.ptr + 8#64) .full n.hash ∗
    elemRep (n.ptr + valOff) n.val ∗ nodeBlock n.ptr ∗ ⌜n.ptr ≠ 0#64⌝ ∗
    CxxHashPrefixAt valOff elemRep nodeBlock n.ptr rest

@[simp] theorem cxxHashPrefixAt_nil {α : Type} (valOff : BitVec 64)
    (elemRep : BitVec 64 → α → SepProp) (nodeBlock : BitVec 64 → SepProp) (prevPtr : BitVec 64) :
    CxxHashPrefixAt valOff elemRep nodeBlock prevPtr ([] : List (CxxHashEntry α)) = emp := rfl

@[simp] theorem cxxHashPrefixAt_cons {α : Type} (valOff : BitVec 64)
    (elemRep : BitVec 64 → α → SepProp) (nodeBlock : BitVec 64 → SepProp)
    (prevPtr : BitVec 64) (n : CxxHashEntry α) (rest : List (CxxHashEntry α)) :
    CxxHashPrefixAt valOff elemRep nodeBlock prevPtr (n :: rest) =
      (ptsToU64 prevPtr .full n.ptr ∗ ptsToU64 (n.ptr + 8#64) .full n.hash ∗
       elemRep (n.ptr + valOff) n.val ∗ nodeBlock n.ptr ∗ ⌜n.ptr ≠ 0#64⌝ ∗
       CxxHashPrefixAt valOff elemRep nodeBlock n.ptr rest) := rfl

theorem cxxHashPrefixAt_append {α : Type} (valOff : BitVec 64)
    (elemRep : BitVec 64 → α → SepProp) (nodeBlock : BitVec 64 → SepProp)
    (prevPtr : BitVec 64) (xs ys : List (CxxHashEntry α)) :
    CxxHashPrefixAt valOff elemRep nodeBlock prevPtr (xs ++ ys) =
      (CxxHashPrefixAt valOff elemRep nodeBlock prevPtr xs ∗
       CxxHashPrefixAt valOff elemRep nodeBlock (hashLastPtr prevPtr xs CxxHashEntry.ptr) ys) := by
  induction xs generalizing prevPtr with
  | nil => simp only [List.nil_append, cxxHashPrefixAt_nil, hashLastPtr_nil, emp_sepConj]
  | cons x rest ih =>
    simp only [List.cons_append, cxxHashPrefixAt_cons, hashLastPtr_cons, ih x.ptr, sepConj_assoc]

theorem cxxHashPrefixAt_snoc {α : Type} (valOff : BitVec 64)
    (elemRep : BitVec 64 → α → SepProp) (nodeBlock : BitVec 64 → SepProp)
    (prevPtr : BitVec 64) (xs : List (CxxHashEntry α)) (y : CxxHashEntry α) :
    CxxHashPrefixAt valOff elemRep nodeBlock prevPtr (xs ++ [y]) =
      (CxxHashPrefixAt valOff elemRep nodeBlock prevPtr xs ∗
       ptsToU64 (hashLastPtr prevPtr xs CxxHashEntry.ptr) .full y.ptr ∗
       ptsToU64 (y.ptr + 8#64) .full y.hash ∗
       elemRep (y.ptr + valOff) y.val ∗ nodeBlock y.ptr ∗ ⌜y.ptr ≠ 0#64⌝) := by
  rw [cxxHashPrefixAt_append]; simp only [cxxHashPrefixAt_cons, cxxHashPrefixAt_nil, sepConj_emp]

/-- Covariance of `CxxHashPrefixAt` in `elemRep` and `nodeBlock`. -/
theorem cxxHashPrefixAt_mono {α : Type} {valOff : BitVec 64}
    {elemRep₁ elemRep₂ : BitVec 64 → α → SepProp}
    {nodeBlock₁ nodeBlock₂ : BitVec 64 → SepProp}
    (helem : ∀ p v, elemRep₁ p v ⊢ elemRep₂ p v) (hblk : ∀ p, nodeBlock₁ p ⊢ nodeBlock₂ p)
    (prevPtr : BitVec 64) (ns : List (CxxHashEntry α)) :
    CxxHashPrefixAt valOff elemRep₁ nodeBlock₁ prevPtr ns ⊢
      CxxHashPrefixAt valOff elemRep₂ nodeBlock₂ prevPtr ns := by
  induction ns generalizing prevPtr with
  | nil => exact Entails.rfl
  | cons n rest ih =>
    simp only [cxxHashPrefixAt_cons]
    exact sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono (helem _ _) (sepConj_mono (hblk _) (sepConj_mono_right _ (ih n.ptr)))))

/-- Ramified-frame focus on entry `i < ns.length` inside `CxxHashPrefixAt`, allowing in-place
    payload reads/updates while preserving `ptr` and `hash`. -/
theorem cxxHashPrefixAt_lookup_acc {α : Type} (valOff : BitVec 64)
    (elemRep : BitVec 64 → α → SepProp) (nodeBlock : BitVec 64 → SepProp)
    (prevPtr : BitVec 64) (ns : List (CxxHashEntry α)) (i : Nat) (hi : i < ns.length) :
    CxxHashPrefixAt valOff elemRep nodeBlock prevPtr ns ⊢
      CxxFocus elemRep (CxxHashPrefixAt valOff elemRep nodeBlock prevPtr)
        (fun v' => ns.set i { ns[i]'hi with val := v' })
        ((ns[i]'hi).ptr + valOff) (ns[i]'hi).val := by
  let e := ns[i]'hi
  let R : SepProp :=
    CxxHashPrefixAt valOff elemRep nodeBlock prevPtr (ns.take i) ∗
    ptsToU64 (hashLastPtr prevPtr (ns.take i) CxxHashEntry.ptr) .full e.ptr ∗
    ptsToU64 (e.ptr + 8#64) .full e.hash ∗ nodeBlock e.ptr ∗ ⌜e.ptr ≠ 0#64⌝ ∗
    CxxHashPrefixAt valOff elemRep nodeBlock e.ptr (ns.drop (i + 1))
  refine CxxFocus.intro (R := R) ?_ ?_
  · conv => lhs; rw [list_decomp_at ns hi]
    rw [cxxHashPrefixAt_append, cxxHashPrefixAt_snoc, hashLastPtr_append, hashLastPtr_singleton]
    dsimp only [R, e]; sep_perm
  · intro v'
    rw [list_set_decomp_at ns hi, cxxHashPrefixAt_append, cxxHashPrefixAt_snoc,
      hashLastPtr_append, hashLastPtr_singleton]
    dsimp only [R, e]; sep_perm

/-- Complete null-terminated parametric hash-table chain starting at `sentinel` (`thisPtr + 16`). -/
@[expose] def CxxHashChainAt {α : Type} (valOff : BitVec 64)
    (elemRep : BitVec 64 → α → SepProp) (nodeBlock : BitVec 64 → SepProp)
    (sentinel : BitVec 64) (ns : List (CxxHashEntry α)) : SepProp :=
  CxxHashPrefixAt valOff elemRep nodeBlock sentinel ns ∗
  ptsToU64 (hashLastPtr sentinel ns CxxHashEntry.ptr) .full 0#64

@[simp] theorem cxxHashChainAt_nil {α : Type} (valOff : BitVec 64)
    (elemRep : BitVec 64 → α → SepProp) (nodeBlock : BitVec 64 → SepProp) (sentinel : BitVec 64) :
    CxxHashChainAt valOff elemRep nodeBlock sentinel ([] : List (CxxHashEntry α)) =
      ptsToU64 sentinel .full 0#64 := by
  simp only [CxxHashChainAt, cxxHashPrefixAt_nil, hashLastPtr_nil, emp_sepConj]

theorem cxxHashChainAt_cons {α : Type} (valOff : BitVec 64)
    (elemRep : BitVec 64 → α → SepProp) (nodeBlock : BitVec 64 → SepProp)
    (sentinel : BitVec 64) (n : CxxHashEntry α) (rest : List (CxxHashEntry α)) :
    CxxHashChainAt valOff elemRep nodeBlock sentinel (n :: rest) =
      (ptsToU64 sentinel .full n.ptr ∗ ptsToU64 (n.ptr + 8#64) .full n.hash ∗
       elemRep (n.ptr + valOff) n.val ∗ nodeBlock n.ptr ∗ ⌜n.ptr ≠ 0#64⌝ ∗
       CxxHashChainAt valOff elemRep nodeBlock n.ptr rest) := by
  simp only [CxxHashChainAt, cxxHashPrefixAt_cons, hashLastPtr_cons, sepConj_assoc]

theorem cxxHashChainAt_append {α : Type} (valOff : BitVec 64)
    (elemRep : BitVec 64 → α → SepProp) (nodeBlock : BitVec 64 → SepProp)
    (sentinel : BitVec 64) (xs ys : List (CxxHashEntry α)) :
    CxxHashChainAt valOff elemRep nodeBlock sentinel (xs ++ ys) =
      (CxxHashPrefixAt valOff elemRep nodeBlock sentinel xs ∗
       CxxHashChainAt valOff elemRep nodeBlock (hashLastPtr sentinel xs CxxHashEntry.ptr) ys) := by
  simp only [CxxHashChainAt, cxxHashPrefixAt_append, hashLastPtr_append, sepConj_assoc]

/-- Ramified-frame focus on entry `i < ns.length` inside `CxxHashChainAt`. -/
theorem cxxHashChainAt_lookup_acc {α : Type} (valOff : BitVec 64)
    (elemRep : BitVec 64 → α → SepProp) (nodeBlock : BitVec 64 → SepProp)
    (sentinel : BitVec 64) (ns : List (CxxHashEntry α)) (i : Nat) (hi : i < ns.length) :
    CxxHashChainAt valOff elemRep nodeBlock sentinel ns ⊢
      CxxFocus elemRep (CxxHashChainAt valOff elemRep nodeBlock sentinel)
        (fun v' => ns.set i { ns[i]'hi with val := v' })
        ((ns[i]'hi).ptr + valOff) (ns[i]'hi).val := by
  unfold CxxHashChainAt
  let tailLink : SepProp := ptsToU64 (hashLastPtr sentinel ns CxxHashEntry.ptr) .full 0#64
  refine Entails.trans (sepConj_mono_left tailLink
    (cxxHashPrefixAt_lookup_acc valOff elemRep nodeBlock sentinel ns i hi)) ?_
  refine Entails.trans (CxxFocus.reframe _ _ _ _ _ tailLink) ?_
  unfold CxxFocus
  refine sepConj_mono_right _ (sepForall_mono fun v' => sepImp_mono Entails.rfl ?_)
  dsimp only [tailLink]; rw [hashLastPtr_set_same_ptr sentinel ns hi v']; exact Entails.rfl

/-- Ownership of a `<__hash_table>` bucket pointer array: empty (`bc = 0`, `bucketsPtr = 0`)
    or owning `PtsToU64Array bucketsPtr .full buckets` and `bucketBlock bucketsPtr (bc * 8)`. -/
@[expose] def CxxBucketListAt (bucketBlock : BitVec 64 → Nat → SepProp)
    (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64)) : SepProp :=
  ⌜buckets.length = bc.toNat ∧ bc.toNat < 2 ^ 61 ∧ (bc = 0#64 ↔ bucketsPtr = 0#64)⌝ ∗
  (if bc = 0#64 then emp
   else PtsToU64Array bucketsPtr .full buckets ∗ bucketBlock bucketsPtr (bc.toNat * 8))

theorem cxxBucketListAt_empty (bucketBlock : BitVec 64 → Nat → SepProp) :
    emp ⊢ CxxBucketListAt bucketBlock 0#64 0#64 [] := by
  simp only [CxxBucketListAt, List.length_nil, BitVec.toNat_zero, ↓reduceIte, sepConj_emp]
  exact pure_intro (by simp)

/-- Unbundled 40-byte LLVM `libc++` `std::__1::__hash_table` representation exposing
    `(bucketsPtr, bc, buckets)` explicitly for rehash and lookup transitions. -/
@[expose] def CxxHashTableRawAt {α : Type} (valOff : BitVec 64)
    (elemRep : BitVec 64 → α → SepProp) (nodeBlock : BitVec 64 → SepProp)
    (bucketBlock : BitVec 64 → Nat → SepProp)
    (thisPtr bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (nodes : List (CxxHashEntry α)) (mlf : BitVec 32) : SepProp :=
  ⌜thisPtr ≠ 0#64 ∧ thisPtr.toNat % 8 = 0 ∧ thisPtr.toNat + HASH_TABLE_OBJ_SIZE ≤ 2 ^ 64 ∧
    nodes.length < 2 ^ 64 ∧
    HashBucketsWf bc (thisPtr + 16#64) buckets nodes CxxHashEntry.ptr CxxHashEntry.hash⌝ ∗
  ptsToU64 thisPtr .full bucketsPtr ∗
  ptsToU64 (thisPtr + 8#64) .full bc ∗
  ptsToU64 (thisPtr + 24#64) .full (BitVec.ofNat 64 nodes.length) ∗
  ptsToU32 (thisPtr + 32#64) .full mlf ∗
  (∃ₛ pad : List (BitVec 8), ⌜pad.length = 4⌝ ∗ ptsTo (thisPtr + 36#64) .full pad) ∗
  CxxBucketListAt bucketBlock bucketsPtr bc buckets ∗
  CxxHashChainAt valOff elemRep nodeBlock (thisPtr + 16#64) nodes

/-- Existential 40-byte LLVM `libc++` `std::__1::__hash_table` representation hiding the bucket
    array `(bucketsPtr, bc, buckets)`. -/
@[expose] def CxxHashTableAt {α : Type} (valOff : BitVec 64)
    (elemRep : BitVec 64 → α → SepProp) (nodeBlock : BitVec 64 → SepProp)
    (bucketBlock : BitVec 64 → Nat → SepProp)
    (thisPtr : BitVec 64) (nodes : List (CxxHashEntry α)) (mlf : BitVec 32) : SepProp :=
  ∃ₛ (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64)),
    CxxHashTableRawAt valOff elemRep nodeBlock bucketBlock thisPtr bucketsPtr bc buckets nodes mlf

theorem cxxHashTableAt_of_raw {α : Type} (valOff : BitVec 64)
    (elemRep : BitVec 64 → α → SepProp) (nodeBlock : BitVec 64 → SepProp)
    (bucketBlock : BitVec 64 → Nat → SepProp)
    (thisPtr bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (nodes : List (CxxHashEntry α)) (mlf : BitVec 32) :
    CxxHashTableRawAt valOff elemRep nodeBlock bucketBlock thisPtr bucketsPtr bc buckets nodes mlf ⊢
      CxxHashTableAt valOff elemRep nodeBlock bucketBlock thisPtr nodes mlf :=
  Entails.trans
    (sepExists_intro (fun bs => CxxHashTableRawAt valOff elemRep nodeBlock bucketBlock
      thisPtr bucketsPtr bc bs nodes mlf) buckets)
    (Entails.trans
      (sepExists_intro (fun b => ∃ₛ bs, CxxHashTableRawAt valOff elemRep nodeBlock bucketBlock
        thisPtr bucketsPtr b bs nodes mlf) bc)
      (sepExists_intro (fun bp => ∃ₛ b bs, CxxHashTableRawAt valOff elemRep nodeBlock bucketBlock
        thisPtr bp b bs nodes mlf) bucketsPtr))

theorem cxxHashTableAt_to_raw {α : Type} (valOff : BitVec 64)
    (elemRep : BitVec 64 → α → SepProp) (nodeBlock : BitVec 64 → SepProp)
    (bucketBlock : BitVec 64 → Nat → SepProp)
    (thisPtr : BitVec 64) (nodes : List (CxxHashEntry α)) (mlf : BitVec 32) :
    CxxHashTableAt valOff elemRep nodeBlock bucketBlock thisPtr nodes mlf ⊢
      ∃ₛ (bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64)),
        CxxHashTableRawAt valOff elemRep nodeBlock bucketBlock thisPtr bucketsPtr bc buckets nodes mlf :=
  Entails.rfl

/-- Default-constructed empty `<__hash_table>` (`buckets = nullptr`, `bc = 0`, `firstNode = nullptr`,
    `size = 0`, load factor `mlf`). -/
theorem cxxHashTableAt_empty {α : Type} (valOff : BitVec 64)
    (elemRep : BitVec 64 → α → SepProp) (nodeBlock : BitVec 64 → SepProp)
    (bucketBlock : BitVec 64 → Nat → SepProp)
    {thisPtr : BitVec 64} {mlf : BitVec 32} {pad : List (BitVec 8)}
    (hne : thisPtr ≠ 0#64) (hal : thisPtr.toNat % 8 = 0)
    (hbnd : thisPtr.toNat + HASH_TABLE_OBJ_SIZE ≤ 2 ^ 64) (hpad : pad.length = 4) :
    (ptsToU64 thisPtr .full 0#64 ∗ ptsToU64 (thisPtr + 8#64) .full 0#64 ∗
     ptsToU64 (thisPtr + 16#64) .full 0#64 ∗ ptsToU64 (thisPtr + 24#64) .full 0#64 ∗
     ptsToU32 (thisPtr + 32#64) .full mlf ∗ ptsTo (thisPtr + 36#64) .full pad) ⊢
      CxxHashTableAt valOff elemRep nodeBlock bucketBlock thisPtr [] mlf := by
  refine Entails.trans ?_ (cxxHashTableAt_of_raw valOff elemRep nodeBlock bucketBlock
    thisPtr 0#64 0#64 [] [] mlf)
  unfold CxxHashTableRawAt
  refine pure_sepConj_intro_left
    ⟨hne, hal, hbnd, by simp, hashBucketsWf_zero (thisPtr + 16#64) _ _⟩ ?_
  rw [cxxHashChainAt_nil]
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToU64 thisPtr .full 0#64 ∗ ptsToU64 (thisPtr + 8#64) .full 0#64 ∗
        ptsToU64 (thisPtr + 24#64) .full (BitVec.ofNat 64 ([] : List (CxxHashEntry α)).length) ∗
        ptsToU32 (thisPtr + 32#64) .full mlf ∗ ptsTo (thisPtr + 36#64) .full pad ∗
        emp ∗ ptsToU64 (thisPtr + 16#64) .full 0#64) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono (pack_pad4 _ pad hpad) (sepConj_mono_left _ (cxxBucketListAt_empty bucketBlock))))))

/-- Ramified-frame focus on entry `i < nodes.length` inside `CxxHashTableRawAt`. -/
theorem cxxHashTableRawAt_lookup_acc {α : Type} (valOff : BitVec 64)
    (elemRep : BitVec 64 → α → SepProp) (nodeBlock : BitVec 64 → SepProp)
    (bucketBlock : BitVec 64 → Nat → SepProp)
    (thisPtr bucketsPtr bc : BitVec 64) (buckets : List (BitVec 64))
    (nodes : List (CxxHashEntry α)) (mlf : BitVec 32) (i : Nat) (hi : i < nodes.length) :
    CxxHashTableRawAt valOff elemRep nodeBlock bucketBlock thisPtr bucketsPtr bc buckets nodes mlf ⊢
      CxxFocus elemRep
        (fun ns' => CxxHashTableRawAt valOff elemRep nodeBlock bucketBlock
          thisPtr bucketsPtr bc buckets ns' mlf)
        (fun v' => nodes.set i { nodes[i]'hi with val := v' })
        ((nodes[i]'hi).ptr + valOff) (nodes[i]'hi).val := by
  unfold CxxHashTableRawAt
  refine pure_sepConj_elim_left fun ⟨hne, hal, hbnd, hlen, hwf⟩ => ?_
  let H : SepProp :=
    ptsToU64 thisPtr .full bucketsPtr ∗ ptsToU64 (thisPtr + 8#64) .full bc ∗
    ptsToU64 (thisPtr + 24#64) .full (BitVec.ofNat 64 nodes.length) ∗
    ptsToU32 (thisPtr + 32#64) .full mlf ∗
    (∃ₛ pad : List (BitVec 8), ⌜pad.length = 4⌝ ∗ ptsTo (thisPtr + 36#64) .full pad) ∗
    CxxBucketListAt bucketBlock bucketsPtr bc buckets
  refine Entails.trans
    (by dsimp only [H]; sep_perm :
      _ ⊢ CxxHashChainAt valOff elemRep nodeBlock (thisPtr + 16#64) nodes ∗ H) ?_
  refine Entails.trans (sepConj_mono_left H
    (cxxHashChainAt_lookup_acc valOff elemRep nodeBlock (thisPtr + 16#64) nodes i hi)) ?_
  refine Entails.trans (CxxFocus.reframe _ _ _ _ _ H) ?_
  unfold CxxFocus
  refine sepConj_mono_right _ (sepForall_mono fun v' => sepImp_mono Entails.rfl ?_)
  have hlen' : (nodes.set i { nodes[i]'hi with val := v' }).length = nodes.length := List.length_set
  refine pure_sepConj_intro_left
    ⟨hne, hal, hbnd, by rw [hlen']; exact hlen, hashBucketsWf_set_same_val hi v' hwf⟩ ?_
  rw [hlen']; dsimp only [H]; sep_perm

/-- Ramified-frame focus on entry `i < nodes.length` inside `CxxHashTableAt`. -/
theorem cxxHashTableAt_lookup_acc {α : Type} (valOff : BitVec 64)
    (elemRep : BitVec 64 → α → SepProp) (nodeBlock : BitVec 64 → SepProp)
    (bucketBlock : BitVec 64 → Nat → SepProp)
    (thisPtr : BitVec 64) (nodes : List (CxxHashEntry α)) (mlf : BitVec 32)
    (i : Nat) (hi : i < nodes.length) :
    CxxHashTableAt valOff elemRep nodeBlock bucketBlock thisPtr nodes mlf ⊢
      CxxFocus elemRep
        (fun ns' => CxxHashTableAt valOff elemRep nodeBlock bucketBlock thisPtr ns' mlf)
        (fun v' => nodes.set i { nodes[i]'hi with val := v' })
        ((nodes[i]'hi).ptr + valOff) (nodes[i]'hi).val := by
  unfold CxxHashTableAt
  refine sepExists_elim fun bucketsPtr => sepExists_elim fun bc => sepExists_elim fun buckets => ?_
  refine Entails.trans (cxxHashTableRawAt_lookup_acc valOff elemRep nodeBlock bucketBlock
    thisPtr bucketsPtr bc buckets nodes mlf i hi) ?_
  exact CxxFocus.mono_container fun ns' =>
    cxxHashTableAt_of_raw valOff elemRep nodeBlock bucketBlock thisPtr bucketsPtr bc buckets ns' mlf

/-! ## 3. High-Level Unordered Containers & Hash/Eq Callback Contracts -/

/-- Bundled `CxxHashContract` + `CxxEqContract` over `K` whose boolean equality reflects `=`. -/
structure CxxHashKeyContracts {K : Type}
    (onExit : ProcessOutcome → Prop) (ctx : SepProp) (hashAddr eqAddr : BitVec 64)
    (keyRep : BitVec 64 → K → SepProp) (hashFn : K → BitVec 64) (eqFn : K → K → Bool)
    (hashStack eqStack : Nat := 0) : Prop where
  hashOk : CxxHashContract onExit ctx hashAddr keyRep hashFn hashStack
  eqOk : CxxEqContract onExit ctx eqAddr keyRep eqFn eqStack
  eq_spec : ∀ k1 k2, eqFn k1 k2 = true ↔ k1 = k2

theorem CxxHashKeyContracts.hash_eq_of_eq {K : Type}
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} {hashAddr eqAddr : BitVec 64}
    {keyRep : BitVec 64 → K → SepProp} {hashFn : K → BitVec 64} {eqFn : K → K → Bool}
    {hashStack eqStack : Nat}
    (hc : CxxHashKeyContracts onExit ctx hashAddr eqAddr keyRep hashFn eqFn hashStack eqStack)
    {k1 k2 : K} (heq : eqFn k1 k2 = true) : hashFn k1 = hashFn k2 :=
  congrArg hashFn ((hc.eq_spec k1 k2).mp heq)

theorem CxxHashKeyContracts.hashConsistentWith_cons {α K : Type}
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} {hashAddr eqAddr : BitVec 64}
    {keyRep : BitVec 64 → K → SepProp} {hashFn : K → BitVec 64} {eqFn : K → K → Bool}
    {hashStack eqStack : Nat}
    (_hc : CxxHashKeyContracts onExit ctx hashAddr eqAddr keyRep hashFn eqFn hashStack eqStack)
    {keyOf : α → K} {hashOf : α → BitVec 64} {n : α} {ns : List α}
    (hn : hashOf n = hashFn (keyOf n)) (hns : HashConsistentWith hashFn keyOf hashOf ns) :
    HashConsistentWith hashFn keyOf hashOf (n :: ns) := fun m hm =>
  (List.mem_cons.mp hm).elim (fun h => h ▸ hn) (hns m)

/-- LLVM `libc++` `std::unordered_set<K>` at `thisPtr` (`valOff = 16`, consistent hashes,
    unique keys). -/
@[expose] def CxxUnorderedSetAt {K : Type} (hashFn : K → BitVec 64)
    (keyRep : BitVec 64 → K → SepProp) (nodeBlock : BitVec 64 → SepProp)
    (bucketBlock : BitVec 64 → Nat → SepProp) (thisPtr : BitVec 64)
    (nodes : List (CxxHashEntry K)) (mlf : BitVec 32) : SepProp :=
  ⌜HashConsistentWith hashFn CxxHashEntry.val CxxHashEntry.hash nodes ∧
    (nodes.map CxxHashEntry.val).Nodup⌝ ∗
  CxxHashTableAt 16#64 keyRep nodeBlock bucketBlock thisPtr nodes mlf

/-- LLVM `libc++` `std::unordered_map<K, V>` at `thisPtr` (`valOff = 16`, consistent hashes,
    unique keys). -/
@[expose] def CxxUnorderedMapAt {K V : Type} (hashFn : K → BitVec 64)
    (kvRep : BitVec 64 → (K × V) → SepProp) (nodeBlock : BitVec 64 → SepProp)
    (bucketBlock : BitVec 64 → Nat → SepProp) (thisPtr : BitVec 64)
    (nodes : List (CxxHashEntry (K × V))) (mlf : BitVec 32) : SepProp :=
  ⌜HashConsistentWith hashFn (fun e => e.val.1) CxxHashEntry.hash nodes ∧
    (nodes.map (fun e => e.val.1)).Nodup⌝ ∗
  CxxHashTableAt 16#64 kvRep nodeBlock bucketBlock thisPtr nodes mlf

/-- LLVM `libc++` `std::unordered_multimap<K, V>` at `thisPtr` (`valOff = 16`, consistent hashes,
    equal keys contiguous in the bucket chain). -/
@[expose] def CxxUnorderedMultiMapAt {K V : Type} (hashFn : K → BitVec 64)
    (kvRep : BitVec 64 → (K × V) → SepProp) (nodeBlock : BitVec 64 → SepProp)
    (bucketBlock : BitVec 64 → Nat → SepProp) (thisPtr : BitVec 64)
    (nodes : List (CxxHashEntry (K × V))) (mlf : BitVec 32) : SepProp :=
  ⌜HashConsistentWith hashFn (fun e => e.val.1) CxxHashEntry.hash nodes ∧
    EqualKeysContiguous (fun e => e.val.1) nodes⌝ ∗
  CxxHashTableAt 16#64 kvRep nodeBlock bucketBlock thisPtr nodes mlf

/-- Ramified-frame value focus on entry `i < nodes.length` of `CxxUnorderedMapAt`, preserving key
    uniqueness and hash consistency across in-place `map[k] = v'` updates. -/
theorem cxxUnorderedMapAt_lookup_acc {K V : Type} (hashFn : K → BitVec 64)
    (kvRep : BitVec 64 → (K × V) → SepProp) (nodeBlock : BitVec 64 → SepProp)
    (bucketBlock : BitVec 64 → Nat → SepProp) (thisPtr : BitVec 64)
    (nodes : List (CxxHashEntry (K × V))) (mlf : BitVec 32) (i : Nat) (hi : i < nodes.length) :
    CxxUnorderedMapAt hashFn kvRep nodeBlock bucketBlock thisPtr nodes mlf ⊢
      CxxFocus (fun p v' => kvRep p ((nodes[i]'hi).val.1, v'))
        (fun ns' => CxxUnorderedMapAt hashFn kvRep nodeBlock bucketBlock thisPtr ns' mlf)
        (fun v' => nodes.set i { nodes[i]'hi with val := ((nodes[i]'hi).val.1, v') })
        ((nodes[i]'hi).ptr + 16#64) (nodes[i]'hi).val.2 := by
  unfold CxxUnorderedMapAt
  refine pure_sepConj_elim_left fun ⟨hcons, hnodup⟩ => ?_
  let W : SepProp := ∀ₛ kv', kvRep ((nodes[i]'hi).ptr + 16#64) kv' -∗
    CxxHashTableAt 16#64 kvRep nodeBlock bucketBlock thisPtr
      (nodes.set i { nodes[i]'hi with val := kv' }) mlf
  refine CxxFocus.intro (R := W)
    (cxxHashTableAt_lookup_acc 16#64 kvRep nodeBlock bucketBlock thisPtr nodes mlf i hi) fun v' => ?_
  have hkeys : (nodes.set i { nodes[i]'hi with val := ((nodes[i]'hi).val.1, v') }).map
      (fun e => e.val.1) = nodes.map (fun e => e.val.1) := list_map_set_eq _ nodes hi rfl
  refine pure_sepConj_intro_left ⟨hashConsistentWith_set_same_key hi v' hcons, hkeys ▸ hnodup⟩ ?_
  exact Entails.trans (by sep_perm)
    (CxxFocus.close kvRep (fun ns' => CxxHashTableAt 16#64 kvRep nodeBlock bucketBlock thisPtr ns' mlf)
      (fun kv' => nodes.set i { nodes[i]'hi with val := kv' })
      ((nodes[i]'hi).ptr + 16#64) ((nodes[i]'hi).val.1, v'))

/-- Ramified-frame value focus on entry `i < nodes.length` of `CxxUnorderedMultiMapAt`, preserving
    hash consistency and `EqualKeysContiguous` across in-place value updates. -/
theorem cxxUnorderedMultiMapAt_lookup_acc {K V : Type} (hashFn : K → BitVec 64)
    (kvRep : BitVec 64 → (K × V) → SepProp) (nodeBlock : BitVec 64 → SepProp)
    (bucketBlock : BitVec 64 → Nat → SepProp) (thisPtr : BitVec 64)
    (nodes : List (CxxHashEntry (K × V))) (mlf : BitVec 32) (i : Nat) (hi : i < nodes.length) :
    CxxUnorderedMultiMapAt hashFn kvRep nodeBlock bucketBlock thisPtr nodes mlf ⊢
      CxxFocus (fun p v' => kvRep p ((nodes[i]'hi).val.1, v'))
        (fun ns' => CxxUnorderedMultiMapAt hashFn kvRep nodeBlock bucketBlock thisPtr ns' mlf)
        (fun v' => nodes.set i { nodes[i]'hi with val := ((nodes[i]'hi).val.1, v') })
        ((nodes[i]'hi).ptr + 16#64) (nodes[i]'hi).val.2 := by
  unfold CxxUnorderedMultiMapAt
  refine pure_sepConj_elim_left fun ⟨hcons, heqc⟩ => ?_
  let W : SepProp := ∀ₛ kv', kvRep ((nodes[i]'hi).ptr + 16#64) kv' -∗
    CxxHashTableAt 16#64 kvRep nodeBlock bucketBlock thisPtr
      (nodes.set i { nodes[i]'hi with val := kv' }) mlf
  refine CxxFocus.intro (R := W)
    (cxxHashTableAt_lookup_acc 16#64 kvRep nodeBlock bucketBlock thisPtr nodes mlf i hi) fun v' => ?_
  refine pure_sepConj_intro_left
    ⟨hashConsistentWith_set_same_key hi v' hcons, equalKeysContiguous_set_same_key hi v' heqc⟩ ?_
  exact Entails.trans (by sep_perm)
    (CxxFocus.close kvRep (fun ns' => CxxHashTableAt 16#64 kvRep nodeBlock bucketBlock thisPtr ns' mlf)
      (fun kv' => nodes.set i { nodes[i]'hi with val := kv' })
      ((nodes[i]'hi).ptr + 16#64) ((nodes[i]'hi).val.1, v'))

/-! ## 4. Key-Agnostic Header-Only Chain (`__do_rehash<true>`) -/

/-- Project a `CxxHashEntry` to its key-agnostic `HashNodeMeta` (`ptr`, `hash`). -/
@[expose] def CxxHashEntry.toMeta {α : Type} (e : CxxHashEntry α) : HashNodeMeta :=
  ⟨e.ptr, e.hash⟩

/-- Key-agnostic header-only chain prefix for `__do_rehash<true>` (which only touches `+0 next`
    and `+8 hash`). -/
@[expose] def HashPrefixHdrOwn (dqHash : Dfrac) (prevPtr : BitVec 64) :
    List HashNodeMeta → SepProp
  | [] => emp
  | n :: rest =>
    ptsToU64 prevPtr .full n.ptr ∗ ptsToU64 (n.ptr + 8#64) dqHash n.hash ∗
    ⌜n.ptr ≠ 0#64⌝ ∗ HashPrefixHdrOwn dqHash n.ptr rest

/-- Complete null-terminated key-agnostic header-only chain for `__do_rehash<true>`. -/
@[expose] def HashChainHdrOwn (dqHash : Dfrac) (sentinel : BitVec 64)
    (ns : List HashNodeMeta) : SepProp :=
  HashPrefixHdrOwn dqHash sentinel ns ∗
  ptsToU64 (hashLastPtr sentinel ns HashNodeMeta.ptr) .full 0#64

@[simp] theorem hashPrefixHdrOwn_nil (dqHash : Dfrac) (prevPtr : BitVec 64) :
    HashPrefixHdrOwn dqHash prevPtr [] = emp := rfl

@[simp] theorem hashPrefixHdrOwn_cons (dqHash : Dfrac) (prevPtr : BitVec 64)
    (n : HashNodeMeta) (rest : List HashNodeMeta) :
    HashPrefixHdrOwn dqHash prevPtr (n :: rest) =
      (ptsToU64 prevPtr .full n.ptr ∗ ptsToU64 (n.ptr + 8#64) dqHash n.hash ∗
       ⌜n.ptr ≠ 0#64⌝ ∗ HashPrefixHdrOwn dqHash n.ptr rest) := rfl

theorem hashPrefixHdrOwn_append (dqHash : Dfrac) (prevPtr : BitVec 64)
    (xs ys : List HashNodeMeta) :
    HashPrefixHdrOwn dqHash prevPtr (xs ++ ys) =
      (HashPrefixHdrOwn dqHash prevPtr xs ∗
       HashPrefixHdrOwn dqHash (hashLastPtr prevPtr xs HashNodeMeta.ptr) ys) := by
  induction xs generalizing prevPtr with
  | nil => simp only [List.nil_append, hashPrefixHdrOwn_nil, hashLastPtr_nil, emp_sepConj]
  | cons x rest ih =>
    simp only [List.cons_append, hashPrefixHdrOwn_cons, hashLastPtr_cons, ih x.ptr, sepConj_assoc]

theorem hashPrefixHdrOwn_split (dqHash : Dfrac) (prevPtr : BitVec 64)
    (xs ys : List HashNodeMeta) :
    HashPrefixHdrOwn dqHash prevPtr (xs ++ ys) ⊢
      HashPrefixHdrOwn dqHash prevPtr xs ∗
      HashPrefixHdrOwn dqHash (hashLastPtr prevPtr xs HashNodeMeta.ptr) ys :=
  Entails.of_eq (hashPrefixHdrOwn_append dqHash prevPtr xs ys)

@[simp] theorem hashChainHdrOwn_nil (dqHash : Dfrac) (sentinel : BitVec 64) :
    HashChainHdrOwn dqHash sentinel [] = ptsToU64 sentinel .full 0#64 := by
  simp only [HashChainHdrOwn, hashPrefixHdrOwn_nil, hashLastPtr_nil, emp_sepConj]

theorem hashChainHdrOwn_cons (dqHash : Dfrac) (sentinel : BitVec 64)
    (n : HashNodeMeta) (rest : List HashNodeMeta) :
    HashChainHdrOwn dqHash sentinel (n :: rest) =
      (ptsToU64 sentinel .full n.ptr ∗ ptsToU64 (n.ptr + 8#64) dqHash n.hash ∗
       ⌜n.ptr ≠ 0#64⌝ ∗ HashChainHdrOwn dqHash n.ptr rest) := by
  simp only [HashChainHdrOwn, hashPrefixHdrOwn_cons, hashLastPtr_cons, sepConj_assoc]

theorem hashChainHdrOwn_append (dqHash : Dfrac) (sentinel : BitVec 64)
    (xs ys : List HashNodeMeta) :
    HashChainHdrOwn dqHash sentinel (xs ++ ys) =
      (HashPrefixHdrOwn dqHash sentinel xs ∗
       HashChainHdrOwn dqHash (hashLastPtr sentinel xs HashNodeMeta.ptr) ys) := by
  simp only [HashChainHdrOwn, hashPrefixHdrOwn_append, hashLastPtr_append, sepConj_assoc]

/-- Framed node payloads and allocator blocks (independent of link order). -/
@[expose] def CxxHashPayloadsAt {α : Type} (valOff : BitVec 64)
    (elemRep : BitVec 64 → α → SepProp) (nodeBlock : BitVec 64 → SepProp) :
    List (CxxHashEntry α) → SepProp
  | [] => emp
  | n :: rest =>
    elemRep (n.ptr + valOff) n.val ∗ nodeBlock n.ptr ∗
    CxxHashPayloadsAt valOff elemRep nodeBlock rest

@[simp] theorem cxxHashPayloadsAt_nil {α : Type} (valOff : BitVec 64)
    (elemRep : BitVec 64 → α → SepProp) (nodeBlock : BitVec 64 → SepProp) :
    CxxHashPayloadsAt valOff elemRep nodeBlock ([] : List (CxxHashEntry α)) = emp := rfl

@[simp] theorem cxxHashPayloadsAt_cons {α : Type} (valOff : BitVec 64)
    (elemRep : BitVec 64 → α → SepProp) (nodeBlock : BitVec 64 → SepProp)
    (n : CxxHashEntry α) (rest : List (CxxHashEntry α)) :
    CxxHashPayloadsAt valOff elemRep nodeBlock (n :: rest) =
      (elemRep (n.ptr + valOff) n.val ∗ nodeBlock n.ptr ∗
       CxxHashPayloadsAt valOff elemRep nodeBlock rest) := rfl

/-- `CxxHashPayloadsAt` is invariant under arbitrary list permutations (`List.Perm`). -/
theorem cxxHashPayloadsAt_perm {α : Type} (valOff : BitVec 64)
    (elemRep : BitVec 64 → α → SepProp) (nodeBlock : BitVec 64 → SepProp)
    {xs ys : List (CxxHashEntry α)} (hp : xs.Perm ys) :
    CxxHashPayloadsAt valOff elemRep nodeBlock xs =
      CxxHashPayloadsAt valOff elemRep nodeBlock ys := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp only [cxxHashPayloadsAt_cons, ih]
  | swap _ _ _ => simp only [cxxHashPayloadsAt_cons]; apply Entails.antisymm <;> sep_perm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem cxxHashPrefixAt_eq_hdr_sep_payloads {α : Type} (valOff : BitVec 64)
    (elemRep : BitVec 64 → α → SepProp) (nodeBlock : BitVec 64 → SepProp)
    (prevPtr : BitVec 64) (ns : List (CxxHashEntry α)) :
    CxxHashPrefixAt valOff elemRep nodeBlock prevPtr ns =
      (HashPrefixHdrOwn .full prevPtr (ns.map CxxHashEntry.toMeta) ∗
       CxxHashPayloadsAt valOff elemRep nodeBlock ns) := by
  induction ns generalizing prevPtr with
  | nil => simp only [List.map_nil, cxxHashPrefixAt_nil, hashPrefixHdrOwn_nil,
      cxxHashPayloadsAt_nil, emp_sepConj]
  | cons n rest ih =>
    simp only [List.map_cons, cxxHashPrefixAt_cons, hashPrefixHdrOwn_cons,
      cxxHashPayloadsAt_cons, CxxHashEntry.toMeta, ih n.ptr]
    apply Entails.antisymm <;> sep_perm

theorem cxxHashChainAt_eq_hdr_sep_payloads {α : Type} (valOff : BitVec 64)
    (elemRep : BitVec 64 → α → SepProp) (nodeBlock : BitVec 64 → SepProp)
    (sentinel : BitVec 64) (ns : List (CxxHashEntry α)) :
    CxxHashChainAt valOff elemRep nodeBlock sentinel ns =
      (HashChainHdrOwn .full sentinel (ns.map CxxHashEntry.toMeta) ∗
       CxxHashPayloadsAt valOff elemRep nodeBlock ns) := by
  unfold CxxHashChainAt HashChainHdrOwn
  rw [cxxHashPrefixAt_eq_hdr_sep_payloads, hashLastPtr_map]
  apply Entails.antisymm <;> sep_perm

/-- Split `CxxHashChainAt` into a key-agnostic `HashChainHdrOwn` (for `__do_rehash<true>`) plus
    framed node payloads `CxxHashPayloadsAt`. -/
theorem cxxHashChainAt_split_hdr {α : Type} (valOff : BitVec 64)
    (elemRep : BitVec 64 → α → SepProp) (nodeBlock : BitVec 64 → SepProp)
    (sentinel : BitVec 64) (ns : List (CxxHashEntry α)) :
    CxxHashChainAt valOff elemRep nodeBlock sentinel ns ⊢
      HashChainHdrOwn .full sentinel (ns.map CxxHashEntry.toMeta) ∗
      CxxHashPayloadsAt valOff elemRep nodeBlock ns :=
  Entails.of_eq (cxxHashChainAt_eq_hdr_sep_payloads valOff elemRep nodeBlock sentinel ns)

/-- Recombine any rehashed permutation `nsMeta'` of `ns.map toMeta` with the framed payloads back
    into `CxxHashChainAt` for an existential permutation `ns'` of `ns`. -/
theorem cxxHashChainAt_of_hdr_perm {α : Type} (valOff : BitVec 64)
    (elemRep : BitVec 64 → α → SepProp) (nodeBlock : BitVec 64 → SepProp)
    (sentinel : BitVec 64) {ns : List (CxxHashEntry α)} {nsMeta' : List HashNodeMeta}
    (hp : nsMeta'.Perm (ns.map CxxHashEntry.toMeta)) :
    (HashChainHdrOwn .full sentinel nsMeta' ∗
     CxxHashPayloadsAt valOff elemRep nodeBlock ns) ⊢
      ∃ₛ ns' : List (CxxHashEntry α),
        ⌜ns'.Perm ns ∧ ns'.map CxxHashEntry.toMeta = nsMeta'⌝ ∗
        CxxHashChainAt valOff elemRep nodeBlock sentinel ns' := by
  rcases perm_map_exists CxxHashEntry.toMeta hp with ⟨ns', hperm, hmap⟩
  refine Entails.trans ?_ (sepExists_intro (fun l =>
    ⌜l.Perm ns ∧ l.map CxxHashEntry.toMeta = nsMeta'⌝ ∗
      CxxHashChainAt valOff elemRep nodeBlock sentinel l) ns')
  refine pure_sepConj_intro_left ⟨hperm, hmap⟩ ?_
  rw [cxxHashChainAt_eq_hdr_sep_payloads, hmap, cxxHashPayloadsAt_perm valOff elemRep nodeBlock hperm]
  exact Entails.rfl

/-- Exact-permutation variant of `cxxHashChainAt_of_hdr_perm` when `ns'` is already known. -/
theorem cxxHashChainAt_of_hdr_perm_exact {α : Type} (valOff : BitVec 64)
    (elemRep : BitVec 64 → α → SepProp) (nodeBlock : BitVec 64 → SepProp)
    (sentinel : BitVec 64) {ns ns' : List (CxxHashEntry α)} (hp : ns'.Perm ns) :
    (HashChainHdrOwn .full sentinel (ns'.map CxxHashEntry.toMeta) ∗
     CxxHashPayloadsAt valOff elemRep nodeBlock ns) ⊢
      CxxHashChainAt valOff elemRep nodeBlock sentinel ns' := by
  rw [cxxHashChainAt_eq_hdr_sep_payloads, cxxHashPayloadsAt_perm valOff elemRep nodeBlock hp]
  exact Entails.rfl

/-! ## 5. `std::string_view`-Keyed Chain (`__do_rehash<false>` & `find`) -/

/-- Read-only view of a `std::__hash_node` prefix carrying a `std::string_view` key
    (`+0` next, `+8` hash, `+16` keyPtr, `+24` keyLen). -/
structure HashNodeRo where
  ptr : BitVec 64
  hash : BitVec 64
  keyPtr : BitVec 64
  key : List (BitVec 8)
  dqKey : Dfrac
  deriving Repr

@[expose] def HashNodeRo.toMeta (n : HashNodeRo) : HashNodeMeta := ⟨n.ptr, n.hash⟩
@[expose] def HashNodeRo.toKey (n : HashNodeRo) : HashNodeKey := ⟨⟨n.ptr, n.hash⟩, n.key⟩

/-- Read-only fields (`+8` hash, `+16` keyPtr, `+24` keyLen, plus key bytes) of a
    `std::string_view`-keyed hash-table node. -/
@[expose] def HashNodeRoFields (dqRo : Dfrac) (n : HashNodeRo) : SepProp :=
  ⌜n.ptr ≠ 0#64 ∧ n.key.length < 2 ^ 64⌝ ∗
  ptsToU64 (n.ptr + 8#64) dqRo n.hash ∗ ptsToU64 (n.ptr + 16#64) dqRo n.keyPtr ∗
  ptsToU64 (n.ptr + 24#64) dqRo (BitVec.ofNat 64 n.key.length) ∗ ptsTo n.keyPtr n.dqKey n.key

/-- Mutable chain prefix of `std::string_view`-keyed nodes (`.full` `next` links + `HashNodeRoFields`)
    for `__do_rehash<false>`. -/
@[expose] def HashPrefixSvOwn (dqRo : Dfrac) (prevPtr : BitVec 64) : List HashNodeRo → SepProp
  | [] => emp
  | n :: rest => ptsToU64 prevPtr .full n.ptr ∗ HashNodeRoFields dqRo n ∗ HashPrefixSvOwn dqRo n.ptr rest

/-- Complete null-terminated mutable chain of `std::string_view`-keyed nodes. -/
@[expose] def HashChainSvOwn (dqRo : Dfrac) (sentinel : BitVec 64) (ns : List HashNodeRo) : SepProp :=
  HashPrefixSvOwn dqRo sentinel ns ∗ ptsToU64 (hashLastPtr sentinel ns HashNodeRo.ptr) .full 0#64

@[simp] theorem hashPrefixSvOwn_nil (dqRo : Dfrac) (prevPtr : BitVec 64) :
    HashPrefixSvOwn dqRo prevPtr [] = emp := rfl

@[simp] theorem hashPrefixSvOwn_cons (dqRo : Dfrac) (prevPtr : BitVec 64)
    (n : HashNodeRo) (rest : List HashNodeRo) :
    HashPrefixSvOwn dqRo prevPtr (n :: rest) =
      (ptsToU64 prevPtr .full n.ptr ∗ HashNodeRoFields dqRo n ∗ HashPrefixSvOwn dqRo n.ptr rest) := rfl

theorem hashPrefixSvOwn_append (dqRo : Dfrac) (prevPtr : BitVec 64) (xs ys : List HashNodeRo) :
    HashPrefixSvOwn dqRo prevPtr (xs ++ ys) =
      (HashPrefixSvOwn dqRo prevPtr xs ∗
       HashPrefixSvOwn dqRo (hashLastPtr prevPtr xs HashNodeRo.ptr) ys) := by
  induction xs generalizing prevPtr with
  | nil => simp only [List.nil_append, hashPrefixSvOwn_nil, hashLastPtr_nil, emp_sepConj]
  | cons x rest ih =>
    simp only [List.cons_append, hashPrefixSvOwn_cons, hashLastPtr_cons, ih x.ptr, sepConj_assoc]

theorem hashPrefixSvOwn_snoc (dqRo : Dfrac) (prevPtr : BitVec 64)
    (xs : List HashNodeRo) (y : HashNodeRo) :
    HashPrefixSvOwn dqRo prevPtr (xs ++ [y]) =
      (HashPrefixSvOwn dqRo prevPtr xs ∗
       ptsToU64 (hashLastPtr prevPtr xs HashNodeRo.ptr) .full y.ptr ∗ HashNodeRoFields dqRo y) := by
  rw [hashPrefixSvOwn_append]; simp only [hashPrefixSvOwn_cons, hashPrefixSvOwn_nil, sepConj_emp]

@[simp] theorem hashChainSvOwn_nil (dqRo : Dfrac) (sentinel : BitVec 64) :
    HashChainSvOwn dqRo sentinel [] = ptsToU64 sentinel .full 0#64 := by
  simp only [HashChainSvOwn, hashPrefixSvOwn_nil, hashLastPtr_nil, emp_sepConj]

theorem hashChainSvOwn_cons (dqRo : Dfrac) (sentinel : BitVec 64)
    (n : HashNodeRo) (rest : List HashNodeRo) :
    HashChainSvOwn dqRo sentinel (n :: rest) =
      (ptsToU64 sentinel .full n.ptr ∗ HashNodeRoFields dqRo n ∗ HashChainSvOwn dqRo n.ptr rest) := by
  simp only [HashChainSvOwn, hashPrefixSvOwn_cons, hashLastPtr_cons, sepConj_assoc]

theorem hashChainSvOwn_append (dqRo : Dfrac) (sentinel : BitVec 64) (xs ys : List HashNodeRo) :
    HashChainSvOwn dqRo sentinel (xs ++ ys) =
      (HashPrefixSvOwn dqRo sentinel xs ∗
       HashChainSvOwn dqRo (hashLastPtr sentinel xs HashNodeRo.ptr) ys) := by
  simp only [HashChainSvOwn, hashPrefixSvOwn_append, hashLastPtr_append, sepConj_assoc]

/-- Read-only chain segment of `HashNodeRo` nodes starting at `headPtr` and terminating at `endPtr`. -/
@[expose] def HashSegRo (dqLink dqRo : Dfrac) :
    BitVec 64 → BitVec 64 → List HashNodeRo → SepProp
  | headPtr, endPtr, [] => ⌜headPtr = endPtr⌝
  | headPtr, endPtr, n :: rest =>
    ⌜headPtr = n.ptr⌝ ∗ HashNodeRoFields dqRo n ∗
    ∃ₛ nextPtr : BitVec 64, ptsToU64 n.ptr dqLink nextPtr ∗ HashSegRo dqLink dqRo nextPtr endPtr rest

/-- Null-terminated read-only chain of `HashNodeRo` nodes starting at `headPtr` (for `find`). -/
@[expose] def HashChainRo (dqLink dqRo : Dfrac) (headPtr : BitVec 64)
    (ns : List HashNodeRo) : SepProp :=
  HashSegRo dqLink dqRo headPtr 0#64 ns

@[simp] theorem hashChainRo_nil (dqLink dqRo : Dfrac) (headPtr : BitVec 64) :
    HashChainRo dqLink dqRo headPtr [] = ⌜headPtr = 0#64⌝ := rfl

@[simp] theorem hashChainRo_cons (dqLink dqRo : Dfrac) (headPtr : BitVec 64)
    (n : HashNodeRo) (rest : List HashNodeRo) :
    HashChainRo dqLink dqRo headPtr (n :: rest) =
      (⌜headPtr = n.ptr⌝ ∗ HashNodeRoFields dqRo n ∗
       ∃ₛ nextPtr : BitVec 64, ptsToU64 n.ptr dqLink nextPtr ∗ HashChainRo dqLink dqRo nextPtr rest) := rfl

theorem hashSegRo_head_eq (dqLink dqRo : Dfrac) (headPtr endPtr : BitVec 64)
    (ns : List HashNodeRo) :
    HashSegRo dqLink dqRo headPtr endPtr ns ⊢
      ⌜headPtr = (match ns with | [] => endPtr | n :: _ => n.ptr)⌝ ∗
      HashSegRo dqLink dqRo headPtr endPtr ns := by
  cases ns with
  | nil => simp only [HashSegRo]; exact pure_elim fun h => pure_sepConj_intro_left h (pure_intro h)
  | cons _ _ =>
    simp only [HashSegRo]
    exact pure_sepConj_elim_left fun h => pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl)

theorem hashChainRo_head_eq (dqLink dqRo : Dfrac) (headPtr : BitVec 64) (ns : List HashNodeRo) :
    HashChainRo dqLink dqRo headPtr ns ⊢
      ⌜headPtr = hashHeadPtr HashNodeRo.ptr ns⌝ ∗ HashChainRo dqLink dqRo headPtr ns := by
  cases ns <;> exact hashSegRo_head_eq dqLink dqRo headPtr 0#64 _

theorem hashSegRo_append (dqLink dqRo : Dfrac) (headPtr endPtr : BitVec 64)
    (xs ys : List HashNodeRo) :
    HashSegRo dqLink dqRo headPtr endPtr (xs ++ ys) =
      ∃ₛ midPtr : BitVec 64,
        HashSegRo dqLink dqRo headPtr midPtr xs ∗ HashSegRo dqLink dqRo midPtr endPtr ys := by
  induction xs generalizing headPtr with
  | nil =>
    simp only [List.nil_append, HashSegRo]
    apply Entails.antisymm
    · refine Entails.trans (pure_sepConj_intro_left rfl Entails.rfl)
        (sepExists_intro (fun m => ⌜headPtr = m⌝ ∗ HashSegRo dqLink dqRo m endPtr ys) headPtr)
    · refine sepExists_elim fun _ => pure_sepConj_elim_left fun h => by subst h; exact Entails.rfl
  | cons x rest ih =>
    simp only [List.cons_append, HashSegRo]
    apply Entails.antisymm
    · refine pure_sepConj_elim_left fun h => ?_
      rw [sepExists_sepConj_right]; refine sepExists_elim fun nextPtr => ?_
      rw [ih nextPtr, sepExists_sepConj_right, sepExists_sepConj_right]
      refine sepExists_elim fun midPtr => ?_
      refine Entails.trans ?_ (sepExists_intro (fun m =>
        (⌜headPtr = x.ptr⌝ ∗ HashNodeRoFields dqRo x ∗
          ∃ₛ np, ptsToU64 x.ptr dqLink np ∗ HashSegRo dqLink dqRo np m rest) ∗
        HashSegRo dqLink dqRo m endPtr ys) midPtr)
      refine Entails.trans (by sep_perm :
        _ ⊢ (HashNodeRoFields dqRo x ∗ (ptsToU64 x.ptr dqLink nextPtr ∗
              HashSegRo dqLink dqRo nextPtr midPtr rest)) ∗
            HashSegRo dqLink dqRo midPtr endPtr ys) ?_
      refine sepConj_mono_left _ (pure_sepConj_intro_left h (sepConj_mono_right _ ?_))
      exact sepExists_intro (fun np => ptsToU64 x.ptr dqLink np ∗
        HashSegRo dqLink dqRo np midPtr rest) nextPtr
    · refine sepExists_elim fun midPtr => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun h => ?_
      rw [sepConj_assoc, sepExists_sepConj_left, sepExists_sepConj_right]
      refine sepExists_elim fun nextPtr => ?_
      refine pure_sepConj_intro_left h (sepConj_mono_right _ ?_)
      refine Entails.trans ?_ (sepExists_intro (fun np => ptsToU64 x.ptr dqLink np ∗
        HashSegRo dqLink dqRo np endPtr (rest ++ ys)) nextPtr)
      rw [ih nextPtr]
      refine Entails.trans (by sep_perm :
        _ ⊢ ptsToU64 x.ptr dqLink nextPtr ∗
            (HashSegRo dqLink dqRo nextPtr midPtr rest ∗ HashSegRo dqLink dqRo midPtr endPtr ys)) ?_
      exact sepConj_mono_right _ (sepExists_intro (fun m =>
        HashSegRo dqLink dqRo nextPtr m rest ∗ HashSegRo dqLink dqRo m endPtr ys) midPtr)

theorem hashChainRo_append (dqLink dqRo : Dfrac) (headPtr : BitVec 64)
    (xs ys : List HashNodeRo) :
    HashChainRo dqLink dqRo headPtr (xs ++ ys) =
      (HashSegRo dqLink dqRo headPtr (hashHeadPtr HashNodeRo.ptr ys) xs ∗
       HashChainRo dqLink dqRo (hashHeadPtr HashNodeRo.ptr ys) ys) := by
  unfold HashChainRo
  rw [hashSegRo_append]
  apply Entails.antisymm
  · refine sepExists_elim fun midPtr => ?_
    refine Entails.trans (sepConj_mono_right _ (hashChainRo_head_eq dqLink dqRo midPtr ys)) ?_
    unfold HashChainRo
    refine Entails.trans (by sep_perm :
      _ ⊢ ⌜midPtr = hashHeadPtr HashNodeRo.ptr ys⌝ ∗
          HashSegRo dqLink dqRo headPtr midPtr xs ∗ HashSegRo dqLink dqRo midPtr 0#64 ys) ?_
    exact pure_sepConj_elim_left fun h => by subst h; exact Entails.rfl
  · exact sepExists_intro (fun m =>
      HashSegRo dqLink dqRo headPtr m xs ∗ HashSegRo dqLink dqRo m 0#64 ys)
      (hashHeadPtr HashNodeRo.ptr ys)

theorem hashChainRo_split (dqLink dqRo : Dfrac) (headPtr : BitVec 64)
    (xs ys : List HashNodeRo) :
    HashChainRo dqLink dqRo headPtr (xs ++ ys) ⊢
      HashSegRo dqLink dqRo headPtr (hashHeadPtr HashNodeRo.ptr ys) xs ∗
      HashChainRo dqLink dqRo (hashHeadPtr HashNodeRo.ptr ys) ys :=
  Entails.of_eq (hashChainRo_append dqLink dqRo headPtr xs ys)

/-- Exact equivalence between a mutable `HashChainSvOwn` and its head link plus `HashChainRo`. -/
theorem hashChainSvOwn_eq_head_sep_ro (dqRo : Dfrac) (prevPtr : BitVec 64) (ns : List HashNodeRo) :
    HashChainSvOwn dqRo prevPtr ns =
      (ptsToU64 prevPtr .full (hashHeadPtr HashNodeRo.ptr ns) ∗
       HashChainRo .full dqRo (hashHeadPtr HashNodeRo.ptr ns) ns) := by
  induction ns generalizing prevPtr with
  | nil => simp only [hashChainSvOwn_nil, hashHeadPtr_nil, hashChainRo_nil, pure_true, sepConj_emp]
  | cons n rest ih =>
    rw [hashChainSvOwn_cons, hashHeadPtr_cons, hashChainRo_cons, ih n.ptr]
    apply Entails.antisymm
    · refine sepConj_mono_right _ (pure_sepConj_intro_left rfl (sepConj_mono_right _ ?_))
      exact sepExists_intro (fun np => ptsToU64 n.ptr .full np ∗ HashChainRo .full dqRo np rest)
        (hashHeadPtr HashNodeRo.ptr rest)
    · refine sepConj_mono_right _ (pure_sepConj_elim_left fun _ => sepConj_mono_right _ ?_)
      refine sepExists_elim fun nextPtr => ?_
      refine Entails.trans (sepConj_mono_right _ (hashChainRo_head_eq .full dqRo nextPtr rest)) ?_
      refine Entails.trans (by sep_perm :
        _ ⊢ ⌜nextPtr = hashHeadPtr HashNodeRo.ptr rest⌝ ∗
            ptsToU64 n.ptr .full nextPtr ∗ HashChainRo .full dqRo nextPtr rest) ?_
      exact pure_sepConj_elim_left fun h => by subst h; exact Entails.rfl

/-- Borrow the bucket-entry link and `HashChainRo` suffix starting after `pre` out of
    `HashChainSvOwn dqRo sentinel (pre ++ suf)`, returning a closing wand back to the full chain. -/
theorem hashChainSvOwn_to_ro_focus (dqRo : Dfrac) (sentinel : BitVec 64)
    (pre suf : List HashNodeRo) :
    HashChainSvOwn dqRo sentinel (pre ++ suf) ⊢
      ptsToU64 (hashLastPtr sentinel pre HashNodeRo.ptr) .full (hashHeadPtr HashNodeRo.ptr suf) ∗
      HashChainRo .full dqRo (hashHeadPtr HashNodeRo.ptr suf) suf ∗
      ((ptsToU64 (hashLastPtr sentinel pre HashNodeRo.ptr) .full (hashHeadPtr HashNodeRo.ptr suf) ∗
        HashChainRo .full dqRo (hashHeadPtr HashNodeRo.ptr suf) suf) -∗
       HashChainSvOwn dqRo sentinel (pre ++ suf)) := by
  rw [hashChainSvOwn_append, hashChainSvOwn_eq_head_sep_ro]
  let P := HashPrefixSvOwn dqRo sentinel pre
  let L := ptsToU64 (hashLastPtr sentinel pre HashNodeRo.ptr) .full (hashHeadPtr HashNodeRo.ptr suf)
  let C := HashChainRo .full dqRo (hashHeadPtr HashNodeRo.ptr suf) suf
  refine Entails.trans (by dsimp only [P, L, C]; sep_perm : (P ∗ L ∗ C) ⊢ L ∗ C ∗ P) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro (by dsimp only [P, L, C]; sep_perm)))

/-- Specialization of `Pure.hashChainFind` to `HashNodeRo`, returning the matching node pointer
    (or `0#64` when absent). -/
@[expose] def hashChainFindRo (bc h : BitVec 64) (targetKey : List (BitVec 8))
    (suffix : List HashNodeRo) : BitVec 64 :=
  ((hashChainFind bc h targetKey HashNodeRo.key HashNodeRo.hash suffix).map HashNodeRo.ptr).getD 0#64

@[simp] theorem hashChainFindRo_nil (bc h : BitVec 64) (targetKey : List (BitVec 8)) :
    hashChainFindRo bc h targetKey [] = 0#64 := rfl

private theorem beq_list_bv8_eq (a b : List (BitVec 8)) :
    (@BEq.beq _ instBEqOfDecidableEq a b) = (a == b) := by
  by_cases h : a = b
  · subst h; exact (decide_eq_true rfl).trans (beq_self_eq_true a).symm
  · exact (decide_eq_false h).trans (beq_false_of_ne h).symm

theorem hashChainFindRo_cons (bc h : BitVec 64) (targetKey : List (BitVec 8))
    (n : HashNodeRo) (rest : List HashNodeRo) :
    hashChainFindRo bc h targetKey (n :: rest) =
      if n.hash == h then
        if n.key == targetKey then n.ptr else hashChainFindRo bc h targetKey rest
      else if constrainHash n.hash bc == constrainHash h bc then
        hashChainFindRo bc h targetKey rest
      else 0#64 := by
  unfold hashChainFindRo; simp only [hashChainFind, beq_list_bv8_eq]
  split
  · split <;> rfl
  · split <;> rfl

theorem hashChainFindRo_eq_find?_of_prefix_closed {bc h : BitVec 64}
    {targetKey : List (BitVec 8)} {suffix : List HashNodeRo}
    (hhashes : ∀ n ∈ suffix, n.key = targetKey → n.hash = h)
    (hprefix : ∀ i j (hi : i < suffix.length) (hj : j < suffix.length), i ≤ j →
      constrainHash (suffix[i]'hi).hash bc ≠ constrainHash h bc →
      constrainHash (suffix[j]'hj).hash bc ≠ constrainHash h bc) :
    hashChainFindRo bc h targetKey suffix =
      ((suffix.find? (fun n => n.key == targetKey)).map HashNodeRo.ptr).getD 0#64 := by
  unfold hashChainFindRo
  rw [hashChainFind_eq_find?_of_prefix_closed bc h targetKey HashNodeRo.key HashNodeRo.hash
    suffix hhashes hprefix]
  simp only [beq_list_bv8_eq]

theorem hashChainFindRo_eq_find? {bc h : BitVec 64} {targetKey : List (BitVec 8)}
    {pre mid suf : List HashNodeRo}
    (hhashes : ∀ n ∈ pre ++ mid ++ suf, n.key = targetKey → n.hash = h)
    (hpre : ∀ n ∈ pre, constrainHash n.hash bc ≠ constrainHash h bc)
    (hmid : ∀ n ∈ mid, constrainHash n.hash bc = constrainHash h bc)
    (hsuf : ∀ n ∈ suf, constrainHash n.hash bc ≠ constrainHash h bc) :
    hashChainFindRo bc h targetKey (mid ++ suf) =
      (((pre ++ mid ++ suf).find? (fun n => n.key == targetKey)).map HashNodeRo.ptr).getD 0#64 := by
  unfold hashChainFindRo
  rw [hashChainFind_eq_find? hhashes hpre hmid hsuf]
  simp only [beq_list_bv8_eq]

/-- Top-level `std::string_view`-keyed `find` result specialized from `Pure.hashTableFindResult`. -/
@[expose] def hashTableFindResultRo (bc size bptr h : BitVec 64)
    (targetKey : List (BitVec 8)) (suffix : List HashNodeRo) : BitVec 64 :=
  ((hashTableFindResult bc size bptr h targetKey HashNodeRo.key HashNodeRo.hash suffix).map
    HashNodeRo.ptr).getD 0#64

theorem hashTableFindResultRo_eq_find? {bc sentinel size bptr h : BitVec 64}
    {targetKey : List (BitVec 8)} {buckets : List (BitVec 64)} {ns suffix : List HashNodeRo}
    (hbc0 : bc = 0#64 → ns = []) (hsz0 : size = 0#64 → ns = [])
    (hwf : HashBucketsWf bc sentinel buckets ns HashNodeRo.ptr HashNodeRo.hash)
    (hhashes : ∀ n ∈ ns, n.key = targetKey → n.hash = h)
    (hbptr : bc ≠ 0#64 → bptr = buckets.getD (constrainHash h bc).toNat 0#64)
    (hsuf : bc ≠ 0#64 → size ≠ 0#64 → bptr ≠ 0#64 →
      ∃ pre mid suf, ns = pre ++ mid ++ suf ∧
        (∀ n ∈ mid, (constrainHash n.hash bc).toNat = (constrainHash h bc).toNat) ∧
        (∀ n ∈ pre ++ suf, (constrainHash n.hash bc).toNat ≠ (constrainHash h bc).toNat) ∧
        suffix = mid ++ suf) :
    hashTableFindResultRo bc size bptr h targetKey suffix =
      ((ns.find? (fun n => n.key == targetKey)).map HashNodeRo.ptr).getD 0#64 := by
  unfold hashTableFindResultRo
  rw [hashTableFindResult_eq_find? hbc0 hsz0 hwf hhashes hbptr hsuf]
  simp only [beq_list_bv8_eq]

end VerifiedLibraries.Libcxx

end
