/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.RustStd.Proofs.Pure.BTreeMapInsertPure
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeSetDefs
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMapZipperAt
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32Defs
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertAtoms

import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Sep.Focus

/-!
# Public Specifications & Capability Bundles for Rust 1.98.1 `BTreeMap<K, V>` Insert & Clone (`kSize = 24, vSize = 32, align = 8`)

Defines shared allocation-budget/reachability predicates, key niche guards, memory/string/clone
capability bundles, and public `AbiSpec` / V2 `CallSpec` contracts for the three canonical
`24x32` B-tree families in `BTreeMap24x32InsertAtoms`:

1. **`VacantEntry<K, V>::insert_entry`** (`368` B frame, `x0 = entryPtr, x1 = valPtr, x8 = sretPtr`):
   empty-map and non-empty zipper specs with ramified value-slot focus (`OccupiedEntry`) and
   one-line closed-map helpers.
2. **`BTreeMap<String, V>::insert`** (`352` B frame, `x0 = mapPtr, x1 = keyPtr, x2 = valPtr,
   x8 = sretPtr`): `BTreeMemcmpOps`, align-1 `BTreeStrDeallocOps`, `rustStringKeyHeap`,
   `RustOptionVal32At`, and full sorted `BTreeRootInv lexBytesOrder` contract.
3. **`BTreeMap<K, V>::clone_subtree`** (`288` B frame per level, `x0 = nodePtr, x1 = height,
   x8 = sretPtr`): `TaggedVal32Spec` (6-way enum dispatch including recursive nested `BTreeMap`
   on tag `5`), `BTreeMap24x32CloneOps`, exact compositional `BTreeClone24x32Budget` /
   `BTreeClone24x32Reach`, and depth-indexed recursive subtree-clone spec.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.BTreeMap

open Arm64 Arm64.Obj Arm64.Process AsmCore.Process
open AtomSep AtomSep.ABI AtomSep.ABI.V2 AtomSep.ObjLink
open VerifiedLibraries.RustStd VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Pure.BTree
open VerifiedLibraries.RustStd.Collections

/-! ## 1. Shared Allocation Budget, Reachability, & Key Niche Predicates (`632` / `728`) -/

/-- Byte size of a `24x32` `LeafNode<K, V>` (`0x278` B, align `8`). -/
@[expose] def btree24x32LeafSize : Nat := 632

/-- Byte size of a `24x32` `InternalNode<K, V>` (`0x2d8` B, align `8`). -/
@[expose] def btree24x32IntSize : Nat := 728

/-- Valid `24`-byte raw key without the `Option<K>` niche value (`u64::MAX` at offset `+0`),
    matching the `cmn x?, #1` checks emitted by `rustc` in `VacantEntry::insert_entry` and
    `BTreeMap<String, V>::insert`. -/
@[expose] def rawKeyNoNiche (bs : List (BitVec 8)) : Prop :=
  bs.length = 24 ∧ AsmCore.word64OfBytesLE bs 0 ≠ 0xffffffffffffffff#64

/-- Any `24`-byte key whose leading 64-bit word is `< 2 ^ 63` (e.g. `String`/`Vec` capacity)
    satisfies `rawKeyNoNiche`. -/
theorem rawKeyNoNiche_of_u64_lt_pow63 {w0 : BitVec 64} {rest : List (BitVec 8)}
    (hrest : rest.length = 16) (hlt : w0.toNat < 2 ^ 63) :
    rawKeyNoNiche (AsmCore.leBytes64 w0 ++ rest) := by
  refine ⟨by simp [AsmCore.leBytes64, hrest], ?_⟩
  rw [AtomSep.word64OfBytesLE_append_leBytes64_zero]
  intro heq
  have hmax : (0xffffffffffffffff#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
  rw [heq, hmax] at hlt
  omega

/-- Exact allocation-sequence budget over `24x32` node sizes (`{632, 728}`). -/
@[expose] def BTreeAllocSeq24x32Budget {B : Type}
    (canAlloc : B → Nat → Prop) (allocStep : B → Nat → B → Prop) :
    B → List Nat → Prop
  | _, [] => True
  | b, sz :: rest =>
      (sz = btree24x32LeafSize ∨ sz = btree24x32IntSize) ∧
      canAlloc b sz ∧
      ∀ b', allocStep b sz b' → BTreeAllocSeq24x32Budget canAlloc allocStep b' rest

/-- Exact allocation-sequence reachability over `24x32` node sizes (`{632, 728}`). -/
@[expose] def BTreeAllocSeq24x32Reach {B : Type}
    (allocStep : B → Nat → B → Prop) : B → List Nat → B → Prop
  | b0, [], b1 => b1 = b0
  | b0, sz :: rest, b1 =>
      (sz = btree24x32LeafSize ∨ sz = btree24x32IntSize) ∧
      ∃ b', allocStep b0 sz b' ∧ BTreeAllocSeq24x32Reach allocStep b' rest b1

theorem btreeAllocSeq24x32Reach_append {B : Type} {allocStep : B → Nat → B → Prop} :
    ∀ {xs ys : List Nat} {b0 b2 : B},
      BTreeAllocSeq24x32Reach allocStep b0 (xs ++ ys) b2 ↔
        ∃ b1, BTreeAllocSeq24x32Reach allocStep b0 xs b1 ∧
              BTreeAllocSeq24x32Reach allocStep b1 ys b2
  | [], _, _, _ => by
      constructor
      · intro h; exact ⟨_, rfl, h⟩
      · rintro ⟨_, rfl, h⟩; exact h
  | _ :: xs, ys, _, _ => by
      simp only [List.cons_append, BTreeAllocSeq24x32Reach]
      constructor
      · rintro ⟨hsz, b', hs, hrest⟩
        rcases (btreeAllocSeq24x32Reach_append (xs := xs) (ys := ys)).mp hrest with ⟨b1, h1, h2⟩
        exact ⟨b1, ⟨hsz, b', hs, h1⟩, h2⟩
      · rintro ⟨b1, ⟨hsz, b', hs, h1⟩, h2⟩
        exact ⟨hsz, b', hs, (btreeAllocSeq24x32Reach_append (xs := xs) (ys := ys)).mpr ⟨b1, h1, h2⟩⟩

theorem btreeAllocSeq24x32Budget_append {B : Type}
    {canAlloc : B → Nat → Prop} {allocStep : B → Nat → B → Prop} :
    ∀ {xs ys : List Nat} {b0 : B},
      BTreeAllocSeq24x32Budget canAlloc allocStep b0 (xs ++ ys) ↔
        BTreeAllocSeq24x32Budget canAlloc allocStep b0 xs ∧
        ∀ b1, BTreeAllocSeq24x32Reach allocStep b0 xs b1 →
          BTreeAllocSeq24x32Budget canAlloc allocStep b1 ys
  | [], _, _ => by simp [BTreeAllocSeq24x32Budget, BTreeAllocSeq24x32Reach]
  | _ :: xs, ys, _ => by
      simp only [List.cons_append, BTreeAllocSeq24x32Budget, BTreeAllocSeq24x32Reach]
      constructor
      · rintro ⟨hsz, hcan, hnext⟩
        refine ⟨⟨hsz, hcan, fun b' hs =>
          ((btreeAllocSeq24x32Budget_append (xs := xs) (ys := ys)).mp (hnext b' hs)).1⟩,
          fun b1 ⟨_, b', hs, hreach⟩ =>
          ((btreeAllocSeq24x32Budget_append (xs := xs) (ys := ys)).mp (hnext b' hs)).2 b1 hreach⟩
      · rintro ⟨⟨hsz, hcan, hnext⟩, hafter⟩
        refine ⟨hsz, hcan, fun b' hs =>
          (btreeAllocSeq24x32Budget_append (xs := xs) (ys := ys)).mpr
            ⟨hnext b' hs, fun b1 hreach => hafter b1 ⟨hsz, b', hs, hreach⟩⟩⟩

theorem BTreeAllocSeq24x32Budget.of_uniform {B : Type}
    {canAlloc : B → Nat → Prop} {allocStep : B → Nat → B → Prop}
    (hunif : ∀ b sz, (sz = btree24x32LeafSize ∨ sz = btree24x32IntSize) → canAlloc b sz) :
    ∀ {b : B} {sizes : List Nat},
      (∀ sz ∈ sizes, sz = btree24x32LeafSize ∨ sz = btree24x32IntSize) →
      BTreeAllocSeq24x32Budget canAlloc allocStep b sizes
  | _, [], _ => trivial
  | b, sz :: _, hmem =>
      let hsz := hmem sz List.mem_cons_self
      ⟨hsz, hunif b sz hsz, fun _ _ =>
        BTreeAllocSeq24x32Budget.of_uniform hunif
          (fun s hs => hmem s (List.mem_cons_of_mem _ hs))⟩

theorem BTreeAllocSeq24x32Budget.of_nodeInv {B : Type}
    {canAlloc : B → Nat → Prop} {allocStep : B → Nat → B → Prop}
    (inv : Nat → B → Prop)
    (hCan : ∀ k b sz, (sz = btree24x32LeafSize ∨ sz = btree24x32IntSize) →
      inv (k + 1) b → canAlloc b sz)
    (hStep : ∀ k b sz b', (sz = btree24x32LeafSize ∨ sz = btree24x32IntSize) →
      inv (k + 1) b → allocStep b sz b' → inv k b') :
    ∀ {b : B} {sizes : List Nat},
      (∀ sz ∈ sizes, sz = btree24x32LeafSize ∨ sz = btree24x32IntSize) →
      inv sizes.length b →
      BTreeAllocSeq24x32Budget canAlloc allocStep b sizes
  | _, [], _, _ => trivial
  | b, sz :: rest, hmem, hinv =>
      let hsz := hmem sz List.mem_cons_self
      ⟨hsz, hCan rest.length b sz hsz hinv, fun b' hs =>
        BTreeAllocSeq24x32Budget.of_nodeInv inv hCan hStep
          (fun s hs' => hmem s (List.mem_cons_of_mem _ hs'))
          (hStep rest.length b sz b' hsz hinv hs)⟩

/-- Counted reflexive-transitive closure of `24x32` node allocations (`{632, 728}`), tracking
    the exact number of allocated nodes `allocNodes`. -/
inductive BTreeAllocReach24x32 {B : Type} (allocStep : B → Nat → B → Prop) :
    B → B → Nat → Prop where
  | refl (b : B) : BTreeAllocReach24x32 allocStep b b 0
  | step {b b' b'' : B} {sz n : Nat} :
      (sz = btree24x32LeafSize ∨ sz = btree24x32IntSize) →
      allocStep b sz b' →
      BTreeAllocReach24x32 allocStep b' b'' n →
      BTreeAllocReach24x32 allocStep b b'' (n + 1)

theorem BTreeAllocReach24x32.single {B : Type} {step : B → Nat → B → Prop}
    {b b' : B} {sz : Nat}
    (hsz : sz = btree24x32LeafSize ∨ sz = btree24x32IntSize) (h : step b sz b') :
    BTreeAllocReach24x32 step b b' 1 :=
  .step hsz h (.refl b')

theorem BTreeAllocReach24x32.trans {B : Type} {step : B → Nat → B → Prop}
    {b1 b2 b3 : B} {m n : Nat}
    (h12 : BTreeAllocReach24x32 step b1 b2 m)
    (h23 : BTreeAllocReach24x32 step b2 b3 n) :
    BTreeAllocReach24x32 step b1 b3 (m + n) := by
  induction h12 with
  | refl => simpa using h23
  | step hsz hs _ ih =>
      rw [Nat.succ_add]
      exact .step hsz hs (ih h23)

theorem BTreeAllocReach24x32.of_seq {B : Type} {step : B → Nat → B → Prop} :
    ∀ {sizes : List Nat} {b0 b1 : B},
      BTreeAllocSeq24x32Reach step b0 sizes b1 →
      BTreeAllocReach24x32 step b0 b1 sizes.length
  | [], _, _, h => by cases h; exact .refl _
  | _ :: rest, _, _, ⟨hsz, _, hs, hrest⟩ =>
      .step hsz hs (BTreeAllocReach24x32.of_seq hrest)

theorem BTreeAllocReach24x32.toDeallocN {B : Type} {step : B → Nat → B → Prop}
    {b0 b1 : B} {n : Nat} (h : BTreeAllocReach24x32 step b0 b1 n) :
    BTreeDeallocN step n b0 b1 := by
  induction h with
  | refl b => exact .zero b
  | step _ hs _ ih => exact .succ hs ih

theorem BTreeAllocReach24x32.toFreeReach {B : Type} {step : B → Nat → B → Prop}
    {b0 b1 : B} {n : Nat} (h : BTreeAllocReach24x32 step b0 b1 n) :
    BTreeFreeReach step b0 b1 :=
  h.toDeallocN.toFreeReach

/-- Budget sufficient to allocate up to `n` `728`-byte `InternalNode<K, V>` nodes sequentially
    from pool state `b`. -/
@[expose] def BTreeCanAllocInternals24x32 {B : Type}
    (canAlloc : B → Nat → Prop) (allocStep : B → Nat → B → Prop) : Nat → B → Prop
  | 0, _ => True
  | n + 1, b =>
      canAlloc b btree24x32IntSize ∧
      ∀ b', allocStep b btree24x32IntSize b' → BTreeCanAllocInternals24x32 canAlloc allocStep n b'

theorem btreeCanAllocInternals24x32_of_uniform {B : Type}
    {canAlloc : B → Nat → Prop} {allocStep : B → Nat → B → Prop}
    (hunif : ∀ b, canAlloc b btree24x32IntSize) :
    ∀ (n : Nat) (b : B), BTreeCanAllocInternals24x32 canAlloc allocStep n b
  | 0, _ => trivial
  | n + 1, b => ⟨hunif b, fun b' _ => btreeCanAllocInternals24x32_of_uniform hunif n b'⟩

theorem btreeCanAllocInternals24x32_of_count {B : Type}
    {canAlloc : B → Nat → Prop} {allocStep : B → Nat → B → Prop}
    (P : Nat → B → Prop)
    (hstep : ∀ n b, 0 < n → P n b →
      canAlloc b btree24x32IntSize ∧
      ∀ b', allocStep b btree24x32IntSize b' → P (n - 1) b') :
    ∀ (n : Nat) (b : B), P n b → BTreeCanAllocInternals24x32 canAlloc allocStep n b
  | 0, _, _ => trivial
  | n + 1, b, hp =>
      let ⟨hcan, hnext⟩ := hstep (n + 1) b (Nat.succ_pos n) hp
      ⟨hcan, fun b' hs => btreeCanAllocInternals24x32_of_count P hstep n b' (hnext b' hs)⟩

/-- Upper bound on the number of `24x32` node allocations performed by insertion:
    `1` leaf (`632` B) for an empty tree, or at most `1` leaf (`632` B) + `h + 1` internal nodes
    (`728` B each) for a height-`h` tree. -/
@[expose] def btreeInsert24x32MaxNodes {K V : Type} : BTreeRoot K V → Nat
  | .empty => 1
  | .root h _ => h + 2

/-- Non-empty insertion budget allowing `1` leaf (`632` B) followed by up to `maxInt` internal
    (`728` B) node allocations. -/
@[expose] def BTreeNonEmptyInsert24x32Budget {B : Type}
    (canAlloc : B → Nat → Prop) (allocStep : B → Nat → B → Prop)
    (maxInt : Nat) (b0 : B) : Prop :=
  canAlloc b0 btree24x32LeafSize ∧
  ∀ b1, allocStep b0 btree24x32LeafSize b1 →
    BTreeCanAllocInternals24x32 canAlloc allocStep maxInt b1

/-- Allocation budget for `24x32` B-tree insertion:
    - empty tree: can allocate one `632`-byte leaf;
    - height-`h` tree: can allocate one `632`-byte leaf followed by up to `h + 1` `728`-byte
      internal nodes along the split path (up to `h` internal splits plus `1` new root). -/
@[expose] def BTreeInsert24x32Budget {B K V : Type}
    (canAlloc : B → Nat → Prop) (allocStep : B → Nat → B → Prop)
    (b0 : B) : BTreeRoot K V → Prop
  | .empty => canAlloc b0 btree24x32LeafSize
  | .root h _ => BTreeNonEmptyInsert24x32Budget canAlloc allocStep (h + 1) b0

theorem BTreeNonEmptyInsert24x32Budget.of_uniform {B : Type}
    {canAlloc : B → Nat → Prop} {allocStep : B → Nat → B → Prop}
    (hunif : ∀ b sz, (sz = btree24x32LeafSize ∨ sz = btree24x32IntSize) → canAlloc b sz)
    (maxInt : Nat) (b0 : B) :
    BTreeNonEmptyInsert24x32Budget canAlloc allocStep maxInt b0 :=
  ⟨hunif b0 btree24x32LeafSize (.inl rfl), fun b1 _ =>
    btreeCanAllocInternals24x32_of_uniform
      (fun b => hunif b btree24x32IntSize (.inr rfl)) maxInt b1⟩

theorem BTreeNonEmptyInsert24x32Budget.of_count {B : Type}
    {canAlloc : B → Nat → Prop} {allocStep : B → Nat → B → Prop}
    (P : Nat → B → Prop)
    (hstep : ∀ n b sz, 0 < n → P n b →
      (sz = btree24x32LeafSize ∨ sz = btree24x32IntSize) →
      canAlloc b sz ∧ ∀ b', allocStep b sz b' → P (n - 1) b')
    {maxInt : Nat} {b0 : B} (h0 : P (maxInt + 1) b0) :
    BTreeNonEmptyInsert24x32Budget canAlloc allocStep maxInt b0 := by
  have ⟨hcan, hnext⟩ := hstep (maxInt + 1) b0 btree24x32LeafSize (by omega) h0 (.inl rfl)
  refine ⟨hcan, fun b1 hs => ?_⟩
  exact btreeCanAllocInternals24x32_of_count P
    (fun n b hn hp => hstep n b btree24x32IntSize hn hp (.inr rfl))
    maxInt b1 (hnext b1 hs)

theorem BTreeInsert24x32Budget.of_uniform {B K V : Type}
    {canAlloc : B → Nat → Prop} {allocStep : B → Nat → B → Prop}
    (hunif : ∀ b sz, (sz = btree24x32LeafSize ∨ sz = btree24x32IntSize) → canAlloc b sz)
    (b0 : B) (root : BTreeRoot K V) :
    BTreeInsert24x32Budget canAlloc allocStep b0 root := by
  cases root with
  | empty => exact hunif b0 btree24x32LeafSize (.inl rfl)
  | root h _ => exact BTreeNonEmptyInsert24x32Budget.of_uniform hunif (h + 1) b0

theorem BTreeInsert24x32Budget.of_count {B K V : Type}
    {canAlloc : B → Nat → Prop} {allocStep : B → Nat → B → Prop}
    (P : Nat → B → Prop)
    (hstep : ∀ n b sz, 0 < n → P n b →
      (sz = btree24x32LeafSize ∨ sz = btree24x32IntSize) →
      canAlloc b sz ∧ ∀ b', allocStep b sz b' → P (n - 1) b')
    {b0 : B} {root : BTreeRoot K V}
    (h0 : P (btreeInsert24x32MaxNodes root) b0) :
    BTreeInsert24x32Budget canAlloc allocStep b0 root := by
  cases root with
  | empty => exact (hstep 1 b0 btree24x32LeafSize (by omega) h0 (.inl rfl)).1
  | root h _ => exact BTreeNonEmptyInsert24x32Budget.of_count P hstep h0

theorem BTreeNonEmptyInsert24x32Budget.of_seq {B : Type}
    {canAlloc : B → Nat → Prop} {allocStep : B → Nat → B → Prop}
    {maxInt : Nat} {b0 : B}
    (hseq : BTreeAllocSeq24x32Budget canAlloc allocStep b0
      (btree24x32LeafSize :: List.replicate maxInt btree24x32IntSize)) :
    BTreeNonEmptyInsert24x32Budget canAlloc allocStep maxInt b0 := by
  rcases hseq with ⟨_, hcan, hnext⟩
  refine ⟨hcan, fun b1 hs => ?_⟩
  have hrest := hnext b1 hs
  clear hcan hnext hs b0
  induction maxInt generalizing b1 with
  | zero => trivial
  | succ k ih =>
      simp only [List.replicate_succ, BTreeAllocSeq24x32Budget] at hrest
      exact ⟨hrest.2.1, fun b2 hs2 => ih b2 (hrest.2.2 b2 hs2)⟩

/-! ### Ordering-Free Structural Well-Formedness & `RustBTreeAt` Bridge -/

/-- Ordering-free structural well-formedness of a `BTreeRoot` (length bounds, edge-count
    well-formedness, and uniform height). -/
@[expose] def BTreeRootStructWf {K V : Type} : BTreeRoot K V → Prop
  | .empty => True
  | .root h t => BTreeLenWf true t ∧ BTreeHeightWf h t

/-- Sortedness component of `BTreeRootInv ord`. -/
@[expose] def BTreeRootSorted {K V : Type} (ord : StrictOrder K) : BTreeRoot K V → Prop
  | .empty => True
  | .root _ t => BTreeSorted ord t

/-- Total heap-allocated node count of a `BTreeRoot` (`0` for `.empty`, `t.nodeCount` for
    `.root h t`). -/
@[expose] def BTreeRoot.nodeCount {K V : Type} : BTreeRoot K V → Nat
  | .empty => 0
  | .root _ t => t.nodeCount

theorem btreeRootInv_iff_structWf_sorted {K V : Type} (ord : StrictOrder K) (r : BTreeRoot K V) :
    BTreeRootInv ord r ↔ BTreeRootStructWf r ∧ BTreeRootSorted ord r := by
  cases r with
  | empty => simp [BTreeRootInv, BTreeRootStructWf, BTreeRootSorted]
  | root h t =>
      simp only [BTreeRootInv, BTreeInv, BTreeRootStructWf, BTreeRootSorted]
      exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩

/-- Ordering-free ownership of a `24`-byte `BTreeMap<K, V>` header and its backing tree via
    `BTreeNodeOwnKV`, used by comparison-free operations such as `VacantEntry::insert_entry`. -/
@[expose] def RustBTreeMapHeaderAt {K V : Type}
    (block : BitVec 64 → Nat → SepProp) (L : BTreeNodeLayout)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (mapPtr : BitVec 64) (root : BTreeRoot K V) : SepProp :=
  ⌜mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64 ∧
    BTreeRootStructWf root⌝ ∗
  match root with
  | .empty =>
      ptsToU64 mapPtr .full 0#64 ∗
      ptsToUninit (mapPtr + 8#64) 8 ∗
      ptsToU64 (mapPtr + 16#64) .full 0#64
  | .root h t =>
      ∃ₛ rootPtr : BitVec 64,
        ptsToU64 mapPtr .full rootPtr ∗
        ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
        ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
        BTreeNodeOwnKV block L keyHeap valHeap rootPtr 0#64 none t

/-- Lift ordering-free `RustBTreeMapHeaderAt` (`24x32`) to `RustBTreeAt` once sortedness under
    `ord` is known. -/
theorem rustBTreeMapHeaderAt_to_rustBTreeAt {K V : Type}
    (block : BitVec 64 → Nat → SepProp) (ord : StrictOrder K)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (mapPtr : BitVec 64) (root : BTreeRoot K V)
    (hsort : BTreeRootSorted ord root) :
    RustBTreeMapHeaderAt block btreeLayout24x32 keyHeap valHeap mapPtr root ⊢
      RustBTreeAt block btreeLayout24x32 ord
        (relocRep 24 keyHeap) (relocRep 32 valHeap) mapPtr root := by
  unfold RustBTreeMapHeaderAt RustBTreeAt
  refine pure_sepConj_elim_left fun ⟨hne, hal, hwrap, hwf⟩ => ?_
  have hinv : BTreeRootInv ord root := (btreeRootInv_iff_structWf_sorted ord root).mpr ⟨hwf, hsort⟩
  refine pure_sepConj_intro_left ⟨hne, hal, hwrap, hinv⟩ ?_
  cases root with
  | empty => exact Entails.rfl
  | root h t =>
      refine sepExists_elim fun rootPtr => sepExists_intro _ rootPtr |> Entails.trans ?_
      have heq := btreeNodeOwnKV_equiv_rustBTreeNodeAt
        (block := block) (keyHeap := keyHeap) (valHeap := valHeap)
        btreeLayout24x32_valid rootPtr 0#64 none t
      simp only [btreeLayout24x32] at heq
      exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (sepConj_mono Entails.rfl (Entails.of_eq heq)))

/-- Lower `RustBTreeAt` (`24x32`) to ordering-free `RustBTreeMapHeaderAt` plus `BTreeRootSorted`. -/
theorem rustBTreeAt_to_rustBTreeMapHeaderAt {K V : Type}
    (block : BitVec 64 → Nat → SepProp) (ord : StrictOrder K)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (mapPtr : BitVec 64) (root : BTreeRoot K V) :
    RustBTreeAt block btreeLayout24x32 ord
        (relocRep 24 keyHeap) (relocRep 32 valHeap) mapPtr root ⊢
      ⌜BTreeRootSorted ord root⌝ ∗
      RustBTreeMapHeaderAt block btreeLayout24x32 keyHeap valHeap mapPtr root := by
  unfold RustBTreeAt RustBTreeMapHeaderAt
  refine pure_sepConj_elim_left fun ⟨hne, hal, hwrap, hinv⟩ => ?_
  have ⟨hwf, hsort⟩ := (btreeRootInv_iff_structWf_sorted ord root).mp hinv
  refine pure_sepConj_intro_left hsort (pure_sepConj_intro_left ⟨hne, hal, hwrap, hwf⟩ ?_)
  cases root with
  | empty => exact Entails.rfl
  | root h t =>
      refine sepExists_elim fun rootPtr => sepExists_intro _ rootPtr |> Entails.trans ?_
      have heq := (btreeNodeOwnKV_equiv_rustBTreeNodeAt
        (block := block) (keyHeap := keyHeap) (valHeap := valHeap)
        btreeLayout24x32_valid rootPtr 0#64 none t).symm
      simp only [btreeLayout24x32] at heq
      exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (sepConj_mono Entails.rfl (Entails.of_eq heq)))

/-! ## 2. Family 1: `VacantEntry<K, V>::insert_entry` (`368` B frame, `x0, x1, sret x8`) -/

/-- `56`-byte non-empty `VacantEntry<K, V>` (`kSize = 24`) passed in `x0` to
    `VacantEntry<K, V>::insert_entry`:
    - `+0x00`: `key : K` (`24` B inline bytes)
    - `+0x18`: `mapPtr : &mut BTreeMap<K, V>` (`8` B)
    - `+0x20`: `leafPtr : NonNull<LeafNode>` (`8` B)
    - `+0x28`: `height : usize` (`8` B; `0` for a leaf)
    - `+0x30`: `idx : usize` (`8` B; edge insertion index). -/
@[expose] def RustBTreeVacantEntryAt (entryPtr : BitVec 64) (keyBs : List (BitVec 8))
    (mapPtr leafPtr : BitVec 64) (height idx : Nat) : SepProp :=
  ⌜keyBs.length = 24⌝ ∗
  ptsTo entryPtr .full keyBs ∗
  ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
  ptsToU64 (entryPtr + 0x20#64) .full leafPtr ∗
  ptsToU64 (entryPtr + 0x28#64) .full (BitVec.ofNat 64 height) ∗
  ptsToU64 (entryPtr + 0x30#64) .full (BitVec.ofNat 64 idx)

/-- `56`-byte empty-map `VacantEntry<K, V>` (`kSize = 24`), where `handle = None` encodes
    `leafPtr = 0#64` at `+0x20` and leaves `[+0x28 .. +0x38)` uninitialized. -/
@[expose] def RustBTreeVacantEntryEmptyAt (entryPtr : BitVec 64) (keyBs : List (BitVec 8))
    (mapPtr : BitVec 64) : SepProp :=
  ⌜keyBs.length = 24⌝ ∗
  ptsTo entryPtr .full keyBs ∗
  ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
  ptsToU64 (entryPtr + 0x20#64) .full 0#64 ∗
  ptsToUninit (entryPtr + 0x28#64) 16

/-- `32`-byte `OccupiedEntry<K, V>` written to `sret` (`x8`) by `VacantEntry<K, V>::insert_entry`:
    - `+0x00`: `nodePtr : NonNull<LeafNode>` (`8` B)
    - `+0x08`: `height : usize` (`8` B; `0` for the inserted leaf slot)
    - `+0x10`: `idx : usize` (`8` B; KV index `< 11`)
    - `+0x18`: `mapPtr : &mut BTreeMap<K, V>` (`8` B). -/
@[expose] def RustBTreeOccupiedEntryAt (sretPtr nodePtr : BitVec 64)
    (height idx : Nat) (mapPtr : BitVec 64) : SepProp :=
  ptsToU64 sretPtr .full nodePtr ∗
  ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 height) ∗
  ptsToU64 (sretPtr + 0x10#64) .full (BitVec.ofNat 64 idx) ∗
  ptsToU64 (sretPtr + 0x18#64) .full mapPtr

theorem rustBTreeVacantEntryAt_zero_to_emptyAt (entryPtr : BitVec 64) (keyBs : List (BitVec 8))
    (mapPtr : BitVec 64) (height idx : Nat) :
    RustBTreeVacantEntryAt entryPtr keyBs mapPtr 0#64 height idx ⊢
      |==> RustBTreeVacantEntryEmptyAt entryPtr keyBs mapPtr := by
  unfold RustBTreeVacantEntryAt RustBTreeVacantEntryEmptyAt
  refine pure_sepConj_elim_left fun hlen => ?_
  have hu : (ptsToU64 (entryPtr + 0x28#64) .full (BitVec.ofNat 64 height) ∗
             ptsToU64 (entryPtr + 0x30#64) .full (BitVec.ofNat 64 idx)) ⊢
            |==> ptsToUninit (entryPtr + 0x28#64) 16 := by
    refine Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _) (ptsToU64_to_uninit _ _)) ?_
    refine Entails.trans (bupd_sepConj _ _) (bupd_mono (Entails.of_eq ?_))
    rw [show entryPtr + 0x30#64 = (entryPtr + 0x28#64) + BitVec.ofNat 64 8 by bv_omega,
        ← ptsToUninit_split (entryPtr + 0x28#64) 8 8 (by omega)]
  have hre : (ptsTo entryPtr .full keyBs ∗
              ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
              ptsToU64 (entryPtr + 0x20#64) .full 0#64 ∗
              ptsToU64 (entryPtr + 0x28#64) .full (BitVec.ofNat 64 height) ∗
              ptsToU64 (entryPtr + 0x30#64) .full (BitVec.ofNat 64 idx)) =
             ((ptsTo entryPtr .full keyBs ∗
               ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
               ptsToU64 (entryPtr + 0x20#64) .full 0#64) ∗
              (ptsToU64 (entryPtr + 0x28#64) .full (BitVec.ofNat 64 height) ∗
               ptsToU64 (entryPtr + 0x30#64) .full (BitVec.ofNat 64 idx))) := by sep_perm
  refine Entails.trans (Entails.of_eq hre) ?_
  refine Entails.trans (sepConj_mono Entails.rfl hu) (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
  refine Entails.trans (Entails.of_eq (by sep_perm)) ?_
  exact pure_sepConj_intro_left hlen Entails.rfl

theorem rustBTreeVacantEntryEmptyAt_to_uninit (entryPtr : BitVec 64) (keyBs : List (BitVec 8))
    (mapPtr : BitVec 64) :
    RustBTreeVacantEntryEmptyAt entryPtr keyBs mapPtr ⊢ |==> ptsToUninit entryPtr 56 := by
  unfold RustBTreeVacantEntryEmptyAt
  refine pure_sepConj_elim_left fun hlen => ?_
  have hk : ptsTo entryPtr .full keyBs ⊢ |==> ptsToUninit entryPtr 24 := by
    rw [← hlen]; exact ptsTo_uninit_of_full entryPtr keyBs
  have hjoin : (ptsToUninit entryPtr 24 ∗
                ptsToUninit (entryPtr + 0x18#64) 8 ∗
                ptsToUninit (entryPtr + 0x20#64) 8 ∗
                ptsToUninit (entryPtr + 0x28#64) 16) = ptsToUninit entryPtr 56 := by
    rw [show entryPtr + 0x28#64 = (entryPtr + 0x20#64) + BitVec.ofNat 64 8 by bv_omega,
        ← ptsToUninit_split (entryPtr + 0x20#64) 8 16 (by omega),
        show entryPtr + 0x20#64 = (entryPtr + 0x18#64) + BitVec.ofNat 64 8 by bv_omega,
        ← ptsToUninit_split (entryPtr + 0x18#64) 8 24 (by omega),
        show entryPtr + 0x18#64 = entryPtr + BitVec.ofNat 64 24 by bv_omega,
        ← ptsToUninit_split entryPtr 24 32 (by omega)]
  have htail : (ptsToU64 (entryPtr + 0x20#64) .full 0#64 ∗
                ptsToUninit (entryPtr + 0x28#64) 16) ⊢
               |==> (ptsToUninit (entryPtr + 0x20#64) 8 ∗ ptsToUninit (entryPtr + 0x28#64) 16) :=
    Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _) Entails.rfl) (bupd_frame_r _ _)
  have hmid : (ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
               (ptsToU64 (entryPtr + 0x20#64) .full 0#64 ∗
                ptsToUninit (entryPtr + 0x28#64) 16)) ⊢
              |==> (ptsToUninit (entryPtr + 0x18#64) 8 ∗
                    (ptsToUninit (entryPtr + 0x20#64) 8 ∗ ptsToUninit (entryPtr + 0x28#64) 16)) :=
    Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _) htail) (bupd_sepConj _ _)
  exact Entails.trans (sepConj_mono hk hmid)
    (Entails.trans (bupd_sepConj _ _) (bupd_mono (Entails.of_eq hjoin)))

theorem rustBTreeVacantEntryAt_to_uninit (entryPtr : BitVec 64) (keyBs : List (BitVec 8))
    (mapPtr leafPtr : BitVec 64) (height idx : Nat) :
    RustBTreeVacantEntryAt entryPtr keyBs mapPtr leafPtr height idx ⊢
      |==> ptsToUninit entryPtr 56 := by
  unfold RustBTreeVacantEntryAt
  refine pure_sepConj_elim_left fun hlen => ?_
  have hk : ptsTo entryPtr .full keyBs ⊢ |==> ptsToUninit entryPtr 24 := by
    rw [← hlen]; exact ptsTo_uninit_of_full entryPtr keyBs
  have h45 : (ptsToU64 (entryPtr + 0x28#64) .full (BitVec.ofNat 64 height) ∗
              ptsToU64 (entryPtr + 0x30#64) .full (BitVec.ofNat 64 idx)) ⊢
             |==> (ptsToUninit (entryPtr + 0x28#64) 8 ∗ ptsToUninit (entryPtr + 0x30#64) 8) :=
    Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _) (ptsToU64_to_uninit _ _))
      (bupd_sepConj _ _)
  have h345 : (ptsToU64 (entryPtr + 0x20#64) .full leafPtr ∗
               (ptsToU64 (entryPtr + 0x28#64) .full (BitVec.ofNat 64 height) ∗
                ptsToU64 (entryPtr + 0x30#64) .full (BitVec.ofNat 64 idx))) ⊢
              |==> (ptsToUninit (entryPtr + 0x20#64) 8 ∗
                    (ptsToUninit (entryPtr + 0x28#64) 8 ∗ ptsToUninit (entryPtr + 0x30#64) 8)) :=
    Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _) h45) (bupd_sepConj _ _)
  have h2345 : (ptsToU64 (entryPtr + 0x18#64) .full mapPtr ∗
                (ptsToU64 (entryPtr + 0x20#64) .full leafPtr ∗
                 (ptsToU64 (entryPtr + 0x28#64) .full (BitVec.ofNat 64 height) ∗
                  ptsToU64 (entryPtr + 0x30#64) .full (BitVec.ofNat 64 idx)))) ⊢
               |==> (ptsToUninit (entryPtr + 0x18#64) 8 ∗
                     (ptsToUninit (entryPtr + 0x20#64) 8 ∗
                      (ptsToUninit (entryPtr + 0x28#64) 8 ∗ ptsToUninit (entryPtr + 0x30#64) 8))) :=
    Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _) h345) (bupd_sepConj _ _)
  have hjoin : (ptsToUninit entryPtr 24 ∗
                (ptsToUninit (entryPtr + 0x18#64) 8 ∗
                 (ptsToUninit (entryPtr + 0x20#64) 8 ∗
                  (ptsToUninit (entryPtr + 0x28#64) 8 ∗
                   ptsToUninit (entryPtr + 0x30#64) 8)))) = ptsToUninit entryPtr 56 := by
    rw [show entryPtr + 0x30#64 = (entryPtr + 0x28#64) + BitVec.ofNat 64 8 by bv_omega,
        ← ptsToUninit_split (entryPtr + 0x28#64) 8 8 (by omega),
        show entryPtr + 0x28#64 = (entryPtr + 0x20#64) + BitVec.ofNat 64 8 by bv_omega,
        ← ptsToUninit_split (entryPtr + 0x20#64) 8 16 (by omega),
        show entryPtr + 0x20#64 = (entryPtr + 0x18#64) + BitVec.ofNat 64 8 by bv_omega,
        ← ptsToUninit_split (entryPtr + 0x18#64) 8 24 (by omega),
        show entryPtr + 0x18#64 = entryPtr + BitVec.ofNat 64 24 by bv_omega,
        ← ptsToUninit_split entryPtr 24 32 (by omega)]
  exact Entails.trans (sepConj_mono hk h2345)
    (Entails.trans (bupd_sepConj _ _) (bupd_mono (Entails.of_eq hjoin)))

theorem rustBTreeOccupiedEntryAt_to_uninit (sretPtr nodePtr : BitVec 64)
    (height idx : Nat) (mapPtr : BitVec 64) :
    RustBTreeOccupiedEntryAt sretPtr nodePtr height idx mapPtr ⊢ |==> ptsToUninit sretPtr 32 := by
  unfold RustBTreeOccupiedEntryAt
  have h34 : (ptsToU64 (sretPtr + 0x10#64) .full (BitVec.ofNat 64 idx) ∗
              ptsToU64 (sretPtr + 0x18#64) .full mapPtr) ⊢
             |==> (ptsToUninit (sretPtr + 0x10#64) 8 ∗ ptsToUninit (sretPtr + 0x18#64) 8) :=
    Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _) (ptsToU64_to_uninit _ _))
      (bupd_sepConj _ _)
  have h234 : (ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 height) ∗
               (ptsToU64 (sretPtr + 0x10#64) .full (BitVec.ofNat 64 idx) ∗
                ptsToU64 (sretPtr + 0x18#64) .full mapPtr)) ⊢
              |==> (ptsToUninit (sretPtr + 8#64) 8 ∗
                    (ptsToUninit (sretPtr + 0x10#64) 8 ∗ ptsToUninit (sretPtr + 0x18#64) 8)) :=
    Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _) h34) (bupd_sepConj _ _)
  have hjoin : (ptsToUninit sretPtr 8 ∗
                (ptsToUninit (sretPtr + 8#64) 8 ∗
                 (ptsToUninit (sretPtr + 0x10#64) 8 ∗
                  ptsToUninit (sretPtr + 0x18#64) 8))) = ptsToUninit sretPtr 32 := by
    rw [show sretPtr + 0x18#64 = (sretPtr + 0x10#64) + BitVec.ofNat 64 8 by bv_omega,
        ← ptsToUninit_split (sretPtr + 0x10#64) 8 8 (by omega),
        show sretPtr + 0x10#64 = (sretPtr + 8#64) + BitVec.ofNat 64 8 by bv_omega,
        ← ptsToUninit_split (sretPtr + 8#64) 8 16 (by omega),
        show sretPtr + 8#64 = sretPtr + BitVec.ofNat 64 8 by bv_omega,
        ← ptsToUninit_split sretPtr 8 24 (by omega)]
  exact Entails.trans (sepConj_mono (ptsToU64_to_uninit _ _) h234)
    (Entails.trans (bupd_sepConj _ _) (bupd_mono (Entails.of_eq hjoin)))

/-- Exact stack requirement of `VacantEntry<K, V>::insert_entry` (`368` B frame +
    `allocOps.allocStackNeed`; `BTreeMemOps` `memmove`/`memcpy` require `0` stack). -/
@[expose] def btreeMap24x32VacantInsertStackNeed {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (allocOps : BTreeAllocOps B onExit pl) : Nat :=
  368 + allocOps.allocStackNeed

/-- Ramified postcondition core for `VacantEntry<K, V>::insert_entry`:
    - returns `OccupiedEntry` at `sretPtr` pointing at `(outNodePtr, 0, outIdx, mapPtr)`;
    - exposes focused ownership of the newly inserted value slot
      `relocRep 32 valHeap (outNodePtr + outIdx * 32) v`;
    - supplies a closing wand accepting any replacement value `v' : V` to reconstruct the whole
      `RustBTreeMapHeaderAt` with `size = oldSize + 1`, `nodeCount = oldNodes + allocNodes`,
      `toList = preFlat ++ (k, v') :: postFlat`, and `BTreeRootStructWf newRoot`;
    - threads `allocOps.pool b'` with `BTreeAllocReach24x32 allocOps.allocStep b0 b' allocNodes`. -/
@[expose] def BTreeMap24x32VacantInsertFocusPost {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (mapPtr sretPtr : BitVec 64)
    (oldSize oldNodes minAlloc maxAlloc : Nat)
    (preFlat postFlat : List (K × V))
    (k : K) (v : V) (b0 : B) : SepProp :=
  ∃ₛ (outNodePtr : BitVec 64) (outIdx allocNodes : Nat) (b' : B),
    ⌜outNodePtr ≠ 0#64 ∧ outIdx < BTREE_CAPACITY ∧
      minAlloc ≤ allocNodes ∧ allocNodes ≤ maxAlloc ∧
      BTreeAllocReach24x32 allocOps.allocStep b0 b' allocNodes⌝ ∗
    RustBTreeOccupiedEntryAt sretPtr outNodePtr 0 outIdx mapPtr ∗
    relocRep 32 valHeap (outNodePtr + BitVec.ofNat 64 (outIdx * 32)) v ∗
    (∀ₛ (v' : V),
      relocRep 32 valHeap (outNodePtr + BitVec.ofNat 64 (outIdx * 32)) v' -∗
      ∃ₛ (newRoot : BTreeRoot K V),
        ⌜newRoot.size = oldSize + 1 ∧
          newRoot.nodeCount = oldNodes + allocNodes ∧
          newRoot.toList = preFlat ++ (k, v') :: postFlat ∧
          BTreeRootStructWf newRoot⌝ ∗
        RustBTreeMapHeaderAt allocOps.block btreeLayout24x32 keyHeap valHeap mapPtr newRoot) ∗
    allocOps.pool b'

/-- Closed-map postcondition for callers of `VacantEntry<K, V>::insert_entry` that do not mutate
    through the returned `OccupiedEntry` value slot. -/
@[expose] def btreeMap24x32VacantInsertClosedPost {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (mapPtr sretPtr : BitVec 64)
    (oldSize oldNodes minAlloc maxAlloc : Nat)
    (preFlat postFlat : List (K × V))
    (k : K) (v : V) (b0 : B) : SepProp :=
  ∃ₛ (outNodePtr : BitVec 64) (outIdx allocNodes : Nat)
     (newRoot : BTreeRoot K V) (b' : B),
    ⌜outNodePtr ≠ 0#64 ∧ outIdx < BTREE_CAPACITY ∧
      minAlloc ≤ allocNodes ∧ allocNodes ≤ maxAlloc ∧
      BTreeAllocReach24x32 allocOps.allocStep b0 b' allocNodes ∧
      newRoot.size = oldSize + 1 ∧
      newRoot.nodeCount = oldNodes + allocNodes ∧
      newRoot.toList = preFlat ++ (k, v) :: postFlat ∧
      BTreeRootStructWf newRoot⌝ ∗
    RustBTreeOccupiedEntryAt sretPtr outNodePtr 0 outIdx mapPtr ∗
    RustBTreeMapHeaderAt allocOps.block btreeLayout24x32 keyHeap valHeap mapPtr newRoot ∗
    allocOps.pool b'

/-- One-line closing lemma applying the ramified wand in `BTreeMap24x32VacantInsertFocusPost`
    immediately to the newly inserted value `v`. -/
theorem btreeMap24x32VacantInsertFocusPost_close {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (mapPtr sretPtr : BitVec 64)
    (oldSize oldNodes minAlloc maxAlloc : Nat)
    (preFlat postFlat : List (K × V))
    (k : K) (v : V) (b0 : B) :
    BTreeMap24x32VacantInsertFocusPost allocOps keyHeap valHeap
        mapPtr sretPtr oldSize oldNodes minAlloc maxAlloc preFlat postFlat k v b0 ⊢
      btreeMap24x32VacantInsertClosedPost allocOps keyHeap valHeap
        mapPtr sretPtr oldSize oldNodes minAlloc maxAlloc preFlat postFlat k v b0 := by
  unfold BTreeMap24x32VacantInsertFocusPost btreeMap24x32VacantInsertClosedPost
  refine sepExists_elim fun outNodePtr => sepExists_elim fun outIdx =>
    sepExists_elim fun allocNodes => sepExists_elim fun b' =>
    pure_sepConj_elim_left fun ⟨hne, hidx, hmin, hmax, hreach⟩ => ?_
  have happly :
      (relocRep 32 valHeap (outNodePtr + BitVec.ofNat 64 (outIdx * 32)) v ∗
       (∀ₛ (v' : V),
         relocRep 32 valHeap (outNodePtr + BitVec.ofNat 64 (outIdx * 32)) v' -∗
         ∃ₛ (newRoot : BTreeRoot K V),
           ⌜newRoot.size = oldSize + 1 ∧
             newRoot.nodeCount = oldNodes + allocNodes ∧
             newRoot.toList = preFlat ++ (k, v') :: postFlat ∧
             BTreeRootStructWf newRoot⌝ ∗
           RustBTreeMapHeaderAt allocOps.block btreeLayout24x32 keyHeap valHeap mapPtr newRoot)) ⊢
      ∃ₛ (newRoot : BTreeRoot K V),
        ⌜newRoot.size = oldSize + 1 ∧
          newRoot.nodeCount = oldNodes + allocNodes ∧
          newRoot.toList = preFlat ++ (k, v) :: postFlat ∧
          BTreeRootStructWf newRoot⌝ ∗
        RustBTreeMapHeaderAt allocOps.block btreeLayout24x32 keyHeap valHeap mapPtr newRoot :=
    Entails.trans (sepConj_mono Entails.rfl (sepForall_elim _ v)) (sepImp_mp_symm _ _)
  refine Entails.trans (Entails.of_eq (by sep_perm : _ =
    ((relocRep 32 valHeap (outNodePtr + BitVec.ofNat 64 (outIdx * 32)) v ∗
      (∀ₛ (v' : V),
        relocRep 32 valHeap (outNodePtr + BitVec.ofNat 64 (outIdx * 32)) v' -∗
        ∃ₛ (newRoot : BTreeRoot K V),
          ⌜newRoot.size = oldSize + 1 ∧
            newRoot.nodeCount = oldNodes + allocNodes ∧
            newRoot.toList = preFlat ++ (k, v') :: postFlat ∧
            BTreeRootStructWf newRoot⌝ ∗
          RustBTreeMapHeaderAt allocOps.block btreeLayout24x32 keyHeap valHeap mapPtr newRoot)) ∗
     (RustBTreeOccupiedEntryAt sretPtr outNodePtr 0 outIdx mapPtr ∗ allocOps.pool b')))) ?_
  refine Entails.trans (sepConj_mono happly Entails.rfl) ?_
  refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) ?_
  refine sepExists_elim fun newRoot => ?_
  refine Entails.trans (Entails.of_eq (by sep_perm : _ =
    (⌜newRoot.size = oldSize + 1 ∧ newRoot.nodeCount = oldNodes + allocNodes ∧
      newRoot.toList = preFlat ++ (k, v) :: postFlat ∧ BTreeRootStructWf newRoot⌝ ∗
     (RustBTreeOccupiedEntryAt sretPtr outNodePtr 0 outIdx mapPtr ∗
      RustBTreeMapHeaderAt allocOps.block btreeLayout24x32 keyHeap valHeap mapPtr newRoot ∗
      allocOps.pool b')))) ?_
  refine pure_sepConj_elim_left fun ⟨hsz, hnc, htl, hwf⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ outNodePtr)
  refine Entails.trans ?_ (sepExists_intro _ outIdx)
  refine Entails.trans ?_ (sepExists_intro _ allocNodes)
  refine Entails.trans ?_ (sepExists_intro _ newRoot)
  refine Entails.trans ?_ (sepExists_intro _ b')
  exact pure_sepConj_intro_left ⟨hne, hidx, hmin, hmax, hreach, hsz, hnc, htl, hwf⟩ Entails.rfl

/-- Upgrade `btreeMap24x32VacantInsertClosedPost` to full `RustBTreeAt ... ord` when the inserted
    key preserves strict ordering `IsStrictSorted ord`. -/
theorem btreeMap24x32VacantInsertClosedPost_sorted {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl) (ord : StrictOrder K)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (mapPtr sretPtr : BitVec 64)
    (oldSize oldNodes minAlloc maxAlloc : Nat)
    (preFlat postFlat : List (K × V))
    (k : K) (v : V) (b0 : B)
    (hsort : IsStrictSorted ord (preFlat.map Prod.fst ++ k :: postFlat.map Prod.fst)) :
    btreeMap24x32VacantInsertClosedPost allocOps keyHeap valHeap
        mapPtr sretPtr oldSize oldNodes minAlloc maxAlloc preFlat postFlat k v b0 ⊢
      ∃ₛ (outNodePtr : BitVec 64) (outIdx allocNodes : Nat)
         (newRoot : BTreeRoot K V) (b' : B),
        ⌜outNodePtr ≠ 0#64 ∧ outIdx < BTREE_CAPACITY ∧
          minAlloc ≤ allocNodes ∧ allocNodes ≤ maxAlloc ∧
          BTreeAllocReach24x32 allocOps.allocStep b0 b' allocNodes ∧
          newRoot.size = oldSize + 1 ∧
          newRoot.nodeCount = oldNodes + allocNodes ∧
          newRoot.toList = preFlat ++ (k, v) :: postFlat ∧
          BTreeRootInv ord newRoot⌝ ∗
        RustBTreeOccupiedEntryAt sretPtr outNodePtr 0 outIdx mapPtr ∗
        RustBTreeAt allocOps.block btreeLayout24x32 ord
          (relocRep 24 keyHeap) (relocRep 32 valHeap) mapPtr newRoot ∗
        allocOps.pool b' := by
  unfold btreeMap24x32VacantInsertClosedPost
  refine sepExists_elim fun outNodePtr => sepExists_elim fun outIdx =>
    sepExists_elim fun allocNodes => sepExists_elim fun newRoot => sepExists_elim fun b' =>
    pure_sepConj_elim_left fun ⟨hne, hidx, hmin, hmax, hreach, hsz, hnc, htl, hwf⟩ => ?_
  have hrootSort : BTreeRootSorted ord newRoot := by
    cases newRoot with
    | empty => trivial
    | root h t =>
        change BTreeSorted ord t
        unfold BTreeSorted
        simp only [BTreeRoot.toList] at htl
        rw [htl, List.map_append, List.map_cons]
        exact hsort
  have hinv : BTreeRootInv ord newRoot :=
    (btreeRootInv_iff_structWf_sorted ord newRoot).mpr ⟨hwf, hrootSort⟩
  have hlift := rustBTreeMapHeaderAt_to_rustBTreeAt
    allocOps.block ord keyHeap valHeap mapPtr newRoot hrootSort
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono hlift Entails.rfl)) ?_
  refine Entails.trans ?_ (sepExists_intro _ outNodePtr)
  refine Entails.trans ?_ (sepExists_intro _ outIdx)
  refine Entails.trans ?_ (sepExists_intro _ allocNodes)
  refine Entails.trans ?_ (sepExists_intro _ newRoot)
  refine Entails.trans ?_ (sepExists_intro _ b')
  exact pure_sepConj_intro_left ⟨hne, hidx, hmin, hmax, hreach, hsz, hnc, htl, hinv⟩ Entails.rfl

/-- Upgrade the closing wand in `BTreeMap24x32VacantInsertFocusPost` to reconstruct full
    `RustBTreeAt ... ord` for every replacement value `v' : V`. -/
theorem btreeMap24x32VacantInsertFocusPost_sorted {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl) (ord : StrictOrder K)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (mapPtr sretPtr : BitVec 64)
    (oldSize oldNodes minAlloc maxAlloc : Nat)
    (preFlat postFlat : List (K × V))
    (k : K) (v : V) (b0 : B)
    (hsort : IsStrictSorted ord (preFlat.map Prod.fst ++ k :: postFlat.map Prod.fst)) :
    BTreeMap24x32VacantInsertFocusPost allocOps keyHeap valHeap
        mapPtr sretPtr oldSize oldNodes minAlloc maxAlloc preFlat postFlat k v b0 ⊢
      ∃ₛ (outNodePtr : BitVec 64) (outIdx allocNodes : Nat) (b' : B),
        ⌜outNodePtr ≠ 0#64 ∧ outIdx < BTREE_CAPACITY ∧
          minAlloc ≤ allocNodes ∧ allocNodes ≤ maxAlloc ∧
          BTreeAllocReach24x32 allocOps.allocStep b0 b' allocNodes⌝ ∗
        RustBTreeOccupiedEntryAt sretPtr outNodePtr 0 outIdx mapPtr ∗
        relocRep 32 valHeap (outNodePtr + BitVec.ofNat 64 (outIdx * 32)) v ∗
        (∀ₛ (v' : V),
          relocRep 32 valHeap (outNodePtr + BitVec.ofNat 64 (outIdx * 32)) v' -∗
          ∃ₛ (newRoot : BTreeRoot K V),
            ⌜newRoot.size = oldSize + 1 ∧
              newRoot.nodeCount = oldNodes + allocNodes ∧
              newRoot.toList = preFlat ++ (k, v') :: postFlat ∧
              BTreeRootInv ord newRoot⌝ ∗
            RustBTreeAt allocOps.block btreeLayout24x32 ord
              (relocRep 24 keyHeap) (relocRep 32 valHeap) mapPtr newRoot) ∗
        allocOps.pool b' := by
  unfold BTreeMap24x32VacantInsertFocusPost
  refine sepExists_elim fun outNodePtr => sepExists_elim fun outIdx =>
    sepExists_elim fun allocNodes => sepExists_elim fun b' =>
    pure_sepConj_elim_left fun hpure => ?_
  have hwand :
      (∀ₛ (v' : V),
        relocRep 32 valHeap (outNodePtr + BitVec.ofNat 64 (outIdx * 32)) v' -∗
        ∃ₛ (newRoot : BTreeRoot K V),
          ⌜newRoot.size = oldSize + 1 ∧
            newRoot.nodeCount = oldNodes + allocNodes ∧
            newRoot.toList = preFlat ++ (k, v') :: postFlat ∧
            BTreeRootStructWf newRoot⌝ ∗
          RustBTreeMapHeaderAt allocOps.block btreeLayout24x32 keyHeap valHeap mapPtr newRoot) ⊢
      (∀ₛ (v' : V),
        relocRep 32 valHeap (outNodePtr + BitVec.ofNat 64 (outIdx * 32)) v' -∗
        ∃ₛ (newRoot : BTreeRoot K V),
          ⌜newRoot.size = oldSize + 1 ∧
            newRoot.nodeCount = oldNodes + allocNodes ∧
            newRoot.toList = preFlat ++ (k, v') :: postFlat ∧
            BTreeRootInv ord newRoot⌝ ∗
          RustBTreeAt allocOps.block btreeLayout24x32 ord
            (relocRep 24 keyHeap) (relocRep 32 valHeap) mapPtr newRoot) := by
    refine sepForall_intro fun v' => ?_
    refine Entails.trans (sepForall_elim _ v') ?_
    refine sepImp_intro ?_
    refine Entails.trans (sepImp_mp _ _) ?_
    refine sepExists_elim fun newRoot => pure_sepConj_elim_left fun ⟨hsz, hnc, htl, hwf⟩ => ?_
    have hrootSort : BTreeRootSorted ord newRoot := by
      cases newRoot with
      | empty => trivial
      | root h t =>
          change BTreeSorted ord t
          unfold BTreeSorted
          simp only [BTreeRoot.toList] at htl
          rw [htl, List.map_append, List.map_cons]
          exact hsort
    have hinv : BTreeRootInv ord newRoot :=
      (btreeRootInv_iff_structWf_sorted ord newRoot).mpr ⟨hwf, hrootSort⟩
    refine Entails.trans
      (rustBTreeMapHeaderAt_to_rustBTreeAt allocOps.block ord keyHeap valHeap mapPtr newRoot hrootSort)
      ?_
    refine Entails.trans ?_ (sepExists_intro _ newRoot)
    exact pure_sepConj_intro_left ⟨hsz, hnc, htl, hinv⟩ Entails.rfl
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono hwand Entails.rfl))) ?_
  refine Entails.trans ?_ (sepExists_intro _ outNodePtr)
  refine Entails.trans ?_ (sepExists_intro _ outIdx)
  refine Entails.trans ?_ (sepExists_intro _ allocNodes)
  refine Entails.trans ?_ (sepExists_intro _ b')
  exact pure_sepConj_intro_left hpure Entails.rfl

/-- AAPCS64 `AbiSpec` for `VacantEntry<K, V>::insert_entry` (`24x32`) on an **empty** map
    (`entry.leafPtr = 0#64`, `map.root_node = 0#64`). Allocates exactly `1` leaf (`632` B) and
    returns `OccupiedEntry` at `(outNodePtr, 0, 0, mapPtr)` with ramified focus on the new value
    slot. -/
@[expose] def btreeMap24x32VacantInsertEmptySpec {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (entryPtr valPtr sretPtr mapPtr : BitVec 64)
    (keyBs valBs : List (BitVec 8)) (k : K) (v : V) (b0 : B) : AbiSpec where
  stackNeed := btreeMap24x32VacantInsertStackNeed allocOps
  pre := fun rb =>
    ⌜rb.x0 = entryPtr ∧ rb.x1 = valPtr ∧ rb.x8 = sretPtr ∧
      mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64 ∧
      keyBs.length = 24 ∧ valBs.length = 32 ∧
      (∀ bs k', keyHeap bs k' ⊢ ⌜rawKeyNoNiche bs⌝) ∧
      allocOps.canAlloc b0 btree24x32LeafSize⌝ ∗
    RustBTreeVacantEntryEmptyAt entryPtr keyBs mapPtr ∗
    keyHeap keyBs k ∗
    ptsTo valPtr .full valBs ∗
    valHeap valBs v ∗
    ptsToUninit sretPtr 32 ∗
    ptsToU64 mapPtr .full 0#64 ∗
    ptsToUninit (mapPtr + 8#64) 8 ∗
    ptsToU64 (mapPtr + 16#64) .full 0#64 ∗
    allocOps.pool b0
  post := fun _ _ =>
    RustBTreeVacantEntryEmptyAt entryPtr keyBs mapPtr ∗
    ptsTo valPtr .full valBs ∗
    BTreeMap24x32VacantInsertFocusPost allocOps keyHeap valHeap
      mapPtr sretPtr 0 0 1 1 [] [] k v b0

/-- V2 `CallSpec` (`CallSig.sret 2`) counterpart of `btreeMap24x32VacantInsertEmptySpec`. -/
@[expose] def btreeMap24x32VacantInsertEmptyCallSpec {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (entryPtr valPtr sretPtr mapPtr : BitVec 64)
    (keyBs valBs : List (BitVec 8)) (k : K) (v : V) (b0 : B) : CallSpec :=
  CallSpec.ofAbiSpec (.sret 2 (btreeMap24x32VacantInsertStackNeed allocOps))
    (btreeMap24x32VacantInsertEmptySpec allocOps keyHeap valHeap
      entryPtr valPtr sretPtr mapPtr keyBs valBs k v b0)

/-- AAPCS64 `AbiSpec` for `VacantEntry<K, V>::insert_entry` (`24x32`) on a **non-empty** map
    represented by a focused leaf `(leafPtr, leafEntries)` and upward zipper `z` up to `rootPtr`.
    Allocates `allocNodes ≤ z.length + 2` nodes (`0` if the leaf is non-full, `1` leaf + up to
    `z.length + 1` internal nodes if splitting) and returns `OccupiedEntry` with ramified focus on
    the newly inserted value slot. -/
@[expose] def btreeMap24x32VacantInsertNonEmptySpec {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (entryPtr valPtr sretPtr mapPtr rootPtr leafPtr : BitVec 64)
    (keyBs valBs : List (BitVec 8))
    (leafEntries : List (K × V)) (z : List (BTreeZipPtrFrame K V))
    (idx : Nat) (k : K) (v : V) (b0 : B) : AbiSpec where
  stackNeed := btreeMap24x32VacantInsertStackNeed allocOps
  pre := fun rb =>
    let oldTree := BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf leafEntries)
    ⌜rb.x0 = entryPtr ∧ rb.x1 = valPtr ∧ rb.x8 = sretPtr ∧
      mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64 ∧
      rootPtr ≠ 0#64 ∧ leafPtr ≠ 0#64 ∧
      keyBs.length = 24 ∧ valBs.length = 32 ∧
      idx ≤ leafEntries.length ∧
      BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure) ∧
      BTreeZipper.HeightWf 0 (z.map BTreeZipPtrFrame.toPure) ∧
      (if z.isEmpty then BTreeLenWf true (.leaf leafEntries)
       else BTreeLenWf false (.leaf leafEntries)) ∧
      oldTree.size < 2 ^ 63 ∧
      (∀ bs k', keyHeap bs k' ⊢ ⌜rawKeyNoNiche bs⌝) ∧
      BTreeNonEmptyInsert24x32Budget allocOps.canAlloc allocOps.allocStep (z.length + 1) b0⌝ ∗
    RustBTreeVacantEntryAt entryPtr keyBs mapPtr leafPtr 0 idx ∗
    keyHeap keyBs k ∗
    ptsTo valPtr .full valBs ∗
    valHeap valBs v ∗
    ptsToUninit sretPtr 32 ∗
    ptsToU64 mapPtr .full rootPtr ∗
    ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 z.length) ∗
    ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 oldTree.size) ∗
    BTreeNodeOwnKV allocOps.block btreeLayout24x32 keyHeap valHeap
      leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) (.leaf leafEntries) ∗
    BTreeZipSegOwnKV allocOps.block btreeLayout24x32 keyHeap valHeap
      leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) rootPtr 0#64 none z ∗
    allocOps.pool b0
  post := fun _ _ =>
    let oldTree := BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf leafEntries)
    let preFlat := BTreeZipper.leftToList (z.map BTreeZipPtrFrame.toPure) ++ leafEntries.take idx
    let postFlat := leafEntries.drop idx ++ BTreeZipper.rightToList (z.map BTreeZipPtrFrame.toPure)
    RustBTreeVacantEntryAt entryPtr keyBs mapPtr leafPtr 0 idx ∗
    ptsTo valPtr .full valBs ∗
    BTreeMap24x32VacantInsertFocusPost allocOps keyHeap valHeap
      mapPtr sretPtr oldTree.size oldTree.nodeCount 0 (z.length + 2) preFlat postFlat k v b0

/-- V2 `CallSpec` (`CallSig.sret 2`) counterpart of `btreeMap24x32VacantInsertNonEmptySpec`. -/
@[expose] def btreeMap24x32VacantInsertNonEmptyCallSpec {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (entryPtr valPtr sretPtr mapPtr rootPtr leafPtr : BitVec 64)
    (keyBs valBs : List (BitVec 8))
    (leafEntries : List (K × V)) (z : List (BTreeZipPtrFrame K V))
    (idx : Nat) (k : K) (v : V) (b0 : B) : CallSpec :=
  CallSpec.ofAbiSpec (.sret 2 (btreeMap24x32VacantInsertStackNeed allocOps))
    (btreeMap24x32VacantInsertNonEmptySpec allocOps keyHeap valHeap
      entryPtr valPtr sretPtr mapPtr rootPtr leafPtr keyBs valBs leafEntries z idx k v b0)

/-! ## 3. Family 2: `BTreeMap<String, V>::insert` (`352` B frame, `x0, x1, x2, sret x8`) -/

/-- Sign-exact AAPCS64 `AbiSpec` for libc `memcmp(p1, p2, n) -> i32`, preserving both byte slices
    and relating `w0`'s sign to `lexBytesCmp bs1 bs2`. -/
@[expose] def btreeMemcmpSpec (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (bs1 bs2 : List (BitVec 8)) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = p1 ∧ rb.x1 = p2 ∧ rb.x2.toNat = bs1.length ∧
      bs1.length = bs2.length ∧ bs1.length < 2 ^ 63 ∧
      p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64⌝ ∗
    ptsTo p1 dq1 bs1 ∗
    ptsTo p2 dq2 bs2
  post := fun _ rb' =>
    let w0 := rb'.x0.truncate 32
    ⌜(w0 = 0#32 ↔ bs1 = bs2) ∧
      (w0.toInt < 0 ↔ lexBytesCmp bs1 bs2 = .lt) ∧
      (0 < w0.toInt ↔ lexBytesCmp bs1 bs2 = .gt)⌝ ∗
    ptsTo p1 dq1 bs1 ∗
    ptsTo p2 dq2 bs2

/-- V2 `CallSpec` counterpart of `btreeMemcmpSpec`. -/
@[expose] def btreeMemcmpCallSpec (dq1 dq2 : Dfrac)
    (bs1 bs2 : List (BitVec 8)) (stackNeed : Nat := 0) : CallSpec :=
  CallSpec.fn3 stackNeed
    (pre := fun p1 p2 n =>
      ⌜n.toNat = bs1.length ∧ bs1.length = bs2.length ∧ bs1.length < 2 ^ 63 ∧
        p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64⌝ ∗
      ptsTo p1 dq1 bs1 ∗
      ptsTo p2 dq2 bs2)
    (post := fun p1 p2 _ ret0 =>
      let w0 := ret0.truncate 32
      ⌜(w0 = 0#32 ↔ bs1 = bs2) ∧
        (w0.toInt < 0 ↔ lexBytesCmp bs1 bs2 = .lt) ∧
        (0 < w0.toInt ↔ lexBytesCmp bs1 bs2 = .gt)⌝ ∗
      ptsTo p1 dq1 bs1 ∗
      ptsTo p2 dq2 bs2)

/-- Capability bundle for libc `memcmp(p1, p2, n) -> i32` used during `String` key search in
    `BTreeMap<String, V>::insert`. -/
structure BTreeMemcmpOps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [ctx_persistent : SepPersistent Ctx]
  memcmpSym : TargetRef
  memcmpStackNeed : Nat
  memcmp_ok : ∀ (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)),
    AbiCallOk onExit (pl.resolveTarget memcmpSym 0) Ctx
      (btreeMemcmpSpec p1 p2 dq1 dq2 bs1 bs2 memcmpStackNeed)

attribute [instance] BTreeMemcmpOps.ctx_persistent

theorem BTreeMemcmpOps.memcmp_fnSpecAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : BTreeMemcmpOps onExit pl) (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (bs1 bs2 : List (BitVec 8)) :
    ops.Ctx ⊢ FnSpecAt onExit (pl.resolveTarget ops.memcmpSym 0)
      (CallSpec.ofAbiSpec (.c 3 1 ops.memcmpStackNeed)
        (btreeMemcmpSpec p1 p2 dq1 dq2 bs1 bs2 ops.memcmpStackNeed)) :=
  fnSpecAt_of_abiCallOk_c 3 1 (ops.memcmp_ok p1 p2 dq1 dq2 bs1 bs2)

theorem BTreeMemcmpOps.memcmp_callSpec_fnSpecAt {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeMemcmpOps onExit pl)
    (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    ops.Ctx ⊢ FnSpecAt onExit (pl.resolveTarget ops.memcmpSym 0)
      (btreeMemcmpCallSpec dq1 dq2 bs1 bs2 ops.memcmpStackNeed) := by
  refine fnSpecAt_of_abiCallOk ?_
  intro rb cap hsp hcap
  have hok := ops.memcmp_ok rb.x0 rb.x1 dq1 dq2 bs1 bs2 rb cap hsp hcap
  refine Reaches.conseq ?_ ?_ hok
  · refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
    dsimp only [CallSpec.toAbiSpec, btreeMemcmpCallSpec, CallSpec.fn3, btreeMemcmpSpec,
      CallSig.c, CallSig.readArgs, RegLoc.gprs, RegLoc.read, readGpr8, List.map,
      CallSpec.a64, AbiVal.as64, List.getD]
    refine pure_sepConj_elim_left fun ⟨hlen, heq, hlt, hp1, hp2⟩ => ?_
    exact pure_sepConj_intro_left ⟨rfl, rfl, hlen, heq, hlt, hp1, hp2⟩ Entails.rfl
  · intro pc'
    refine pure_sepConj_elim_left fun hpc => pure_sepConj_intro_left hpc ?_
    refine sepExists_elim fun rb' => ?_
    refine Entails.trans ?_ (sepExists_intro _ rb')
    refine pure_sepConj_elim_left fun hcs => pure_sepConj_intro_left hcs ?_
    refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)
    dsimp only [CallSpec.toAbiSpec, btreeMemcmpCallSpec, CallSpec.fn3, btreeMemcmpSpec,
      CallSig.c, CallSig.readArgs, CallSig.readRets, RegLoc.gprs, RegLoc.read, readGpr8,
      List.map, CallSpec.a64, AbiVal.as64, List.getD]
    exact Entails.rfl

/-- Rebind `BTreeMemcmpOps` to another `LinkPlacement` and target resolving to the same address. -/
@[expose] def BTreeMemcmpOps.rebind {onExit : ProcessOutcome → Prop}
    {pl pl' : LinkPlacement} (ops : BTreeMemcmpOps onExit pl)
    (memcmpSym' : TargetRef)
    (hmc : pl'.resolveTarget memcmpSym' 0 = pl.resolveTarget ops.memcmpSym 0) :
    BTreeMemcmpOps onExit pl' where
  Ctx := ops.Ctx
  ctx_persistent := ops.ctx_persistent
  memcmpSym := memcmpSym'
  memcmpStackNeed := ops.memcmpStackNeed
  memcmp_ok p1 p2 dq1 dq2 bs1 bs2 := by rw [hmc]; exact ops.memcmp_ok p1 p2 dq1 dq2 bs1 bs2

/-- Align-`1` `__rust_dealloc(ptr, cap, 1)` specification used when `BTreeMap<String, V>::insert`
    drops a duplicate `String` key buffer (`x2 = 1#64`). -/
@[expose] def btreeStrDeallocSpec {B : Type} (pool : B → SepProp)
    (block : BitVec 64 → Nat → SepProp) (deallocStep : B → Nat → B → Prop)
    (b : B) (ptr : BitVec 64) (req : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ rb.x1 = BitVec.ofNat 64 req ∧ rb.x2 = 1#64 ∧ 1 ≤ req⌝ ∗
    ptsToUninit ptr req ∗ block ptr req ∗ pool b
  post := fun _ _ =>
    ∃ₛ b' : B, ⌜deallocStep b req b'⌝ ∗ pool b'

/-- V2 `CallSpec` counterpart of `btreeStrDeallocSpec`. -/
@[expose] def btreeStrDeallocCallSpec {B : Type} (pool : B → SepProp)
    (block : BitVec 64 → Nat → SepProp) (deallocStep : B → Nat → B → Prop)
    (b : B) (ptr : BitVec 64) (req : Nat) (stackNeed : Nat := 0) : CallSpec :=
  CallSpec.fn3_void stackNeed
    (pre := fun x0 x1 x2 =>
      ⌜x0 = ptr ∧ x1 = BitVec.ofNat 64 req ∧ x2 = 1#64 ∧ 1 ≤ req⌝ ∗
      ptsToUninit ptr req ∗ block ptr req ∗ pool b)
    (post := fun _ _ _ => ∃ₛ b' : B, ⌜deallocStep b req b'⌝ ∗ pool b')

/-- Align-`1` deallocation capability bundle for dropping duplicate `String` key buffers inside
    `BTreeMap<String, V>::insert`. -/
structure BTreeStrDeallocOps (B : Type) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) where
  Ctx : SepProp
  [ctx_persistent : SepPersistent Ctx]
  pool : B → SepProp
  block : BitVec 64 → Nat → SepProp
  deallocStep : B → Nat → B → Prop
  deallocSym : TargetRef
  deallocStackNeed : Nat
  rust_dealloc_ok : ∀ (b : B) (ptr : BitVec 64) (sz : Nat), 1 ≤ sz →
    AbiCallOk onExit (pl.resolveTarget deallocSym 0) Ctx
      (btreeStrDeallocSpec pool block deallocStep b ptr sz deallocStackNeed)

attribute [instance] BTreeStrDeallocOps.ctx_persistent

theorem BTreeStrDeallocOps.rust_dealloc_fnSpecAt {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeStrDeallocOps B onExit pl)
    (b : B) (ptr : BitVec 64) (sz : Nat) (hsz : 1 ≤ sz) :
    ops.Ctx ⊢ FnSpecAt onExit (pl.resolveTarget ops.deallocSym 0)
      (btreeStrDeallocCallSpec ops.pool ops.block ops.deallocStep b ptr sz ops.deallocStackNeed) :=
  fnSpecAt_of_abiCallOk <| (ops.rust_dealloc_ok b ptr sz hsz).conseq
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)

/-- Turnkey constructor for `BTreeStrDeallocOps` from `RawVecDeallocOps`. -/
@[expose] def BTreeStrDeallocOps.ofRawVecDeallocOps {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecDeallocOps B onExit pl) :
    BTreeStrDeallocOps B onExit pl where
  Ctx := ops.Ctx
  ctx_persistent := ops.ctx_persistent
  pool := ops.Heap
  block := ops.Block
  deallocStep b sz b' := b' = ops.afterDealloc b sz
  deallocSym := ops.deallocTarget
  deallocStackNeed := ops.deallocStackNeed
  rust_dealloc_ok b ptr sz hsz := by
    have hpow1 : Pure.IsPow2Align16 1 := by unfold Pure.IsPow2Align16; decide
    have hpos : 0 < sz := by omega
    refine AbiCallOk.conseq
      (spec := rustDeallocPoolSpec ops.Heap ops.Block ops.deallocStackNeed ops.afterDealloc b ptr sz 1)
      (Nat.le_refl _) ?_ ?_ (ops.rust_dealloc_ok b ptr sz 1 hpos hpow1 hsz)
    · intro rb
      simp only [btreeStrDeallocSpec, rustDeallocPoolSpec]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, _⟩ => ?_
      exact pure_sepConj_intro_left ⟨hx0, hx1, hx2, hpos, hpow1, hsz⟩ Entails.rfl
    · intro _ _
      simp only [btreeStrDeallocSpec, rustDeallocPoolSpec]
      exact Entails.trans (pure_sepConj_intro_left rfl Entails.rfl)
        (sepExists_intro (fun b' => ⌜b' = ops.afterDealloc b sz⌝ ∗ ops.Heap b') (ops.afterDealloc b sz))

/-- Turnkey constructor for `BTreeStrDeallocOps` from `AlignedRawVecPoolOps`. -/
@[expose] def BTreeStrDeallocOps.ofAlignedRawVecPoolOps {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : AlignedRawVecPoolOps B onExit pl) :
    BTreeStrDeallocOps B onExit pl where
  Ctx := ops.Ctx
  ctx_persistent := ops.ctx_persistent
  pool := ops.Heap
  block := ops.Block
  deallocStep b sz b' := b' = ops.afterDealloc b sz
  deallocSym := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false
  deallocStackNeed := ops.deallocStackNeed
  rust_dealloc_ok b ptr sz hsz := by
    have hpow1 : IsPow2Align 1 := by decide
    have hpos : 0 < sz := by omega
    have hres : pl.resolveTarget (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) 0 =
        pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" := by
      simp [LinkPlacement.resolveTarget]
    rw [hres]
    refine AbiCallOk.conseq
      (spec := rustDeallocAlignedPoolSpec ops.Heap ops.Block ops.deallocStackNeed ops.afterDealloc b ptr sz 1)
      (Nat.le_refl _) ?_ ?_ (ops.rust_dealloc_ok b ptr sz 1 hpos hpow1 hsz)
    · intro rb
      simp only [btreeStrDeallocSpec, rustDeallocAlignedPoolSpec]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, _⟩ => ?_
      exact pure_sepConj_intro_left ⟨hx0, hx1, hx2, hpos, hpow1, hsz⟩ Entails.rfl
    · intro _ _
      simp only [btreeStrDeallocSpec, rustDeallocAlignedPoolSpec]
      exact Entails.trans (pure_sepConj_intro_left rfl Entails.rfl)
        (sepExists_intro (fun b' => ⌜b' = ops.afterDealloc b sz⌝ ∗ ops.Heap b') (ops.afterDealloc b sz))

/-- Rebind `BTreeStrDeallocOps` to another `LinkPlacement` and target resolving to the same
    address. -/
@[expose] def BTreeStrDeallocOps.rebind {B : Type} {onExit : ProcessOutcome → Prop}
    {pl pl' : LinkPlacement} (ops : BTreeStrDeallocOps B onExit pl)
    (deallocSym' : TargetRef)
    (hde : pl'.resolveTarget deallocSym' 0 = pl.resolveTarget ops.deallocSym 0) :
    BTreeStrDeallocOps B onExit pl' where
  Ctx := ops.Ctx
  ctx_persistent := ops.ctx_persistent
  pool := ops.pool
  block := ops.block
  deallocStep := ops.deallocStep
  deallocSym := deallocSym'
  deallocStackNeed := ops.deallocStackNeed
  rust_dealloc_ok b ptr sz hsz := by rw [hde]; exact ops.rust_dealloc_ok b ptr sz hsz

/-- Out-of-line heap representation for a `24`-byte Rust `String` (`cap @ +0`, `ptr @ +8`,
    `len @ +16`), parameterized by the allocator block predicate `strBlock`. -/
@[expose] def rustStringKeyHeap (strBlock : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (k : List (BitVec 8)) : SepProp :=
  ∃ₛ (cap ptr len : BitVec 64),
    ⌜bs = AsmCore.leBytes64 cap ++ AsmCore.leBytes64 ptr ++ AsmCore.leBytes64 len ∧
      len.toNat = k.length ∧ len.toNat ≤ cap.toNat ∧ cap.toNat < 2 ^ 63 ∧
      (cap.toNat > 0 → ptr ≠ 0#64 ∧ ptr.toNat + cap.toNat ≤ 2 ^ 64)⌝ ∗
    (if cap = 0#64 then emp
     else ptsTo ptr .full k ∗ ptsToUninit (ptr + len) (cap.toNat - len.toNat) ∗
          strBlock ptr cap.toNat)

/-- Every `rustStringKeyHeap` value has `cap < 2 ^ 63`, hence satisfies `rawKeyNoNiche`. -/
theorem rustStringKeyHeap_noNiche (strBlock : BitVec 64 → Nat → SepProp)
    (bs k : List (BitVec 8)) :
    rustStringKeyHeap strBlock bs k ⊢ ⌜rawKeyNoNiche bs⌝ := by
  unfold rustStringKeyHeap
  refine sepExists_elim fun cap => sepExists_elim fun ptr => sepExists_elim fun len =>
    pure_sepConj_elim_left fun ⟨hbs, _, _, hcap, _⟩ => ?_
  have hnn : rawKeyNoNiche bs := by
    rw [hbs, List.append_assoc]
    exact rawKeyNoNiche_of_u64_lt_pow63 (by simp [AsmCore.leBytes64]) hcap
  exact pure_intro hnn

/-- `32`-byte `Option<V>` written to `sret` (`x8`) by `BTreeMap<String, V>::insert`:
    - `none`: writes `0xff#8` discriminant at `sretPtr` and leaves `[+1 .. +32)` uninitialized;
    - `some v`: writes the `32`-byte moved old value via `relocRep 32 valHeap sretPtr v`. -/
@[expose] def RustOptionVal32At {V : Type} (valHeap : List (BitVec 8) → V → SepProp)
    (sretPtr : BitVec 64) : Option V → SepProp
  | none => ptsTo sretPtr .full [0xff#8] ∗ ptsToUninit (sretPtr + 1#64) 31
  | some v => relocRep 32 valHeap sretPtr v

theorem rustOptionVal32At_none_to_uninit {V : Type}
    (valHeap : List (BitVec 8) → V → SepProp) (sretPtr : BitVec 64) :
    RustOptionVal32At valHeap sretPtr none ⊢ |==> ptsToUninit sretPtr 32 := by
  unfold RustOptionVal32At
  have h1 : ptsTo sretPtr .full [0xff#8] ⊢ |==> ptsToUninit sretPtr 1 :=
    ptsTo_uninit_of_full sretPtr [0xff#8]
  refine Entails.trans (sepConj_mono h1 Entails.rfl) (Entails.trans (bupd_frame_r _ _) ?_)
  exact bupd_mono (Entails.of_eq (by
    rw [show sretPtr + 1#64 = sretPtr + BitVec.ofNat 64 1 by bv_omega,
        ← ptsToUninit_split sretPtr 1 31 (by omega)]))

/-- Combined pool transition for `BTreeMap<String, V>::insert`: either `n` `24x32` node
    allocations (including `0` when inserting into a non-full leaf or overwriting with a
    zero-capacity duplicate `String`) or one align-`1` deallocation of a non-empty duplicate
    `String` key buffer. -/
@[expose] def BTreeMap24x32InsertReach {B : Type}
    (allocStep : B → Nat → B → Prop) (strDeallocStep : B → Nat → B → Prop)
    (b0 b' : B) : Prop :=
  (∃ n, BTreeAllocReach24x32 allocStep b0 b' n) ∨
  (∃ cap, 1 ≤ cap ∧ strDeallocStep b0 cap b')

theorem BTreeMap24x32InsertReach.refl {B : Type}
    {allocStep strDeallocStep : B → Nat → B → Prop} (b : B) :
    BTreeMap24x32InsertReach allocStep strDeallocStep b b :=
  .inl ⟨0, .refl b⟩

theorem BTreeMap24x32InsertReach.ofAlloc {B : Type}
    {allocStep strDeallocStep : B → Nat → B → Prop} {b0 b' : B} {n : Nat}
    (h : BTreeAllocReach24x32 allocStep b0 b' n) :
    BTreeMap24x32InsertReach allocStep strDeallocStep b0 b' :=
  .inl ⟨n, h⟩

theorem BTreeMap24x32InsertReach.ofDealloc {B : Type}
    {allocStep strDeallocStep : B → Nat → B → Prop} {b0 b' : B} {cap : Nat}
    (hcap : 1 ≤ cap) (h : strDeallocStep b0 cap b') :
    BTreeMap24x32InsertReach allocStep strDeallocStep b0 b' :=
  .inr ⟨cap, hcap, h⟩

/-- Exact stack requirement of `BTreeMap<String, V>::insert` (`352` B frame + max callee stack). -/
@[expose] def btreeMap24x32InsertStackNeed {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl) : Nat :=
  352 + Nat.max allocOps.allocStackNeed
    (Nat.max strDeallocOps.deallocStackNeed memcmpOps.memcmpStackNeed)

/-- Postcondition for `BTreeMap<String, V>::insert`: updates `mapPtr` to `root'` with
    `root'.toList = insertListSorted lexBytesOrder root.toList k v`, writes the displaced
    `Option<V>` to `sretPtr`, returns raw ownership of the moved-from `keyPtr` (`24` B) and
    `valPtr` (`32` B) stack slots, and threads the shared allocator pool via
    `BTreeMap24x32InsertReach`. -/
@[expose] def btreeMap24x32InsertPost {V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (valHeap : List (BitVec 8) → V → SepProp)
    (mapPtr keyPtr valPtr sretPtr : BitVec 64)
    (root : BTreeRoot (List (BitVec 8)) V)
    (k : List (BitVec 8)) (v : V) (b0 : B) : SepProp :=
  ∃ₛ (root' : BTreeRoot (List (BitVec 8)) V) (b' : B),
    ⌜BTreeRootInv lexBytesOrder root' ∧
      root'.toList = insertListSorted lexBytesOrder root.toList k v ∧
      root'.size = (if (lookupList lexBytesOrder root.toList k).isSome
                    then root.size else root.size + 1) ∧
      BTreeMap24x32InsertReach allocOps.allocStep strDeallocOps.deallocStep b0 b'⌝ ∗
    RustBTreeAt allocOps.block btreeLayout24x32 lexBytesOrder
      (relocRep 24 (rustStringKeyHeap strDeallocOps.block)) (relocRep 32 valHeap)
      mapPtr root' ∗
    RustOptionVal32At valHeap sretPtr (lookupList lexBytesOrder root.toList k) ∗
    (∃ₛ kRaw : List (BitVec 8), ⌜kRaw.length = 24⌝ ∗ ptsTo keyPtr .full kRaw) ∗
    (∃ₛ vRaw : List (BitVec 8), ⌜vRaw.length = 32⌝ ∗ ptsTo valPtr .full vRaw) ∗
    allocOps.pool b'

/-- AAPCS64 `AbiSpec` for `BTreeMap<String, V>::insert(&mut self, key: String, val: V) ->
    Option<V>` (`x0 = mapPtr, x1 = keyPtr, x2 = valPtr, x8 = sretPtr`). -/
@[expose] def btreeMap24x32InsertSpec {V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (valHeap : List (BitVec 8) → V → SepProp)
    (mapPtr keyPtr valPtr sretPtr : BitVec 64)
    (root : BTreeRoot (List (BitVec 8)) V)
    (k : List (BitVec 8)) (v : V) (b0 : B) : AbiSpec where
  stackNeed := btreeMap24x32InsertStackNeed allocOps strDeallocOps memcmpOps
  pre := fun rb =>
    ⌜rb.x0 = mapPtr ∧ rb.x1 = keyPtr ∧ rb.x2 = valPtr ∧ rb.x8 = sretPtr ∧
      strDeallocOps.pool = allocOps.pool ∧
      root.size < 2 ^ 63 ∧
      BTreeInsert24x32Budget allocOps.canAlloc allocOps.allocStep b0 root⌝ ∗
    RustBTreeAt allocOps.block btreeLayout24x32 lexBytesOrder
      (relocRep 24 (rustStringKeyHeap strDeallocOps.block)) (relocRep 32 valHeap)
      mapPtr root ∗
    relocRep 24 (rustStringKeyHeap strDeallocOps.block) keyPtr k ∗
    relocRep 32 valHeap valPtr v ∗
    ptsToUninit sretPtr 32 ∗
    allocOps.pool b0
  post := fun _ _ =>
    btreeMap24x32InsertPost allocOps strDeallocOps valHeap
      mapPtr keyPtr valPtr sretPtr root k v b0

/-- V2 `CallSpec` (`CallSig.sret 3`) counterpart of `btreeMap24x32InsertSpec`. -/
@[expose] def btreeMap24x32InsertCallSpec {V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (valHeap : List (BitVec 8) → V → SepProp)
    (mapPtr keyPtr valPtr sretPtr : BitVec 64)
    (root : BTreeRoot (List (BitVec 8)) V)
    (k : List (BitVec 8)) (v : V) (b0 : B) : CallSpec :=
  CallSpec.ofAbiSpec (.sret 3 (btreeMap24x32InsertStackNeed allocOps strDeallocOps memcmpOps))
    (btreeMap24x32InsertSpec allocOps strDeallocOps memcmpOps valHeap
      mapPtr keyPtr valPtr sretPtr root k v b0)

/-! ## 4. Family 3: `BTreeMap<K, V>::clone_subtree` (`288` B frame per level, `x0, x1, sret x8`) -/

/-- Atomic pool operations executed in exact program order by `clone_subtree` on a `24x32` tree. -/
inductive BTreeCloneOp (K V : Type) where
  | allocNode (sz : Nat)
  | cloneKey (k : K)
  | cloneVal (v : V)

mutual
/-- Exact program-order sequence of pool operations performed by `clone_subtree` on `node`. -/
@[expose] def btreeClone24x32Ops {K V : Type} : BTreeNode K V → List (BTreeCloneOp K V)
  | .leaf es => .allocNode btree24x32LeafSize :: btreeClone24x32LeafEntriesOps es
  | .internal _ [] => [.allocNode btree24x32IntSize]
  | .internal es (c0 :: cs) =>
      btreeClone24x32Ops c0 ++ .allocNode btree24x32IntSize :: btreeClone24x32IntTailOps es cs

/-- Program-order sequence of `(keyClone, valClone)` pairs for a leaf node's entries. -/
@[expose] def btreeClone24x32LeafEntriesOps {K V : Type} :
    List (K × V) → List (BTreeCloneOp K V)
  | [] => []
  | (k, v) :: rest => .cloneKey k :: .cloneVal v :: btreeClone24x32LeafEntriesOps rest

/-- Program-order sequence of `(keyClone, valClone, cloneChild)` triples for an internal node's
    entries and trailing children `cs` (after `c0`). -/
@[expose] def btreeClone24x32IntTailOps {K V : Type} :
    List (K × V) → List (BTreeNode K V) → List (BTreeCloneOp K V)
  | (k, v) :: es, c :: cs =>
      .cloneKey k :: .cloneVal v :: (btreeClone24x32Ops c ++ btreeClone24x32IntTailOps es cs)
  | _, _ => []
end

@[simp] theorem btreeClone24x32Ops_leaf {K V : Type} (es : List (K × V)) :
    btreeClone24x32Ops (.leaf es) =
      .allocNode btree24x32LeafSize :: btreeClone24x32LeafEntriesOps es := rfl

@[simp] theorem btreeClone24x32Ops_internal_cons {K V : Type} (es : List (K × V))
    (c0 : BTreeNode K V) (cs : List (BTreeNode K V)) :
    btreeClone24x32Ops (.internal es (c0 :: cs)) =
      btreeClone24x32Ops c0 ++ .allocNode btree24x32IntSize :: btreeClone24x32IntTailOps es cs := rfl

@[simp] theorem btreeClone24x32LeafEntriesOps_nil {K V : Type} :
    btreeClone24x32LeafEntriesOps ([] : List (K × V)) = [] := rfl

@[simp] theorem btreeClone24x32LeafEntriesOps_cons {K V : Type} (k : K) (v : V)
    (rest : List (K × V)) :
    btreeClone24x32LeafEntriesOps ((k, v) :: rest) =
      .cloneKey k :: .cloneVal v :: btreeClone24x32LeafEntriesOps rest := rfl

@[simp] theorem btreeClone24x32IntTailOps_nil_left {K V : Type} (cs : List (BTreeNode K V)) :
    btreeClone24x32IntTailOps ([] : List (K × V)) cs = [] := by
  cases cs <;> rfl

@[simp] theorem btreeClone24x32IntTailOps_cons {K V : Type} (k : K) (v : V)
    (es : List (K × V)) (c : BTreeNode K V) (cs : List (BTreeNode K V)) :
    btreeClone24x32IntTailOps ((k, v) :: es) (c :: cs) =
      .cloneKey k :: .cloneVal v :: (btreeClone24x32Ops c ++ btreeClone24x32IntTailOps es cs) := rfl

theorem btreeClone24x32LeafEntriesOps_append {K V : Type} :
    ∀ (xs ys : List (K × V)),
      btreeClone24x32LeafEntriesOps (xs ++ ys) =
        btreeClone24x32LeafEntriesOps xs ++ btreeClone24x32LeafEntriesOps ys
  | [], _ => rfl
  | (k, v) :: xs, ys => by
      simp only [List.cons_append, btreeClone24x32LeafEntriesOps_cons,
        btreeClone24x32LeafEntriesOps_append xs ys]

theorem btreeClone24x32IntTailOps_append {K V : Type} :
    ∀ (es1 es2 : List (K × V)) (cs1 cs2 : List (BTreeNode K V)),
      es1.length = cs1.length →
      btreeClone24x32IntTailOps (es1 ++ es2) (cs1 ++ cs2) =
        btreeClone24x32IntTailOps es1 cs1 ++ btreeClone24x32IntTailOps es2 cs2
  | [], _, [], _, _ => rfl
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h
  | (k, v) :: es1, es2, c :: cs1, cs2, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.cons_append, btreeClone24x32IntTailOps_cons,
        btreeClone24x32IntTailOps_append es1 es2 cs1 cs2 h, List.append_assoc]

/-- Compositional pool budget over a sequence of `BTreeCloneOp` steps. -/
@[expose] def BTreeCloneOpBudget {K V B : Type}
    (canAlloc : B → Nat → Prop) (allocStep : B → Nat → B → Prop)
    (canCloneKey : B → K → Prop) (keyCloneStep : B → K → B → Prop)
    (canCloneVal : B → V → Prop) (valCloneStep : B → V → B → Prop) :
    List (BTreeCloneOp K V) → B → Prop
  | [], _ => True
  | .allocNode sz :: rest, b =>
      canAlloc b sz ∧ ∀ b', allocStep b sz b' →
        BTreeCloneOpBudget canAlloc allocStep canCloneKey keyCloneStep canCloneVal valCloneStep rest b'
  | .cloneKey k :: rest, b =>
      canCloneKey b k ∧ ∀ b', keyCloneStep b k b' →
        BTreeCloneOpBudget canAlloc allocStep canCloneKey keyCloneStep canCloneVal valCloneStep rest b'
  | .cloneVal v :: rest, b =>
      canCloneVal b v ∧ ∀ b', valCloneStep b v b' →
        BTreeCloneOpBudget canAlloc allocStep canCloneKey keyCloneStep canCloneVal valCloneStep rest b'

/-- Exact relational pool transition witnessing a sequence of `BTreeCloneOp` steps. -/
@[expose] def BTreeCloneOpReach {K V B : Type}
    (allocStep : B → Nat → B → Prop)
    (keyCloneStep : B → K → B → Prop)
    (valCloneStep : B → V → B → Prop) :
    List (BTreeCloneOp K V) → B → B → Prop
  | [], b0, b1 => b1 = b0
  | .allocNode sz :: rest, b0, b1 =>
      ∃ b', allocStep b0 sz b' ∧ BTreeCloneOpReach allocStep keyCloneStep valCloneStep rest b' b1
  | .cloneKey k :: rest, b0, b1 =>
      ∃ b', keyCloneStep b0 k b' ∧ BTreeCloneOpReach allocStep keyCloneStep valCloneStep rest b' b1
  | .cloneVal v :: rest, b0, b1 =>
      ∃ b', valCloneStep b0 v b' ∧ BTreeCloneOpReach allocStep keyCloneStep valCloneStep rest b' b1

theorem btreeCloneOpReach_append {K V B : Type}
    {allocStep : B → Nat → B → Prop}
    {keyCloneStep : B → K → B → Prop}
    {valCloneStep : B → V → B → Prop} :
    ∀ {xs ys : List (BTreeCloneOp K V)} {b0 b2 : B},
      BTreeCloneOpReach allocStep keyCloneStep valCloneStep (xs ++ ys) b0 b2 ↔
        ∃ b1, BTreeCloneOpReach allocStep keyCloneStep valCloneStep xs b0 b1 ∧
              BTreeCloneOpReach allocStep keyCloneStep valCloneStep ys b1 b2
  | [], _, _, _ => by
      constructor
      · intro h; exact ⟨_, rfl, h⟩
      · rintro ⟨_, rfl, h⟩; exact h
  | op :: xs, ys, _, _ => by
      cases op <;> simp only [List.cons_append, BTreeCloneOpReach] <;> constructor
      · rintro ⟨b', hs, hr⟩
        rcases (btreeCloneOpReach_append (xs := xs) (ys := ys)).mp hr with ⟨b1, h1, h2⟩
        exact ⟨b1, ⟨b', hs, h1⟩, h2⟩
      · rintro ⟨b1, ⟨b', hs, h1⟩, h2⟩
        exact ⟨b', hs, (btreeCloneOpReach_append (xs := xs) (ys := ys)).mpr ⟨b1, h1, h2⟩⟩
      · rintro ⟨b', hs, hr⟩
        rcases (btreeCloneOpReach_append (xs := xs) (ys := ys)).mp hr with ⟨b1, h1, h2⟩
        exact ⟨b1, ⟨b', hs, h1⟩, h2⟩
      · rintro ⟨b1, ⟨b', hs, h1⟩, h2⟩
        exact ⟨b', hs, (btreeCloneOpReach_append (xs := xs) (ys := ys)).mpr ⟨b1, h1, h2⟩⟩
      · rintro ⟨b', hs, hr⟩
        rcases (btreeCloneOpReach_append (xs := xs) (ys := ys)).mp hr with ⟨b1, h1, h2⟩
        exact ⟨b1, ⟨b', hs, h1⟩, h2⟩
      · rintro ⟨b1, ⟨b', hs, h1⟩, h2⟩
        exact ⟨b', hs, (btreeCloneOpReach_append (xs := xs) (ys := ys)).mpr ⟨b1, h1, h2⟩⟩

theorem btreeCloneOpBudget_append {K V B : Type}
    {canAlloc : B → Nat → Prop} {allocStep : B → Nat → B → Prop}
    {canCloneKey : B → K → Prop} {keyCloneStep : B → K → B → Prop}
    {canCloneVal : B → V → Prop} {valCloneStep : B → V → B → Prop} :
    ∀ {xs ys : List (BTreeCloneOp K V)} {b0 : B},
      BTreeCloneOpBudget canAlloc allocStep canCloneKey keyCloneStep canCloneVal valCloneStep
          (xs ++ ys) b0 ↔
        BTreeCloneOpBudget canAlloc allocStep canCloneKey keyCloneStep canCloneVal valCloneStep
          xs b0 ∧
        ∀ b1, BTreeCloneOpReach allocStep keyCloneStep valCloneStep xs b0 b1 →
          BTreeCloneOpBudget canAlloc allocStep canCloneKey keyCloneStep canCloneVal valCloneStep
            ys b1
  | [], _, _ => by simp [BTreeCloneOpBudget, BTreeCloneOpReach]
  | op :: xs, ys, _ => by
      cases op <;> simp only [List.cons_append, BTreeCloneOpBudget, BTreeCloneOpReach] <;> constructor
      · rintro ⟨hcan, hnext⟩
        refine ⟨⟨hcan, fun b' hs =>
          ((btreeCloneOpBudget_append (xs := xs) (ys := ys)).mp (hnext b' hs)).1⟩,
          fun b1 ⟨b', hs, hr⟩ =>
          ((btreeCloneOpBudget_append (xs := xs) (ys := ys)).mp (hnext b' hs)).2 b1 hr⟩
      · rintro ⟨⟨hcan, hnext⟩, hafter⟩
        exact ⟨hcan, fun b' hs =>
          (btreeCloneOpBudget_append (xs := xs) (ys := ys)).mpr
            ⟨hnext b' hs, fun b1 hr => hafter b1 ⟨b', hs, hr⟩⟩⟩
      · rintro ⟨hcan, hnext⟩
        refine ⟨⟨hcan, fun b' hs =>
          ((btreeCloneOpBudget_append (xs := xs) (ys := ys)).mp (hnext b' hs)).1⟩,
          fun b1 ⟨b', hs, hr⟩ =>
          ((btreeCloneOpBudget_append (xs := xs) (ys := ys)).mp (hnext b' hs)).2 b1 hr⟩
      · rintro ⟨⟨hcan, hnext⟩, hafter⟩
        exact ⟨hcan, fun b' hs =>
          (btreeCloneOpBudget_append (xs := xs) (ys := ys)).mpr
            ⟨hnext b' hs, fun b1 hr => hafter b1 ⟨b', hs, hr⟩⟩⟩
      · rintro ⟨hcan, hnext⟩
        refine ⟨⟨hcan, fun b' hs =>
          ((btreeCloneOpBudget_append (xs := xs) (ys := ys)).mp (hnext b' hs)).1⟩,
          fun b1 ⟨b', hs, hr⟩ =>
          ((btreeCloneOpBudget_append (xs := xs) (ys := ys)).mp (hnext b' hs)).2 b1 hr⟩
      · rintro ⟨⟨hcan, hnext⟩, hafter⟩
        exact ⟨hcan, fun b' hs =>
          (btreeCloneOpBudget_append (xs := xs) (ys := ys)).mpr
            ⟨hnext b' hs, fun b1 hr => hafter b1 ⟨b', hs, hr⟩⟩⟩

/-- Compositional pool budget sufficient to clone `node` via `BTreeMap<K, V>::clone_subtree`. -/
@[expose] def BTreeClone24x32Budget {K V B : Type}
    (canAlloc : B → Nat → Prop) (allocStep : B → Nat → B → Prop)
    (canCloneKey : B → K → Prop) (keyCloneStep : B → K → B → Prop)
    (canCloneVal : B → V → Prop) (valCloneStep : B → V → B → Prop)
    (b0 : B) (node : BTreeNode K V) : Prop :=
  BTreeCloneOpBudget canAlloc allocStep canCloneKey keyCloneStep canCloneVal valCloneStep
    (btreeClone24x32Ops node) b0

/-- Compositional pool reachability witnessed by `BTreeMap<K, V>::clone_subtree` on `node`. -/
@[expose] def BTreeClone24x32Reach {K V B : Type}
    (allocStep : B → Nat → B → Prop)
    (keyCloneStep : B → K → B → Prop)
    (valCloneStep : B → V → B → Prop)
    (b0 : B) (node : BTreeNode K V) (b1 : B) : Prop :=
  BTreeCloneOpReach allocStep keyCloneStep valCloneStep (btreeClone24x32Ops node) b0 b1

theorem btreeCloneOpBudget_of_always {K V B : Type}
    {canAlloc : B → Nat → Prop} {allocStep : B → Nat → B → Prop}
    {canCloneKey : B → K → Prop} {keyCloneStep : B → K → B → Prop}
    {canCloneVal : B → V → Prop} {valCloneStep : B → V → B → Prop}
    (hAlloc : ∀ b sz, (sz = btree24x32LeafSize ∨ sz = btree24x32IntSize) → canAlloc b sz)
    (hKey : ∀ b k, canCloneKey b k) (hVal : ∀ b v, canCloneVal b v) :
    ∀ (ops : List (BTreeCloneOp K V)) (b : B),
      (∀ sz, .allocNode sz ∈ ops → sz = btree24x32LeafSize ∨ sz = btree24x32IntSize) →
      BTreeCloneOpBudget canAlloc allocStep canCloneKey keyCloneStep canCloneVal valCloneStep ops b
  | [], _, _ => trivial
  | .allocNode sz :: rest, b, hmem =>
      ⟨hAlloc b sz (hmem sz List.mem_cons_self), fun b' _ =>
        btreeCloneOpBudget_of_always hAlloc hKey hVal rest b'
          (fun s hs => hmem s (List.mem_cons_of_mem _ hs))⟩
  | .cloneKey k :: rest, b, hmem =>
      ⟨hKey b k, fun b' _ =>
        btreeCloneOpBudget_of_always hAlloc hKey hVal rest b'
          (fun s hs => hmem s (List.mem_cons_of_mem _ hs))⟩
  | .cloneVal v :: rest, b, hmem =>
      ⟨hVal b v, fun b' _ =>
        btreeCloneOpBudget_of_always hAlloc hKey hVal rest b'
          (fun s hs => hmem s (List.mem_cons_of_mem _ hs))⟩

mutual
theorem btreeClone24x32Ops_alloc_sizes {K V : Type} :
    ∀ (node : BTreeNode K V) (sz : Nat),
      .allocNode sz ∈ btreeClone24x32Ops node →
      sz = btree24x32LeafSize ∨ sz = btree24x32IntSize
  | .leaf es, sz, h => by
      simp only [btreeClone24x32Ops_leaf, List.mem_cons, BTreeCloneOp.allocNode.injEq] at h
      rcases h with rfl | hrest
      · exact .inl rfl
      · exact False.elim (btreeClone24x32LeafEntriesOps_no_alloc es sz hrest)
  | .internal _ [], sz, h => by
      simp only [btreeClone24x32Ops, List.mem_singleton, BTreeCloneOp.allocNode.injEq] at h
      exact .inr h
  | .internal es (c0 :: cs), sz, h => by
      simp only [btreeClone24x32Ops_internal_cons, List.mem_append, List.mem_cons,
        BTreeCloneOp.allocNode.injEq] at h
      rcases h with h0 | rfl | hr
      · exact btreeClone24x32Ops_alloc_sizes c0 sz h0
      · exact .inr rfl
      · exact btreeClone24x32IntTailOps_alloc_sizes es cs sz hr

theorem btreeClone24x32LeafEntriesOps_no_alloc {K V : Type} :
    ∀ (es : List (K × V)) (sz : Nat),
      .allocNode sz ∈ btreeClone24x32LeafEntriesOps es → False
  | [], _, h => by simp at h
  | (_, _) :: rest, sz, h => by
      simp only [btreeClone24x32LeafEntriesOps_cons, List.mem_cons, reduceCtorEq, false_or] at h
      exact btreeClone24x32LeafEntriesOps_no_alloc rest sz h

theorem btreeClone24x32IntTailOps_alloc_sizes {K V : Type} :
    ∀ (es : List (K × V)) (cs : List (BTreeNode K V)) (sz : Nat),
      .allocNode sz ∈ btreeClone24x32IntTailOps es cs →
      sz = btree24x32LeafSize ∨ sz = btree24x32IntSize
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp [btreeClone24x32IntTailOps] at h
  | (_, _) :: es, c :: cs, sz, h => by
      simp only [btreeClone24x32IntTailOps_cons, List.mem_cons, List.mem_append,
        reduceCtorEq, false_or] at h
      rcases h with hc | hr
      · exact btreeClone24x32Ops_alloc_sizes c sz hc
      · exact btreeClone24x32IntTailOps_alloc_sizes es cs sz hr
end

theorem BTreeClone24x32Budget.of_always {K V B : Type}
    {canAlloc : B → Nat → Prop} {allocStep : B → Nat → B → Prop}
    {canCloneKey : B → K → Prop} {keyCloneStep : B → K → B → Prop}
    {canCloneVal : B → V → Prop} {valCloneStep : B → V → B → Prop}
    (hAlloc : ∀ b sz, (sz = btree24x32LeafSize ∨ sz = btree24x32IntSize) → canAlloc b sz)
    (hKey : ∀ b k, canCloneKey b k) (hVal : ∀ b v, canCloneVal b v)
    (b0 : B) (node : BTreeNode K V) :
    BTreeClone24x32Budget canAlloc allocStep canCloneKey keyCloneStep canCloneVal valCloneStep
      b0 node :=
  btreeCloneOpBudget_of_always hAlloc hKey hVal _ b0 (btreeClone24x32Ops_alloc_sizes node)

/-- AAPCS64 `AbiSpec` for the `24`-byte key-clone callback (`x0 = srcKeyPtr, x8 = dstKeyPtr`). -/
@[expose] def btreeKeyClone24Spec {K B : Type}
    (pool : B → SepProp) (keyHeap : List (BitVec 8) → K → SepProp)
    (keyCloneStep : B → K → B → Prop) (stackNeed : Nat)
    (srcPtr dstPtr : BitVec 64) (srcBs : List (BitVec 8)) (k : K) (b : B) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = srcPtr ∧ rb.x8 = dstPtr ∧ srcBs.length = 24⌝ ∗
    ptsTo srcPtr .full srcBs ∗ keyHeap srcBs k ∗
    ptsToUninit dstPtr 24 ∗
    pool b
  post := fun _ _ =>
    ptsTo srcPtr .full srcBs ∗ keyHeap srcBs k ∗
    relocRep 24 keyHeap dstPtr k ∗
    ∃ₛ b' : B, ⌜keyCloneStep b k b'⌝ ∗ pool b'

/-- V2 `CallSpec` (`CallSig.sret 1`) counterpart of `btreeKeyClone24Spec`. -/
@[expose] def btreeKeyClone24CallSpec {K B : Type}
    (pool : B → SepProp) (keyHeap : List (BitVec 8) → K → SepProp)
    (keyCloneStep : B → K → B → Prop) (stackNeed : Nat)
    (srcPtr dstPtr : BitVec 64) (srcBs : List (BitVec 8)) (k : K) (b : B) : CallSpec :=
  CallSpec.ofAbiSpec (.sret 1 stackNeed)
    (btreeKeyClone24Spec pool keyHeap keyCloneStep stackNeed srcPtr dstPtr srcBs k b)

/-- AAPCS64 `AbiSpec` for the tag-`3` value-clone callback (`x0 = srcValPtr + 8, x8 = dst24Ptr`).
    Preserves the source `24`-byte payload and `valHeap`, writes `24` cloned bytes `dst24` to
    `dst24Ptr`, and supplies a wand reconstructing `valHeap bs' v` for any `32`-byte slot with
    `bs'[0] = 3#8` and `bs'[8..32] = dst24`. -/
@[expose] def btreeStrValClone24Spec {V B : Type}
    (pool : B → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (valCloneStep : B → V → B → Prop) (stackNeed : Nat)
    (srcValPtr dst24Ptr : BitVec 64) (srcBs : List (BitVec 8)) (v : V) (b : B) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = srcValPtr + 8#64 ∧ rb.x8 = dst24Ptr ∧
      srcBs.length = 32 ∧ srcBs.getD 0 0#8 = 3#8⌝ ∗
    ptsTo (srcValPtr + 8#64) .full (srcBs.extract 8 32) ∗
    valHeap srcBs v ∗
    ptsToUninit dst24Ptr 24 ∗
    pool b
  post := fun _ _ =>
    ptsTo (srcValPtr + 8#64) .full (srcBs.extract 8 32) ∗
    valHeap srcBs v ∗
    ∃ₛ (dst24 : List (BitVec 8)) (b' : B),
      ⌜dst24.length = 24 ∧ valCloneStep b v b'⌝ ∗
      ptsTo dst24Ptr .full dst24 ∗
      (∀ₛ (bs' : List (BitVec 8)),
        ⌜bs'.length = 32 ∧ bs'.getD 0 0#8 = 3#8 ∧ bs'.extract 8 32 = dst24⌝ -∗
        valHeap bs' v) ∗
      pool b'

/-- V2 `CallSpec` (`CallSig.sret 1`) counterpart of `btreeStrValClone24Spec`. -/
@[expose] def btreeStrValClone24CallSpec {V B : Type}
    (pool : B → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (valCloneStep : B → V → B → Prop) (stackNeed : Nat)
    (srcValPtr dst24Ptr : BitVec 64) (srcBs : List (BitVec 8)) (v : V) (b : B) : CallSpec :=
  CallSpec.ofAbiSpec (.sret 1 stackNeed)
    (btreeStrValClone24Spec pool valHeap valCloneStep stackNeed srcValPtr dst24Ptr srcBs v b)

/-- AAPCS64 `AbiSpec` for the tag-`4` value-clone callback
    (`x0 = word64OfBytesLE srcBs 16, x1 = word64OfBytesLE srcBs 24, x8 = dst24Ptr`). -/
@[expose] def btreeVecValClone24Spec {V B : Type}
    (pool : B → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (valCloneStep : B → V → B → Prop) (stackNeed : Nat)
    (dst24Ptr : BitVec 64) (srcBs : List (BitVec 8)) (v : V) (b : B) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = AsmCore.word64OfBytesLE srcBs 16 ∧
      rb.x1 = AsmCore.word64OfBytesLE srcBs 24 ∧
      rb.x8 = dst24Ptr ∧
      srcBs.length = 32 ∧ srcBs.getD 0 0#8 = 4#8⌝ ∗
    valHeap srcBs v ∗
    ptsToUninit dst24Ptr 24 ∗
    pool b
  post := fun _ _ =>
    valHeap srcBs v ∗
    ∃ₛ (dst24 : List (BitVec 8)) (b' : B),
      ⌜dst24.length = 24 ∧ valCloneStep b v b'⌝ ∗
      ptsTo dst24Ptr .full dst24 ∗
      (∀ₛ (bs' : List (BitVec 8)),
        ⌜bs'.length = 32 ∧ bs'.getD 0 0#8 = 4#8 ∧ bs'.extract 8 32 = dst24⌝ -∗
        valHeap bs' v) ∗
      pool b'

/-- V2 `CallSpec` (`CallSig.sret 2`) counterpart of `btreeVecValClone24Spec`. -/
@[expose] def btreeVecValClone24CallSpec {V B : Type}
    (pool : B → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (valCloneStep : B → V → B → Prop) (stackNeed : Nat)
    (dst24Ptr : BitVec 64) (srcBs : List (BitVec 8)) (v : V) (b : B) : CallSpec :=
  CallSpec.ofAbiSpec (.sret 2 stackNeed)
    (btreeVecValClone24Spec pool valHeap valCloneStep stackNeed dst24Ptr srcBs v b)

/-- Six-variant tagged `32`-byte value decomposition matching the exact active byte slices cloned
    by `btreeMap24x32CloneSubtreeCanonAtom`:
    - `tag = 0`: unit / discriminant-only (`bs'[0] = 0`);
    - `tag = 1`: `1`-byte payload (`bs'[0] = 1, bs'[1] = bs[1]`);
    - `tag = 2`: `16`-byte inline payload (`bs'[0] = 2, bs'[8..24] = bs[8..24]`);
    - `tag = 3`: external `strValClone(srcVal + 8, dst24)` (`bs'[8..32] = dst24`);
    - `tag = 4`: external `vecValClone([srcVal + 16], [srcVal + 24], dst24)` (`bs'[8..32] = dst24`);
    - `tag = 5`: nested `BTreeMap<K, V>` (`+8 = subRoot, +16 = subH, +24 = subLen`), empty when
      `subLen = 0` or recursively cloned via `clone_subtree` with strictly smaller `valDepth` when
      `subLen ≠ 0`. -/
structure TaggedVal32Spec {K V B : Type}
    (block : BitVec 64 → Nat → SepProp)
    (canAlloc : B → Nat → Prop) (allocStep : B → Nat → B → Prop)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (valDepth : V → Nat)
    (canCloneKey : B → K → Prop) (keyCloneStep : B → K → B → Prop)
    (canCloneVal : B → V → Prop) (valCloneStep : B → V → B → Prop) where
  valid_tag : ∀ bs v,
    valHeap bs v ⊢ ⌜bs.length = 32 ∧ (bs.getD 0 0#8).toNat ≤ 5⌝ ∗ valHeap bs v
  tag0_clone : ∀ bs v, bs.length = 32 → bs.getD 0 0#8 = 0#8 →
    valHeap bs v ⊢
      ⌜∀ b, canCloneVal b v → valCloneStep b v b⌝ ∗
      valHeap bs v ∗
      (∀ₛ bs', ⌜bs'.length = 32 ∧ bs'.getD 0 0#8 = 0#8⌝ -∗ valHeap bs' v)
  tag1_clone : ∀ bs v, bs.length = 32 → bs.getD 0 0#8 = 1#8 →
    valHeap bs v ⊢
      ⌜∀ b, canCloneVal b v → valCloneStep b v b⌝ ∗
      valHeap bs v ∗
      (∀ₛ bs', ⌜bs'.length = 32 ∧ bs'.getD 0 0#8 = 1#8 ∧
        bs'.getD 1 0#8 = bs.getD 1 0#8⌝ -∗ valHeap bs' v)
  tag2_clone : ∀ bs v, bs.length = 32 → bs.getD 0 0#8 = 2#8 →
    valHeap bs v ⊢
      ⌜∀ b, canCloneVal b v → valCloneStep b v b⌝ ∗
      valHeap bs v ∗
      (∀ₛ bs', ⌜bs'.length = 32 ∧ bs'.getD 0 0#8 = 2#8 ∧
        bs'.extract 8 24 = bs.extract 8 24⌝ -∗ valHeap bs' v)
  tag5_empty_clone : ∀ bs v, bs.length = 32 → bs.getD 0 0#8 = 5#8 →
    AsmCore.word64OfBytesLE bs 24 = 0#64 →
    valHeap bs v ⊢
      ⌜∀ b, canCloneVal b v → valCloneStep b v b⌝ ∗
      valHeap bs v ∗
      (∀ₛ bs', ⌜bs'.length = 32 ∧ bs'.getD 0 0#8 = 5#8 ∧
        AsmCore.word64OfBytesLE bs' 8 = 0#64 ∧
        AsmCore.word64OfBytesLE bs' 24 = 0#64⌝ -∗ valHeap bs' v)
  tag5_nonempty_open : ∀ bs v, bs.length = 32 → bs.getD 0 0#8 = 5#8 →
    AsmCore.word64OfBytesLE bs 24 ≠ 0#64 →
    valHeap bs v ⊢
      ∃ₛ (subNode : BTreeNode K V),
        let subRoot := AsmCore.word64OfBytesLE bs 8
        let subH := AsmCore.word64OfBytesLE bs 16
        let subLen := AsmCore.word64OfBytesLE bs 24
        ⌜subRoot ≠ 0#64 ∧
          BTreeUniformHeight subH.toNat subNode ∧
          BTreeLenWf true subNode ∧
          subNode.size = subLen.toNat ∧
          subNode.size < 2 ^ 63 ∧
          (∀ p ∈ subNode.toList, valDepth p.2 < valDepth v) ∧
          (∀ b, canCloneVal b v →
            BTreeClone24x32Budget canAlloc allocStep canCloneKey keyCloneStep
              canCloneVal valCloneStep b subNode) ∧
          (∀ b b', canCloneVal b v →
            BTreeClone24x32Reach allocStep keyCloneStep valCloneStep b subNode b' →
            valCloneStep b v b')⌝ ∗
        BTreeNodeOwnKV block btreeLayout24x32 keyHeap valHeap subRoot 0#64 none subNode ∗
        (BTreeNodeOwnKV block btreeLayout24x32 keyHeap valHeap subRoot 0#64 none subNode -∗
          valHeap bs v) ∗
        (∀ₛ (newSubRoot : BitVec 64) (newSubNode : BTreeNode K V) (bs' : List (BitVec 8)),
          ⌜newSubRoot ≠ 0#64 ∧
            BTreeSameShape subNode newSubNode ∧
            newSubNode.toList = subNode.toList ∧
            bs'.length = 32 ∧ bs'.getD 0 0#8 = 5#8 ∧
            bs'.extract 8 32 =
              AsmCore.leBytes64 newSubRoot ++ AsmCore.leBytes64 subH ++ AsmCore.leBytes64 subLen⌝ -∗
          BTreeNodeOwnKV block btreeLayout24x32 keyHeap valHeap newSubRoot 0#64 none newSubNode -∗
          valHeap bs' v)

/-- Capability bundle for `BTreeMap<K, V>::clone_subtree` (`24x32`), bundling the node allocator,
    key/string/vec clone callbacks, and `TaggedVal32Spec` value decomposition. -/
structure BTreeMap24x32CloneOps (K V B : Type) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) where
  allocOps : BTreeAllocOps B onExit pl
  Ctx : SepProp
  [ctx_persistent : SepPersistent Ctx]
  ctx_alloc : Ctx ⊢ allocOps.Ctx
  keyHeap : List (BitVec 8) → K → SepProp
  valHeap : List (BitVec 8) → V → SepProp
  valDepth : V → Nat
  canCloneKey : B → K → Prop
  keyCloneStep : B → K → B → Prop
  canCloneVal : B → V → Prop
  valCloneStep : B → V → B → Prop
  keyCloneSym : TargetRef
  keyCloneStackNeed : Nat
  keyClone_ok : ∀ (srcPtr dstPtr : BitVec 64) (srcBs : List (BitVec 8)) (k : K) (b : B),
    canCloneKey b k →
    AbiCallOk onExit (pl.resolveTarget keyCloneSym 0) Ctx
      (btreeKeyClone24Spec allocOps.pool keyHeap keyCloneStep keyCloneStackNeed
        srcPtr dstPtr srcBs k b)
  strValCloneSym : TargetRef
  strValCloneStackNeed : Nat
  strValClone_ok : ∀ (srcValPtr dst24Ptr : BitVec 64) (srcBs : List (BitVec 8)) (v : V) (b : B),
    srcBs.length = 32 → srcBs.getD 0 0#8 = 3#8 → canCloneVal b v →
    AbiCallOk onExit (pl.resolveTarget strValCloneSym 0) Ctx
      (btreeStrValClone24Spec allocOps.pool valHeap valCloneStep strValCloneStackNeed
        srcValPtr dst24Ptr srcBs v b)
  vecValCloneSym : TargetRef
  vecValCloneStackNeed : Nat
  vecValClone_ok : ∀ (dst24Ptr : BitVec 64) (srcBs : List (BitVec 8)) (v : V) (b : B),
    srcBs.length = 32 → srcBs.getD 0 0#8 = 4#8 → canCloneVal b v →
    AbiCallOk onExit (pl.resolveTarget vecValCloneSym 0) Ctx
      (btreeVecValClone24Spec allocOps.pool valHeap valCloneStep vecValCloneStackNeed
        dst24Ptr srcBs v b)
  taggedVal : TaggedVal32Spec allocOps.block allocOps.canAlloc allocOps.allocStep
    keyHeap valHeap valDepth canCloneKey keyCloneStep canCloneVal valCloneStep

attribute [instance] BTreeMap24x32CloneOps.ctx_persistent

theorem BTreeMap24x32CloneOps.keyClone_fnSpecAt {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (srcPtr dstPtr : BitVec 64) (srcBs : List (BitVec 8)) (k : K) (b : B)
    (hcan : ops.canCloneKey b k) :
    ops.Ctx ⊢ FnSpecAt onExit (pl.resolveTarget ops.keyCloneSym 0)
      (btreeKeyClone24CallSpec ops.allocOps.pool ops.keyHeap ops.keyCloneStep ops.keyCloneStackNeed
        srcPtr dstPtr srcBs k b) := by
  exact fnSpecAt_of_abiCallOk_sret 1 (ops.keyClone_ok srcPtr dstPtr srcBs k b hcan)

theorem BTreeMap24x32CloneOps.strValClone_fnSpecAt {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (srcValPtr dst24Ptr : BitVec 64) (srcBs : List (BitVec 8)) (v : V) (b : B)
    (hlen : srcBs.length = 32) (htag : srcBs.getD 0 0#8 = 3#8) (hcan : ops.canCloneVal b v) :
    ops.Ctx ⊢ FnSpecAt onExit (pl.resolveTarget ops.strValCloneSym 0)
      (btreeStrValClone24CallSpec ops.allocOps.pool ops.valHeap ops.valCloneStep
        ops.strValCloneStackNeed srcValPtr dst24Ptr srcBs v b) := by
  exact fnSpecAt_of_abiCallOk_sret 1 (ops.strValClone_ok srcValPtr dst24Ptr srcBs v b hlen htag hcan)

theorem BTreeMap24x32CloneOps.vecValClone_fnSpecAt {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (dst24Ptr : BitVec 64) (srcBs : List (BitVec 8)) (v : V) (b : B)
    (hlen : srcBs.length = 32) (htag : srcBs.getD 0 0#8 = 4#8) (hcan : ops.canCloneVal b v) :
    ops.Ctx ⊢ FnSpecAt onExit (pl.resolveTarget ops.vecValCloneSym 0)
      (btreeVecValClone24CallSpec ops.allocOps.pool ops.valHeap ops.valCloneStep
        ops.vecValCloneStackNeed dst24Ptr srcBs v b) := by
  exact fnSpecAt_of_abiCallOk_sret 2 (ops.vecValClone_ok dst24Ptr srcBs v b hlen htag hcan)

/-- Rebind `BTreeMap24x32CloneOps` to another `LinkPlacement` whose live targets resolve to the
    same addresses (e.g. canonical `pullPlacementBTreeMap24x32`). -/
@[expose] def BTreeMap24x32CloneOps.rebind {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl pl' : LinkPlacement}
    (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (noAllocSym' allocSym' : String)
    (keyCloneSym' strValCloneSym' vecValCloneSym' : TargetRef)
    (hno : pl'.symAddr noAllocSym' = pl.symAddr ops.allocOps.noAllocSym)
    (hal : pl'.symAddr allocSym' = pl.symAddr ops.allocOps.allocSym)
    (hkc : pl'.resolveTarget keyCloneSym' 0 = pl.resolveTarget ops.keyCloneSym 0)
    (hsc : pl'.resolveTarget strValCloneSym' 0 = pl.resolveTarget ops.strValCloneSym 0)
    (hvc : pl'.resolveTarget vecValCloneSym' 0 = pl.resolveTarget ops.vecValCloneSym 0) :
    BTreeMap24x32CloneOps K V B onExit pl' where
  allocOps := ops.allocOps.rebind noAllocSym' allocSym' hno hal
  Ctx := ops.Ctx
  ctx_persistent := ops.ctx_persistent
  ctx_alloc := ops.ctx_alloc
  keyHeap := ops.keyHeap
  valHeap := ops.valHeap
  valDepth := ops.valDepth
  canCloneKey := ops.canCloneKey
  keyCloneStep := ops.keyCloneStep
  canCloneVal := ops.canCloneVal
  valCloneStep := ops.valCloneStep
  keyCloneSym := keyCloneSym'
  keyCloneStackNeed := ops.keyCloneStackNeed
  keyClone_ok srcPtr dstPtr srcBs k b hcan := by
    rw [hkc]; exact ops.keyClone_ok srcPtr dstPtr srcBs k b hcan
  strValCloneSym := strValCloneSym'
  strValCloneStackNeed := ops.strValCloneStackNeed
  strValClone_ok srcValPtr dst24Ptr srcBs v b hlen htag hcan := by
    rw [hsc]; exact ops.strValClone_ok srcValPtr dst24Ptr srcBs v b hlen htag hcan
  vecValCloneSym := vecValCloneSym'
  vecValCloneStackNeed := ops.vecValCloneStackNeed
  vecValClone_ok dst24Ptr srcBs v b hlen htag hcan := by
    rw [hvc]; exact ops.vecValClone_ok dst24Ptr srcBs v b hlen htag hcan
  taggedVal := ops.taggedVal

/-- Maximum stack requirement of `BTreeMap<K, V>::clone_subtree` (`288` B per frame) at nesting
    depth `depthBound` and tree height `height`. Each nested non-empty `tag = 5` map has well-formed
    `size < 2 ^ 63`, hence `subH ≤ 32` (`33` frames per nesting level). -/
@[expose] def btreeMap24x32CloneSubtreeStackNeed {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : BTreeMap24x32CloneOps K V B onExit pl) (depthBound height : Nat) : Nat :=
  288 * (height + 1) + depthBound * (288 * 33) +
  Nat.max ops.allocOps.allocStackNeed
    (Nat.max ops.keyCloneStackNeed
      (Nat.max ops.strValCloneStackNeed ops.vecValCloneStackNeed))

theorem btreeMap24x32CloneSubtreeStackNeed_succ_height {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : BTreeMap24x32CloneOps K V B onExit pl) (depthBound height : Nat) :
    288 + btreeMap24x32CloneSubtreeStackNeed ops depthBound height =
      btreeMap24x32CloneSubtreeStackNeed ops depthBound (height + 1) := by
  unfold btreeMap24x32CloneSubtreeStackNeed; omega

theorem btreeMap24x32CloneSubtreeStackNeed_nested {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : BTreeMap24x32CloneOps K V B onExit pl) (depthBound height subH : Nat)
    (hsub : subH ≤ 32) :
    288 + btreeMap24x32CloneSubtreeStackNeed ops depthBound subH ≤
      btreeMap24x32CloneSubtreeStackNeed ops (depthBound + 1) height := by
  unfold btreeMap24x32CloneSubtreeStackNeed; omega

/-- AAPCS64 `AbiSpec` for `BTreeMap<K, V>::clone_subtree` (`24x32`, `x0 = nodePtr, x1 = height,
    x8 = sretPtr`). Preserves the source `BTreeNodeOwnKV` unchanged, writes
    `(newRootPtr, height, node.size)` to `sretPtr`, and produces a freshly allocated clone
    `newNode` with `BTreeSameShape node newNode` and `newNode.toList = node.toList`. -/
@[expose] def btreeMap24x32CloneSubtreeSpec {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (depthBound height : Nat) (node : BTreeNode K V)
    (sretPtr : BitVec 64) (b0 : B) : AbiSpec where
  stackNeed := btreeMap24x32CloneSubtreeStackNeed ops depthBound height
  pre := fun rb =>
    ⌜rb.x0 = nodePtr ∧ rb.x1 = BitVec.ofNat 64 height ∧ rb.x8 = sretPtr ∧
      BTreeUniformHeight height node ∧ BTreeLenWf true node ∧
      node.size < 2 ^ 63 ∧
      (∀ p ∈ node.toList, ops.valDepth p.2 ≤ depthBound) ∧
      BTreeClone24x32Budget ops.allocOps.canAlloc ops.allocOps.allocStep
        ops.canCloneKey ops.keyCloneStep ops.canCloneVal ops.valCloneStep b0 node⌝ ∗
    BTreeNodeOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
      nodePtr parentPtr parentIdx? node ∗
    ptsToUninit sretPtr 24 ∗
    ops.allocOps.pool b0
  post := fun _ _ =>
    BTreeNodeOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
      nodePtr parentPtr parentIdx? node ∗
    ∃ₛ (newRootPtr : BitVec 64) (newNode : BTreeNode K V) (b' : B),
      ⌜newRootPtr ≠ 0#64 ∧
        BTreeSameShape node newNode ∧
        newNode.toList = node.toList ∧
        BTreeClone24x32Reach ops.allocOps.allocStep ops.keyCloneStep ops.valCloneStep
          b0 node b'⌝ ∗
      RustBTreeCloneOutAt sretPtr newRootPtr height node.size ∗
      BTreeNodeOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
        newRootPtr 0#64 none newNode ∗
      ops.allocOps.pool b'

/-- V2 `CallSpec` (`CallSig.sret 2`) counterpart of `btreeMap24x32CloneSubtreeSpec`. -/
@[expose] def btreeMap24x32CloneSubtreeCallSpec {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (depthBound height : Nat) (node : BTreeNode K V)
    (sretPtr : BitVec 64) (b0 : B) : CallSpec :=
  CallSpec.ofAbiSpec (.sret 2 (btreeMap24x32CloneSubtreeStackNeed ops depthBound height))
    (btreeMap24x32CloneSubtreeSpec ops nodePtr parentPtr parentIdx? depthBound height node sretPtr b0)

end VerifiedLibraries.RustStd.BTreeMap
