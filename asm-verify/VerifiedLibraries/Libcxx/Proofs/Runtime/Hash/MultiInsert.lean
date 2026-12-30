/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.Core.ObjUnit
public import ProofLib.Arm64.Sep.Array
public import VerifiedLibraries.Libcxx.Proofs.Pure.HashTable
public import VerifiedLibraries.Libcxx.Proofs.Pure.HashTableOps
public import VerifiedLibraries.Libcxx.Proofs.Pure.HashTableInsert
public import VerifiedLibraries.Libcxx.Proofs.Containers.HashTableAt
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.InsertDtorAtoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.Find

import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Generated.HashTableNodeInsertMultiDecomp

/-!
# ProofLib V5 Machine Proofs for LLVM 22 `libc++` `std::__1::__hash_table::__node_insert_multi`

Placement-generic **ProofLib V5 Tier 0 (`MidProg`)** verification of LLVM 22 `libc++`
`std::__1::__hash_table::__node_insert_multi(__node_pointer __nd)`
(`hashTableNodeInsertMultiCanonAtom`, `296` B, `74` insns, `48` B stack frame,
`isHashTableNodeInsertMultiAtom`), parameterized over any hash function
`hashFn : List (BitVec 8) → BitVec 64` and abstract `__node_insert_multi_prepare`
contract (`hashTableNodeInsertMultiPrepSpec`).

Because `__node_insert_multi` only reads the `std::string_view` key at node offsets `+16/+24`,
writes the node header (`+0` next, `+8` hash), updates the bucket pointer array and
table size (`+24`), and returns `nodePtr`, the contract is value-layout and node-size
independent over `HashChainSvOwn`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Hash

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure
open VerifiedLibraries.Libcxx.Generated.HashTableNodeInsertMultiDecomp

/-! ## 1. Public Contracts -/

public section

/-- Total stack requirement (`48` B frame + maximum callee stack) for `__node_insert_multi`. -/
@[expose] def hashTableNodeInsertMultiStackNeed (hashStack prepStack : Nat) : Nat :=
  48 + Nat.max hashStack prepStack

/-- Post-insertion bucket pointer array computed by `__node_insert_multi` from the
    post-prepare table state `(bc', buckets', ns')`. -/
@[expose] def nodeInsertMultiBucketsAfterPrep
    (sentinel nodePtr bc' h : BitVec 64)
    (keyBytes : List (BitVec 8))
    (buckets' : List (BitVec 64))
    (ns' : List HashNodeRo) : List (BitVec 64) :=
  let ch := (constrainHash h bc').toNat
  let suf' := ns'.dropWhile (fun n => (constrainHash n.hash bc').toNat != ch)
  let bptr' := buckets'.getD ch 0#64
  let pn := hashTableMultiPrepareResult bc' h bptr' keyBytes
    HashNodeRo.ptr HashNodeRo.hash HashNodeRo.key suf'
  let tailAfter :=
    if bptr' = 0#64 then ns'
    else (hashChainMultiSplit bc' h keyBytes HashNodeRo.hash HashNodeRo.key false suf').2
  let oldNext := match tailAfter with | [] => 0#64 | n0 :: _ => n0.ptr
  let nextHash := match tailAfter with | [] => 0#64 | n0 :: _ => n0.hash
  nodeInsertMultiBuckets buckets' sentinel nodePtr pn bc' h oldNext nextHash

/-- Abstract callee `AbiSpec` for `std::__1::__hash_table::__node_insert_multi_prepare`:
    takes `(thisPtr, hashFn keyBytes, keyDescPtr)`, optionally rehashes `(bucketsPtr, bc, buckets, nodes)`
    to `(bucketsPtr', bc', buckets', ns')` with `bc' ≠ 0` preserving `HashBucketsWf`,
    `EqualKeysContiguous`, `HashConsistentWith`, and node-list permutation, and returns
    `pn = hashTableMultiPrepareResult ...` in `x0`.

    Polymorphic over `bucketBlock`, `allocPre`, and `postAlloc : BitVec 64 → SepProp`
    (receiving the post-prepare bucket count `bc'`) so both allocator-parametric and
    `CxxAbiIface` instances plug straight in. -/
@[expose] def hashTableNodeInsertMultiPrepSpec
    (bucketBlock : BitVec 64 → Nat → SepProp)
    (allocPre : SepProp)
    (postAlloc : BitVec 64 → SepProp)
    (hashFn : List (BitVec 8) → BitVec 64)
    (dqRo dqKey : Dfrac)
    (thisPtr keyDescPtr keyPtr : BitVec 64)
    (bucketsPtr bc size : BitVec 64)
    (buckets : List (BitVec 64))
    (nodes : List HashNodeRo)
    (keyBytes : List (BitVec 8))
    (prepStack : Nat) : AbiSpec where
  stackNeed := prepStack
  pre rb :=
    ⌜rb.x0 = thisPtr ∧ rb.x1 = hashFn keyBytes ∧ rb.x2 = keyDescPtr ∧
      thisPtr + 16#64 ≠ 0#64 ∧
      keyPtr.toNat + keyBytes.length ≤ 2 ^ 64 ∧
      keyBytes.length < 2 ^ 64 ∧
      HashBucketsWf bc (thisPtr + 16#64) buckets nodes HashNodeRo.ptr HashNodeRo.hash ∧
      EqualKeysContiguous HashNodeRo.key nodes ∧
      HashConsistentWith hashFn HashNodeRo.key HashNodeRo.hash nodes⌝ ∗
    ptsToU64 thisPtr .full bucketsPtr ∗
    ptsToU64 (thisPtr + 8#64) .full bc ∗
    ptsToU64 (thisPtr + 24#64) .full size ∗
    CxxBucketListAt bucketBlock bucketsPtr bc buckets ∗
    HashChainSvOwn dqRo (thisPtr + 16#64) nodes ∗
    ptsToU64 keyDescPtr dqRo keyPtr ∗
    ptsToU64 (keyDescPtr + 8#64) dqRo (BitVec.ofNat 64 keyBytes.length) ∗
    ptsTo keyPtr dqKey keyBytes ∗
    allocPre
  post _ rb' :=
    let h := hashFn keyBytes
    ∃ₛ (bucketsPtr' bc' : BitVec 64) (buckets' : List (BitVec 64)) (ns' : List HashNodeRo),
      let ch := (constrainHash h bc').toNat
      let suf' := ns'.dropWhile (fun n => (constrainHash n.hash bc').toNat != ch)
      let bptr' := buckets'.getD ch 0#64
      ⌜rb'.x0 = hashTableMultiPrepareResult bc' h bptr' keyBytes
          HashNodeRo.ptr HashNodeRo.hash HashNodeRo.key suf' ∧
        bc' ≠ 0#64 ∧
        HashBucketsWf bc' (thisPtr + 16#64) buckets' ns' HashNodeRo.ptr HashNodeRo.hash ∧
        EqualKeysContiguous HashNodeRo.key ns' ∧
        HashConsistentWith hashFn HashNodeRo.key HashNodeRo.hash ns' ∧
        ns'.Perm nodes⌝ ∗
      ptsToU64 thisPtr .full bucketsPtr' ∗
      ptsToU64 (thisPtr + 8#64) .full bc' ∗
      ptsToU64 (thisPtr + 24#64) .full size ∗
      CxxBucketListAt bucketBlock bucketsPtr' bc' buckets' ∗
      HashChainSvOwn dqRo (thisPtr + 16#64) ns' ∗
      ptsToU64 keyDescPtr dqRo keyPtr ∗
      ptsToU64 (keyDescPtr + 8#64) dqRo (BitVec.ofNat 64 keyBytes.length) ∗
      ptsTo keyPtr dqKey keyBytes ∗
      postAlloc bc'

#derive_abi_frames hashTableNodeInsertMultiPrepSpec

/-- V2 `CallSpec` (3 GPR args, 1 GPR return) corresponding to `hashTableNodeInsertMultiPrepSpec`. -/
@[expose] def hashTableNodeInsertMultiPrepCallSpec
    (bucketBlock : BitVec 64 → Nat → SepProp)
    (allocPre : SepProp)
    (postAlloc : BitVec 64 → SepProp)
    (hashFn : List (BitVec 8) → BitVec 64)
    (dqRo dqKey : Dfrac)
    (thisPtr keyDescPtr keyPtr : BitVec 64)
    (bucketsPtr bc size : BitVec 64)
    (buckets : List (BitVec 64))
    (nodes : List HashNodeRo)
    (keyBytes : List (BitVec 8))
    (prepStack : Nat) : CallSpec :=
  CallSpec.ofAbiSpec (CallSig.c 3 1 prepStack .sysv)
    (hashTableNodeInsertMultiPrepSpec bucketBlock allocPre postAlloc hashFn dqRo dqKey
      thisPtr keyDescPtr keyPtr bucketsPtr bc size buckets nodes keyBytes prepStack)

/-- Value-layout-independent, allocator-parametric AAPCS64 `AbiSpec` for LLVM 22 `libc++`
    `std::__1::__hash_table::__node_insert_multi(__node_pointer __nd)`. -/
@[expose] def hashTableNodeInsertMultiSpec
    (bucketBlock : BitVec 64 → Nat → SepProp)
    (allocPre : SepProp)
    (postAlloc : BitVec 64 → SepProp)
    (hashFn : List (BitVec 8) → BitVec 64)
    (dqRo dqKey : Dfrac)
    (thisPtr nodePtr keyPtr : BitVec 64)
    (bucketsPtr bc size : BitVec 64)
    (buckets : List (BitVec 64))
    (nodes : List HashNodeRo)
    (keyBytes : List (BitVec 8))
    (hashStack prepStack : Nat) : AbiSpec where
  stackNeed := hashTableNodeInsertMultiStackNeed hashStack prepStack
  pre rb :=
    ⌜rb.x0 = thisPtr ∧ rb.x1 = nodePtr ∧
      thisPtr + 16#64 ≠ 0#64 ∧
      nodePtr ≠ 0#64 ∧
      (dqRo = .full ∨ dqRo = .discarded) ∧
      keyPtr.toNat + keyBytes.length ≤ 2 ^ 64 ∧
      keyBytes.length < 2 ^ 64 ∧
      HashBucketsWf bc (thisPtr + 16#64) buckets nodes HashNodeRo.ptr HashNodeRo.hash ∧
      EqualKeysContiguous HashNodeRo.key nodes ∧
      HashConsistentWith hashFn HashNodeRo.key HashNodeRo.hash nodes⌝ ∗
    ptsToU64 thisPtr .full bucketsPtr ∗
    ptsToU64 (thisPtr + 8#64) .full bc ∗
    ptsToU64 (thisPtr + 24#64) .full size ∗
    CxxBucketListAt bucketBlock bucketsPtr bc buckets ∗
    HashChainSvOwn dqRo (thisPtr + 16#64) nodes ∗
    ptsToUninit nodePtr 16 ∗
    ptsToU64 (nodePtr + 16#64) dqRo keyPtr ∗
    ptsToU64 (nodePtr + 24#64) dqRo (BitVec.ofNat 64 keyBytes.length) ∗
    ptsTo keyPtr dqKey keyBytes ∗
    allocPre
  post _ rb' :=
    let h := hashFn keyBytes
    let newNode : HashNodeRo := ⟨nodePtr, h, keyPtr, keyBytes, dqKey⟩
    ⌜rb'.x0 = nodePtr⌝ ∗
    ∃ₛ (bucketsPtr' bc' : BitVec 64) (buckets' : List (BitVec 64)) (ns' : List HashNodeRo),
      let buckets'' :=
        nodeInsertMultiBucketsAfterPrep (thisPtr + 16#64) nodePtr bc' h keyBytes buckets' ns'
      let ns'' := nodeInsertMultiChain bc' newNode HashNodeRo.hash HashNodeRo.key ns'
      ⌜bc' ≠ 0#64 ∧
        HashBucketsWf bc' (thisPtr + 16#64) buckets'' ns'' HashNodeRo.ptr HashNodeRo.hash ∧
        EqualKeysContiguous HashNodeRo.key ns'' ∧
        HashConsistentWith hashFn HashNodeRo.key HashNodeRo.hash ns'' ∧
        (newNode :: nodes).Perm ns'' ∧
        ns''.length = nodes.length + 1⌝ ∗
      ptsToU64 thisPtr .full bucketsPtr' ∗
      ptsToU64 (thisPtr + 8#64) .full bc' ∗
      ptsToU64 (thisPtr + 24#64) .full (size + 1#64) ∗
      CxxBucketListAt bucketBlock bucketsPtr' bc' buckets'' ∗
      HashChainSvOwn dqRo (thisPtr + 16#64) ns'' ∗
      postAlloc bc'

#derive_abi_frames hashTableNodeInsertMultiSpec

/-- V2 `CallSpec` (2 GPR args, 1 GPR return) corresponding to `hashTableNodeInsertMultiSpec`. -/
@[expose] def hashTableNodeInsertMultiCallSpec
    (bucketBlock : BitVec 64 → Nat → SepProp)
    (allocPre : SepProp)
    (postAlloc : BitVec 64 → SepProp)
    (hashFn : List (BitVec 8) → BitVec 64)
    (dqRo dqKey : Dfrac)
    (thisPtr nodePtr keyPtr : BitVec 64)
    (bucketsPtr bc size : BitVec 64)
    (buckets : List (BitVec 64))
    (nodes : List HashNodeRo)
    (keyBytes : List (BitVec 8))
    (hashStack prepStack : Nat) : CallSpec :=
  CallSpec.ofAbiSpec (CallSig.c 2 1 (hashTableNodeInsertMultiStackNeed hashStack prepStack) .sysv)
    (hashTableNodeInsertMultiSpec bucketBlock allocPre postAlloc hashFn dqRo dqKey
      thisPtr nodePtr keyPtr bucketsPtr bc size buckets nodes keyBytes hashStack prepStack)

end

/-! ## 2. Pure & Separation-Logic Helpers -/

private theorem hashTableNodeInsertMultiCanonAtom_reloc_offsets :
    ∀ r ∈ hashTableNodeInsertMultiCanonAtom.relocs, r.offset = 0x24 ∨ r.offset = 0x38 := by
  decide

private theorem atomVeneersLoaded_of_hashTableNodeInsertMulti_liveVeneers (pl : LinkPlacement) :
    HashTableNodeInsertMultiLiveVeneersLoaded hashTableNodeInsertMultiCanonAtom pl ⊢
      AtomVeneersLoaded hashTableNodeInsertMultiCanonAtom pl := by
  unfold AtomVeneersLoaded
  refine Entails.trans SepPersistent.persistent (pers_mono ?_)
  refine sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_
  rw [sepConj_comm]
  refine pure_sepConj_elim_left fun ⟨hmem, hkind, hven⟩ => ?_
  exact HashTableNodeInsertMultiLiveVeneersLoaded.get hmem hkind
    (hashTableNodeInsertMultiCanonAtom_reloc_offsets r hmem) hven

private theorem ptsToU64_full_bupd_dqRo {a v : BitVec 64} {dqRo : Dfrac}
    (hdq : dqRo = .full ∨ dqRo = .discarded) :
    ptsToU64 a .full v ⊢ |==> ptsToU64 a dqRo v := by
  rcases hdq with rfl | rfl
  · exact bupd_intro _
  · exact AtomSep.IPM.ptsTo_freeze

private theorem pure_intro_left {φ : Prop} {P : SepProp} (h : φ) : P ⊢ ⌜φ⌝ ∗ P := by
  calc P = emp ∗ P := (emp_sepConj P).symm
    _ ⊢ ⌜φ⌝ ∗ P := sepConj_mono_left P (pure_intro h)

private theorem hashChainSvOwn_all_ptr_ne_zero (dqRo : Dfrac) (sentinel : BitVec 64)
    (ns : List HashNodeRo) :
    HashChainSvOwn dqRo sentinel ns ⊢
      ⌜∀ n ∈ ns, n.ptr ≠ 0#64⌝ ∗ HashChainSvOwn dqRo sentinel ns := by
  induction ns generalizing sentinel with
  | nil =>
    exact pure_intro_left (by simp)
  | cons n rest ih =>
    rw [hashChainSvOwn_cons]
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (ih n.ptr))) ?_
    unfold HashNodeRoFields
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜n.ptr ≠ 0#64 ∧ n.key.length < 2 ^ 64⌝ ∗
      (⌜∀ x ∈ rest, x.ptr ≠ 0#64⌝ ∗
        ptsToU64 sentinel .full n.ptr ∗
        ptsToU64 (n.ptr + 8#64) dqRo n.hash ∗
        ptsToU64 (n.ptr + 16#64) dqRo n.keyPtr ∗
        ptsToU64 (n.ptr + 24#64) dqRo (BitVec.ofNat 64 n.key.length) ∗
        ptsTo n.keyPtr n.dqKey n.key ∗
        HashChainSvOwn dqRo n.ptr rest)) ?_
    refine pure_sepConj_elim_left fun ⟨hne, hlen⟩ => pure_sepConj_elim_left fun hall => ?_
    refine Entails.trans (pure_intro_left (φ := n.ptr ≠ 0#64 ∧ n.key.length < 2 ^ 64) ⟨hne, hlen⟩) ?_
    refine Entails.trans (pure_intro_left (φ := ∀ x ∈ n :: rest, x.ptr ≠ 0#64) (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hne
      · exact hall x hmem)) ?_
    sep_perm

private theorem list_dropWhile_eq_nil_of_forall {α : Type} {p : α → Bool} {xs : List α}
    (h : ∀ x ∈ xs, p x = true) : xs.dropWhile p = [] := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp [List.dropWhile, h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem list_takeWhile_append_of_forall {α : Type} {p : α → Bool} {xs ys : List α}
    (hxs : ∀ x ∈ xs, p x = true) (hy : ∀ y rest, ys = y :: rest → p y = false) :
    (xs ++ ys).takeWhile p = xs := by
  induction xs with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y rest => simp [hy y rest rfl]
  | cons x rest ih =>
    simp [hxs x (List.mem_cons_self ..), ih (fun z hz => hxs z (List.mem_cons_of_mem _ hz))]

private theorem list_dropWhile_append_of_forall {α : Type} {p : α → Bool} {xs ys : List α}
    (hxs : ∀ x ∈ xs, p x = true) (hy : ∀ y rest, ys = y :: rest → p y = false) :
    (xs ++ ys).dropWhile p = ys := by
  induction xs with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y rest => simp [hy y rest rfl]
  | cons x rest ih =>
    simp [hxs x (List.mem_cons_self ..), ih (fun z hz => hxs z (List.mem_cons_of_mem _ hz))]

private theorem hashConsistent_of_hashConsistentWith {α κ : Type}
    {hashFn : κ → BitVec 64} {keyOf : α → κ} {hashOf : α → BitVec 64} {ns : List α}
    (hcons : HashConsistentWith hashFn keyOf hashOf ns) :
    HashConsistent keyOf hashOf ns := by
  intro a ha b hb hkey
  rw [hcons a ha, hcons b hb, hkey]

private theorem hashConsistent_cons_of_hashConsistentWith {α κ : Type}
    {hashFn : κ → BitVec 64} {keyOf : α → κ} {hashOf : α → BitVec 64}
    {newNode : α} {ns : List α}
    (hcons : HashConsistentWith hashFn keyOf hashOf ns)
    (hnew : hashOf newNode = hashFn (keyOf newNode)) :
    HashConsistent keyOf hashOf (newNode :: ns) := by
  refine hashConsistent_of_hashConsistentWith (hashFn := hashFn) ?_
  intro n hn
  rcases List.mem_cons.mp hn with rfl | hm
  · exact hnew
  · exact hcons n hm

private theorem nodeInsertMultiBuckets_length (buckets : List (BitVec 64))
    (sentinel nodePtr pn bc h oldNext nextHash : BitVec 64) :
    (nodeInsertMultiBuckets buckets sentinel nodePtr pn bc h oldNext nextHash).length =
      buckets.length := by
  unfold nodeInsertMultiBuckets
  dsimp only []
  by_cases hpn : pn ≠ 0#64
  · rw [ite_eq_left hpn]
    by_cases hcond : oldNext ≠ 0#64 ∧ (constrainHash nextHash bc).toNat ≠ (constrainHash h bc).toNat
    · rw [ite_eq_left hcond, List.length_set]
    · rw [ite_eq_right hcond]
  · rw [ite_eq_right hpn]
    by_cases ho : oldNext ≠ 0#64
    · rw [ite_eq_left ho, List.length_set, List.length_set]
    · rw [ite_eq_right ho, List.length_set]

private def hashHeadHash : List HashNodeRo → BitVec 64
  | [] => 0#64
  | n0 :: _ => n0.hash

private theorem hashHead_hold {ns : List HashNodeRo} (hall : ∀ n ∈ ns, n.ptr ≠ 0#64) :
    match ns with
    | [] => hashHeadPtr HashNodeRo.ptr ns = 0#64
    | n0 :: _ =>
      hashHeadPtr HashNodeRo.ptr ns = n0.ptr ∧ n0.ptr ≠ 0#64 ∧ hashHeadHash ns = n0.hash := by
  cases ns with
  | nil => rfl
  | cons n0 rest => exact ⟨rfl, hall n0 (List.mem_cons_self ..), rfl⟩

private theorem nodeInsertMulti_empty_facts
    {hashFn : List (BitVec 8) → BitVec 64}
    {sentinel nodePtr keyPtr bc' : BitVec 64} {dqKey : Dfrac}
    {keyBytes : List (BitVec 8)}
    {buckets' : List (BitVec 64)} {nodes ns' : List HashNodeRo}
    (hbc' : bc' ≠ 0#64) (hsent : sentinel ≠ 0#64) (hnode : nodePtr ≠ 0#64)
    (hwf : HashBucketsWf bc' sentinel buckets' ns' HashNodeRo.ptr HashNodeRo.hash)
    (heqc : EqualKeysContiguous HashNodeRo.key ns')
    (hcons : HashConsistentWith hashFn HashNodeRo.key HashNodeRo.hash ns')
    (hperm : ns'.Perm nodes)
    (hallNe : ∀ n ∈ ns', n.ptr ≠ 0#64)
    (hb0 : buckets'.getD (constrainHash (hashFn keyBytes) bc').toNat 0#64 = 0#64) :
    let h := hashFn keyBytes
    let newNode : HashNodeRo := ⟨nodePtr, h, keyPtr, keyBytes, dqKey⟩
    let ch := (constrainHash h bc').toNat
    let suf' := ns'.dropWhile (fun n => (constrainHash n.hash bc').toNat != ch)
    let bptr' := buckets'.getD ch 0#64
    let oldNext := hashHeadPtr HashNodeRo.ptr ns'
    let nextHash := hashHeadHash ns'
    let buckets'' := nodeInsertMultiBucketsAfterPrep sentinel nodePtr bc' h keyBytes buckets' ns'
    let ns'' := nodeInsertMultiChain bc' newNode HashNodeRo.hash HashNodeRo.key ns'
    hashTableMultiPrepareResult bc' h bptr' keyBytes HashNodeRo.ptr HashNodeRo.hash HashNodeRo.key suf' = 0#64 ∧
    ns'' = newNode :: ns' ∧
    buckets'' = nodeInsertMultiBuckets buckets' sentinel nodePtr 0#64 bc' h oldNext nextHash ∧
    buckets''.length = buckets'.length ∧
    HashBucketsWf bc' sentinel buckets'' ns'' HashNodeRo.ptr HashNodeRo.hash ∧
    EqualKeysContiguous HashNodeRo.key ns'' ∧
    HashConsistentWith hashFn HashNodeRo.key HashNodeRo.hash ns'' ∧
    (newNode :: nodes).Perm ns'' ∧
    ns''.length = nodes.length + 1 := by
  intro h newNode ch suf' bptr' oldNext nextHash buckets'' ns''
  have hlk := (hashBucketsWf_bucket_lookup (h := h) hbc' hwf).1 hb0
  have hnone : ∀ n ∈ ns', (constrainHash n.hash bc').toNat ≠ ch :=
    fun n hn heq => hlk n hn (BitVec.eq_of_toNat_eq heq)
  have hsufNil : suf' = [] :=
    list_dropWhile_eq_nil_of_forall (fun n hn => bne_iff_ne.mpr (hnone n hn))
  have hpn0 : hashTableMultiPrepareResult bc' h bptr' keyBytes
      HashNodeRo.ptr HashNodeRo.hash HashNodeRo.key suf' = 0#64 := by
    dsimp only [hashTableMultiPrepareResult, bptr']
    rw [hb0]; rfl
  have hnsEq : ns'' = newNode :: ns' := by
    dsimp only [ns'', nodeInsertMultiChain]
    have hd : ns'.dropWhile (fun n => (constrainHash n.hash bc').toNat != (constrainHash h bc').toNat) = [] := hsufNil
    simp only [newNode, hd]
  have hbkEq : buckets'' = nodeInsertMultiBuckets buckets' sentinel nodePtr 0#64 bc' h oldNext nextHash := by
    dsimp only [buckets'', nodeInsertMultiBucketsAfterPrep]
    have hpn0' : hashTableMultiPrepareResult bc' h (buckets'.getD (constrainHash h bc').toNat 0#64) keyBytes
        HashNodeRo.ptr HashNodeRo.hash HashNodeRo.key
        (ns'.dropWhile (fun n => (constrainHash n.hash bc').toNat != (constrainHash h bc').toNat)) = 0#64 := hpn0
    rw [hpn0', ite_eq_left hb0]
    cases ns' <;> rfl
  have hlenBk : buckets''.length = buckets'.length := by
    rw [hbkEq]; exact nodeInsertMultiBuckets_length ..
  have hwf' : HashBucketsWf bc' sentinel buckets'' ns'' HashNodeRo.ptr HashNodeRo.hash := by
    rw [hbkEq, hnsEq]
    refine hashBucketsWf_nodeInsertMulti_empty (newNode := newNode) hbc' hsent hnode hb0 hwf
      oldNext nextHash ?_
    have hh := hashHead_hold hallNe
    cases ns' <;> exact hh
  have heqc' : EqualKeysContiguous HashNodeRo.key ns'' :=
    equalKeysContiguous_nodeInsertMulti hbc' hwf (hashConsistent_cons_of_hashConsistentWith hcons rfl) heqc
  have hcons' : HashConsistentWith hashFn HashNodeRo.key HashNodeRo.hash ns'' :=
    hashConsistentWith_nodeInsertMulti hcons rfl
  have hperm' : (newNode :: nodes).Perm ns'' :=
    (List.Perm.cons newNode hperm.symm).trans (nodeInsertMultiChain_perm bc' newNode HashNodeRo.hash HashNodeRo.key ns')
  have hlen' : ns''.length = nodes.length + 1 := by
    rw [nodeInsertMultiChain_length, hperm.length_eq]
  exact ⟨hpn0, hnsEq, hbkEq, hlenBk, hwf', heqc', hcons', hperm', hlen'⟩

private theorem nodeInsertMulti_nonempty_facts
    {hashFn : List (BitVec 8) → BitVec 64}
    {sentinel nodePtr keyPtr bc' : BitVec 64} {dqKey : Dfrac}
    {keyBytes : List (BitVec 8)}
    {buckets' : List (BitVec 64)} {nodes ns' : List HashNodeRo}
    (hbc' : bc' ≠ 0#64) (hnode : nodePtr ≠ 0#64)
    (hwf : HashBucketsWf bc' sentinel buckets' ns' HashNodeRo.ptr HashNodeRo.hash)
    (heqc : EqualKeysContiguous HashNodeRo.key ns')
    (hcons : HashConsistentWith hashFn HashNodeRo.key HashNodeRo.hash ns')
    (hperm : ns'.Perm nodes)
    (hallNe : ∀ n ∈ ns', n.ptr ≠ 0#64)
    (hbNe : buckets'.getD (constrainHash (hashFn keyBytes) bc').toNat 0#64 ≠ 0#64) :
    let h := hashFn keyBytes
    let newNode : HashNodeRo := ⟨nodePtr, h, keyPtr, keyBytes, dqKey⟩
    let ch := (constrainHash h bc').toNat
    let suf' := ns'.dropWhile (fun n => (constrainHash n.hash bc').toNat != ch)
    let bptr' := buckets'.getD ch 0#64
    let pn := hashTableMultiPrepareResult bc' h bptr' keyBytes HashNodeRo.ptr HashNodeRo.hash HashNodeRo.key suf'
    let buckets'' := nodeInsertMultiBucketsAfterPrep sentinel nodePtr bc' h keyBytes buckets' ns'
    let ns'' := nodeInsertMultiChain bc' newNode HashNodeRo.hash HashNodeRo.key ns'
    ∃ (pre mid1 mid2 suf0 : List HashNodeRo),
      ns' = (pre ++ mid1) ++ (mid2 ++ suf0) ∧
      mid1 ≠ [] ∧
      pn = hashLastPtr sentinel (pre ++ mid1) HashNodeRo.ptr ∧
      pn ≠ 0#64 ∧
      ns'' = (pre ++ mid1) ++ (newNode :: (mid2 ++ suf0)) ∧
      let oldNext := hashHeadPtr HashNodeRo.ptr (mid2 ++ suf0)
      let nextHash := hashHeadHash (mid2 ++ suf0)
      buckets'' = nodeInsertMultiBuckets buckets' sentinel nodePtr pn bc' h oldNext nextHash ∧
      buckets''.length = buckets'.length ∧
      HashBucketsWf bc' sentinel buckets'' ns'' HashNodeRo.ptr HashNodeRo.hash ∧
      EqualKeysContiguous HashNodeRo.key ns'' ∧
      HashConsistentWith hashFn HashNodeRo.key HashNodeRo.hash ns'' ∧
      (newNode :: nodes).Perm ns'' ∧
      ns''.length = nodes.length + 1 := by
  intro h newNode ch suf' bptr' pn buckets'' ns''
  obtain ⟨pre, mid, suf0, hnsSplit, hmidNe, hmidBv, hpsBv, hbptrEq⟩ :=
    (hashBucketsWf_bucket_lookup (h := h) hbc' hwf).2 hbNe
  have hmid : ∀ n ∈ mid, (constrainHash n.hash bc').toNat = ch :=
    fun n hn => congrArg BitVec.toNat (hmidBv n hn)
  have hps : ∀ n ∈ pre ++ suf0, (constrainHash n.hash bc').toNat ≠ ch :=
    fun n hn heq => hpsBv n hn (BitVec.eq_of_toNat_eq heq)
  have hpreNe : ∀ n ∈ pre, (constrainHash n.hash bc').toNat ≠ ch :=
    fun n hn => hps n (List.mem_append_left _ hn)
  have hpreBv : ∀ n ∈ pre, constrainHash n.hash bc' ≠ constrainHash h bc' :=
    fun n hn => hpsBv n (List.mem_append_left _ hn)
  have hsufBv : ∀ n ∈ suf0, constrainHash n.hash bc' ≠ constrainHash h bc' :=
    fun n hn => hpsBv n (List.mem_append_right _ hn)
  have hmidHeadFalse : ∀ y rest, mid ++ suf0 = y :: rest →
      ((constrainHash y.hash bc').toNat != ch) = false := by
    intro y rest heq
    cases hmidCase : mid with
    | nil => exact absurd hmidCase hmidNe
    | cons m0 ms =>
      rw [hmidCase, List.cons_append] at heq
      cases heq
      have hm0 := hmid y (by simp [hmidCase])
      simp [hm0]
  have htake : ns'.takeWhile (fun n => (constrainHash n.hash bc').toNat != ch) = pre := by
    rw [hnsSplit, List.append_assoc]
    exact list_takeWhile_append_of_forall (ys := mid ++ suf0)
      (fun n hn => bne_iff_ne.mpr (hpreNe n hn)) hmidHeadFalse
  have hdrop : suf' = mid ++ suf0 := by
    dsimp only [suf']
    rw [hnsSplit, List.append_assoc]
    exact list_dropWhile_append_of_forall (ys := mid ++ suf0)
      (fun n hn => bne_iff_ne.mpr (hpreNe n hn)) hmidHeadFalse
  have hconsFull : HashConsistent HashNodeRo.key HashNodeRo.hash (newNode :: (pre ++ mid ++ suf0)) := by
    rw [← hnsSplit]
    exact hashConsistent_cons_of_hashConsistentWith hcons rfl
  have heqcFull : EqualKeysContiguous HashNodeRo.key (pre ++ mid ++ suf0) := by
    rw [← hnsSplit]; exact heqc
  obtain ⟨mid1, mid2, hmidEq, hmid1Ne, hsplitEq, hprepEq, _⟩ :=
    hashChainMultiPrepare_split (bc := bc') (prev := bptr')
      (ptrOf := HashNodeRo.ptr) (hashOf := HashNodeRo.hash) (keyOf := HashNodeRo.key)
      (newNode := newNode) hmidNe hmidBv hpreBv hsufBv hconsFull heqcFull
  have hpnEq : pn = hashLastPtr sentinel (pre ++ mid1) HashNodeRo.ptr := by
    dsimp only [pn, hashTableMultiPrepareResult]
    have hbBeq : (bptr' == 0#64) = false := beq_false_of_ne hbNe
    rw [hbBeq]; simp only [Bool.false_eq_true, ↓reduceIte, hdrop]
    have hprepEq' : hashChainMultiPrepare bc' h keyBytes HashNodeRo.ptr HashNodeRo.hash
        HashNodeRo.key bptr' false (mid ++ suf0) = hashLastPtr bptr' mid1 HashNodeRo.ptr := hprepEq
    rw [hprepEq', hashLastPtr_append, ← hbptrEq]
  have hallMid1 : ∀ n ∈ mid1, n.ptr ≠ 0#64 := by
    intro n hn
    apply hallNe n
    rw [hnsSplit, hmidEq]
    simp [hn]
  have hpnNe : pn ≠ 0#64 := by
    rw [hpnEq, hashLastPtr_append]
    exact hashLastPtr_ne_zero_of_nonempty _ mid1 HashNodeRo.ptr hmid1Ne hallMid1
  have hnsSplit2 : ns' = (pre ++ mid1) ++ (mid2 ++ suf0) := by
    rw [hnsSplit, hmidEq]; simp [List.append_assoc]
  have hns''Eq : ns'' = (pre ++ mid1) ++ (newNode :: (mid2 ++ suf0)) := by
    dsimp only [ns'', nodeInsertMultiChain]
    have htake' : ns'.takeWhile (fun n => (constrainHash n.hash bc').toNat != (constrainHash newNode.hash bc').toNat) = pre := htake
    have hdrop' : ns'.dropWhile (fun n => (constrainHash n.hash bc').toNat != (constrainHash newNode.hash bc').toNat) = mid ++ suf0 := hdrop
    rw [htake', hdrop']
    cases hmidCase : mid with
    | nil => exact absurd hmidCase hmidNe
    | cons m0 ms =>
      have hsplitEq' : hashChainMultiSplit bc' newNode.hash newNode.key HashNodeRo.hash HashNodeRo.key false
          ((m0 :: ms) ++ suf0) = (mid1, mid2 ++ suf0) := by
        rw [← hmidCase]; exact hsplitEq
      simp only [List.cons_append] at hsplitEq' ⊢
      rw [hsplitEq']
  let oldNext := hashHeadPtr HashNodeRo.ptr (mid2 ++ suf0)
  let nextHash := hashHeadHash (mid2 ++ suf0)
  have hbkEq : buckets'' = nodeInsertMultiBuckets buckets' sentinel nodePtr pn bc' h oldNext nextHash := by
    dsimp only [buckets'', nodeInsertMultiBucketsAfterPrep]
    have hdrop' : ns'.dropWhile (fun n => (constrainHash n.hash bc').toNat != (constrainHash h bc').toNat) = mid ++ suf0 := hdrop
    have hsplitEq' : hashChainMultiSplit bc' h keyBytes HashNodeRo.hash HashNodeRo.key false (mid ++ suf0) = (mid1, mid2 ++ suf0) := hsplitEq
    have hbIf : ¬(buckets'.getD (constrainHash h bc').toNat 0#64 = 0#64) := hbNe
    rw [ite_eq_right hbIf]
    have hpnDef : hashTableMultiPrepareResult bc' h (buckets'.getD (constrainHash h bc').toNat 0#64)
        keyBytes HashNodeRo.ptr HashNodeRo.hash HashNodeRo.key
        (ns'.dropWhile (fun n => (constrainHash n.hash bc').toNat != (constrainHash h bc').toNat)) = pn := rfl
    rw [hpnDef, hdrop', hsplitEq']
    dsimp only [oldNext, nextHash]
    cases mid2 ++ suf0 <;> rfl
  have hlenBk : buckets''.length = buckets'.length := by
    rw [hbkEq]; exact nodeInsertMultiBuckets_length ..
  have hwf' : HashBucketsWf bc' sentinel buckets'' ns'' HashNodeRo.ptr HashNodeRo.hash := by
    rw [hbkEq, hns''Eq]
    have hnsAssoc : (pre ++ mid1) ++ (newNode :: (mid2 ++ suf0)) =
        pre ++ (mid1 ++ newNode :: mid2) ++ suf0 := by simp [List.append_assoc]
    rw [hnsAssoc]
    have hwf0 : HashBucketsWf bc' sentinel buckets' (pre ++ (mid1 ++ mid2) ++ suf0)
        HashNodeRo.ptr HashNodeRo.hash := by
      rw [← hmidEq, ← hnsSplit]; exact hwf
    have hallTail : ∀ n ∈ mid2 ++ suf0, n.ptr ≠ 0#64 := fun n hn => hallNe n (by rw [hnsSplit2]; simp [hn])
    refine hashBucketsWf_nodeInsertMulti_nonempty (newNode := newNode)
      hbc' hpnNe hnode (by rw [← hmidEq]; exact hmidNe)
      (by rw [← hmidEq]; exact hmid) hps hwf0 oldNext nextHash ?_
    dsimp only [oldNext, nextHash]
    generalize htailEq : mid2 ++ suf0 = tail at hallTail ⊢
    cases tail with
    | nil => rfl
    | cons n0 rest => exact ⟨rfl, hallTail n0 (List.mem_cons_self ..), rfl⟩
  have heqc' : EqualKeysContiguous HashNodeRo.key ns'' :=
    equalKeysContiguous_nodeInsertMulti hbc' hwf (hashConsistent_cons_of_hashConsistentWith hcons rfl) heqc
  have hcons' : HashConsistentWith hashFn HashNodeRo.key HashNodeRo.hash ns'' :=
    hashConsistentWith_nodeInsertMulti hcons rfl
  have hperm' : (newNode :: nodes).Perm ns'' :=
    (List.Perm.cons newNode hperm.symm).trans (nodeInsertMultiChain_perm bc' newNode HashNodeRo.hash HashNodeRo.key ns')
  have hlen' : ns''.length = nodes.length + 1 := by
    rw [nodeInsertMultiChain_length, hperm.length_eq]
  exact ⟨pre, mid1, mid2, suf0, hnsSplit2, hmid1Ne, hpnEq, hpnNe, hns''Eq,
    hbkEq, hlenBk, hwf', heqc', hcons', hperm', hlen'⟩

/-! ## 3. ProofLib V5 Tier 0 (`MidProg`) Machine-Code Proof -/

private theorem bv64_shl3_eq_ofNat_mul8 (idx : BitVec 64) :
    (idx <<< 3#64) = BitVec.ofNat 64 (8 * idx.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

private theorem ptsToU64Array_focus_shl3 {base : BitVec 64} {xs : List (BitVec 64)}
    {idx : BitVec 64} (hi : idx.toNat < xs.length) :
    PtsToU64Array base .full xs =
      (ptsToU64 (base + (idx <<< 3#64)) .full (xs[idx.toNat]'hi) ∗
       PtsToArrayHole (fun j => base + BitVec.ofNat 64 (8 * j)) .full Arm64.leBytes64 0 xs idx.toNat) := by
  exact PtsToArray_focus_eq (stride := 8) (encode := Arm64.leBytes64) hi
    (by rw [bv64_shl3_eq_ofNat_mul8])

private theorem ptsToU64Array_unfocus_shl3 {base : BitVec 64} {xs : List (BitVec 64)}
    {idx v : BitVec 64} :
    (ptsToU64 (base + (idx <<< 3#64)) .full v ∗
     PtsToArrayHole (fun j => base + BitVec.ofNat 64 (8 * j)) .full Arm64.leBytes64 0 xs idx.toNat) ⊢
      PtsToU64Array base .full (xs.set idx.toNat v) := by
  exact PtsToArray_unfocus_set (stride := 8) (encode := Arm64.leBytes64)
    (by rw [bv64_shl3_eq_ofNat_mul8]) rfl

private theorem hashNodeInsertMulti_callees_stackLe {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    (hashStack prepStack : Nat)
    (callees : List (Arm64ExtCallee onExit ctx hashTableNodeInsertMulti_ccTable .sysv))
    (h0 : Arm64ExtCallee.stackOf 2 (hashTableNodeInsertMultiStackNeed hashStack prepStack) callees 0 = hashStack)
    (h1 : Arm64ExtCallee.stackOf 2 (hashTableNodeInsertMultiStackNeed hashStack prepStack) callees 1 = prepStack) :
    ∀ d ∈ hashTableNodeInsertMulti_hints.callees,
      Arm64ExtCallee.stackOf 2 (hashTableNodeInsertMultiStackNeed hashStack prepStack) callees d.sym ≤
        Nat.max hashStack prepStack := by
  intro d hd
  simp only [hashTableNodeInsertMulti_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · rw [h0]; exact Nat.le_max_left _ _
  · rw [h1]; exact Nat.le_max_right _ _

public section

/-- Placement-generic `AbiCallOk` proof for any LLVM 22 `libc++`
    `std::__1::__hash_table::__node_insert_multi(__node_pointer __nd)` atom matching
    `hashTableNodeInsertMultiCanonAtom`, requiring only live-site veneers (`0x24`, `0x38`). -/
theorem libcxx_hashTable_nodeInsertMulti_liveVeneers_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {prepSym : String}
    (bucketBlock : BitVec 64 → Nat → SepProp)
    (allocPre : SepProp)
    (postAlloc : BitVec 64 → SepProp)
    (hashFn : List (BitVec 8) → BitVec 64)
    (dqRo dqKey : Dfrac)
    (thisPtr nodePtr keyPtr : BitVec 64)
    (bucketsPtr bc size : BitVec 64)
    (buckets : List (BitVec 64))
    (nodes : List HashNodeRo)
    (keyBytes : List (BitVec 8))
    (hashStack prepStack : Nat)
    (hMatch : isHashTableNodeInsertMultiAtom real prepSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableNodeInsertMultiLiveVeneersLoaded real pl)
    (hPrepDef : pl.undefWeak prepSym = false)
    (hhash : AbiCallOk onExit (pl.symAddr "_ZNSt3__113__hash_memoryEPKvm") ctx
      (hashMemoryAbiSpec hashFn keyPtr dqKey keyBytes hashStack))
    (hprep : AbiCallOk onExit (pl.symAddr prepSym) ctx
      (hashTableNodeInsertMultiPrepSpec bucketBlock allocPre postAlloc hashFn dqRo dqKey
        thisPtr (nodePtr + 16#64) keyPtr bucketsPtr bc size buckets nodes keyBytes prepStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableNodeInsertMultiSpec bucketBlock allocPre postAlloc hashFn dqRo dqKey
        thisPtr nodePtr keyPtr bucketsPtr bc size buckets nodes keyBytes hashStack prepStack) := by
  let pl' : LinkPlacement :=
    pullPlacement0 pl (hashAtomIdMap1 canonHashTableNodeInsertMultiId real.id)
      (hashNodeInsertMultiSymMap prepSym)
  have hCode' : ctx ⊢ CodeAtomLoaded hashTableNodeInsertMultiCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_hashTableNodeInsertMulti_match hMatch)
  have hVen' : ctx ⊢ AtomVeneersLoaded hashTableNodeInsertMultiCanonAtom pl' :=
    Entails.trans hVenLive
      (Entails.trans (hashTableNodeInsertMultiLiveVeneersLoaded_of_match hMatch)
        (atomVeneersLoaded_of_hashTableNodeInsertMulti_liveVeneers pl'))
  let h := hashFn keyBytes
  let newNode : HashNodeRo := ⟨nodePtr, h, keyPtr, keyBytes, dqKey⟩
  let callees : List (Arm64ExtCallee onExit ctx hashTableNodeInsertMulti_ccTable .sysv) :=
    [ Arm64ExtCallee.ofAbiCallOk 0 1 2 1 (pl.symAddr "_ZNSt3__113__hash_memoryEPKvm")
        (fun xs =>
          ⌜xs = [keyPtr, BitVec.ofNat 64 keyBytes.length] ∧
            keyPtr.toNat + keyBytes.length ≤ 2 ^ 64 ∧ keyBytes.length < 2 ^ 64⌝ ∗
          ptsTo keyPtr dqKey keyBytes)
        (fun _ rs => ⌜rs = [h]⌝ ∗ ptsTo keyPtr dqKey keyBytes)
        (fun rb => by
          refine pure_sepConj_elim_left fun ⟨hxs, hkb, hkl⟩ => ?_
          have h0 : rb.x0 = keyPtr := by simpa [aapcs64GprVals] using congrArg (fun l => l.getD 0 0#64) hxs
          have h1 : rb.x1 = BitVec.ofNat 64 keyBytes.length := by
            simpa [aapcs64GprVals] using congrArg (fun l => l.getD 1 0#64) hxs
          dsimp only [hashMemoryAbiSpec]
          exact pure_intro_left ⟨h0, h1, hkb, hkl⟩)
        (fun _ rb' => by
          dsimp only [hashMemoryAbiSpec]
          refine pure_sepConj_elim_left fun hx0 => ?_
          exact pure_intro_left (by simp [aapcs64GprVals, h, hx0]))
        hhash,
      Arm64ExtCallee.ofAbiCallOk 1 2 3 1 (pl.symAddr prepSym)
        (fun xs =>
          ⌜xs = [thisPtr, h, nodePtr + 16#64] ∧
            thisPtr + 16#64 ≠ 0#64 ∧
            keyPtr.toNat + keyBytes.length ≤ 2 ^ 64 ∧
            keyBytes.length < 2 ^ 64 ∧
            HashBucketsWf bc (thisPtr + 16#64) buckets nodes HashNodeRo.ptr HashNodeRo.hash ∧
            EqualKeysContiguous HashNodeRo.key nodes ∧
            HashConsistentWith hashFn HashNodeRo.key HashNodeRo.hash nodes⌝ ∗
          ptsToU64 thisPtr .full bucketsPtr ∗
          ptsToU64 (thisPtr + 8#64) .full bc ∗
          ptsToU64 (thisPtr + 24#64) .full size ∗
          CxxBucketListAt bucketBlock bucketsPtr bc buckets ∗
          HashChainSvOwn dqRo (thisPtr + 16#64) nodes ∗
          ptsToU64 (nodePtr + 16#64) dqRo keyPtr ∗
          ptsToU64 (nodePtr + 24#64) dqRo (BitVec.ofNat 64 keyBytes.length) ∗
          ptsTo keyPtr dqKey keyBytes ∗
          allocPre)
        (fun _ rs =>
          ∃ₛ (bucketsPtr' bc' : BitVec 64) (buckets' : List (BitVec 64)) (ns' : List HashNodeRo),
            let ch := (constrainHash h bc').toNat
            let suf' := ns'.dropWhile (fun n => (constrainHash n.hash bc').toNat != ch)
            let bptr' := buckets'.getD ch 0#64
            ⌜rs = [hashTableMultiPrepareResult bc' h bptr' keyBytes
                HashNodeRo.ptr HashNodeRo.hash HashNodeRo.key suf'] ∧
              bc' ≠ 0#64 ∧
              HashBucketsWf bc' (thisPtr + 16#64) buckets' ns' HashNodeRo.ptr HashNodeRo.hash ∧
              EqualKeysContiguous HashNodeRo.key ns' ∧
              HashConsistentWith hashFn HashNodeRo.key HashNodeRo.hash ns' ∧
              ns'.Perm nodes⌝ ∗
            ptsToU64 thisPtr .full bucketsPtr' ∗
            ptsToU64 (thisPtr + 8#64) .full bc' ∗
            ptsToU64 (thisPtr + 24#64) .full size ∗
            CxxBucketListAt bucketBlock bucketsPtr' bc' buckets' ∗
            HashChainSvOwn dqRo (thisPtr + 16#64) ns' ∗
            ptsToU64 (nodePtr + 16#64) dqRo keyPtr ∗
            ptsToU64 (nodePtr + 24#64) dqRo (BitVec.ofNat 64 keyBytes.length) ∗
            ptsTo keyPtr dqKey keyBytes ∗
            postAlloc bc')
        (fun rb => by
          refine pure_sepConj_elim_left fun ⟨hxs, hsent, hkb, hkl, hwf, heqc, hcons⟩ => ?_
          have h0 : rb.x0 = thisPtr := by simpa [aapcs64GprVals] using congrArg (fun l => l.getD 0 0#64) hxs
          have h1 : rb.x1 = h := by simpa [aapcs64GprVals] using congrArg (fun l => l.getD 1 0#64) hxs
          have h2 : rb.x2 = nodePtr + 16#64 := by simpa [aapcs64GprVals] using congrArg (fun l => l.getD 2 0#64) hxs
          dsimp only [hashTableNodeInsertMultiPrepSpec]
          have h24 : nodePtr + 16#64 + 8#64 = nodePtr + 24#64 := by bv_omega
          rw [h24]
          exact pure_intro_left ⟨h0, h1, h2, hsent, hkb, hkl, hwf, heqc, hcons⟩)
        (fun _ rb' => by
          dsimp only [hashTableNodeInsertMultiPrepSpec]
          have h24 : nodePtr + 16#64 + 8#64 = nodePtr + 24#64 := by bv_omega
          rw [h24]
          refine sepExists_elim fun bucketsPtr' => sepExists_elim fun bc' =>
            sepExists_elim fun buckets' => sepExists_elim fun ns' => ?_
          refine pure_sepConj_elim_left fun ⟨hx0, hbc', hwf', heqc', hcons', hperm'⟩ => ?_
          refine Entails.trans ?_ (sepExists_intro _ bucketsPtr')
          refine Entails.trans ?_ (sepExists_intro _ bc')
          refine Entails.trans ?_ (sepExists_intro _ buckets')
          refine Entails.trans ?_ (sepExists_intro _ ns')
          exact pure_intro_left ⟨by simp [aapcs64GprVals, hx0, h], hbc', hwf', heqc', hcons', hperm'⟩)
        hprep ]
  have hEntryAddr : pl'.atomAddr hashTableNodeInsertMultiCanonAtom.id = pl.atomAddr real.id := by
    change pl.atomAddr (hashAtomIdMap1 canonHashTableNodeInsertMultiId real.id
      canonHashTableNodeInsertMultiId) = pl.atomAddr real.id
    simp [hashAtomIdMap1]
  refine abiCallOk_of_midFn_ext 2 0 2 1 hashTableNodeInsertMulti_l2 callees
    (hashTableNodeInsertMultiStackNeed hashStack prepStack)
    (fun xs =>
      ⌜xs = [thisPtr, nodePtr] ∧
        thisPtr + 16#64 ≠ 0#64 ∧
        nodePtr ≠ 0#64 ∧
        (dqRo = .full ∨ dqRo = .discarded) ∧
        keyPtr.toNat + keyBytes.length ≤ 2 ^ 64 ∧
        keyBytes.length < 2 ^ 64 ∧
        HashBucketsWf bc (thisPtr + 16#64) buckets nodes HashNodeRo.ptr HashNodeRo.hash ∧
        EqualKeysContiguous HashNodeRo.key nodes ∧
        HashConsistentWith hashFn HashNodeRo.key HashNodeRo.hash nodes⌝ ∗
      ptsToU64 thisPtr .full bucketsPtr ∗
      ptsToU64 (thisPtr + 8#64) .full bc ∗
      ptsToU64 (thisPtr + 24#64) .full size ∗
      CxxBucketListAt bucketBlock bucketsPtr bc buckets ∗
      HashChainSvOwn dqRo (thisPtr + 16#64) nodes ∗
      ptsToUninit nodePtr 16 ∗
      ptsToU64 (nodePtr + 16#64) dqRo keyPtr ∗
      ptsToU64 (nodePtr + 24#64) dqRo (BitVec.ofNat 64 keyBytes.length) ∗
      ptsTo keyPtr dqKey keyBytes ∗
      allocPre)
    (fun _ rs =>
      ⌜rs = [nodePtr]⌝ ∗
      ∃ₛ (bucketsPtr' bc' : BitVec 64) (buckets' : List (BitVec 64)) (ns' : List HashNodeRo),
        let buckets'' :=
          nodeInsertMultiBucketsAfterPrep (thisPtr + 16#64) nodePtr bc' h keyBytes buckets' ns'
        let ns'' := nodeInsertMultiChain bc' newNode HashNodeRo.hash HashNodeRo.key ns'
        ⌜bc' ≠ 0#64 ∧
          HashBucketsWf bc' (thisPtr + 16#64) buckets'' ns'' HashNodeRo.ptr HashNodeRo.hash ∧
          EqualKeysContiguous HashNodeRo.key ns'' ∧
          HashConsistentWith hashFn HashNodeRo.key HashNodeRo.hash ns'' ∧
          (newNode :: nodes).Perm ns'' ∧
          ns''.length = nodes.length + 1⌝ ∗
        ptsToU64 thisPtr .full bucketsPtr' ∗
        ptsToU64 (thisPtr + 8#64) .full bc' ∗
        ptsToU64 (thisPtr + 24#64) .full (size + 1#64) ∗
        CxxBucketListAt bucketBlock bucketsPtr' bc' buckets'' ∗
        HashChainSvOwn dqRo (thisPtr + 16#64) ns'' ∗
        postAlloc bc')
    (fun rb => by
      dsimp only [hashTableNodeInsertMultiSpec]
      refine pure_sepConj_elim_left fun ⟨h0, h1, hrest⟩ => ?_
      exact pure_intro_left ⟨by simp [aapcs64GprVals, h0, h1], hrest⟩)
    (fun _ rb' => by
      dsimp only [hashTableNodeInsertMultiSpec]
      refine pure_sepConj_elim_left fun hrs => ?_
      have hx0 : rb'.x0 = nodePtr := by simpa [aapcs64GprVals] using congrArg (fun l => l.getD 0 0#64) hrs
      exact pure_intro_left hx0)
    (fun envCtx _ _ _ hEnvCalls => by
      have hLow := hashTableNodeInsertMulti_lowerSoundWith onExit pl' ctx envCtx
        (Nat.max hashStack prepStack)
        (fun d => Arm64ExtCallee.stackOf 2 (hashTableNodeInsertMultiStackNeed hashStack prepStack) callees d.sym)
        hCode' hVen'
        (hashNodeInsertMulti_callees_stackLe hashStack prepStack callees rfl rfl)
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro desc hdesc
          simp only [hashTableNodeInsertMulti_hints, List.mem_cons, List.not_mem_nil, or_false] at hdesc
          rcases hdesc with rfl | rfl
          · refine ⟨rfl, rfl, ?_⟩
            change pl.resolveTarget (.sym "_ZNSt3__113__hash_memoryEPKvm" false) 0 = _
            simp [LinkPlacement.resolveTarget, Arm64ExtCallee.symAddrOf, callees, Arm64ExtCallee.ofAbiCallOk]
          · refine ⟨rfl, ?_, ?_⟩
            · change pl.undefWeak (hashNodeInsertMultiSymMap prepSym stdHashTableNodeInsertMultiPrepareSym) = false
              simp [hashNodeInsertMultiSymMap, hPrepDef]
            · change pl.resolveTarget (.sym (hashNodeInsertMultiSymMap prepSym stdHashTableNodeInsertMultiPrepareSym) true) 0 = _
              simp [hashNodeInsertMultiSymMap, LinkPlacement.resolveTarget,
                Arm64ExtCallee.symAddrOf, callees, Arm64ExtCallee.ofAbiCallOk]))
      rw [hEntryAddr] at hLow
      exact hLow)
    (fun xs hLen => by
      match xs with
      | [a0, a1] =>
        refine Entails.trans (sepConj_elim_right _ _) ?_
        prog_inline
        intro ab _
        refine pure_sepConj_elim_left fun ⟨hxs, hsent, hnode, hdqRo, hkb, hkl, hwf, heqc, hcons⟩ => ?_
        have ha0 : a0 = thisPtr := by simpa using congrArg (fun l => l.getD 0 0#64) hxs
        have ha1 : a1 = nodePtr := by simpa using congrArg (fun l => l.getD 1 0#64) hxs
        subst a0; subst a1
        have h16 : ptsToUninit nodePtr 16 = (ptsToUninit nodePtr 8 ∗ ptsToUninit (nodePtr + 8#64) 8) :=
          ProofLib.Core.V5.ptsToUninit_split_at nodePtr 8 8 (by omega)
        rw [h16]
        prog_steps_block
        prog_ext_call! => rHash
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun hr => ?_
        have hr' : rHash = h := by simpa using hr
        subst rHash
        prog_steps_block
        -- Freeze `ptsToU64 (nodePtr + 8#64) .full h` to `dqRo` before calling `__node_insert_multi_prepare`
        -- (`Op.call` unconditionally absorbs `|==>` via `instElimBupdWpOpsProgCall`).
        refine Entails.trans ?_ (@AtomSep.IPM.ElimBupd.elim_bupd _ arm64V4Arch.logic _
          (ProofLib.Core.V5.instElimBupdWpOpsProgCall arm64V4Arch _ _ _ _ _ _ _ _ _ _ _))
        refine Entails.trans (by sep_perm : _ ⊢
          ptsToU64 (nodePtr + 8#64) .full h ∗
          (ptsToU64 thisPtr .full bucketsPtr ∗
            ptsToU64 (thisPtr + 8#64) .full bc ∗
            ptsToU64 (thisPtr + 24#64) .full size ∗
            CxxBucketListAt bucketBlock bucketsPtr bc buckets ∗
            HashChainSvOwn dqRo (thisPtr + 16#64) nodes ∗
            ptsToUninit nodePtr 8 ∗
            ptsToU64 (nodePtr + 16#64) dqRo keyPtr ∗
            ptsToU64 (nodePtr + 24#64) dqRo (BitVec.ofNat 64 keyBytes.length) ∗
            ptsTo keyPtr dqKey keyBytes ∗
            allocPre)) ?_
        refine Entails.trans (sepConj_mono_left _ (ptsToU64_full_bupd_dqRo hdqRo)) ?_
        refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
        prog_ext_call! => rPn
        rw [sepExists_sepConj_left]
        refine sepExists_elim fun bucketsPtr' => ?_
        rw [sepExists_sepConj_left]
        refine sepExists_elim fun bc' => ?_
        rw [sepExists_sepConj_left]
        refine sepExists_elim fun buckets' => ?_
        rw [sepExists_sepConj_left]
        refine sepExists_elim fun ns' => ?_
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hrPn, hbc', hwf', heqc', hcons', hperm'⟩ => ?_
        have hrPn' : rPn = hashTableMultiPrepareResult bc' h
            (buckets'.getD (constrainHash h bc').toNat 0#64) keyBytes
            HashNodeRo.ptr HashNodeRo.hash HashNodeRo.key
            (ns'.dropWhile (fun n => (constrainHash n.hash bc').toNat != (constrainHash h bc').toNat)) := by
          simpa using hrPn
        subst rPn
        prog_steps_block
        -- Extract `∀ n ∈ ns', n.ptr ≠ 0#64`, unpack `CxxBucketListAt` (`bc' ≠ 0#64`),
        -- and pack `HashNodeRoFields dqRo newNode` once for all splice paths.
        refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
            (hashChainSvOwn_all_ptr_ne_zero dqRo (thisPtr + 16#64) ns'))))))) ?_
        refine Entails.trans (by sep_perm : _ ⊢
          ⌜∀ n ∈ ns', n.ptr ≠ 0#64⌝ ∗
          (CxxBucketListAt bucketBlock bucketsPtr' bc' buckets' ∗
            (ptsToU64 (nodePtr + 8#64) dqRo h ∗
              ptsToU64 (nodePtr + 16#64) dqRo keyPtr ∗
              ptsToU64 (nodePtr + 24#64) dqRo (BitVec.ofNat 64 keyBytes.length) ∗
              ptsTo keyPtr dqKey keyBytes) ∗
            ptsToU64 thisPtr .full bucketsPtr' ∗
            ptsToU64 (thisPtr + 8#64) .full bc' ∗
            ptsToU64 (thisPtr + 24#64) .full size ∗
            HashChainSvOwn dqRo (thisPtr + 16#64) ns' ∗
            ptsToUninit nodePtr 8 ∗
            postAlloc bc')) ?_
        refine pure_sepConj_elim_left fun hallNe => ?_
        unfold CxxBucketListAt
        rw [ite_eq_right hbc', sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hbLen, hbcLt, hbcIff⟩ => ?_
        have hNewFields :
            (ptsToU64 (nodePtr + 8#64) dqRo h ∗
              ptsToU64 (nodePtr + 16#64) dqRo keyPtr ∗
              ptsToU64 (nodePtr + 24#64) dqRo (BitVec.ofNat 64 keyBytes.length) ∗
              ptsTo keyPtr dqKey keyBytes) ⊢ HashNodeRoFields dqRo newNode := by
          unfold HashNodeRoFields
          exact pure_intro_left ⟨hnode, hkl⟩
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hNewFields)) ?_
        refine Entails.trans (by sep_perm : _ ⊢
          HashNodeRoFields dqRo newNode ∗
          PtsToU64Array bucketsPtr' .full buckets' ∗
          bucketBlock bucketsPtr' (bc'.toNat * 8) ∗
          ptsToU64 thisPtr .full bucketsPtr' ∗
          ptsToU64 (thisPtr + 8#64) .full bc' ∗
          ptsToU64 (thisPtr + 24#64) .full size ∗
          HashChainSvOwn dqRo (thisPtr + 16#64) ns' ∗
          ptsToUninit nodePtr 8 ∗
          postAlloc bc') ?_
        -- Local `MidProg` block helpers sharing `(prog, ext, ab, post)`.
        let sentinel := thisPtr + 16#64
        let chBv := constrainHash h bc'
        let bptr' := buckets'.getD chBv.toNat 0#64
        let suf' := ns'.dropWhile (fun n => (constrainHash n.hash bc').toNat != chBv.toNat)
        let pn := hashTableMultiPrepareResult bc' h bptr' keyBytes
          HashNodeRo.ptr HashNodeRo.hash HashNodeRo.key suf'
        let buckets'' := nodeInsertMultiBucketsAfterPrep sentinel nodePtr bc' h keyBytes buckets' ns'
        let ns'' := nodeInsertMultiChain bc' newNode HashNodeRo.hash HashNodeRo.key ns'
        let postK : List Val → SepProp := fun rets =>
          matchGprList 1 rets fun rs =>
            ⌜rs = [nodePtr]⌝ ∗
            ∃ₛ (bucketsPtr' bc' : BitVec 64) (buckets' : List (BitVec 64)) (ns' : List HashNodeRo),
              let buckets'' := nodeInsertMultiBucketsAfterPrep (thisPtr + 16#64) nodePtr bc' h keyBytes buckets' ns'
              let ns'' := nodeInsertMultiChain bc' newNode HashNodeRo.hash HashNodeRo.key ns'
              ⌜bc' ≠ 0#64 ∧
                HashBucketsWf bc' (thisPtr + 16#64) buckets'' ns'' HashNodeRo.ptr HashNodeRo.hash ∧
                EqualKeysContiguous HashNodeRo.key ns'' ∧
                HashConsistentWith hashFn HashNodeRo.key HashNodeRo.hash ns'' ∧
                (newNode :: nodes).Perm ns'' ∧
                ns''.length = nodes.length + 1⌝ ∗
              ptsToU64 thisPtr .full bucketsPtr' ∗
              ptsToU64 (thisPtr + 8#64) .full bc' ∗
              ptsToU64 (thisPtr + 24#64) .full (size + 1#64) ∗
              CxxBucketListAt bucketBlock bucketsPtr' bc' buckets'' ∗
              HashChainSvOwn dqRo (thisPtr + 16#64) ns'' ∗
              postAlloc bc'
        let wpB : BlockId → List Val → SepProp :=
          wpBlockTerm
            (progArch arm64V4Arch .erased
              (Arm64ExtCallee.progOf 2 0 hashTableNodeInsertMulti_l2
                (FrameChunksAbLayout hashTableNodeInsertMulti_hints.frameSize hashTableNodeInsertMulti_hints.chunks))
              (Arm64ExtCallee.envCtxOf 2 (pl.atomAddr real.id) callees) { tlsBase := 0#64 } (fun o _ => onExit o))
            .erased (Arm64ExtCallee.envCtxOf 2 (pl.atomAddr real.id) callees) { tlsBase := 0#64 }
            hashTableNodeInsertMulti_l2 ab postK postK (fun o _ => onExit o)
        -- Cutpoint 1: Epilogue (block 19): increments `size` by 1 and returns `nodePtr`.
        have hBlk19 :
            (buckets''.length = bc'.toNat) →
            HashBucketsWf bc' sentinel buckets'' ns'' HashNodeRo.ptr HashNodeRo.hash →
            EqualKeysContiguous HashNodeRo.key ns'' →
            HashConsistentWith hashFn HashNodeRo.key HashNodeRo.hash ns'' →
            (newNode :: nodes).Perm ns'' →
            ns''.length = nodes.length + 1 →
            (ptsToU64 thisPtr .full bucketsPtr' ∗
              ptsToU64 (thisPtr + 8#64) .full bc' ∗
              ptsToU64 (thisPtr + 24#64) .full size ∗
              PtsToU64Array bucketsPtr' .full buckets'' ∗
              bucketBlock bucketsPtr' (bc'.toNat * 8) ∗
              HashChainSvOwn dqRo sentinel ns'' ∗
              postAlloc bc') ⊢
            wpB 19 [Val.int .w64 nodePtr, Val.int .w64 thisPtr] := by
          intro hlen'' hwf'' heqc'' hcons'' hperm'' hnsLen''
          dsimp only [wpB, postK]
          prog_steps_block
          dsimp only [matchGprList]
          refine Entails.trans ?_ (pure_intro_left (φ := [nodePtr] = [nodePtr]) rfl)
          refine Entails.trans ?_ (sepExists_intro _ bucketsPtr')
          refine Entails.trans ?_ (sepExists_intro _ bc')
          refine Entails.trans ?_ (sepExists_intro _ buckets')
          refine Entails.trans ?_ (sepExists_intro _ ns')
          refine Entails.trans ?_ (pure_intro_left ⟨hbc', hwf'', heqc'', hcons'', hperm'', hnsLen''⟩)
          have hBkList : (PtsToU64Array bucketsPtr' .full buckets'' ∗ bucketBlock bucketsPtr' (bc'.toNat * 8)) ⊢
              CxxBucketListAt bucketBlock bucketsPtr' bc' buckets'' := by
            unfold CxxBucketListAt
            rw [ite_eq_right hbc']
            exact pure_intro_left ⟨hlen'', hbcLt, hbcIff⟩
          refine Entails.trans (by sep_perm : _ ⊢
            ptsToU64 thisPtr .full bucketsPtr' ∗
            ptsToU64 (thisPtr + 8#64) .full bc' ∗
            ptsToU64 (thisPtr + 24#64) .full (size + 1#64) ∗
            (PtsToU64Array bucketsPtr' .full buckets'' ∗ bucketBlock bucketsPtr' (bc'.toNat * 8)) ∗
            HashChainSvOwn dqRo sentinel ns'' ∗
            postAlloc bc') ?_
          exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hBkList)))
        -- Cutpoint 2: Block 16 (`pn ≠ 0` bucket update: `buckets'[nextCh] = nodePtr`) → Block 19.
        have hBlk16 : ∀ (nextCh : BitVec 64),
            nextCh.toNat < buckets'.length →
            buckets'' = buckets'.set nextCh.toNat nodePtr →
            buckets''.length = bc'.toNat →
            HashBucketsWf bc' sentinel buckets'' ns'' HashNodeRo.ptr HashNodeRo.hash →
            EqualKeysContiguous HashNodeRo.key ns'' →
            HashConsistentWith hashFn HashNodeRo.key HashNodeRo.hash ns'' →
            (newNode :: nodes).Perm ns'' →
            ns''.length = nodes.length + 1 →
            (ptsToU64 thisPtr .full bucketsPtr' ∗
              ptsToU64 (thisPtr + 8#64) .full bc' ∗
              ptsToU64 (thisPtr + 24#64) .full size ∗
              PtsToU64Array bucketsPtr' .full buckets' ∗
              bucketBlock bucketsPtr' (bc'.toNat * 8) ∗
              HashChainSvOwn dqRo sentinel ns'' ∗
              postAlloc bc') ⊢
            wpB 16 [Val.int .w64 nodePtr, Val.int .w64 thisPtr, Val.int .w64 nextCh] := by
          intro nextCh hlt hbkSet hlen'' hwf'' heqc'' hcons'' hperm'' hnsLen''
          dsimp only [wpB]
          rw [ptsToU64Array_focus_shl3 hlt]
          prog_steps_block
          refine Entails.trans (by sep_perm : _ ⊢
            ptsToU64 thisPtr .full bucketsPtr' ∗
            ptsToU64 (thisPtr + 8#64) .full bc' ∗
            ptsToU64 (thisPtr + 24#64) .full size ∗
            (ptsToU64 (bucketsPtr' + (nextCh <<< 3#64)) .full nodePtr ∗
             PtsToArrayHole (fun j => bucketsPtr' + BitVec.ofNat 64 (8 * j)) .full Arm64.leBytes64 0 buckets' nextCh.toNat) ∗
            bucketBlock bucketsPtr' (bc'.toNat * 8) ∗
            HashChainSvOwn dqRo sentinel ns'' ∗
            postAlloc bc') ?_
          refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_left _ (ptsToU64Array_unfocus_shl3 (xs := buckets') (idx := nextCh) (v := nodePtr)))))) ?_
          rw [← hbkSet]
          exact hBlk19 hlen'' hwf'' heqc'' hcons'' hperm'' hnsLen''
        -- Cutpoint 3: Block 18 (`pn = 0` second bucket update: `b1[nextCh] = nodePtr`) → Block 19.
        have hBlk18 : ∀ (b1 : List (BitVec 64)) (nextCh : BitVec 64),
            nextCh.toNat < b1.length →
            buckets'' = b1.set nextCh.toNat nodePtr →
            buckets''.length = bc'.toNat →
            HashBucketsWf bc' sentinel buckets'' ns'' HashNodeRo.ptr HashNodeRo.hash →
            EqualKeysContiguous HashNodeRo.key ns'' →
            HashConsistentWith hashFn HashNodeRo.key HashNodeRo.hash ns'' →
            (newNode :: nodes).Perm ns'' →
            ns''.length = nodes.length + 1 →
            (ptsToU64 thisPtr .full bucketsPtr' ∗
              ptsToU64 (thisPtr + 8#64) .full bc' ∗
              ptsToU64 (thisPtr + 24#64) .full size ∗
              PtsToU64Array bucketsPtr' .full b1 ∗
              bucketBlock bucketsPtr' (bc'.toNat * 8) ∗
              HashChainSvOwn dqRo sentinel ns'' ∗
              postAlloc bc') ⊢
            wpB 18 [Val.int .w64 nextCh, Val.int .w64 nodePtr, Val.int .w64 thisPtr, Val.int .w64 bucketsPtr'] := by
          intro b1 nextCh hlt hbkSet hlen'' hwf'' heqc'' hcons'' hperm'' hnsLen''
          dsimp only [wpB]
          rw [ptsToU64Array_focus_shl3 hlt]
          prog_steps_block
          refine Entails.trans (by sep_perm : _ ⊢
            ptsToU64 thisPtr .full bucketsPtr' ∗
            ptsToU64 (thisPtr + 8#64) .full bc' ∗
            ptsToU64 (thisPtr + 24#64) .full size ∗
            (ptsToU64 (bucketsPtr' + (nextCh <<< 3#64)) .full nodePtr ∗
             PtsToArrayHole (fun j => bucketsPtr' + BitVec.ofNat 64 (8 * j)) .full Arm64.leBytes64 0 b1 nextCh.toNat) ∗
            bucketBlock bucketsPtr' (bc'.toNat * 8) ∗
            HashChainSvOwn dqRo sentinel ns'' ∗
            postAlloc bc') ?_
          refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_left _ (ptsToU64Array_unfocus_shl3 (xs := b1) (idx := nextCh) (v := nodePtr)))))) ?_
          rw [← hbkSet]
          exact hBlk19 hlen'' hwf'' heqc'' hcons'' hperm'' hnsLen''
        -- Cutpoint 4: Block 4 (`pn ≠ 0` splice after `pn`).
        have hBlk4 : pn ≠ 0#64 →
            (HashNodeRoFields dqRo newNode ∗
              PtsToU64Array bucketsPtr' .full buckets' ∗
              bucketBlock bucketsPtr' (bc'.toNat * 8) ∗
              ptsToU64 thisPtr .full bucketsPtr' ∗
              ptsToU64 (thisPtr + 8#64) .full bc' ∗
              ptsToU64 (thisPtr + 24#64) .full size ∗
              HashChainSvOwn dqRo sentinel ns' ∗
              ptsToUninit nodePtr 8 ∗
              postAlloc bc') ⊢
            wpB 4 [Val.int .w64 pn, Val.int .w64 bc', Val.int .w64 chBv, Val.int .w64 (bc' - 1#64),
               Val.int .w64 nodePtr, Val.int .w64 thisPtr] := by
          intro hpnNe
          dsimp only [wpB]
          have hbNe : bptr' ≠ 0#64 := by
            intro hb0
            have hpn0 : pn = 0#64 := by dsimp only [pn, hashTableMultiPrepareResult]; rw [hb0]; rfl
            exact hpnNe hpn0
          obtain ⟨pre, mid1, mid2, suf0, hnsSplit2, _, hpnEq, _, hns''Eq,
            hbkEq, hlenBk, hwf'', heqc'', hcons'', hperm'', hnsLen''⟩ :=
            nodeInsertMulti_nonempty_facts (hashFn := hashFn) (sentinel := sentinel) (nodePtr := nodePtr)
              (keyPtr := keyPtr) (dqKey := dqKey) hbc' hnode hwf' heqc' hcons' hperm' hallNe hbNe
          have hlen'' : buckets''.length = bc'.toNat := hlenBk.trans hbLen
          -- Split `HashChainSvOwn dqRo sentinel ns'` at `pn = hashLastPtr sentinel (pre ++ mid1)`.
          rw [hnsSplit2, hashChainSvOwn_append, ← hpnEq]
          cases htail : mid2 ++ suf0 with
          | nil =>
            rw [hashChainSvOwn_nil]
            prog_steps_block
            have hbkStay : buckets'' = buckets' := by
              dsimp only [buckets'', h]; rw [hbkEq]; unfold nodeInsertMultiBuckets
              rw [ite_eq_left (by simpa [pn, bptr', suf', chBv, h] using hpnNe), htail]
              dsimp only [hashHeadPtr]; simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
            have hChain :
                (HashPrefixSvOwn dqRo sentinel (pre ++ mid1) ∗
                  ptsToU64 pn .full nodePtr ∗
                  HashNodeRoFields dqRo newNode ∗
                  ptsToU64 nodePtr .full 0#64) ⊢ HashChainSvOwn dqRo sentinel ns'' := by
              dsimp only [ns'']
              rw [hns''Eq, htail, hashChainSvOwn_append, ← hpnEq, hashChainSvOwn_cons, hashChainSvOwn_nil]
              exact Entails.rfl
            refine Entails.trans (by sep_perm : _ ⊢
              ptsToU64 thisPtr .full bucketsPtr' ∗
              ptsToU64 (thisPtr + 8#64) .full bc' ∗
              ptsToU64 (thisPtr + 24#64) .full size ∗
              PtsToU64Array bucketsPtr' .full buckets' ∗
              bucketBlock bucketsPtr' (bc'.toNat * 8) ∗
              (HashPrefixSvOwn dqRo sentinel (pre ++ mid1) ∗
                ptsToU64 pn .full nodePtr ∗
                HashNodeRoFields dqRo newNode ∗
                ptsToU64 nodePtr .full 0#64) ∗
              postAlloc bc') ?_
            refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hChain)))))) ?_
            rw [← hbkStay]
            exact hBlk19 hlen'' hwf'' heqc'' hcons'' hperm'' hnsLen''
          | cons n0 rest =>
            rw [hashChainSvOwn_cons]
            have hN0Def : HashNodeRoFields dqRo n0 =
                (⌜n0.ptr ≠ 0#64 ∧ n0.key.length < 2 ^ 64⌝ ∗
                  ptsToU64 (n0.ptr + 8#64) dqRo n0.hash ∗
                  ptsToU64 (n0.ptr + 16#64) dqRo n0.keyPtr ∗
                  ptsToU64 (n0.ptr + 24#64) dqRo (BitVec.ofNat 64 n0.key.length) ∗
                  ptsTo n0.keyPtr n0.dqKey n0.key) := rfl
            rw [hN0Def]
            refine Entails.trans (by sep_perm : _ ⊢
              ⌜n0.ptr ≠ 0#64 ∧ n0.key.length < 2 ^ 64⌝ ∗
              (HashNodeRoFields dqRo newNode ∗
                PtsToU64Array bucketsPtr' .full buckets' ∗
                bucketBlock bucketsPtr' (bc'.toNat * 8) ∗
                ptsToU64 thisPtr .full bucketsPtr' ∗
                ptsToU64 (thisPtr + 8#64) .full bc' ∗
                ptsToU64 (thisPtr + 24#64) .full size ∗
                HashPrefixSvOwn dqRo sentinel (pre ++ mid1) ∗
                ptsToU64 pn .full n0.ptr ∗
                ptsToU64 (n0.ptr + 8#64) dqRo n0.hash ∗
                ptsToU64 (n0.ptr + 16#64) dqRo n0.keyPtr ∗
                ptsToU64 (n0.ptr + 24#64) dqRo (BitVec.ofNat 64 n0.key.length) ∗
                ptsTo n0.keyPtr n0.dqKey n0.key ∗
                HashChainSvOwn dqRo n0.ptr rest ∗
                ptsToUninit nodePtr 8 ∗
                postAlloc bc')) ?_
            refine pure_sepConj_elim_left fun ⟨hn0Ne, hn0Len⟩ => ?_
            prog_steps_block
            have hn0Beq : (n0.ptr == 0#64) = false := beq_false_of_ne hn0Ne
            rw [hn0Beq]; simp only [Bool.false_eq_true, ↓reduceIte]
            prog_steps_block
            -- Reassemble `HashChainSvOwn dqRo sentinel ns''` right now (done with all node pointers!).
            have hChain :
                (HashPrefixSvOwn dqRo sentinel (pre ++ mid1) ∗
                  ptsToU64 pn .full nodePtr ∗
                  HashNodeRoFields dqRo newNode ∗
                  ptsToU64 nodePtr .full n0.ptr ∗
                  ptsToU64 (n0.ptr + 8#64) dqRo n0.hash ∗
                  ptsToU64 (n0.ptr + 16#64) dqRo n0.keyPtr ∗
                  ptsToU64 (n0.ptr + 24#64) dqRo (BitVec.ofNat 64 n0.key.length) ∗
                  ptsTo n0.keyPtr n0.dqKey n0.key ∗
                  HashChainSvOwn dqRo n0.ptr rest) ⊢ HashChainSvOwn dqRo sentinel ns'' := by
              dsimp only [ns'']
              rw [hns''Eq, htail, hashChainSvOwn_append, ← hpnEq, hashChainSvOwn_cons, hashChainSvOwn_cons, hN0Def]
              refine Entails.trans (by sep_perm : _ ⊢
                ptsToU64 pn .full nodePtr ∗
                HashNodeRoFields dqRo newNode ∗
                ptsToU64 nodePtr .full n0.ptr ∗
                (ptsToU64 (n0.ptr + 8#64) dqRo n0.hash ∗
                  ptsToU64 (n0.ptr + 16#64) dqRo n0.keyPtr ∗
                  ptsToU64 (n0.ptr + 24#64) dqRo (BitVec.ofNat 64 n0.key.length) ∗
                  ptsTo n0.keyPtr n0.dqKey n0.key) ∗
                HashChainSvOwn dqRo n0.ptr rest ∗
                HashPrefixSvOwn dqRo sentinel (pre ++ mid1)) ?_
              refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                (sepConj_mono_left _ (pure_intro_left (And.intro hn0Ne hn0Len)))))) ?_
              sep_perm
            refine Entails.trans (by sep_perm : _ ⊢
              ptsToU64 thisPtr .full bucketsPtr' ∗
              ptsToU64 (thisPtr + 8#64) .full bc' ∗
              ptsToU64 (thisPtr + 24#64) .full size ∗
              PtsToU64Array bucketsPtr' .full buckets' ∗
              bucketBlock bucketsPtr' (bc'.toNat * 8) ∗
              (HashPrefixSvOwn dqRo sentinel (pre ++ mid1) ∗
                ptsToU64 pn .full nodePtr ∗
                HashNodeRoFields dqRo newNode ∗
                ptsToU64 nodePtr .full n0.ptr ∗
                ptsToU64 (n0.ptr + 8#64) dqRo n0.hash ∗
                ptsToU64 (n0.ptr + 16#64) dqRo n0.keyPtr ∗
                ptsToU64 (n0.ptr + 24#64) dqRo (BitVec.ofNat 64 n0.key.length) ∗
                ptsTo n0.keyPtr n0.dqKey n0.key ∗
                HashChainSvOwn dqRo n0.ptr rest) ∗
              postAlloc bc') ?_
            refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hChain)))))) ?_
            -- Handle the 3 `constrainHash n0.hash bc'` branches.
            let nextCh := constrainHash n0.hash bc'
            have hnextLt : nextCh.toNat < buckets'.length := by
              rw [hbLen]; exact constrainHash_lt hbc'
            have hbkCond : buckets'' = if nextCh ≠ chBv then buckets'.set nextCh.toNat nodePtr else buckets' := by
              dsimp only [buckets'', nextCh, chBv, h]; rw [hbkEq]; unfold nodeInsertMultiBuckets
              rw [ite_eq_left (by simpa [pn, bptr', suf', chBv, h] using hpnNe), htail]
              dsimp only [hashHeadPtr, hashHeadHash]
              by_cases hne : constrainHash n0.hash bc' ≠ constrainHash (hashFn keyBytes) bc'
              · have hneNat : (constrainHash n0.hash bc').toNat ≠ (constrainHash (hashFn keyBytes) bc').toNat :=
                  fun heq => hne (BitVec.eq_of_toNat_eq heq)
                have h1 : (n0.ptr ≠ 0#64 ∧
                    (constrainHash n0.hash bc').toNat ≠ (constrainHash (hashFn keyBytes) bc').toNat) = True :=
                  eq_true ⟨hn0Ne, hneNat⟩
                have h2 : (constrainHash n0.hash bc' ≠ constrainHash (hashFn keyBytes) bc') = True := eq_true hne
                simp only [h1, h2, ↓reduceIte]
              · have heqNat : ¬(n0.ptr ≠ 0#64 ∧
                    (constrainHash n0.hash bc').toNat ≠ (constrainHash (hashFn keyBytes) bc').toNat) := by
                  intro ⟨_, hneNat⟩
                  exact hne (fun heq => hneNat (congrArg BitVec.toNat heq))
                simp only [heqNat, hne, ↓reduceIte]
            by_cases hpow : (bc' &&& (bc' - 1#64)) = 0#64
            · have hpowBeq : (bc' &&& (bc' - 1#64) == 0#64) = true := beq_iff_eq.mpr hpow
              rw [hpowBeq]; simp only [↓reduceIte]
              prog_steps_block
              have hnextEq : (n0.hash &&& (bc' - 1#64)) = nextCh := (constrainHash_eq_and hpow).symm
              rw [hnextEq]
              by_cases hsame : nextCh = chBv
              · have hsameBeq : (nextCh == chBv) = true := beq_iff_eq.mpr hsame
                rw [hsameBeq]; simp only [↓reduceIte]
                have hbkStay : buckets'' = buckets' := by
                  rw [hbkCond, ite_eq_right (Classical.not_not.mpr hsame)]
                rw [← hbkStay]
                exact hBlk19 hlen'' hwf'' heqc'' hcons'' hperm'' hnsLen''
              · have hsameBeq : (nextCh == chBv) = false := beq_false_of_ne hsame
                rw [hsameBeq]; simp only [Bool.false_eq_true, ↓reduceIte]
                have hbkSet : buckets'' = buckets'.set nextCh.toNat nodePtr := by rw [hbkCond, ite_eq_left hsame]
                exact hBlk16 nextCh hnextLt hbkSet hlen'' hwf'' heqc'' hcons'' hperm'' hnsLen''
            · have hpowBeq : (bc' &&& (bc' - 1#64) == 0#64) = false := beq_false_of_ne hpow
              rw [hpowBeq]; simp only [Bool.false_eq_true, ↓reduceIte]
              prog_steps_block
              -- `block 6`: `n0.hash < bc'`?
              have hBlk8 : ∀ (cand : BitVec 64), cand = nextCh →
                  (ptsToU64 thisPtr .full bucketsPtr' ∗
                    ptsToU64 (thisPtr + 8#64) .full bc' ∗
                    ptsToU64 (thisPtr + 24#64) .full size ∗
                    PtsToU64Array bucketsPtr' .full buckets' ∗
                    bucketBlock bucketsPtr' (bc'.toNat * 8) ∗
                    HashChainSvOwn dqRo sentinel ns'' ∗
                    postAlloc bc') ⊢
                  wpB 8 [Val.int .w64 chBv, Val.int .w64 nodePtr, Val.int .w64 thisPtr, Val.int .w64 cand] := by
                intro cand hcand; subst hcand
                dsimp only [wpB]
                prog_steps_block
                by_cases hne : nextCh ≠ chBv
                · have hneB : (nextCh != chBv) = true := bne_iff_ne.mpr hne
                  rw [hneB]; simp only [↓reduceIte]
                  have hbkSet : buckets'' = buckets'.set nextCh.toNat nodePtr := by rw [hbkCond, ite_eq_left hne]
                  exact hBlk16 nextCh hnextLt hbkSet hlen'' hwf'' heqc'' hcons'' hperm'' hnsLen''
                · have hneB : (nextCh != chBv) = false := bne_eq_false_iff_eq.mpr (Classical.not_not.mp hne)
                  rw [hneB]; simp only [Bool.false_eq_true, ↓reduceIte]
                  prog_steps_block
                  have hbkStay : buckets'' = buckets' := by rw [hbkCond, ite_eq_right hne]
                  rw [← hbkStay]
                  exact hBlk19 hlen'' hwf'' heqc'' hcons'' hperm'' hnsLen''
              by_cases hlt : n0.hash < bc'
              · have hltB : n0.hash.ult bc' = true := BitVec.ult_iff_lt.mpr hlt
                rw [hltB]; simp only [↓reduceIte]
                exact hBlk8 n0.hash (constrainHash_eq_self hpow hlt).symm
              · have hltB : n0.hash.ult bc' = false := Bool.eq_false_iff.mpr fun h1 => hlt (BitVec.ult_iff_lt.mp h1)
                rw [hltB]; simp only [Bool.false_eq_true, ↓reduceIte]
                prog_steps_block
                exact hBlk8 _ (by
                  dsimp only [nextCh]
                  rw [constrainHash_eq_msub hpow hlt]
                  have hbcNat : bc'.toNat ≠ 0 := fun h0 => hbc' (BitVec.eq_of_toNat_eq h0)
                  simp [ProofLib.V4.evalBinOp, hbcNat])
        -- Cutpoint 5: Block 11 (`pn = 0` empty-bucket prepend).
        have hBlk11 : pn = 0#64 →
            (HashNodeRoFields dqRo newNode ∗
              PtsToU64Array bucketsPtr' .full buckets' ∗
              bucketBlock bucketsPtr' (bc'.toNat * 8) ∗
              ptsToU64 thisPtr .full bucketsPtr' ∗
              ptsToU64 (thisPtr + 8#64) .full bc' ∗
              ptsToU64 (thisPtr + 24#64) .full size ∗
              HashChainSvOwn dqRo sentinel ns' ∗
              ptsToUninit nodePtr 8 ∗
              postAlloc bc') ⊢
            wpB 11 [Val.int .w64 bc', Val.int .w64 chBv, Val.int .w64 (bc' - 1#64),
               Val.int .w64 nodePtr, Val.int .w64 thisPtr] := by
          intro hpn0
          dsimp only [wpB]
          have hb0 : bptr' = 0#64 := by
            exact Classical.byContradiction fun hbNe => by
              obtain ⟨_, _, _, _, _, _, _, hpnNe, _, _, _, _, _, _, _, _⟩ :=
                nodeInsertMulti_nonempty_facts (hashFn := hashFn) (sentinel := sentinel) (nodePtr := nodePtr)
                  (keyPtr := keyPtr) (dqKey := dqKey) hbc' hnode hwf' heqc' hcons' hperm' hallNe hbNe
              exact hpnNe hpn0
          obtain ⟨_, hnsEq, hbkEq, hlenBk, hwf'', heqc'', hcons'', hperm'', hnsLen''⟩ :=
            nodeInsertMulti_empty_facts (hashFn := hashFn) (sentinel := sentinel) (nodePtr := nodePtr)
              (keyPtr := keyPtr) (dqKey := dqKey) hbc' hsent hnode hwf' heqc' hcons' hperm' hallNe hb0
          have hlen'' : buckets''.length = bc'.toNat := hlenBk.trans hbLen
          have hchLt : chBv.toNat < buckets'.length := by rw [hbLen]; exact constrainHash_lt hbc'
          rw [ptsToU64Array_focus_shl3 hchLt]
          cases hnsCase : ns' with
          | nil =>
            rw [hashChainSvOwn_nil]
            prog_steps_block
            have hbkSet : buckets'' = buckets'.set chBv.toNat sentinel := by
              dsimp only [buckets'', chBv, h]; rw [hbkEq]; simp [hnsCase, nodeInsertMultiBuckets]
            have hChain :
                (ptsToU64 sentinel .full nodePtr ∗
                  HashNodeRoFields dqRo newNode ∗
                  ptsToU64 nodePtr .full 0#64) ⊢ HashChainSvOwn dqRo sentinel ns'' := by
              dsimp only [ns'']
              rw [hnsEq, hnsCase, hashChainSvOwn_cons, hashChainSvOwn_nil]
              exact Entails.rfl
            refine Entails.trans (by sep_perm : _ ⊢
              ptsToU64 thisPtr .full bucketsPtr' ∗
              ptsToU64 (thisPtr + 8#64) .full bc' ∗
              ptsToU64 (thisPtr + 24#64) .full size ∗
              (ptsToU64 (bucketsPtr' + (chBv <<< 3#64)) .full sentinel ∗
               PtsToArrayHole (fun j => bucketsPtr' + BitVec.ofNat 64 (8 * j)) .full Arm64.leBytes64 0 buckets' chBv.toNat) ∗
              bucketBlock bucketsPtr' (bc'.toNat * 8) ∗
              (ptsToU64 sentinel .full nodePtr ∗
                HashNodeRoFields dqRo newNode ∗
                ptsToU64 nodePtr .full 0#64) ∗
              postAlloc bc') ?_
            refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono (ptsToU64Array_unfocus_shl3 (xs := buckets') (idx := chBv) (v := sentinel))
                (sepConj_mono_right _ (sepConj_mono_left _ hChain)))))) ?_
            rw [← hbkSet]
            exact hBlk19 hlen'' hwf'' heqc'' hcons'' hperm'' hnsLen''
          | cons n0 rest =>
            rw [hashChainSvOwn_cons]
            have hN0Def : HashNodeRoFields dqRo n0 =
                (⌜n0.ptr ≠ 0#64 ∧ n0.key.length < 2 ^ 64⌝ ∗
                  ptsToU64 (n0.ptr + 8#64) dqRo n0.hash ∗
                  ptsToU64 (n0.ptr + 16#64) dqRo n0.keyPtr ∗
                  ptsToU64 (n0.ptr + 24#64) dqRo (BitVec.ofNat 64 n0.key.length) ∗
                  ptsTo n0.keyPtr n0.dqKey n0.key) := rfl
            rw [hN0Def]
            refine Entails.trans (by sep_perm : _ ⊢
              ⌜n0.ptr ≠ 0#64 ∧ n0.key.length < 2 ^ 64⌝ ∗
              (HashNodeRoFields dqRo newNode ∗
                ptsToU64 (bucketsPtr' + (chBv <<< 3#64)) .full (buckets'[chBv.toNat]'hchLt) ∗
                PtsToArrayHole (fun j => bucketsPtr' + BitVec.ofNat 64 (8 * j)) .full Arm64.leBytes64 0 buckets' chBv.toNat ∗
                bucketBlock bucketsPtr' (bc'.toNat * 8) ∗
                ptsToU64 thisPtr .full bucketsPtr' ∗
                ptsToU64 (thisPtr + 8#64) .full bc' ∗
                ptsToU64 (thisPtr + 24#64) .full size ∗
                ptsToU64 sentinel .full n0.ptr ∗
                ptsToU64 (n0.ptr + 8#64) dqRo n0.hash ∗
                ptsToU64 (n0.ptr + 16#64) dqRo n0.keyPtr ∗
                ptsToU64 (n0.ptr + 24#64) dqRo (BitVec.ofNat 64 n0.key.length) ∗
                ptsTo n0.keyPtr n0.dqKey n0.key ∗
                HashChainSvOwn dqRo n0.ptr rest ∗
                ptsToUninit nodePtr 8 ∗
                postAlloc bc')) ?_
            refine pure_sepConj_elim_left fun ⟨hn0Ne, hn0Len⟩ => ?_
            prog_steps_block
            have hn0Beq : (n0.ptr == 0#64) = false := beq_false_of_ne hn0Ne
            rw [hn0Beq]; simp only [Bool.false_eq_true, ↓reduceIte]
            prog_steps_block
            let b1 := buckets'.set chBv.toNat sentinel
            have hChain :
                (ptsToU64 sentinel .full nodePtr ∗
                  HashNodeRoFields dqRo newNode ∗
                  ptsToU64 nodePtr .full n0.ptr ∗
                  ptsToU64 (n0.ptr + 8#64) dqRo n0.hash ∗
                  ptsToU64 (n0.ptr + 16#64) dqRo n0.keyPtr ∗
                  ptsToU64 (n0.ptr + 24#64) dqRo (BitVec.ofNat 64 n0.key.length) ∗
                  ptsTo n0.keyPtr n0.dqKey n0.key ∗
                  HashChainSvOwn dqRo n0.ptr rest) ⊢ HashChainSvOwn dqRo sentinel ns'' := by
              dsimp only [ns'']
              rw [hnsEq, hnsCase, hashChainSvOwn_cons, hashChainSvOwn_cons, hN0Def]
              refine Entails.trans (by sep_perm : _ ⊢
                ptsToU64 sentinel .full nodePtr ∗
                HashNodeRoFields dqRo newNode ∗
                ptsToU64 nodePtr .full n0.ptr ∗
                (ptsToU64 (n0.ptr + 8#64) dqRo n0.hash ∗
                  ptsToU64 (n0.ptr + 16#64) dqRo n0.keyPtr ∗
                  ptsToU64 (n0.ptr + 24#64) dqRo (BitVec.ofNat 64 n0.key.length) ∗
                  ptsTo n0.keyPtr n0.dqKey n0.key) ∗
                HashChainSvOwn dqRo n0.ptr rest) ?_
              refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                (sepConj_mono_left _ (pure_intro_left (And.intro hn0Ne hn0Len)))))) ?_
              sep_perm
            refine Entails.trans (by sep_perm : _ ⊢
              ptsToU64 thisPtr .full bucketsPtr' ∗
              ptsToU64 (thisPtr + 8#64) .full bc' ∗
              ptsToU64 (thisPtr + 24#64) .full size ∗
              (ptsToU64 (bucketsPtr' + (chBv <<< 3#64)) .full sentinel ∗
               PtsToArrayHole (fun j => bucketsPtr' + BitVec.ofNat 64 (8 * j)) .full Arm64.leBytes64 0 buckets' chBv.toNat) ∗
              bucketBlock bucketsPtr' (bc'.toNat * 8) ∗
              (ptsToU64 sentinel .full nodePtr ∗
                HashNodeRoFields dqRo newNode ∗
                ptsToU64 nodePtr .full n0.ptr ∗
                ptsToU64 (n0.ptr + 8#64) dqRo n0.hash ∗
                ptsToU64 (n0.ptr + 16#64) dqRo n0.keyPtr ∗
                ptsToU64 (n0.ptr + 24#64) dqRo (BitVec.ofNat 64 n0.key.length) ∗
                ptsTo n0.keyPtr n0.dqKey n0.key ∗
                HashChainSvOwn dqRo n0.ptr rest) ∗
              postAlloc bc') ?_
            refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono (ptsToU64Array_unfocus_shl3 (xs := buckets') (idx := chBv) (v := sentinel))
                (sepConj_mono_right _ (sepConj_mono_left _ hChain)))))) ?_
            let nextCh := constrainHash n0.hash bc'
            have hnextLt : nextCh.toNat < b1.length := by
              simp only [b1, List.length_set, hbLen]; exact constrainHash_lt hbc'
            have hbkSet : buckets'' = b1.set nextCh.toNat nodePtr := by
              dsimp only [buckets'', b1, nextCh, chBv, h]; rw [hbkEq]; unfold nodeInsertMultiBuckets
              rw [hnsCase]; dsimp only [hashHeadPtr, hashHeadHash]
              simp only [ne_eq, not_true_eq_false, ↓reduceIte, hn0Ne, not_false_eq_true]
            by_cases hpow : (bc' &&& (bc' - 1#64)) = 0#64
            · have hpowBeq : (bc' &&& (bc' - 1#64) == 0#64) = true := beq_iff_eq.mpr hpow
              rw [hpowBeq]; simp only [↓reduceIte]
              prog_steps_block
              have hnextEq : (n0.hash &&& (bc' - 1#64)) = nextCh := (constrainHash_eq_and hpow).symm
              rw [hnextEq]
              exact hBlk18 b1 nextCh hnextLt hbkSet hlen'' hwf'' heqc'' hcons'' hperm'' hnsLen''
            · have hpowBeq : (bc' &&& (bc' - 1#64) == 0#64) = false := beq_false_of_ne hpow
              rw [hpowBeq]; simp only [Bool.false_eq_true, ↓reduceIte]
              prog_steps_block
              by_cases hlt : n0.hash < bc'
              · have hltB : n0.hash.ult bc' = true := BitVec.ult_iff_lt.mpr hlt
                rw [hltB]; simp only [↓reduceIte]
                have hnextEq : n0.hash = nextCh := (constrainHash_eq_self hpow hlt).symm
                rw [hnextEq]
                exact hBlk18 b1 nextCh hnextLt hbkSet hlen'' hwf'' heqc'' hcons'' hperm'' hnsLen''
              · have hltB : n0.hash.ult bc' = false := Bool.eq_false_iff.mpr fun h1 => hlt (BitVec.ult_iff_lt.mp h1)
                rw [hltB]; simp only [Bool.false_eq_true, ↓reduceIte]
                prog_steps_block
                have hnextEq : (n0.hash - ProofLib.V4.evalBinOp .udiv .w64 n0.hash bc' * bc') = nextCh := by
                  dsimp only [nextCh]
                  rw [constrainHash_eq_msub hpow hlt]
                  have hbcNat : bc'.toNat ≠ 0 := fun h0 => hbc' (BitVec.eq_of_toNat_eq h0)
                  simp [ProofLib.V4.evalBinOp, hbcNat]
                rw [hnextEq]
                exact hBlk18 b1 nextCh hnextLt hbkSet hlen'' hwf'' heqc'' hcons'' hperm'' hnsLen''
        -- Entry dispatch: compute `ch = constrainHash h bc'` and branch on `pn == 0`.
        by_cases hpow : (bc' &&& (bc' - 1#64)) = 0#64
        · have hpowBeq : (bc' &&& (bc' - 1#64) == 0#64) = true := beq_iff_eq.mpr hpow
          rw [hpowBeq]; simp only [↓reduceIte]
          prog_steps_block
          have hchEq : ((bc' - 1#64) &&& h) = chBv := by
            rw [BitVec.and_comm]; exact (constrainHash_eq_and hpow).symm
          rw [hchEq]
          by_cases hpn0 : pn = 0#64
          · have hpnB : (pn != 0#64) = false := bne_eq_false_iff_eq.mpr hpn0
            rw [hpnB]; simp only [Bool.false_eq_true, ↓reduceIte]
            exact hBlk11 hpn0
          · have hpnB : (pn != 0#64) = true := bne_iff_ne.mpr hpn0
            rw [hpnB]; simp only [↓reduceIte]
            exact hBlk4 hpn0
        · have hpowBeq : (bc' &&& (bc' - 1#64) == 0#64) = false := beq_false_of_ne hpow
          rw [hpowBeq]; simp only [Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          have hBlk3 : ∀ (cand : BitVec 64), cand = chBv →
              (HashNodeRoFields dqRo newNode ∗
                PtsToU64Array bucketsPtr' .full buckets' ∗
                bucketBlock bucketsPtr' (bc'.toNat * 8) ∗
                ptsToU64 thisPtr .full bucketsPtr' ∗
                ptsToU64 (thisPtr + 8#64) .full bc' ∗
                ptsToU64 (thisPtr + 24#64) .full size ∗
                HashChainSvOwn dqRo sentinel ns' ∗
                ptsToUninit nodePtr 8 ∗
                postAlloc bc') ⊢
              wpB 3 [Val.int .w64 pn, Val.int .w64 bc', Val.int .w64 cand, Val.int .w64 (bc' - 1#64),
                 Val.int .w64 nodePtr, Val.int .w64 thisPtr] := by
            intro cand hcand; subst hcand
            dsimp only [wpB]
            prog_steps_block
            by_cases hpn0 : pn = 0#64
            · have hpnB : (pn == 0#64) = true := beq_iff_eq.mpr hpn0
              rw [hpnB]; simp only [↓reduceIte]
              exact hBlk11 hpn0
            · have hpnB : (pn == 0#64) = false := beq_false_of_ne hpn0
              rw [hpnB]; simp only [Bool.false_eq_true, ↓reduceIte]
              exact hBlk4 hpn0
          by_cases hlt : h < bc'
          · have hltB : h.ult bc' = true := BitVec.ult_iff_lt.mpr hlt
            rw [hltB]; simp only [↓reduceIte]
            exact hBlk3 h (constrainHash_eq_self hpow hlt).symm
          · have hltB : h.ult bc' = false := Bool.eq_false_iff.mpr fun h1 => hlt (BitVec.ult_iff_lt.mp h1)
            rw [hltB]; simp only [Bool.false_eq_true, ↓reduceIte]
            prog_steps_block
            exact hBlk3 _ (by
              dsimp only [chBv]
              rw [constrainHash_eq_msub hpow hlt]
              have hbcNat : bc'.toNat ≠ 0 := fun h0 => hbc' (BitVec.eq_of_toNat_eq h0)
              simp [ProofLib.V4.evalBinOp, hbcNat])
      | [] | [_] | _ :: _ :: _ :: _ => simp at hLen)
    (hNodup := by dsimp [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
    (hSelfNotIn := by dsimp [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)

/-- Placement-generic `FnSpecAt` proof for any LLVM 22 `libc++`
    `std::__1::__hash_table::__node_insert_multi(__node_pointer __nd)` atom matching
    `hashTableNodeInsertMultiCanonAtom`, requiring only live-site veneers (`0x24`, `0x38`). -/
theorem libcxx_hashTable_nodeInsertMulti_liveVeneers_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {prepSym : String}
    (bucketBlock : BitVec 64 → Nat → SepProp)
    (allocPre : SepProp)
    (postAlloc : BitVec 64 → SepProp)
    (hashFn : List (BitVec 8) → BitVec 64)
    (dqRo dqKey : Dfrac)
    (thisPtr nodePtr keyPtr : BitVec 64)
    (bucketsPtr bc size : BitVec 64)
    (buckets : List (BitVec 64))
    (nodes : List HashNodeRo)
    (keyBytes : List (BitVec 8))
    (hashStack prepStack : Nat)
    (hMatch : isHashTableNodeInsertMultiAtom real prepSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVenLive : ctx ⊢ HashTableNodeInsertMultiLiveVeneersLoaded real pl)
    (hPrepDef : pl.undefWeak prepSym = false)
    (hhash : AbiCallOk onExit (pl.symAddr "_ZNSt3__113__hash_memoryEPKvm") ctx
      (hashMemoryAbiSpec hashFn keyPtr dqKey keyBytes hashStack))
    (hprep : AbiCallOk onExit (pl.symAddr prepSym) ctx
      (hashTableNodeInsertMultiPrepSpec bucketBlock allocPre postAlloc hashFn dqRo dqKey
        thisPtr (nodePtr + 16#64) keyPtr bucketsPtr bc size buckets nodes keyBytes prepStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableNodeInsertMultiCallSpec bucketBlock allocPre postAlloc hashFn dqRo dqKey
        thisPtr nodePtr keyPtr bucketsPtr bc size buckets nodes keyBytes hashStack prepStack) :=
  fnSpecAt_of_abiCallOk_ofAbiSpec
    (CallSig.c 2 1 (hashTableNodeInsertMultiStackNeed hashStack prepStack) .sysv)
    (libcxx_hashTable_nodeInsertMulti_liveVeneers_abi_ok bucketBlock allocPre postAlloc hashFn
      dqRo dqKey thisPtr nodePtr keyPtr bucketsPtr bc size buckets nodes keyBytes
      hashStack prepStack hMatch hCode hVenLive hPrepDef hhash hprep)

/-- Placement-generic `AbiCallOk` proof for any LLVM 22 `libc++`
    `std::__1::__hash_table::__node_insert_multi(__node_pointer __nd)` atom matching
    `hashTableNodeInsertMultiCanonAtom`, deriving live-site veneers from `AtomVeneersLoaded`. -/
theorem libcxx_hashTable_nodeInsertMulti_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {prepSym : String}
    (bucketBlock : BitVec 64 → Nat → SepProp)
    (allocPre : SepProp)
    (postAlloc : BitVec 64 → SepProp)
    (hashFn : List (BitVec 8) → BitVec 64)
    (dqRo dqKey : Dfrac)
    (thisPtr nodePtr keyPtr : BitVec 64)
    (bucketsPtr bc size : BitVec 64)
    (buckets : List (BitVec 64))
    (nodes : List HashNodeRo)
    (keyBytes : List (BitVec 8))
    (hashStack prepStack : Nat)
    (hMatch : isHashTableNodeInsertMultiAtom real prepSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hPrepDef : pl.undefWeak prepSym = false)
    (hhash : AbiCallOk onExit (pl.symAddr "_ZNSt3__113__hash_memoryEPKvm") ctx
      (hashMemoryAbiSpec hashFn keyPtr dqKey keyBytes hashStack))
    (hprep : AbiCallOk onExit (pl.symAddr prepSym) ctx
      (hashTableNodeInsertMultiPrepSpec bucketBlock allocPre postAlloc hashFn dqRo dqKey
        thisPtr (nodePtr + 16#64) keyPtr bucketsPtr bc size buckets nodes keyBytes prepStack)) :
    AbiCallOk onExit (pl.atomAddr real.id) ctx
      (hashTableNodeInsertMultiSpec bucketBlock allocPre postAlloc hashFn dqRo dqKey
        thisPtr nodePtr keyPtr bucketsPtr bc size buckets nodes keyBytes hashStack prepStack) :=
  libcxx_hashTable_nodeInsertMulti_liveVeneers_abi_ok bucketBlock allocPre postAlloc hashFn
    dqRo dqKey thisPtr nodePtr keyPtr bucketsPtr bc size buckets nodes keyBytes
    hashStack prepStack hMatch hCode
    (Entails.trans hVen hashTableNodeInsertMulti_liveVeneers_of_atomVeneersLoaded)
    hPrepDef hhash hprep

/-- Placement-generic `FnSpecAt` proof for any LLVM 22 `libc++`
    `std::__1::__hash_table::__node_insert_multi(__node_pointer __nd)` atom matching
    `hashTableNodeInsertMultiCanonAtom`, deriving live-site veneers from `AtomVeneersLoaded`. -/
theorem libcxx_hashTable_nodeInsertMulti_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {real : CodeAtom} {prepSym : String}
    (bucketBlock : BitVec 64 → Nat → SepProp)
    (allocPre : SepProp)
    (postAlloc : BitVec 64 → SepProp)
    (hashFn : List (BitVec 8) → BitVec 64)
    (dqRo dqKey : Dfrac)
    (thisPtr nodePtr keyPtr : BitVec 64)
    (bucketsPtr bc size : BitVec 64)
    (buckets : List (BitVec 64))
    (nodes : List HashNodeRo)
    (keyBytes : List (BitVec 8))
    (hashStack prepStack : Nat)
    (hMatch : isHashTableNodeInsertMultiAtom real prepSym = true)
    (hCode : ctx ⊢ CodeAtomLoaded real pl)
    (hVen : ctx ⊢ AtomVeneersLoaded real pl)
    (hPrepDef : pl.undefWeak prepSym = false)
    (hhash : AbiCallOk onExit (pl.symAddr "_ZNSt3__113__hash_memoryEPKvm") ctx
      (hashMemoryAbiSpec hashFn keyPtr dqKey keyBytes hashStack))
    (hprep : AbiCallOk onExit (pl.symAddr prepSym) ctx
      (hashTableNodeInsertMultiPrepSpec bucketBlock allocPre postAlloc hashFn dqRo dqKey
        thisPtr (nodePtr + 16#64) keyPtr bucketsPtr bc size buckets nodes keyBytes prepStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr real.id)
      (hashTableNodeInsertMultiCallSpec bucketBlock allocPre postAlloc hashFn dqRo dqKey
        thisPtr nodePtr keyPtr bucketsPtr bc size buckets nodes keyBytes hashStack prepStack) :=
  libcxx_hashTable_nodeInsertMulti_liveVeneers_fnSpecAt bucketBlock allocPre postAlloc hashFn
    dqRo dqKey thisPtr nodePtr keyPtr bucketsPtr bc size buckets nodes keyBytes
    hashStack prepStack hMatch hCode
    (Entails.trans hVen hashTableNodeInsertMulti_liveVeneers_of_atomVeneersLoaded)
    hPrepDef hhash hprep

end

end VerifiedLibraries.Libcxx.Hash
