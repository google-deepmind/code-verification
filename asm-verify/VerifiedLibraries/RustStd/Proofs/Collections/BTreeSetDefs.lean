/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.RustStd.Proofs.Pure.BTreePure
public import VerifiedLibraries.RustStd.Proofs.Pure.BTreeRemovePure
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeAt
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeSetAtoms
public import VerifiedLibraries.RustStd.Proofs.Alloc.PoolExtra
public import VerifiedLibraries.RustStd.Proofs.Alloc.AlignedPoolOps
public import VerifiedLibraries.RustStd.Proofs.Alloc.VecDropTemplates
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Memmove
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy
import ProofLib.Core.Pure.Bytes
import ProofLib.Arm64.Sep.Tactics

/-!
# Concrete Rust 1.98.1 `BTreeSet` Layouts, Capability Bundles, & Machine Predicates (`BTreeSetDefs`)

Provides V5-free spatial definitions, byte-slice bridges, capability bundles, and machine-level
predicates for verifying Rust 1.98.1 `BTreeSet<u16>` and `BTreeSet<usize>` operations:

1. **Concrete Rust 1.98.1 layouts**: `btreeLayoutU16Set` (`leafBytes = 40`, `internalBytes = 136`)
   and `btreeLayoutUsizeSet` (`leafBytes = 104`, `internalBytes = 200`), with `Valid` and
   `leafPartitionOk` witnesses.
2. **Scalar key/ZST reps, byte-slice bridges, & node open/close**: `u16KeyRep`, `usizeKeyRep`,
   `zstValRep`, `u16ListBytes`, `usizeListBytes`, `RustBTreeSetU16At`, `RustBTreeSetUsizeAt`,
   `RustElemsAt` ↔ flat `ptsTo` bridges for keys and edge arrays, concrete leaf/internal
   open/close lemmas, and node uninit split/reclaim lemmas.
3. **Capability bundles**: `BTreeAllocOps` (turnkey from `AllocOnlyPoolOps` and
   `AlignedRawVecPoolOps`), `BTreeDeallocOps` + `BTreeFreeReach` / `BTreeDeallocN` (turnkey from
   `RawVecDeallocOps` and `AlignedRawVecPoolOps`), and `BTreeMemOps` (overlapping `memmove` +
   non-overlapping `memcpy`, turnkey from `MuslRust`).
4. **Machine-level predicates for Rust 1.98.1 `BTreeSet` helpers**:
   - `RustBTreeDyingIterDoneAt`, `RustBTreeDyingIterAt`, `RustBTreeDyingNextOutAt` (`72`-byte
     `IntoIter<usize, SetValZST>` + `24`-byte `dying_next` `sret`, bridging from
     `RustBTreeIntoIterInitAt` and reclaiming `.done` to `72`-byte `ptsToUninit`);
   - `BTreeBalancingCtxHdrAt`, `RustBTreeBalancingCtxAt`, `BTreeMergeTrackingSretAt` (`56`-byte
     `BalancingContext<usize, SetValZST>` and `24`-byte `merge_tracking_child_edge` `sret`);
   - `RustBTreeLeafHandleAt`, `RustBTreeRemoveOutAt`, `RustBTreeRemoveCtxAt` (`24`-byte KV handle,
     `32`-byte `remove_leaf_kv` `sret`, and full zipper context);
   - `RustBTreeCloneOutAt` (`24`-byte `clone_subtree<u16, SetValZST>` `sret`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Collections

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Pure.BTree

/-! ## 0. Private Separation-Logic Helpers -/

private theorem abiCallOk_conseq_pure {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec spec' : AbiSpec} {flavor : AbiFlavor}
    (hok : AbiCallOk onExit entry ctx spec flavor)
    (P : MachineRegs → Prop) (hneed : spec.stackNeed ≤ spec'.stackNeed)
    (hpre : ∀ rb, spec'.pre rb ⊢ ⌜P rb⌝ ∗ spec.pre rb)
    (hpost : ∀ rb rb', P rb → spec.post rb rb' ⊢ spec'.post rb rb') :
    AbiCallOk onExit entry ctx spec' flavor := by
  refine AbiCallOk.def_iff.mpr fun rb cap hsp hle => ?_
  refine Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpre rb)))) ?_
  refine Reaches.mono_pre
    (by sep_perm : _ ⊢ ⌜P rb⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb)) ?_
  refine Reaches.pure_left fun hP => ?_
  exact Reaches.mono_post (fun _ => sepConj_mono_right _ (sepExists_mono fun rb' =>
    sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb rb' hP)))))
    (AbiCallOk.def_iff.mp hok rb cap hsp (Nat.le_trans hneed hle))

private theorem ptsToU64_reclaim (p v : BitVec 64) :
    ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 :=
  AtomSep.ptsToU64_to_uninit p v

private theorem ptsToU16_reclaim (p : BitVec 64) (v : BitVec 16) :
    ptsToU16 p .full v ⊢ |==> ptsToUninit p 2 := by
  have h := ptsTo_uninit_of_full p (Arm64.leBytes16 v)
  simpa [ptsToU16] using h

private theorem parentIdx_reclaim (p : BitVec 64) (parentIdx? : Option Nat) :
    (match parentIdx? with
     | none => ptsToUninit p 2
     | some idx => ptsToU16 p .full (BitVec.ofNat 16 idx)) ⊢ |==> ptsToUninit p 2 := by
  cases parentIdx? with
  | none => exact bupd_intro _
  | some idx => exact ptsToU16_reclaim p (BitVec.ofNat 16 idx)

private theorem bupd_pair {A B C D : SepProp}
    (h1 : A ⊢ |==> C) (h2 : B ⊢ |==> D) :
    (A ∗ B) ⊢ |==> (C ∗ D) :=
  Entails.trans (sepConj_mono h1 h2) (bupd_sepConj C D)

private theorem rustElemsAt_emp_eq {α : Type} (stride : Nat) (p : BitVec 64) :
    ∀ (xs : List α), RustElemsAt stride (fun _ _ => emp) p xs = emp
  | [] => rfl
  | _ :: rest => by
      simp only [RustElemsAt_cons, emp_sepConj]
      exact rustElemsAt_emp_eq stride _ rest

private theorem rustElemsAt_true_eq {α : Type} (stride : Nat) (p : BitVec 64) :
    ∀ (xs : List α), RustElemsAt stride (fun _ _ => (⌜True⌝ : SepProp)) p xs = emp
  | [] => rfl
  | _ :: rest => by
      have ih := rustElemsAt_true_eq stride (p + BitVec.ofNat 64 stride) rest
      simp only [RustElemsAt_cons, ih, sepConj_emp]
      refine Entails.antisymm ?_ ?_
      · exact Entails.trans (Entails.of_eq (sepConj_emp _).symm)
          (pure_sepConj_elim_left fun _ => Entails.rfl)
      · exact Entails.trans (pure_sepConj_intro_left trivial Entails.rfl)
          (Entails.of_eq (sepConj_emp _))

/-! ## 1. Concrete Rust 1.98.1 `BTreeSet` Node Layouts -/

/-- Exact Rust 1.98.1 layout for `LeafNode<u16, SetValZST>` (`40` B, align `8`) and
    `InternalNode<u16, SetValZST>` (`136` B, align `8`):
    - `+0x00`: `parent : Option<NonNull<InternalNode>>` (`8` B)
    - `+0x08`: `parent_idx : MaybeUninit<u16>` (`2` B)
    - `+0x0a`: `len : u16` (`2` B)
    - `+0x0c`: `keys : [MaybeUninit<u16>; 11]` (`22` B)
    - `+0x22`: `vals` (`0` B) + trailing padding (`6` B)
    - `+0x28`: `edges : [MaybeUninit<BoxedNode>; 12]` (`96` B, internal nodes only). -/
@[expose] def btreeLayoutU16Set : BTreeNodeLayout where
  parentOff     := 0
  parentIdxOff  := 8
  lenOff        := 10
  keysOff       := 12
  keySize       := 2
  valsOff       := 34
  valSize       := 0
  edgesOff      := 40
  leafBytes     := 40
  internalBytes := 136
  nodeAlign     := 8
  padSegs       := [(34, 6)]

theorem btreeLayoutU16Set_valid : btreeLayoutU16Set.Valid := by
  unfold BTreeNodeLayout.Valid btreeLayoutU16Set BTREE_CAPACITY BTREE_MAX_EDGES BTREE_B
  decide

theorem btreeLayoutU16Set_leafPartitionOk : btreeLayoutU16Set.leafPartitionOk = true := by
  decide

/-- Exact Rust 1.98.1 layout for `LeafNode<usize, SetValZST>` (`104` B, align `8`) and
    `InternalNode<usize, SetValZST>` (`200` B, align `8`):
    - `+0x00`: `parent : Option<NonNull<InternalNode>>` (`8` B)
    - `+0x08`: `keys : [MaybeUninit<usize>; 11]` (`88` B)
    - `+0x60`: `parent_idx : MaybeUninit<u16>` (`2` B)
    - `+0x62`: `len : u16` (`2` B)
    - `+0x64`: `vals` (`0` B) + trailing padding (`4` B)
    - `+0x68`: `edges : [MaybeUninit<BoxedNode>; 12]` (`96` B, internal nodes only). -/
@[expose] def btreeLayoutUsizeSet : BTreeNodeLayout where
  parentOff     := 0
  parentIdxOff  := 96
  lenOff        := 98
  keysOff       := 8
  keySize       := 8
  valsOff       := 100
  valSize       := 0
  edgesOff      := 104
  leafBytes     := 104
  internalBytes := 200
  nodeAlign     := 8
  padSegs       := [(100, 4)]

theorem btreeLayoutUsizeSet_valid : btreeLayoutUsizeSet.Valid := by
  unfold BTreeNodeLayout.Valid btreeLayoutUsizeSet BTREE_CAPACITY BTREE_MAX_EDGES BTREE_B
  decide

theorem btreeLayoutUsizeSet_leafPartitionOk : btreeLayoutUsizeSet.leafPartitionOk = true := by
  decide

/-! ## 2. Scalar Key & ZST Value Reps, Byte-Slice Bridges, & Node Open/Close Lemmas -/

/-- Element representation for a `u16` key in a `BTreeSet<u16>` node. -/
@[expose] def u16KeyRep (p : BitVec 64) (k : BitVec 16) : SepProp :=
  ptsToU16 p .full k

/-- Element representation for a `usize` key in a `BTreeSet<usize>` node. -/
@[expose] def usizeKeyRep (p : BitVec 64) (k : BitVec 64) : SepProp :=
  ptsToU64 p .full k

/-- Element representation for the zero-sized `SetValZST` value slot. -/
@[expose] def zstValRep (_ : BitVec 64) (_ : Unit) : SepProp :=
  ⌜True⌝

/-- Specialization of `RustBTreeSetAt` for Rust 1.98.1 `BTreeSet<u16>`. -/
abbrev RustBTreeSetU16At (block : BitVec 64 → Nat → SepProp)
    (setPtr : BitVec 64) (root : BTreeRoot (BitVec 16) Unit) : SepProp :=
  RustBTreeSetAt block btreeLayoutU16Set StrictOrder.bv16 u16KeyRep setPtr root

/-- Specialization of `RustBTreeSetAt` for Rust 1.98.1 `BTreeSet<usize>`. -/
abbrev RustBTreeSetUsizeAt (block : BitVec 64 → Nat → SepProp)
    (setPtr : BitVec 64) (root : BTreeRoot (BitVec 64) Unit) : SepProp :=
  RustBTreeSetAt block btreeLayoutUsizeSet StrictOrder.bv64 usizeKeyRep setPtr root

/-- Little-endian byte encoding of a contiguous `u16` key slice. -/
@[expose] def u16ListBytes (ks : List (BitVec 16)) : List (BitVec 8) :=
  ks.flatMap Arm64.leBytes16

/-- Little-endian byte encoding of a contiguous `usize` key or edge-pointer slice. -/
@[expose] def usizeListBytes (ks : List (BitVec 64)) : List (BitVec 8) :=
  ks.flatMap Arm64.leBytes64

@[simp] theorem u16ListBytes_nil : u16ListBytes [] = [] := rfl

@[simp] theorem u16ListBytes_cons (k : BitVec 16) (ks : List (BitVec 16)) :
    u16ListBytes (k :: ks) = Arm64.leBytes16 k ++ u16ListBytes ks := rfl

@[simp] theorem u16ListBytes_append (xs ys : List (BitVec 16)) :
    u16ListBytes (xs ++ ys) = u16ListBytes xs ++ u16ListBytes ys :=
  List.flatMap_append

@[simp] theorem u16ListBytes_length (ks : List (BitVec 16)) :
    (u16ListBytes ks).length = 2 * ks.length := by
  induction ks with
  | nil => rfl
  | cons k rest ih =>
      simp only [u16ListBytes_cons, List.length_append, List.length_cons, ih]
      have h2 : (Arm64.leBytes16 k).length = 2 := by simp
      omega

theorem u16ListBytes_take (ks : List (BitVec 16)) (n : Nat) :
    (u16ListBytes ks).take (2 * n) = u16ListBytes (ks.take n) := by
  induction ks generalizing n with
  | nil => simp
  | cons k rest ih =>
      cases n with
      | zero => simp
      | succ m =>
          have h2 : (Arm64.leBytes16 k).length = 2 := by simp
          simp only [u16ListBytes_cons, List.take_succ_cons, List.take_append]
          rw [show (Arm64.leBytes16 k).take (2 * (m + 1)) = Arm64.leBytes16 k from
            List.take_of_length_le (by omega)]
          rw [h2, show 2 * (m + 1) - 2 = 2 * m by omega, ih m]

theorem u16ListBytes_drop (ks : List (BitVec 16)) (n : Nat) :
    (u16ListBytes ks).drop (2 * n) = u16ListBytes (ks.drop n) := by
  induction ks generalizing n with
  | nil => simp
  | cons k rest ih =>
      cases n with
      | zero => simp
      | succ m =>
          have h2 : (Arm64.leBytes16 k).length = 2 := by simp
          simp only [u16ListBytes_cons, List.drop_succ_cons, List.drop_append]
          rw [List.drop_eq_nil_of_le (by omega), List.nil_append, h2,
            show 2 * (m + 1) - 2 = 2 * m by omega, ih m]

theorem u16ListBytes_getElem? (ks : List (BitVec 16)) (i : Nat) (k : BitVec 16)
    (hget : ks[i]? = some k) :
    AtomSep.Pure.readSlice (u16ListBytes ks) (2 * i) 2 = Arm64.leBytes16 k := by
  rcases List.getElem?_eq_some_iff.mp hget with ⟨hi, rfl⟩
  unfold AtomSep.Pure.readSlice
  rw [u16ListBytes_drop, List.drop_eq_getElem_cons hi, u16ListBytes_cons]
  have h2 : (Arm64.leBytes16 (ks[i]'hi)).length = 2 := by simp
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

@[simp] theorem usizeListBytes_nil : usizeListBytes [] = [] := rfl

@[simp] theorem usizeListBytes_cons (k : BitVec 64) (ks : List (BitVec 64)) :
    usizeListBytes (k :: ks) = Arm64.leBytes64 k ++ usizeListBytes ks := rfl

@[simp] theorem usizeListBytes_append (xs ys : List (BitVec 64)) :
    usizeListBytes (xs ++ ys) = usizeListBytes xs ++ usizeListBytes ys :=
  List.flatMap_append

@[simp] theorem usizeListBytes_length (ks : List (BitVec 64)) :
    (usizeListBytes ks).length = 8 * ks.length := by
  induction ks with
  | nil => rfl
  | cons k rest ih =>
      simp only [usizeListBytes_cons, List.length_append, List.length_cons, ih]
      have h8 : (Arm64.leBytes64 k).length = 8 := by simp
      omega

theorem usizeListBytes_take (ks : List (BitVec 64)) (n : Nat) :
    (usizeListBytes ks).take (8 * n) = usizeListBytes (ks.take n) := by
  induction ks generalizing n with
  | nil => simp
  | cons k rest ih =>
      cases n with
      | zero => simp
      | succ m =>
          have h8 : (Arm64.leBytes64 k).length = 8 := by simp
          simp only [usizeListBytes_cons, List.take_succ_cons, List.take_append]
          rw [show (Arm64.leBytes64 k).take (8 * (m + 1)) = Arm64.leBytes64 k from
            List.take_of_length_le (by omega)]
          rw [h8, show 8 * (m + 1) - 8 = 8 * m by omega, ih m]

theorem usizeListBytes_drop (ks : List (BitVec 64)) (n : Nat) :
    (usizeListBytes ks).drop (8 * n) = usizeListBytes (ks.drop n) := by
  induction ks generalizing n with
  | nil => simp
  | cons k rest ih =>
      cases n with
      | zero => simp
      | succ m =>
          have h8 : (Arm64.leBytes64 k).length = 8 := by simp
          simp only [usizeListBytes_cons, List.drop_succ_cons, List.drop_append]
          rw [List.drop_eq_nil_of_le (by omega), List.nil_append, h8,
            show 8 * (m + 1) - 8 = 8 * m by omega, ih m]

theorem usizeListBytes_getElem? (ks : List (BitVec 64)) (i : Nat) (k : BitVec 64)
    (hget : ks[i]? = some k) :
    AtomSep.Pure.readSlice (usizeListBytes ks) (8 * i) 8 = Arm64.leBytes64 k := by
  rcases List.getElem?_eq_some_iff.mp hget with ⟨hi, rfl⟩
  unfold AtomSep.Pure.readSlice
  rw [usizeListBytes_drop, List.drop_eq_getElem_cons hi, usizeListBytes_cons]
  have h8 : (Arm64.leBytes64 (ks[i]'hi)).length = 8 := by simp
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

/-- Exact equality bridge between `RustElemsAt 2 u16KeyRep` and flat `ptsTo` over `u16ListBytes`. -/
theorem rustElemsAt_u16KeyRep_eq_ptsTo (p : BitVec 64) (ks : List (BitVec 16))
    (h264 : 2 * ks.length ≤ 2 ^ 64) :
    RustElemsAt 2 u16KeyRep p ks = ptsTo p .full (u16ListBytes ks) := by
  unfold u16KeyRep u16ListBytes
  exact RustElemsAt_flatBytes_eq_ptsTo (elemSize := 2) (dq := .full) (encode := Arm64.leBytes16)
    (fun k => by simp) p ks h264

/-- Exact equality bridge between `RustElemsAt 8 usizeKeyRep` and flat `ptsTo` over `usizeListBytes`. -/
theorem rustElemsAt_usizeKeyRep_eq_ptsTo (p : BitVec 64) (ks : List (BitVec 64))
    (h264 : 8 * ks.length ≤ 2 ^ 64) :
    RustElemsAt 8 usizeKeyRep p ks = ptsTo p .full (usizeListBytes ks) := by
  unfold usizeKeyRep usizeListBytes
  exact RustElemsAt_flatBytes_eq_ptsTo (elemSize := 8) (dq := .full) (encode := Arm64.leBytes64)
    (fun k => by simp) p ks h264

/-- Edge-array flat-byte bridge: `RustElemsAt 8 (fun p c => ptsToU64 p .full c)` =
    `ptsTo p .full (usizeListBytes ptrs)` for internal-node `memcpy` / `memmove`. -/
theorem rustElemsAt_edges_eq_ptsTo (p : BitVec 64) (ptrs : List (BitVec 64))
    (h264 : 8 * ptrs.length ≤ 2 ^ 64) :
    RustElemsAt 8 (fun q c => ptsToU64 q .full c) p ptrs =
      ptsTo p .full (usizeListBytes ptrs) :=
  rustElemsAt_usizeKeyRep_eq_ptsTo p ptrs h264

/-- `RustElemsAt 0 zstValRep` collapses to `emp`. -/
theorem rustElemsAt_zstValRep_eq_emp (p : BitVec 64) (vs : List Unit) :
    RustElemsAt 0 zstValRep p vs = emp :=
  rustElemsAt_true_eq 0 p vs

/-! ### Concrete Leaf & Internal Node Open/Close & Uninit Bridges -/

/-- Open/close equality for `BTreeNodeDataAt` on `btreeLayoutU16Set` (`40` B leaf payload)
    with flat `u16ListBytes` keys and `6`-byte trailing padding at `+34`. -/
theorem btreeNodeDataAt_u16_eq (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (entries : List (BitVec 16 × Unit)) :
    BTreeNodeDataAt btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
      nodePtr parentPtr parentIdx? entries =
    (⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % 8 = 0 ∧
      nodePtr.toNat + 40 ≤ 2 ^ 64 ∧ entries.length ≤ BTREE_CAPACITY⌝ ∗
     (ptsToU64 nodePtr .full parentPtr ∗
      (match parentIdx? with
       | none => ptsToUninit (nodePtr + 8#64) 2
       | some idx => ptsToU16 (nodePtr + 8#64) .full (BitVec.ofNat 16 idx)) ∗
      ptsToU16 (nodePtr + 10#64) .full (BitVec.ofNat 16 entries.length) ∗
      ptsToUninit (nodePtr + 34#64) 6) ∗
     ptsTo (nodePtr + 12#64) .full (u16ListBytes (entries.map Prod.fst)) ∗
     ptsToUninit (nodePtr + BitVec.ofNat 64 (12 + 2 * entries.length))
       (2 * (BTREE_CAPACITY - entries.length))) := by
  by_cases hlen : entries.length ≤ BTREE_CAPACITY
  · unfold BTreeNodeDataAt BTreeNodeHdrAt btreeLayoutU16Set
    simp only [BTreeNodeLayout.parentPtr, BTreeNodeLayout.parentIdxPtr, BTreeNodeLayout.lenPtr,
      BTreeNodeLayout.leafPadOwn, BTreeNodeLayout.padSegsOwn, BitVec.add_zero,
      Nat.zero_mul, ptsToUninit_zero, rustElemsAt_emp_eq, sepConj_emp]
    rw [rustElemsAt_u16KeyRep_eq_ptsTo _ _ (by simp [BTREE_CAPACITY, BTREE_B] at hlen ⊢; omega)]
    rfl
  · apply Entails.antisymm
    · unfold BTreeNodeDataAt; exact pure_sepConj_elim_left fun h => False.elim (hlen h.2.2.2)
    · exact pure_sepConj_elim_left fun h => False.elim (hlen h.2.2.2)

/-- Open/close equality for `BTreeNodeDataAt` on `btreeLayoutUsizeSet` (`104` B leaf payload)
    with flat `usizeListBytes` keys and `4`-byte trailing padding at `+100`. -/
theorem btreeNodeDataAt_usize_eq (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (entries : List (BitVec 64 × Unit)) :
    BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      nodePtr parentPtr parentIdx? entries =
    (⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % 8 = 0 ∧
      nodePtr.toNat + 104 ≤ 2 ^ 64 ∧ entries.length ≤ BTREE_CAPACITY⌝ ∗
     (ptsToU64 nodePtr .full parentPtr ∗
      (match parentIdx? with
       | none => ptsToUninit (nodePtr + 96#64) 2
       | some idx => ptsToU16 (nodePtr + 96#64) .full (BitVec.ofNat 16 idx)) ∗
      ptsToU16 (nodePtr + 98#64) .full (BitVec.ofNat 16 entries.length) ∗
      ptsToUninit (nodePtr + 100#64) 4) ∗
     ptsTo (nodePtr + 8#64) .full (usizeListBytes (entries.map Prod.fst)) ∗
     ptsToUninit (nodePtr + BitVec.ofNat 64 (8 + 8 * entries.length))
       (8 * (BTREE_CAPACITY - entries.length))) := by
  by_cases hlen : entries.length ≤ BTREE_CAPACITY
  · unfold BTreeNodeDataAt BTreeNodeHdrAt btreeLayoutUsizeSet
    simp only [BTreeNodeLayout.parentPtr, BTreeNodeLayout.parentIdxPtr, BTreeNodeLayout.lenPtr,
      BTreeNodeLayout.leafPadOwn, BTreeNodeLayout.padSegsOwn, BitVec.add_zero,
      Nat.zero_mul, ptsToUninit_zero, rustElemsAt_emp_eq, sepConj_emp]
    rw [rustElemsAt_usizeKeyRep_eq_ptsTo _ _ (by simp [BTREE_CAPACITY, BTREE_B] at hlen ⊢; omega)]
    rfl
  · apply Entails.antisymm
    · unfold BTreeNodeDataAt; exact pure_sepConj_elim_left fun h => False.elim (hlen h.2.2.2)
    · exact pure_sepConj_elim_left fun h => False.elim (hlen h.2.2.2)

/-- Open/close equality for `RustBTreeInternalAt` on `btreeLayoutU16Set` (`136` B, edges at `+40`). -/
theorem rustBTreeInternalAt_u16_eq (block : BitVec 64 → Nat → SepProp)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (entries : List (BitVec 16 × Unit)) (childPtrs : List (BitVec 64))
    (children : List (BTreeNode (BitVec 16) Unit)) :
    RustBTreeInternalAt block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
      nodePtr parentPtr parentIdx? entries childPtrs children =
    (⌜childPtrs.length = children.length ∧ children.length = entries.length + 1 ∧
      nodePtr.toNat + 136 ≤ 2 ^ 64⌝ ∗
     block nodePtr 136 ∗
     BTreeNodeDataAt btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
       nodePtr parentPtr parentIdx? entries ∗
     ptsTo (nodePtr + 40#64) .full (usizeListBytes childPtrs) ∗
     ptsToUninit (nodePtr + BitVec.ofNat 64 (40 + 8 * childPtrs.length))
       (8 * (BTREE_MAX_EDGES - childPtrs.length)) ∗
     RustBTreeChildrenAt block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
       nodePtr 0 childPtrs children) := by
  by_cases hcap : childPtrs.length ≤ BTREE_MAX_EDGES
  · unfold RustBTreeInternalAt
    have hpad : btreeLayoutU16Set.internalPadOwn nodePtr = emp := by
      simp [BTreeNodeLayout.internalPadOwn, btreeLayoutU16Set]
    rw [hpad, rustElemsAt_edges_eq_ptsTo _ _ (by simp [BTREE_MAX_EDGES, BTREE_B] at hcap ⊢; omega)]
    simp only [btreeLayoutU16Set, emp_sepConj]
  · apply Entails.antisymm
    · unfold RustBTreeInternalAt
      refine pure_sepConj_elim_left fun ⟨h1, h2, _⟩ => ?_
      unfold BTreeNodeDataAt
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % btreeLayoutU16Set.nodeAlign = 0 ∧
          nodePtr.toNat + btreeLayoutU16Set.leafBytes ≤ 2 ^ 64 ∧
          entries.length ≤ BTREE_CAPACITY⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun hdata => ?_
      exfalso; simp [BTREE_CAPACITY, BTREE_MAX_EDGES, BTREE_B] at hcap hdata; omega
    · refine pure_sepConj_elim_left fun ⟨h1, h2, _⟩ => ?_
      unfold BTreeNodeDataAt
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % btreeLayoutU16Set.nodeAlign = 0 ∧
          nodePtr.toNat + btreeLayoutU16Set.leafBytes ≤ 2 ^ 64 ∧
          entries.length ≤ BTREE_CAPACITY⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun hdata => ?_
      exfalso; simp [BTREE_CAPACITY, BTREE_MAX_EDGES, BTREE_B] at hcap hdata; omega

/-- Open/close equality for `RustBTreeInternalAt` on `btreeLayoutUsizeSet` (`200` B, edges at `+104`). -/
theorem rustBTreeInternalAt_usize_eq (block : BitVec 64 → Nat → SepProp)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (entries : List (BitVec 64 × Unit)) (childPtrs : List (BitVec 64))
    (children : List (BTreeNode (BitVec 64) Unit)) :
    RustBTreeInternalAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      nodePtr parentPtr parentIdx? entries childPtrs children =
    (⌜childPtrs.length = children.length ∧ children.length = entries.length + 1 ∧
      nodePtr.toNat + 200 ≤ 2 ^ 64⌝ ∗
     block nodePtr 200 ∗
     BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       nodePtr parentPtr parentIdx? entries ∗
     ptsTo (nodePtr + 104#64) .full (usizeListBytes childPtrs) ∗
     ptsToUninit (nodePtr + BitVec.ofNat 64 (104 + 8 * childPtrs.length))
       (8 * (BTREE_MAX_EDGES - childPtrs.length)) ∗
     RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       nodePtr 0 childPtrs children) := by
  by_cases hcap : childPtrs.length ≤ BTREE_MAX_EDGES
  · unfold RustBTreeInternalAt
    have hpad : btreeLayoutUsizeSet.internalPadOwn nodePtr = emp := by
      simp [BTreeNodeLayout.internalPadOwn, btreeLayoutUsizeSet]
    rw [hpad, rustElemsAt_edges_eq_ptsTo _ _ (by simp [BTREE_MAX_EDGES, BTREE_B] at hcap ⊢; omega)]
    simp only [btreeLayoutUsizeSet, emp_sepConj]
  · apply Entails.antisymm
    · unfold RustBTreeInternalAt
      refine pure_sepConj_elim_left fun ⟨h1, h2, _⟩ => ?_
      unfold BTreeNodeDataAt
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % btreeLayoutUsizeSet.nodeAlign = 0 ∧
          nodePtr.toNat + btreeLayoutUsizeSet.leafBytes ≤ 2 ^ 64 ∧
          entries.length ≤ BTREE_CAPACITY⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun hdata => ?_
      exfalso; simp [BTREE_CAPACITY, BTREE_MAX_EDGES, BTREE_B] at hcap hdata; omega
    · refine pure_sepConj_elim_left fun ⟨h1, h2, _⟩ => ?_
      unfold BTreeNodeDataAt
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % btreeLayoutUsizeSet.nodeAlign = 0 ∧
          nodePtr.toNat + btreeLayoutUsizeSet.leafBytes ≤ 2 ^ 64 ∧
          entries.length ≤ BTREE_CAPACITY⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun hdata => ?_
      exfalso; simp [BTREE_CAPACITY, BTREE_MAX_EDGES, BTREE_B] at hcap hdata; omega

/-- Reclaim a `40`-byte `btreeLayoutU16Set` `BTreeNodeDataAt` into `ptsToUninit nodePtr 40`. -/
theorem btreeNodeDataAt_u16_reclaim (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (entries : List (BitVec 16 × Unit)) :
    BTreeNodeDataAt btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
      nodePtr parentPtr parentIdx? entries ⊢ |==> ptsToUninit nodePtr 40 := by
  rw [btreeNodeDataAt_u16_eq]
  refine pure_sepConj_elim_left fun ⟨_, _, _, hlen⟩ => ?_
  have hhdr : (ptsToU64 nodePtr .full parentPtr ∗
      (match parentIdx? with
       | none => ptsToUninit (nodePtr + 8#64) 2
       | some idx => ptsToU16 (nodePtr + 8#64) .full (BitVec.ofNat 16 idx)) ∗
      ptsToU16 (nodePtr + 10#64) .full (BitVec.ofNat 16 entries.length) ∗
      ptsToUninit (nodePtr + 34#64) 6) ⊢
      |==> (ptsToUninit nodePtr 12 ∗ ptsToUninit (nodePtr + 34#64) 6) := by
    refine Entails.trans
      (bupd_pair (ptsToU64_reclaim nodePtr parentPtr)
        (bupd_pair (parentIdx_reclaim (nodePtr + 8#64) parentIdx?)
          (bupd_pair (ptsToU16_reclaim (nodePtr + 10#64) _) (bupd_intro _))))
      (bupd_mono ?_)
    have hm1 := ptsToUninit_split nodePtr 8 2 (by decide)
    have hm2 := ptsToUninit_split nodePtr 10 2 (by decide)
    rw [hm2, hm1]; sep_perm
  have hks : ptsTo (nodePtr + 12#64) .full (u16ListBytes (entries.map Prod.fst)) ⊢
      |==> ptsToUninit (nodePtr + 12#64) (2 * entries.length) := by
    have h := ptsTo_uninit_of_full (nodePtr + 12#64) (u16ListBytes (entries.map Prod.fst))
    simpa [u16ListBytes_length] using h
  have hkeys : (ptsTo (nodePtr + 12#64) .full (u16ListBytes (entries.map Prod.fst)) ∗
      ptsToUninit (nodePtr + BitVec.ofNat 64 (12 + 2 * entries.length))
        (2 * (BTREE_CAPACITY - entries.length))) ⊢
      |==> ptsToUninit (nodePtr + 12#64) 22 := by
    refine Entails.trans (bupd_pair hks (bupd_intro _)) (bupd_mono ?_)
    have hsum : 2 * entries.length + 2 * (BTREE_CAPACITY - entries.length) = 22 := by
      simp [BTREE_CAPACITY, BTREE_B] at hlen ⊢; omega
    have hm := ptsToUninit_split (nodePtr + 12#64) (2 * entries.length)
      (2 * (BTREE_CAPACITY - entries.length)) (by omega)
    rw [hsum, BitVec.add_assoc, ← BitVec.ofNat_add] at hm
    rw [hm]; exact Entails.rfl
  refine Entails.trans (bupd_pair hhdr hkeys) (bupd_mono ?_)
  have hm3 := ptsToUninit_split nodePtr 12 22 (by decide)
  have hm4 := ptsToUninit_split nodePtr 34 6 (by decide)
  rw [hm4, hm3]; sep_perm

/-- Reclaim a `104`-byte `btreeLayoutUsizeSet` `BTreeNodeDataAt` into `ptsToUninit nodePtr 104`. -/
theorem btreeNodeDataAt_usize_reclaim (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (entries : List (BitVec 64 × Unit)) :
    BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      nodePtr parentPtr parentIdx? entries ⊢ |==> ptsToUninit nodePtr 104 := by
  rw [btreeNodeDataAt_usize_eq]
  refine pure_sepConj_elim_left fun ⟨_, _, _, hlen⟩ => ?_
  have hhdr : (ptsToU64 nodePtr .full parentPtr ∗
      (match parentIdx? with
       | none => ptsToUninit (nodePtr + 96#64) 2
       | some idx => ptsToU16 (nodePtr + 96#64) .full (BitVec.ofNat 16 idx)) ∗
      ptsToU16 (nodePtr + 98#64) .full (BitVec.ofNat 16 entries.length) ∗
      ptsToUninit (nodePtr + 100#64) 4) ⊢
      |==> (ptsToUninit nodePtr 8 ∗ ptsToUninit (nodePtr + 96#64) 8) := by
    refine Entails.trans
      (bupd_pair (ptsToU64_reclaim nodePtr parentPtr)
        (bupd_pair (parentIdx_reclaim (nodePtr + 96#64) parentIdx?)
          (bupd_pair (ptsToU16_reclaim (nodePtr + 98#64) _) (bupd_intro _))))
      (bupd_mono ?_)
    have hm1 : ptsToUninit (nodePtr + 96#64) 4 =
        (ptsToUninit (nodePtr + 96#64) 2 ∗ ptsToUninit (nodePtr + 98#64) 2) := by
      simpa [BitVec.add_assoc] using ptsToUninit_split (nodePtr + 96#64) 2 2 (by decide)
    have hm2 : ptsToUninit (nodePtr + 96#64) 8 =
        (ptsToUninit (nodePtr + 96#64) 4 ∗ ptsToUninit (nodePtr + 100#64) 4) := by
      simpa [BitVec.add_assoc] using ptsToUninit_split (nodePtr + 96#64) 4 4 (by decide)
    rw [hm2, hm1]; sep_perm
  have hks : ptsTo (nodePtr + 8#64) .full (usizeListBytes (entries.map Prod.fst)) ⊢
      |==> ptsToUninit (nodePtr + 8#64) (8 * entries.length) := by
    have h := ptsTo_uninit_of_full (nodePtr + 8#64) (usizeListBytes (entries.map Prod.fst))
    simpa [usizeListBytes_length] using h
  have hkeys : (ptsTo (nodePtr + 8#64) .full (usizeListBytes (entries.map Prod.fst)) ∗
      ptsToUninit (nodePtr + BitVec.ofNat 64 (8 + 8 * entries.length))
        (8 * (BTREE_CAPACITY - entries.length))) ⊢
      |==> ptsToUninit (nodePtr + 8#64) 88 := by
    refine Entails.trans (bupd_pair hks (bupd_intro _)) (bupd_mono ?_)
    have hsum : 8 * entries.length + 8 * (BTREE_CAPACITY - entries.length) = 88 := by
      simp [BTREE_CAPACITY, BTREE_B] at hlen ⊢; omega
    have hm := ptsToUninit_split (nodePtr + 8#64) (8 * entries.length)
      (8 * (BTREE_CAPACITY - entries.length)) (by omega)
    rw [hsum, BitVec.add_assoc, ← BitVec.ofNat_add] at hm
    rw [hm]; exact Entails.rfl
  refine Entails.trans (bupd_pair hhdr hkeys) (bupd_mono ?_)
  have hm3 := ptsToUninit_split nodePtr 8 88 (by decide)
  have hm4 := ptsToUninit_split nodePtr 96 8 (by decide)
  rw [hm4, hm3]; sep_perm

/-- Reclaim a `96`-byte internal-node edge array (`ptsTo` + trailing `ptsToUninit`) into
    `ptsToUninit (nodePtr + edgesOff) 96`. -/
theorem btreeEdges_reclaim (nodePtr : BitVec 64) (edgesOff : Nat) (childPtrs : List (BitVec 64))
    (hlen : childPtrs.length ≤ BTREE_MAX_EDGES) :
    (ptsTo (nodePtr + BitVec.ofNat 64 edgesOff) .full (usizeListBytes childPtrs) ∗
     ptsToUninit (nodePtr + BitVec.ofNat 64 (edgesOff + 8 * childPtrs.length))
       (8 * (BTREE_MAX_EDGES - childPtrs.length))) ⊢
      |==> ptsToUninit (nodePtr + BitVec.ofNat 64 edgesOff) 96 := by
  have he : ptsTo (nodePtr + BitVec.ofNat 64 edgesOff) .full (usizeListBytes childPtrs) ⊢
      |==> ptsToUninit (nodePtr + BitVec.ofNat 64 edgesOff) (8 * childPtrs.length) := by
    have h := ptsTo_uninit_of_full (nodePtr + BitVec.ofNat 64 edgesOff) (usizeListBytes childPtrs)
    simpa [usizeListBytes_length] using h
  refine Entails.trans (bupd_pair he (bupd_intro _)) (bupd_mono ?_)
  have hsum : 8 * childPtrs.length + 8 * (BTREE_MAX_EDGES - childPtrs.length) = 96 := by
    simp [BTREE_MAX_EDGES, BTREE_B] at hlen ⊢; omega
  have hm := ptsToUninit_split (nodePtr + BitVec.ofNat 64 edgesOff) (8 * childPtrs.length)
    (8 * (BTREE_MAX_EDGES - childPtrs.length)) (by omega)
  rw [hsum, BitVec.add_assoc, ← BitVec.ofNat_add] at hm
  rw [hm]; exact Entails.rfl

/-- Open/close equality for `RustBTreeLeafAt` on `btreeLayoutU16Set` (`40` B). -/
theorem rustBTreeLeafAt_u16_eq (block : BitVec 64 → Nat → SepProp)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (entries : List (BitVec 16 × Unit)) :
    RustBTreeLeafAt block btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
      nodePtr parentPtr parentIdx? entries =
    (block nodePtr 40 ∗
     BTreeNodeDataAt btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
       nodePtr parentPtr parentIdx? entries) := rfl

/-- Open/close equality for `RustBTreeLeafAt` on `btreeLayoutUsizeSet` (`104` B). -/
theorem rustBTreeLeafAt_usize_eq (block : BitVec 64 → Nat → SepProp)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (entries : List (BitVec 64 × Unit)) :
    RustBTreeLeafAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      nodePtr parentPtr parentIdx? entries =
    (block nodePtr 104 ∗
     BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       nodePtr parentPtr parentIdx? entries) := rfl

/-- Reclaim a `136`-byte `btreeLayoutU16Set` internal node payload (leaf data + edge array) into
    `ptsToUninit nodePtr 136`. -/
theorem btreeInternalData_u16_reclaim (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (entries : List (BitVec 16 × Unit)) (childPtrs : List (BitVec 64))
    (hlen : childPtrs.length ≤ BTREE_MAX_EDGES) :
    (BTreeNodeDataAt btreeLayoutU16Set u16KeyRep (fun _ _ => emp)
       nodePtr parentPtr parentIdx? entries ∗
     ptsTo (nodePtr + 40#64) .full (usizeListBytes childPtrs) ∗
     ptsToUninit (nodePtr + BitVec.ofNat 64 (40 + 8 * childPtrs.length))
       (8 * (BTREE_MAX_EDGES - childPtrs.length))) ⊢ |==> ptsToUninit nodePtr 136 := by
  refine Entails.trans
    (bupd_pair (btreeNodeDataAt_u16_reclaim nodePtr parentPtr parentIdx? entries)
      (btreeEdges_reclaim nodePtr 40 childPtrs hlen))
    (bupd_mono ?_)
  rw [ptsToUninit_split nodePtr 40 96 (by decide)]; exact Entails.rfl

/-- Reclaim a `200`-byte `btreeLayoutUsizeSet` internal node payload (leaf data + edge array) into
    `ptsToUninit nodePtr 200`. -/
theorem btreeInternalData_usize_reclaim (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (entries : List (BitVec 64 × Unit)) (childPtrs : List (BitVec 64))
    (hlen : childPtrs.length ≤ BTREE_MAX_EDGES) :
    (BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
       nodePtr parentPtr parentIdx? entries ∗
     ptsTo (nodePtr + 104#64) .full (usizeListBytes childPtrs) ∗
     ptsToUninit (nodePtr + BitVec.ofNat 64 (104 + 8 * childPtrs.length))
       (8 * (BTREE_MAX_EDGES - childPtrs.length))) ⊢ |==> ptsToUninit nodePtr 200 := by
  refine Entails.trans
    (bupd_pair (btreeNodeDataAt_usize_reclaim nodePtr parentPtr parentIdx? entries)
      (btreeEdges_reclaim nodePtr 104 childPtrs hlen))
    (bupd_mono ?_)
  rw [ptsToUninit_split nodePtr 104 96 (by decide)]; exact Entails.rfl

/-- Split a freshly allocated `40`-byte `ptsToUninit` into the exact `btreeLayoutU16Set` leaf slots. -/
theorem ptsToUninit_40_split_u16Leaf (nodePtr : BitVec 64) :
    ptsToUninit nodePtr 40 =
      (ptsToUninit nodePtr 8 ∗
       ptsToUninit (nodePtr + 8#64) 2 ∗
       ptsToUninit (nodePtr + 10#64) 2 ∗
       ptsToUninit (nodePtr + 12#64) 22 ∗
       ptsToUninit (nodePtr + 34#64) 6) := by
  have h1 := ptsToUninit_split nodePtr 34 6 (by decide)
  have h2 := ptsToUninit_split nodePtr 12 22 (by decide)
  have h3 := ptsToUninit_split nodePtr 10 2 (by decide)
  have h4 := ptsToUninit_split nodePtr 8 2 (by decide)
  rw [h1, h2, h3, h4]; apply Entails.antisymm <;> sep_perm

/-- Split a freshly allocated `104`-byte `ptsToUninit` into the exact `btreeLayoutUsizeSet` leaf slots. -/
theorem ptsToUninit_104_split_usizeLeaf (nodePtr : BitVec 64) :
    ptsToUninit nodePtr 104 =
      (ptsToUninit nodePtr 8 ∗
       ptsToUninit (nodePtr + 8#64) 88 ∗
       ptsToUninit (nodePtr + 96#64) 2 ∗
       ptsToUninit (nodePtr + 98#64) 2 ∗
       ptsToUninit (nodePtr + 100#64) 4) := by
  have h1 := ptsToUninit_split nodePtr 100 4 (by decide)
  have h2 := ptsToUninit_split nodePtr 98 2 (by decide)
  have h3 := ptsToUninit_split nodePtr 96 2 (by decide)
  have h4 := ptsToUninit_split nodePtr 8 88 (by decide)
  rw [h1, h2, h3, h4]; apply Entails.antisymm <;> sep_perm

/-! ## 3. Allocator, Deallocator, & Memory-Op Capability Bundles -/

/-- Pool-polymorphic `__rust_alloc(req, 8)` contract for a B-tree node (`leafBytes` /
    `internalBytes`), with relational pool transition `allocStep b req b'`. -/
@[expose] def btreeAllocSpec {B : Type} (pool : B → SepProp)
    (block : BitVec 64 → Nat → SepProp) (validAlloc : BitVec 64 → Nat → Prop)
    (allocStep : B → Nat → B → Prop) (b : B) (req : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜rb.x0 = BitVec.ofNat 64 req ∧ rb.x1 = 8#64⌝ ∗ pool b
  post := fun _ rb' =>
    ∃ₛ (p : BitVec 64) (b' : B),
      ⌜rb'.x0 = p ∧ validAlloc p req ∧ allocStep b req b'⌝ ∗
      block p req ∗ ptsToUninit p req ∗ pool b'

/-- Pool-polymorphic `__rust_dealloc(ptr, req, 8)` contract for a B-tree node (`leafBytes` /
    `internalBytes`), with relational pool transition `deallocStep b req b'`. -/
@[expose] def btreeDeallocSpec {B : Type} (pool : B → SepProp)
    (block : BitVec 64 → Nat → SepProp) (deallocStep : B → Nat → B → Prop)
    (b : B) (ptr : BitVec 64) (req : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ rb.x1 = BitVec.ofNat 64 req ∧ rb.x2 = 8#64⌝ ∗
    ptsToUninit ptr req ∗ block ptr req ∗ pool b
  post := fun _ _ => ∃ₛ b' : B, ⌜deallocStep b req b'⌝ ∗ pool b'

#derive_abi_frames btreeAllocSpec
#derive_abi_frames btreeDeallocSpec

/-- V2 `CallSpec` for `__rust_no_alloc_shim_is_unstable_v2`. -/
@[expose] def btreeNoAllocShimCallSpec : CallSpec :=
  CallSpec.fn0_void 0 (pre := emp) (post := emp)

/-- V2 `CallSpec` for `btreeAllocSpec`. -/
@[expose] def btreeAllocCallSpec {B : Type} (pool : B → SepProp)
    (block : BitVec 64 → Nat → SepProp) (validAlloc : BitVec 64 → Nat → Prop)
    (allocStep : B → Nat → B → Prop) (b : B) (req : Nat) (stackNeed : Nat := 0) : CallSpec :=
  CallSpec.fn2 stackNeed
    (pre := fun size align => ⌜size = BitVec.ofNat 64 req ∧ align = 8#64⌝ ∗ pool b)
    (post := fun _ _ p =>
      ∃ₛ b' : B, ⌜validAlloc p req ∧ allocStep b req b'⌝ ∗
        block p req ∗ ptsToUninit p req ∗ pool b')

/-- V2 `CallSpec` for `btreeDeallocSpec`. -/
@[expose] def btreeDeallocCallSpec {B : Type} (pool : B → SepProp)
    (block : BitVec 64 → Nat → SepProp) (deallocStep : B → Nat → B → Prop)
    (b : B) (ptr : BitVec 64) (req : Nat) (stackNeed : Nat := 0) : CallSpec :=
  CallSpec.fn3_void stackNeed
    (pre := fun x0 x1 x2 =>
      ⌜x0 = ptr ∧ x1 = BitVec.ofNat 64 req ∧ x2 = 8#64⌝ ∗
      ptsToUninit ptr req ∗ block ptr req ∗ pool b)
    (post := fun _ _ _ => ∃ₛ b' : B, ⌜deallocStep b req b'⌝ ∗ pool b')

/-- Allocation capability bundle for B-tree node allocations at `align = 8` (`leafBytes` /
    `internalBytes`), parameterized by pool state `B` and relational `allocStep`. -/
structure BTreeAllocOps (B : Type) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) where
  Ctx : SepProp
  [ctx_persistent : SepPersistent Ctx]
  pool : B → SepProp
  block : BitVec 64 → Nat → SepProp
  validAlloc : BitVec 64 → Nat → Prop
  validAlloc_basic : ∀ p req, validAlloc p req →
    p ≠ 0#64 ∧ p.toNat % 8 = 0 ∧ p.toNat + req ≤ USER_VA_LIMIT ∧ p.toNat + req ≤ 2 ^ 64
  canAlloc : B → Nat → Prop
  allocStep : B → Nat → B → Prop
  noAllocSym : String
  allocSym : String
  allocStackNeed : Nat
  no_alloc_shim_ok :
    AbiCallOk onExit (pl.symAddr noAllocSym) Ctx rustNoAllocShimSpec
  rust_alloc_ok : ∀ (b : B) (req : Nat), canAlloc b req →
    AbiCallOk onExit (pl.symAddr allocSym) Ctx
      (btreeAllocSpec pool block validAlloc allocStep b req allocStackNeed)

attribute [instance] BTreeAllocOps.ctx_persistent

/-- Lift `BTreeAllocOps.no_alloc_shim_ok` to V2 `FnSpecAt`. -/
theorem BTreeAllocOps.no_alloc_shim_fnSpecAt {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeAllocOps B onExit pl) :
    ops.Ctx ⊢ FnSpecAt onExit (pl.symAddr ops.noAllocSym) btreeNoAllocShimCallSpec :=
  fnSpecAt_of_abiCallOk <| AbiCallOk.conseq (Nat.le_refl _)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ops.no_alloc_shim_ok

/-- Lift `BTreeAllocOps.rust_alloc_ok` to V2 `FnSpecAt`. -/
theorem BTreeAllocOps.rust_alloc_fnSpecAt {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeAllocOps B onExit pl)
    (b : B) (req : Nat) (hcan : ops.canAlloc b req) :
    ops.Ctx ⊢ FnSpecAt onExit (pl.symAddr ops.allocSym)
      (btreeAllocCallSpec ops.pool ops.block ops.validAlloc ops.allocStep b req ops.allocStackNeed) := by
  refine fnSpecAt_of_abiCallOk (AbiCallOk.conseq
    (spec := btreeAllocSpec ops.pool ops.block ops.validAlloc ops.allocStep b req ops.allocStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) ?_ (ops.rust_alloc_ok b req hcan))
  intro _ rb'
  refine sepExists_elim fun p => sepExists_elim fun b' =>
    pure_sepConj_elim_left fun ⟨hp, hv, hst⟩ => ?_
  subst hp
  exact Entails.trans (pure_sepConj_intro_left ⟨hv, hst⟩ Entails.rfl)
    (sepExists_intro (fun b'' => ⌜ops.validAlloc rb'.x0 req ∧ ops.allocStep b req b''⌝ ∗
      ops.block rb'.x0 req ∗ ptsToUninit rb'.x0 req ∗ ops.pool b'') b')

/-- Turnkey constructor from `AllocOnlyPoolOps` (`Alloc/PoolExtra.lean`). -/
@[expose] def BTreeAllocOps.ofAllocOnlyPoolOps {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : AllocOnlyPoolOps B onExit pl) :
    BTreeAllocOps B onExit pl where
  Ctx := ops.Ctx
  ctx_persistent := ops.ctx_persistent
  pool := ops.Heap
  block := ops.Block
  validAlloc p req := p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + req ≤ USER_VA_LIMIT ∧ p.toNat + req ≤ 2 ^ 64
  validAlloc_basic _ _ h := ⟨h.1, by omega, h.2.2.1, h.2.2.2⟩
  canAlloc b req := 8 ≤ req ∧ req ≤ 2 ^ 62 ∧ ops.CanAlloc b req 8
  allocStep b req b' := b' = ops.afterAlloc b req
  noAllocSym := "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2"
  allocSym := "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc"
  allocStackNeed := ops.allocStackNeed
  no_alloc_shim_ok := ops.no_alloc_shim_ok
  rust_alloc_ok b req hcan := by
    obtain ⟨h8, h62, hcan'⟩ := hcan
    refine abiCallOk_conseq_pure (ops.rust_alloc_ok b)
      (fun rb => rb.x0.toNat = req) (Nat.le_refl _) ?_ ?_
    · intro rb
      simp only [btreeAllocSpec, rustAllocPoolSpec]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1⟩ => ?_
      have hreq : rb.x0.toNat = req := by
        rw [hx0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hal : rb.x1.toNat = 8 := by rw [hx1]; rfl
      refine pure_sepConj_intro_left hreq (pure_sepConj_intro_left ?_ Entails.rfl)
      rw [hreq, hal]; exact ⟨by omega, h62, by omega, h8, hcan'⟩
    · intro rb rb' hreq
      simp only [btreeAllocSpec, rustAllocPoolSpec, hreq]
      refine pure_sepConj_elim_left fun ⟨hne, h16, hva, h64⟩ => ?_
      refine Entails.trans ?_ (sepExists_intro (fun p => ∃ₛ b' : B,
        ⌜rb'.x0 = p ∧ (p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + req ≤ USER_VA_LIMIT ∧
          p.toNat + req ≤ 2 ^ 64) ∧ b' = ops.afterAlloc b req⌝ ∗
        ops.Block p req ∗ ptsToUninit p req ∗ ops.Heap b') rb'.x0)
      refine Entails.trans ?_ (sepExists_intro (fun b' =>
        ⌜rb'.x0 = rb'.x0 ∧ (rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
          rb'.x0.toNat + req ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + req ≤ 2 ^ 64) ∧
          b' = ops.afterAlloc b req⌝ ∗
        ops.Block rb'.x0 req ∗ ptsToUninit rb'.x0 req ∗ ops.Heap b') (ops.afterAlloc b req))
      refine pure_sepConj_intro_left ⟨rfl, ⟨hne, h16, hva, h64⟩, rfl⟩ ?_
      sep_perm

/-- Turnkey constructor from `AlignedRawVecPoolOps` (`Alloc/AlignedPoolOps.lean`). -/
@[expose] def BTreeAllocOps.ofAlignedRawVecPoolOps {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : AlignedRawVecPoolOps B onExit pl) :
    BTreeAllocOps B onExit pl :=
  BTreeAllocOps.ofAllocOnlyPoolOps (AllocOnlyPoolOps.ofRawVecPoolOps ops.toRawVecPoolOps)

/-- Rebind `BTreeAllocOps` to another `LinkPlacement` and symbol names resolving to the same addresses
    (e.g., canonical `btreeSymNoAllocShim` / `btreeSymAlloc` under `pullPlacementBTree`). -/
@[expose] def BTreeAllocOps.rebind {B : Type} {onExit : ProcessOutcome → Prop}
    {pl pl' : LinkPlacement} (ops : BTreeAllocOps B onExit pl)
    (noAllocSym' allocSym' : String)
    (hno : pl'.symAddr noAllocSym' = pl.symAddr ops.noAllocSym)
    (hal : pl'.symAddr allocSym' = pl.symAddr ops.allocSym) :
    BTreeAllocOps B onExit pl' where
  Ctx := ops.Ctx
  ctx_persistent := ops.ctx_persistent
  pool := ops.pool
  block := ops.block
  validAlloc := ops.validAlloc
  validAlloc_basic := ops.validAlloc_basic
  canAlloc := ops.canAlloc
  allocStep := ops.allocStep
  noAllocSym := noAllocSym'
  allocSym := allocSym'
  allocStackNeed := ops.allocStackNeed
  no_alloc_shim_ok := by rw [hno]; exact ops.no_alloc_shim_ok
  rust_alloc_ok b req hcan := by rw [hal]; exact ops.rust_alloc_ok b req hcan

/-- Reflexive-transitive closure of single-node B-tree deallocations, threading pool state
    across freeing `N` nodes in a subtree or dying iterator. -/
inductive BTreeFreeReach {B : Type} (deallocStep : B → Nat → B → Prop) : B → B → Prop where
  | refl (b : B) : BTreeFreeReach deallocStep b b
  | step {b b' b'' : B} {sz : Nat} :
      deallocStep b sz b' → BTreeFreeReach deallocStep b' b'' → BTreeFreeReach deallocStep b b''

theorem BTreeFreeReach.single {B : Type} {step : B → Nat → B → Prop} {b b' : B} {sz : Nat}
    (h : step b sz b') : BTreeFreeReach step b b' :=
  .step h (.refl b')

theorem BTreeFreeReach.trans {B : Type} {step : B → Nat → B → Prop} {b1 b2 b3 : B}
    (h12 : BTreeFreeReach step b1 b2) (h23 : BTreeFreeReach step b2 b3) :
    BTreeFreeReach step b1 b3 := by
  induction h12 with
  | refl => exact h23
  | step hs _ ih => exact .step hs (ih h23)

/-- Exact `n`-step deallocation relation (`deallocN`) for fixed-count node-free accounting. -/
inductive BTreeDeallocN {B : Type} (deallocStep : B → Nat → B → Prop) : Nat → B → B → Prop where
  | zero (b : B) : BTreeDeallocN deallocStep 0 b b
  | succ {n : Nat} {b b' b'' : B} {sz : Nat} :
      deallocStep b sz b' → BTreeDeallocN deallocStep n b' b'' →
      BTreeDeallocN deallocStep (n + 1) b b''

theorem BTreeDeallocN.toFreeReach {B : Type} {step : B → Nat → B → Prop} {n : Nat} {b b' : B}
    (h : BTreeDeallocN step n b b') : BTreeFreeReach step b b' := by
  induction h with
  | zero b => exact .refl b
  | succ hs _ ih => exact .step hs ih

theorem BTreeDeallocN.trans {B : Type} {step : B → Nat → B → Prop} {m n : Nat} {b1 b2 b3 : B}
    (h12 : BTreeDeallocN step m b1 b2) (h23 : BTreeDeallocN step n b2 b3) :
    BTreeDeallocN step (m + n) b1 b3 := by
  induction h12 with
  | zero => simpa using h23
  | succ hs _ ih =>
      rw [Nat.succ_add]
      exact .succ hs (ih h23)

/-- Deallocation capability bundle for B-tree nodes at `align = 8` (`leafBytes` / `internalBytes`). -/
structure BTreeDeallocOps (B : Type) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) where
  Ctx : SepProp
  [ctx_persistent : SepPersistent Ctx]
  pool : B → SepProp
  block : BitVec 64 → Nat → SepProp
  deallocStep : B → Nat → B → Prop
  deallocSym : String
  deallocStackNeed : Nat
  rust_dealloc_ok : ∀ (b : B) (ptr : BitVec 64) (sz : Nat), 8 ≤ sz →
    AbiCallOk onExit (pl.symAddr deallocSym) Ctx
      (btreeDeallocSpec pool block deallocStep b ptr sz deallocStackNeed)

attribute [instance] BTreeDeallocOps.ctx_persistent

/-- Lift `BTreeDeallocOps.rust_dealloc_ok` to V2 `FnSpecAt`. -/
theorem BTreeDeallocOps.rust_dealloc_fnSpecAt {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeDeallocOps B onExit pl)
    (b : B) (ptr : BitVec 64) (sz : Nat) (hsz : 8 ≤ sz) :
    ops.Ctx ⊢ FnSpecAt onExit (pl.symAddr ops.deallocSym)
      (btreeDeallocCallSpec ops.pool ops.block ops.deallocStep b ptr sz ops.deallocStackNeed) :=
  fnSpecAt_of_abiCallOk <| (ops.rust_dealloc_ok b ptr sz hsz).conseq
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)

/-- Turnkey constructor from `RawVecDeallocOps` (`Alloc/VecDropTemplates.lean`). -/
@[expose] def BTreeDeallocOps.ofRawVecDeallocOps {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecDeallocOps B onExit pl) (deallocSym : String)
    (haddr : pl.symAddr deallocSym = pl.resolveTarget ops.deallocTarget 0) :
    BTreeDeallocOps B onExit pl where
  Ctx := ops.Ctx
  ctx_persistent := ops.ctx_persistent
  pool := ops.Heap
  block := ops.Block
  deallocStep b sz b' := b' = ops.afterDealloc b sz
  deallocSym := deallocSym
  deallocStackNeed := ops.deallocStackNeed
  rust_dealloc_ok b ptr sz hsz := by
    have hpow8 : Pure.IsPow2Align16 8 := by unfold Pure.IsPow2Align16; decide
    have hpos : 0 < sz := by omega
    rw [haddr]
    refine AbiCallOk.conseq
      (spec := rustDeallocPoolSpec ops.Heap ops.Block ops.deallocStackNeed ops.afterDealloc b ptr sz 8)
      (Nat.le_refl _) ?_ ?_ (ops.rust_dealloc_ok b ptr sz 8 hpos hpow8 hsz)
    · intro rb
      simp only [btreeDeallocSpec, rustDeallocPoolSpec]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2⟩ => ?_
      exact pure_sepConj_intro_left ⟨hx0, hx1, hx2, hpos, hpow8, hsz⟩ Entails.rfl
    · intro _ _
      simp only [btreeDeallocSpec, rustDeallocPoolSpec]
      exact Entails.trans (pure_sepConj_intro_left rfl Entails.rfl)
        (sepExists_intro (fun b' => ⌜b' = ops.afterDealloc b sz⌝ ∗ ops.Heap b') (ops.afterDealloc b sz))

/-- Turnkey constructor from `AlignedRawVecPoolOps` (`Alloc/AlignedPoolOps.lean`). -/
@[expose] def BTreeDeallocOps.ofAlignedRawVecPoolOps {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : AlignedRawVecPoolOps B onExit pl) :
    BTreeDeallocOps B onExit pl where
  Ctx := ops.Ctx
  ctx_persistent := ops.ctx_persistent
  pool := ops.Heap
  block := ops.Block
  deallocStep b sz b' := b' = ops.afterDealloc b sz
  deallocSym := "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc"
  deallocStackNeed := ops.deallocStackNeed
  rust_dealloc_ok b ptr sz hsz := by
    have hpow8 : IsPow2Align 8 := by decide
    have hpos : 0 < sz := by omega
    refine AbiCallOk.conseq
      (spec := rustDeallocAlignedPoolSpec ops.Heap ops.Block ops.deallocStackNeed ops.afterDealloc b ptr sz 8)
      (Nat.le_refl _) ?_ ?_ (ops.rust_dealloc_ok b ptr sz 8 hpos hpow8 hsz)
    · intro rb
      simp only [btreeDeallocSpec, rustDeallocAlignedPoolSpec]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2⟩ => ?_
      exact pure_sepConj_intro_left ⟨hx0, hx1, hx2, hpos, hpow8, hsz⟩ Entails.rfl
    · intro _ _
      simp only [btreeDeallocSpec, rustDeallocAlignedPoolSpec]
      exact Entails.trans (pure_sepConj_intro_left rfl Entails.rfl)
        (sepExists_intro (fun b' => ⌜b' = ops.afterDealloc b sz⌝ ∗ ops.Heap b') (ops.afterDealloc b sz))

/-- Rebind `BTreeDeallocOps` to another `LinkPlacement` and symbol name resolving to the same address. -/
@[expose] def BTreeDeallocOps.rebind {B : Type} {onExit : ProcessOutcome → Prop}
    {pl pl' : LinkPlacement} (ops : BTreeDeallocOps B onExit pl)
    (deallocSym' : String) (hde : pl'.symAddr deallocSym' = pl.symAddr ops.deallocSym) :
    BTreeDeallocOps B onExit pl' where
  Ctx := ops.Ctx
  ctx_persistent := ops.ctx_persistent
  pool := ops.pool
  block := ops.block
  deallocStep := ops.deallocStep
  deallocSym := deallocSym'
  deallocStackNeed := ops.deallocStackNeed
  rust_dealloc_ok b ptr sz hsz := by rw [hde]; exact ops.rust_dealloc_ok b ptr sz hsz

/-- Memory-copy capability bundle for B-tree key/edge shifts (`memmove`, both overlapping in-buffer
    and disjoint) and cross-node copies (`memcpy`, into both uninitialized and initialized targets). -/
structure BTreeMemOps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [ctx_persistent : SepPersistent Ctx]
  memmoveSym : String
  memcpySym : String
  memmove_in_buf_ok : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
    AbiCallOk onExit (pl.symAddr memmoveSym) Ctx (memmoveInBufSpec base bufBs dstOff srcOff)
  memmove_ok : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
    AbiCallOk onExit (pl.symAddr memmoveSym) Ctx (memmoveSpec dq dstBs srcBs)
  memcpy_uninit_ok : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
    AbiCallOk onExit (pl.symAddr memcpySym) Ctx (memcpyUninitSpec dq srcBs)
  memcpy_ok : ∀ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
    AbiCallOk onExit (pl.symAddr memcpySym) Ctx (memcpySpec dq dstBs srcBs)

attribute [instance] BTreeMemOps.ctx_persistent

/-- Turnkey constructor for `BTreeMemOps` backed by verified `MuslRust` `memmove` and `memcpy`. -/
@[expose] def BTreeMemOps.ofMuslRust {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym_memmove : pl.symAddr "memmove" = pl.atomAddr memmoveAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hndef_memcpy : pl.undefWeak "memcpy" = false)
    (hven_memcpy : pl.veneerAt memmoveAtom.id 0x68 = none) :
    BTreeMemOps onExit pl where
  Ctx := CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl
  memmoveSym := "memmove"
  memcpySym := "memcpy"
  memmove_in_buf_ok base bufBs dstOff srcOff :=
    memmove_in_buf_sym_ok base bufBs dstOff srcOff hsym_memmove hsym_memcpy hndef_memcpy hven_memcpy
  memmove_ok dq dstBs srcBs :=
    memmove_sym_ok dq dstBs srcBs hsym_memmove hsym_memcpy hndef_memcpy hven_memcpy
  memcpy_uninit_ok dq srcBs :=
    (memcpy_uninit_sym_ok dq srcBs hsym_memcpy).mono_ctx (sepConj_elim_right _ _)
  memcpy_ok dq dstBs srcBs :=
    (memcpy_sym_ok dq dstBs srcBs hsym_memcpy).mono_ctx (sepConj_elim_right _ _)

/-- Rebind `BTreeMemOps` to another `LinkPlacement` and symbol names resolving to the same addresses. -/
@[expose] def BTreeMemOps.rebind {onExit : ProcessOutcome → Prop}
    {pl pl' : LinkPlacement} (ops : BTreeMemOps onExit pl)
    (memmoveSym' memcpySym' : String)
    (hmm : pl'.symAddr memmoveSym' = pl.symAddr ops.memmoveSym)
    (hmc : pl'.symAddr memcpySym' = pl.symAddr ops.memcpySym) :
    BTreeMemOps onExit pl' where
  Ctx := ops.Ctx
  ctx_persistent := ops.ctx_persistent
  memmoveSym := memmoveSym'
  memcpySym := memcpySym'
  memmove_in_buf_ok base bufBs dstOff srcOff := by
    rw [hmm]; exact ops.memmove_in_buf_ok base bufBs dstOff srcOff
  memmove_ok dq dstBs srcBs := by rw [hmm]; exact ops.memmove_ok dq dstBs srcBs
  memcpy_uninit_ok dq srcBs := by rw [hmc]; exact ops.memcpy_uninit_ok dq srcBs
  memcpy_ok dq dstBs srcBs := by rw [hmc]; exact ops.memcpy_ok dq dstBs srcBs

/-- Derived right-shift `memmove(base + shift, base, srcBs.length)` into `shift` trailing
    uninitialized bytes: materializes the trailing uninit region internally and yields
    `∃ stale, ⌜stale.length = shift⌝ ∗ ptsTo base .full stale ∗ ptsTo (base + shift) .full srcBs`. -/
@[expose] def btreeMemmoveShiftRightSpec (base : BitVec 64) (srcBs : List (BitVec 8))
    (shift : Nat) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = base + BitVec.ofNat 64 shift ∧
      rb.x1 = base ∧
      rb.x2.toNat = srcBs.length ∧
      srcBs.length < 2 ^ 63 ∧
      base.toNat + (srcBs.length + shift) ≤ 2 ^ 64⌝ ∗
    ptsTo base .full srcBs ∗
    ptsToUninit (base + BitVec.ofNat 64 srcBs.length) shift
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0⌝ ∗
    (∃ₛ stale : List (BitVec 8),
      ⌜stale.length = shift⌝ ∗
      ptsTo base .full stale ∗
      ptsTo (base + BitVec.ofNat 64 shift) .full srcBs)

#derive_abi_frames btreeMemmoveShiftRightSpec

theorem BTreeMemOps.memmove_shift_right_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : BTreeMemOps onExit pl) (base : BitVec 64) (srcBs : List (BitVec 8)) (shift : Nat) :
    AbiCallOk onExit (pl.symAddr ops.memmoveSym) ops.Ctx
      (btreeMemmoveShiftRightSpec base srcBs shift) := by
  refine AbiCallOk.def_iff.mpr fun rb cap hsp hle => ?_
  dsimp only [btreeMemmoveShiftRightSpec]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    ⌜rb.x0 = base + BitVec.ofNat 64 shift ∧ rb.x1 = base ∧ rb.x2.toNat = srcBs.length ∧
      srcBs.length < 2 ^ 63 ∧ base.toNat + (srcBs.length + shift) ≤ 2 ^ 64⌝ ∗
    (ptsToUninit (base + BitVec.ofNat 64 srcBs.length) shift ∗
      (ops.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsTo base .full srcBs))) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hx2, hlt63, hnw⟩ => ?_
  refine Reaches.materialize_uninit (base + BitVec.ofNat 64 srcBs.length) shift fun pad hpadLen => ?_
  have hmerge : (ptsTo base .full srcBs ∗ ptsTo (base + BitVec.ofNat 64 srcBs.length) .full pad) =
      ptsTo base .full (srcBs ++ pad) :=
    (ptsTo_append (addr := base) (dq := .full) (bs1 := srcBs) (bs2 := pad)
      (by rw [hpadLen]; omega)).symm
  have hcall := AbiCallOk.def_iff.mp (ops.memmove_in_buf_ok base (srcBs ++ pad) shift 0) rb cap hsp hle
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
  · dsimp only [memmoveInBufSpec]
    rw [← hmerge]
    have hpre : rb.x0 = base + BitVec.ofNat 64 shift ∧
        rb.x1 = base + BitVec.ofNat 64 0 ∧
        shift + rb.x2.toNat ≤ (srcBs ++ pad).length ∧
        0 + rb.x2.toNat ≤ (srcBs ++ pad).length ∧
        rb.x2.toNat < 2 ^ 63 ∧
        base.toNat + (srcBs ++ pad).length ≤ 2 ^ 64 := by
      simp only [BitVec.add_zero, List.length_append, hpadLen]
      exact ⟨hx0, hx1, by omega, by omega, by omega, by omega⟩
    refine Entails.trans (by sep_perm : _ ⊢
      ops.Ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      (ptsTo base .full srcBs ∗ ptsTo (base + BitVec.ofNat 64 srcBs.length) .full pad)) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left hpre Entails.rfl)))
  · intro pc'
    dsimp only [memmoveInBufSpec]
    refine sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    have hws : AtomSep.Pure.writeSlice (srcBs ++ pad) shift
        (AtomSep.Pure.readSlice (srcBs ++ pad) 0 rb.x2.toNat) =
        (srcBs ++ pad).take shift ++ srcBs := by
      have hread : AtomSep.Pure.readSlice (srcBs ++ pad) 0 rb.x2.toNat = srcBs := by
        unfold AtomSep.Pure.readSlice
        rw [List.drop_zero, hx2, List.take_left]
      rw [hread]
      unfold AtomSep.Pure.writeSlice
      have hdrop : (srcBs ++ pad).drop (shift + srcBs.length) = [] :=
        List.drop_eq_nil_of_le (by simp [hpadLen]; omega)
      rw [hdrop, List.append_nil]
    have htlen : ((srcBs ++ pad).take shift).length = shift :=
      List.length_take_of_le (by simp [hpadLen])
    rw [hws, ptsTo_append (addr := base) (dq := .full) (by rw [htlen]; omega), htlen]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜rb'.x0 = rb.x0⌝ ∗
      (ptsTo base .full ((srcBs ++ pad).take shift) ∗ ptsTo (base + BitVec.ofNat 64 shift) .full srcBs)) ?_
    refine sepConj_mono_right _ ?_
    exact Entails.trans (pure_sepConj_intro_left htlen Entails.rfl)
      (sepExists_intro (fun stale => ⌜stale.length = shift⌝ ∗
        ptsTo base .full stale ∗ ptsTo (base + BitVec.ofNat 64 shift) .full srcBs)
        ((srcBs ++ pad).take shift))

/-! ## 4. Machine-Level Predicates for `dying_next`, `BalancingContext`, `remove_leaf_kv`, & `clone_subtree` -/

/-! ### 4a. `IntoIter<usize, SetValZST>::dying_next` (`72`-byte Iterator & `24`-byte `sret`) -/

/-- Pointer-annotated ancestor frame for post-order `IntoIter<usize, SetValZST>::dying_next`.
    `prevKeys` and `prevChildPtrs` are the already-visited/freed prefix of length `prevKeys.length`;
    the currently active child sits at edge `prevKeys.length`, and `remKeys`/`remChildren`
    (starting at edge `prevKeys.length + 1`) remain live on the heap. -/
structure BTreeDyingPtrFrame where
  nodePtr       : BitVec 64
  prevKeys      : List (BitVec 64)
  remKeys       : List (BitVec 64)
  prevChildPtrs : List (BitVec 64)
  remChildPtrs  : List (BitVec 64)
  remChildren   : List (BTreeNode (BitVec 64) Unit)

namespace BTreeDyingPtrFrame

@[expose] def curEdgeIdx (f : BTreeDyingPtrFrame) : Nat :=
  f.prevKeys.length

/-- Remaining keys contributed in-order by this ancestor frame (`remKeys` interleaved with
    `remChildren`). -/
@[expose] def remToList (f : BTreeDyingPtrFrame) : List (BitVec 64) :=
  (interleaveEntries (f.remKeys.map (·, ())) ([] :: f.remChildren.map BTreeNode.toList)).map Prod.fst

end BTreeDyingPtrFrame

/-- Spatial ownership of one internal ancestor frame during `dying_next`: owns the `200`-byte
    internal node block, header/keys/edges, and only the unvisited `remChildren` subtrees
    (starting at edge index `f.curEdgeIdx + 1`). -/
@[expose] def RustBTreeDyingFrameAt (block : BitVec 64 → Nat → SepProp)
    (parentPtr : BitVec 64) (parentIdx? : Option Nat) (curChildPtr : BitVec 64)
    (f : BTreeDyingPtrFrame) : SepProp :=
  let allEntries := (f.prevKeys ++ f.remKeys).map (·, ())
  let allEdges := f.prevChildPtrs ++ curChildPtr :: f.remChildPtrs
  ⌜f.prevChildPtrs.length = f.prevKeys.length ∧
    f.remChildPtrs.length = f.remChildren.length ∧
    f.remChildren.length = f.remKeys.length ∧
    f.nodePtr.toNat + 200 ≤ 2 ^ 64⌝ ∗
  block f.nodePtr 200 ∗
  BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
    f.nodePtr parentPtr parentIdx? allEntries ∗
  ptsTo (f.nodePtr + 104#64) .full (usizeListBytes allEdges) ∗
  ptsToUninit (f.nodePtr + BitVec.ofNat 64 (104 + 8 * allEdges.length))
    (8 * (BTREE_MAX_EDGES - allEdges.length)) ∗
  RustBTreeChildrenAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
    f.nodePtr (f.curEdgeIdx + 1) f.remChildPtrs f.remChildren

/-- Parent pointer seen by the current node below a dying-iterator ancestor stack. -/
@[expose] def dyingStackParent : List BTreeDyingPtrFrame → BitVec 64
  | [] => 0#64
  | f :: _ => f.nodePtr

/-- Parent edge index seen by the current node below a dying-iterator ancestor stack. -/
@[expose] def dyingStackParentIdx : List BTreeDyingPtrFrame → Option Nat
  | [] => none
  | f :: _ => some f.curEdgeIdx

/-- Ownership of the upward stack of partially-drained internal ancestors in `dying_next`
    (innermost parent at head, root internal node at tail). -/
@[expose] def RustBTreeDyingStackAt (block : BitVec 64 → Nat → SepProp) :
    BitVec 64 → List BTreeDyingPtrFrame → SepProp
  | _, [] => emp
  | curChildPtr, f :: rest =>
      RustBTreeDyingFrameAt block (dyingStackParent rest) (dyingStackParentIdx rest) curChildPtr f ∗
      RustBTreeDyingStackAt block f.nodePtr rest

/-- Exact `72`-byte exhausted `IntoIter<usize, SetValZST>` layout (`front = None`, `length = 0`,
    `back` uninitialized/unused) after `dying_next` returns `None`. -/
@[expose] def RustBTreeDyingIterDoneAt (iterPtr : BitVec 64) : SepProp :=
  ⌜iterPtr ≠ 0#64 ∧ iterPtr.toNat % 8 = 0 ∧ iterPtr.toNat + 72 ≤ 2 ^ 64⌝ ∗
  ptsToU64 iterPtr .full 0#64 ∗
  ptsToUninit (iterPtr + 8#64) 24 ∗
  ptsToUninit (iterPtr + 32#64) 32 ∗
  ptsToU64 (iterPtr + 64#64) .full 0#64

/-- Reclaim an exhausted `72`-byte `RustBTreeDyingIterDoneAt` into `ptsToUninit iterPtr 72`. -/
theorem rustBTreeDyingIterDoneAt_to_uninit (iterPtr : BitVec 64) :
    RustBTreeDyingIterDoneAt iterPtr ⊢ |==> ptsToUninit iterPtr 72 := by
  unfold RustBTreeDyingIterDoneAt
  refine pure_sepConj_elim_left fun _ => ?_
  refine Entails.trans
    (bupd_pair (ptsToU64_reclaim iterPtr 0#64)
      (bupd_pair (bupd_intro _)
        (bupd_pair (bupd_intro _) (ptsToU64_reclaim (iterPtr + 64#64) 0#64))))
    (bupd_mono ?_)
  have h1 := ptsToUninit_split iterPtr 8 24 (by decide)
  have h2 := ptsToUninit_split iterPtr 32 32 (by decide)
  have h3 := ptsToUninit_split iterPtr 64 8 (by decide)
  rw [h3, h2, h1]; sep_perm

/-- Unstepped, stepped, or exhausted `72`-byte `IntoIter<usize, SetValZST>` ownership matching
    `btreeDyingNextUsizeCanon`, indexed directly by the remaining in-order key list `rem` so it
    composes directly with `BTreeTemplates.btreeDyingNextStepSpec`:
    - **Done** (`rem = []`): `RustBTreeDyingIterDoneAt iterPtr` (`+0x00 = 0`, `length = 0`, `0` nodes);
    - **Unstepped root** (`LazyLeafHandle::Root`): `+0x00 = 1, +0x08 = 0, +0x10 = rootPtr, +0x18 = h`,
      `+0x40 = rem.length`, owning `RustBTreeNodeAt` for `t` with `rem = t.toList.map Prod.fst`;
    - **Stepped leaf** (`LazyLeafHandle::Edge`): `+0x00 = 1, +0x08 = leafPtr, +0x10 = 0, +0x18 = idx`,
      `+0x40 = rem.length`, owning `leafPtr` and the partially-drained internal ancestor stack.
    In all cases `[iterPtr + 0x20 .. +0x40)` (`back`) is never read or written by `dying_next`. -/
@[expose] def RustBTreeDyingIterAt (block : BitVec 64 → Nat → SepProp)
    (iterPtr : BitVec 64) (rem : List (BitVec 64)) : SepProp :=
  (⌜rem = []⌝ ∗ RustBTreeDyingIterDoneAt iterPtr) ∨ₛ
  (⌜iterPtr ≠ 0#64 ∧ iterPtr.toNat % 8 = 0 ∧ iterPtr.toNat + 72 ≤ 2 ^ 64 ∧
    rem.length < 2 ^ 64⌝ ∗
   ptsToUninit (iterPtr + 32#64) 32 ∗
   ptsToU64 (iterPtr + 64#64) .full (BitVec.ofNat 64 rem.length) ∗
   ((∃ₛ (rootPtr : BitVec 64) (h : Nat) (t : BTreeNode (BitVec 64) Unit),
       ⌜BTreeHeightWf h t ∧ BTreeEdgeCountWf t ∧ h < 2 ^ 64 ∧
         rem = t.toList.map Prod.fst⌝ ∗
       RustBTreeLazyHandleInitAt iterPtr (some (rootPtr, h)) ∗
       RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         rootPtr 0#64 none t) ∨ₛ
    (∃ₛ (leafPtr : BitVec 64) (prevKeys remLeafKeys : List (BitVec 64))
        (stack : List BTreeDyingPtrFrame),
       ⌜rem = remLeafKeys ++ stack.flatMap BTreeDyingPtrFrame.remToList ∧
         (∀ (i : Nat) (f : BTreeDyingPtrFrame), stack[i]? = some f →
           ∀ c ∈ f.remChildren, BTreeHeightWf i c ∧ BTreeEdgeCountWf c)⌝ ∗
       ptsToU64 iterPtr .full 1#64 ∗
       ptsToU64 (iterPtr + 8#64) .full leafPtr ∗
       ptsToU64 (iterPtr + 16#64) .full 0#64 ∗
       ptsToU64 (iterPtr + 24#64) .full (BitVec.ofNat 64 prevKeys.length) ∗
       RustBTreeLeafAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
         leafPtr (dyingStackParent stack) (dyingStackParentIdx stack)
         ((prevKeys ++ remLeafKeys).map (·, ())) ∗
       RustBTreeDyingStackAt block leafPtr stack)))

private theorem rustBTreeLazyHandleInitAt_to_uninit (ptr : BitVec 64)
    (h : Option (BitVec 64 × Nat)) :
    RustBTreeLazyHandleInitAt ptr h ⊢ |==> ptsToUninit ptr 32 := by
  cases h with
  | none =>
      unfold RustBTreeLazyHandleInitAt
      refine Entails.trans (bupd_pair (ptsToU64_reclaim ptr 0#64) (bupd_intro _)) (bupd_mono ?_)
      rw [ptsToUninit_split ptr 8 24 (by decide)]; exact Entails.rfl
  | some p =>
      rcases p with ⟨rootPtr, ht⟩
      unfold RustBTreeLazyHandleInitAt
      refine Entails.trans
        (bupd_pair (ptsToU64_reclaim ptr 1#64)
          (bupd_pair (ptsToU64_reclaim (ptr + 8#64) 0#64)
            (bupd_pair (ptsToU64_reclaim (ptr + 16#64) rootPtr)
              (ptsToU64_reclaim (ptr + 24#64) (BitVec.ofNat 64 ht)))))
        (bupd_mono ?_)
      have h1 := ptsToUninit_split ptr 8 8 (by decide)
      have h2 := ptsToUninit_split ptr 16 8 (by decide)
      have h3 := ptsToUninit_split ptr 24 8 (by decide)
      rw [h3, h2, h1]; sep_perm

/-- Bridge a freshly constructed `RustBTreeIntoIterInitAt` (from `<BTreeSet as Drop>::drop` or
    `BTreeSet::into_iter`) into `RustBTreeDyingIterAt` ready for `dying_next`. -/
theorem rustBTreeIntoIterInitAt_to_dyingIterAt (block : BitVec 64 → Nat → SepProp)
    (iterPtr : BitVec 64) (root : BTreeRoot (BitVec 64) Unit)
    (hbounds : match root with | .empty => True | .root h t => h < 2 ^ 64 ∧ t.size < 2 ^ 64) :
    RustBTreeIntoIterInitAt block btreeLayoutUsizeSet StrictOrder.bv64 usizeKeyRep
      (fun _ _ => emp) iterPtr root ⊢
      |==> RustBTreeDyingIterAt block iterPtr (root.toList.map Prod.fst) := by
  cases root with
  | empty =>
      simp only [RustBTreeIntoIterInitAt, BTreeRoot.toList, List.map_nil]
      refine pure_sepConj_elim_left fun ⟨hne, hal, h72, _⟩ => ?_
      refine Entails.trans
        (bupd_pair (bupd_intro _)
          (bupd_pair (rustBTreeLazyHandleInitAt_to_uninit (iterPtr + 32#64) none) (bupd_intro _)))
        (bupd_mono ?_)
      refine Entails.trans ?_ (sepOr_intro_left _ _)
      refine pure_sepConj_intro_left rfl ?_
      unfold RustBTreeDyingIterDoneAt
      dsimp only [RustBTreeLazyHandleInitAt]
      refine pure_sepConj_intro_left ⟨hne, hal, h72⟩ ?_
      sep_perm
  | root h t =>
      simp only [RustBTreeIntoIterInitAt, BTreeRoot.toList]
      refine pure_sepConj_elim_left fun ⟨hne, hal, h72, hinv⟩ => ?_
      refine sepExists_elim fun rootPtr => ?_
      have hedge : BTreeEdgeCountWf t := btreeEdgeCountWf_of_lenWf hinv.1
      have hlen : (t.toList.map Prod.fst).length = t.size := by simp [BTreeNode.size]
      refine Entails.trans
        (bupd_pair (bupd_intro _)
          (bupd_pair (rustBTreeLazyHandleInitAt_to_uninit (iterPtr + 32#64) (some (rootPtr, h)))
            (bupd_pair (bupd_intro _) (bupd_intro _))))
        (bupd_mono ?_)
      unfold RustBTreeDyingIterAt
      refine Entails.trans ?_ (sepOr_intro_right _ _)
      rw [hlen]
      refine pure_sepConj_intro_left ⟨hne, hal, h72, hbounds.2⟩ ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ptsToUninit (iterPtr + 32#64) 32 ∗
        ptsToU64 (iterPtr + 64#64) .full (BitVec.ofNat 64 t.size) ∗
        (RustBTreeLazyHandleInitAt iterPtr (some (rootPtr, h)) ∗
          RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
            rootPtr 0#64 none t)) ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ (Entails.trans ?_ (sepOr_intro_left _ _)))
      refine Entails.trans ?_ (sepExists_intro _ rootPtr)
      refine Entails.trans ?_ (sepExists_intro _ h)
      refine Entails.trans ?_ (sepExists_intro _ t)
      exact pure_sepConj_intro_left ⟨hinv.2.1, hedge, hbounds.1, rfl⟩ Entails.rfl

/-- `24`-byte `sret` output slot for `IntoIter<usize, SetValZST>::dying_next`
    (`Option<Handle<NodeRef<Dying, usize, SetValZST, LeafOrInternal>, KV>>`):
    - `none`: `[outPtr + 0x00] = 0#64`, `[outPtr + 0x08 .. +0x18)` uninit;
    - `some (nodePtr, height, kvIdx)`: `[+0x00] = nodePtr` (`≠ 0`), `[+0x08] = height`, `[+0x10] = kvIdx`. -/
@[expose] def RustBTreeDyingNextOutAt (outPtr : BitVec 64)
    (out : Option (BitVec 64 × Nat × Nat)) : SepProp :=
  match out with
  | none =>
      ptsToU64 outPtr .full 0#64 ∗ ptsToUninit (outPtr + 8#64) 16
  | some (nodePtr, height, kvIdx) =>
      ⌜nodePtr ≠ 0#64⌝ ∗
      ptsToU64 outPtr .full nodePtr ∗
      ptsToU64 (outPtr + 8#64) .full (BitVec.ofNat 64 height) ∗
      ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 kvIdx)

theorem rustBTreeDyingNextOutAt_to_uninit (outPtr : BitVec 64)
    (out : Option (BitVec 64 × Nat × Nat)) :
    RustBTreeDyingNextOutAt outPtr out ⊢ |==> ptsToUninit outPtr 24 := by
  cases out with
  | none =>
      unfold RustBTreeDyingNextOutAt
      refine Entails.trans (bupd_pair (ptsToU64_reclaim outPtr 0#64) (bupd_intro _)) (bupd_mono ?_)
      rw [ptsToUninit_split outPtr 8 16 (by decide)]; exact Entails.rfl
  | some p =>
      rcases p with ⟨nodePtr, height, kvIdx⟩
      unfold RustBTreeDyingNextOutAt
      refine pure_sepConj_elim_left fun _ => ?_
      refine Entails.trans
        (bupd_pair (ptsToU64_reclaim outPtr nodePtr)
          (bupd_pair (ptsToU64_reclaim (outPtr + 8#64) (BitVec.ofNat 64 height))
            (ptsToU64_reclaim (outPtr + 16#64) (BitVec.ofNat 64 kvIdx))))
        (bupd_mono ?_)
      have h1 := ptsToUninit_split outPtr 8 8 (by decide)
      have h2 := ptsToUninit_split outPtr 16 8 (by decide)
      rw [h2, h1]; sep_perm

/-! ### 4b. `BalancingContext<usize, SetValZST>` (`56` B) & `merge_tracking_child_edge` (`24` B `sret`) -/

/-- Exact `56`-byte `alloc::collections::btree::node::BalancingContext<usize, SetValZST>` header
    passed in `x0` to `bulk_steal_left`, `bulk_steal_right`, and `merge_tracking_child_edge`:
    - `+0x00`: `parent.node` (`parentPtr`)
    - `+0x08`: `parent.height` (`parentH = childH + 1`)
    - `+0x10`: `parent.idx` (`leftEdgeIdx`, separator index between `left` and `right`)
    - `+0x18`: `left_child.node` (`leftPtr`)
    - `+0x20`: `left_child.height` (`leftH = childH`)
    - `+0x28`: `right_child.node` (`rightPtr`)
    - `+0x30`: `right_child.height` (`rightH = childH`). -/
@[expose] def BTreeBalancingCtxHdrAt (ctxPtr parentPtr : BitVec 64)
    (parentH leftEdgeIdx : Nat) (leftPtr : BitVec 64) (leftH : Nat)
    (rightPtr : BitVec 64) (rightH : Nat) : SepProp :=
  ptsToU64 ctxPtr .full parentPtr ∗
  ptsToU64 (ctxPtr + 8#64) .full (BitVec.ofNat 64 parentH) ∗
  ptsToU64 (ctxPtr + 16#64) .full (BitVec.ofNat 64 leftEdgeIdx) ∗
  ptsToU64 (ctxPtr + 24#64) .full leftPtr ∗
  ptsToU64 (ctxPtr + 32#64) .full (BitVec.ofNat 64 leftH) ∗
  ptsToU64 (ctxPtr + 40#64) .full rightPtr ∗
  ptsToU64 (ctxPtr + 48#64) .full (BitVec.ofNat 64 rightH)

/-- Reclaim a `56`-byte `BTreeBalancingCtxHdrAt` into `ptsToUninit ctxPtr 56`. -/
theorem btreeBalancingCtxHdrAt_to_uninit (ctxPtr parentPtr : BitVec 64)
    (parentH leftEdgeIdx : Nat) (leftPtr : BitVec 64) (leftH : Nat)
    (rightPtr : BitVec 64) (rightH : Nat) :
    BTreeBalancingCtxHdrAt ctxPtr parentPtr parentH leftEdgeIdx leftPtr leftH rightPtr rightH ⊢
      |==> ptsToUninit ctxPtr 56 := by
  unfold BTreeBalancingCtxHdrAt
  refine Entails.trans
    (bupd_pair (ptsToU64_reclaim ctxPtr parentPtr)
      (bupd_pair (ptsToU64_reclaim (ctxPtr + 8#64) _)
        (bupd_pair (ptsToU64_reclaim (ctxPtr + 16#64) _)
          (bupd_pair (ptsToU64_reclaim (ctxPtr + 24#64) leftPtr)
            (bupd_pair (ptsToU64_reclaim (ctxPtr + 32#64) _)
              (bupd_pair (ptsToU64_reclaim (ctxPtr + 40#64) rightPtr)
                (ptsToU64_reclaim (ctxPtr + 48#64) _)))))))
    (bupd_mono ?_)
  have h1 := ptsToUninit_split ctxPtr 8 8 (by decide)
  have h2 := ptsToUninit_split ctxPtr 16 8 (by decide)
  have h3 := ptsToUninit_split ctxPtr 24 8 (by decide)
  have h4 := ptsToUninit_split ctxPtr 32 8 (by decide)
  have h5 := ptsToUninit_split ctxPtr 40 8 (by decide)
  have h6 := ptsToUninit_split ctxPtr 48 8 (by decide)
  rw [h6, h5, h4, h3, h2, h1]; sep_perm

/-- Complete spatial ownership of a `BalancingContext<usize, SetValZST>` for `bulk_steal_left` /
    `bulk_steal_right`: owns the `56`-byte header, the parent's separator key at `leftEdgeIdx`,
    and the `left` and `right` sibling subtrees at height `childH`. -/
@[expose] def RustBTreeBalancingCtxAt (block : BitVec 64 → Nat → SepProp)
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sep : BitVec 64)
    (left right : BTreeNode (BitVec 64) Unit) : SepProp :=
  ⌜parentPtr ≠ 0#64 ∧ parentPtr.toNat % 8 = 0 ∧ parentPtr.toNat + 200 ≤ 2 ^ 64 ∧
    leftEdgeIdx < BTREE_CAPACITY ∧ childH + 1 < 2 ^ 64 ∧
    (childH = 0 → left.isLeaf = true ∧ right.isLeaf = true) ∧
    (0 < childH → left.isLeaf = false ∧ right.isLeaf = false) ∧
    BTreeHeightWf childH left ∧ BTreeHeightWf childH right⌝ ∗
  BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
  ptsToU64 (parentPtr + BitVec.ofNat 64 (8 + 8 * leftEdgeIdx)) .full sep ∗
  RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
    leftPtr parentPtr (some leftEdgeIdx) left ∗
  RustBTreeNodeAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
    rightPtr parentPtr (some (leftEdgeIdx + 1)) right

/-- Exact `24`-byte `sret` output (`Handle<NodeRef<Mut, usize, SetValZST, LeafOrInternal>, Edge>`)
    written to `x8` by `BalancingContext<usize, SetValZST>::merge_tracking_child_edge`:
    - `+0x00`: `mergedNodePtr` (`leftPtr`)
    - `+0x08`: `height` (`childH`)
    - `+0x10`: `newEdgeIdx` (`(if side = Right then left.len + 1 else 0) + edgeIdx`). -/
@[expose] def BTreeMergeTrackingSretAt (sretPtr nodePtr : BitVec 64)
    (height edgeIdx : Nat) : SepProp :=
  ptsToU64 sretPtr .full nodePtr ∗
  ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 height) ∗
  ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 edgeIdx)

theorem btreeMergeTrackingSretAt_to_uninit (sretPtr nodePtr : BitVec 64)
    (height edgeIdx : Nat) :
    BTreeMergeTrackingSretAt sretPtr nodePtr height edgeIdx ⊢ |==> ptsToUninit sretPtr 24 := by
  unfold BTreeMergeTrackingSretAt
  refine Entails.trans
    (bupd_pair (ptsToU64_reclaim sretPtr nodePtr)
      (bupd_pair (ptsToU64_reclaim (sretPtr + 8#64) _)
        (ptsToU64_reclaim (sretPtr + 16#64) _)))
    (bupd_mono ?_)
  have h1 := ptsToUninit_split sretPtr 8 8 (by decide)
  have h2 := ptsToUninit_split sretPtr 16 8 (by decide)
  rw [h2, h1]; sep_perm

/-! ### 4c. `remove_leaf_kv<usize, SetValZST>` (`24` B Input Handle, `32` B `sret`) & `clone_subtree` (`24` B `sret`) -/

/-- Exact `24`-byte `Handle<NodeRef<Mut, usize, SetValZST, Leaf>, KV>` input struct passed in `x0`
    to `remove_leaf_kv<usize, SetValZST>`:
    - `+0x00`: `leafPtr`
    - `+0x08`: `height` (`0` for a leaf)
    - `+0x10`: `idx` (`idx < leaf.len`). -/
@[expose] def RustBTreeLeafHandleAt (handlePtr leafPtr : BitVec 64)
    (height idx : Nat) : SepProp :=
  ptsToU64 handlePtr .full leafPtr ∗
  ptsToU64 (handlePtr + 8#64) .full (BitVec.ofNat 64 height) ∗
  ptsToU64 (handlePtr + 16#64) .full (BitVec.ofNat 64 idx)

theorem rustBTreeLeafHandleAt_to_uninit (handlePtr leafPtr : BitVec 64)
    (height idx : Nat) :
    RustBTreeLeafHandleAt handlePtr leafPtr height idx ⊢ |==> ptsToUninit handlePtr 24 :=
  btreeMergeTrackingSretAt_to_uninit handlePtr leafPtr height idx

/-- Exact `32`-byte `sret` output (`((usize, SetValZST), Handle<NodeRef<Mut, ..., Leaf>, Edge>)`)
    written to `x8` by `remove_leaf_kv<usize, SetValZST>`:
    - `+0x00`: `removedKey`
    - `+0x08`: `newLeafPtr`
    - `+0x10`: `height` (`0`)
    - `+0x18`: `newEdgeIdx` (`newEdgeIdx ≤ newLeaf.len`). -/
@[expose] def RustBTreeRemoveOutAt (sretPtr removedKey newLeafPtr : BitVec 64)
    (height newEdgeIdx : Nat) : SepProp :=
  ptsToU64 sretPtr .full removedKey ∗
  ptsToU64 (sretPtr + 8#64) .full newLeafPtr ∗
  ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 height) ∗
  ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 newEdgeIdx)

theorem rustBTreeRemoveOutAt_to_uninit (sretPtr removedKey newLeafPtr : BitVec 64)
    (height newEdgeIdx : Nat) :
    RustBTreeRemoveOutAt sretPtr removedKey newLeafPtr height newEdgeIdx ⊢
      |==> ptsToUninit sretPtr 32 := by
  unfold RustBTreeRemoveOutAt
  refine Entails.trans
    (bupd_pair (ptsToU64_reclaim sretPtr removedKey)
      (bupd_pair (ptsToU64_reclaim (sretPtr + 8#64) newLeafPtr)
        (bupd_pair (ptsToU64_reclaim (sretPtr + 16#64) _)
          (ptsToU64_reclaim (sretPtr + 24#64) _))))
    (bupd_mono ?_)
  have h1 := ptsToUninit_split sretPtr 8 8 (by decide)
  have h2 := ptsToUninit_split sretPtr 16 8 (by decide)
  have h3 := ptsToUninit_split sretPtr 24 8 (by decide)
  rw [h3, h2, h1]; sep_perm

/-- Complete spatial context for `remove_leaf_kv<usize, SetValZST>`: owns the `24`-byte input
    leaf KV handle (`x0`), the `1`-byte emptied-internal-root flag (`x1`), the `32`-byte `sret`
    slot (`x8`), the focused leaf node, and the upward spatial zipper `z` up to `rootPtr`. -/
@[expose] def RustBTreeRemoveCtxAt (block : BitVec 64 → Nat → SepProp)
    (handlePtr flagPtr sretPtr rootPtr leafPtr : BitVec 64)
    (leafEntries : List (BitVec 64 × Unit))
    (z : List (BTreeZipPtrFrame (BitVec 64) Unit))
    (idx : Nat) (flagByte : BitVec 8) : SepProp :=
  ⌜idx < leafEntries.length ∧
    z.length + 1 < 2 ^ 64 ∧
    sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
  RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
  ptsToU8 flagPtr .full flagByte ∗
  ptsToUninit sretPtr 32 ∗
  RustBTreeLeafAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
    leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) leafEntries ∗
  RustBTreeZipperAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
    rootPtr 0#64 none leafPtr z

/-- Exact `24`-byte `sret` output written to `x8` by
    `BTreeMap::clone::clone_subtree<u16, SetValZST>`:
    - `+0x00`: `newNodePtr` (`≠ 0`)
    - `+0x08`: `height`
    - `+0x10`: `size` (total number of keys in the cloned subtree). -/
@[expose] def RustBTreeCloneOutAt (sretPtr newNodePtr : BitVec 64)
    (height size : Nat) : SepProp :=
  ⌜newNodePtr ≠ 0#64⌝ ∗
  ptsToU64 sretPtr .full newNodePtr ∗
  ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 height) ∗
  ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 size)

theorem rustBTreeCloneOutAt_to_uninit (sretPtr newNodePtr : BitVec 64)
    (height size : Nat) :
    RustBTreeCloneOutAt sretPtr newNodePtr height size ⊢ |==> ptsToUninit sretPtr 24 := by
  unfold RustBTreeCloneOutAt
  exact pure_sepConj_elim_left fun _ =>
    btreeMergeTrackingSretAt_to_uninit sretPtr newNodePtr height size

end VerifiedLibraries.RustStd.Collections

end
