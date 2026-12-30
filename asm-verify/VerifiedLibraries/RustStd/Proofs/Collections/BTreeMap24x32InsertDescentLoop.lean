/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeSetDefs
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMapZipperAt
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertDefs
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertBase
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertDescent
public import VerifiedLibraries.RustStd.Proofs.Pure.BTreeMapInsertPure

import VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32InsertDecomp

/-!
# Tree Descent Loop & Postcondition Packing (`BTreeMap<String, V>::insert`)

Decomposed, opaque-framed steppers for `blk 2`, `blk 8`, and `blk 9`, shared
`btreeMap24x32InsertPost` packing helpers, and the inductive `descent_loop_wp`
over `BTreeZipSegOwnKV` + `BTreeNodeOwnKV`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.BTreeMap

open Arm64 Arm64.Obj Arm64.Process AsmCore.Process
open AtomSep AtomSep.ABI AtomSep.ABI.V2 AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Pure.BTree
open VerifiedLibraries.RustStd.Collections
open VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32InsertDecomp

public section

/-! ## 1. Opaque-Framed Block Steppers (`blk 2`, `blk 8`, `blk 9`) -/

theorem bv64_mul24_of_u16 (n : Nat) (hn : n ≤ 11) :
    ((BitVec.ofNat 16 n).zeroExtend 64 + ((BitVec.ofNat 16 n).zeroExtend 64 <<< 1)) <<< 3 =
      BitVec.ofNat 64 (24 * n) := by
  have hz : (BitVec.ofNat 16 n).zeroExtend 64 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : n < 2 ^ 16), Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  rw [hz]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    
    
    Nat.mod_eq_of_lt (by omega : 24 * n < 2 ^ 64)]
  omega

/-- Opaque-framed `blk 2` stepper: loads `len` at `curPtr + 0x272` and enters `blk 3`. -/
theorem blk2_step_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (keyPtr keyBufPtr curPtr : BitVec 64) (curH kLen nodeLen : Nat) (F : SepProp)
    (hLen11 : nodeLen ≤ 11)
    (hCont : (ptsToU16 (curPtr + 0x272#64) .full (BitVec.ofNat 16 nodeLen) ∗ F) ⊢
      (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 3
        [.int .w64 keyPtr,
         .int .w64 (curPtr + 0x168#64 + BitVec.ofNat 64 (24 * 0)),
         .int .w64 keyBufPtr, .int .w64 (ab 0 + 256#64),
         .int .w64 curPtr, .int .w64 (BitVec.ofNat 64 curH),
         .int .w64 (BitVec.ofNat 64 kLen),
         .int .w64 (BitVec.ofNat 64 0 - 1#64),
         .int .w64 (BitVec.ofNat 64 nodeLen),
         .int .w64 (BitVec.ofNat 64 (24 * nodeLen))]) :
    (ptsToU16 (curPtr + 0x272#64) .full (BitVec.ofNat 16 nodeLen) ∗ F) ⊢
      (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 2
        [.int .w64 keyPtr, .int .w64 keyBufPtr, .int .w64 (ab 0 + 256#64),
         .int .w64 curPtr, .int .w64 (BitVec.ofNat 64 curH),
         .int .w64 (BitVec.ofNat 64 kLen)] := by
  prog_steps_block
  have hMul24 := bv64_mul24_of_u16 nodeLen hLen11
  have hZext : (BitVec.ofNat 16 nodeLen).zeroExtend 64 = BitVec.ofNat 64 nodeLen := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : nodeLen < 2 ^ 16),
      Nat.mod_eq_of_lt (by omega : nodeLen < 2 ^ 64)]
  have hCur0 : curPtr + 0x168#64 = curPtr + 0x168#64 + BitVec.ofNat 64 (24 * 0) := by
    change curPtr + 0x168#64 = curPtr + 0x168#64 + 0#64
    exact (BitVec.add_zero _).symm
  have hMinus1 : 0xffffffffffffffff#64 = BitVec.ofNat 64 0 - 1#64 := by decide
  rw [hMul24, hZext, hCur0, hMinus1]
  exact hCont

/-- Opaque-framed `blk 8` stepper at height `0` → `blk 20`. -/
theorem blk8_zero_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (keyPtr keyBufPtr curPtr : BitVec 64) (kLen idx nodeLen : Nat) (F : SepProp)
    (hCont : F ⊢
      (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 20
        [.int .w64 keyPtr, .int .w64 keyBufPtr, .int .w64 (ab 0 + 256#64),
         .int .w64 curPtr, .int .w64 (BitVec.ofNat 64 kLen),
         .int .w64 (BitVec.ofNat 64 idx), .int .w64 (BitVec.ofNat 64 nodeLen)]) :
    F ⊢ (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 8
        [.int .w64 keyPtr, .int .w64 keyBufPtr, .int .w64 (ab 0 + 256#64),
         .int .w64 curPtr, .int .w64 (BitVec.ofNat 64 0),
         .int .w64 (BitVec.ofNat 64 kLen),
         .int .w64 (BitVec.ofNat 64 idx), .int .w64 (BitVec.ofNat 64 nodeLen)] := by
  prog_steps_block
  exact hCont

/-- Opaque-framed `blk 8` → `blk 9` → `blk 2` stepper at height `curH' + 1`. -/
theorem blk8_succ_blk9_wp {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (keyPtr keyBufPtr curPtr childPtr : BitVec 64) (curH' kLen idx nodeLen : Nat) (F : SepProp)
    (hHlt : curH' + 1 < 2 ^ 64) (hIdxLe : idx ≤ 11)
    (hCont : (ptsToU64 ((curPtr + 0x278#64) + BitVec.ofNat 64 (8 * idx)) .full childPtr ∗ F) ⊢
      (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 2
        [.int .w64 keyPtr, .int .w64 keyBufPtr, .int .w64 (ab 0 + 256#64),
         .int .w64 childPtr, .int .w64 (BitVec.ofNat 64 curH'),
         .int .w64 (BitVec.ofNat 64 kLen)]) :
    (ptsToU64 ((curPtr + 0x278#64) + BitVec.ofNat 64 (8 * idx)) .full childPtr ∗ F) ⊢
      (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 8
        [.int .w64 keyPtr, .int .w64 keyBufPtr, .int .w64 (ab 0 + 256#64),
         .int .w64 curPtr, .int .w64 (BitVec.ofNat 64 (curH' + 1)),
         .int .w64 (BitVec.ofNat 64 kLen),
         .int .w64 (BitVec.ofNat 64 idx), .int .w64 (BitVec.ofNat 64 nodeLen)] := by
  have hHNe0 : BitVec.ofNat 64 (curH' + 1) ≠ 0#64 := by
    intro heq
    have h1 := congrArg BitVec.toNat heq
    simp [Nat.mod_eq_of_lt hHlt] at h1
  have hHNeF : (BitVec.ofNat 64 (curH' + 1) == 0#64) = false := by simp [hHNe0]
  have hEdgeAddr : (curPtr + (BitVec.ofNat 64 idx <<< 3)) + 0x278#64 =
      (curPtr + 0x278#64) + BitVec.ofNat 64 (8 * idx) := by
    have hsh : BitVec.ofNat 64 idx <<< 3 = BitVec.ofNat 64 (8 * idx) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 8 * idx < 2 ^ 64)]
      omega
    rw [hsh, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (8 * idx)) 0x278#64, ← BitVec.add_assoc]
  prog_steps_block
  rw [hHNeF]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← hEdgeAddr]
  prog_steps_block
  rw [hEdgeAddr]
  have hHSub : BitVec.ofNat 64 (curH' + 1) - 1#64 = BitVec.ofNat 64 curH' := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : curH' + 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : curH' < 2 ^ 64)]
    omega
  rw [hHSub]
  exact hCont

/-! ## 2. Shared `btreeMap24x32InsertPost` Packing Helpers -/

theorem btreeMap24x32InsertPost_of_some {V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (valHeap : List (BitVec 8) → V → SepProp)
    (mapPtr keyPtr valPtr sretPtr rootPtr : BitVec 64)
    (h : Nat) (t t' : BTreeNode (List (BitVec 8)) V)
    (k : List (BitVec 8)) (vOld vNew : V)
    (keyBs newValBs oldValBs : List (BitVec 8)) (b0 b' : B)
    (hmap : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64)
    (hKeyLen : keyBs.length = 24) (hNewValLen : newValBs.length = 32) (hOldValLen : oldValBs.length = 32)
    (hInv' : BTreeInv lexBytesOrder true h t')
    (hToList : t'.toList = insertListSorted lexBytesOrder t.toList k vNew)
    (hLook : lookupList lexBytesOrder t.toList k = some vOld)
    (hSize : t'.size = t.size)
    (hReach : BTreeMap24x32InsertReach allocOps.allocStep strDeallocOps.deallocStep b0 b') :
    (ptsToU64 mapPtr .full rootPtr ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t'.size) ∗
     BTreeNodeOwnKV allocOps.block btreeLayout24x32
       (rustStringKeyHeap strDeallocOps.block) valHeap rootPtr 0#64 none t' ∗
     ptsTo sretPtr .full oldValBs ∗ valHeap oldValBs vOld ∗
     ptsTo keyPtr .full keyBs ∗
     ptsTo valPtr .full newValBs ∗
     allocOps.pool b') ⊢
      btreeMap24x32InsertPost allocOps strDeallocOps valHeap
        mapPtr keyPtr valPtr sretPtr (.root h t) k vNew b0 := by
  unfold btreeMap24x32InsertPost
  refine Entails.trans ?_ (sepExists_intro _ (.root h t'))
  refine Entails.trans ?_ (sepExists_intro _ b')
  refine pure_sepConj_intro_left ?_ ?_
  · refine ⟨hInv', hToList, ?_, hReach⟩
    simp only [BTreeRoot.toList, BTreeRoot.size, hLook, Option.isSome_some, ↓reduceIte]
    exact hSize
  · have hTree :
        (ptsToU64 mapPtr .full rootPtr ∗
         ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
         ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t'.size) ∗
         BTreeNodeOwnKV allocOps.block btreeLayout24x32
           (rustStringKeyHeap strDeallocOps.block) valHeap rootPtr 0#64 none t') ⊢
        RustBTreeAt allocOps.block btreeLayout24x32 lexBytesOrder
          (relocRep 24 (rustStringKeyHeap strDeallocOps.block)) (relocRep 32 valHeap)
          mapPtr (.root h t') := by
      unfold RustBTreeAt
      refine pure_sepConj_intro_left ⟨hmap.1, hmap.2.1, hmap.2.2, hInv'⟩ ?_
      refine Entails.trans ?_ (sepExists_intro _ rootPtr)
      rw [btreeNodeOwnKV_equiv_rustBTreeNodeAt (hL := btreeLayout24x32_valid)]
      sep_perm
    have hOpt :
        (ptsTo sretPtr .full oldValBs ∗ valHeap oldValBs vOld) ⊢
        RustOptionVal32At valHeap sretPtr (lookupList lexBytesOrder (BTreeRoot.root h t).toList k) := by
      simp only [BTreeRoot.toList, hLook, RustOptionVal32At, relocRep]
      refine Entails.trans ?_ (sepExists_intro _ oldValBs)
      exact pure_sepConj_intro_left hOldValLen Entails.rfl
    have hKEx : ptsTo keyPtr .full keyBs ⊢
        (∃ₛ kRaw : List (BitVec 8), ⌜kRaw.length = 24⌝ ∗ ptsTo keyPtr .full kRaw) :=
      Entails.trans (pure_sepConj_intro_left hKeyLen Entails.rfl)
        (sepExists_intro (fun kRaw : List (BitVec 8) => ⌜kRaw.length = 24⌝ ∗ ptsTo keyPtr .full kRaw) keyBs)
    have hVEx : ptsTo valPtr .full newValBs ⊢
        (∃ₛ vRaw : List (BitVec 8), ⌜vRaw.length = 32⌝ ∗ ptsTo valPtr .full vRaw) :=
      Entails.trans (pure_sepConj_intro_left hNewValLen Entails.rfl)
        (sepExists_intro (fun vRaw : List (BitVec 8) => ⌜vRaw.length = 32⌝ ∗ ptsTo valPtr .full vRaw) newValBs)
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t'.size) ∗
       BTreeNodeOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap rootPtr 0#64 none t') ∗
      (ptsTo sretPtr .full oldValBs ∗ valHeap oldValBs vOld) ∗
      ptsTo keyPtr .full keyBs ∗
      ptsTo valPtr .full newValBs ∗
      allocOps.pool b') ?_
    exact sepConj_mono hTree (sepConj_mono hOpt (sepConj_mono hKEx (sepConj_mono hVEx Entails.rfl)))

theorem btreeMap24x32InsertPost_of_none {V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (valHeap : List (BitVec 8) → V → SepProp)
    (mapPtr keyPtr valPtr sretPtr rootPtr' : BitVec 64)
    (h h' : Nat) (t t' : BTreeNode (List (BitVec 8)) V)
    (k : List (BitVec 8)) (vNew : V)
    (keyBs newValBs : List (BitVec 8)) (b0 b' : B)
    (hmap : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64)
    (hKeyLen : keyBs.length = 24) (hNewValLen : newValBs.length = 32)
    (hInv' : BTreeInv lexBytesOrder true h' t')
    (hToList : t'.toList = insertListSorted lexBytesOrder t.toList k vNew)
    (hLook : lookupList lexBytesOrder t.toList k = none)
    (hSize : t'.size = t.size + 1)
    (hReach : BTreeMap24x32InsertReach allocOps.allocStep strDeallocOps.deallocStep b0 b') :
    (ptsToU64 mapPtr .full rootPtr' ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h') ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t'.size) ∗
     BTreeNodeOwnKV allocOps.block btreeLayout24x32
       (rustStringKeyHeap strDeallocOps.block) valHeap rootPtr' 0#64 none t' ∗
     ptsTo sretPtr .full [0xff#8] ∗ ptsToUninit (sretPtr + 1#64) 31 ∗
     ptsTo keyPtr .full keyBs ∗
     ptsTo valPtr .full newValBs ∗
     allocOps.pool b') ⊢
      btreeMap24x32InsertPost allocOps strDeallocOps valHeap
        mapPtr keyPtr valPtr sretPtr (.root h t) k vNew b0 := by
  unfold btreeMap24x32InsertPost
  refine Entails.trans ?_ (sepExists_intro _ (.root h' t'))
  refine Entails.trans ?_ (sepExists_intro _ b')
  refine pure_sepConj_intro_left ?_ ?_
  · refine ⟨hInv', hToList, ?_, hReach⟩
    simp only [BTreeRoot.toList, BTreeRoot.size, hLook, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    exact hSize
  · have hTree :
        (ptsToU64 mapPtr .full rootPtr' ∗
         ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h') ∗
         ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t'.size) ∗
         BTreeNodeOwnKV allocOps.block btreeLayout24x32
           (rustStringKeyHeap strDeallocOps.block) valHeap rootPtr' 0#64 none t') ⊢
        RustBTreeAt allocOps.block btreeLayout24x32 lexBytesOrder
          (relocRep 24 (rustStringKeyHeap strDeallocOps.block)) (relocRep 32 valHeap)
          mapPtr (.root h' t') := by
      unfold RustBTreeAt
      refine pure_sepConj_intro_left ⟨hmap.1, hmap.2.1, hmap.2.2, hInv'⟩ ?_
      refine Entails.trans ?_ (sepExists_intro _ rootPtr')
      rw [btreeNodeOwnKV_equiv_rustBTreeNodeAt (hL := btreeLayout24x32_valid)]
      sep_perm
    have hOpt :
        (ptsTo sretPtr .full [0xff#8] ∗ ptsToUninit (sretPtr + 1#64) 31) ⊢
        RustOptionVal32At valHeap sretPtr (lookupList lexBytesOrder (BTreeRoot.root h t).toList k) := by
      simp only [BTreeRoot.toList, hLook, RustOptionVal32At]
      exact Entails.rfl
    have hKEx : ptsTo keyPtr .full keyBs ⊢
        (∃ₛ kRaw : List (BitVec 8), ⌜kRaw.length = 24⌝ ∗ ptsTo keyPtr .full kRaw) :=
      Entails.trans (pure_sepConj_intro_left hKeyLen Entails.rfl)
        (sepExists_intro (fun kRaw : List (BitVec 8) => ⌜kRaw.length = 24⌝ ∗ ptsTo keyPtr .full kRaw) keyBs)
    have hVEx : ptsTo valPtr .full newValBs ⊢
        (∃ₛ vRaw : List (BitVec 8), ⌜vRaw.length = 32⌝ ∗ ptsTo valPtr .full vRaw) :=
      Entails.trans (pure_sepConj_intro_left hNewValLen Entails.rfl)
        (sepExists_intro (fun vRaw : List (BitVec 8) => ⌜vRaw.length = 32⌝ ∗ ptsTo valPtr .full vRaw) newValBs)
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 mapPtr .full rootPtr' ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h') ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t'.size) ∗
       BTreeNodeOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap rootPtr' 0#64 none t') ∗
      (ptsTo sretPtr .full [0xff#8] ∗ ptsToUninit (sretPtr + 1#64) 31) ∗
      ptsTo keyPtr .full keyBs ∗
      ptsTo valPtr .full newValBs ∗
      allocOps.pool b') ?_
    exact sepConj_mono hTree (sepConj_mono hOpt (sepConj_mono hKEx (sepConj_mono hVEx Entails.rfl)))

/-! ## 3. Pure Helpers for Overwrite Lookup & Internal Descent -/

private theorem mem_toList_of_plug {K V : Type} {z : BTreeZipper K V} {cur : BTreeNode K V} {p : K × V}
    (hLenZ : BTreeZipper.LenWf z) (hp : p ∈ cur.toList) :
    p ∈ (BTreeZipper.plug z cur).toList := by
  have hFL1 : ∀ f ∈ z, f.leftChildren.length = f.leftEntries.length :=
    fun f hf => (BTreeZipper.frame_lengths_of_lenWf hLenZ f hf).1
  rw [BTreeZipper.toList_plug z cur hFL1]
  simp [hp]

private theorem mem_interleaveEntries_of_mem_entries {K V : Type} :
    ∀ (es : List (K × V)) (cs : List (List (K × V))) (p : K × V),
      cs.length = es.length + 1 → p ∈ es → p ∈ interleaveEntries es cs
  | [], _, _, _, hp => by simp at hp
  | e :: es, [], _, hlen, _ => by simp at hlen
  | e :: es, c :: cs, p, hlen, hp => by
    simp only [interleaveEntries, List.mem_append, List.mem_cons] at hp ⊢
    rcases hp with rfl | hrest
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (mem_interleaveEntries_of_mem_entries es cs p (by simp at hlen; omega) hrest))

private theorem isStrictSorted_append_lt {K : Type} (ord : StrictOrder K) :
    ∀ {xs ys : List K}, IsStrictSorted ord (xs ++ ys) → ∀ x ∈ xs, ∀ y ∈ ys, ord.lt x y
  | [], _, _, _, hx, _, _ => by simp at hx
  | a :: rest, ys, hsort, x, hx, y, hy => by
    simp only [List.cons_append, IsStrictSorted] at hsort
    cases hsort with
    | cons hall hrest =>
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hall y (List.mem_append_right _ hy)
      · exact isStrictSorted_append_lt ord hrest x hx' y hy

private theorem isStrictSorted_append_left_kv {K : Type} {ord : StrictOrder K} :
    ∀ {xs ys : List K}, IsStrictSorted ord (xs ++ ys) → IsStrictSorted ord xs
  | [], _, _ => .nil
  | _ :: _, _, .cons hall hrest =>
    .cons (fun y hy => hall y (List.mem_append_left _ hy)) (isStrictSorted_append_left_kv hrest)

private theorem isStrictSorted_append_right_kv {K : Type} {ord : StrictOrder K} :
    ∀ {xs ys : List K}, IsStrictSorted ord (xs ++ ys) → IsStrictSorted ord ys
  | [], _, h => h
  | _ :: _, _, .cons _ hrest => isStrictSorted_append_right_kv hrest

private theorem interleaveEntries_snoc_nil {K V : Type} :
    ∀ (ls : List (K × V)) (lcs : List (List (K × V))) (e : K × V) (c : List (K × V)),
      lcs.length = ls.length →
      interleaveEntries (ls ++ [e]) ((lcs ++ [c]) ++ [[]]) =
        interleaveEntries ls (lcs ++ [[]]) ++ c ++ [e]
  | [], [], e, c, _ => by simp [interleaveEntries]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: xs, b :: bs, e, c, h => by
    simp only [List.cons_append, interleaveEntries]
    rw [interleaveEntries_snoc_nil xs bs e c (by simp at h; omega)]
    simp [List.append_assoc]

private theorem descent_internal_unplug_wf_kv {K V : Type} {ord : StrictOrder K}
    {z : BTreeZipper K V} {es : List (K × V)} {cs : List (BTreeNode K V)}
    {remH idx : Nat} {key : K}
    (hLenZ : BTreeZipper.LenWf z) (hHeightZ : BTreeZipper.HeightWf (remH + 1) z)
    (hCurLen : if z.isEmpty then BTreeLenWf true (.internal es cs) else BTreeLenWf false (.internal es cs))
    (hCurH : BTreeHeightWf (remH + 1) (.internal es cs))
    (hSort : BTreeSorted ord (BTreeZipper.plug z (.internal es cs)))
    (hLeftLt : ∀ p ∈ BTreeZipper.leftToList z, ord.lt p.1 key)
    (hRightGt : ∀ p ∈ BTreeZipper.rightToList z, ord.lt key p.1)
    (hidx : idx ≤ es.length)
    (hPreLt : ∀ p ∈ es.take idx, ord.lt p.1 key)
    (hPostGt : ∀ (hlt : idx < es.length), ord.lt key (es[idx]'hlt).1) :
    let hcsLen : cs.length = es.length + 1 := by
      cases hz : z.isEmpty <;> simp [hz, btreeLenWf_internal_iff] at hCurLen <;> exact hCurLen.2.2.1
    let fPure : BTreeZipFrame K V :=
      ⟨es.take idx, es.drop idx, cs.take idx, cs.drop (idx + 1)⟩
    let hIdxCs : idx < cs.length := by omega
    BTreeZipper.LenWf (fPure :: z) ∧
    BTreeZipper.HeightWf remH (fPure :: z) ∧
    BTreeLenWf false (cs[idx]'hIdxCs) ∧
    BTreeHeightWf remH (cs[idx]'hIdxCs) ∧
    fPure.plug (cs[idx]'hIdxCs) = .internal es cs ∧
    (∀ p ∈ BTreeZipper.leftToList (fPure :: z), ord.lt p.1 key) ∧
    (∀ p ∈ BTreeZipper.rightToList (fPure :: z), ord.lt key p.1) := by
  have hcsLen : cs.length = es.length + 1 := by
    cases hz : z.isEmpty <;> simp [hz, btreeLenWf_internal_iff] at hCurLen <;> exact hCurLen.2.2.1
  have hIdxCs : idx < cs.length := by omega
  let fPure : BTreeZipFrame K V := ⟨es.take idx, es.drop idx, cs.take idx, cs.drop (idx + 1)⟩
  have hUnpEq : BTreeZipFrame.unplugChild es cs idx = some (fPure, cs[idx]'hIdxCs) := by
    unfold BTreeZipFrame.unplugChild
    rw [List.getElem?_eq_getElem hIdxCs]
  have ⟨hfLen, hcLen⟩ := BTreeZipFrame.unplugChild_lenWf (isRoot := z.isEmpty)
    (by cases hz : z.isEmpty <;> simp [hz] at hCurLen <;> exact hCurLen) hUnpEq
  have ⟨hfH, hcH⟩ := BTreeZipFrame.unplugChild_heightWf hCurH hUnpEq
  have hfPlug := BTreeZipFrame.unplugChild_plug hUnpEq
  have hLenZ' : BTreeZipper.LenWf (fPure :: z) := by
    cases z with
    | nil => exact hfLen
    | cons _ _ => exact ⟨hfLen, hLenZ⟩
  have hHeightZ' : BTreeZipper.HeightWf remH (fPure :: z) := ⟨hfH, hHeightZ⟩
  have hFL1 : ∀ f ∈ z, f.leftChildren.length = f.leftEntries.length :=
    fun f hf => (BTreeZipper.frame_lengths_of_lenWf hLenZ f hf).1
  have hPlugList : (BTreeZipper.plug (fPure :: z) (cs[idx]'hIdxCs)).toList =
      BTreeZipper.leftToList z ++ fPure.leftToList ++ (cs[idx]'hIdxCs).toList ++
        fPure.rightToList ++ BTreeZipper.rightToList z := by
    have h1 := BTreeZipper.toList_plug (fPure :: z) (cs[idx]'hIdxCs) (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hf'
      · simp [fPure, List.length_take]; omega
      · exact hFL1 f hf')
    simp only [BTreeZipper.leftToList, BTreeZipper.rightToList, List.append_assoc] at h1 ⊢
    exact h1
  have hPlugEq : BTreeZipper.plug (fPure :: z) (cs[idx]'hIdxCs) = BTreeZipper.plug z (.internal es cs) :=
    BTreeZipper.unplug_plug z hUnpEq
  have hSortList : IsStrictSorted ord
      ((BTreeZipper.leftToList z ++ fPure.leftToList ++ (cs[idx]'hIdxCs).toList ++
        fPure.rightToList ++ BTreeZipper.rightToList z).map Prod.fst) := by
    unfold BTreeSorted at hSort
    rw [← hPlugEq, hPlugList] at hSort
    exact hSort
  have hLeftLt' : ∀ p ∈ BTreeZipper.leftToList (fPure :: z), ord.lt p.1 key := by
    intro p hp
    simp only [BTreeZipper.leftToList, List.mem_append] at hp
    rcases hp with hpZ | hpF
    · exact hLeftLt p hpZ
    · cases idx with
      | zero => simp [fPure, BTreeZipFrame.leftToList, interleaveEntries] at hpF
      | succ idx' =>
        have hIdxLt : idx' < es.length := by omega
        have hTakeSucc : es.take (idx' + 1) = es.take idx' ++ [es[idx']'hIdxLt] :=
          List.take_succ_eq_append_getElem hIdxLt
        have hCsTakeSucc : cs.take (idx' + 1) = cs.take idx' ++ [cs[idx']'(by omega)] :=
          List.take_succ_eq_append_getElem (by omega)
        have hLeftEq : fPure.leftToList =
            (interleaveEntries (es.take idx') ((cs.take idx').map BTreeNode.toList ++ [[]]) ++
              (cs[idx']'(by omega)).toList) ++ [es[idx']'hIdxLt] := by
          dsimp only [fPure, BTreeZipFrame.leftToList]
          rw [hTakeSucc, hCsTakeSucc, List.map_append, List.map_singleton]
          exact interleaveEntries_snoc_nil (es.take idx') ((cs.take idx').map BTreeNode.toList)
            (es[idx']'hIdxLt) (cs[idx']'(by omega)).toList (by simp [List.length_take]; omega)
        have hLastLt : ord.lt (es[idx']'hIdxLt).1 key := by
          have hmem : es[idx']'hIdxLt ∈ es.take (idx' + 1) := by
            rw [hTakeSucc]; exact List.mem_append_right _ (List.mem_singleton_self _)
          exact hPreLt _ hmem
        rw [hLeftEq, List.mem_append, List.mem_singleton] at hpF
        rcases hpF with hpBefore | rfl
        · have hMidSort : IsStrictSorted ord (fPure.leftToList.map Prod.fst) := by
            have hR := isStrictSorted_append_right_kv
              (show IsStrictSorted ord ((BTreeZipper.leftToList z).map Prod.fst ++
                (fPure.leftToList.map Prod.fst ++
                  ((cs[idx' + 1]'hIdxCs).toList.map Prod.fst ++
                    (fPure.rightToList.map Prod.fst ++ (BTreeZipper.rightToList z).map Prod.fst)))) by
                simpa [List.map_append, List.append_assoc] using hSortList)
            exact isStrictSorted_append_left_kv hR
          rw [hLeftEq, List.map_append, List.map_singleton] at hMidSort
          have hLtLast : ord.lt p.1 (es[idx']'hIdxLt).1 :=
            isStrictSorted_append_lt ord hMidSort p.1 (List.mem_map.mpr ⟨p, hpBefore, rfl⟩)
              (es[idx']'hIdxLt).1 (by simp)
          exact ord.lt_trans hLtLast hLastLt
        · exact hLastLt
  have hRightGt' : ∀ p ∈ BTreeZipper.rightToList (fPure :: z), ord.lt key p.1 := by
    intro p hp
    simp only [BTreeZipper.rightToList, List.mem_append] at hp
    rcases hp with hpF | hpZ
    · by_cases hlt : idx < es.length
      · have hDropCons : es.drop idx = (es[idx]'hlt) :: es.drop (idx + 1) :=
          List.drop_eq_getElem_cons hlt
        have hRightEq : fPure.rightToList =
            (es[idx]'hlt) :: interleaveEntries (es.drop (idx + 1)) ((cs.drop (idx + 1)).map BTreeNode.toList) := by
          dsimp only [fPure, BTreeZipFrame.rightToList]
          rw [hDropCons]
          simp [interleaveEntries]
        have hFirstGt : ord.lt key (es[idx]'hlt).1 := hPostGt hlt
        have hRSort : IsStrictSorted ord (fPure.rightToList.map Prod.fst) := by
          have hR := isStrictSorted_append_right_kv
            (show IsStrictSorted ord (((BTreeZipper.leftToList z).map Prod.fst ++
                fPure.leftToList.map Prod.fst ++ (cs[idx]'hIdxCs).toList.map Prod.fst) ++
                (fPure.rightToList.map Prod.fst ++ (BTreeZipper.rightToList z).map Prod.fst)) by
              simpa [List.map_append, List.append_assoc] using hSortList)
          exact isStrictSorted_append_left_kv hR
        rw [hRightEq, List.mem_cons] at hpF
        rcases hpF with rfl | hpAfter
        · exact hFirstGt
        · rw [hRightEq, List.map_cons] at hRSort
          cases hRSort with
          | cons hall _ =>
            exact ord.lt_trans hFirstGt (hall p.1 (List.mem_map.mpr ⟨p, hpAfter, rfl⟩))
      · have hDropNil : es.drop idx = [] := List.drop_eq_nil_of_le (by omega)
        have hCsNil : cs.drop (idx + 1) = [] := List.drop_eq_nil_of_le (by omega)
        dsimp only [fPure, BTreeZipFrame.rightToList] at hpF
        rw [hDropNil, hCsNil] at hpF
        simp [interleaveEntries] at hpF
    · exact hRightGt p hpZ
  exact ⟨hLenZ', hHeightZ', hcLen, hcH, hfPlug, hLeftLt', hRightGt'⟩

private theorem ins24_allLen_set {s : Nat} {xs : List (List (BitVec 8))} {i : Nat} {v : List (BitVec 8)}
    (hxs : AllLen s xs) (hv : v.length = s) : AllLen s (xs.set i v) := by
  intro x hx
  rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
  by_cases hje : j = i
  · subst hje; simp [List.getElem_set_self, hv]
  · rw [List.getElem_set_ne (Ne.symm hje)]
    have hj' : j < xs.length := by simpa using hj
    exact hxs (xs[j]'hj') (List.getElem_mem hj')

/-- Unfold `BTreeNodeBodyKV` at `btreeLayout24x32` for a leaf without touching surrounding predicates. -/
theorem btreeNodeBodyKV_leaf_24x32 {V : Type}
    (block : BitVec 64 → Nat → SepProp)
    (keyHeap : List (BitVec 8) → List (BitVec 8) → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (nodePtr : BitVec 64) (es : List (List (BitVec 8) × V)) :
    BTreeNodeBodyKV block btreeLayout24x32 keyHeap valHeap nodePtr (.leaf es) =
      ∃ₛ (valsBs keysBs : List (List (BitVec 8))),
        ⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % 8 = 0 ∧ nodePtr.toNat + 632 ≤ 2 ^ 64 ∧
          es.length ≤ BTREE_CAPACITY ∧ keysBs.length = es.length ∧ AllLen 24 keysBs ∧
          valsBs.length = es.length ∧ AllLen 32 valsBs⌝ ∗
        block nodePtr 632 ∗
        ptsTo (nodePtr + 0x168#64) .full keysBs.flatten ∗
        ptsToUninit (nodePtr + BitVec.ofNat 64 (360 + 24 * es.length)) (24 * (BTREE_CAPACITY - es.length)) ∗
        ptsTo nodePtr .full valsBs.flatten ∗
        ptsToUninit (nodePtr + BitVec.ofNat 64 (0 + 32 * es.length)) (32 * (BTREE_CAPACITY - es.length)) ∗
        ptsToU16 (nodePtr + 0x272#64) .full (BitVec.ofNat 16 es.length) ∗
        ptsToUninit (nodePtr + 0x274#64) 4 ∗
        HeapElemsOwn keyHeap keysBs (es.map Prod.fst) ∗
        HeapElemsOwn valHeap valsBs (es.map Prod.snd) := by
  rw [btreeNodeBodyKV_leaf_raw]
  simp only [btreeLayout24x32_lenPtr, btreeLayout24x32_leafPadOwn]
  simp only [btreeLayout24x32, BitVec.add_zero]

/-- Unfold `BTreeNodeBodyKV` at `btreeLayout24x32` for an internal node without touching surrounding predicates. -/
theorem btreeNodeBodyKV_internal_24x32 {V : Type}
    (block : BitVec 64 → Nat → SepProp)
    (keyHeap : List (BitVec 8) → List (BitVec 8) → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (nodePtr : BitVec 64) (es : List (List (BitVec 8) × V)) (cs : List (BTreeNode (List (BitVec 8)) V)) :
    BTreeNodeBodyKV block btreeLayout24x32 keyHeap valHeap nodePtr (.internal es cs) =
      ∃ₛ (valsBs keysBs : List (List (BitVec 8))) (edgePtrs : List (BitVec 64)),
        ⌜edgePtrs.length = cs.length ∧ cs.length = es.length + 1⌝ ∗
        ⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % 8 = 0 ∧ nodePtr.toNat + 632 ≤ 2 ^ 64 ∧
          es.length ≤ BTREE_CAPACITY ∧ keysBs.length = es.length ∧ AllLen 24 keysBs ∧
          valsBs.length = es.length ∧ AllLen 32 valsBs⌝ ∗
        ⌜nodePtr.toNat + 728 ≤ 2 ^ 64 ∧ edgePtrs.length ≤ BTREE_MAX_EDGES⌝ ∗
        block nodePtr 728 ∗
        ptsTo (nodePtr + 0x168#64) .full keysBs.flatten ∗
        ptsToUninit (nodePtr + BitVec.ofNat 64 (360 + 24 * es.length)) (24 * (BTREE_CAPACITY - es.length)) ∗
        ptsTo nodePtr .full valsBs.flatten ∗
        ptsToUninit (nodePtr + BitVec.ofNat 64 (0 + 32 * es.length)) (32 * (BTREE_CAPACITY - es.length)) ∗
        ptsToU16 (nodePtr + 0x272#64) .full (BitVec.ofNat 16 es.length) ∗
        ptsToUninit (nodePtr + 0x274#64) 4 ∗
        ptsTo (nodePtr + 0x278#64) .full (edgePtrs.map AsmCore.leBytes64).flatten ∗
        ptsToUninit (nodePtr + BitVec.ofNat 64 (632 + 8 * edgePtrs.length)) (8 * (BTREE_MAX_EDGES - edgePtrs.length)) ∗
        HeapElemsOwn keyHeap keysBs (es.map Prod.fst) ∗
        HeapElemsOwn valHeap valsBs (es.map Prod.snd) ∗
        BTreeChildrenOwnKV block btreeLayout24x32 keyHeap valHeap nodePtr 0 edgePtrs cs := by
  rw [btreeNodeBodyKV_internal_raw]
  simp only [btreeLayout24x32_lenPtr, btreeLayout24x32_leafPadOwn, btreeLayout24x32_internalPadOwn]
  congr 1; funext valsBs; congr 1; funext keysBs; congr 1; funext edgePtrs
  have h0 : nodePtr + BitVec.ofNat 64 btreeLayout24x32.valsOff = nodePtr := BitVec.add_zero nodePtr
  rw [h0]
  change _ = _
  apply Entails.antisymm <;> sep_perm

/-! ## 4. Leaf-Level Descent Case (`curH = 0`) -/

theorem descent_leaf_case_wp {V B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (valHeap : List (BitVec 8) → V → SepProp)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr keyPtr keyBufPtr valPtr sretPtr rootPtr curPtr curP : BitVec 64)
    (curI : Option Nat) (h : Nat)
    (t : BTreeNode (List (BitVec 8)) V)
    (es : List (List (BitVec 8) × V))
    (z : List (BTreeZipPtrFrame (List (BitVec 8)) V))
    (k : List (BitVec 8)) (vNew : V)
    (keyBs newValBs : List (BitVec 8)) (b0 : B)
    (hPoolEq : strDeallocOps.pool = allocOps.pool)
    (hAb : (ab 0).toNat + 256 ≤ 2 ^ 64)
    (hmap : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64)
    (hKeyLen : keyBs.length = 24) (hNewValLen : newValBs.length = 32)
    (hKeyBufPtr : AsmCore.word64OfBytesLE keyBs 8 = keyBufPtr)
    (hInv : BTreeInv lexBytesOrder true h t)
    (hLenZ : BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure))
    (hHeightZ : BTreeZipper.HeightWf 0 (z.map BTreeZipPtrFrame.toPure))
    (hCurLen : if z.isEmpty then BTreeLenWf true (.leaf es) else BTreeLenWf false (.leaf es))
    (hPlug : BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf es) = t)
    (hZLen : z.length = h)
    (hpost : (|==> (midAllocaRes arm64V4Arch.logic btreeMap24x32Insert_l2.allocas ab ∗
      btreeMap24x32InsertPost allocOps strDeallocOps valHeap
        mapPtr keyPtr valPtr sretPtr (.root h t) k vNew b0)) ⊢ post [])
    (hLeaf : ∀ (idx : Nat),
      idx ≤ es.length →
      (∀ p ∈ es.take idx, lexBytesOrder.lt p.1 k) →
      (∀ (hlt : idx < es.length), lexBytesOrder.lt k (es[idx]'hlt).1) →
      (ins24Frame (ab 0) none none none (some mapPtr) (some valPtr) (some sretPtr)
         none none none none none none none none none none none none ∗
       ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
       BTreeZipSegOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap curPtr curP curI rootPtr 0#64 none z ∗
       BTreeNodeOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap curPtr curP curI (.leaf es) ∗
       ptsTo keyPtr .full keyBs ∗ rustStringKeyHeap strDeallocOps.block keyBs k ∗
       ptsTo valPtr .full newValBs ∗ valHeap newValBs vNew ∗
       ptsToUninit sretPtr 32 ∗ allocOps.pool b0) ⊢
        (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 20
          [.int .w64 keyPtr, .int .w64 keyBufPtr, .int .w64 (ab 0 + 256#64),
           .int .w64 curPtr, .int .w64 (BitVec.ofNat 64 k.length),
           .int .w64 (BitVec.ofNat 64 idx), .int .w64 (BitVec.ofNat 64 es.length)]) :
    (ins24Frame (ab 0) none none none (some mapPtr) (some valPtr) (some sretPtr)
       none none none none none none none none none none none none ∗
     ptsToU64 mapPtr .full rootPtr ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
     BTreeZipSegOwnKV allocOps.block btreeLayout24x32
       (rustStringKeyHeap strDeallocOps.block) valHeap curPtr curP curI rootPtr 0#64 none z ∗
     BTreeNodeOwnKV allocOps.block btreeLayout24x32
       (rustStringKeyHeap strDeallocOps.block) valHeap curPtr curP curI (.leaf es) ∗
     ptsTo keyPtr .full keyBs ∗ rustStringKeyHeap strDeallocOps.block keyBs k ∗
     ptsTo valPtr .full newValBs ∗ valHeap newValBs vNew ∗
     ptsToUninit sretPtr 32 ∗ allocOps.pool b0) ⊢
      (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 2
        [.int .w64 keyPtr, .int .w64 keyBufPtr, .int .w64 (ab 0 + 256#64),
         .int .w64 curPtr, .int .w64 (BitVec.ofNat 64 0),
         .int .w64 (BitVec.ofNat 64 k.length)] := by
  have hEsCap : es.length ≤ BTREE_CAPACITY := by
    cases hz : z.isEmpty
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hCurLen
      exact (btreeLenWf_leaf_iff false es).mp hCurLen |>.2
    · simp only [hz, ↓reduceIte] at hCurLen
      exact (btreeLenWf_leaf_iff true es).mp hCurLen |>.2
  rw [btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_leaf_24x32]
  refine Entails.trans (by sep_perm : _ ⊢
    (∃ₛ (valsBs keysBs : List (List (BitVec 8))),
      ⌜curPtr ≠ 0#64 ∧ curPtr.toNat % 8 = 0 ∧ curPtr.toNat + 632 ≤ 2 ^ 64 ∧
        es.length ≤ BTREE_CAPACITY ∧ keysBs.length = es.length ∧ AllLen 24 keysBs ∧
        valsBs.length = es.length ∧ AllLen 32 valsBs⌝ ∗
      allocOps.block curPtr 632 ∗
      ptsTo (curPtr + 0x168#64) .full keysBs.flatten ∗
      ptsToUninit (curPtr + BitVec.ofNat 64 (360 + 24 * es.length)) (24 * (BTREE_CAPACITY - es.length)) ∗
      ptsTo curPtr .full valsBs.flatten ∗
      ptsToUninit (curPtr + BitVec.ofNat 64 (0 + 32 * es.length)) (32 * (BTREE_CAPACITY - es.length)) ∗
      ptsToU16 (curPtr + 0x272#64) .full (BitVec.ofNat 16 es.length) ∗
      ptsToUninit (curPtr + 0x274#64) 4 ∗
      HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) keysBs (es.map Prod.fst) ∗
      HeapElemsOwn valHeap valsBs (es.map Prod.snd)) ∗
    (ins24Frame (ab 0) none none none (some mapPtr) (some valPtr) (some sretPtr)
       none none none none none none none none none none none none ∗
     ptsToU64 mapPtr .full rootPtr ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
     BTreeZipSegOwnKV allocOps.block btreeLayout24x32
       (rustStringKeyHeap strDeallocOps.block) valHeap curPtr curP curI rootPtr 0#64 none z ∗
     BTreeParentHdrAt btreeLayout24x32 curPtr curP curI ∗
     ptsTo keyPtr .full keyBs ∗ rustStringKeyHeap strDeallocOps.block keyBs k ∗
     ptsTo valPtr .full newValBs ∗ valHeap newValBs vNew ∗
     ptsToUninit sretPtr 32 ∗ allocOps.pool b0)) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun valsBs => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun keysBs => ?_
  refine Entails.trans (by sep_perm) ?_
  refine pure_sepConj_elim_left fun hwf => ?_
  rcases hwf with ⟨hcNe, hcMod, hcVa, hcCap, hKeysLen, hKeysAll, hValsLen, hValsAll⟩
  let Frest : SepProp :=
    allocOps.block curPtr 632 ∗
    ptsToUninit (curPtr + BitVec.ofNat 64 (360 + 24 * es.length)) (24 * (BTREE_CAPACITY - es.length)) ∗
    ptsTo curPtr .full valsBs.flatten ∗
    ptsToUninit (curPtr + BitVec.ofNat 64 (0 + 32 * es.length)) (32 * (BTREE_CAPACITY - es.length)) ∗
    ptsToUninit (curPtr + 0x274#64) 4 ∗
    HeapElemsOwn valHeap valsBs (es.map Prod.snd) ∗
    ins24Frame (ab 0) none none none (some mapPtr) (some valPtr) (some sretPtr)
      none none none none none none none none none none none none ∗
    ptsToU64 mapPtr .full rootPtr ∗
    ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
    ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
    BTreeZipSegOwnKV allocOps.block btreeLayout24x32
      (rustStringKeyHeap strDeallocOps.block) valHeap curPtr curP curI rootPtr 0#64 none z ∗
    BTreeParentHdrAt btreeLayout24x32 curPtr curP curI ∗
    ptsTo keyPtr .full keyBs ∗
    ptsTo valPtr .full newValBs ∗ valHeap newValBs vNew ∗
    ptsToUninit sretPtr 32 ∗ allocOps.pool b0
  refine Entails.trans (by dsimp only [Frest]; sep_perm : _ ⊢
    ptsToU16 (curPtr + 0x272#64) .full (BitVec.ofNat 16 es.length) ∗
    (ptsTo (curPtr + 0x168#64) .full keysBs.flatten ∗
     HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) keysBs (es.map Prod.fst) ∗
     rustStringKeyHeap strDeallocOps.block keyBs k ∗ Frest)) ?_
  refine blk2_step_wp allocOps strDeallocOps memcmpOps cfg ab post
    keyPtr keyBufPtr curPtr 0 k.length es.length _ hEsCap ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo (curPtr + 0x168#64) .full keysBs.flatten ∗
    HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) keysBs (es.map Prod.fst) ∗
    rustStringKeyHeap strDeallocOps.block keyBs k ∗
    (ptsToU16 (curPtr + 0x272#64) .full (BitVec.ofNat 16 es.length) ∗ Frest)) ?_
  refine node_search_wp allocOps strDeallocOps memcmpOps cfg ab post
    keyPtr keyBufPtr curPtr 0 k keyBs es keysBs _
    hEsCap hKeysLen hKeysAll hKeyBufPtr ?_ ?_ es.length 0 (by omega) (Nat.zero_le _) (by simp)
  · -- Key found at leaf index `idx`: overwrite `valsBs[idx]` via `overwrite_wp`
    intro idx hidx hkEq
    let vOld : V := (es[idx]'hidx).2
    let oldValBs := valsBs[idx]'(by omega)
    have hOldValLen : oldValBs.length = 32 := hValsAll oldValBs (List.getElem_mem (by omega))
    have hGetSome : es[idx]? = some (k, vOld) := by
      rw [List.getElem?_eq_getElem hidx]
      congr 1; exact Prod.ext hkEq rfl
    have hZOver := zipper_leaf_overwrite lexBytesOrder (z := z.map BTreeZipPtrFrame.toPure)
      (es := es) (idx := idx) (k := k) (vOld := vOld) vNew hLenZ hHeightZ
      (by simpa [List.isEmpty_map] using hCurLen) (by rw [hPlug]; exact hInv.2.2) hGetSome
    dsimp only at hZOver
    rw [hPlug, List.length_map, hZLen] at hZOver
    have hLook : lookupList lexBytesOrder t.toList k = some vOld := by
      have hMem : (k, vOld) ∈ t.toList := by
        rw [← hPlug]
        refine mem_toList_of_plug hLenZ ?_
        rw [BTreeNode.toList_leaf]
        exact List.mem_of_getElem? hGetSome
      exact lookupList_mem_of_sorted lexBytesOrder hInv.2.2 hMem
    -- Unpack `rustStringKeyHeap` for duplicate key, split `valsBs` & `HeapElemsOwn valHeap` at `idx`
    dsimp only [Frest]
    unfold rustStringKeyHeap
    rw [ptsTo_24_split_u64_u64_u64 hKeyLen]
    have hValsSplit := ptsTo_allLen_split_slot (base := curPtr)
      hValsAll (i := idx) (by omega) (by rw [hValsLen]; simp [BTREE_CAPACITY, BTREE_B] at hEsCap; omega)
    have hVHeapSplit := HeapElemsOwn_split_slot (elemHeap := valHeap)
      (bss := valsBs) (xs := es.map Prod.snd) (by rw [List.length_map, hValsLen])
      (i := idx) (by rw [List.length_map]; exact hidx)
    have hVMapGet : (es.map Prod.snd)[idx]'(by rw [List.length_map]; exact hidx) = vOld := by
      simp [vOld]
    rw [hVMapGet] at hVHeapSplit
    rw [hValsSplit, hVHeapSplit]
    refine Entails.trans (by sep_perm : _ ⊢
      (∃ₛ (kCap kPtr kLen : BitVec 64),
        ⌜keyBs = AsmCore.leBytes64 kCap ++ AsmCore.leBytes64 kPtr ++ AsmCore.leBytes64 kLen ∧
          kLen.toNat = k.length ∧ kLen.toNat ≤ kCap.toNat ∧ kCap.toNat < 2 ^ 63 ∧
          (kCap.toNat > 0 → kPtr ≠ 0#64 ∧ kPtr.toNat + kCap.toNat ≤ 2 ^ 64)⌝ ∗
        (if kCap = 0#64 then emp
         else ptsTo kPtr .full k ∗ ptsToUninit (kPtr + kLen) (kCap.toNat - kLen.toNat) ∗
              strDeallocOps.block kPtr kCap.toNat)) ∗
      (ins24Frame (ab 0) none none none (some mapPtr) (some valPtr) (some sretPtr)
         none none none none none none none none none none none none ∗
       ptsToU64 keyPtr .full (AsmCore.word64OfBytesLE keyBs 0) ∗
       ptsToU64 (keyPtr + 8#64) .full (AsmCore.word64OfBytesLE keyBs 8) ∗
       ptsToU64 (keyPtr + 16#64) .full (AsmCore.word64OfBytesLE keyBs 16) ∗
       ptsTo valPtr .full newValBs ∗
       ptsTo (curPtr + BitVec.ofNat 64 (32 * idx)) .full oldValBs ∗
       ptsToUninit sretPtr 32 ∗ valHeap oldValBs vOld ∗ valHeap newValBs vNew ∗
       allocOps.pool b0 ∗
       ptsTo curPtr .full (valsBs.take idx).flatten ∗
       ptsTo (curPtr + BitVec.ofNat 64 (32 * (idx + 1))) .full (valsBs.drop (idx + 1)).flatten ∗
       HeapElemsOwn valHeap (valsBs.take idx) ((es.map Prod.snd).take idx) ∗
       HeapElemsOwn valHeap (valsBs.drop (idx + 1)) ((es.map Prod.snd).drop (idx + 1)) ∗
       ptsTo (curPtr + 0x168#64) .full keysBs.flatten ∗
       HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) keysBs (es.map Prod.fst) ∗
       ptsToU16 (curPtr + 0x272#64) .full (BitVec.ofNat 16 es.length) ∗
       allocOps.block curPtr 632 ∗
       ptsToUninit (curPtr + BitVec.ofNat 64 (360 + 24 * es.length)) (24 * (BTREE_CAPACITY - es.length)) ∗
       ptsToUninit (curPtr + BitVec.ofNat 64 (0 + 32 * es.length)) (32 * (BTREE_CAPACITY - es.length)) ∗
       ptsToUninit (curPtr + 0x274#64) 4 ∗
       ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
       BTreeZipSegOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap curPtr curP curI rootPtr 0#64 none z ∗
       BTreeParentHdrAt btreeLayout24x32 curPtr curP curI)) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun kCap => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun kPtr => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun kLen => ?_
    refine Entails.trans (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hkBsEq, hkLenNat, hkLe, hkCapLt, hkPos⟩ => ?_
    have hkCapW : AsmCore.word64OfBytesLE keyBs 0 = kCap := by
      rw [hkBsEq, List.append_assoc]
      exact AtomSep.word64OfBytesLE_append_leBytes64_zero ..
    have hkPtrW : kPtr = keyBufPtr := by
      have hw : AsmCore.word64OfBytesLE keyBs 8 = kPtr := by
        rw [hkBsEq, List.append_assoc]
        simp [AtomSep.word64OfBytesLE_append_leBytes64_eight,
          AtomSep.word64OfBytesLE_append_leBytes64_zero]
      rw [← hw, hKeyBufPtr]
    subst kPtr
    rw [hkCapW]
    unfold ins24Frame ins24FrameHdr
    have hSlot192 : ins24Slot48 (ab 0 + 192#64) none none none =
        (ins24Slot16 (ab 0 + 192#64) none ∗
         ins24Slot16 ((ab 0 + 192#64) + 16#64) none ∗
         ins24Slot16 ((ab 0 + 192#64) + 32#64) none) := rfl
    have h192_16 : (ab 0 + 192#64) + 16#64 = ab 0 + 208#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [hSlot192, h192_16]
    have hS24 : ins24Slot8 (ab 0 + 24#64) (some mapPtr) = ptsToU64 (ab 0 + 24#64) .full mapPtr := rfl
    have hS32 : ins24Slot8 (ab 0 + 32#64) (some valPtr) = ptsToU64 (ab 0 + 32#64) .full valPtr := rfl
    have hS40 : ins24Slot8 (ab 0 + 40#64) (some sretPtr) = ptsToU64 (ab 0 + 40#64) .full sretPtr := rfl
    rw [hS24, hS32, hS40]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToU64 (ab 0 + 32#64) .full valPtr ∗
      ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
      ins24Slot16 (ab 0 + 192#64) none ∗
      ins24Slot16 (ab 0 + 208#64) none ∗
      ptsToU64 keyPtr .full kCap ∗
      (if kCap = 0#64 then emp
       else ptsTo keyBufPtr .full k ∗ ptsToUninit (keyBufPtr + kLen) (kCap.toNat - kLen.toNat) ∗
            strDeallocOps.block keyBufPtr kCap.toNat) ∗
      ptsTo valPtr .full newValBs ∗
      ptsTo (curPtr + BitVec.ofNat 64 (32 * idx)) .full oldValBs ∗
      ptsToUninit sretPtr 32 ∗
      valHeap oldValBs vOld ∗ valHeap newValBs vNew ∗ allocOps.pool b0 ∗
      (ins24Slot8 (ab 0) none ∗ ins24Slot8 (ab 0 + 8#64) none ∗ ins24Slot8 (ab 0 + 16#64) none ∗
       ptsToU64 (ab 0 + 24#64) .full mapPtr ∗
       ins24Slot48 (ab 0 + 48#64) none none none ∗
       ins24Slot48 (ab 0 + 96#64) none none none ∗
       ins24Slot48 (ab 0 + 144#64) none none none ∗
       ins24Slot16 ((ab 0 + 192#64) + 32#64) none ∗
       ptsToUninit (ab 0 + 240#64) 16 ∗
       ptsToU64 (keyPtr + 8#64) .full (AsmCore.word64OfBytesLE keyBs 8) ∗
       ptsToU64 (keyPtr + 16#64) .full (AsmCore.word64OfBytesLE keyBs 16) ∗
       ptsTo curPtr .full (valsBs.take idx).flatten ∗
       ptsTo (curPtr + BitVec.ofNat 64 (32 * (idx + 1))) .full (valsBs.drop (idx + 1)).flatten ∗
       HeapElemsOwn valHeap (valsBs.take idx) ((es.map Prod.snd).take idx) ∗
       HeapElemsOwn valHeap (valsBs.drop (idx + 1)) ((es.map Prod.snd).drop (idx + 1)) ∗
       ptsTo (curPtr + 0x168#64) .full keysBs.flatten ∗
       HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) keysBs (es.map Prod.fst) ∗
       ptsToU16 (curPtr + 0x272#64) .full (BitVec.ofNat 16 es.length) ∗
       allocOps.block curPtr 632 ∗
       ptsToUninit (curPtr + BitVec.ofNat 64 (360 + 24 * es.length)) (24 * (BTREE_CAPACITY - es.length)) ∗
       ptsToUninit (curPtr + BitVec.ofNat 64 (0 + 32 * es.length)) (32 * (BTREE_CAPACITY - es.length)) ∗
       ptsToUninit (curPtr + 0x274#64) 4 ∗
       ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
       BTreeZipSegOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap curPtr curP curI rootPtr 0#64 none z ∗
       BTreeParentHdrAt btreeLayout24x32 curPtr curP curI)) ?_
    refine overwrite_wp allocOps strDeallocOps memcmpOps valHeap cfg ab post
      keyPtr keyBufPtr valPtr sretPtr curPtr idx k vOld vNew kCap kLen oldValBs newValBs b0
      hPoolEq hkLenNat hkLe hkCapLt hkPos hOldValLen hNewValLen (by omega) none none _ ?_
    intro b' hReach
    -- Re-pack `ins24Frame`, `keyPtr`, leaf node with `es.set idx (k, vNew)`, plug zipper, pack post!
    have hFrameRe :
        (ins24Slot8 (ab 0) none ∗ ins24Slot8 (ab 0 + 8#64) none ∗ ins24Slot8 (ab 0 + 16#64) none ∗
         ptsToU64 (ab 0 + 24#64) .full mapPtr ∗ ptsToU64 (ab 0 + 32#64) .full valPtr ∗
         ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
         ins24Slot48 (ab 0 + 48#64) none none none ∗
         ins24Slot48 (ab 0 + 96#64) none none none ∗
         ins24Slot48 (ab 0 + 144#64) none none none ∗
         ptsToU128 (ab 0 + 192#64) .full (AsmCore.word128OfBytesLE oldValBs 0) ∗
         ptsToU128 (ab 0 + 208#64) .full (AsmCore.word128OfBytesLE oldValBs 16) ∗
         ins24Slot16 ((ab 0 + 192#64) + 32#64) none ∗
         ptsToUninit (ab 0 + 240#64) 16) ⊢
        |==> midAllocaRes arm64V4Arch.logic btreeMap24x32Insert_l2.allocas ab := by
      refine Entails.trans ?_ (ins24Frame_to_allocaRes ab hAb
        none none none (some mapPtr) (some valPtr) (some sretPtr)
        none none none none none none none none none
        (some (AsmCore.word128OfBytesLE oldValBs 0))
        (some (AsmCore.word128OfBytesLE oldValBs 16)) none)
      unfold ins24Frame ins24FrameHdr ins24Slot48
      simp only [ins24Slot8, ins24Slot16, h192_16]
      sep_perm
    have hKeyRe :
        (ptsToU64 keyPtr .full kCap ∗
         ptsToU64 (keyPtr + 8#64) .full (AsmCore.word64OfBytesLE keyBs 8) ∗
         ptsToU64 (keyPtr + 16#64) .full (AsmCore.word64OfBytesLE keyBs 16)) =
        ptsTo keyPtr .full keyBs := by
      rw [ptsTo_24_split_u64_u64_u64 hKeyLen, hkCapW]
    let es' := es.set idx (k, vNew)
    let valsBs' := valsBs.set idx newValBs
    have hValsRe := ptsTo_allLen_rejoin_slot (base := curPtr) hValsAll (i := idx) (by omega)
      hNewValLen (by rw [hValsLen]; simp [BTREE_CAPACITY, BTREE_B] at hEsCap; omega)
    have hVHeapRe :
        (HeapElemsOwn valHeap (valsBs.take idx) ((es.map Prod.snd).take idx) ∗
         valHeap newValBs vNew ∗
         HeapElemsOwn valHeap (valsBs.drop (idx + 1)) ((es.map Prod.snd).drop (idx + 1))) =
        HeapElemsOwn valHeap valsBs' (es'.map Prod.snd) := by
      have h1 := HeapElemsOwn_split_slot (elemHeap := valHeap)
        (bss := valsBs') (xs := es'.map Prod.snd) (by simp [valsBs', es', hValsLen])
        (i := idx) (by simp [es', hidx])
      have ht1 : valsBs'.take idx = valsBs.take idx := by
        simp [valsBs', List.take_set_of_le (Nat.le_refl idx)]
      have hd1 : valsBs'.drop (idx + 1) = valsBs.drop (idx + 1) := by
        simp [valsBs', List.drop_set_of_lt (Nat.lt_succ_self idx)]
      have hg1 : valsBs'[idx]'(by simp [valsBs']; omega) = newValBs := by
        simp [valsBs', List.getElem_set_self]
      have hmapSet : es'.map Prod.snd = (es.map Prod.snd).set idx vNew := by
        simp [es', List.map_set]
      have ht2 : (es'.map Prod.snd).take idx = (es.map Prod.snd).take idx := by
        rw [hmapSet]; exact List.take_set_of_le (Nat.le_refl idx)
      have hd2 : (es'.map Prod.snd).drop (idx + 1) = (es.map Prod.snd).drop (idx + 1) := by
        rw [hmapSet]; exact List.drop_set_of_lt (Nat.lt_succ_self idx)
      have hg2 : (es'.map Prod.snd)[idx]'(by simp [es', hidx]) = vNew := by
        simp [hmapSet]
      rw [h1, ht1, hd1, hg1, ht2, hd2, hg2]
    have hKMapEq : es'.map Prod.fst = es.map Prod.fst := by
      simp only [es', List.map_set]
      refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
      by_cases hje : j = idx
      · subst hje; simp [hkEq]
      · rw [List.getElem_set_ne (Ne.symm hje)]
    have hNodeNew :
        (BTreeParentHdrAt btreeLayout24x32 curPtr curP curI ∗
         allocOps.block curPtr 632 ∗
         ptsTo (curPtr + 0x168#64) .full keysBs.flatten ∗
         ptsToUninit (curPtr + BitVec.ofNat 64 (360 + 24 * es.length)) (24 * (BTREE_CAPACITY - es.length)) ∗
         ptsTo curPtr .full valsBs'.flatten ∗
         ptsToUninit (curPtr + BitVec.ofNat 64 (0 + 32 * es.length)) (32 * (BTREE_CAPACITY - es.length)) ∗
         ptsToU16 (curPtr + 0x272#64) .full (BitVec.ofNat 16 es.length) ∗
         ptsToUninit (curPtr + 0x274#64) 4 ∗
         HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) keysBs (es.map Prod.fst) ∗
         HeapElemsOwn valHeap valsBs' (es'.map Prod.snd)) ⊢
        BTreeNodeOwnKV allocOps.block btreeLayout24x32
          (rustStringKeyHeap strDeallocOps.block) valHeap curPtr curP curI (.leaf es') := by
      rw [btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_leaf_24x32]
      refine sepConj_mono_right _ ?_
      refine Entails.trans ?_ (sepExists_intro _ valsBs')
      refine Entails.trans ?_ (sepExists_intro _ keysBs)
      refine pure_sepConj_intro_left ?_ ?_
      · exact ⟨hcNe, hcMod, hcVa, by simp [es', hcCap], by simp [es', hKeysLen], hKeysAll,
          by simp [valsBs', es', hValsLen], ins24_allLen_set hValsAll hNewValLen⟩
      · simp only [es', List.length_set]
        rw [← hKMapEq]
        sep_perm
    have hPlugNew := btreeZipSegOwnKV_plug allocOps.block btreeLayout24x32
      (rustStringKeyHeap strDeallocOps.block) valHeap rootPtr 0#64 none z curPtr curP curI (.leaf es')
    have hPostPack := btreeMap24x32InsertPost_of_some allocOps strDeallocOps valHeap
      mapPtr keyPtr valPtr sretPtr rootPtr h t
      (BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf es'))
      k vOld vNew keyBs newValBs oldValBs b0 b' hmap hKeyLen hNewValLen hOldValLen
      hZOver.1 hZOver.2.2.2.1 hLook hZOver.2.2.2.2.1 hReach
    rw [hZOver.2.2.2.2.1] at hPostPack
    refine Entails.trans ?_ hpost
    refine Entails.trans (by
      rw [← hKeyRe, ← hValsRe, ← hVHeapRe]
      sep_perm : _ ⊢
      (ins24Slot8 (ab 0) none ∗ ins24Slot8 (ab 0 + 8#64) none ∗ ins24Slot8 (ab 0 + 16#64) none ∗
       ptsToU64 (ab 0 + 24#64) .full mapPtr ∗ ptsToU64 (ab 0 + 32#64) .full valPtr ∗
       ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
       ins24Slot48 (ab 0 + 48#64) none none none ∗
       ins24Slot48 (ab 0 + 96#64) none none none ∗
       ins24Slot48 (ab 0 + 144#64) none none none ∗
       ptsToU128 (ab 0 + 192#64) .full (AsmCore.word128OfBytesLE oldValBs 0) ∗
       ptsToU128 (ab 0 + 208#64) .full (AsmCore.word128OfBytesLE oldValBs 16) ∗
       ins24Slot16 ((ab 0 + 192#64) + 32#64) none ∗
       ptsToUninit (ab 0 + 240#64) 16) ∗
      (ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
       ((BTreeParentHdrAt btreeLayout24x32 curPtr curP curI ∗
         allocOps.block curPtr 632 ∗
         ptsTo (curPtr + 0x168#64) .full keysBs.flatten ∗
         ptsToUninit (curPtr + BitVec.ofNat 64 (360 + 24 * es.length)) (24 * (BTREE_CAPACITY - es.length)) ∗
         ptsTo curPtr .full valsBs'.flatten ∗
         ptsToUninit (curPtr + BitVec.ofNat 64 (0 + 32 * es.length)) (32 * (BTREE_CAPACITY - es.length)) ∗
         ptsToU16 (curPtr + 0x272#64) .full (BitVec.ofNat 16 es.length) ∗
         ptsToUninit (curPtr + 0x274#64) 4 ∗
         HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) keysBs (es.map Prod.fst) ∗
         HeapElemsOwn valHeap valsBs' (es'.map Prod.snd)) ∗
        BTreeZipSegOwnKV allocOps.block btreeLayout24x32
          (rustStringKeyHeap strDeallocOps.block) valHeap curPtr curP curI rootPtr 0#64 none z) ∗
       ptsTo sretPtr .full oldValBs ∗ valHeap oldValBs vOld ∗
       ptsTo keyPtr .full keyBs ∗
       ptsTo valPtr .full newValBs ∗
       allocOps.pool b')) ?_
    refine Entails.trans (sepConj_mono hFrameRe (bupd_intro _)) ?_
    refine Entails.trans (bupd_sepConj _ _) (bupd_mono (sepConj_mono_right _ ?_))
    exact Entails.trans
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (Entails.trans (sepConj_mono_left _ hNodeNew) hPlugNew)))))
      hPostPack
  · -- Key missed in leaf: repack leaf node and step `blk 8` → `blk 20`
    intro idx hidx hPreLt hPostGt
    refine blk8_zero_wp allocOps strDeallocOps memcmpOps cfg ab post
      keyPtr keyBufPtr curPtr k.length idx es.length _ ?_
    refine Entails.trans ?_ (hLeaf idx hidx hPreLt hPostGt)
    dsimp only [Frest]
    have hNodeRe :
        (BTreeParentHdrAt btreeLayout24x32 curPtr curP curI ∗
         allocOps.block curPtr 632 ∗
         ptsTo (curPtr + 0x168#64) .full keysBs.flatten ∗
         ptsToUninit (curPtr + BitVec.ofNat 64 (360 + 24 * es.length)) (24 * (BTREE_CAPACITY - es.length)) ∗
         ptsTo curPtr .full valsBs.flatten ∗
         ptsToUninit (curPtr + BitVec.ofNat 64 (0 + 32 * es.length)) (32 * (BTREE_CAPACITY - es.length)) ∗
         ptsToU16 (curPtr + 0x272#64) .full (BitVec.ofNat 16 es.length) ∗
         ptsToUninit (curPtr + 0x274#64) 4 ∗
         HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) keysBs (es.map Prod.fst) ∗
         HeapElemsOwn valHeap valsBs (es.map Prod.snd)) ⊢
        BTreeNodeOwnKV allocOps.block btreeLayout24x32
          (rustStringKeyHeap strDeallocOps.block) valHeap curPtr curP curI (.leaf es) := by
      rw [btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_leaf_24x32]
      refine sepConj_mono_right _ ?_
      refine Entails.trans ?_ (sepExists_intro _ valsBs)
      refine Entails.trans ?_ (sepExists_intro _ keysBs)
      refine pure_sepConj_intro_left
        ⟨hcNe, hcMod, hcVa, hcCap, hKeysLen, hKeysAll, hValsLen, hValsAll⟩ ?_
      sep_perm
    refine Entails.trans (by sep_perm : _ ⊢
      (BTreeParentHdrAt btreeLayout24x32 curPtr curP curI ∗
       allocOps.block curPtr 632 ∗
       ptsTo (curPtr + 0x168#64) .full keysBs.flatten ∗
       ptsToUninit (curPtr + BitVec.ofNat 64 (360 + 24 * es.length)) (24 * (BTREE_CAPACITY - es.length)) ∗
       ptsTo curPtr .full valsBs.flatten ∗
       ptsToUninit (curPtr + BitVec.ofNat 64 (0 + 32 * es.length)) (32 * (BTREE_CAPACITY - es.length)) ∗
       ptsToU16 (curPtr + 0x272#64) .full (BitVec.ofNat 16 es.length) ∗
       ptsToUninit (curPtr + 0x274#64) 4 ∗
       HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) keysBs (es.map Prod.fst) ∗
       HeapElemsOwn valHeap valsBs (es.map Prod.snd)) ∗
      (ins24Frame (ab 0) none none none (some mapPtr) (some valPtr) (some sretPtr)
         none none none none none none none none none none none none ∗
       ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
       BTreeZipSegOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap curPtr curP curI rootPtr 0#64 none z ∗
       ptsTo keyPtr .full keyBs ∗ rustStringKeyHeap strDeallocOps.block keyBs k ∗
       ptsTo valPtr .full newValBs ∗ valHeap newValBs vNew ∗
       ptsToUninit sretPtr 32 ∗ allocOps.pool b0)) ?_
    exact Entails.trans (sepConj_mono_left _ hNodeRe) (by sep_perm)

/-! ## 5. Internal-Level Descent Case (`curH = curH' + 1`) & Full Loop -/

theorem descent_internal_case_wp {V B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (valHeap : List (BitVec 8) → V → SepProp)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr keyPtr keyBufPtr valPtr sretPtr rootPtr curPtr curP : BitVec 64)
    (curI : Option Nat) (h curH' : Nat)
    (t : BTreeNode (List (BitVec 8)) V)
    (es : List (List (BitVec 8) × V)) (cs : List (BTreeNode (List (BitVec 8)) V))
    (z : List (BTreeZipPtrFrame (List (BitVec 8)) V))
    (k : List (BitVec 8)) (vNew : V)
    (keyBs newValBs : List (BitVec 8)) (b0 : B)
    (hPoolEq : strDeallocOps.pool = allocOps.pool)
    (hAb : (ab 0).toNat + 256 ≤ 2 ^ 64)
    (hmap : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64)
    (hKeyLen : keyBs.length = 24) (hNewValLen : newValBs.length = 32)
    (hKeyBufPtr : AsmCore.word64OfBytesLE keyBs 8 = keyBufPtr)
    (hInv : BTreeInv lexBytesOrder true h t)
    (hSizeLt : t.size < 2 ^ 63)
    (hRemEq : (curH' + 1) + z.length = h)
    (hLenZ : BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure))
    (hHeightZ : BTreeZipper.HeightWf (curH' + 1) (z.map BTreeZipPtrFrame.toPure))
    (hCurLen : if z.isEmpty then BTreeLenWf true (.internal es cs) else BTreeLenWf false (.internal es cs))
    (hCurH : BTreeHeightWf (curH' + 1) (.internal es cs))
    (hPlug : BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.internal es cs) = t)
    (hLeftLt : ∀ p ∈ BTreeZipper.leftToList (z.map BTreeZipPtrFrame.toPure), lexBytesOrder.lt p.1 k)
    (hRightGt : ∀ p ∈ BTreeZipper.rightToList (z.map BTreeZipPtrFrame.toPure), lexBytesOrder.lt k p.1)
    (hpost : (|==> (midAllocaRes arm64V4Arch.logic btreeMap24x32Insert_l2.allocas ab ∗
      btreeMap24x32InsertPost allocOps strDeallocOps valHeap
        mapPtr keyPtr valPtr sretPtr (.root h t) k vNew b0)) ⊢ post [])
    (ih : ∀ (z' : List (BTreeZipPtrFrame (List (BitVec 8)) V))
        (cPtr cP : BitVec 64) (cI : Option Nat) (child : BTreeNode (List (BitVec 8)) V),
      curH' + z'.length = h →
      BTreeZipper.LenWf (z'.map BTreeZipPtrFrame.toPure) →
      BTreeZipper.HeightWf curH' (z'.map BTreeZipPtrFrame.toPure) →
      (if z'.isEmpty then BTreeLenWf true child else BTreeLenWf false child) →
      BTreeHeightWf curH' child →
      BTreeZipper.plug (z'.map BTreeZipPtrFrame.toPure) child = t →
      (∀ p ∈ BTreeZipper.leftToList (z'.map BTreeZipPtrFrame.toPure), lexBytesOrder.lt p.1 k) →
      (∀ p ∈ BTreeZipper.rightToList (z'.map BTreeZipPtrFrame.toPure), lexBytesOrder.lt k p.1) →
      (ins24Frame (ab 0) none none none (some mapPtr) (some valPtr) (some sretPtr)
         none none none none none none none none none none none none ∗
       ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
       BTreeZipSegOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap cPtr cP cI rootPtr 0#64 none z' ∗
       BTreeNodeOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap cPtr cP cI child ∗
       ptsTo keyPtr .full keyBs ∗ rustStringKeyHeap strDeallocOps.block keyBs k ∗
       ptsTo valPtr .full newValBs ∗ valHeap newValBs vNew ∗
       ptsToUninit sretPtr 32 ∗ allocOps.pool b0) ⊢
        (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 2
          [.int .w64 keyPtr, .int .w64 keyBufPtr, .int .w64 (ab 0 + 256#64),
           .int .w64 cPtr, .int .w64 (BitVec.ofNat 64 curH'),
           .int .w64 (BitVec.ofNat 64 k.length)]) :
    (ins24Frame (ab 0) none none none (some mapPtr) (some valPtr) (some sretPtr)
       none none none none none none none none none none none none ∗
     ptsToU64 mapPtr .full rootPtr ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
     BTreeZipSegOwnKV allocOps.block btreeLayout24x32
       (rustStringKeyHeap strDeallocOps.block) valHeap curPtr curP curI rootPtr 0#64 none z ∗
     BTreeNodeOwnKV allocOps.block btreeLayout24x32
       (rustStringKeyHeap strDeallocOps.block) valHeap curPtr curP curI (.internal es cs) ∗
     ptsTo keyPtr .full keyBs ∗ rustStringKeyHeap strDeallocOps.block keyBs k ∗
     ptsTo valPtr .full newValBs ∗ valHeap newValBs vNew ∗
     ptsToUninit sretPtr 32 ∗ allocOps.pool b0) ⊢
      (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 2
        [.int .w64 keyPtr, .int .w64 keyBufPtr, .int .w64 (ab 0 + 256#64),
         .int .w64 curPtr, .int .w64 (BitVec.ofNat 64 (curH' + 1)),
         .int .w64 (BitVec.ofNat 64 k.length)] := by
  have hHLt32 : h < 32 := btree_height_lt_32_of_wf hInv.1 hInv.2.1 (by omega)
  have hEsCap : es.length ≤ BTREE_CAPACITY := by
    cases hz : z.isEmpty
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hCurLen
      exact (btreeLenWf_internal_iff false es cs).mp hCurLen |>.2.1
    · simp only [hz, ↓reduceIte] at hCurLen
      exact (btreeLenWf_internal_iff true es cs).mp hCurLen |>.2.1
  rw [btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_internal_24x32]
  refine Entails.trans (by sep_perm : _ ⊢
    (∃ₛ (valsBs keysBs : List (List (BitVec 8))) (edgePtrs : List (BitVec 64)),
      ⌜edgePtrs.length = cs.length ∧ cs.length = es.length + 1⌝ ∗
      ⌜curPtr ≠ 0#64 ∧ curPtr.toNat % 8 = 0 ∧ curPtr.toNat + 632 ≤ 2 ^ 64 ∧
        es.length ≤ BTREE_CAPACITY ∧ keysBs.length = es.length ∧ AllLen 24 keysBs ∧
        valsBs.length = es.length ∧ AllLen 32 valsBs⌝ ∗
      ⌜curPtr.toNat + 728 ≤ 2 ^ 64 ∧ edgePtrs.length ≤ BTREE_MAX_EDGES⌝ ∗
      allocOps.block curPtr 728 ∗
      ptsTo (curPtr + 0x168#64) .full keysBs.flatten ∗
      ptsToUninit (curPtr + BitVec.ofNat 64 (360 + 24 * es.length)) (24 * (BTREE_CAPACITY - es.length)) ∗
      ptsTo curPtr .full valsBs.flatten ∗
      ptsToUninit (curPtr + BitVec.ofNat 64 (0 + 32 * es.length)) (32 * (BTREE_CAPACITY - es.length)) ∗
      ptsToU16 (curPtr + 0x272#64) .full (BitVec.ofNat 16 es.length) ∗
      ptsToUninit (curPtr + 0x274#64) 4 ∗
      ptsTo (curPtr + 0x278#64) .full (edgePtrs.map AsmCore.leBytes64).flatten ∗
      ptsToUninit (curPtr + BitVec.ofNat 64 (632 + 8 * edgePtrs.length)) (8 * (BTREE_MAX_EDGES - edgePtrs.length)) ∗
      HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) keysBs (es.map Prod.fst) ∗
      HeapElemsOwn valHeap valsBs (es.map Prod.snd) ∗
      BTreeChildrenOwnKV allocOps.block btreeLayout24x32
        (rustStringKeyHeap strDeallocOps.block) valHeap curPtr 0 edgePtrs cs) ∗
    (ins24Frame (ab 0) none none none (some mapPtr) (some valPtr) (some sretPtr)
       none none none none none none none none none none none none ∗
     ptsToU64 mapPtr .full rootPtr ∗
     ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
     BTreeZipSegOwnKV allocOps.block btreeLayout24x32
       (rustStringKeyHeap strDeallocOps.block) valHeap curPtr curP curI rootPtr 0#64 none z ∗
     BTreeParentHdrAt btreeLayout24x32 curPtr curP curI ∗
     ptsTo keyPtr .full keyBs ∗ rustStringKeyHeap strDeallocOps.block keyBs k ∗
     ptsTo valPtr .full newValBs ∗ valHeap newValBs vNew ∗
     ptsToUninit sretPtr 32 ∗ allocOps.pool b0)) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun valsBs => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun keysBs => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun edgePtrs => ?_
  refine Entails.trans (by sep_perm) ?_
  refine pure_sepConj_elim_left fun ⟨hEdgeLen, hCsLen⟩ => ?_
  refine pure_sepConj_elim_left fun ⟨hcNe, hcMod, hcVa632, hcCap, hKeysLen, hKeysAll, hValsLen, hValsAll⟩ => ?_
  refine pure_sepConj_elim_left fun ⟨hcVa728, hEdgeCap⟩ => ?_
  let Frest : SepProp :=
    allocOps.block curPtr 728 ∗
    ptsToUninit (curPtr + BitVec.ofNat 64 (360 + 24 * es.length)) (24 * (BTREE_CAPACITY - es.length)) ∗
    ptsTo curPtr .full valsBs.flatten ∗
    ptsToUninit (curPtr + BitVec.ofNat 64 (0 + 32 * es.length)) (32 * (BTREE_CAPACITY - es.length)) ∗
    ptsToUninit (curPtr + 0x274#64) 4 ∗
    ptsTo (curPtr + 0x278#64) .full (edgePtrs.map AsmCore.leBytes64).flatten ∗
    ptsToUninit (curPtr + BitVec.ofNat 64 (632 + 8 * edgePtrs.length)) (8 * (BTREE_MAX_EDGES - edgePtrs.length)) ∗
    HeapElemsOwn valHeap valsBs (es.map Prod.snd) ∗
    BTreeChildrenOwnKV allocOps.block btreeLayout24x32
      (rustStringKeyHeap strDeallocOps.block) valHeap curPtr 0 edgePtrs cs ∗
    ins24Frame (ab 0) none none none (some mapPtr) (some valPtr) (some sretPtr)
      none none none none none none none none none none none none ∗
    ptsToU64 mapPtr .full rootPtr ∗
    ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
    ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
    BTreeZipSegOwnKV allocOps.block btreeLayout24x32
      (rustStringKeyHeap strDeallocOps.block) valHeap curPtr curP curI rootPtr 0#64 none z ∗
    BTreeParentHdrAt btreeLayout24x32 curPtr curP curI ∗
    ptsTo keyPtr .full keyBs ∗
    ptsTo valPtr .full newValBs ∗ valHeap newValBs vNew ∗
    ptsToUninit sretPtr 32 ∗ allocOps.pool b0
  refine Entails.trans (by dsimp only [Frest]; sep_perm : _ ⊢
    ptsToU16 (curPtr + 0x272#64) .full (BitVec.ofNat 16 es.length) ∗
    (ptsTo (curPtr + 0x168#64) .full keysBs.flatten ∗
     HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) keysBs (es.map Prod.fst) ∗
     rustStringKeyHeap strDeallocOps.block keyBs k ∗ Frest)) ?_
  refine blk2_step_wp allocOps strDeallocOps memcmpOps cfg ab post
    keyPtr keyBufPtr curPtr (curH' + 1) k.length es.length _ hEsCap ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo (curPtr + 0x168#64) .full keysBs.flatten ∗
    HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) keysBs (es.map Prod.fst) ∗
    rustStringKeyHeap strDeallocOps.block keyBs k ∗
    (ptsToU16 (curPtr + 0x272#64) .full (BitVec.ofNat 16 es.length) ∗ Frest)) ?_
  refine node_search_wp allocOps strDeallocOps memcmpOps cfg ab post
    keyPtr keyBufPtr curPtr (curH' + 1) k keyBs es keysBs _
    hEsCap hKeysLen hKeysAll hKeyBufPtr ?_ ?_ es.length 0 (by omega) (Nat.zero_le _) (by simp)
  · -- Key found in internal node at index `idx`: overwrite `valsBs[idx]` via `overwrite_wp`
    intro idx hidx hkEq
    let vOld : V := (es[idx]'hidx).2
    let oldValBs := valsBs[idx]'(by omega)
    have hOldValLen : oldValBs.length = 32 := hValsAll oldValBs (List.getElem_mem (by omega))
    have hGetSome : es[idx]? = some (k, vOld) := by
      rw [List.getElem?_eq_getElem hidx]
      congr 1; exact Prod.ext hkEq rfl
    have hZOver := zipper_internal_overwrite lexBytesOrder (childH := curH')
      (z := z.map BTreeZipPtrFrame.toPure) (es := es) (cs := cs) (idx := idx)
      (k := k) (vOld := vOld) vNew hLenZ hHeightZ
      (by simpa [List.isEmpty_map] using hCurLen) hCurH (by rw [hPlug]; exact hInv.2.2) hGetSome
    dsimp only at hZOver
    rw [hPlug, List.length_map, hRemEq] at hZOver
    have hLook : lookupList lexBytesOrder t.toList k = some vOld := by
      have hMem : (k, vOld) ∈ t.toList := by
        rw [← hPlug]
        refine mem_toList_of_plug hLenZ ?_
        rw [BTreeNode.toList_internal]
        exact mem_interleaveEntries_of_mem_entries es (cs.map BTreeNode.toList) (k, vOld)
          (by rw [List.length_map]; exact hCsLen) (List.mem_of_getElem? hGetSome)
      exact lookupList_mem_of_sorted lexBytesOrder hInv.2.2 hMem
    dsimp only [Frest]
    unfold rustStringKeyHeap
    rw [ptsTo_24_split_u64_u64_u64 hKeyLen]
    have hValsSplit := ptsTo_allLen_split_slot (base := curPtr)
      hValsAll (i := idx) (by omega) (by rw [hValsLen]; simp [BTREE_CAPACITY, BTREE_B] at hEsCap; omega)
    have hVHeapSplit := HeapElemsOwn_split_slot (elemHeap := valHeap)
      (bss := valsBs) (xs := es.map Prod.snd) (by rw [List.length_map, hValsLen])
      (i := idx) (by rw [List.length_map]; exact hidx)
    have hVMapGet : (es.map Prod.snd)[idx]'(by rw [List.length_map]; exact hidx) = vOld := by
      simp [vOld]
    rw [hVMapGet] at hVHeapSplit
    rw [hValsSplit, hVHeapSplit]
    refine Entails.trans (by sep_perm : _ ⊢
      (∃ₛ (kCap kPtr kLen : BitVec 64),
        ⌜keyBs = AsmCore.leBytes64 kCap ++ AsmCore.leBytes64 kPtr ++ AsmCore.leBytes64 kLen ∧
          kLen.toNat = k.length ∧ kLen.toNat ≤ kCap.toNat ∧ kCap.toNat < 2 ^ 63 ∧
          (kCap.toNat > 0 → kPtr ≠ 0#64 ∧ kPtr.toNat + kCap.toNat ≤ 2 ^ 64)⌝ ∗
        (if kCap = 0#64 then emp
         else ptsTo kPtr .full k ∗ ptsToUninit (kPtr + kLen) (kCap.toNat - kLen.toNat) ∗
              strDeallocOps.block kPtr kCap.toNat)) ∗
      (ins24Frame (ab 0) none none none (some mapPtr) (some valPtr) (some sretPtr)
         none none none none none none none none none none none none ∗
       ptsToU64 keyPtr .full (AsmCore.word64OfBytesLE keyBs 0) ∗
       ptsToU64 (keyPtr + 8#64) .full (AsmCore.word64OfBytesLE keyBs 8) ∗
       ptsToU64 (keyPtr + 16#64) .full (AsmCore.word64OfBytesLE keyBs 16) ∗
       ptsTo valPtr .full newValBs ∗
       ptsTo (curPtr + BitVec.ofNat 64 (32 * idx)) .full oldValBs ∗
       ptsToUninit sretPtr 32 ∗ valHeap oldValBs vOld ∗ valHeap newValBs vNew ∗
       allocOps.pool b0 ∗
       ptsTo curPtr .full (valsBs.take idx).flatten ∗
       ptsTo (curPtr + BitVec.ofNat 64 (32 * (idx + 1))) .full (valsBs.drop (idx + 1)).flatten ∗
       HeapElemsOwn valHeap (valsBs.take idx) ((es.map Prod.snd).take idx) ∗
       HeapElemsOwn valHeap (valsBs.drop (idx + 1)) ((es.map Prod.snd).drop (idx + 1)) ∗
       ptsTo (curPtr + 0x168#64) .full keysBs.flatten ∗
       HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) keysBs (es.map Prod.fst) ∗
       ptsToU16 (curPtr + 0x272#64) .full (BitVec.ofNat 16 es.length) ∗
       allocOps.block curPtr 728 ∗
       ptsToUninit (curPtr + BitVec.ofNat 64 (360 + 24 * es.length)) (24 * (BTREE_CAPACITY - es.length)) ∗
       ptsToUninit (curPtr + BitVec.ofNat 64 (0 + 32 * es.length)) (32 * (BTREE_CAPACITY - es.length)) ∗
       ptsToUninit (curPtr + 0x274#64) 4 ∗
       ptsTo (curPtr + 0x278#64) .full (edgePtrs.map AsmCore.leBytes64).flatten ∗
       ptsToUninit (curPtr + BitVec.ofNat 64 (632 + 8 * edgePtrs.length)) (8 * (BTREE_MAX_EDGES - edgePtrs.length)) ∗
       BTreeChildrenOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap curPtr 0 edgePtrs cs ∗
       ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
       BTreeZipSegOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap curPtr curP curI rootPtr 0#64 none z ∗
       BTreeParentHdrAt btreeLayout24x32 curPtr curP curI)) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun kCap => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun kPtr => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun kLen => ?_
    refine Entails.trans (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hkBsEq, hkLenNat, hkLe, hkCapLt, hkPos⟩ => ?_
    have hkCapW : AsmCore.word64OfBytesLE keyBs 0 = kCap := by
      rw [hkBsEq, List.append_assoc]
      exact AtomSep.word64OfBytesLE_append_leBytes64_zero ..
    have hkPtrW : kPtr = keyBufPtr := by
      have hw : AsmCore.word64OfBytesLE keyBs 8 = kPtr := by
        rw [hkBsEq, List.append_assoc]
        simp [AtomSep.word64OfBytesLE_append_leBytes64_eight,
          AtomSep.word64OfBytesLE_append_leBytes64_zero]
      rw [← hw, hKeyBufPtr]
    subst kPtr
    rw [hkCapW]
    unfold ins24Frame ins24FrameHdr
    have hSlot192 : ins24Slot48 (ab 0 + 192#64) none none none =
        (ins24Slot16 (ab 0 + 192#64) none ∗
         ins24Slot16 ((ab 0 + 192#64) + 16#64) none ∗
         ins24Slot16 ((ab 0 + 192#64) + 32#64) none) := rfl
    have h192_16 : (ab 0 + 192#64) + 16#64 = ab 0 + 208#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [hSlot192, h192_16]
    have hS24 : ins24Slot8 (ab 0 + 24#64) (some mapPtr) = ptsToU64 (ab 0 + 24#64) .full mapPtr := rfl
    have hS32 : ins24Slot8 (ab 0 + 32#64) (some valPtr) = ptsToU64 (ab 0 + 32#64) .full valPtr := rfl
    have hS40 : ins24Slot8 (ab 0 + 40#64) (some sretPtr) = ptsToU64 (ab 0 + 40#64) .full sretPtr := rfl
    rw [hS24, hS32, hS40]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToU64 (ab 0 + 32#64) .full valPtr ∗
      ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
      ins24Slot16 (ab 0 + 192#64) none ∗
      ins24Slot16 (ab 0 + 208#64) none ∗
      ptsToU64 keyPtr .full kCap ∗
      (if kCap = 0#64 then emp
       else ptsTo keyBufPtr .full k ∗ ptsToUninit (keyBufPtr + kLen) (kCap.toNat - kLen.toNat) ∗
            strDeallocOps.block keyBufPtr kCap.toNat) ∗
      ptsTo valPtr .full newValBs ∗
      ptsTo (curPtr + BitVec.ofNat 64 (32 * idx)) .full oldValBs ∗
      ptsToUninit sretPtr 32 ∗
      valHeap oldValBs vOld ∗ valHeap newValBs vNew ∗ allocOps.pool b0 ∗
      (ins24Slot8 (ab 0) none ∗ ins24Slot8 (ab 0 + 8#64) none ∗ ins24Slot8 (ab 0 + 16#64) none ∗
       ptsToU64 (ab 0 + 24#64) .full mapPtr ∗
       ins24Slot48 (ab 0 + 48#64) none none none ∗
       ins24Slot48 (ab 0 + 96#64) none none none ∗
       ins24Slot48 (ab 0 + 144#64) none none none ∗
       ins24Slot16 ((ab 0 + 192#64) + 32#64) none ∗
       ptsToUninit (ab 0 + 240#64) 16 ∗
       ptsToU64 (keyPtr + 8#64) .full (AsmCore.word64OfBytesLE keyBs 8) ∗
       ptsToU64 (keyPtr + 16#64) .full (AsmCore.word64OfBytesLE keyBs 16) ∗
       ptsTo curPtr .full (valsBs.take idx).flatten ∗
       ptsTo (curPtr + BitVec.ofNat 64 (32 * (idx + 1))) .full (valsBs.drop (idx + 1)).flatten ∗
       HeapElemsOwn valHeap (valsBs.take idx) ((es.map Prod.snd).take idx) ∗
       HeapElemsOwn valHeap (valsBs.drop (idx + 1)) ((es.map Prod.snd).drop (idx + 1)) ∗
       ptsTo (curPtr + 0x168#64) .full keysBs.flatten ∗
       HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) keysBs (es.map Prod.fst) ∗
       ptsToU16 (curPtr + 0x272#64) .full (BitVec.ofNat 16 es.length) ∗
       allocOps.block curPtr 728 ∗
       ptsToUninit (curPtr + BitVec.ofNat 64 (360 + 24 * es.length)) (24 * (BTREE_CAPACITY - es.length)) ∗
       ptsToUninit (curPtr + BitVec.ofNat 64 (0 + 32 * es.length)) (32 * (BTREE_CAPACITY - es.length)) ∗
       ptsToUninit (curPtr + 0x274#64) 4 ∗
       ptsTo (curPtr + 0x278#64) .full (edgePtrs.map AsmCore.leBytes64).flatten ∗
       ptsToUninit (curPtr + BitVec.ofNat 64 (632 + 8 * edgePtrs.length)) (8 * (BTREE_MAX_EDGES - edgePtrs.length)) ∗
       BTreeChildrenOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap curPtr 0 edgePtrs cs ∗
       ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
       BTreeZipSegOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap curPtr curP curI rootPtr 0#64 none z ∗
       BTreeParentHdrAt btreeLayout24x32 curPtr curP curI)) ?_
    refine overwrite_wp allocOps strDeallocOps memcmpOps valHeap cfg ab post
      keyPtr keyBufPtr valPtr sretPtr curPtr idx k vOld vNew kCap kLen oldValBs newValBs b0
      hPoolEq hkLenNat hkLe hkCapLt hkPos hOldValLen hNewValLen (by omega) none none _ ?_
    intro b' hReach
    have hFrameRe :
        (ins24Slot8 (ab 0) none ∗ ins24Slot8 (ab 0 + 8#64) none ∗ ins24Slot8 (ab 0 + 16#64) none ∗
         ptsToU64 (ab 0 + 24#64) .full mapPtr ∗ ptsToU64 (ab 0 + 32#64) .full valPtr ∗
         ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
         ins24Slot48 (ab 0 + 48#64) none none none ∗
         ins24Slot48 (ab 0 + 96#64) none none none ∗
         ins24Slot48 (ab 0 + 144#64) none none none ∗
         ptsToU128 (ab 0 + 192#64) .full (AsmCore.word128OfBytesLE oldValBs 0) ∗
         ptsToU128 (ab 0 + 208#64) .full (AsmCore.word128OfBytesLE oldValBs 16) ∗
         ins24Slot16 ((ab 0 + 192#64) + 32#64) none ∗
         ptsToUninit (ab 0 + 240#64) 16) ⊢
        |==> midAllocaRes arm64V4Arch.logic btreeMap24x32Insert_l2.allocas ab := by
      refine Entails.trans ?_ (ins24Frame_to_allocaRes ab hAb
        none none none (some mapPtr) (some valPtr) (some sretPtr)
        none none none none none none none none none
        (some (AsmCore.word128OfBytesLE oldValBs 0))
        (some (AsmCore.word128OfBytesLE oldValBs 16)) none)
      unfold ins24Frame ins24FrameHdr ins24Slot48
      simp only [ins24Slot8, ins24Slot16, h192_16]
      sep_perm
    have hKeyRe :
        (ptsToU64 keyPtr .full kCap ∗
         ptsToU64 (keyPtr + 8#64) .full (AsmCore.word64OfBytesLE keyBs 8) ∗
         ptsToU64 (keyPtr + 16#64) .full (AsmCore.word64OfBytesLE keyBs 16)) =
        ptsTo keyPtr .full keyBs := by
      rw [ptsTo_24_split_u64_u64_u64 hKeyLen, hkCapW]
    let es' := es.set idx (k, vNew)
    let valsBs' := valsBs.set idx newValBs
    have hValsRe := ptsTo_allLen_rejoin_slot (base := curPtr) hValsAll (i := idx) (by omega)
      hNewValLen (by rw [hValsLen]; simp [BTREE_CAPACITY, BTREE_B] at hEsCap; omega)
    have hVHeapRe :
        (HeapElemsOwn valHeap (valsBs.take idx) ((es.map Prod.snd).take idx) ∗
         valHeap newValBs vNew ∗
         HeapElemsOwn valHeap (valsBs.drop (idx + 1)) ((es.map Prod.snd).drop (idx + 1))) =
        HeapElemsOwn valHeap valsBs' (es'.map Prod.snd) := by
      have h1 := HeapElemsOwn_split_slot (elemHeap := valHeap)
        (bss := valsBs') (xs := es'.map Prod.snd) (by simp [valsBs', es', hValsLen])
        (i := idx) (by simp [es', hidx])
      have ht1 : valsBs'.take idx = valsBs.take idx := by
        simp [valsBs', List.take_set_of_le (Nat.le_refl idx)]
      have hd1 : valsBs'.drop (idx + 1) = valsBs.drop (idx + 1) := by
        simp [valsBs', List.drop_set_of_lt (Nat.lt_succ_self idx)]
      have hg1 : valsBs'[idx]'(by simp [valsBs']; omega) = newValBs := by
        simp [valsBs', List.getElem_set_self]
      have hmapSet : es'.map Prod.snd = (es.map Prod.snd).set idx vNew := by
        simp [es', List.map_set]
      have ht2 : (es'.map Prod.snd).take idx = (es.map Prod.snd).take idx := by
        rw [hmapSet]; exact List.take_set_of_le (Nat.le_refl idx)
      have hd2 : (es'.map Prod.snd).drop (idx + 1) = (es.map Prod.snd).drop (idx + 1) := by
        rw [hmapSet]; exact List.drop_set_of_lt (Nat.lt_succ_self idx)
      have hg2 : (es'.map Prod.snd)[idx]'(by simp [es', hidx]) = vNew := by
        simp [hmapSet]
      rw [h1, ht1, hd1, hg1, ht2, hd2, hg2]
    have hKMapEq : es'.map Prod.fst = es.map Prod.fst := by
      simp only [es', List.map_set]
      refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
      by_cases hje : j = idx
      · subst hje; simp [hkEq]
      · rw [List.getElem_set_ne (Ne.symm hje)]
    have hNodeNew :
        (BTreeParentHdrAt btreeLayout24x32 curPtr curP curI ∗
         allocOps.block curPtr 728 ∗
         ptsTo (curPtr + 0x168#64) .full keysBs.flatten ∗
         ptsToUninit (curPtr + BitVec.ofNat 64 (360 + 24 * es.length)) (24 * (BTREE_CAPACITY - es.length)) ∗
         ptsTo curPtr .full valsBs'.flatten ∗
         ptsToUninit (curPtr + BitVec.ofNat 64 (0 + 32 * es.length)) (32 * (BTREE_CAPACITY - es.length)) ∗
         ptsToU16 (curPtr + 0x272#64) .full (BitVec.ofNat 16 es.length) ∗
         ptsToUninit (curPtr + 0x274#64) 4 ∗
         ptsTo (curPtr + 0x278#64) .full (edgePtrs.map AsmCore.leBytes64).flatten ∗
         ptsToUninit (curPtr + BitVec.ofNat 64 (632 + 8 * edgePtrs.length)) (8 * (BTREE_MAX_EDGES - edgePtrs.length)) ∗
         HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) keysBs (es.map Prod.fst) ∗
         HeapElemsOwn valHeap valsBs' (es'.map Prod.snd) ∗
         BTreeChildrenOwnKV allocOps.block btreeLayout24x32
           (rustStringKeyHeap strDeallocOps.block) valHeap curPtr 0 edgePtrs cs) ⊢
        BTreeNodeOwnKV allocOps.block btreeLayout24x32
          (rustStringKeyHeap strDeallocOps.block) valHeap curPtr curP curI (.internal es' cs) := by
      rw [btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_internal_24x32]
      refine sepConj_mono_right _ ?_
      refine Entails.trans ?_ (sepExists_intro _ valsBs')
      refine Entails.trans ?_ (sepExists_intro _ keysBs)
      refine Entails.trans ?_ (sepExists_intro _ edgePtrs)
      refine pure_sepConj_intro_left ⟨hEdgeLen, by simp [es', hCsLen]⟩ ?_
      refine pure_sepConj_intro_left
        ⟨hcNe, hcMod, hcVa632, by simp [es', hcCap], by simp [es', hKeysLen], hKeysAll,
          by simp [valsBs', es', hValsLen], ins24_allLen_set hValsAll hNewValLen⟩ ?_
      refine pure_sepConj_intro_left ⟨hcVa728, hEdgeCap⟩ ?_
      simp only [es', List.length_set]
      rw [← hKMapEq]
      sep_perm
    have hPlugNew := btreeZipSegOwnKV_plug allocOps.block btreeLayout24x32
      (rustStringKeyHeap strDeallocOps.block) valHeap rootPtr 0#64 none z curPtr curP curI (.internal es' cs)
    have hPostPack := btreeMap24x32InsertPost_of_some allocOps strDeallocOps valHeap
      mapPtr keyPtr valPtr sretPtr rootPtr h t
      (BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.internal es' cs))
      k vOld vNew keyBs newValBs oldValBs b0 b' hmap hKeyLen hNewValLen hOldValLen
      hZOver.1 hZOver.2.2.2.1 hLook hZOver.2.2.2.2.1 hReach
    rw [hZOver.2.2.2.2.1] at hPostPack
    refine Entails.trans ?_ hpost
    refine Entails.trans (by
      rw [← hKeyRe, ← hValsRe, ← hVHeapRe]
      sep_perm : _ ⊢
      (ins24Slot8 (ab 0) none ∗ ins24Slot8 (ab 0 + 8#64) none ∗ ins24Slot8 (ab 0 + 16#64) none ∗
       ptsToU64 (ab 0 + 24#64) .full mapPtr ∗ ptsToU64 (ab 0 + 32#64) .full valPtr ∗
       ptsToU64 (ab 0 + 40#64) .full sretPtr ∗
       ins24Slot48 (ab 0 + 48#64) none none none ∗
       ins24Slot48 (ab 0 + 96#64) none none none ∗
       ins24Slot48 (ab 0 + 144#64) none none none ∗
       ptsToU128 (ab 0 + 192#64) .full (AsmCore.word128OfBytesLE oldValBs 0) ∗
       ptsToU128 (ab 0 + 208#64) .full (AsmCore.word128OfBytesLE oldValBs 16) ∗
       ins24Slot16 ((ab 0 + 192#64) + 32#64) none ∗
       ptsToUninit (ab 0 + 240#64) 16) ∗
      (ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
       ((BTreeParentHdrAt btreeLayout24x32 curPtr curP curI ∗
         allocOps.block curPtr 728 ∗
         ptsTo (curPtr + 0x168#64) .full keysBs.flatten ∗
         ptsToUninit (curPtr + BitVec.ofNat 64 (360 + 24 * es.length)) (24 * (BTREE_CAPACITY - es.length)) ∗
         ptsTo curPtr .full valsBs'.flatten ∗
         ptsToUninit (curPtr + BitVec.ofNat 64 (0 + 32 * es.length)) (32 * (BTREE_CAPACITY - es.length)) ∗
         ptsToU16 (curPtr + 0x272#64) .full (BitVec.ofNat 16 es.length) ∗
         ptsToUninit (curPtr + 0x274#64) 4 ∗
         ptsTo (curPtr + 0x278#64) .full (edgePtrs.map AsmCore.leBytes64).flatten ∗
         ptsToUninit (curPtr + BitVec.ofNat 64 (632 + 8 * edgePtrs.length)) (8 * (BTREE_MAX_EDGES - edgePtrs.length)) ∗
         HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) keysBs (es.map Prod.fst) ∗
         HeapElemsOwn valHeap valsBs' (es'.map Prod.snd) ∗
         BTreeChildrenOwnKV allocOps.block btreeLayout24x32
           (rustStringKeyHeap strDeallocOps.block) valHeap curPtr 0 edgePtrs cs) ∗
        BTreeZipSegOwnKV allocOps.block btreeLayout24x32
          (rustStringKeyHeap strDeallocOps.block) valHeap curPtr curP curI rootPtr 0#64 none z) ∗
       ptsTo sretPtr .full oldValBs ∗ valHeap oldValBs vOld ∗
       ptsTo keyPtr .full keyBs ∗
       ptsTo valPtr .full newValBs ∗
       allocOps.pool b')) ?_
    refine Entails.trans (sepConj_mono hFrameRe (bupd_intro _)) ?_
    refine Entails.trans (bupd_sepConj _ _) (bupd_mono (sepConj_mono_right _ ?_))
    exact Entails.trans
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (Entails.trans (sepConj_mono_left _ hNodeNew) hPlugNew)))))
      hPostPack
  · -- Key missed in internal node: load `edgePtrs[idx]`, unplug child into zipper, recurse via `ih`
    intro idx hidx hPreLt hPostGt
    have hUnp := descent_internal_unplug_wf_kv hLenZ hHeightZ
      (by simpa [List.isEmpty_map] using hCurLen) hCurH
      (by rw [hPlug]; exact hInv.2.2) hLeftLt hRightGt hidx hPreLt hPostGt
    dsimp only at hUnp
    rcases hUnp with ⟨hLenZ', hHeightZ', hcLen', hcH', hPlugChild, hLeftLt', hRightGt'⟩
    have hIdxCsLt : idx < cs.length := by omega
    have hEdgeAll : AllLen 8 (edgePtrs.map AsmCore.leBytes64) := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨p, _, rfl⟩
      simp [AsmCore.leBytes64]
    have hIdxEdgeLt : idx < edgePtrs.length := by omega
    have hEdgeSplit := ptsTo_allLen_split_slot (base := curPtr + 0x278#64)
      hEdgeAll (i := idx) (by rw [List.length_map]; exact hIdxEdgeLt)
      (by rw [List.length_map]; simp [BTREE_MAX_EDGES, BTREE_B] at hEdgeCap; omega)
    have hEdgeGet : (edgePtrs.map AsmCore.leBytes64)[idx]'(by rw [List.length_map]; exact hIdxEdgeLt) =
        AsmCore.leBytes64 (edgePtrs[idx]'hIdxEdgeLt) := by simp
    rw [hEdgeGet] at hEdgeSplit
    dsimp only [Frest]
    rw [hEdgeSplit]
    have hEdgeSlotEq :
        ptsTo ((curPtr + 0x278#64) + BitVec.ofNat 64 (8 * idx)) .full
          (AsmCore.leBytes64 (edgePtrs[idx]'hIdxEdgeLt)) =
        ptsToU64 ((curPtr + 0x278#64) + BitVec.ofNat 64 (8 * idx)) .full
          (edgePtrs[idx]'hIdxEdgeLt) := rfl
    rw [hEdgeSlotEq]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToU64 ((curPtr + 0x278#64) + BitVec.ofNat 64 (8 * idx)) .full (edgePtrs[idx]'hIdxEdgeLt) ∗
      (ptsTo (curPtr + 0x278#64) .full ((edgePtrs.map AsmCore.leBytes64).take idx).flatten ∗
       ptsTo ((curPtr + 0x278#64) + BitVec.ofNat 64 (8 * (idx + 1))) .full
         ((edgePtrs.map AsmCore.leBytes64).drop (idx + 1)).flatten ∗
       ptsTo (curPtr + 0x168#64) .full keysBs.flatten ∗
       HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) keysBs (es.map Prod.fst) ∗
       rustStringKeyHeap strDeallocOps.block keyBs k ∗
       ptsToU16 (curPtr + 0x272#64) .full (BitVec.ofNat 16 es.length) ∗
       allocOps.block curPtr 728 ∗
       ptsToUninit (curPtr + BitVec.ofNat 64 (360 + 24 * es.length)) (24 * (BTREE_CAPACITY - es.length)) ∗
       ptsTo curPtr .full valsBs.flatten ∗
       ptsToUninit (curPtr + BitVec.ofNat 64 (0 + 32 * es.length)) (32 * (BTREE_CAPACITY - es.length)) ∗
       ptsToUninit (curPtr + 0x274#64) 4 ∗
       ptsToUninit (curPtr + BitVec.ofNat 64 (632 + 8 * edgePtrs.length)) (8 * (BTREE_MAX_EDGES - edgePtrs.length)) ∗
       HeapElemsOwn valHeap valsBs (es.map Prod.snd) ∗
       BTreeChildrenOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap curPtr 0 edgePtrs cs ∗
       ins24Frame (ab 0) none none none (some mapPtr) (some valPtr) (some sretPtr)
         none none none none none none none none none none none none ∗
       ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
       BTreeZipSegOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap curPtr curP curI rootPtr 0#64 none z ∗
       BTreeParentHdrAt btreeLayout24x32 curPtr curP curI ∗
       ptsTo keyPtr .full keyBs ∗
       ptsTo valPtr .full newValBs ∗ valHeap newValBs vNew ∗
       ptsToUninit sretPtr 32 ∗ allocOps.pool b0)) ?_
    refine blk8_succ_blk9_wp allocOps strDeallocOps memcmpOps cfg ab post
      keyPtr keyBufPtr curPtr (edgePtrs[idx]'hIdxEdgeLt) curH' k.length idx es.length _
      (by omega) (by simp [BTREE_CAPACITY, BTREE_B] at hEsCap; omega) ?_
    -- Split `edgePtrs` and `cs` to build `BTreeFrameOwnKV` and `BTreeNodeOwnKV` for child `idx`
    let fPtr : BTreeZipPtrFrame (List (BitVec 8)) V :=
      { nodePtr := curPtr
        leftEntries := es.take idx
        rightEntries := es.drop idx
        leftChildPtrs := edgePtrs.take idx
        rightChildPtrs := edgePtrs.drop (idx + 1)
        leftChildren := cs.take idx
        rightChildren := cs.drop (idx + 1) }
    have hfPureEq : fPtr.toPure = ⟨es.take idx, es.drop idx, cs.take idx, cs.drop (idx + 1)⟩ := rfl
    have hPlugNew : BTreeZipper.plug ((fPtr :: z).map BTreeZipPtrFrame.toPure) (cs[idx]'hIdxCsLt) = t := by
      simp only [List.map_cons, hfPureEq, BTreeZipper.plug, hPlugChild, hPlug]
    have hNodeBack :
        (BTreeParentHdrAt btreeLayout24x32 curPtr curP curI ∗
         allocOps.block curPtr 728 ∗
         ptsTo (curPtr + 0x168#64) .full keysBs.flatten ∗
         ptsToUninit (curPtr + BitVec.ofNat 64 (360 + 24 * es.length)) (24 * (BTREE_CAPACITY - es.length)) ∗
         ptsTo curPtr .full valsBs.flatten ∗
         ptsToUninit (curPtr + BitVec.ofNat 64 (0 + 32 * es.length)) (32 * (BTREE_CAPACITY - es.length)) ∗
         ptsToU16 (curPtr + 0x272#64) .full (BitVec.ofNat 16 es.length) ∗
         ptsToUninit (curPtr + 0x274#64) 4 ∗
         ptsTo (curPtr + 0x278#64) .full (edgePtrs.map AsmCore.leBytes64).flatten ∗
         ptsToUninit (curPtr + BitVec.ofNat 64 (632 + 8 * edgePtrs.length)) (8 * (BTREE_MAX_EDGES - edgePtrs.length)) ∗
         HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) keysBs (es.map Prod.fst) ∗
         HeapElemsOwn valHeap valsBs (es.map Prod.snd) ∗
         BTreeChildrenOwnKV allocOps.block btreeLayout24x32
           (rustStringKeyHeap strDeallocOps.block) valHeap curPtr 0 edgePtrs cs) ⊢
        BTreeFrameOwnKV allocOps.block btreeLayout24x32
          (rustStringKeyHeap strDeallocOps.block) valHeap curP curI (edgePtrs[idx]'hIdxEdgeLt) fPtr ∗
        BTreeNodeOwnKV allocOps.block btreeLayout24x32
          (rustStringKeyHeap strDeallocOps.block) valHeap (edgePtrs[idx]'hIdxEdgeLt) curPtr (some idx) (cs[idx]'hIdxCsLt) := by
      have hChSplit := btreeChildrenOwnKV_split_at allocOps.block btreeLayout24x32
        (rustStringKeyHeap strDeallocOps.block) valHeap curPtr 0 hEdgeLen (Nat.le_of_lt hIdxCsLt)
      have hDropEdge : edgePtrs.drop idx = (edgePtrs[idx]'hIdxEdgeLt) :: edgePtrs.drop (idx + 1) :=
        List.drop_eq_getElem_cons hIdxEdgeLt
      have hDropCs : cs.drop idx = (cs[idx]'hIdxCsLt) :: cs.drop (idx + 1) :=
        List.drop_eq_getElem_cons hIdxCsLt
      rw [hChSplit, hDropEdge, hDropCs, btreeChildrenOwnKV_cons, show (0 + idx : Nat) = idx from Nat.zero_add idx]
      rw [btreeFrameOwnKV_eq_hdr_body]
      have hEsApp : es.take idx ++ es.drop idx = es := List.take_append_drop idx es
      have hEdgesApp : edgePtrs.take idx ++ (edgePtrs[idx]'hIdxEdgeLt) :: edgePtrs.drop (idx + 1) = edgePtrs := by
        rw [← hDropEdge]; exact List.take_append_drop idx edgePtrs
      have hTakeIdxLen : (es.take idx).length = idx := List.length_take_of_le hidx
      refine Entails.trans (by sep_perm : _ ⊢
        (BTreeParentHdrAt btreeLayout24x32 curPtr curP curI ∗
         (allocOps.block curPtr 728 ∗
          ptsTo (curPtr + 0x168#64) .full keysBs.flatten ∗
          ptsToUninit (curPtr + BitVec.ofNat 64 (360 + 24 * es.length)) (24 * (BTREE_CAPACITY - es.length)) ∗
          ptsTo curPtr .full valsBs.flatten ∗
          ptsToUninit (curPtr + BitVec.ofNat 64 (0 + 32 * es.length)) (32 * (BTREE_CAPACITY - es.length)) ∗
          ptsToU16 (curPtr + 0x272#64) .full (BitVec.ofNat 16 es.length) ∗
          ptsToUninit (curPtr + 0x274#64) 4 ∗
          ptsTo (curPtr + 0x278#64) .full (edgePtrs.map AsmCore.leBytes64).flatten ∗
          ptsToUninit (curPtr + BitVec.ofNat 64 (632 + 8 * edgePtrs.length)) (8 * (BTREE_MAX_EDGES - edgePtrs.length)) ∗
          HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) keysBs (es.map Prod.fst) ∗
          HeapElemsOwn valHeap valsBs (es.map Prod.snd) ∗
          BTreeChildrenOwnKV allocOps.block btreeLayout24x32
            (rustStringKeyHeap strDeallocOps.block) valHeap curPtr 0 (edgePtrs.take idx) (cs.take idx) ∗
          BTreeChildrenOwnKV allocOps.block btreeLayout24x32
            (rustStringKeyHeap strDeallocOps.block) valHeap curPtr (idx + 1) (edgePtrs.drop (idx + 1)) (cs.drop (idx + 1)))) ∗
        BTreeNodeOwnKV allocOps.block btreeLayout24x32
          (rustStringKeyHeap strDeallocOps.block) valHeap (edgePtrs[idx]'hIdxEdgeLt) curPtr (some idx) (cs[idx]'hIdxCsLt)) ?_
      refine sepConj_mono_left _ (sepConj_mono_right _ ?_)
      unfold BTreeFrameBodyKV
      dsimp only [fPtr, BTreeZipPtrFrame.holeIdx]
      simp only [hEsApp, hEdgesApp, hTakeIdxLen]
      refine Entails.trans ?_ (sepExists_intro _ valsBs)
      refine Entails.trans ?_ (sepExists_intro _ keysBs)
      refine pure_sepConj_intro_left ?_ ?_
      · simp [List.length_take, List.length_drop]; omega
      · refine Entails.trans (by sep_perm : _ ⊢
          allocOps.block curPtr 728 ∗
          (ptsTo (curPtr + 0x168#64) .full keysBs.flatten ∗
           ptsToUninit (curPtr + BitVec.ofNat 64 (360 + 24 * es.length)) (24 * (BTREE_CAPACITY - es.length)) ∗
           ptsTo curPtr .full valsBs.flatten ∗
           ptsToUninit (curPtr + BitVec.ofNat 64 (0 + 32 * es.length)) (32 * (BTREE_CAPACITY - es.length)) ∗
           ptsToU16 (curPtr + 0x272#64) .full (BitVec.ofNat 16 es.length) ∗
           ptsToUninit (curPtr + 0x274#64) 4) ∗
          (ptsTo (curPtr + 0x278#64) .full (edgePtrs.map AsmCore.leBytes64).flatten ∗
           ptsToUninit (curPtr + BitVec.ofNat 64 (632 + 8 * edgePtrs.length)) (8 * (BTREE_MAX_EDGES - edgePtrs.length))) ∗
          HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) keysBs (es.map Prod.fst) ∗
          HeapElemsOwn valHeap valsBs (es.map Prod.snd) ∗
          BTreeChildrenOwnKV allocOps.block btreeLayout24x32
            (rustStringKeyHeap strDeallocOps.block) valHeap curPtr 0 (edgePtrs.take idx) (cs.take idx) ∗
          BTreeChildrenOwnKV allocOps.block btreeLayout24x32
            (rustStringKeyHeap strDeallocOps.block) valHeap curPtr (idx + 1) (edgePtrs.drop (idx + 1)) (cs.drop (idx + 1))) ?_
        refine sepConj_mono_right _ (sepConj_mono ?_ (sepConj_mono ?_ Entails.rfl))
        · unfold BTreeRawNodeSlotsAt
          simp only [btreeLayout24x32_lenPtr, btreeLayout24x32_leafPadOwn]
          simp only [btreeLayout24x32, BitVec.add_zero]
          refine pure_sepConj_intro_left ⟨hcNe, hcMod, hcVa632, hcCap, hKeysLen, hKeysAll, hValsLen, hValsAll⟩ ?_
          sep_perm
        · unfold BTreeRawEdgesSlotsAt
          simp only [btreeLayout24x32_internalPadOwn]
          simp only [btreeLayout24x32]
          refine pure_sepConj_intro_left ⟨hcVa728, hEdgeCap⟩ ?_
          sep_perm
    have hSegCons :
        (BTreeFrameOwnKV allocOps.block btreeLayout24x32
           (rustStringKeyHeap strDeallocOps.block) valHeap curP curI (edgePtrs[idx]'hIdxEdgeLt) fPtr ∗
         BTreeZipSegOwnKV allocOps.block btreeLayout24x32
           (rustStringKeyHeap strDeallocOps.block) valHeap curPtr curP curI rootPtr 0#64 none z) ⊢
        BTreeZipSegOwnKV allocOps.block btreeLayout24x32
          (rustStringKeyHeap strDeallocOps.block) valHeap
          (edgePtrs[idx]'hIdxEdgeLt) curPtr (some idx) rootPtr 0#64 none (fPtr :: z) := by
      rw [btreeZipSegOwnKV_cons]
      refine Entails.trans ?_ (sepExists_intro _ curP)
      refine Entails.trans ?_ (sepExists_intro _ curI)
      have hHoleEq : fPtr.holeIdx = idx := by simp [fPtr, BTreeZipPtrFrame.holeIdx, List.length_take, hidx]
      exact pure_sepConj_intro_left ⟨rfl, by rw [hHoleEq]⟩ Entails.rfl
    have hReEdges :
        (ptsTo (curPtr + 0x278#64) .full ((edgePtrs.map AsmCore.leBytes64).take idx).flatten ∗
         ptsToU64 ((curPtr + 0x278#64) + BitVec.ofNat 64 (8 * idx)) .full (edgePtrs[idx]'hIdxEdgeLt) ∗
         ptsTo ((curPtr + 0x278#64) + BitVec.ofNat 64 (8 * (idx + 1))) .full
           ((edgePtrs.map AsmCore.leBytes64).drop (idx + 1)).flatten) =
        ptsTo (curPtr + 0x278#64) .full (edgePtrs.map AsmCore.leBytes64).flatten := by
      rw [hEdgeSplit, hEdgeSlotEq]
    refine Entails.trans (by
      rw [← hReEdges]
      sep_perm : _ ⊢
      (BTreeParentHdrAt btreeLayout24x32 curPtr curP curI ∗
       allocOps.block curPtr 728 ∗
       ptsTo (curPtr + 0x168#64) .full keysBs.flatten ∗
       ptsToUninit (curPtr + BitVec.ofNat 64 (360 + 24 * es.length)) (24 * (BTREE_CAPACITY - es.length)) ∗
       ptsTo curPtr .full valsBs.flatten ∗
       ptsToUninit (curPtr + BitVec.ofNat 64 (0 + 32 * es.length)) (32 * (BTREE_CAPACITY - es.length)) ∗
       ptsToU16 (curPtr + 0x272#64) .full (BitVec.ofNat 16 es.length) ∗
       ptsToUninit (curPtr + 0x274#64) 4 ∗
       ptsTo (curPtr + 0x278#64) .full (edgePtrs.map AsmCore.leBytes64).flatten ∗
       ptsToUninit (curPtr + BitVec.ofNat 64 (632 + 8 * edgePtrs.length)) (8 * (BTREE_MAX_EDGES - edgePtrs.length)) ∗
       HeapElemsOwn (rustStringKeyHeap strDeallocOps.block) keysBs (es.map Prod.fst) ∗
       HeapElemsOwn valHeap valsBs (es.map Prod.snd) ∗
       BTreeChildrenOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap curPtr 0 edgePtrs cs) ∗
      (BTreeZipSegOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap curPtr curP curI rootPtr 0#64 none z ∗
       ins24Frame (ab 0) none none none (some mapPtr) (some valPtr) (some sretPtr)
         none none none none none none none none none none none none ∗
       ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
       ptsTo keyPtr .full keyBs ∗ rustStringKeyHeap strDeallocOps.block keyBs k ∗
       ptsTo valPtr .full newValBs ∗ valHeap newValBs vNew ∗
       ptsToUninit sretPtr 32 ∗ allocOps.pool b0)) ?_
    refine Entails.trans (sepConj_mono_left _ hNodeBack) ?_
    refine Entails.trans (by sep_perm : _ ⊢
      (BTreeFrameOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap curP curI (edgePtrs[idx]'hIdxEdgeLt) fPtr ∗
       BTreeZipSegOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap curPtr curP curI rootPtr 0#64 none z) ∗
      (ins24Frame (ab 0) none none none (some mapPtr) (some valPtr) (some sretPtr)
         none none none none none none none none none none none none ∗
       ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
       BTreeNodeOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap (edgePtrs[idx]'hIdxEdgeLt) curPtr (some idx) (cs[idx]'hIdxCsLt) ∗
       ptsTo keyPtr .full keyBs ∗ rustStringKeyHeap strDeallocOps.block keyBs k ∗
       ptsTo valPtr .full newValBs ∗ valHeap newValBs vNew ∗
       ptsToUninit sretPtr 32 ∗ allocOps.pool b0)) ?_
    refine Entails.trans (sepConj_mono_left _ hSegCons) ?_
    refine Entails.trans (by sep_perm)
      (ih (fPtr :: z) (edgePtrs[idx]'hIdxEdgeLt) curPtr (some idx) (cs[idx]'hIdxCsLt)
        (by simp; omega)
        (by simp only [List.map_cons, hfPureEq]; exact hLenZ')
        (by simp only [List.map_cons, hfPureEq]; exact hHeightZ')
        (by simpa using hcLen')
        hcH' hPlugNew
        (by simp only [List.map_cons, hfPureEq]; exact hLeftLt')
        (by simp only [List.map_cons, hfPureEq]; exact hRightGt'))

/-- Full tree descent loop (`blk 2`..`blk 9`) ending in either duplicate-key overwrite (`blk 10`..`13` → `18`)
    or missing-key leaf arrival (`blk 20`). -/
theorem descent_loop_wp {V B : Type} {onExit : ProcessOutcome → Prop}
    {pl plCanon : LinkPlacement}
    (allocOps : BTreeAllocOps B onExit pl)
    (strDeallocOps : BTreeStrDeallocOps B onExit pl)
    (memcmpOps : BTreeMemcmpOps onExit pl)
    (valHeap : List (BitVec 8) → V → SepProp)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (mapPtr keyPtr keyBufPtr valPtr sretPtr rootPtr : BitVec 64)
    (h : Nat) (t : BTreeNode (List (BitVec 8)) V)
    (k : List (BitVec 8)) (vNew : V)
    (keyBs newValBs : List (BitVec 8)) (b0 : B)
    (hPoolEq : strDeallocOps.pool = allocOps.pool)
    (hAb : (ab 0).toNat + 256 ≤ 2 ^ 64)
    (hmap : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 24 ≤ 2 ^ 64)
    (hKeyLen : keyBs.length = 24) (hNewValLen : newValBs.length = 32)
    (hKeyBufPtr : AsmCore.word64OfBytesLE keyBs 8 = keyBufPtr)
    (hInv : BTreeInv lexBytesOrder true h t)
    (hSizeLt : t.size < 2 ^ 63)
    (hpost : (|==> (midAllocaRes arm64V4Arch.logic btreeMap24x32Insert_l2.allocas ab ∗
      btreeMap24x32InsertPost allocOps strDeallocOps valHeap
        mapPtr keyPtr valPtr sretPtr (.root h t) k vNew b0)) ⊢ post [])
    (hLeaf : ∀ (z : List (BTreeZipPtrFrame (List (BitVec 8)) V))
        (leafPtr leafP : BitVec 64) (leafI : Option Nat)
        (es : List (List (BitVec 8) × V)) (idx : Nat),
      z.length = h →
      BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure) →
      BTreeZipper.HeightWf 0 (z.map BTreeZipPtrFrame.toPure) →
      (if z.isEmpty then BTreeLenWf true (.leaf es) else BTreeLenWf false (.leaf es)) →
      BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) (.leaf es) = t →
      (∀ p ∈ BTreeZipper.leftToList (z.map BTreeZipPtrFrame.toPure), lexBytesOrder.lt p.1 k) →
      (∀ p ∈ BTreeZipper.rightToList (z.map BTreeZipPtrFrame.toPure), lexBytesOrder.lt k p.1) →
      idx ≤ es.length →
      (∀ p ∈ es.take idx, lexBytesOrder.lt p.1 k) →
      (∀ (hlt : idx < es.length), lexBytesOrder.lt k (es[idx]'hlt).1) →
      (ins24Frame (ab 0) none none none (some mapPtr) (some valPtr) (some sretPtr)
         none none none none none none none none none none none none ∗
       ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
       BTreeZipSegOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap leafPtr leafP leafI rootPtr 0#64 none z ∗
       BTreeNodeOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap leafPtr leafP leafI (.leaf es) ∗
       ptsTo keyPtr .full keyBs ∗ rustStringKeyHeap strDeallocOps.block keyBs k ∗
       ptsTo valPtr .full newValBs ∗ valHeap newValBs vNew ∗
       ptsToUninit sretPtr 32 ∗ allocOps.pool b0) ⊢
        (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 20
          [.int .w64 keyPtr, .int .w64 keyBufPtr, .int .w64 (ab 0 + 256#64),
           .int .w64 leafPtr, .int .w64 (BitVec.ofNat 64 k.length),
           .int .w64 (BitVec.ofNat 64 idx), .int .w64 (BitVec.ofNat 64 es.length)]) :
    ∀ (remH : Nat) (z : List (BTreeZipPtrFrame (List (BitVec 8)) V))
      (curPtr curP : BitVec 64) (curI : Option Nat) (cur : BTreeNode (List (BitVec 8)) V),
      remH + z.length = h →
      BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure) →
      BTreeZipper.HeightWf remH (z.map BTreeZipPtrFrame.toPure) →
      (if z.isEmpty then BTreeLenWf true cur else BTreeLenWf false cur) →
      BTreeHeightWf remH cur →
      BTreeZipper.plug (z.map BTreeZipPtrFrame.toPure) cur = t →
      (∀ p ∈ BTreeZipper.leftToList (z.map BTreeZipPtrFrame.toPure), lexBytesOrder.lt p.1 k) →
      (∀ p ∈ BTreeZipper.rightToList (z.map BTreeZipPtrFrame.toPure), lexBytesOrder.lt k p.1) →
      (ins24Frame (ab 0) none none none (some mapPtr) (some valPtr) (some sretPtr)
         none none none none none none none none none none none none ∗
       ptsToU64 mapPtr .full rootPtr ∗
       ptsToU64 (mapPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (mapPtr + 16#64) .full (BitVec.ofNat 64 t.size) ∗
       BTreeZipSegOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap curPtr curP curI rootPtr 0#64 none z ∗
       BTreeNodeOwnKV allocOps.block btreeLayout24x32
         (rustStringKeyHeap strDeallocOps.block) valHeap curPtr curP curI cur ∗
       ptsTo keyPtr .full keyBs ∗ rustStringKeyHeap strDeallocOps.block keyBs k ∗
       ptsTo valPtr .full newValBs ∗ valHeap newValBs vNew ∗
       ptsToUninit sretPtr 32 ∗ allocOps.pool b0) ⊢
        (ins24Ctx onExit allocOps strDeallocOps memcmpOps plCanon cfg ab post).wpBlk 2
          [.int .w64 keyPtr, .int .w64 keyBufPtr, .int .w64 (ab 0 + 256#64),
           .int .w64 curPtr, .int .w64 (BitVec.ofNat 64 remH),
           .int .w64 (BitVec.ofNat 64 k.length)] := by
  intro remH
  induction remH with
  | zero =>
    intro z curPtr curP curI cur hRemEq hLenZ hHeightZ hCurLen hCurH hPlug hLeftLt hRightGt
    cases cur with
    | internal es cs => exact False.elim (btreeHeightWf_zero_internal hCurH)
    | leaf es =>
      exact descent_leaf_case_wp allocOps strDeallocOps memcmpOps valHeap cfg ab post
        mapPtr keyPtr keyBufPtr valPtr sretPtr rootPtr curPtr curP curI h t es z k vNew
        keyBs newValBs b0 hPoolEq hAb hmap hKeyLen hNewValLen hKeyBufPtr hInv
        hLenZ hHeightZ hCurLen hPlug (by omega) hpost
        (fun idx hidx hPre hPost =>
          hLeaf z curPtr curP curI es idx (by omega) hLenZ hHeightZ hCurLen hPlug
            hLeftLt hRightGt hidx hPre hPost)
  | succ remH' ih =>
    intro z curPtr curP curI cur hRemEq hLenZ hHeightZ hCurLen hCurH hPlug hLeftLt hRightGt
    cases cur with
    | leaf es => exact False.elim (btreeHeightWf_succ_leaf hCurH)
    | internal es cs =>
      exact descent_internal_case_wp allocOps strDeallocOps memcmpOps valHeap cfg ab post
        mapPtr keyPtr keyBufPtr valPtr sretPtr rootPtr curPtr curP curI h remH' t es cs z k vNew
        keyBs newValBs b0 hPoolEq hAb hmap hKeyLen hNewValLen hKeyBufPtr hInv hSizeLt
        hRemEq hLenZ hHeightZ hCurLen hCurH hPlug hLeftLt hRightGt hpost ih

end

end VerifiedLibraries.RustStd.BTreeMap
