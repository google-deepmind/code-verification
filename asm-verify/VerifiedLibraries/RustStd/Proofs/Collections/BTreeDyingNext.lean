/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeSetDefs
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeSetAtoms
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeTemplates
import ProofLib.Arm64.V5
import ProofLib.Arm64.IPM
import VerifiedLibraries.RustStd.Generated.Collections.BTreeDyingNextUsizeDecomp

/-!
# Verified `alloc::collections::btree::map::IntoIter<usize, SetValZST>::dying_next`

Proves functional correctness and memory safety for the canonical 125-instruction (`500` B)
AArch64 `IntoIter<usize, SetValZST>::dying_next(x0 = iterPtr, x8 = outPtr)` (`sret` 24 B)
using ProofLib V5 Tier-0 `MidProg` over arbitrary `BTreeDeallocOps` and concrete relocation
targets, and bridges directly to `BTreeTemplates.btreeDyingNextStepSpec` and
`BTreeTemplates.btree_set_drop_template_atom_ok`.

## Public Exports (`VerifiedLibraries.RustStd.Collections`)
- `btreeDyingNextUsizeSpec` / `btreeDyingNextUsizeCallSpec`: `AbiSpec` and V2 `CallSpec` (`sret1`).
- `btreeDyingIterPoolInv` / `btreeDyingDonePoolInv`: pool-threaded dying-iterator invariants.
- `btree_dying_next_usize_atom_ok`: `AbiCallOk` against `btreeDyingNextUsizeSpec`
  (accepting arbitrary `AtomVeneersLoaded atom pl`).
- `btree_dying_next_usize_atom_ok_no_veneers`: convenience wrapper for veneer-free static links.
- `btree_dying_next_usize_fnSpecAt`: V2 `FnSpecAt` against `btreeDyingNextUsizeCallSpec`.
- `btree_dying_next_usize_step_ok`: `AbiCallOk` matching `BTreeTemplates.btreeDyingNextStepSpec`.
- `btree_set_usize_thin_drop_bundled_ok`: turnkey composition of
  `BTreeTemplates.btree_set_drop_template_atom_ok` + `btree_dying_next_usize_step_ok`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Collections

open Arm64 Arm64.Obj Arm64.Process AsmCore.Process
open AtomSep AtomSep.ABI AtomSep.ABI.V2 AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Pure.BTree
open VerifiedLibraries.RustStd.Generated.Collections.BTreeDyingNextUsizeDecomp

/-! ## 1. Public Specifications & Pool-Threaded Invariants -/

public section

/-- `AbiSpec` for `IntoIter<usize, SetValZST>::dying_next(x0 = iterPtr, x8 = outPtr)`
    (`80`-byte stack frame + `deallocOps.deallocStackNeed`, `24`-byte `sret` output slot). -/
@[expose] def btreeDyingNextUsizeSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (iterPtr outPtr : BitVec 64) (rem : List (BitVec 64)) (b : B) : AbiSpec where
  stackNeed := 80 + deallocOps.deallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = iterPtr ∧ rb.x8 = outPtr⌝ ∗
    ptsToUninit outPtr 24 ∗
    RustBTreeDyingIterAt deallocOps.block iterPtr rem ∗
    deallocOps.pool b
  post := fun _ _ =>
    match rem with
    | [] =>
        ∃ₛ b' : B, ⌜BTreeFreeReach deallocOps.deallocStep b b'⌝ ∗
          RustBTreeDyingNextOutAt outPtr none ∗
          RustBTreeDyingIterDoneAt iterPtr ∗
          deallocOps.pool b'
    | _ :: rest =>
        ∃ₛ (nodePtr : BitVec 64) (height kvIdx : Nat) (b' : B),
          ⌜BTreeFreeReach deallocOps.deallocStep b b'⌝ ∗
          RustBTreeDyingNextOutAt outPtr (some (nodePtr, height, kvIdx)) ∗
          RustBTreeDyingIterAt deallocOps.block iterPtr rest ∗
          deallocOps.pool b'

#derive_abi_frames btreeDyingNextUsizeSpec

/-- V2 `CallSpec` (`sret1`: `x8 = outPtr`, `x0 = iterPtr`) for `btreeDyingNextUsizeSpec`. -/
@[expose] def btreeDyingNextUsizeCallSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (iterPtr outPtr : BitVec 64) (rem : List (BitVec 64)) (b : B) : CallSpec :=
  CallSpec.sret1 (80 + deallocOps.deallocStackNeed)
    (pre := fun x8 x0 =>
      ⌜x0 = iterPtr ∧ x8 = outPtr⌝ ∗
      ptsToUninit outPtr 24 ∗
      RustBTreeDyingIterAt deallocOps.block iterPtr rem ∗
      deallocOps.pool b)
    (post := fun _ _ =>
      (btreeDyingNextUsizeSpec deallocOps iterPtr outPtr rem b).post default default)

/-- Existentially pool-threaded dying-iterator invariant matching `BTreeTemplates.btreeDyingNextStepSpec`
    (wrapping `|==>` so `rustBTreeIntoIterInitAt_to_dyingIterAt` plugs directly into `hinit`). -/
@[expose] def btreeDyingIterPoolInv {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (b0 : B) (iterPtr : BitVec 64) (rem : List (BitVec 64)) : SepProp :=
  |==> (∃ₛ b : B, ⌜BTreeFreeReach deallocOps.deallocStep b0 b⌝ ∗
    RustBTreeDyingIterAt deallocOps.block iterPtr rem ∗ deallocOps.pool b)

/-- Pool state reachable from `b0` after zero or more B-tree node deallocations. -/
@[expose] def btreeDyingDonePoolInv {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (b0 : B) : SepProp :=
  ∃ₛ b' : B, ⌜BTreeFreeReach deallocOps.deallocStep b0 b'⌝ ∗ deallocOps.pool b'

end

/-! ## 2. Decompiler ABI, Pure Algebra, & Disjointness Helpers -/

private theorem dyingNext_cc_eq : btreeDyingNextUsize_cc = aapcs64Sret 1 := by decide
private theorem dyingNext_cc0_eq :
    btreeDyingNextUsize_ccTable.lookup 0 = some (aapcs64Sret 1) := by decide
private theorem dyingNext_cc1_eq :
    btreeDyingNextUsize_ccTable.lookup 1 = some (aapcs64CallConv 3 0 0 0 false) := by decide
private theorem dyingNext_canonId_eq :
    btreeDyingNextUsizeCanonAtom.id = btreeDyingNextUsizeCanonId := rfl
private theorem dyingNext_frameSize_eq :
    btreeDyingNextUsize_hints.frameSize = 80 := rfl

/-- Pigeonhole bound for duplicate-free lists of bounded natural numbers. -/
private theorem nodup_length_le_of_lt :
    ∀ (N : Nat) (xs : List Nat), xs.Nodup → (∀ x ∈ xs, x < N) → xs.length ≤ N
  | 0, [], _, _ => by simp
  | 0, x :: _, _, hlt => by have := hlt x (List.mem_cons_self ..); omega
  | N + 1, xs, hnd, hlt => by
      have hfilter_nd : (xs.filter (· != N)).Nodup := hnd.filter _
      have hfilter_lt : ∀ x ∈ xs.filter (· != N), x < N := by
        intro x hx
        rcases List.mem_filter.mp hx with ⟨hmem, hne⟩
        have hlt1 := hlt x hmem
        simp only [bne_iff_ne, ne_eq] at hne
        omega
      have ih := nodup_length_le_of_lt N (xs.filter (· != N)) hfilter_nd hfilter_lt
      have hcount : ∀ (ys : List Nat), ys.Nodup → ys.length ≤ (ys.filter (· != N)).length + 1 := by
        intro ys
        induction ys with
        | nil => intro _; simp
        | cons y rest ihy =>
            intro hndy
            rw [List.nodup_cons] at hndy
            by_cases hy : y = N
            · subst hy
              have hnotmem : ∀ z ∈ rest, (z != y) = true := fun z hz => by
                simp only [bne_iff_ne, ne_eq]
                exact fun heq => hndy.1 (heq ▸ hz)
              have hfilt : rest.filter (· != y) = rest := List.filter_eq_self.mpr hnotmem
              simp [hfilt]
            · have hne : (y != N) = true := by simp [hy]
              simp only [List.filter_cons, hne, ↓reduceIte, List.length_cons]
              have := ihy hndy.2
              omega
      have hc := hcount xs hnd
      omega

private theorem dyingFrame_nodePtr_ptsToU64 (block : BitVec 64 → Nat → SepProp)
    (parentPtr : BitVec 64) (parentIdx? : Option Nat) (curChildPtr : BitVec 64)
    (f : BTreeDyingPtrFrame) :
    RustBTreeDyingFrameAt block parentPtr parentIdx? curChildPtr f ⊢
      ⌜f.nodePtr ≠ 0#64⌝ ∗ ptsTo f.nodePtr .full (leBytes64 parentPtr) := by
  unfold RustBTreeDyingFrameAt
  dsimp only []
  rw [btreeNodeDataAt_usize_eq]
  refine pure_sepConj_elim_left fun _ => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    (⌜f.nodePtr ≠ 0#64 ∧ f.nodePtr.toNat % 8 = 0 ∧ f.nodePtr.toNat + 104 ≤ 2 ^ 64 ∧
      ((f.prevKeys ++ f.remKeys).map (·, ())).length ≤ BTREE_CAPACITY⌝ ∗
     ptsToU64 f.nodePtr .full parentPtr) ∗ _) ?_
  refine Entails.trans (sepConj_elim_left _ _) ?_
  refine pure_sepConj_elim_left fun h => ?_
  exact pure_sepConj_intro_left h.1 Entails.rfl

private theorem dyingStack_extract_mem (block : BitVec 64 → Nat → SepProp) :
    ∀ (curChildPtr : BitVec 64) (stack : List BTreeDyingPtrFrame) (f : BTreeDyingPtrFrame),
      f ∈ stack →
      RustBTreeDyingStackAt block curChildPtr stack ⊢
        ⌜f.nodePtr ≠ 0#64⌝ ∗ ∃ₛ p : BitVec 64, ptsTo f.nodePtr .full (leBytes64 p)
  | _, [], _, hmem => by cases hmem
  | curChildPtr, g :: rest, f, hmem => by
      simp only [RustBTreeDyingStackAt]
      rcases List.mem_cons.mp hmem with rfl | hrest
      · refine Entails.trans (sepConj_elim_left _ _) ?_
        refine Entails.trans (dyingFrame_nodePtr_ptsToU64 block _ _ curChildPtr f) ?_
        exact sepConj_mono_right _
          (sepExists_intro (fun p => ptsTo f.nodePtr .full (leBytes64 p)) (dyingStackParent rest))
      · refine Entails.trans (sepConj_elim_right _ _) ?_
        exact dyingStack_extract_mem block g.nodePtr rest f hrest

private theorem dyingStack_not_nodup_false (block : BitVec 64 → Nat → SepProp) :
    ∀ (curChildPtr : BitVec 64) (stack : List BTreeDyingPtrFrame),
      ¬ (stack.map BTreeDyingPtrFrame.nodePtr).Nodup →
      RustBTreeDyingStackAt block curChildPtr stack ⊢ ⌜False⌝
  | _, [], hnd => False.elim (hnd List.nodup_nil)
  | curChildPtr, g :: rest, hnd => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [RustBTreeDyingStackAt]
      by_cases hmem : g.nodePtr ∈ rest.map BTreeDyingPtrFrame.nodePtr
      · rcases List.mem_map.mp hmem with ⟨f, hfMem, hfEq⟩
        refine Entails.trans
          (sepConj_mono (dyingFrame_nodePtr_ptsToU64 block _ _ curChildPtr g)
            (dyingStack_extract_mem block g.nodePtr rest f hfMem)) ?_
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo g.nodePtr .full (leBytes64 (dyingStackParent rest)) ∗
            (∃ₛ p : BitVec 64, ptsTo f.nodePtr .full (leBytes64 p))) ∗ _) ?_
        refine Entails.trans (sepConj_elim_left _ _) ?_
        rw [sepExists_sepConj_right]
        refine sepExists_elim fun p => ?_
        rw [hfEq]
        exact ptsTo_disjoint_full (by simp) (by simp)
      · have hrest : ¬ (rest.map BTreeDyingPtrFrame.nodePtr).Nodup := fun hr => hnd ⟨hmem, hr⟩
        exact Entails.trans (sepConj_elim_right _ _)
          (dyingStack_not_nodup_false block g.nodePtr rest hrest)

private theorem list_nodup_map_on {α β : Type} {f : α → β} :
    ∀ {xs : List α}, (∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) → xs.Nodup → (xs.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: rest, hinj, hnd => by
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, list_nodup_map_on (fun a ha b hb =>
        hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) hnd.2⟩
      rcases List.mem_map.mp hmem with ⟨y, hy, hyEq⟩
      have hxy := hinj y (List.mem_cons_of_mem _ hy) x (List.mem_cons_self ..) hyEq
      exact hnd.1 (hxy ▸ hy)

/-- Every live `RustBTreeDyingStackAt` has length strictly less than `2^64` (since each ancestor
    node owns a disjoint non-null `8`-byte header slot in the 64-bit address space). -/
private theorem dyingStack_length_lt (block : BitVec 64 → Nat → SepProp)
    (curChildPtr : BitVec 64) (stack : List BTreeDyingPtrFrame) :
    RustBTreeDyingStackAt block curChildPtr stack ⊢
      ⌜stack.length < 2 ^ 64⌝ ∗ RustBTreeDyingStackAt block curChildPtr stack := by
  by_cases hnd : (stack.map BTreeDyingPtrFrame.nodePtr).Nodup
  · by_cases hnz : ∀ f ∈ stack, f.nodePtr ≠ 0#64
    · have hndNat : (stack.map fun f => f.nodePtr.toNat - 1).Nodup := by
        have hmap : stack.map (fun f => f.nodePtr.toNat - 1) =
            (stack.map BTreeDyingPtrFrame.nodePtr).map (fun p => p.toNat - 1) := by
          simp [List.map_map]
        rw [hmap]
        have hinj : ∀ a ∈ stack.map BTreeDyingPtrFrame.nodePtr,
            ∀ b ∈ stack.map BTreeDyingPtrFrame.nodePtr,
              a.toNat - 1 = b.toNat - 1 → a = b := by
          intro a ha b hb heq
          rcases List.mem_map.mp ha with ⟨fa, hfa, rfl⟩
          rcases List.mem_map.mp hb with ⟨fb, hfb, rfl⟩
          have ha0 : 0 < fa.nodePtr.toNat := by
            have := hnz fa hfa
            have hne : fa.nodePtr.toNat ≠ 0 := fun h0 => this (BitVec.eq_of_toNat_eq (by simpa using h0))
            omega
          have hb0 : 0 < fb.nodePtr.toNat := by
            have := hnz fb hfb
            have hne : fb.nodePtr.toNat ≠ 0 := fun h0 => this (BitVec.eq_of_toNat_eq (by simpa using h0))
            omega
          exact BitVec.eq_of_toNat_eq (by omega)
        exact list_nodup_map_on hinj hnd
      have hlt : ∀ x ∈ stack.map (fun f => f.nodePtr.toNat - 1), x < 2 ^ 64 - 1 := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨f, hf, rfl⟩
        have hpos : 0 < f.nodePtr.toNat := by
          have := hnz f hf
          have hne : f.nodePtr.toNat ≠ 0 := fun h0 => this (BitVec.eq_of_toNat_eq (by simpa using h0))
          omega
        have hlt64 : f.nodePtr.toNat < 2 ^ 64 := f.nodePtr.isLt
        omega
      have hlen := nodup_length_le_of_lt (2 ^ 64 - 1) _ hndNat hlt
      simp only [List.length_map] at hlen
      exact pure_sepConj_intro_left (by omega) Entails.rfl
    · have hex : ∃ f ∈ stack, f.nodePtr = 0#64 := by
        rcases Classical.not_forall.mp hnz with ⟨f, hf⟩
        rcases Classical.not_imp.mp hf with ⟨hmem, hne⟩
        exact ⟨f, hmem, Classical.not_not.mp hne⟩
      rcases hex with ⟨f, hf, hf0⟩
      refine Entails.trans (dyingStack_extract_mem block curChildPtr stack f hf) ?_
      exact pure_sepConj_elim_left fun hne => False.elim (hne hf0)
  · exact Entails.trans (dyingStack_not_nodup_false block curChildPtr stack hnd)
      (pure_elim False.elim)

private theorem dyingFrame_remToList_nil_iff (f : BTreeDyingPtrFrame)
    (hlen : f.remChildren.length = f.remKeys.length) :
    f.remToList = [] ↔ f.remKeys = [] := by
  unfold BTreeDyingPtrFrame.remToList
  cases hk : f.remKeys with
  | nil =>
      cases hc : f.remChildren with
      | nil => simp [interleaveEntries]
      | cons _ _ => rw [hk, hc] at hlen; simp at hlen
  | cons k ks =>
      simp [interleaveEntries]

private theorem dyingFrame_remToList_cons (f : BTreeDyingPtrFrame)
    (k : BitVec 64) (ks : List (BitVec 64))
    (c : BTreeNode (BitVec 64) Unit) (cs : List (BTreeNode (BitVec 64) Unit))
    (hk : f.remKeys = k :: ks) (hc : f.remChildren = c :: cs)
    (curChildPtr : BitVec 64) (cps : List (BitVec 64)) :
    f.remToList =
      k :: (c.toList.map Prod.fst ++
        ({ nodePtr := f.nodePtr
           prevKeys := f.prevKeys ++ [k]
           remKeys := ks
           prevChildPtrs := f.prevChildPtrs ++ [curChildPtr]
           remChildPtrs := cps
           remChildren := cs : BTreeDyingPtrFrame }).remToList) := by
  simp only [BTreeDyingPtrFrame.remToList, hk, hc, List.map_cons, interleaveEntries,
    List.nil_append]
  cases ks with
  | nil =>
      cases cs with
      | nil => simp [interleaveEntries]
      | cons _ _ => simp [interleaveEntries]
  | cons k2 ks2 =>
      simp [interleaveEntries]

private theorem btreeNode_internal_toList_head (es : List (BitVec 64 × Unit))
    (c0 : BTreeNode (BitVec 64) Unit) (cs : List (BTreeNode (BitVec 64) Unit)) :
    (BTreeNode.internal es (c0 :: cs)).toList.map Prod.fst =
      c0.toList.map Prod.fst ++
        (interleaveEntries es ([] :: cs.map BTreeNode.toList)).map Prod.fst := by
  simp only [BTreeNode.toList_internal, List.map_cons]
  have h := interleaveEntries_split_hole [] es [] c0.toList (cs.map BTreeNode.toList) rfl
  simp only [List.nil_append, interleaveEntries] at h
  rw [h, List.map_append]

private theorem btreeNode_internal_toList_nil {es : List (BitVec 64 × Unit)}
    {cs : List (BTreeNode (BitVec 64) Unit)}
    (hlen : cs.length = es.length + 1)
    (hnil : (BTreeNode.internal es cs).toList.map Prod.fst = []) :
    es = [] ∧ ∃ c0, cs = [c0] ∧ c0.toList.map Prod.fst = [] := by
  cases cs with
  | nil => simp at hlen
  | cons c0 rest =>
      cases es with
      | nil =>
          cases rest with
          | nil =>
              simp only [BTreeNode.toList_internal, List.map_cons, List.map_nil,
                interleaveEntries] at hnil
              exact ⟨rfl, c0, rfl, hnil⟩
          | cons _ _ => simp at hlen
      | cons e es' =>
          simp only [BTreeNode.toList_internal, List.map_cons, interleaveEntries,
            List.map_append] at hnil
          simp at hnil

private theorem abiCallOk_conseq_bupd {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec spec' : AbiSpec} {flavor : AbiFlavor}
    (hok : AbiCallOk onExit entry ctx spec flavor)
    (hneed : spec.stackNeed ≤ spec'.stackNeed)
    (hpre : ∀ rb, spec'.pre rb ⊢ |==> spec.pre rb)
    (hpost : ∀ rb rb', spec.post rb rb' ⊢ |==> spec'.post rb rb') :
    AbiCallOk onExit entry ctx spec' flavor := by
  refine AbiCallOk.def_iff.mpr fun rb cap hsp hle => ?_
  refine Reaches.bupd_in_pre (Pre := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap)
    (by sep_perm) (hpre rb) ?_
  refine Reaches.mono_pre (by sep_perm) ?_
  refine Reaches.bupd_post ?_
  refine Reaches.mono_post (fun pc' => ?_) (AbiCallOk.def_iff.mp hok rb cap hsp (Nat.le_trans hneed hle))
  refine Entails.trans
    (sepConj_mono_right (⌜pc' = rb.x30⌝)
      (sepExists_mono (Ψ := fun rb' =>
        |==> (⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb.sp cap ∗ spec'.post rb rb')) fun rb' => ?_)) ?_
  · refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb rb')))) ?_
    exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_l _ _)))
      (Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) (bupd_frame_l _ _))
  · exact Entails.trans (sepConj_mono_right _ (bupd_sepExists _)) (bupd_frame_l _ _)

/-! ## 3. Pool-Reachable `dealloc` Wrapper for V5 `MidProg` -/

private def deallocReachAbiSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl) (b0 : B) : AbiSpec where
  stackNeed := deallocOps.deallocStackNeed
  pre := fun rb =>
    ∃ₛ (ptr : BitVec 64) (sz : Nat),
      ⌜rb.x0 = ptr ∧ rb.x1 = BitVec.ofNat 64 sz ∧ rb.x2 = 8#64 ∧ 8 ≤ sz⌝ ∗
      ptsToUninit ptr sz ∗ deallocOps.block ptr sz ∗ btreeDyingDonePoolInv deallocOps b0
  post := fun _ _ => btreeDyingDonePoolInv deallocOps b0

private theorem deallocReach_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (deallocOps : BTreeDeallocOps B onExit pl) (hctx : ctx ⊢ deallocOps.Ctx) (b0 : B) :
    AbiCallOk onExit (pl.symAddr deallocOps.deallocSym) ctx (deallocReachAbiSpec deallocOps b0) := by
  refine AbiCallOk.def_iff.mpr fun rb cap hsp hle => ?_
  dsimp only [deallocReachAbiSpec, btreeDyingDonePoolInv]
  have hpull :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (∃ₛ (ptr : BitVec 64) (sz : Nat),
          ⌜rb.x0 = ptr ∧ rb.x1 = BitVec.ofNat 64 sz ∧ rb.x2 = 8#64 ∧ 8 ≤ sz⌝ ∗
          ptsToUninit ptr sz ∗ deallocOps.block ptr sz ∗
          ∃ₛ b : B, ⌜BTreeFreeReach deallocOps.deallocStep b0 b⌝ ∗ deallocOps.pool b)) ⊢
      (∃ₛ (ptr : BitVec 64) (sz : Nat) (b : B),
        ⌜rb.x0 = ptr ∧ rb.x1 = BitVec.ofNat 64 sz ∧ rb.x2 = 8#64 ∧ 8 ≤ sz ∧
          BTreeFreeReach deallocOps.deallocStep b0 b⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          ptsToUninit ptr sz ∗ deallocOps.block ptr sz ∗ deallocOps.pool b)) := by
    simp only [sepExists_sepConj_right]
    refine sepExists_mono fun ptr => sepExists_mono fun sz => sepExists_mono fun b => ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜rb.x0 = ptr ∧ rb.x1 = BitVec.ofNat 64 sz ∧ rb.x2 = 8#64 ∧ 8 ≤ sz⌝ ∗
      ⌜BTreeFreeReach deallocOps.deallocStep b0 b⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsToUninit ptr sz ∗ deallocOps.block ptr sz ∗ deallocOps.pool b)) ?_
    refine pure_sepConj_elim_left fun h1 => pure_sepConj_elim_left fun h2 => ?_
    exact pure_sepConj_intro_left ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2⟩ Entails.rfl
  refine Reaches.mono_pre hpull ?_
  refine Reaches.exists_left fun ptr => Reaches.exists_left fun sz =>
    Reaches.exists_left fun b => Reaches.pure_left fun ⟨hx0, hx1, hx2, hsz, hreach⟩ => ?_
  have hcall := AbiCallOk.def_iff.mp (deallocOps.rust_dealloc_ok b ptr sz hsz) rb cap hsp hle
  refine Reaches.mono_pre ?_ (Reaches.mono_post (fun pc' => ?_) hcall)
  · refine sepConj_mono hctx (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    dsimp only [btreeDeallocSpec]
    exact pure_sepConj_intro_left ⟨hx0, hx1, hx2⟩ Entails.rfl
  · refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine sepExists_elim fun b' => pure_sepConj_elim_left fun hstep => ?_
    refine Entails.trans ?_ (sepExists_intro _ b')
    exact pure_sepConj_intro_left (BTreeFreeReach.trans hreach (.single hstep)) Entails.rfl

/-! ## 3b. Node Open, Focus, & Reclaim Helpers -/

private theorem dyingLeaf_reclaim_104 (block : BitVec 64 → Nat → SepProp)
    (leafPtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (entries : List (BitVec 64 × Unit)) :
    RustBTreeLeafAt block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
      leafPtr parentPtr parentIdx? entries ⊢
      |==> (block leafPtr 104 ∗ ptsToUninit leafPtr 104) := by
  rw [rustBTreeLeafAt_usize_eq]
  exact Entails.trans (sepConj_mono_right _ (btreeNodeDataAt_usize_reclaim leafPtr parentPtr parentIdx? entries))
    (bupd_frame_l _ _)

private theorem dyingFrame_reclaim_200 (block : BitVec 64 → Nat → SepProp)
    (parentPtr : BitVec 64) (parentIdx? : Option Nat) (curChildPtr : BitVec 64)
    (f : BTreeDyingPtrFrame) (hrem : f.remChildren = []) :
    RustBTreeDyingFrameAt block parentPtr parentIdx? curChildPtr f ⊢
      |==> (block f.nodePtr 200 ∗ ptsToUninit f.nodePtr 200) := by
  unfold RustBTreeDyingFrameAt
  dsimp only []
  refine pure_sepConj_elim_left fun ⟨hpLen, hrLen, hrkLen, _⟩ => ?_
  have hrcNil : f.remChildPtrs = [] := List.eq_nil_of_length_eq_zero (by rw [hrLen, hrem]; rfl)
  have hrkNil : f.remKeys = [] := List.eq_nil_of_length_eq_zero (by rw [← hrkLen, hrem]; rfl)
  rw [hrem, hrcNil, rustBTreeChildrenAt_nil, sepConj_emp]
  have hdataCap :
      BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        f.nodePtr parentPtr parentIdx? ((f.prevKeys ++ f.remKeys).map (·, ())) ⊢
        ⌜(f.prevKeys ++ f.remKeys).length ≤ BTREE_CAPACITY⌝ ∗
        BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          f.nodePtr parentPtr parentIdx? ((f.prevKeys ++ f.remKeys).map (·, ())) := by
    rw [btreeNodeDataAt_usize_eq]
    refine pure_sepConj_elim_left fun h => ?_
    have hle : (f.prevKeys ++ f.remKeys).length ≤ BTREE_CAPACITY := by simpa using h.2.2.2
    exact pure_sepConj_intro_left hle (pure_sepConj_intro_left h Entails.rfl)
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hdataCap)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜(f.prevKeys ++ f.remKeys).length ≤ BTREE_CAPACITY⌝ ∗
      (block f.nodePtr 200 ∗
       (BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          f.nodePtr parentPtr parentIdx? ((f.prevKeys ++ f.remKeys).map (·, ())) ∗
        ptsTo (f.nodePtr + 104#64) .full (usizeListBytes (f.prevChildPtrs ++ [curChildPtr])) ∗
        ptsToUninit (f.nodePtr + BitVec.ofNat 64 (104 + 8 * (f.prevChildPtrs ++ [curChildPtr]).length))
          (8 * (BTREE_MAX_EDGES - (f.prevChildPtrs ++ [curChildPtr]).length))))) ?_
  refine pure_sepConj_elim_left fun hle => ?_
  have hedgeLe : (f.prevChildPtrs ++ [curChildPtr]).length ≤ BTREE_MAX_EDGES := by
    simp only [hrkNil, List.append_nil, List.length_append, List.length_cons, List.length_nil] at hle ⊢
    simp only [BTREE_CAPACITY, BTREE_MAX_EDGES, BTREE_B] at hle ⊢
    omega
  exact Entails.trans
    (sepConj_mono_right _
      (btreeInternalData_usize_reclaim f.nodePtr parentPtr parentIdx? _ _ hedgeLe))
    (bupd_frame_l _ _)

private theorem ptsToUninit_24_split_8_16 (p : BitVec 64) :
    ptsToUninit p 24 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 16) :=
  ptsToUninit_split p 8 16 (by decide)

private theorem ptsToUninit_24_split_3x8 (p : BitVec 64) :
    ptsToUninit p 24 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) := by
  have h1 := ptsToUninit_split p 8 16 (by decide)
  have h2 : ptsToUninit (p + 8#64) 16 = (ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) := by
    simpa [BitVec.add_assoc] using ptsToUninit_split (p + 8#64) 8 8 (by decide)
  rw [h1, h2]

private theorem ptsToU64_triple_reclaim (p v1 v2 v3 : BitVec 64) :
    (ptsToU64 (p + 8#64) .full v1 ∗ ptsToU64 (p + 16#64) .full v2 ∗ ptsToU64 (p + 24#64) .full v3) ⊢
      |==> ptsToUninit (p + 8#64) 24 := by
  refine Entails.trans
    (bupd_pair (AtomSep.ptsToU64_to_uninit (p + 8#64) v1)
      (bupd_pair (AtomSep.ptsToU64_to_uninit (p + 16#64) v2)
        (AtomSep.ptsToU64_to_uninit (p + 24#64) v3))) (bupd_mono ?_)
  have h := ptsToUninit_24_split_3x8 (p + 8#64)
  have ha1 : p + 8#64 + 8#64 = p + 16#64 := by bv_omega
  have ha2 : p + 8#64 + 16#64 = p + 24#64 := by bv_omega
  rw [ha1, ha2] at h
  rw [h]; sep_perm

private theorem ptsToU64_pair_reclaim_16 (p v1 v2 : BitVec 64) :
    (ptsToU64 (p + 8#64) .full v1 ∗ ptsToU64 (p + 16#64) .full v2) ⊢
      |==> ptsToUninit (p + 8#64) 16 := by
  refine Entails.trans
    (bupd_pair (AtomSep.ptsToU64_to_uninit (p + 8#64) v1)
      (AtomSep.ptsToU64_to_uninit (p + 16#64) v2)) (bupd_mono ?_)
  have h : ptsToUninit (p + 8#64) 16 = (ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) := by
    simpa [BitVec.add_assoc] using ptsToUninit_split (p + 8#64) 8 8 (by decide)
  rw [h]; exact Entails.rfl

private theorem dyingIter_to_poolReach {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl) (b0 : B) :
    deallocOps.pool b0 ⊢ btreeDyingDonePoolInv deallocOps b0 := by
  unfold btreeDyingDonePoolInv
  refine Entails.trans ?_ (sepExists_intro _ b0)
  exact pure_sepConj_intro_left (BTreeFreeReach.refl b0) Entails.rfl

private theorem list_unit_map_fst (es : List (BitVec 64 × Unit)) :
    (es.map Prod.fst).map (·, ()) = es := by
  induction es with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k, ⟨⟩⟩
      simp [ih]

private theorem ptsTo_usizeListBytes_cons (p x : BitVec 64) (xs : List (BitVec 64))
    (h264 : 8 * (xs.length + 1) ≤ 2 ^ 64) :
    ptsTo p .full (usizeListBytes (x :: xs)) =
      (ptsTo p .full (leBytes64 x) ∗ ptsTo (p + 8#64) .full (usizeListBytes xs)) := by
  have h8 : (leBytes64 x).length = 8 := by simp
  rw [usizeListBytes_cons, ptsTo_append (by simp only [h8, usizeListBytes_length]; omega)]
  rw [h8]

private theorem ptsTo_usizeListBytes_focus (p : BitVec 64)
    (pre : List (BitVec 64)) (x : BitVec 64) (suf : List (BitVec 64))
    (h264 : 8 * (pre.length + 1 + suf.length) ≤ 2 ^ 64) :
    ptsTo p .full (usizeListBytes (pre ++ x :: suf)) =
      (ptsTo p .full (usizeListBytes pre) ∗
       ptsTo (p + BitVec.ofNat 64 (8 * pre.length)) .full (leBytes64 x) ∗
       ptsTo (p + BitVec.ofNat 64 (8 * pre.length) + 8#64) .full (usizeListBytes suf)) := by
  rw [usizeListBytes_append,
    ptsTo_append (by simp only [usizeListBytes_length, List.length_cons]; omega),
    usizeListBytes_length, ptsTo_usizeListBytes_cons _ _ _ (by omega)]

private theorem dyingFrame_extract_pure (block : BitVec 64 → Nat → SepProp)
    (parentPtr : BitVec 64) (parentIdx? : Option Nat) (curChildPtr : BitVec 64)
    (f : BTreeDyingPtrFrame) :
    RustBTreeDyingFrameAt block parentPtr parentIdx? curChildPtr f ⊢
      ⌜f.nodePtr ≠ 0#64 ∧ f.prevChildPtrs.length = f.prevKeys.length ∧
        f.remChildPtrs.length = f.remChildren.length ∧
        f.remChildren.length = f.remKeys.length ∧
        (f.prevKeys ++ f.remKeys).length ≤ BTREE_CAPACITY⌝ ∗
      RustBTreeDyingFrameAt block parentPtr parentIdx? curChildPtr f := by
  unfold RustBTreeDyingFrameAt
  dsimp only []
  refine pure_sepConj_elim_left fun h1 => ?_
  have hdata :
      BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
        f.nodePtr parentPtr parentIdx? ((f.prevKeys ++ f.remKeys).map (·, ())) ⊢
        ⌜f.nodePtr ≠ 0#64 ∧ (f.prevKeys ++ f.remKeys).length ≤ BTREE_CAPACITY⌝ ∗
        BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
          f.nodePtr parentPtr parentIdx? ((f.prevKeys ++ f.remKeys).map (·, ())) := by
    rw [btreeNodeDataAt_usize_eq]
    refine pure_sepConj_elim_left fun h => ?_
    exact pure_sepConj_intro_left ⟨h.1, by simpa using h.2.2.2⟩ (pure_sepConj_intro_left h Entails.rfl)
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hdata)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜f.nodePtr ≠ 0#64 ∧ (f.prevKeys ++ f.remKeys).length ≤ BTREE_CAPACITY⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨hne, hle⟩ => ?_
  refine pure_sepConj_intro_left ⟨hne, h1.1, h1.2.1, h1.2.2.1, hle⟩ ?_
  exact pure_sepConj_intro_left h1 (by sep_perm)

private theorem dyingStack_remChildren_nil_of_flatMap_nil (block : BitVec 64 → Nat → SepProp) :
    ∀ (curChildPtr : BitVec 64) (stack : List BTreeDyingPtrFrame),
      stack.flatMap BTreeDyingPtrFrame.remToList = [] →
      RustBTreeDyingStackAt block curChildPtr stack ⊢
        ⌜∀ g ∈ stack, g.remChildren = []⌝ ∗ RustBTreeDyingStackAt block curChildPtr stack
  | _, [], _ => pure_sepConj_intro_left (fun _ hg => by cases hg) Entails.rfl
  | curChildPtr, f :: rest, hflat => by
      simp only [List.flatMap_cons, List.append_eq_nil_iff] at hflat
      simp only [RustBTreeDyingStackAt]
      refine Entails.trans
        (sepConj_mono (dyingFrame_extract_pure block _ _ curChildPtr f)
          (dyingStack_remChildren_nil_of_flatMap_nil block f.nodePtr rest hflat.2)) ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜f.nodePtr ≠ 0#64 ∧ f.prevChildPtrs.length = f.prevKeys.length ∧
          f.remChildPtrs.length = f.remChildren.length ∧
          f.remChildren.length = f.remKeys.length ∧
          (f.prevKeys ++ f.remKeys).length ≤ BTREE_CAPACITY⌝ ∗
        ⌜∀ g ∈ rest, g.remChildren = []⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun hf => pure_sepConj_elim_left fun hrest => ?_
      have hfk : f.remKeys = [] := (dyingFrame_remToList_nil_iff f hf.2.2.2.1).mp hflat.1
      have hfc : f.remChildren = [] := List.eq_nil_of_length_eq_zero (by rw [hf.2.2.2.1, hfk]; rfl)
      refine pure_sepConj_intro_left (fun g hg => ?_) (by sep_perm)
      rcases List.mem_cons.mp hg with rfl | hmem
      · exact hfc
      · exact hrest g hmem

private theorem btreeNodeDataAt_usize_bounds (ptr parentPtr : BitVec 64)
    (parentIdx? : Option Nat) (entries : List (BitVec 64 × Unit)) :
    BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) ptr parentPtr parentIdx? entries ⊢
      ⌜ptr ≠ 0#64 ∧ entries.length ≤ BTREE_CAPACITY⌝ ∗
      BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) ptr parentPtr parentIdx? entries := by
  rw [btreeNodeDataAt_usize_eq]
  refine pure_sepConj_elim_left fun h => ?_
  exact pure_sepConj_intro_left ⟨h.1, h.2.2.2⟩ (pure_sepConj_intro_left h Entails.rfl)

private def parentIdxSlot (p : BitVec 64) : Option Nat → SepProp
  | none => ptsToUninit (p + 96#64) 2
  | some idx => ptsToU16 (p + 96#64) .full (BitVec.ofNat 16 idx)

private theorem btreeNodeDataAt_usize_open (ptr parentPtr : BitVec 64)
    (parentIdx? : Option Nat) (entries : List (BitVec 64 × Unit)) :
    BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) ptr parentPtr parentIdx? entries ⊢
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 8 = 0 ∧ ptr.toNat + 104 ≤ 2 ^ 64 ∧
        entries.length ≤ BTREE_CAPACITY⌝ ∗
      ptsToU64 ptr .full parentPtr ∗
      parentIdxSlot ptr parentIdx? ∗
      ptsToU16 (ptr + 98#64) .full (BitVec.ofNat 16 entries.length) ∗
      ptsToUninit (ptr + 100#64) 4 ∗
      ptsTo (ptr + 8#64) .full (usizeListBytes (entries.map Prod.fst)) ∗
      ptsToUninit (ptr + BitVec.ofNat 64 (8 + 8 * entries.length))
        (8 * (BTREE_CAPACITY - entries.length)) := by
  rw [btreeNodeDataAt_usize_eq]
  cases parentIdx? with
  | none =>
      refine pure_sepConj_elim_left fun h => pure_sepConj_intro_left h ?_
      dsimp only [parentIdxSlot]; sep_perm
  | some idx =>
      refine pure_sepConj_elim_left fun h => pure_sepConj_intro_left h ?_
      dsimp only [parentIdxSlot]; sep_perm

private theorem btreeNodeDataAt_usize_fold (ptr parentPtr : BitVec 64)
    (parentIdx? : Option Nat) (entries : List (BitVec 64 × Unit))
    (h1 : ptr ≠ 0#64) (h2 : ptr.toNat % 8 = 0) (h3 : ptr.toNat + 104 ≤ 2 ^ 64)
    (h4 : entries.length ≤ BTREE_CAPACITY) :
    (ptsToU64 ptr .full parentPtr ∗
     parentIdxSlot ptr parentIdx? ∗
     ptsToU16 (ptr + 98#64) .full (BitVec.ofNat 16 entries.length) ∗
     ptsToUninit (ptr + 100#64) 4 ∗
     ptsTo (ptr + 8#64) .full (usizeListBytes (entries.map Prod.fst)) ∗
     ptsToUninit (ptr + BitVec.ofNat 64 (8 + 8 * entries.length))
       (8 * (BTREE_CAPACITY - entries.length))) ⊢
      BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) ptr parentPtr parentIdx? entries := by
  rw [btreeNodeDataAt_usize_eq]
  cases parentIdx? with
  | none =>
      dsimp only [parentIdxSlot]
      exact pure_sepConj_intro_left ⟨h1, h2, h3, h4⟩ (by sep_perm)
  | some idx =>
      dsimp only [parentIdxSlot]
      exact pure_sepConj_intro_left ⟨h1, h2, h3, h4⟩ (by sep_perm)

/-! ## 4. Core Tier-0 `MidProg` Verification -/

private theorem btreeDyingNextUsize_core_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (deallocOps : BTreeDeallocOps B onExit pl)
    (target : BTreeDeallocTarget) (atom : CodeAtom)
    (hcode : ctx ⊢ CodeAtomLoaded btreeDyingNextUsizeCanonAtom
      (pullPlacementBTree pl btreeDyingNextUsizeCanonAtom atom target.symMap))
    (hven : ctx ⊢ AtomLiveVeneersLoaded btreeDyingNextUsizeCanonAtom btreeDyingNextUsize_hints
      (pullPlacementBTree pl btreeDyingNextUsizeCanonAtom atom target.symMap))
    (hdealloc_ctx : ctx ⊢ deallocOps.Ctx)
    (hdealloc_tgt : pl.resolveTarget target.dealloc 0 = pl.symAddr deallocOps.deallocSym)
    (iterPtr outPtr : BitVec 64) (rem : List (BitVec 64)) (b0 : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeDyingNextUsizeSpec deallocOps iterPtr outPtr rem b0) := by
  let pl' := pullPlacementBTree pl btreeDyingNextUsizeCanonAtom atom target.symMap
  let deallocAddr := pl.symAddr deallocOps.deallocSym
  let cDealloc : Arm64ExtCallee onExit ctx btreeDyingNextUsize_ccTable .sysv :=
    Arm64ExtCallee.ofAbiCallOk 0 1 3 0 deallocAddr
      (abiSpec := deallocReachAbiSpec deallocOps b0)
      (fun xs =>
        match xs with
        | [ptr, szBv, alignBv] =>
            ∃ₛ sz : Nat, ⌜szBv = BitVec.ofNat 64 sz ∧ alignBv = 8#64 ∧ 8 ≤ sz⌝ ∗
              ptsToUninit ptr sz ∗ deallocOps.block ptr sz ∗ btreeDyingDonePoolInv deallocOps b0
        | _ => ⌜False⌝)
      (fun _ _ => btreeDyingDonePoolInv deallocOps b0)
      (fun rb => by
        dsimp only [aapcs64GprVals, deallocReachAbiSpec]
        refine sepExists_elim fun sz => pure_sepConj_elim_left fun ⟨h1, h2, h3⟩ => ?_
        refine Entails.trans ?_ (sepExists_intro _ rb.x0)
        refine Entails.trans ?_ (sepExists_intro _ sz)
        exact pure_sepConj_intro_left ⟨rfl, h1, h2, h3⟩ Entails.rfl)
      (fun _ _ => Entails.rfl)
      (deallocReach_ok deallocOps hdealloc_ctx b0)
      dyingNext_cc1_eq
  let callees : List (Arm64ExtCallee onExit ctx btreeDyingNextUsize_ccTable .sysv) := [cDealloc]
  let postCore : SepProp :=
    (btreeDyingNextUsizeSpec deallocOps iterPtr outPtr rem b0).post default default
  have hBupd : AbiCallOk onExit (pl.atomAddr atom.id) ctx
      { (btreeDyingNextUsizeSpec deallocOps iterPtr outPtr rem b0) with
        post := fun _ _ => |==> postCore } := by
    refine abiCallOk_of_midFn_ext_sret 1 0 1 btreeDyingNextUsize_l2 callees
      (80 + deallocOps.deallocStackNeed)
      (fun sretPtr xs =>
        ⌜sretPtr = outPtr ∧ xs = [iterPtr]⌝ ∗
        ptsToUninit outPtr 24 ∗
        RustBTreeDyingIterAt deallocOps.block iterPtr rem ∗
        deallocOps.pool b0)
      (fun _ _ => |==> postCore)
      (fun rb => by
        dsimp only [btreeDyingNextUsizeSpec, aapcs64GprVals]
        refine pure_sepConj_elim_left fun ⟨hx0, hx8⟩ => ?_
        exact pure_sepConj_intro_left ⟨hx8, by simp [hx0]⟩ Entails.rfl)
      (fun _ _ => Entails.rfl)
      (fun envCtx _ _ _ hEnvCalls => by
        have hLower := btreeDyingNextUsize_lowerSoundWith_liveVeneers onExit pl' ctx envCtx
          deallocOps.deallocStackNeed
          (fun d => Arm64ExtCallee.stackOf 1 (80 + deallocOps.deallocStackNeed) callees d.sym)
          hcode hven
          (by
            intro d hd
            simp only [btreeDyingNextUsize_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl
            simp [Arm64ExtCallee.stackOf, callees, cDealloc, Arm64ExtCallee.ofAbiCallOk,
              deallocReachAbiSpec])
          (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
            intro d hd
            simp only [btreeDyingNextUsize_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl
            refine ⟨rfl, by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
            have hsymEq : ("__ruststd_btree_dealloc" : String) = btreeSymDealloc := rfl
            rw [hsymEq, pullPlacementBTree_resolveTarget_dealloc]
            simp only [BTreeDeallocTarget.symMap, beq_self_eq_true, ↓reduceIte,
              Arm64ExtCallee.symAddrOf, callees, cDealloc, Arm64ExtCallee.ofAbiCallOk, deallocAddr]
            exact hdealloc_tgt))
        rw [pullPlacementBTree_atomAddr_self, dyingNext_cc_eq, dyingNext_frameSize_eq] at hLower
        exact hLower)
      (fun sretPtr xs _ => by
        match xs with
        | [x0] =>
            refine Entails.trans (by sep_perm : _ ⊢
              ⌜sretPtr = outPtr ∧ [x0] = [iterPtr]⌝ ∗
                (ctx ∗ ptsToUninit outPtr 24 ∗
                  RustBTreeDyingIterAt deallocOps.block iterPtr rem ∗ deallocOps.pool b0)) ?_
            refine pure_sepConj_elim_left fun ⟨hsret, hx0⟩ => ?_
            injection hx0 with hx0; subst sretPtr; subst x0
            prog_inline
            intro ab _
            let prog := Arm64ExtCallee.progOf 1 0 btreeDyingNextUsize_l2
              (FrameChunksAbLayout 80 btreeDyingNextUsize_hints.chunks)
            let ext := Arm64ExtCallee.envCtxOf 1 (pl.atomAddr atom.id) callees
            let arch := progArch arm64V4Arch .erased prog ext { tlsBase := 0#64 } (fun o _ => onExit o)
            have hDeallocCall : ∀ {argVars : List VarId} {rest : List Op} {env : List Val}
                {k : List Val → SepProp} {Pre F curOwn : SepProp}
                {curPtr szBv : BitVec 64} {sz : Nat},
                envGetList env argVars = [Val.int .w64 curPtr, Val.int .w64 szBv, Val.int .w64 8#64] →
                szBv = BitVec.ofNat 64 sz → 8 ≤ sz →
                (Pre ⊢ curOwn ∗ btreeDyingDonePoolInv deallocOps b0 ∗ F) →
                (curOwn ⊢ |==> (deallocOps.block curPtr sz ∗ ptsToUninit curPtr sz)) →
                ((btreeDyingDonePoolInv deallocOps b0 ∗ F) ⊢
                  wpOps arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) rest env k) →
                Pre ⊢ wpOps arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
                  (.call 0 1 argVars :: rest) env k := by
              intro argVars rest env k Pre F curOwn curPtr szBv sz hArgs hSz h8 hPull hCur hCont
              refine wpProgOps_call_ext_bupd (A := arm64V4Arch) (P := prog) (ext := ext) (sym := 0) (cc := 1)
                (spec := cDealloc.spec) (F := F)
                (by dsimp only [prog, Arm64ExtCallee.progOf]; rw [MidProg.lookup_add_ne _ _ (by decide), MidProg.lookup_empty])
                (by
                  change (Arm64ExtCallee.envCtxOf 1 (pl.atomAddr atom.id) callees).calls 0 1 cDealloc.spec
                  dsimp only [Arm64ExtCallee.envCtxOf, callees, List.foldr,
                    ProofLib.Arm64.V4.Arm64EnvCtx.withCall]
                  exact Or.inl ⟨rfl, rfl, rfl⟩) ?_ ?_
              · rw [hArgs]
                refine Entails.trans hPull ?_
                refine Entails.trans (bupd_pair hCur (bupd_intro _)) (bupd_mono ?_)
                refine Entails.trans (by sep_perm : _ ⊢
                  (ptsToUninit curPtr sz ∗ deallocOps.block curPtr sz ∗
                    btreeDyingDonePoolInv deallocOps b0) ∗ F) ?_
                refine sepConj_mono_left _ ?_
                change _ ⊢ matchGprList 3 [Val.int .w64 curPtr, Val.int .w64 szBv, Val.int .w64 8#64]
                  (fun xs => match xs with
                    | [ptr, szBv, alignBv] =>
                        ∃ₛ sz : Nat, ⌜szBv = BitVec.ofNat 64 sz ∧ alignBv = 8#64 ∧ 8 ≤ sz⌝ ∗
                          ptsToUninit ptr sz ∗ deallocOps.block ptr sz ∗ btreeDyingDonePoolInv deallocOps b0
                    | _ => ⌜False⌝)
                dsimp only [matchGprList]
                refine Entails.trans ?_ (sepExists_intro _ sz)
                exact pure_sepConj_intro_left ⟨hSz, rfl, h8⟩ Entails.rfl
              · intro rets
                rw [hArgs]
                change (matchGprList 3 [Val.int .w64 curPtr, Val.int .w64 szBv, Val.int .w64 8#64]
                    (fun _ => matchGprList 0 rets fun _ => btreeDyingDonePoolInv deallocOps b0) ∗ F) ⊢ _
                cases rets with
                | cons _ _ =>
                    dsimp only [matchGprList]
                    exact pure_sepConj_elim_left False.elim
                | nil =>
                    dsimp only [matchGprList, List.reverse_nil, List.nil_append]
                    exact hCont
            refine Entails.trans (sepConj_elim_right _ _) ?_
            refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (dyingIter_to_poolReach deallocOps b0))) ?_
            refine Entails.trans (by sep_perm : _ ⊢
              RustBTreeDyingIterAt deallocOps.block iterPtr rem ∗
              (ptsToUninit outPtr 24 ∗ btreeDyingDonePoolInv deallocOps b0)) ?_
            unfold RustBTreeDyingIterAt
            rw [sepOr_sepConj_left]
            refine sepOr_elim ?_ ?_
            · -- Path 1: already exhausted (`rem = []`, `RustBTreeDyingIterDoneAt iterPtr`)
              refine Entails.trans (by sep_perm : _ ⊢
                ⌜rem = []⌝ ∗ (RustBTreeDyingIterDoneAt iterPtr ∗ ptsToUninit outPtr 24 ∗
                  btreeDyingDonePoolInv deallocOps b0)) ?_
              refine pure_sepConj_elim_left fun hrem => ?_
              subst hrem
              unfold RustBTreeDyingIterDoneAt
              rw [sepConj_assoc]
              refine pure_sepConj_elim_left fun ⟨hne, hal, h72⟩ => ?_
              rw [ptsToUninit_24_split_3x8 (iterPtr + 8#64), ptsToUninit_24_split_8_16 outPtr]
              have ha1 : iterPtr + 8#64 + 8#64 = iterPtr + 16#64 := by bv_omega
              have ha2 : iterPtr + 8#64 + 16#64 = iterPtr + 24#64 := by bv_omega
              rw [ha1, ha2]
              prog_steps
              rename_i bs2 hlen2 bs1 hlen1 bs0 hlen0
              dsimp only [matchGprList, postCore, btreeDyingNextUsizeSpec, btreeDyingDonePoolInv,
                RustBTreeDyingNextOutAt, RustBTreeDyingIterDoneAt, Val.encodeLE, Val.as64]
              refine Entails.trans (by sep_perm : _ ⊢
                (ptsTo (iterPtr + 8#64) .full bs2 ∗ ptsTo (iterPtr + 16#64) .full bs1 ∗
                  ptsTo (iterPtr + 24#64) .full bs0) ∗
                (ptsTo outPtr .full (leBytes64 0#64) ∗ ptsToUninit (outPtr + 8#64) 16 ∗
                 ptsTo iterPtr .full (leBytes64 0#64) ∗ ptsToUninit (iterPtr + 32#64) 32 ∗
                 ptsToU64 (iterPtr + 64#64) .full 0#64 ∗
                 ∃ₛ b' : B, ⌜BTreeFreeReach deallocOps.deallocStep b0 b'⌝ ∗ deallocOps.pool b')) ?_
              refine Entails.trans
                (bupd_pair
                  (bupd_pair (ptsTo_uninit_of_full (iterPtr + 8#64) bs2)
                    (bupd_pair (ptsTo_uninit_of_full (iterPtr + 16#64) bs1)
                      (ptsTo_uninit_of_full (iterPtr + 24#64) bs0)))
                  (bupd_intro _)) (bupd_mono ?_)
              rw [hlen0, hlen1, hlen2]
              rw [ptsToUninit_24_split_3x8 (iterPtr + 8#64), ha1, ha2]
              refine Entails.trans (by sep_perm : _ ⊢
                (∃ₛ b' : B, ⌜BTreeFreeReach deallocOps.deallocStep b0 b'⌝ ∗ deallocOps.pool b') ∗ _) ?_
              rw [sepExists_sepConj_left]
              refine sepExists_mono fun b' => ?_
              refine Entails.trans (by sep_perm : _ ⊢
                ⌜BTreeFreeReach deallocOps.deallocStep b0 b'⌝ ∗ _) ?_
              refine pure_sepConj_elim_left fun hreach => ?_
              refine pure_sepConj_intro_left hreach ?_
              refine Entails.trans (by sep_perm : _ ⊢
                (ptsToU64 outPtr .full 0#64 ∗ ptsToUninit (outPtr + 8#64) 16) ∗
                (ptsToU64 iterPtr .full 0#64 ∗ (ptsToUninit (iterPtr + 8#64) 8 ∗
                  ptsToUninit (iterPtr + 16#64) 8 ∗ ptsToUninit (iterPtr + 24#64) 8) ∗
                  ptsToUninit (iterPtr + 32#64) 32 ∗ ptsToU64 (iterPtr + 64#64) .full 0#64) ∗
                deallocOps.pool b') ?_
              refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
              exact pure_sepConj_intro_left ⟨hne, hal, h72⟩ Entails.rfl
            · -- Path 2: non-done (unstepped root or stepped leaf)
              rw [sepConj_assoc]
              refine pure_sepConj_elim_left fun ⟨hne, hal, h72, hlenLt⟩ => ?_
              cases rem with
              | nil =>
                  simp only [List.length_nil]
                  rw [ptsToUninit_24_split_8_16 outPtr]
                  let blkWp := wpBlockTerm
                    (progArch arm64V4Arch .erased
                      (Arm64ExtCallee.progOf 1 0 btreeDyingNextUsize_l2
                        (FrameChunksAbLayout 80 btreeDyingNextUsize_hints.chunks))
                      (Arm64ExtCallee.envCtxOf 1 (pl.atomAddr atom.id) callees)
                      { tlsBase := 0#64 } (fun o _ => onExit o))
                    .erased (Arm64ExtCallee.envCtxOf 1 (pl.atomAddr atom.id) callees)
                    { tlsBase := 0#64 } btreeDyingNextUsize_l2 ab
                    (fun rets => matchGprList 0 rets fun _ => |==> postCore)
                    (fun rets => matchGprList 0 rets fun _ => |==> postCore)
                    (fun o _ => onExit o)
                  -- Helper: finish `postCore` for `rem = []` from any `F_iter ⊢ |==> Done`
                  have hFinishNil : ∀ (F_iter : SepProp),
                      (F_iter ⊢ |==> RustBTreeDyingIterDoneAt iterPtr) →
                      (F_iter ∗ ptsTo outPtr .full (leBytes64 0#64) ∗
                        ptsToUninit (outPtr + 8#64) 16 ∗ btreeDyingDonePoolInv deallocOps b0) ⊢
                        |==> postCore := fun F_iter hF => by
                    dsimp only [postCore, btreeDyingNextUsizeSpec, btreeDyingDonePoolInv,
                      RustBTreeDyingNextOutAt]
                    refine Entails.trans (bupd_pair hF (bupd_intro _)) (bupd_mono ?_)
                    refine Entails.trans (by sep_perm : _ ⊢
                      (∃ₛ b' : B, ⌜BTreeFreeReach deallocOps.deallocStep b0 b'⌝ ∗ deallocOps.pool b') ∗
                      ((ptsToU64 outPtr .full 0#64 ∗ ptsToUninit (outPtr + 8#64) 16) ∗
                       RustBTreeDyingIterDoneAt iterPtr)) ?_
                    rw [sepExists_sepConj_left]
                    refine sepExists_mono fun b' => ?_
                    refine Entails.trans (by sep_perm : _ ⊢
                      ⌜BTreeFreeReach deallocOps.deallocStep b0 b'⌝ ∗ _) ?_
                    refine pure_sepConj_elim_left fun hr => pure_sepConj_intro_left hr (by sep_perm)
                  -- Helper: `iterPtr` header written to `0` reclaims to `RustBTreeDyingIterDoneAt`
                  have hIterDone : ∀ (v1 v2 v3 : BitVec 64),
                      (ptsTo iterPtr .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
                       ptsToU64 (iterPtr + 8#64) .full v1 ∗
                       ptsToU64 (iterPtr + 16#64) .full v2 ∗
                       ptsToU64 (iterPtr + 24#64) .full v3 ∗
                       ptsToUninit (iterPtr + 32#64) 32 ∗
                       ptsToU64 (iterPtr + 64#64) .full 0#64) ⊢
                        |==> RustBTreeDyingIterDoneAt iterPtr := fun v1 v2 v3 => by
                    unfold RustBTreeDyingIterDoneAt
                    dsimp only [Val.encodeLE, Val.as64]
                    refine Entails.trans (by sep_perm : _ ⊢
                      (ptsToU64 (iterPtr + 8#64) .full v1 ∗
                       ptsToU64 (iterPtr + 16#64) .full v2 ∗
                       ptsToU64 (iterPtr + 24#64) .full v3) ∗
                      (ptsToU64 iterPtr .full 0#64 ∗
                       ptsToUninit (iterPtr + 32#64) 32 ∗
                       ptsToU64 (iterPtr + 64#64) .full 0#64)) ?_
                    refine Entails.trans
                      (bupd_pair (ptsToU64_triple_reclaim iterPtr v1 v2 v3) (bupd_intro _))
                      (bupd_mono ?_)
                    exact pure_sepConj_intro_left ⟨hne, hal, h72⟩ (by sep_perm)
                  -- Helper: Block 27 (`0x188`): dealloc final node at height `curH` and return `None`
                  have hBlk27 : ∀ (F_iter curOwn : SepProp) (curPtr : BitVec 64) (curH : Nat),
                      curH < 2 ^ 64 →
                      (F_iter ⊢ |==> RustBTreeDyingIterDoneAt iterPtr) →
                      (curOwn ⊢ |==> (deallocOps.block curPtr (if curH = 0 then 104 else 200) ∗
                        ptsToUninit curPtr (if curH = 0 then 104 else 200))) →
                      (F_iter ∗ curOwn ∗ ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 16 ∗
                        btreeDyingDonePoolInv deallocOps b0) ⊢
                        blkWp 27 [Val.int .w64 outPtr, Val.int .w64 curPtr,
                          Val.int .w64 (BitVec.ofNat 64 curH)] := by
                    intro F_iter curOwn curPtr curH hhLt hF hCur
                    dsimp only [blkWp]
                    prog_steps_block
                    have hSzEq :
                        (if (BitVec.ofNat 64 curH == 0#64) = true then 104#64 else 200#64) =
                          BitVec.ofNat 64 (if curH = 0 then 104 else 200) := by
                      cases curH with
                      | zero => rfl
                      | succ m =>
                          have hne0 : BitVec.ofNat 64 (m + 1) ≠ 0#64 := by
                            intro h0; have := congrArg BitVec.toNat h0
                            simp only [BitVec.toNat_ofNat] at this
                            rw [Nat.mod_eq_of_lt hhLt] at this; omega
                          simp [beq_eq_false_iff_ne.mpr hne0]
                    have hSz8 : 8 ≤ (if curH = 0 then 104 else 200) := by split <;> omega
                    refine hDeallocCall rfl hSzEq hSz8 (by sep_perm) hCur ?_
                    prog_steps
                    dsimp only [matchGprList, Val.encodeLE, Val.as64]
                    refine Entails.trans (by sep_perm : _ ⊢
                      F_iter ∗ ptsTo outPtr .full (leBytes64 0#64) ∗
                        ptsToUninit (outPtr + 8#64) 16 ∗ btreeDyingDonePoolInv deallocOps b0) ?_
                    exact hFinishNil F_iter hF
                  -- Helper: Block 26 (`0x164`) -> upward free loop over exhausted `stack`
                  have hBlk26 : ∀ (stack : List BTreeDyingPtrFrame) (f : BTreeDyingPtrFrame)
                      (F_iter curOwn : SepProp) (curPtr : BitVec 64) (curH : Nat),
                      curH + (f :: stack).length < 2 ^ 64 →
                      (∀ g ∈ f :: stack, g.remChildren = []) →
                      (F_iter ⊢ |==> RustBTreeDyingIterDoneAt iterPtr) →
                      (curOwn ⊢ |==> (deallocOps.block curPtr (if curH = 0 then 104 else 200) ∗
                        ptsToUninit curPtr (if curH = 0 then 104 else 200))) →
                      (F_iter ∗ curOwn ∗ RustBTreeDyingStackAt deallocOps.block curPtr (f :: stack) ∗
                        ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 16 ∗
                        btreeDyingDonePoolInv deallocOps b0) ⊢
                        blkWp 26 [Val.int .w64 curPtr, Val.int .w64 f.nodePtr, Val.int .w64 outPtr,
                          Val.int .w64 (BitVec.ofNat 64 curH), Val.int .w64 200#64, Val.int .w64 104#64] := by
                    intro stack
                    induction stack with
                    | nil =>
                        intro f F_iter curOwn curPtr curH hLenLt hEmpty hF hCur
                        dsimp only [blkWp]
                        prog_steps_block
                        have hSzEq :
                            (if (BitVec.ofNat 64 curH == 0#64) = true then 104#64 else 200#64) =
                              BitVec.ofNat 64 (if curH = 0 then 104 else 200) := by
                          cases curH with
                          | zero => rfl
                          | succ m =>
                              have hne0 : BitVec.ofNat 64 (m + 1) ≠ 0#64 := by
                                intro h0; have := congrArg BitVec.toNat h0
                                simp only [BitVec.toNat_ofNat] at this
                                rw [Nat.mod_eq_of_lt (by simp at hLenLt; omega)] at this; omega
                              simp [beq_eq_false_iff_ne.mpr hne0]
                        have hSz8 : 8 ≤ (if curH = 0 then 104 else 200) := by split <;> omega
                        refine hDeallocCall rfl hSzEq hSz8 (by sep_perm) hCur ?_
                        simp only [RustBTreeDyingStackAt, sepConj_emp, dyingStackParent, dyingStackParentIdx]
                        unfold RustBTreeDyingFrameAt
                        dsimp only []
                        rw [btreeNodeDataAt_usize_eq]
                        prog_steps_block
                        have hAdd : BitVec.ofNat 64 curH + 1#64 = BitVec.ofNat 64 (curH + 1) := by
                          rw [← BitVec.ofNat_add]
                        rw [hAdd]
                        have hRecl :
                            RustBTreeDyingFrameAt deallocOps.block 0#64 none curPtr f ⊢
                              |==> (deallocOps.block f.nodePtr (if curH + 1 = 0 then 104 else 200) ∗
                                ptsToUninit f.nodePtr (if curH + 1 = 0 then 104 else 200)) := by
                          simpa using dyingFrame_reclaim_200 deallocOps.block 0#64 none curPtr f
                            (hEmpty f (List.mem_cons_self ..))
                        refine Entails.trans ?_ (hBlk27 F_iter
                          (RustBTreeDyingFrameAt deallocOps.block 0#64 none curPtr f) f.nodePtr (curH + 1)
                          (by simp at hLenLt; omega) hF hRecl)
                        unfold RustBTreeDyingFrameAt; dsimp only []; rw [btreeNodeDataAt_usize_eq]
                        dsimp only []; sep_perm
                    | cons f2 rest ih =>
                        intro f F_iter curOwn curPtr curH hLenLt hEmpty hF hCur
                        dsimp only [blkWp]
                        prog_steps_block
                        have hSzEq :
                            (if (BitVec.ofNat 64 curH == 0#64) = true then 104#64 else 200#64) =
                              BitVec.ofNat 64 (if curH = 0 then 104 else 200) := by
                          cases curH with
                          | zero => rfl
                          | succ m =>
                              have hne0 : BitVec.ofNat 64 (m + 1) ≠ 0#64 := by
                                intro h0; have := congrArg BitVec.toNat h0
                                simp only [BitVec.toNat_ofNat] at this
                                rw [Nat.mod_eq_of_lt (by simp at hLenLt; omega)] at this; omega
                              simp [beq_eq_false_iff_ne.mpr hne0]
                        have hSz8 : 8 ≤ (if curH = 0 then 104 else 200) := by split <;> omega
                        refine hDeallocCall rfl hSzEq hSz8 (by sep_perm) hCur ?_
                        simp only [RustBTreeDyingStackAt, dyingStackParent, dyingStackParentIdx]
                        -- Extract `f2.nodePtr ≠ 0#64` before stepping the `cbnz`
                        refine Entails.trans (by sep_perm : _ ⊢
                          RustBTreeDyingFrameAt deallocOps.block (dyingStackParent rest)
                            (dyingStackParentIdx rest) f.nodePtr f2 ∗ _) ?_
                        refine Entails.trans (sepConj_mono_left _ (dyingFrame_extract_pure _ _ _ _ f2)) ?_
                        rw [sepConj_assoc]
                        refine pure_sepConj_elim_left fun ⟨hf2Ne, _⟩ => ?_
                        refine Entails.trans (by sep_perm : _ ⊢
                          RustBTreeDyingFrameAt deallocOps.block f2.nodePtr (some f2.curEdgeIdx) curPtr f ∗ _) ?_
                        unfold RustBTreeDyingFrameAt
                        dsimp only []
                        rw [btreeNodeDataAt_usize_eq]
                        prog_steps_block
                        have hbne : (f2.nodePtr != 0#64) = true := by
                          simp [bne_iff_ne, hf2Ne]
                        simp only [hbne, ↓reduceIte]
                        have hAdd : BitVec.ofNat 64 curH + 1#64 = BitVec.ofNat 64 (curH + 1) := by
                          rw [← BitVec.ofNat_add]
                        rw [hAdd]
                        have hRecl :
                            RustBTreeDyingFrameAt deallocOps.block f2.nodePtr (some f2.curEdgeIdx) curPtr f ⊢
                              |==> (deallocOps.block f.nodePtr (if curH + 1 = 0 then 104 else 200) ∗
                                ptsToUninit f.nodePtr (if curH + 1 = 0 then 104 else 200)) := by
                          simpa using dyingFrame_reclaim_200 deallocOps.block f2.nodePtr
                            (some f2.curEdgeIdx) curPtr f (hEmpty f (List.mem_cons_self ..))
                        have hFoldF :
                            (⌜f.prevChildPtrs.length = f.prevKeys.length ∧
                              f.remChildPtrs.length = f.remChildren.length ∧
                              f.remChildren.length = f.remKeys.length ∧
                              f.nodePtr.toNat + 200 ≤ 2 ^ 64⌝ ∗
                             deallocOps.block f.nodePtr 200 ∗
                             (⌜f.nodePtr ≠ 0#64 ∧ f.nodePtr.toNat % 8 = 0 ∧
                               f.nodePtr.toNat + 104 ≤ 2 ^ 64 ∧
                               ((f.prevKeys ++ f.remKeys).map (·, ())).length ≤ BTREE_CAPACITY⌝ ∗
                              (ptsToU64 f.nodePtr .full f2.nodePtr ∗
                               ptsToU16 (f.nodePtr + 96#64) .full (BitVec.ofNat 16 f2.curEdgeIdx) ∗
                               ptsToU16 (f.nodePtr + 98#64) .full
                                 (BitVec.ofNat 16 ((f.prevKeys ++ f.remKeys).map (·, ())).length) ∗
                               ptsToUninit (f.nodePtr + 100#64) 4) ∗
                              ptsTo (f.nodePtr + 8#64) .full
                                (usizeListBytes (((f.prevKeys ++ f.remKeys).map (·, ())).map Prod.fst)) ∗
                              ptsToUninit
                                (f.nodePtr + BitVec.ofNat 64 (8 + 8 * ((f.prevKeys ++ f.remKeys).map (·, ())).length))
                                (8 * (BTREE_CAPACITY - ((f.prevKeys ++ f.remKeys).map (·, ())).length))) ∗
                             ptsTo (f.nodePtr + 104#64) .full
                               (usizeListBytes (f.prevChildPtrs ++ curPtr :: f.remChildPtrs)) ∗
                             ptsToUninit
                               (f.nodePtr + BitVec.ofNat 64 (104 + 8 * (f.prevChildPtrs ++ curPtr :: f.remChildPtrs).length))
                               (8 * (BTREE_MAX_EDGES - (f.prevChildPtrs ++ curPtr :: f.remChildPtrs).length)) ∗
                             RustBTreeChildrenAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                               f.nodePtr (f.curEdgeIdx + 1) f.remChildPtrs f.remChildren) ⊢
                            RustBTreeDyingFrameAt deallocOps.block f2.nodePtr (some f2.curEdgeIdx) curPtr f := by
                          unfold RustBTreeDyingFrameAt; dsimp only []; rw [btreeNodeDataAt_usize_eq]
                          dsimp only []; sep_perm
                        refine Entails.trans ?_ (ih f2 F_iter
                          (RustBTreeDyingFrameAt deallocOps.block f2.nodePtr (some f2.curEdgeIdx) curPtr f)
                          f.nodePtr (curH + 1)
                          (by simp at hLenLt ⊢; omega)
                          (fun g hg => hEmpty g (List.mem_cons_of_mem _ hg)) hF hRecl)
                        simp only [RustBTreeDyingStackAt]
                        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ hFoldF))
                        unfold RustBTreeDyingFrameAt; dsimp only []; sep_perm
                  -- Helper: Block 25 (`0x158`) -> enters Block 26
                  have hBlk25 : ∀ (stack : List BTreeDyingPtrFrame) (f : BTreeDyingPtrFrame)
                      (F_iter curOwn : SepProp) (curPtr : BitVec 64) (curH : Nat),
                      curH + (f :: stack).length < 2 ^ 64 →
                      (∀ g ∈ f :: stack, g.remChildren = []) →
                      (F_iter ⊢ |==> RustBTreeDyingIterDoneAt iterPtr) →
                      (curOwn ⊢ |==> (deallocOps.block curPtr (if curH = 0 then 104 else 200) ∗
                        ptsToUninit curPtr (if curH = 0 then 104 else 200))) →
                      (F_iter ∗ curOwn ∗ RustBTreeDyingStackAt deallocOps.block curPtr (f :: stack) ∗
                        ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 16 ∗
                        btreeDyingDonePoolInv deallocOps b0) ⊢
                        blkWp 25 [Val.int .w64 f.nodePtr, Val.int .w64 outPtr,
                          Val.int .w64 curPtr, Val.int .w64 (BitVec.ofNat 64 curH)] := by
                    intro stack f F_iter curOwn curPtr curH hLenLt hEmpty hF hCur
                    dsimp only [blkWp]
                    prog_steps_block
                    exact hBlk26 stack f F_iter curOwn curPtr curH hLenLt hEmpty hF hCur
                  -- Helper: Block 24 (`0x14c`) -> leaf at bottom of empty descent
                  have hBlk24 : ∀ (stack : List BTreeDyingPtrFrame) (F_iter : SepProp)
                      (leafPtr : BitVec 64) (entries : List (BitVec 64 × Unit)),
                      stack.length < 2 ^ 64 →
                      (∀ g ∈ stack, g.remChildren = []) →
                      (F_iter ⊢ |==> RustBTreeDyingIterDoneAt iterPtr) →
                      (F_iter ∗
                        RustBTreeLeafAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                          leafPtr (dyingStackParent stack) (dyingStackParentIdx stack) entries ∗
                        RustBTreeDyingStackAt deallocOps.block leafPtr stack ∗
                        ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 16 ∗
                        btreeDyingDonePoolInv deallocOps b0) ⊢
                        blkWp 24 [Val.int .w64 outPtr, Val.int .w64 leafPtr] := by
                    intro stack F_iter leafPtr entries hLenLt hEmpty hF
                    dsimp only [blkWp]
                    cases stack with
                    | nil =>
                        simp only [RustBTreeDyingStackAt, dyingStackParent, dyingStackParentIdx]
                        rw [rustBTreeLeafAt_usize_eq, btreeNodeDataAt_usize_eq]
                        prog_steps_block
                        refine Entails.trans ?_ (hBlk27 F_iter
                          (RustBTreeLeafAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                            leafPtr 0#64 none entries)
                          leafPtr 0 (by decide) hF
                          (dyingLeaf_reclaim_104 deallocOps.block leafPtr 0#64 none entries))
                        rw [rustBTreeLeafAt_usize_eq, btreeNodeDataAt_usize_eq]
                        dsimp only []; sep_perm
                    | cons f rest =>
                        simp only [RustBTreeDyingStackAt, dyingStackParent, dyingStackParentIdx]
                        refine Entails.trans (by sep_perm : _ ⊢
                          RustBTreeDyingFrameAt deallocOps.block (dyingStackParent rest)
                            (dyingStackParentIdx rest) leafPtr f ∗ _) ?_
                        refine Entails.trans (sepConj_mono_left _ (dyingFrame_extract_pure _ _ _ _ f)) ?_
                        rw [sepConj_assoc]
                        refine pure_sepConj_elim_left fun ⟨hfNe, _⟩ => ?_
                        rw [rustBTreeLeafAt_usize_eq, btreeNodeDataAt_usize_eq]
                        prog_steps_block
                        have hfEqF : (f.nodePtr == 0#64) = false := beq_eq_false_iff_ne.mpr hfNe
                        simp only [hfEqF, Bool.false_eq_true, ↓reduceIte]
                        refine Entails.trans ?_ (hBlk25 rest f F_iter
                          (RustBTreeLeafAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                            leafPtr f.nodePtr (some f.curEdgeIdx) entries)
                          leafPtr 0 (by omega) hEmpty hF
                          (dyingLeaf_reclaim_104 deallocOps.block leafPtr f.nodePtr (some f.curEdgeIdx) entries))
                        simp only [RustBTreeDyingStackAt]
                        rw [rustBTreeLeafAt_usize_eq, btreeNodeDataAt_usize_eq]
                        dsimp only []; sep_perm
                  -- Helper: Block 23 (`0x140`) -> descend `remH ≥ 1` levels along edge 0 of empty tree
                  have hBlk23 : ∀ (m : Nat) (stack : List BTreeDyingPtrFrame) (F_iter : SepProp)
                      (curPtr : BitVec 64) (t : BTreeNode (BitVec 64) Unit),
                      (m + 1) + stack.length < 2 ^ 64 →
                      BTreeHeightWf (m + 1) t → BTreeEdgeCountWf t →
                      t.toList.map Prod.fst = [] →
                      (∀ g ∈ stack, g.remChildren = []) →
                      (F_iter ⊢ |==> RustBTreeDyingIterDoneAt iterPtr) →
                      (F_iter ∗
                        RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                          curPtr (dyingStackParent stack) (dyingStackParentIdx stack) t ∗
                        RustBTreeDyingStackAt deallocOps.block curPtr stack ∗
                        ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 16 ∗
                        btreeDyingDonePoolInv deallocOps b0) ⊢
                        blkWp 23 [Val.int .w64 (BitVec.ofNat 64 (m + 1)), Val.int .w64 outPtr,
                          Val.int .w64 curPtr] := by
                    intro m
                    induction m with
                    | zero =>
                        intro stack F_iter curPtr t hLenLt hhWf heWf hnil hEmpty hF
                        cases t with
                        | leaf _ => exact False.elim (btreeHeightWf_succ_leaf hhWf)
                        | internal es cs =>
                            rw [btreeHeightWf_internal_iff] at hhWf
                            rw [btreeEdgeCountWf_internal_iff] at heWf
                            obtain ⟨rfl, c0, rfl, hc0Nil⟩ := btreeNode_internal_toList_nil heWf.1 hnil
                            rw [rustBTreeNodeAt_internal_eq]
                            refine Entails.trans (by sep_perm : _ ⊢
                              (∃ₛ childPtrs : List (BitVec 64),
                                RustBTreeInternalAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep
                                  (fun _ _ => emp) curPtr (dyingStackParent stack) (dyingStackParentIdx stack)
                                  [] childPtrs [c0]) ∗ _) ?_
                            rw [sepExists_sepConj_left]
                            refine sepExists_elim fun childPtrs => ?_
                            rw [rustBTreeInternalAt_usize_eq]
                            rw [sepConj_assoc]
                            refine pure_sepConj_elim_left fun ⟨hcpLen, _, h200⟩ => ?_
                            cases childPtrs with
                            | nil => simp at hcpLen
                            | cons cp0 restPtrs =>
                                cases restPtrs with
                                | cons _ _ => simp at hcpLen
                                | nil =>
                                    have hleaf0 := hhWf c0 (List.mem_cons_self ..)
                                    cases c0 with
                                    | internal _ _ => exact False.elim (btreeHeightWf_zero_internal hleaf0)
                                    | leaf leafEs =>
                                        simp only [usizeListBytes_cons, usizeListBytes_nil,
                                          List.append_nil, List.length_cons, List.length_nil,
                                          rustBTreeChildrenAt_cons, rustBTreeChildrenAt_nil,
                                          sepConj_emp, rustBTreeNodeAt_leaf_eq]
                                        dsimp only [blkWp]
                                        prog_steps_block
                                        let f0 : BTreeDyingPtrFrame :=
                                          { nodePtr := curPtr, prevKeys := [], remKeys := [],
                                            prevChildPtrs := [], remChildPtrs := [], remChildren := [] }
                                        have hFold0 :
                                            (deallocOps.block curPtr 200 ∗
                                             BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ (_ : Unit) => emp)
                                               curPtr (dyingStackParent stack) (dyingStackParentIdx stack) ([] : List (BitVec 64 × Unit)) ∗
                                             ptsTo (curPtr + 104#64) .full (leBytes64 cp0) ∗
                                             ptsToUninit (curPtr + BitVec.ofNat 64 (104 + 8 * 1))
                                               (8 * (BTREE_MAX_EDGES - 1))) ⊢
                                            RustBTreeDyingFrameAt deallocOps.block (dyingStackParent stack)
                                              (dyingStackParentIdx stack) cp0 f0 := by
                                          unfold RustBTreeDyingFrameAt
                                          simp only [f0, List.append_nil, List.map_nil, List.nil_append,
                                            usizeListBytes_cons, usizeListBytes_nil, List.length_cons,
                                            List.length_nil, Nat.zero_add, rustBTreeChildrenAt_nil, sepConj_emp]
                                          exact pure_sepConj_intro_left ⟨trivial, trivial, trivial, h200⟩ Entails.rfl
                                        refine Entails.trans ?_ (hBlk24 (f0 :: stack) F_iter cp0 leafEs
                                          (by simp at hLenLt ⊢; omega)
                                          (fun g hg => by
                                            rcases List.mem_cons.mp hg with rfl | hmem
                                            · rfl
                                            · exact hEmpty g hmem) hF)
                                        dsimp only [RustBTreeDyingStackAt, BTreeDyingPtrFrame.curEdgeIdx, f0]
                                        have hp0 : dyingStackParent (f0 :: stack) = curPtr := rfl
                                        have hi0 : dyingStackParentIdx (f0 :: stack) = some 0 := rfl
                                        rw [hp0, hi0]
                                        simp only [Nat.zero_add]
                                        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
                                          (sepConj_mono_left _ (sepConj_mono_left _ hFold0))))
                                        sep_perm
                    | succ m' ih =>
                        intro stack F_iter curPtr t hLenLt hhWf heWf hnil hEmpty hF
                        cases t with
                        | leaf _ => exact False.elim (btreeHeightWf_succ_leaf hhWf)
                        | internal es cs =>
                            rw [btreeHeightWf_internal_iff] at hhWf
                            rw [btreeEdgeCountWf_internal_iff] at heWf
                            obtain ⟨rfl, c0, rfl, hc0Nil⟩ := btreeNode_internal_toList_nil heWf.1 hnil
                            rw [rustBTreeNodeAt_internal_eq]
                            refine Entails.trans (by sep_perm : _ ⊢
                              (∃ₛ childPtrs : List (BitVec 64),
                                RustBTreeInternalAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep
                                  (fun _ _ => emp) curPtr (dyingStackParent stack) (dyingStackParentIdx stack)
                                  [] childPtrs [c0]) ∗ _) ?_
                            rw [sepExists_sepConj_left]
                            refine sepExists_elim fun childPtrs => ?_
                            rw [rustBTreeInternalAt_usize_eq]
                            rw [sepConj_assoc]
                            refine pure_sepConj_elim_left fun ⟨hcpLen, _, h200⟩ => ?_
                            cases childPtrs with
                            | nil => simp at hcpLen
                            | cons cp0 restPtrs =>
                                cases restPtrs with
                                | cons _ _ => simp at hcpLen
                                | nil =>
                                    simp only [usizeListBytes_cons, usizeListBytes_nil,
                                      List.append_nil, List.length_cons, List.length_nil,
                                      rustBTreeChildrenAt_cons, rustBTreeChildrenAt_nil,
                                      sepConj_emp]
                                    dsimp only [blkWp]
                                    prog_steps_block
                                    have hSub : BitVec.ofNat 64 (m' + 1 + 1) - 1#64 =
                                        BitVec.ofNat 64 (m' + 1) := by
                                      apply BitVec.eq_of_toNat_eq
                                      have hlt1 : m' + 1 + 1 < 2 ^ 64 := by omega
                                      have hlt2 : m' + 1 < 2 ^ 64 := by omega
                                      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
                                        Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
                                      omega
                                    have hNe1 : BitVec.ofNat 64 (m' + 1 + 1) ≠ 1#64 := by
                                      intro h1; have := congrArg BitVec.toNat h1
                                      have hlt1 : m' + 1 + 1 < 2 ^ 64 := by omega
                                      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1] at this
                                      omega
                                    have hbne1 : (BitVec.ofNat 64 (m' + 1 + 1) != 1#64) = true := by
                                      simp [bne_iff_ne, hNe1]
                                    simp only [hSub, hbne1, ↓reduceIte]
                                    let f0 : BTreeDyingPtrFrame :=
                                      { nodePtr := curPtr, prevKeys := [], remKeys := [],
                                        prevChildPtrs := [], remChildPtrs := [], remChildren := [] }
                                    have hFold0 :
                                        (deallocOps.block curPtr 200 ∗
                                         BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ (_ : Unit) => emp)
                                           curPtr (dyingStackParent stack) (dyingStackParentIdx stack) ([] : List (BitVec 64 × Unit)) ∗
                                         ptsTo (curPtr + 104#64) .full (leBytes64 cp0) ∗
                                         ptsToUninit (curPtr + BitVec.ofNat 64 (104 + 8 * 1))
                                           (8 * (BTREE_MAX_EDGES - 1))) ⊢
                                        RustBTreeDyingFrameAt deallocOps.block (dyingStackParent stack)
                                          (dyingStackParentIdx stack) cp0 f0 := by
                                      unfold RustBTreeDyingFrameAt
                                      simp only [f0, List.append_nil, List.map_nil, List.nil_append,
                                        usizeListBytes_cons, usizeListBytes_nil, List.length_cons,
                                        List.length_nil, Nat.zero_add, rustBTreeChildrenAt_nil, sepConj_emp]
                                      exact pure_sepConj_intro_left ⟨trivial, trivial, trivial, h200⟩ Entails.rfl
                                    refine Entails.trans ?_ (ih (f0 :: stack) F_iter cp0 c0
                                      (by simp at hLenLt ⊢; omega)
                                      (hhWf c0 (List.mem_cons_self ..))
                                      (heWf.2 c0 (List.mem_cons_self ..))
                                      hc0Nil
                                      (fun g hg => by
                                        rcases List.mem_cons.mp hg with rfl | hmem
                                        · rfl
                                        · exact hEmpty g hmem) hF)
                                    dsimp only [RustBTreeDyingStackAt, BTreeDyingPtrFrame.curEdgeIdx, f0]
                                    have hp0 : dyingStackParent (f0 :: stack) = curPtr := rfl
                                    have hi0 : dyingStackParentIdx (f0 :: stack) = some 0 := rfl
                                    rw [hp0, hi0]
                                    simp only [Nat.zero_add]
                                    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
                                      (sepConj_mono_left _ (sepConj_mono_left _ hFold0))))
                                    sep_perm
                  refine Entails.trans (by sep_perm : _ ⊢
                    ((∃ₛ (rootPtr : BitVec 64) (h : Nat) (t : BTreeNode (BitVec 64) Unit),
                        ⌜BTreeHeightWf h t ∧ BTreeEdgeCountWf t ∧ h < 2 ^ 64 ∧
                          [] = t.toList.map Prod.fst⌝ ∗
                        RustBTreeLazyHandleInitAt iterPtr (some (rootPtr, h)) ∗
                        RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                          rootPtr 0#64 none t) ∨ₛ
                     (∃ₛ (leafPtr : BitVec 64) (prevKeys remLeafKeys : List (BitVec 64))
                        (stack : List BTreeDyingPtrFrame),
                        ⌜[] = remLeafKeys ++ stack.flatMap BTreeDyingPtrFrame.remToList ∧
                          (∀ (i : Nat) (f : BTreeDyingPtrFrame), stack[i]? = some f →
                            ∀ c ∈ f.remChildren, BTreeHeightWf i c ∧ BTreeEdgeCountWf c)⌝ ∗
                        ptsToU64 iterPtr .full 1#64 ∗
                        ptsToU64 (iterPtr + 8#64) .full leafPtr ∗
                        ptsToU64 (iterPtr + 16#64) .full 0#64 ∗
                        ptsToU64 (iterPtr + 24#64) .full (BitVec.ofNat 64 prevKeys.length) ∗
                        RustBTreeLeafAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                          leafPtr (dyingStackParent stack) (dyingStackParentIdx stack)
                          ((prevKeys ++ remLeafKeys).map (·, ())) ∗
                        RustBTreeDyingStackAt deallocOps.block leafPtr stack)) ∗
                    (ptsToUninit (iterPtr + 32#64) 32 ∗
                     ptsToU64 (iterPtr + 64#64) .full 0#64 ∗
                     ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 16 ∗
                     btreeDyingDonePoolInv deallocOps b0)) ?_
                  rw [sepOr_sepConj_left]
                  refine sepOr_elim ?_ ?_
                  · -- 2a-i: rem = [], Unstepped Root
                    simp only [sepExists_sepConj_left]
                    refine sepExists_elim fun rootPtr => sepExists_elim fun h =>
                      sepExists_elim fun t => ?_
                    rw [sepConj_assoc]
                    refine pure_sepConj_elim_left fun ⟨hhWf, heWf, hhLt, hnil⟩ => ?_
                    dsimp only [RustBTreeLazyHandleInitAt]
                    prog_steps_block
                    prog_steps_block
                    prog_steps_block
                    let F_iter :=
                      ptsTo iterPtr .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
                      ptsToU64 (iterPtr + 8#64) .full 0#64 ∗
                      ptsToU64 (iterPtr + 16#64) .full rootPtr ∗
                      ptsToU64 (iterPtr + 24#64) .full (BitVec.ofNat 64 h) ∗
                      ptsToUninit (iterPtr + 32#64) 32 ∗
                      ptsToU64 (iterPtr + 64#64) .full 0#64
                    have hF : F_iter ⊢ |==> RustBTreeDyingIterDoneAt iterPtr :=
                      hIterDone 0#64 rootPtr (BitVec.ofNat 64 h)
                    cases h with
                    | zero =>
                        cases t with
                        | internal _ _ => exact False.elim (btreeHeightWf_zero_internal hhWf)
                        | leaf es =>
                            rw [rustBTreeNodeAt_leaf_eq]
                            prog_steps_block
                            refine Entails.trans ?_ (hBlk24 [] F_iter rootPtr es (by decide)
                              (fun _ hg => by cases hg) hF)
                            simp only [RustBTreeDyingStackAt, dyingStackParent, dyingStackParentIdx,
                              F_iter]; sep_perm
                    | succ m =>
                        have hNe0 : BitVec.ofNat 64 (m + 1) ≠ 0#64 := by
                          intro h0; have := congrArg BitVec.toNat h0
                          simp only [BitVec.toNat_ofNat] at this
                          rw [Nat.mod_eq_of_lt hhLt] at this; omega
                        prog_steps_block
                        simp only [beq_eq_false_iff_ne.mpr hNe0, Bool.false_eq_true, ↓reduceIte]
                        refine Entails.trans ?_ (hBlk23 m [] F_iter rootPtr t
                          (by simpa using hhLt) hhWf heWf hnil.symm (fun _ hg => by cases hg) hF)
                        simp only [RustBTreeDyingStackAt, dyingStackParent, dyingStackParentIdx,
                          F_iter]; sep_perm
                  · -- 2a-ii: rem = [], Stepped Leaf
                    simp only [sepExists_sepConj_left]
                    refine sepExists_elim fun leafPtr => sepExists_elim fun prevKeys =>
                      sepExists_elim fun remLeafKeys => sepExists_elim fun stack => ?_
                    rw [sepConj_assoc]
                    refine pure_sepConj_elim_left fun ⟨hnil, _⟩ => ?_
                    have ⟨_, hflatNil⟩ := List.append_eq_nil_iff.mp hnil.symm
                    -- Extract `stack.length < 2^64` and `∀ g ∈ stack, g.remChildren = []`
                    refine Entails.trans (by sep_perm : _ ⊢
                      RustBTreeDyingStackAt deallocOps.block leafPtr stack ∗ _) ?_
                    refine Entails.trans (sepConj_mono_left _ (dyingStack_length_lt _ _ _)) ?_
                    rw [sepConj_assoc]
                    refine pure_sepConj_elim_left fun hStLen => ?_
                    refine Entails.trans (sepConj_mono_left _
                      (dyingStack_remChildren_nil_of_flatMap_nil _ _ _ hflatNil)) ?_
                    rw [sepConj_assoc]
                    refine pure_sepConj_elim_left fun hStEmpty => ?_
                    prog_steps_block
                    prog_steps_block
                    prog_steps_block
                    rw [rustBTreeLeafAt_usize_eq, btreeNodeDataAt_usize_eq]
                    refine Entails.trans (by sep_perm : _ ⊢
                      ⌜leafPtr ≠ 0#64 ∧ leafPtr.toNat % 8 = 0 ∧ leafPtr.toNat + 104 ≤ 2 ^ 64 ∧
                        ((prevKeys ++ remLeafKeys).map (·, ())).length ≤ BTREE_CAPACITY⌝ ∗ _) ?_
                    refine pure_sepConj_elim_left fun ⟨hleafNe, hleafMod, hleafVa, hleafLen⟩ => ?_
                    rw [beq_eq_false_iff_ne.mpr hleafNe]; simp only [Bool.false_eq_true, ↓reduceIte]
                    prog_steps_block
                    let F_iter :=
                      ptsTo iterPtr .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
                      ptsToU64 (iterPtr + 8#64) .full leafPtr ∗
                      ptsToU64 (iterPtr + 16#64) .full 0#64 ∗
                      ptsToU64 (iterPtr + 24#64) .full (BitVec.ofNat 64 prevKeys.length) ∗
                      ptsToUninit (iterPtr + 32#64) 32 ∗
                      ptsToU64 (iterPtr + 64#64) .full 0#64
                    have hF : F_iter ⊢ |==> RustBTreeDyingIterDoneAt iterPtr :=
                      hIterDone leafPtr 0#64 (BitVec.ofNat 64 prevKeys.length)
                    cases stack with
                    | nil =>
                        simp only [dyingStackParent, dyingStackParentIdx, bne_self_eq_false,
                          Bool.false_eq_true, ↓reduceIte, RustBTreeDyingStackAt]
                        prog_steps_block
                        refine Entails.trans ?_ (hBlk27 F_iter
                          (RustBTreeLeafAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                            leafPtr 0#64 none ((prevKeys ++ remLeafKeys).map (·, ())))
                          leafPtr 0 (by decide) hF
                          (dyingLeaf_reclaim_104 deallocOps.block leafPtr 0#64 none _))
                        rw [rustBTreeLeafAt_usize_eq, btreeNodeDataAt_usize_eq]
                        dsimp only [F_iter]
                        have hData :
                            (ptsToU64 leafPtr .full 0#64 ∗ ptsToUninit (leafPtr + 96#64) 2 ∗
                             ptsToU16 (leafPtr + 98#64) .full
                               (BitVec.ofNat 16 ((prevKeys ++ remLeafKeys).map (·, ())).length) ∗
                             ptsToUninit (leafPtr + 100#64) 4 ∗
                             ptsTo (leafPtr + 8#64) .full
                               (usizeListBytes (((prevKeys ++ remLeafKeys).map (·, ())).map Prod.fst)) ∗
                             ptsToUninit
                               (leafPtr + BitVec.ofNat 64 (8 + 8 * ((prevKeys ++ remLeafKeys).map (·, ())).length))
                               (8 * (BTREE_CAPACITY - ((prevKeys ++ remLeafKeys).map (·, ())).length))) ⊢
                            (⌜leafPtr ≠ 0#64 ∧ leafPtr.toNat % 8 = 0 ∧ leafPtr.toNat + 104 ≤ 2 ^ 64 ∧
                              ((prevKeys ++ remLeafKeys).map (·, ())).length ≤ BTREE_CAPACITY⌝ ∗
                             (ptsToU64 leafPtr .full 0#64 ∗ ptsToUninit (leafPtr + 96#64) 2 ∗
                              ptsToU16 (leafPtr + 98#64) .full
                                (BitVec.ofNat 16 ((prevKeys ++ remLeafKeys).map (·, ())).length) ∗
                              ptsToUninit (leafPtr + 100#64) 4) ∗
                             ptsTo (leafPtr + 8#64) .full
                               (usizeListBytes (((prevKeys ++ remLeafKeys).map (·, ())).map Prod.fst)) ∗
                             ptsToUninit
                               (leafPtr + BitVec.ofNat 64 (8 + 8 * ((prevKeys ++ remLeafKeys).map (·, ())).length))
                               (8 * (BTREE_CAPACITY - ((prevKeys ++ remLeafKeys).map (·, ())).length))) :=
                          pure_sepConj_intro_left ⟨hleafNe, hleafMod, hleafVa, hleafLen⟩ (by sep_perm)
                        refine Entails.trans (by sep_perm : _ ⊢
                          (ptsToU64 leafPtr .full 0#64 ∗ ptsToUninit (leafPtr + 96#64) 2 ∗
                           ptsToU16 (leafPtr + 98#64) .full
                             (BitVec.ofNat 16 ((prevKeys ++ remLeafKeys).map (·, ())).length) ∗
                           ptsToUninit (leafPtr + 100#64) 4 ∗
                           ptsTo (leafPtr + 8#64) .full
                             (usizeListBytes (((prevKeys ++ remLeafKeys).map (·, ())).map Prod.fst)) ∗
                           ptsToUninit
                             (leafPtr + BitVec.ofNat 64 (8 + 8 * ((prevKeys ++ remLeafKeys).map (·, ())).length))
                             (8 * (BTREE_CAPACITY - ((prevKeys ++ remLeafKeys).map (·, ())).length))) ∗ _) ?_
                        exact Entails.trans (sepConj_mono_left _ hData) (by sep_perm)
                    | cons f rest =>
                        simp only [dyingStackParent, dyingStackParentIdx, RustBTreeDyingStackAt]
                        refine Entails.trans (by sep_perm : _ ⊢
                          RustBTreeDyingFrameAt deallocOps.block (dyingStackParent rest)
                            (dyingStackParentIdx rest) leafPtr f ∗ _) ?_
                        refine Entails.trans (sepConj_mono_left _ (dyingFrame_extract_pure _ _ _ _ f)) ?_
                        rw [sepConj_assoc]
                        refine pure_sepConj_elim_left fun ⟨hfNe, _⟩ => ?_
                        have hbne : (f.nodePtr != 0#64) = true := by simp [bne_iff_ne, hfNe]
                        simp only [hbne, ↓reduceIte]
                        refine Entails.trans ?_ (hBlk25 rest f F_iter
                          (RustBTreeLeafAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                            leafPtr f.nodePtr (some f.curEdgeIdx) ((prevKeys ++ remLeafKeys).map (·, ())))
                          leafPtr 0 (by omega) hStEmpty hF
                          (dyingLeaf_reclaim_104 deallocOps.block leafPtr f.nodePtr (some f.curEdgeIdx) _))
                        simp only [RustBTreeDyingStackAt]
                        rw [rustBTreeLeafAt_usize_eq, btreeNodeDataAt_usize_eq]
                        dsimp only [F_iter]
                        have hData :
                            (ptsToU64 leafPtr .full f.nodePtr ∗
                             ptsToU16 (leafPtr + 96#64) .full (BitVec.ofNat 16 f.curEdgeIdx) ∗
                             ptsToU16 (leafPtr + 98#64) .full
                               (BitVec.ofNat 16 ((prevKeys ++ remLeafKeys).map (·, ())).length) ∗
                             ptsToUninit (leafPtr + 100#64) 4 ∗
                             ptsTo (leafPtr + 8#64) .full
                               (usizeListBytes (((prevKeys ++ remLeafKeys).map (·, ())).map Prod.fst)) ∗
                             ptsToUninit
                               (leafPtr + BitVec.ofNat 64 (8 + 8 * ((prevKeys ++ remLeafKeys).map (·, ())).length))
                               (8 * (BTREE_CAPACITY - ((prevKeys ++ remLeafKeys).map (·, ())).length))) ⊢
                            (⌜leafPtr ≠ 0#64 ∧ leafPtr.toNat % 8 = 0 ∧ leafPtr.toNat + 104 ≤ 2 ^ 64 ∧
                              ((prevKeys ++ remLeafKeys).map (·, ())).length ≤ BTREE_CAPACITY⌝ ∗
                             (ptsToU64 leafPtr .full f.nodePtr ∗
                              ptsToU16 (leafPtr + 96#64) .full (BitVec.ofNat 16 f.curEdgeIdx) ∗
                              ptsToU16 (leafPtr + 98#64) .full
                                (BitVec.ofNat 16 ((prevKeys ++ remLeafKeys).map (·, ())).length) ∗
                              ptsToUninit (leafPtr + 100#64) 4) ∗
                             ptsTo (leafPtr + 8#64) .full
                               (usizeListBytes (((prevKeys ++ remLeafKeys).map (·, ())).map Prod.fst)) ∗
                             ptsToUninit
                               (leafPtr + BitVec.ofNat 64 (8 + 8 * ((prevKeys ++ remLeafKeys).map (·, ())).length))
                               (8 * (BTREE_CAPACITY - ((prevKeys ++ remLeafKeys).map (·, ())).length))) :=
                          pure_sepConj_intro_left ⟨hleafNe, hleafMod, hleafVa, hleafLen⟩ (by sep_perm)
                        refine Entails.trans (by sep_perm : _ ⊢
                          (ptsToU64 leafPtr .full f.nodePtr ∗
                           ptsToU16 (leafPtr + 96#64) .full (BitVec.ofNat 16 f.curEdgeIdx) ∗
                           ptsToU16 (leafPtr + 98#64) .full
                             (BitVec.ofNat 16 ((prevKeys ++ remLeafKeys).map (·, ())).length) ∗
                           ptsToUninit (leafPtr + 100#64) 4 ∗
                           ptsTo (leafPtr + 8#64) .full
                             (usizeListBytes (((prevKeys ++ remLeafKeys).map (·, ())).map Prod.fst)) ∗
                           ptsToUninit
                             (leafPtr + BitVec.ofNat 64 (8 + 8 * ((prevKeys ++ remLeafKeys).map (·, ())).length))
                             (8 * (BTREE_CAPACITY - ((prevKeys ++ remLeafKeys).map (·, ())).length))) ∗ _) ?_
                        exact Entails.trans (sepConj_mono_left _ hData) (by sep_perm)
              | cons k rest =>
                  have hlenNe : BitVec.ofNat 64 (k :: rest).length ≠ 0#64 := by
                    intro h0
                    have h1 := congrArg BitVec.toNat h0
                    simp only [BitVec.toNat_ofNat] at h1
                    rw [Nat.mod_eq_of_lt hlenLt] at h1
                    simp only [List.length_cons] at h1
                    omega
                  have hlenSub : BitVec.ofNat 64 (k :: rest).length - 1#64 =
                      BitVec.ofNat 64 rest.length := by
                    apply BitVec.eq_of_toNat_eq
                    have hlt1 : (k :: rest).length < 2 ^ 64 := hlenLt
                    have hlt2 : rest.length < 2 ^ 64 := by simp at hlenLt; omega
                    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
                    simp only [List.length_cons]
                    omega
                  rw [ptsToUninit_24_split_3x8 outPtr]
                  let blkWp := wpBlockTerm arch .erased ext { tlsBase := 0#64 }
                    btreeDyingNextUsize_l2 ab
                    (fun rets => matchGprList 0 rets fun _ => |==> postCore)
                    (fun rets => matchGprList 0 rets fun _ => |==> postCore)
                    (fun o _ => onExit o)
                  -- Helper: package final `cons` postcondition (`|==> postCore`)
                  have hFinishCons : ∀ (outNodePtr newLeafPtr : BitVec 64)
                      (outH outKv : Nat) (newPrev newRemLeaf : List (BitVec 64))
                      (newStack : List BTreeDyingPtrFrame),
                      outNodePtr ≠ 0#64 →
                      rest = newRemLeaf ++ newStack.flatMap BTreeDyingPtrFrame.remToList →
                      (∀ (i : Nat) (g : BTreeDyingPtrFrame), newStack[i]? = some g →
                        ∀ c ∈ g.remChildren, BTreeHeightWf i c ∧ BTreeEdgeCountWf c) →
                      (ptsTo (outPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 outKv)) ∗
                       ptsTo (outPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 outH)) ∗
                       ptsTo outPtr .full (leBytes64 outNodePtr) ∗
                       ptsTo (iterPtr + 24#64) .full (leBytes64 (BitVec.ofNat 64 newPrev.length)) ∗
                       ptsTo (iterPtr + 16#64) .full (leBytes64 0#64) ∗
                       ptsTo (iterPtr + 8#64) .full (leBytes64 newLeafPtr) ∗
                       ptsTo (iterPtr + 64#64) .full (leBytes64 (BitVec.ofNat 64 rest.length)) ∗
                       ptsToU64 iterPtr .full 1#64 ∗
                       ptsToUninit (iterPtr + 32#64) 32 ∗
                       RustBTreeLeafAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                         newLeafPtr (dyingStackParent newStack) (dyingStackParentIdx newStack)
                         ((newPrev ++ newRemLeaf).map (·, ())) ∗
                       RustBTreeDyingStackAt deallocOps.block newLeafPtr newStack ∗
                       btreeDyingDonePoolInv deallocOps b0) ⊢ |==> postCore := by
                    intro outNodePtr newLeafPtr outH outKv newPrev newRemLeaf newStack
                      houtNe hrestEq hnewWf
                    refine Entails.trans ?_ (bupd_intro _)
                    dsimp only [postCore, btreeDyingNextUsizeSpec, btreeDyingDonePoolInv,
                      RustBTreeDyingNextOutAt, RustBTreeDyingIterAt]
                    refine Entails.trans (by sep_perm : _ ⊢
                      (∃ₛ b' : B, ⌜BTreeFreeReach deallocOps.deallocStep b0 b'⌝ ∗ deallocOps.pool b') ∗ _) ?_
                    rw [sepExists_sepConj_left]
                    refine Entails.trans ?_ (sepExists_intro _ outNodePtr)
                    refine Entails.trans ?_ (sepExists_intro _ outH)
                    refine Entails.trans ?_ (sepExists_intro _ outKv)
                    refine sepExists_mono fun b' => ?_
                    refine Entails.trans (by sep_perm : _ ⊢
                      ⌜BTreeFreeReach deallocOps.deallocStep b0 b'⌝ ∗ _) ?_
                    refine pure_sepConj_elim_left fun hreach => ?_
                    refine pure_sepConj_intro_left hreach ?_
                    have hOut :
                        (ptsTo outPtr .full (leBytes64 outNodePtr) ∗
                         ptsTo (outPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 outH)) ∗
                         ptsTo (outPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 outKv))) ⊢
                        (⌜outNodePtr ≠ 0#64⌝ ∗ ptsToU64 outPtr .full outNodePtr ∗
                         ptsToU64 (outPtr + 8#64) .full (BitVec.ofNat 64 outH) ∗
                         ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 outKv)) :=
                      pure_sepConj_intro_left houtNe Entails.rfl
                    have hRestLen : rest.length < 2 ^ 64 := by simp at hlenLt; omega
                    have hIter :
                        (ptsToUninit (iterPtr + 32#64) 32 ∗
                         ptsTo (iterPtr + 64#64) .full (leBytes64 (BitVec.ofNat 64 rest.length)) ∗
                         ptsToU64 iterPtr .full 1#64 ∗
                         ptsTo (iterPtr + 8#64) .full (leBytes64 newLeafPtr) ∗
                         ptsTo (iterPtr + 16#64) .full (leBytes64 0#64) ∗
                         ptsTo (iterPtr + 24#64) .full (leBytes64 (BitVec.ofNat 64 newPrev.length)) ∗
                         RustBTreeLeafAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                           newLeafPtr (dyingStackParent newStack) (dyingStackParentIdx newStack)
                           ((newPrev ++ newRemLeaf).map (·, ())) ∗
                         RustBTreeDyingStackAt deallocOps.block newLeafPtr newStack) ⊢
                        ((⌜rest = []⌝ ∗ RustBTreeDyingIterDoneAt iterPtr) ∨ₛ
                         (⌜iterPtr ≠ 0#64 ∧ iterPtr.toNat % 8 = 0 ∧ iterPtr.toNat + 72 ≤ 2 ^ 64 ∧
                           rest.length < 2 ^ 64⌝ ∗
                          ptsToUninit (iterPtr + 32#64) 32 ∗
                          ptsToU64 (iterPtr + 64#64) .full (BitVec.ofNat 64 rest.length) ∗
                          ((∃ₛ (rootPtr : BitVec 64) (h : Nat) (t : BTreeNode (BitVec 64) Unit),
                              ⌜BTreeHeightWf h t ∧ BTreeEdgeCountWf t ∧ h < 2 ^ 64 ∧
                                rest = t.toList.map Prod.fst⌝ ∗
                              RustBTreeLazyHandleInitAt iterPtr (some (rootPtr, h)) ∗
                              RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                                rootPtr 0#64 none t) ∨ₛ
                           (∃ₛ (leafPtr : BitVec 64) (prevKeys remLeafKeys : List (BitVec 64))
                              (stack : List BTreeDyingPtrFrame),
                              ⌜rest = remLeafKeys ++ stack.flatMap BTreeDyingPtrFrame.remToList ∧
                                (∀ (i : Nat) (f : BTreeDyingPtrFrame), stack[i]? = some f →
                                  ∀ c ∈ f.remChildren, BTreeHeightWf i c ∧ BTreeEdgeCountWf c)⌝ ∗
                              ptsToU64 iterPtr .full 1#64 ∗
                              ptsToU64 (iterPtr + 8#64) .full leafPtr ∗
                              ptsToU64 (iterPtr + 16#64) .full 0#64 ∗
                              ptsToU64 (iterPtr + 24#64) .full (BitVec.ofNat 64 prevKeys.length) ∗
                              RustBTreeLeafAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                                leafPtr (dyingStackParent stack) (dyingStackParentIdx stack)
                                ((prevKeys ++ remLeafKeys).map (·, ())) ∗
                              RustBTreeDyingStackAt deallocOps.block leafPtr stack)))) := by
                      refine Entails.trans ?_ (sepOr_intro_right _ _)
                      refine pure_sepConj_intro_left ⟨hne, hal, h72, hRestLen⟩ ?_
                      refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
                      refine Entails.trans ?_ (sepOr_intro_right _ _)
                      refine Entails.trans ?_ (sepExists_intro _ newLeafPtr)
                      refine Entails.trans ?_ (sepExists_intro _ newPrev)
                      refine Entails.trans ?_ (sepExists_intro _ newRemLeaf)
                      refine Entails.trans ?_ (sepExists_intro _ newStack)
                      exact pure_sepConj_intro_left ⟨hrestEq, hnewWf⟩ Entails.rfl
                    refine Entails.trans ?_ (sepConj_mono hOut (sepConj_mono_left _ hIter))
                    sep_perm
                  -- Helper: Block 14 (`0xbc`) descending `m + 1` steps inside internal subtree `t`
                  have hBlk14_sub : ∀ (m : Nat) (outNodePtr curPtr : BitVec 64)
                      (outH outKv : Nat) (t : BTreeNode (BitVec 64) Unit)
                      (stack : List BTreeDyingPtrFrame) (v1 v2 v3 : BitVec 64),
                      outNodePtr ≠ 0#64 → m + 1 < 2 ^ 64 →
                      BTreeHeightWf (m + 1) t → BTreeEdgeCountWf t →
                      rest = t.toList.map Prod.fst ++ stack.flatMap BTreeDyingPtrFrame.remToList →
                      (∀ (i : Nat) (g : BTreeDyingPtrFrame), stack[i]? = some g →
                        ∀ c ∈ g.remChildren, BTreeHeightWf (m + 1 + i) c ∧ BTreeEdgeCountWf c) →
                      (ptsTo (iterPtr + 64#64) .full (leBytes64 (BitVec.ofNat 64 rest.length)) ∗
                       ptsToU64 iterPtr .full 1#64 ∗
                       ptsToU64 (iterPtr + 8#64) .full v1 ∗
                       ptsToU64 (iterPtr + 16#64) .full v2 ∗
                       ptsToU64 (iterPtr + 24#64) .full v3 ∗
                       ptsToUninit (iterPtr + 32#64) 32 ∗
                       ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 8 ∗
                       ptsToUninit (outPtr + 16#64) 8 ∗
                       RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                         curPtr (dyingStackParent stack) (dyingStackParentIdx stack) t ∗
                       RustBTreeDyingStackAt deallocOps.block curPtr stack ∗
                       btreeDyingDonePoolInv deallocOps b0) ⊢
                        blkWp 14 [Val.int .w64 iterPtr, Val.int .w64 outPtr,
                          Val.int .w64 (curPtr + 104#64), Val.int .w64 (BitVec.ofNat 64 outKv),
                          Val.int .w64 outNodePtr, Val.int .w64 (BitVec.ofNat 64 outH),
                          Val.int .w64 (BitVec.ofNat 64 (m + 1))] := by
                    intro m
                    induction m with
                    | zero =>
                        intro outNodePtr curPtr outH outKv t stack v1 v2 v3 houtNe _ hhWf heWf hrestEq hstWf
                        cases t with
                        | leaf _ => exact False.elim (btreeHeightWf_succ_leaf hhWf)
                        | internal es cs =>
                            rw [btreeHeightWf_internal_iff] at hhWf
                            rw [btreeEdgeCountWf_internal_iff] at heWf
                            cases cs with
                            | nil => simp at heWf
                            | cons c0 csRest =>
                                rw [rustBTreeNodeAt_internal_eq]
                                refine Entails.trans (by sep_perm : _ ⊢
                                  (∃ₛ childPtrs : List (BitVec 64),
                                    RustBTreeInternalAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep
                                      (fun _ _ => emp) curPtr (dyingStackParent stack) (dyingStackParentIdx stack)
                                      es childPtrs (c0 :: csRest)) ∗ _) ?_
                                rw [sepExists_sepConj_left]
                                refine sepExists_elim fun childPtrs => ?_
                                rw [rustBTreeInternalAt_usize_eq]
                                rw [sepConj_assoc]
                                refine pure_sepConj_elim_left fun ⟨hcpLen, hcsLen, h200⟩ => ?_
                                cases childPtrs with
                                | nil => simp at hcpLen
                                | cons cp0 cps =>
                                    have hleaf0 := hhWf c0 (List.mem_cons_self ..)
                                    cases c0 with
                                    | internal _ _ => exact False.elim (btreeHeightWf_zero_internal hleaf0)
                                    | leaf leafEs =>
                                        simp only [rustBTreeChildrenAt_cons, rustBTreeNodeAt_leaf_eq]
                                        refine Entails.trans (by sep_perm : _ ⊢
                                          BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                                            curPtr (dyingStackParent stack) (dyingStackParentIdx stack) es ∗ _) ?_
                                        refine Entails.trans (sepConj_mono_left _
                                          (btreeNodeDataAt_usize_bounds curPtr (dyingStackParent stack)
                                            (dyingStackParentIdx stack) es)) ?_
                                        rw [sepConj_assoc]
                                        refine pure_sepConj_elim_left fun ⟨_, hesLe⟩ => ?_
                                        have h264 : 8 * (cps.length + 1) ≤ 2 ^ 64 := by
                                          simp only [List.length_cons] at hcpLen hcsLen
                                          simp only [BTREE_CAPACITY, BTREE_B] at hesLe
                                          omega
                                        rw [ptsTo_usizeListBytes_cons (curPtr + 104#64) cp0 cps h264]
                                        prog_steps
                                        let f0 : BTreeDyingPtrFrame := {
                                          nodePtr := curPtr
                                          prevKeys := []
                                          remKeys := es.map Prod.fst
                                          prevChildPtrs := []
                                          remChildPtrs := cps
                                          remChildren := csRest
                                        }
                                        have hf0Fold :
                                            (deallocOps.block curPtr 200 ∗
                                             BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                                               curPtr (dyingStackParent stack) (dyingStackParentIdx stack) es ∗
                                             ptsTo (curPtr + 104#64) .full (leBytes64 cp0) ∗
                                             ptsTo (curPtr + 104#64 + 8#64) .full (usizeListBytes cps) ∗
                                             ptsToUninit (curPtr + BitVec.ofNat 64 (104 + 8 * (cp0 :: cps).length))
                                               (8 * (BTREE_MAX_EDGES - (cp0 :: cps).length)) ∗
                                             RustBTreeChildrenAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep
                                               (fun _ _ => emp) curPtr (0 + 1) cps csRest) ⊢
                                            RustBTreeDyingFrameAt deallocOps.block (dyingStackParent stack)
                                              (dyingStackParentIdx stack) cp0 f0 := by
                                          unfold RustBTreeDyingFrameAt
                                          dsimp only [f0, BTreeDyingPtrFrame.curEdgeIdx, List.nil_append,
                                            List.length_nil]
                                          rw [list_unit_map_fst es]
                                          simp only [List.length_cons] at hcpLen hcsLen
                                          simp only [List.length_map]
                                          refine pure_sepConj_intro_left ⟨trivial, by omega, by omega, h200⟩ ?_
                                          rw [ptsTo_usizeListBytes_cons (curPtr + 104#64) cp0 cps h264]
                                          sep_perm
                                        have hrest' : rest = leafEs.map Prod.fst ++
                                            (f0 :: stack).flatMap BTreeDyingPtrFrame.remToList := by
                                          rw [hrestEq, btreeNode_internal_toList_head es (.leaf leafEs) csRest]
                                          simp only [BTreeNode.toList_leaf, List.flatMap_cons, List.append_assoc,
                                            BTreeDyingPtrFrame.remToList, f0]
                                          rw [list_unit_map_fst es]
                                        have hwf' : ∀ (i : Nat) (g : BTreeDyingPtrFrame),
                                            (f0 :: stack)[i]? = some g →
                                            ∀ c ∈ g.remChildren, BTreeHeightWf i c ∧ BTreeEdgeCountWf c := by
                                          intro i g hg c hc
                                          cases i with
                                          | zero =>
                                              simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
                                              subst hg
                                              exact ⟨hhWf c (List.mem_cons_of_mem _ hc),
                                                heWf.2 c (List.mem_cons_of_mem _ hc)⟩
                                          | succ j =>
                                              simp only [List.getElem?_cons_succ] at hg
                                              have h := hstWf j g hg c hc
                                              simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
                                        have hleafEq : (([] ++ leafEs.map Prod.fst).map (·, ())) = leafEs := by
                                          simpa using list_unit_map_fst leafEs
                                        have hp0 : dyingStackParent (f0 :: stack) = curPtr := rfl
                                        have hi0 : dyingStackParentIdx (f0 :: stack) = some 0 := rfl
                                        refine Entails.trans ?_ (hFinishCons outNodePtr cp0 outH outKv
                                          [] (leafEs.map Prod.fst) (f0 :: stack) houtNe hrest' hwf')
                                        rw [hp0, hi0, hleafEq]
                                        simp only [RustBTreeDyingStackAt, List.length_nil]
                                        refine Entails.trans (by sep_perm : _ ⊢
                                          (deallocOps.block curPtr 200 ∗
                                           BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                                             curPtr (dyingStackParent stack) (dyingStackParentIdx stack) es ∗
                                           ptsTo (curPtr + 104#64) .full (leBytes64 cp0) ∗
                                           ptsTo (curPtr + 104#64 + 8#64) .full (usizeListBytes cps) ∗
                                           ptsToUninit (curPtr + BitVec.ofNat 64 (104 + 8 * (cp0 :: cps).length))
                                             (8 * (BTREE_MAX_EDGES - (cp0 :: cps).length)) ∗
                                           RustBTreeChildrenAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep
                                             (fun _ _ => emp) curPtr (0 + 1) cps csRest) ∗ _) ?_
                                        exact Entails.trans (sepConj_mono_left _ hf0Fold) (by sep_perm)
                    | succ m' ih =>
                        intro outNodePtr curPtr outH outKv t stack v1 v2 v3 houtNe hmLt hhWf heWf hrestEq hstWf
                        cases t with
                        | leaf _ => exact False.elim (btreeHeightWf_succ_leaf hhWf)
                        | internal es cs =>
                            rw [btreeHeightWf_internal_iff] at hhWf
                            rw [btreeEdgeCountWf_internal_iff] at heWf
                            cases cs with
                            | nil => simp at heWf
                            | cons c0 csRest =>
                                rw [rustBTreeNodeAt_internal_eq]
                                refine Entails.trans (by sep_perm : _ ⊢
                                  (∃ₛ childPtrs : List (BitVec 64),
                                    RustBTreeInternalAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep
                                      (fun _ _ => emp) curPtr (dyingStackParent stack) (dyingStackParentIdx stack)
                                      es childPtrs (c0 :: csRest)) ∗ _) ?_
                                rw [sepExists_sepConj_left]
                                refine sepExists_elim fun childPtrs => ?_
                                rw [rustBTreeInternalAt_usize_eq]
                                rw [sepConj_assoc]
                                refine pure_sepConj_elim_left fun ⟨hcpLen, hcsLen, h200⟩ => ?_
                                cases childPtrs with
                                | nil => simp at hcpLen
                                | cons cp0 cps =>
                                    simp only [rustBTreeChildrenAt_cons]
                                    refine Entails.trans (by sep_perm : _ ⊢
                                      BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                                        curPtr (dyingStackParent stack) (dyingStackParentIdx stack) es ∗ _) ?_
                                    refine Entails.trans (sepConj_mono_left _
                                      (btreeNodeDataAt_usize_bounds curPtr (dyingStackParent stack)
                                        (dyingStackParentIdx stack) es)) ?_
                                    rw [sepConj_assoc]
                                    refine pure_sepConj_elim_left fun ⟨_, hesLe⟩ => ?_
                                    have h264 : 8 * (cps.length + 1) ≤ 2 ^ 64 := by
                                      simp only [List.length_cons] at hcpLen hcsLen
                                      simp only [BTREE_CAPACITY, BTREE_B] at hesLe
                                      omega
                                    rw [ptsTo_usizeListBytes_cons (curPtr + 104#64) cp0 cps h264]
                                    prog_steps_block
                                    have hbvNe : (BitVec.ofNat 64 (m' + 1 + 1) != 1#64) = true := by
                                      rw [bne_iff_ne]
                                      intro hEq
                                      have h := congrArg BitVec.toNat hEq
                                      simp only [BitVec.toNat_ofNat] at h
                                      rw [Nat.mod_eq_of_lt hmLt] at h
                                      omega
                                    have hbvSub : BitVec.ofNat 64 (m' + 1 + 1) - 1#64 =
                                        BitVec.ofNat 64 (m' + 1) := by
                                      apply BitVec.eq_of_toNat_eq
                                      have hlt1 : m' + 1 < 2 ^ 64 := by omega
                                      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
                                        Nat.mod_eq_of_lt hmLt, Nat.mod_eq_of_lt hlt1]
                                      omega
                                    simp only [hbvNe, ↓reduceIte, hbvSub]
                                    let f0 : BTreeDyingPtrFrame := {
                                      nodePtr := curPtr
                                      prevKeys := []
                                      remKeys := es.map Prod.fst
                                      prevChildPtrs := []
                                      remChildPtrs := cps
                                      remChildren := csRest
                                    }
                                    have hf0Fold :
                                        (deallocOps.block curPtr 200 ∗
                                         BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                                           curPtr (dyingStackParent stack) (dyingStackParentIdx stack) es ∗
                                         ptsTo (curPtr + 104#64) .full (leBytes64 cp0) ∗
                                         ptsTo (curPtr + 104#64 + 8#64) .full (usizeListBytes cps) ∗
                                         ptsToUninit (curPtr + BitVec.ofNat 64 (104 + 8 * (cp0 :: cps).length))
                                           (8 * (BTREE_MAX_EDGES - (cp0 :: cps).length)) ∗
                                         RustBTreeChildrenAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep
                                           (fun _ _ => emp) curPtr (0 + 1) cps csRest) ⊢
                                        RustBTreeDyingFrameAt deallocOps.block (dyingStackParent stack)
                                          (dyingStackParentIdx stack) cp0 f0 := by
                                      unfold RustBTreeDyingFrameAt
                                      dsimp only [f0, BTreeDyingPtrFrame.curEdgeIdx, List.nil_append,
                                        List.length_nil]
                                      rw [list_unit_map_fst es]
                                      simp only [List.length_cons] at hcpLen hcsLen
                                      simp only [List.length_map]
                                      refine pure_sepConj_intro_left ⟨trivial, by omega, by omega, h200⟩ ?_
                                      rw [ptsTo_usizeListBytes_cons (curPtr + 104#64) cp0 cps h264]
                                      sep_perm
                                    have hrest' : rest = c0.toList.map Prod.fst ++
                                        (f0 :: stack).flatMap BTreeDyingPtrFrame.remToList := by
                                      rw [hrestEq, btreeNode_internal_toList_head es c0 csRest]
                                      simp only [List.flatMap_cons, List.append_assoc,
                                        BTreeDyingPtrFrame.remToList, f0]
                                      rw [list_unit_map_fst es]
                                    have hwf' : ∀ (i : Nat) (g : BTreeDyingPtrFrame),
                                        (f0 :: stack)[i]? = some g →
                                        ∀ c ∈ g.remChildren, BTreeHeightWf (m' + 1 + i) c ∧ BTreeEdgeCountWf c := by
                                      intro i g hg c hc
                                      cases i with
                                      | zero =>
                                          simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
                                          subst hg
                                          exact ⟨hhWf c (List.mem_cons_of_mem _ hc),
                                            heWf.2 c (List.mem_cons_of_mem _ hc)⟩
                                      | succ j =>
                                          simp only [List.getElem?_cons_succ] at hg
                                          have h := hstWf j g hg c hc
                                          simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
                                    have hp0 : dyingStackParent (f0 :: stack) = curPtr := rfl
                                    have hi0 : dyingStackParentIdx (f0 :: stack) = some 0 := rfl
                                    refine Entails.trans ?_ (ih outNodePtr cp0 outH outKv c0 (f0 :: stack)
                                      v1 v2 v3 houtNe (by omega)
                                      (hhWf c0 (List.mem_cons_self ..)) (heWf.2 c0 (List.mem_cons_self ..))
                                      hrest' hwf')
                                    rw [hp0, hi0]
                                    simp only [RustBTreeDyingStackAt]
                                    refine Entails.trans (by sep_perm : _ ⊢
                                      (deallocOps.block curPtr 200 ∗
                                       BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                                         curPtr (dyingStackParent stack) (dyingStackParentIdx stack) es ∗
                                       ptsTo (curPtr + 104#64) .full (leBytes64 cp0) ∗
                                       ptsTo (curPtr + 104#64 + 8#64) .full (usizeListBytes cps) ∗
                                       ptsToUninit (curPtr + BitVec.ofNat 64 (104 + 8 * (cp0 :: cps).length))
                                         (8 * (BTREE_MAX_EDGES - (cp0 :: cps).length)) ∗
                                       RustBTreeChildrenAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep
                                         (fun _ _ => emp) curPtr (0 + 1) cps csRest) ∗ _) ?_
                                    exact Entails.trans (sepConj_mono_left _ hf0Fold) (by sep_perm)
                  -- Helper: Block 19 (`0x118`) -> `0xb0` -> Block 14 step 1 -> `hBlk14_sub` / `hFinishCons`
                  have hBlk19 : ∀ (curH : Nat) (f : BTreeDyingPtrFrame)
                      (stackRest : List BTreeDyingPtrFrame) (curPtr : BitVec 64)
                      (k' : BitVec 64) (remKeys' : List (BitVec 64))
                      (cp0 : BitVec 64) (cps' : List (BitVec 64))
                      (c0 : BTreeNode (BitVec 64) Unit) (cs' : List (BTreeNode (BitVec 64) Unit))
                      (v1 v2 v3 : BitVec 64),
                      curH + 1 < 2 ^ 64 →
                      f.remKeys = k' :: remKeys' →
                      f.remChildPtrs = cp0 :: cps' →
                      f.remChildren = c0 :: cs' →
                      f.nodePtr ≠ 0#64 →
                      f.prevChildPtrs.length = f.prevKeys.length →
                      f.remChildPtrs.length = f.remChildren.length →
                      f.remChildren.length = f.remKeys.length →
                      (f.prevKeys ++ f.remKeys).length ≤ BTREE_CAPACITY →
                      k :: rest = f.remToList ++ stackRest.flatMap BTreeDyingPtrFrame.remToList →
                      (∀ c ∈ f.remChildren, BTreeHeightWf curH c ∧ BTreeEdgeCountWf c) →
                      (∀ (i : Nat) (g : BTreeDyingPtrFrame), stackRest[i]? = some g →
                        ∀ c ∈ g.remChildren, BTreeHeightWf (curH + 1 + i) c ∧ BTreeEdgeCountWf c) →
                      (ptsTo (iterPtr + 64#64) .full (leBytes64 (BitVec.ofNat 64 rest.length)) ∗
                       ptsToU64 iterPtr .full 1#64 ∗
                       ptsToU64 (iterPtr + 8#64) .full v1 ∗
                       ptsToU64 (iterPtr + 16#64) .full v2 ∗
                       ptsToU64 (iterPtr + 24#64) .full v3 ∗
                       ptsToUninit (iterPtr + 32#64) 32 ∗
                       ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 8 ∗
                       ptsToUninit (outPtr + 16#64) 8 ∗
                       RustBTreeDyingFrameAt deallocOps.block (dyingStackParent stackRest)
                         (dyingStackParentIdx stackRest) curPtr f ∗
                       RustBTreeDyingStackAt deallocOps.block f.nodePtr stackRest ∗
                       btreeDyingDonePoolInv deallocOps b0) ⊢
                        blkWp 19 [Val.int .w64 outPtr,
                          Val.int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 16 f.curEdgeIdx)),
                          Val.int .w64 f.nodePtr, Val.int .w64 (BitVec.ofNat 64 (curH + 1)),
                          Val.int .w64 iterPtr] := by
                    intro curH f stackRest curPtr k' remKeys' cp0 cps' c0 cs' v1 v2 v3
                      hHlt hfk hfp hfc hfNe hprevLen hremLen1 hremLen2 hcap hkrEq hfWf hstWf
                    have hprevLe : f.prevKeys.length ≤ BTREE_CAPACITY := by
                      simp only [List.length_append] at hcap; omega
                    have hze : BitVec.zeroExtend 64 (BitVec.ofNat 16 f.curEdgeIdx) =
                        BitVec.ofNat 64 f.prevKeys.length := by
                      apply BitVec.eq_of_toNat_eq
                      simp only [BTreeDyingPtrFrame.curEdgeIdx, BitVec.zeroExtend, BitVec.toNat_setWidth,
                        BitVec.toNat_ofNat]
                      simp only [BTREE_CAPACITY, BTREE_B] at hprevLe
                      omega
                    rw [hze]
                    prog_steps_block
                    have hHnz : (BitVec.ofNat 64 (curH + 1) != 0#64) = true := by
                      rw [bne_iff_ne]
                      intro h0
                      have h := congrArg BitVec.toNat h0
                      simp only [BitVec.toNat_ofNat] at h
                      rw [Nat.mod_eq_of_lt hHlt] at h
                      omega
                    simp only [hHnz, ↓reduceIte]
                    prog_steps_block
                    -- Open f to focus cp0 at slot `f.prevKeys.length + 1`
                    have hFopen :
                        RustBTreeDyingFrameAt deallocOps.block (dyingStackParent stackRest)
                          (dyingStackParentIdx stackRest) curPtr f ⊢
                        ⌜f.nodePtr.toNat + 200 ≤ 2 ^ 64⌝ ∗
                        deallocOps.block f.nodePtr 200 ∗
                        BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                          f.nodePtr (dyingStackParent stackRest) (dyingStackParentIdx stackRest)
                          ((f.prevKeys ++ f.remKeys).map (·, ())) ∗
                        ptsTo (f.nodePtr + 104#64) .full (usizeListBytes (f.prevChildPtrs ++ [curPtr])) ∗
                        ptsTo (f.nodePtr + 104#64 + BitVec.ofNat 64 (8 * (f.prevChildPtrs ++ [curPtr]).length))
                          .full (leBytes64 cp0) ∗
                        ptsTo (f.nodePtr + 104#64 + BitVec.ofNat 64 (8 * (f.prevChildPtrs ++ [curPtr]).length) + 8#64)
                          .full (usizeListBytes cps') ∗
                        ptsToUninit (f.nodePtr + BitVec.ofNat 64 (104 + 8 * (f.prevChildPtrs ++ curPtr :: cp0 :: cps').length))
                          (8 * (BTREE_MAX_EDGES - (f.prevChildPtrs ++ curPtr :: cp0 :: cps').length)) ∗
                        RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                          cp0 f.nodePtr (some (f.curEdgeIdx + 1)) c0 ∗
                        RustBTreeChildrenAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                          f.nodePtr (f.curEdgeIdx + 1 + 1) cps' cs' := by
                      unfold RustBTreeDyingFrameAt
                      dsimp only []
                      refine pure_sepConj_elim_left fun ⟨_, _, _, h200⟩ => ?_
                      refine pure_sepConj_intro_left h200 ?_
                      rw [hfp, hfc, rustBTreeChildrenAt_cons]
                      have hlistEq : f.prevChildPtrs ++ curPtr :: cp0 :: cps' =
                          (f.prevChildPtrs ++ [curPtr]) ++ cp0 :: cps' := by simp
                      have h264 : 8 * ((f.prevChildPtrs ++ [curPtr]).length + 1 + cps'.length) ≤ 2 ^ 64 := by
                        rw [hfk] at hcap
                        rw [hfp, hfc] at hremLen1
                        rw [hfc, hfk] at hremLen2
                        simp only [List.length_append, List.length_cons, List.length_nil] at hcap hremLen1 hremLen2 ⊢
                        simp only [BTREE_CAPACITY, BTREE_B] at hcap
                        omega
                      rw [hlistEq, ptsTo_usizeListBytes_focus (f.nodePtr + 104#64) (f.prevChildPtrs ++ [curPtr]) cp0 cps' h264]
                      rw [← hlistEq]
                      sep_perm
                    refine Entails.trans (by sep_perm : _ ⊢
                      RustBTreeDyingFrameAt deallocOps.block (dyingStackParent stackRest)
                        (dyingStackParentIdx stackRest) curPtr f ∗ _) ?_
                    refine Entails.trans (sepConj_mono_left _ hFopen) ?_
                    rw [sepConj_assoc]
                    refine pure_sepConj_elim_left fun h200 => ?_
                    have haddrEq :
                        f.nodePtr + BitVec.ofNat 64 f.prevKeys.length <<< 3 + 112#64 =
                        f.nodePtr + 104#64 + BitVec.ofNat 64 (8 * (f.prevChildPtrs ++ [curPtr]).length) := by
                      have hlenE : (f.prevChildPtrs ++ [curPtr]).length = f.prevKeys.length + 1 := by
                        simp [hprevLen]
                      rw [hlenE]
                      have hle11 : f.prevKeys.length ≤ 11 := by simpa [BTREE_CAPACITY, BTREE_B] using hprevLe
                      have hsh : BitVec.ofNat 64 f.prevKeys.length <<< 3 =
                          BitVec.ofNat 64 (8 * f.prevKeys.length) := by
                        apply BitVec.eq_of_toNat_eq
                        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
                        omega
                      rw [hsh]
                      have h8 : BitVec.ofNat 64 (8 * (f.prevKeys.length + 1)) =
                          BitVec.ofNat 64 (8 * f.prevKeys.length) + 8#64 := by
                        apply BitVec.eq_of_toNat_eq
                        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
                        omega
                      rw [h8]; bv_omega
                    rw [haddrEq]
                    let f' : BTreeDyingPtrFrame := {
                      nodePtr := f.nodePtr
                      prevKeys := f.prevKeys ++ [k']
                      remKeys := remKeys'
                      prevChildPtrs := f.prevChildPtrs ++ [curPtr]
                      remChildPtrs := cps'
                      remChildren := cs'
                    }
                    have h264 : 8 * ((f.prevChildPtrs ++ [curPtr]).length + 1 + cps'.length) ≤ 2 ^ 64 := by
                      rw [hfk] at hcap
                      rw [hfp, hfc] at hremLen1
                      rw [hfc, hfk] at hremLen2
                      simp only [List.length_append, List.length_cons, List.length_nil] at hcap hremLen1 hremLen2 ⊢
                      simp only [BTREE_CAPACITY, BTREE_B] at hcap
                      omega
                    have hf'Fold :
                        (deallocOps.block f.nodePtr 200 ∗
                         BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                           f.nodePtr (dyingStackParent stackRest) (dyingStackParentIdx stackRest)
                           ((f.prevKeys ++ f.remKeys).map (·, ())) ∗
                         ptsTo (f.nodePtr + 104#64) .full (usizeListBytes (f.prevChildPtrs ++ [curPtr])) ∗
                         ptsTo (f.nodePtr + 104#64 + BitVec.ofNat 64 (8 * (f.prevChildPtrs ++ [curPtr]).length))
                           .full (leBytes64 cp0) ∗
                         ptsTo (f.nodePtr + 104#64 + BitVec.ofNat 64 (8 * (f.prevChildPtrs ++ [curPtr]).length) + 8#64)
                           .full (usizeListBytes cps') ∗
                         ptsToUninit (f.nodePtr + BitVec.ofNat 64 (104 + 8 * (f.prevChildPtrs ++ curPtr :: cp0 :: cps').length))
                           (8 * (BTREE_MAX_EDGES - (f.prevChildPtrs ++ curPtr :: cp0 :: cps').length)) ∗
                         RustBTreeChildrenAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                           f.nodePtr (f.curEdgeIdx + 1 + 1) cps' cs') ⊢
                        RustBTreeDyingFrameAt deallocOps.block (dyingStackParent stackRest)
                          (dyingStackParentIdx stackRest) cp0 f' := by
                      unfold RustBTreeDyingFrameAt
                      dsimp only [f', BTreeDyingPtrFrame.curEdgeIdx]
                      have hkeysEq : (f.prevKeys ++ [k']) ++ remKeys' = f.prevKeys ++ f.remKeys := by
                        rw [hfk]; simp
                      have hptrsEq : (f.prevChildPtrs ++ [curPtr]) ++ cp0 :: cps' =
                          f.prevChildPtrs ++ curPtr :: cp0 :: cps' := by simp
                      have hidxEq : (f.prevKeys ++ [k']).length = f.curEdgeIdx + 1 := by
                        simp [BTreeDyingPtrFrame.curEdgeIdx]
                      rw [hkeysEq, hidxEq]
                      rw [hfp, hfc] at hremLen1
                      rw [hfc, hfk] at hremLen2
                      simp only [List.length_cons] at hremLen1 hremLen2
                      refine pure_sepConj_intro_left ⟨by simp [hprevLen, BTreeDyingPtrFrame.curEdgeIdx],
                        by omega, by omega, h200⟩ ?_
                      rw [ptsTo_usizeListBytes_focus (f.nodePtr + 104#64) (f.prevChildPtrs ++ [curPtr]) cp0 cps' h264]
                      rw [hptrsEq]
                      sep_perm
                    have hrest' : rest = c0.toList.map Prod.fst ++
                        (f' :: stackRest).flatMap BTreeDyingPtrFrame.remToList := by
                      have hcons := dyingFrame_remToList_cons f k' remKeys' c0 cs' hfk hfc curPtr cps'
                      rw [hcons] at hkrEq
                      simp only [List.cons_append, List.cons.injEq] at hkrEq
                      rw [hkrEq.2]
                      simp only [List.flatMap_cons, List.append_assoc, BTreeDyingPtrFrame.remToList, f']
                    have hc0Wf := hfWf c0 (by rw [hfc]; exact List.mem_cons_self ..)
                    have hwf' : ∀ (i : Nat) (g : BTreeDyingPtrFrame),
                        (f' :: stackRest)[i]? = some g →
                        ∀ c ∈ g.remChildren, BTreeHeightWf (curH + i) c ∧ BTreeEdgeCountWf c := by
                      intro i g hg c hc
                      cases i with
                      | zero =>
                          simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
                          subst hg
                          exact hfWf c (by rw [hfc]; exact List.mem_cons_of_mem _ hc)
                      | succ j =>
                          simp only [List.getElem?_cons_succ] at hg
                          have h := hstWf j g hg c hc
                          simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
                    have hp' : dyingStackParent (f' :: stackRest) = f.nodePtr := rfl
                    have hi' : dyingStackParentIdx (f' :: stackRest) = some (f.curEdgeIdx + 1) := by
                      simp [dyingStackParentIdx, f', BTreeDyingPtrFrame.curEdgeIdx]
                    cases curH with
                    | zero =>
                        cases c0 with
                        | internal _ _ => exact False.elim (btreeHeightWf_zero_internal hc0Wf.1)
                        | leaf leafEs =>
                            rw [rustBTreeNodeAt_leaf_eq]
                            prog_steps
                            have hrestLeaf : rest = leafEs.map Prod.fst ++
                                (f' :: stackRest).flatMap BTreeDyingPtrFrame.remToList := by
                              simpa [BTreeNode.toList_leaf] using hrest'
                            have hleafEq : (([] ++ leafEs.map Prod.fst).map (·, ())) = leafEs := by
                              simpa using list_unit_map_fst leafEs
                            refine Entails.trans ?_ (hFinishCons f.nodePtr cp0 1 f.prevKeys.length
                              [] (leafEs.map Prod.fst) (f' :: stackRest) hfNe hrestLeaf
                              (fun i g hg c hc => by simpa using hwf' i g hg c hc))
                            rw [hp', hi', hleafEq]
                            simp only [RustBTreeDyingStackAt, List.length_nil]
                            refine Entails.trans (by sep_perm : _ ⊢
                              (deallocOps.block f.nodePtr 200 ∗
                               BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                                 f.nodePtr (dyingStackParent stackRest) (dyingStackParentIdx stackRest)
                                 ((f.prevKeys ++ f.remKeys).map (·, ())) ∗
                               ptsTo (f.nodePtr + 104#64) .full (usizeListBytes (f.prevChildPtrs ++ [curPtr])) ∗
                               ptsTo (f.nodePtr + 104#64 + BitVec.ofNat 64 (8 * (f.prevChildPtrs ++ [curPtr]).length))
                                 .full (leBytes64 cp0) ∗
                               ptsTo (f.nodePtr + 104#64 + BitVec.ofNat 64 (8 * (f.prevChildPtrs ++ [curPtr]).length) + 8#64)
                                 .full (usizeListBytes cps') ∗
                               ptsToUninit (f.nodePtr + BitVec.ofNat 64 (104 + 8 * (f.prevChildPtrs ++ curPtr :: cp0 :: cps').length))
                                 (8 * (BTREE_MAX_EDGES - (f.prevChildPtrs ++ curPtr :: cp0 :: cps').length)) ∗
                               RustBTreeChildrenAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                                 f.nodePtr (f.curEdgeIdx + 1 + 1) cps' cs') ∗ _) ?_
                            exact Entails.trans (sepConj_mono_left _ hf'Fold) (by sep_perm)
                    | succ m =>
                        prog_steps_block
                        have hbvNe : (BitVec.ofNat 64 (m + 1 + 1) != 1#64) = true := by
                          rw [bne_iff_ne]
                          intro hEq
                          have h := congrArg BitVec.toNat hEq
                          simp only [BitVec.toNat_ofNat] at h
                          rw [Nat.mod_eq_of_lt hHlt] at h
                          omega
                        have hbvSub : BitVec.ofNat 64 (m + 1 + 1) - 1#64 =
                            BitVec.ofNat 64 (m + 1) := by
                          apply BitVec.eq_of_toNat_eq
                          have hlt1 : m + 1 < 2 ^ 64 := by omega
                          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
                            Nat.mod_eq_of_lt hHlt, Nat.mod_eq_of_lt hlt1]
                          omega
                        simp only [hbvNe, ↓reduceIte, hbvSub]
                        refine Entails.trans ?_ (hBlk14_sub m f.nodePtr cp0 (m + 2) f.prevKeys.length
                          c0 (f' :: stackRest) v1 v2 v3 hfNe (by omega) hc0Wf.1 hc0Wf.2 hrest' hwf')
                        rw [hp', hi']
                        simp only [RustBTreeDyingStackAt]
                        refine Entails.trans (by sep_perm : _ ⊢
                          (deallocOps.block f.nodePtr 200 ∗
                           BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                             f.nodePtr (dyingStackParent stackRest) (dyingStackParentIdx stackRest)
                             ((f.prevKeys ++ f.remKeys).map (·, ())) ∗
                           ptsTo (f.nodePtr + 104#64) .full (usizeListBytes (f.prevChildPtrs ++ [curPtr])) ∗
                           ptsTo (f.nodePtr + 104#64 + BitVec.ofNat 64 (8 * (f.prevChildPtrs ++ [curPtr]).length))
                             .full (leBytes64 cp0) ∗
                           ptsTo (f.nodePtr + 104#64 + BitVec.ofNat 64 (8 * (f.prevChildPtrs ++ [curPtr]).length) + 8#64)
                             .full (usizeListBytes cps') ∗
                           ptsToUninit (f.nodePtr + BitVec.ofNat 64 (104 + 8 * (f.prevChildPtrs ++ curPtr :: cp0 :: cps').length))
                             (8 * (BTREE_MAX_EDGES - (f.prevChildPtrs ++ curPtr :: cp0 :: cps').length)) ∗
                           RustBTreeChildrenAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                             f.nodePtr (f.curEdgeIdx + 1 + 1) cps' cs') ∗ _) ?_
                        exact Entails.trans (sepConj_mono_left _ hf'Fold) (by sep_perm)
                  -- Helper: Block 17 (`0xe0`) ascend-and-dealloc loop
                  have hBlk17 : ∀ (stack : List BTreeDyingPtrFrame) (curH : Nat)
                      (curPtr v1 v2 v3 : BitVec 64) (curOwn : SepProp),
                      curH + stack.length < 2 ^ 64 →
                      k :: rest = stack.flatMap BTreeDyingPtrFrame.remToList →
                      (∀ (i : Nat) (g : BTreeDyingPtrFrame), stack[i]? = some g →
                        ∀ c ∈ g.remChildren, BTreeHeightWf (curH + i) c ∧ BTreeEdgeCountWf c) →
                      ((ptsToU64 curPtr .full (dyingStackParent stack) ∗
                        parentIdxSlot curPtr (dyingStackParentIdx stack) ∗
                        curOwn) ⊢
                        |==> (deallocOps.block curPtr (if curH = 0 then 104 else 200) ∗
                          ptsToUninit curPtr (if curH = 0 then 104 else 200))) →
                      (ptsTo (iterPtr + 64#64) .full (leBytes64 (BitVec.ofNat 64 rest.length)) ∗
                       ptsToU64 iterPtr .full 1#64 ∗
                       ptsToU64 (iterPtr + 8#64) .full v1 ∗
                       ptsToU64 (iterPtr + 16#64) .full v2 ∗
                       ptsToU64 (iterPtr + 24#64) .full v3 ∗
                       ptsToUninit (iterPtr + 32#64) 32 ∗
                       ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 8 ∗
                       ptsToUninit (outPtr + 16#64) 8 ∗
                       curOwn ∗
                       ptsToU64 curPtr .full (dyingStackParent stack) ∗
                       parentIdxSlot curPtr (dyingStackParentIdx stack) ∗
                       RustBTreeDyingStackAt deallocOps.block curPtr stack ∗
                       btreeDyingDonePoolInv deallocOps b0) ⊢
                        blkWp 17 [Val.int .w64 curPtr, Val.int .w64 outPtr,
                          Val.int .w64 (BitVec.ofNat 64 curH), Val.int .w64 iterPtr,
                          Val.int .w64 200#64, Val.int .w64 104#64] := by
                    intro stack
                    induction stack with
                    | nil =>
                        intro _ _ _ _ _ _ _ hkr _ _
                        simp at hkr
                    | cons f stackRest ih =>
                        intro curH curPtr v1 v2 v3 curOwn hHlt hkr hstWf hRecl
                        have hp0 : dyingStackParent (f :: stackRest) = f.nodePtr := rfl
                        have hi0 : dyingStackParentIdx (f :: stackRest) = some f.curEdgeIdx := rfl
                        rw [hp0, hi0] at hRecl ⊢
                        dsimp only [parentIdxSlot] at hRecl ⊢
                        simp only [RustBTreeDyingStackAt]
                        refine Entails.trans (by sep_perm : _ ⊢
                          RustBTreeDyingFrameAt deallocOps.block (dyingStackParent stackRest)
                            (dyingStackParentIdx stackRest) curPtr f ∗ _) ?_
                        refine Entails.trans (sepConj_mono_left _
                          (dyingFrame_extract_pure deallocOps.block (dyingStackParent stackRest)
                            (dyingStackParentIdx stackRest) curPtr f)) ?_
                        rw [sepConj_assoc]
                        refine pure_sepConj_elim_left fun ⟨hfNe, hprevLen, hremLen1, hremLen2, hcap⟩ => ?_
                        have hcurHlt : curH < 2 ^ 64 := by simp at hHlt; omega
                        have hCondEq : (BitVec.ofNat 64 curH == 0#64) = decide (curH = 0) := by
                          by_cases hz : curH = 0
                          · subst hz; decide
                          · rw [decide_eq_false hz, beq_eq_false_iff_ne]
                            intro h0
                            have h := congrArg BitVec.toNat h0
                            simp only [BitVec.toNat_ofNat] at h
                            rw [Nat.mod_eq_of_lt hcurHlt] at h
                            exact hz h
                        -- Step Block 17 -> check f.nodePtr ≠ 0 -> Block 18 up to Op.call 0 1 (dealloc)
                        prog_steps_block
                        have hfBeq : (f.nodePtr == 0#64) = false := beq_eq_false_iff_ne.mpr hfNe
                        simp only [hfBeq, Bool.false_eq_true, ↓reduceIte]
                        prog_steps_block
                        have hSzBv : (if (BitVec.ofNat 64 curH == 0#64) = true then 104#64 else 200#64) =
                            BitVec.ofNat 64 (if curH = 0 then 104 else 200) := by
                          by_cases hz : curH = 0
                          · subst hz; decide
                          · simp only [hz, ↓reduceIte, hCondEq]; rfl
                        rw [hSzBv]
                        -- Invoke dealloc on curPtr
                        let F_after :=
                          ptsTo (iterPtr + 64#64) .full (leBytes64 (BitVec.ofNat 64 rest.length)) ∗
                          ptsToU64 iterPtr .full 1#64 ∗
                          ptsToU64 (iterPtr + 8#64) .full v1 ∗
                          ptsToU64 (iterPtr + 16#64) .full v2 ∗
                          ptsToU64 (iterPtr + 24#64) .full v3 ∗
                          ptsToUninit (iterPtr + 32#64) 32 ∗
                          ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 8 ∗
                          ptsToUninit (outPtr + 16#64) 8 ∗
                          RustBTreeDyingFrameAt deallocOps.block (dyingStackParent stackRest)
                            (dyingStackParentIdx stackRest) curPtr f ∗
                          RustBTreeDyingStackAt deallocOps.block f.nodePtr stackRest
                        refine hDeallocCall
                          (F := F_after)
                          (curOwn := ptsToU64 curPtr .full f.nodePtr ∗
                            ptsToU16 (curPtr + 96#64) .full (BitVec.ofNat 16 f.curEdgeIdx) ∗
                            curOwn)
                          (curPtr := curPtr)
                          (sz := if curH = 0 then 104 else 200)
                          rfl rfl (by by_cases hz : curH = 0 <;> simp [hz])
                          (by dsimp only [F_after]; sep_perm) hRecl ?_
                        dsimp only [F_after]
                        -- Open f's node data to read [f.nodePtr + 98#64] (parentLen)
                        have hfOpen :
                            RustBTreeDyingFrameAt deallocOps.block (dyingStackParent stackRest)
                              (dyingStackParentIdx stackRest) curPtr f ⊢
                            ⌜f.nodePtr.toNat % 8 = 0 ∧ f.nodePtr.toNat + 104 ≤ 2 ^ 64 ∧
                              f.nodePtr.toNat + 200 ≤ 2 ^ 64⌝ ∗
                            deallocOps.block f.nodePtr 200 ∗
                            ptsToU64 f.nodePtr .full (dyingStackParent stackRest) ∗
                            parentIdxSlot f.nodePtr (dyingStackParentIdx stackRest) ∗
                            ptsToU16 (f.nodePtr + 98#64) .full
                              (BitVec.ofNat 16 ((f.prevKeys ++ f.remKeys).map (·, ())).length) ∗
                            ptsToUninit (f.nodePtr + 100#64) 4 ∗
                            ptsTo (f.nodePtr + 8#64) .full
                              (usizeListBytes (((f.prevKeys ++ f.remKeys).map (·, ())).map Prod.fst)) ∗
                            ptsToUninit (f.nodePtr + BitVec.ofNat 64 (8 + 8 * ((f.prevKeys ++ f.remKeys).map (·, ())).length))
                              (8 * (BTREE_CAPACITY - ((f.prevKeys ++ f.remKeys).map (·, ())).length)) ∗
                            ptsTo (f.nodePtr + 104#64) .full (usizeListBytes (f.prevChildPtrs ++ curPtr :: f.remChildPtrs)) ∗
                            ptsToUninit (f.nodePtr + BitVec.ofNat 64 (104 + 8 * (f.prevChildPtrs ++ curPtr :: f.remChildPtrs).length))
                              (8 * (BTREE_MAX_EDGES - (f.prevChildPtrs ++ curPtr :: f.remChildPtrs).length)) ∗
                            RustBTreeChildrenAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                              f.nodePtr (f.curEdgeIdx + 1) f.remChildPtrs f.remChildren := by
                          unfold RustBTreeDyingFrameAt
                          dsimp only []
                          refine pure_sepConj_elim_left fun ⟨_, _, _, h200⟩ => ?_
                          refine Entails.trans (by sep_perm : _ ⊢
                            BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                              f.nodePtr (dyingStackParent stackRest) (dyingStackParentIdx stackRest)
                              ((f.prevKeys ++ f.remKeys).map (·, ())) ∗ _) ?_
                          refine Entails.trans (sepConj_mono_left _
                            (btreeNodeDataAt_usize_open f.nodePtr (dyingStackParent stackRest)
                              (dyingStackParentIdx stackRest) ((f.prevKeys ++ f.remKeys).map (·, ())))) ?_
                          rw [sepConj_assoc]
                          refine pure_sepConj_elim_left fun ⟨_, hmod, h104, _⟩ => ?_
                          exact pure_sepConj_intro_left ⟨hmod, h104, h200⟩ (by sep_perm)
                        refine Entails.trans (by sep_perm : _ ⊢
                          RustBTreeDyingFrameAt deallocOps.block (dyingStackParent stackRest)
                            (dyingStackParentIdx stackRest) curPtr f ∗ _) ?_
                        refine Entails.trans (sepConj_mono_left _ hfOpen) ?_
                        rw [sepConj_assoc]
                        refine pure_sepConj_elim_left fun ⟨hfMod, hf104, hf200⟩ => ?_
                        prog_steps_block
                        have hAdd1 : BitVec.ofNat 64 curH + 1#64 = BitVec.ofNat 64 (curH + 1) := by
                          apply BitVec.eq_of_toNat_eq
                          have hlt1 : curH + 1 < 2 ^ 64 := by simp at hHlt; omega
                          simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
                            Nat.mod_eq_of_lt hcurHlt, Nat.mod_eq_of_lt hlt1]
                        cases hfk : f.remKeys with
                        | nil =>
                            have hfc : f.remChildren = [] :=
                              List.eq_nil_of_length_eq_zero (by rw [hremLen2, hfk]; rfl)
                            have hfp : f.remChildPtrs = [] :=
                              List.eq_nil_of_length_eq_zero (by rw [hremLen1, hfc]; rfl)
                            have hUle :
                                (BitVec.zeroExtend 32 (BitVec.ofNat 16 ((f.prevKeys ++ []).map (·, ())).length)).ule
                                  (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 f.curEdgeIdx))) = true := by
                              rw [BitVec.ule_eq_decide, decide_eq_true_eq]
                              simp only [List.append_nil, List.length_map, BTreeDyingPtrFrame.curEdgeIdx,
                                BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
                              simp only [hfk, List.append_nil, BTREE_CAPACITY, BTREE_B] at hcap
                              omega
                            simp only [hUle, ↓reduceIte, hAdd1]
                            have hkrRest : k :: rest = stackRest.flatMap BTreeDyingPtrFrame.remToList := by
                              have hfnil : f.remToList = [] :=
                                (dyingFrame_remToList_nil_iff f hremLen2).mpr hfk
                              simpa [List.flatMap_cons, hfnil] using hkr
                            have hwfRest : ∀ (i : Nat) (g : BTreeDyingPtrFrame),
                                stackRest[i]? = some g →
                                ∀ c ∈ g.remChildren, BTreeHeightWf (curH + 1 + i) c ∧ BTreeEdgeCountWf c := by
                              intro i g hg c hc
                              have h := hstWf (i + 1) g (by simpa using hg) c hc
                              simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
                            have hHlt' : curH + 1 + stackRest.length < 2 ^ 64 := by
                              simp only [List.length_cons] at hHlt; omega
                            let fRestOwn :=
                              deallocOps.block f.nodePtr 200 ∗
                              ptsToU16 (f.nodePtr + 98#64) .full
                                (BitVec.ofNat 16 ((f.prevKeys ++ []).map (·, ())).length) ∗
                              ptsToUninit (f.nodePtr + 100#64) 4 ∗
                              ptsTo (f.nodePtr + 8#64) .full
                                (usizeListBytes (((f.prevKeys ++ []).map (·, ())).map Prod.fst)) ∗
                              ptsToUninit (f.nodePtr + BitVec.ofNat 64 (8 + 8 * ((f.prevKeys ++ []).map (·, ())).length))
                                (8 * (BTREE_CAPACITY - ((f.prevKeys ++ []).map (·, ())).length)) ∗
                              ptsTo (f.nodePtr + 104#64) .full (usizeListBytes (f.prevChildPtrs ++ curPtr :: f.remChildPtrs)) ∗
                              ptsToUninit (f.nodePtr + BitVec.ofNat 64 (104 + 8 * (f.prevChildPtrs ++ curPtr :: f.remChildPtrs).length))
                                (8 * (BTREE_MAX_EDGES - (f.prevChildPtrs ++ curPtr :: f.remChildPtrs).length))
                            have hReclF :
                                (ptsToU64 f.nodePtr .full (dyingStackParent stackRest) ∗
                                 parentIdxSlot f.nodePtr (dyingStackParentIdx stackRest) ∗
                                 fRestOwn) ⊢
                                |==> (deallocOps.block f.nodePtr (if curH + 1 = 0 then 104 else 200) ∗
                                  ptsToUninit f.nodePtr (if curH + 1 = 0 then 104 else 200)) := by
                              simp only [Nat.add_one_ne_zero, ↓reduceIte]
                              refine Entails.trans ?_ (dyingFrame_reclaim_200 deallocOps.block
                                (dyingStackParent stackRest) (dyingStackParentIdx stackRest) curPtr f hfc)
                              unfold RustBTreeDyingFrameAt
                              dsimp only [fRestOwn]
                              refine pure_sepConj_intro_left ⟨hprevLen, hremLen1, hremLen2, hf200⟩ ?_
                              have hchNil :
                                  RustBTreeChildrenAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep
                                    (fun _ _ => emp) f.nodePtr (f.curEdgeIdx + 1) f.remChildPtrs f.remChildren = emp := by
                                rw [hfp, hfc, rustBTreeChildrenAt_nil]
                              rw [hchNil, hfk]
                              have hlenLe : ((f.prevKeys ++ []).map (·, ())).length ≤ BTREE_CAPACITY := by
                                simpa [hfk] using hcap
                              refine Entails.trans (by sep_perm : _ ⊢
                                (ptsToU64 f.nodePtr .full (dyingStackParent stackRest) ∗
                                 parentIdxSlot f.nodePtr (dyingStackParentIdx stackRest) ∗
                                 ptsToU16 (f.nodePtr + 98#64) .full
                                   (BitVec.ofNat 16 ((f.prevKeys ++ []).map (·, ())).length) ∗
                                 ptsToUninit (f.nodePtr + 100#64) 4 ∗
                                 ptsTo (f.nodePtr + 8#64) .full
                                   (usizeListBytes (((f.prevKeys ++ []).map (·, ())).map Prod.fst)) ∗
                                 ptsToUninit (f.nodePtr + BitVec.ofNat 64 (8 + 8 * ((f.prevKeys ++ []).map (·, ())).length))
                                   (8 * (BTREE_CAPACITY - ((f.prevKeys ++ []).map (·, ())).length))) ∗ _) ?_
                              refine Entails.trans (sepConj_mono_left _
                                (btreeNodeDataAt_usize_fold f.nodePtr (dyingStackParent stackRest)
                                  (dyingStackParentIdx stackRest) ((f.prevKeys ++ []).map (·, ()))
                                  hfNe hfMod hf104 hlenLe)) ?_
                              sep_perm
                            refine Entails.trans ?_ (ih (curH + 1) f.nodePtr v1 v2 v3 fRestOwn
                              hHlt' hkrRest hwfRest hReclF)
                            rw [hfp, hfc, rustBTreeChildrenAt_nil]
                            dsimp only [fRestOwn]
                            rw [hfp]
                            sep_perm
                        | cons k' remKeys' =>
                            cases hfc : f.remChildren with
                            | nil => simp [hfk, hfc] at hremLen2
                            | cons c0 cs' =>
                                cases hfp : f.remChildPtrs with
                                | nil => simp [hfp, hfc] at hremLen1
                                | cons cp0 cps' =>
                                    have hUle :
                                        (BitVec.zeroExtend 32 (BitVec.ofNat 16 ((f.prevKeys ++ k' :: remKeys').map (·, ())).length)).ule
                                          (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 f.curEdgeIdx))) = false := by
                                      rw [BitVec.ule_eq_decide, decide_eq_false_iff_not]
                                      simp only [List.length_map, List.length_append, List.length_cons,
                                        BTreeDyingPtrFrame.curEdgeIdx, BitVec.zeroExtend, BitVec.truncate,
                                        BitVec.toNat_setWidth, BitVec.toNat_ofNat]
                                      simp only [hfk, List.length_append, List.length_cons, BTREE_CAPACITY, BTREE_B] at hcap
                                      omega
                                    simp only [hUle, Bool.false_eq_true, ↓reduceIte, hAdd1]
                                    have hHlt' : curH + 1 < 2 ^ 64 := by simp at hHlt; omega
                                    have hkrF : k :: rest = f.remToList ++ stackRest.flatMap BTreeDyingPtrFrame.remToList := by
                                      simpa [List.flatMap_cons] using hkr
                                    have hfWf : ∀ c ∈ f.remChildren, BTreeHeightWf curH c ∧ BTreeEdgeCountWf c := by
                                      intro c hc
                                      simpa using hstWf 0 f rfl c hc
                                    have hwfRest : ∀ (i : Nat) (g : BTreeDyingPtrFrame),
                                        stackRest[i]? = some g →
                                        ∀ c ∈ g.remChildren, BTreeHeightWf (curH + 1 + i) c ∧ BTreeEdgeCountWf c := by
                                      intro i g hg c hc
                                      have h := hstWf (i + 1) g (by simpa using hg) c hc
                                      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
                                    have hfFold :
                                        (deallocOps.block f.nodePtr 200 ∗
                                         ptsToU64 f.nodePtr .full (dyingStackParent stackRest) ∗
                                         parentIdxSlot f.nodePtr (dyingStackParentIdx stackRest) ∗
                                         ptsToU16 (f.nodePtr + 98#64) .full
                                           (BitVec.ofNat 16 ((f.prevKeys ++ k' :: remKeys').map (·, ())).length) ∗
                                         ptsToUninit (f.nodePtr + 100#64) 4 ∗
                                         ptsTo (f.nodePtr + 8#64) .full
                                           (usizeListBytes (((f.prevKeys ++ k' :: remKeys').map (·, ())).map Prod.fst)) ∗
                                         ptsToUninit (f.nodePtr + BitVec.ofNat 64 (8 + 8 * ((f.prevKeys ++ k' :: remKeys').map (·, ())).length))
                                           (8 * (BTREE_CAPACITY - ((f.prevKeys ++ k' :: remKeys').map (·, ())).length)) ∗
                                         ptsTo (f.nodePtr + 104#64) .full (usizeListBytes (f.prevChildPtrs ++ curPtr :: cp0 :: cps')) ∗
                                         ptsToUninit (f.nodePtr + BitVec.ofNat 64 (104 + 8 * (f.prevChildPtrs ++ curPtr :: cp0 :: cps').length))
                                           (8 * (BTREE_MAX_EDGES - (f.prevChildPtrs ++ curPtr :: cp0 :: cps').length)) ∗
                                         RustBTreeChildrenAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                                           f.nodePtr (f.curEdgeIdx + 1) (cp0 :: cps') (c0 :: cs')) ⊢
                                        RustBTreeDyingFrameAt deallocOps.block (dyingStackParent stackRest)
                                          (dyingStackParentIdx stackRest) curPtr f := by
                                      unfold RustBTreeDyingFrameAt
                                      dsimp only []
                                      refine pure_sepConj_intro_left ⟨hprevLen, hremLen1, hremLen2, hf200⟩ ?_
                                      rw [hfk, hfp, hfc]
                                      have hlenLe : ((f.prevKeys ++ k' :: remKeys').map (·, ())).length ≤ BTREE_CAPACITY := by
                                        simpa [hfk] using hcap
                                      refine Entails.trans (by sep_perm : _ ⊢
                                        (ptsToU64 f.nodePtr .full (dyingStackParent stackRest) ∗
                                         parentIdxSlot f.nodePtr (dyingStackParentIdx stackRest) ∗
                                         ptsToU16 (f.nodePtr + 98#64) .full
                                           (BitVec.ofNat 16 ((f.prevKeys ++ k' :: remKeys').map (·, ())).length) ∗
                                         ptsToUninit (f.nodePtr + 100#64) 4 ∗
                                         ptsTo (f.nodePtr + 8#64) .full
                                           (usizeListBytes (((f.prevKeys ++ k' :: remKeys').map (·, ())).map Prod.fst)) ∗
                                         ptsToUninit (f.nodePtr + BitVec.ofNat 64 (8 + 8 * ((f.prevKeys ++ k' :: remKeys').map (·, ())).length))
                                           (8 * (BTREE_CAPACITY - ((f.prevKeys ++ k' :: remKeys').map (·, ())).length))) ∗ _) ?_
                                      refine Entails.trans (sepConj_mono_left _
                                        (btreeNodeDataAt_usize_fold f.nodePtr (dyingStackParent stackRest)
                                          (dyingStackParentIdx stackRest) ((f.prevKeys ++ k' :: remKeys').map (·, ()))
                                          hfNe hfMod hf104 hlenLe)) ?_
                                      sep_perm
                                    refine Entails.trans ?_ (hBlk19 curH f stackRest curPtr k' remKeys'
                                      cp0 cps' c0 cs' v1 v2 v3 hHlt' hfk hfp hfc hfNe hprevLen
                                      hremLen1 hremLen2 hcap hkrF hfWf hwfRest)
                                    refine Entails.trans (by sep_perm : _ ⊢
                                      (deallocOps.block f.nodePtr 200 ∗
                                       ptsToU64 f.nodePtr .full (dyingStackParent stackRest) ∗
                                       parentIdxSlot f.nodePtr (dyingStackParentIdx stackRest) ∗
                                       ptsToU16 (f.nodePtr + 98#64) .full
                                         (BitVec.ofNat 16 ((f.prevKeys ++ k' :: remKeys').map (·, ())).length) ∗
                                       ptsToUninit (f.nodePtr + 100#64) 4 ∗
                                       ptsTo (f.nodePtr + 8#64) .full
                                         (usizeListBytes (((f.prevKeys ++ k' :: remKeys').map (·, ())).map Prod.fst)) ∗
                                       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (8 + 8 * ((f.prevKeys ++ k' :: remKeys').map (·, ())).length))
                                         (8 * (BTREE_CAPACITY - ((f.prevKeys ++ k' :: remKeys').map (·, ())).length)) ∗
                                       ptsTo (f.nodePtr + 104#64) .full (usizeListBytes (f.prevChildPtrs ++ curPtr :: cp0 :: cps')) ∗
                                       ptsToUninit (f.nodePtr + BitVec.ofNat 64 (104 + 8 * (f.prevChildPtrs ++ curPtr :: cp0 :: cps').length))
                                         (8 * (BTREE_MAX_EDGES - (f.prevChildPtrs ++ curPtr :: cp0 :: cps').length)) ∗
                                       RustBTreeChildrenAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                                         f.nodePtr (f.curEdgeIdx + 1) (cp0 :: cps') (c0 :: cs')) ∗ _) ?_
                                    refine Entails.trans (sepConj_mono_left _ hfFold) ?_
                                    sep_perm
                  -- Helper: Block 11 (`0x98`) check leaf remaining keys vs ascend
                  have hBlk11 : ∀ (leafPtr v1 v2 v3 : BitVec 64)
                      (prevKeys remLeafKeys : List (BitVec 64))
                      (stack : List BTreeDyingPtrFrame),
                      k :: rest = remLeafKeys ++ stack.flatMap BTreeDyingPtrFrame.remToList →
                      (∀ (i : Nat) (g : BTreeDyingPtrFrame), stack[i]? = some g →
                        ∀ c ∈ g.remChildren, BTreeHeightWf i c ∧ BTreeEdgeCountWf c) →
                      (ptsTo (iterPtr + 64#64) .full (leBytes64 (BitVec.ofNat 64 rest.length)) ∗
                       ptsToU64 iterPtr .full 1#64 ∗
                       ptsToU64 (iterPtr + 8#64) .full v1 ∗
                       ptsToU64 (iterPtr + 16#64) .full v2 ∗
                       ptsToU64 (iterPtr + 24#64) .full v3 ∗
                       ptsToUninit (iterPtr + 32#64) 32 ∗
                       ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 8 ∗
                       ptsToUninit (outPtr + 16#64) 8 ∗
                       RustBTreeLeafAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                         leafPtr (dyingStackParent stack) (dyingStackParentIdx stack)
                         ((prevKeys ++ remLeafKeys).map (·, ())) ∗
                       RustBTreeDyingStackAt deallocOps.block leafPtr stack ∗
                       btreeDyingDonePoolInv deallocOps b0) ⊢
                        blkWp 11 [Val.int .w64 iterPtr, Val.int .w64 leafPtr, Val.int .w64 outPtr,
                          Val.int .w64 0#64, Val.int .w64 (BitVec.ofNat 64 prevKeys.length)] := by
                    intro leafPtr v1 v2 v3 prevKeys remLeafKeys stack hkr hstWf
                    rw [rustBTreeLeafAt_usize_eq]
                    refine Entails.trans (by sep_perm : _ ⊢
                      BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp) leafPtr
                        (dyingStackParent stack) (dyingStackParentIdx stack)
                        ((prevKeys ++ remLeafKeys).map (·, ())) ∗ _) ?_
                    refine Entails.trans (sepConj_mono_left _
                      (btreeNodeDataAt_usize_open leafPtr (dyingStackParent stack)
                        (dyingStackParentIdx stack) ((prevKeys ++ remLeafKeys).map (·, ())))) ?_
                    rw [sepConj_assoc]
                    refine pure_sepConj_elim_left fun ⟨hleafNe, hleafMod, hleaf104, hleafLen⟩ => ?_
                    prog_steps_block
                    cases remLeafKeys with
                    | cons k' remLeaf' =>
                        have hUle :
                            (BitVec.zeroExtend 64 (BitVec.ofNat 16 ((prevKeys ++ k' :: remLeaf').map (·, ())).length)).ule
                              (BitVec.ofNat 64 prevKeys.length) = false := by
                          rw [BitVec.ule_eq_decide, decide_eq_false_iff_not]
                          simp only [List.length_map, List.length_append, List.length_cons,
                            BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
                          simp only [List.length_map, List.length_append, List.length_cons,
                            BTREE_CAPACITY, BTREE_B] at hleafLen
                          omega
                        simp only [hUle, Bool.false_eq_true, ↓reduceIte]
                        prog_steps
                        have hAdd1 : BitVec.ofNat 64 prevKeys.length + 1#64 =
                            BitVec.ofNat 64 (prevKeys ++ [k']).length := by
                          apply BitVec.eq_of_toNat_eq
                          simp only [List.length_map, List.length_append, List.length_cons,
                            BTREE_CAPACITY, BTREE_B] at hleafLen
                          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_append,
                            List.length_singleton]
                          omega
                        rw [hAdd1]
                        have hrest' : rest = remLeaf' ++ stack.flatMap BTreeDyingPtrFrame.remToList := by
                          simp only [List.cons_append, List.cons.injEq] at hkr
                          exact hkr.2
                        have hkeysEq : (prevKeys ++ [k']) ++ remLeaf' = prevKeys ++ k' :: remLeaf' := by simp
                        refine Entails.trans ?_ (hFinishCons leafPtr leafPtr 0 prevKeys.length
                          (prevKeys ++ [k']) remLeaf' stack hleafNe hrest' hstWf)
                        rw [hkeysEq, rustBTreeLeafAt_usize_eq]
                        refine Entails.trans (by sep_perm : _ ⊢
                          (ptsToU64 leafPtr .full (dyingStackParent stack) ∗
                           parentIdxSlot leafPtr (dyingStackParentIdx stack) ∗
                           ptsToU16 (leafPtr + 98#64) .full
                             (BitVec.ofNat 16 ((prevKeys ++ k' :: remLeaf').map (·, ())).length) ∗
                           ptsToUninit (leafPtr + 100#64) 4 ∗
                           ptsTo (leafPtr + 8#64) .full
                             (usizeListBytes (((prevKeys ++ k' :: remLeaf').map (·, ())).map Prod.fst)) ∗
                           ptsToUninit (leafPtr + BitVec.ofNat 64 (8 + 8 * ((prevKeys ++ k' :: remLeaf').map (·, ())).length))
                             (8 * (BTREE_CAPACITY - ((prevKeys ++ k' :: remLeaf').map (·, ())).length))) ∗ _) ?_
                        refine Entails.trans (sepConj_mono_left _
                          (btreeNodeDataAt_usize_fold leafPtr (dyingStackParent stack)
                            (dyingStackParentIdx stack) ((prevKeys ++ k' :: remLeaf').map (·, ()))
                            hleafNe hleafMod hleaf104 hleafLen)) ?_
                        sep_perm
                    | nil =>
                        have hUle :
                            (BitVec.zeroExtend 64 (BitVec.ofNat 16 ((prevKeys ++ []).map (·, ())).length)).ule
                              (BitVec.ofNat 64 prevKeys.length) = true := by
                          rw [BitVec.ule_eq_decide, decide_eq_true_eq]
                          simp only [List.append_nil, List.length_map,
                            BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
                          simp only [List.append_nil, List.length_map, BTREE_CAPACITY, BTREE_B] at hleafLen
                          omega
                        simp only [hUle, ↓reduceIte]
                        prog_steps_block
                        refine Entails.trans (by sep_perm : _ ⊢
                          RustBTreeDyingStackAt deallocOps.block leafPtr stack ∗ _) ?_
                        refine Entails.trans (sepConj_mono_left _
                          (dyingStack_length_lt deallocOps.block leafPtr stack)) ?_
                        rw [sepConj_assoc]
                        refine pure_sepConj_elim_left fun hstLen => ?_
                        let leafRestOwn :=
                          deallocOps.block leafPtr 104 ∗
                          ptsToU16 (leafPtr + 98#64) .full
                            (BitVec.ofNat 16 ((prevKeys ++ []).map (·, ())).length) ∗
                          ptsToUninit (leafPtr + 100#64) 4 ∗
                          ptsTo (leafPtr + 8#64) .full
                            (usizeListBytes (((prevKeys ++ []).map (·, ())).map Prod.fst)) ∗
                          ptsToUninit (leafPtr + BitVec.ofNat 64 (8 + 8 * ((prevKeys ++ []).map (·, ())).length))
                            (8 * (BTREE_CAPACITY - ((prevKeys ++ []).map (·, ())).length))
                        have hReclLeaf :
                            (ptsToU64 leafPtr .full (dyingStackParent stack) ∗
                             parentIdxSlot leafPtr (dyingStackParentIdx stack) ∗
                             leafRestOwn) ⊢
                            |==> (deallocOps.block leafPtr (if (0 : Nat) = 0 then 104 else 200) ∗
                              ptsToUninit leafPtr (if (0 : Nat) = 0 then 104 else 200)) := by
                          simp only [↓reduceIte]
                          refine Entails.trans ?_ (dyingLeaf_reclaim_104 deallocOps.block leafPtr
                            (dyingStackParent stack) (dyingStackParentIdx stack) ((prevKeys ++ []).map (·, ())))
                          rw [rustBTreeLeafAt_usize_eq]
                          dsimp only [leafRestOwn]
                          refine Entails.trans (by sep_perm : _ ⊢
                            (ptsToU64 leafPtr .full (dyingStackParent stack) ∗
                             parentIdxSlot leafPtr (dyingStackParentIdx stack) ∗
                             ptsToU16 (leafPtr + 98#64) .full
                               (BitVec.ofNat 16 ((prevKeys ++ []).map (·, ())).length) ∗
                             ptsToUninit (leafPtr + 100#64) 4 ∗
                             ptsTo (leafPtr + 8#64) .full
                               (usizeListBytes (((prevKeys ++ []).map (·, ())).map Prod.fst)) ∗
                             ptsToUninit (leafPtr + BitVec.ofNat 64 (8 + 8 * ((prevKeys ++ []).map (·, ())).length))
                               (8 * (BTREE_CAPACITY - ((prevKeys ++ []).map (·, ())).length))) ∗ _) ?_
                          refine Entails.trans (sepConj_mono_left _
                            (btreeNodeDataAt_usize_fold leafPtr (dyingStackParent stack)
                              (dyingStackParentIdx stack) ((prevKeys ++ []).map (·, ()))
                              hleafNe hleafMod hleaf104 hleafLen)) ?_
                          sep_perm
                        refine Entails.trans ?_ (hBlk17 stack 0 leafPtr v1 v2 v3 leafRestOwn
                          (by simpa using hstLen) (by simpa using hkr)
                          (fun i g hg c hc => by simpa using hstWf i g hg c hc) hReclLeaf)
                        dsimp only [leafRestOwn]
                        sep_perm
                  -- Helper: Block 10 (`0x88`) transition tag := 1 and enter Block 11
                  have hBlk10 : ∀ (leafPtr v0 v1 v2 v3 : BitVec 64)
                      (leafEs : List (BitVec 64 × Unit)) (stack : List BTreeDyingPtrFrame),
                      k :: rest = leafEs.map Prod.fst ++ stack.flatMap BTreeDyingPtrFrame.remToList →
                      (∀ (i : Nat) (g : BTreeDyingPtrFrame), stack[i]? = some g →
                        ∀ c ∈ g.remChildren, BTreeHeightWf i c ∧ BTreeEdgeCountWf c) →
                      (ptsTo (iterPtr + 64#64) .full (leBytes64 (BitVec.ofNat 64 rest.length)) ∗
                       ptsToU64 iterPtr .full v0 ∗
                       ptsToU64 (iterPtr + 8#64) .full v1 ∗
                       ptsToU64 (iterPtr + 16#64) .full v2 ∗
                       ptsToU64 (iterPtr + 24#64) .full v3 ∗
                       ptsToUninit (iterPtr + 32#64) 32 ∗
                       ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 8 ∗
                       ptsToUninit (outPtr + 16#64) 8 ∗
                       RustBTreeLeafAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                         leafPtr (dyingStackParent stack) (dyingStackParentIdx stack) leafEs ∗
                       RustBTreeDyingStackAt deallocOps.block leafPtr stack ∗
                       btreeDyingDonePoolInv deallocOps b0) ⊢
                        blkWp 10 [Val.int .w64 iterPtr, Val.int .w64 leafPtr, Val.int .w64 outPtr] := by
                    intro leafPtr v0 v1 v2 v3 leafEs stack hkr hstWf
                    prog_steps_block
                    have hleafEq : (([] ++ leafEs.map Prod.fst).map (·, ())) = leafEs := by
                      simpa using list_unit_map_fst leafEs
                    refine Entails.trans ?_ (hBlk11 leafPtr v1 v2 v3 [] (leafEs.map Prod.fst) stack hkr hstWf)
                    rw [hleafEq]
                    sep_perm
                  -- Helper: Block 9 (`0x7c`) unstepped root leftmost descent loop
                  have hBlk9 : ∀ (m : Nat) (curPtr v0 v1 v2 v3 : BitVec 64)
                      (t : BTreeNode (BitVec 64) Unit) (stack : List BTreeDyingPtrFrame),
                      m + 1 < 2 ^ 64 →
                      BTreeHeightWf (m + 1) t → BTreeEdgeCountWf t →
                      k :: rest = t.toList.map Prod.fst ++ stack.flatMap BTreeDyingPtrFrame.remToList →
                      (∀ (i : Nat) (g : BTreeDyingPtrFrame), stack[i]? = some g →
                        ∀ c ∈ g.remChildren, BTreeHeightWf (m + 1 + i) c ∧ BTreeEdgeCountWf c) →
                      (ptsTo (iterPtr + 64#64) .full (leBytes64 (BitVec.ofNat 64 rest.length)) ∗
                       ptsToU64 iterPtr .full v0 ∗
                       ptsToU64 (iterPtr + 8#64) .full v1 ∗
                       ptsToU64 (iterPtr + 16#64) .full v2 ∗
                       ptsToU64 (iterPtr + 24#64) .full v3 ∗
                       ptsToUninit (iterPtr + 32#64) 32 ∗
                       ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 8 ∗
                       ptsToUninit (outPtr + 16#64) 8 ∗
                       RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                         curPtr (dyingStackParent stack) (dyingStackParentIdx stack) t ∗
                       RustBTreeDyingStackAt deallocOps.block curPtr stack ∗
                       btreeDyingDonePoolInv deallocOps b0) ⊢
                        blkWp 9 [Val.int .w64 iterPtr, Val.int .w64 curPtr, Val.int .w64 outPtr,
                          Val.int .w64 (BitVec.ofNat 64 (m + 1))] := by
                    intro m
                    induction m with
                    | zero =>
                        intro curPtr v0 v1 v2 v3 t stack _ hhWf heWf hkr hstWf
                        cases t with
                        | leaf _ => exact False.elim (btreeHeightWf_succ_leaf hhWf)
                        | internal es cs =>
                            rw [btreeHeightWf_internal_iff] at hhWf
                            rw [btreeEdgeCountWf_internal_iff] at heWf
                            cases cs with
                            | nil => simp at heWf
                            | cons c0 csRest =>
                                rw [rustBTreeNodeAt_internal_eq]
                                refine Entails.trans (by sep_perm : _ ⊢
                                  (∃ₛ childPtrs : List (BitVec 64),
                                    RustBTreeInternalAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep
                                      (fun _ _ => emp) curPtr (dyingStackParent stack) (dyingStackParentIdx stack)
                                      es childPtrs (c0 :: csRest)) ∗ _) ?_
                                rw [sepExists_sepConj_left]
                                refine sepExists_elim fun childPtrs => ?_
                                rw [rustBTreeInternalAt_usize_eq]
                                rw [sepConj_assoc]
                                refine pure_sepConj_elim_left fun ⟨hcpLen, hcsLen, h200⟩ => ?_
                                cases childPtrs with
                                | nil => simp at hcpLen
                                | cons cp0 cps =>
                                    have hleaf0 := hhWf c0 (List.mem_cons_self ..)
                                    cases c0 with
                                    | internal _ _ => exact False.elim (btreeHeightWf_zero_internal hleaf0)
                                    | leaf leafEs =>
                                        simp only [rustBTreeChildrenAt_cons, rustBTreeNodeAt_leaf_eq]
                                        refine Entails.trans (by sep_perm : _ ⊢
                                          BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                                            curPtr (dyingStackParent stack) (dyingStackParentIdx stack) es ∗ _) ?_
                                        refine Entails.trans (sepConj_mono_left _
                                          (btreeNodeDataAt_usize_bounds curPtr (dyingStackParent stack)
                                            (dyingStackParentIdx stack) es)) ?_
                                        rw [sepConj_assoc]
                                        refine pure_sepConj_elim_left fun ⟨_, hesLe⟩ => ?_
                                        have h264 : 8 * (cps.length + 1) ≤ 2 ^ 64 := by
                                          simp only [List.length_cons] at hcpLen hcsLen
                                          simp only [BTREE_CAPACITY, BTREE_B] at hesLe
                                          omega
                                        rw [ptsTo_usizeListBytes_cons (curPtr + 104#64) cp0 cps h264]
                                        prog_steps_block
                                        let f0 : BTreeDyingPtrFrame := {
                                          nodePtr := curPtr
                                          prevKeys := []
                                          remKeys := es.map Prod.fst
                                          prevChildPtrs := []
                                          remChildPtrs := cps
                                          remChildren := csRest
                                        }
                                        have hf0Fold :
                                            (deallocOps.block curPtr 200 ∗
                                             BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                                               curPtr (dyingStackParent stack) (dyingStackParentIdx stack) es ∗
                                             ptsTo (curPtr + 104#64) .full (leBytes64 cp0) ∗
                                             ptsTo (curPtr + 104#64 + 8#64) .full (usizeListBytes cps) ∗
                                             ptsToUninit (curPtr + BitVec.ofNat 64 (104 + 8 * (cp0 :: cps).length))
                                               (8 * (BTREE_MAX_EDGES - (cp0 :: cps).length)) ∗
                                             RustBTreeChildrenAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep
                                               (fun _ _ => emp) curPtr (0 + 1) cps csRest) ⊢
                                            RustBTreeDyingFrameAt deallocOps.block (dyingStackParent stack)
                                              (dyingStackParentIdx stack) cp0 f0 := by
                                          unfold RustBTreeDyingFrameAt
                                          dsimp only [f0, BTreeDyingPtrFrame.curEdgeIdx, List.nil_append,
                                            List.length_nil]
                                          rw [list_unit_map_fst es]
                                          simp only [List.length_cons] at hcpLen hcsLen
                                          simp only [List.length_map]
                                          refine pure_sepConj_intro_left ⟨trivial, by omega, by omega, h200⟩ ?_
                                          rw [ptsTo_usizeListBytes_cons (curPtr + 104#64) cp0 cps h264]
                                          sep_perm
                                        have hkr' : k :: rest = leafEs.map Prod.fst ++
                                            (f0 :: stack).flatMap BTreeDyingPtrFrame.remToList := by
                                          rw [hkr, btreeNode_internal_toList_head es (.leaf leafEs) csRest]
                                          simp only [BTreeNode.toList_leaf, List.flatMap_cons, List.append_assoc,
                                            BTreeDyingPtrFrame.remToList, f0]
                                          rw [list_unit_map_fst es]
                                        have hwf' : ∀ (i : Nat) (g : BTreeDyingPtrFrame),
                                            (f0 :: stack)[i]? = some g →
                                            ∀ c ∈ g.remChildren, BTreeHeightWf i c ∧ BTreeEdgeCountWf c := by
                                          intro i g hg c hc
                                          cases i with
                                          | zero =>
                                              simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
                                              subst hg
                                              exact ⟨hhWf c (List.mem_cons_of_mem _ hc),
                                                heWf.2 c (List.mem_cons_of_mem _ hc)⟩
                                          | succ j =>
                                              simp only [List.getElem?_cons_succ] at hg
                                              have h := hstWf j g hg c hc
                                              simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
                                        have hp0 : dyingStackParent (f0 :: stack) = curPtr := rfl
                                        have hi0 : dyingStackParentIdx (f0 :: stack) = some 0 := rfl
                                        refine Entails.trans ?_ (hBlk10 cp0 v0 v1 v2 v3 leafEs (f0 :: stack) hkr' hwf')
                                        rw [hp0, hi0]
                                        simp only [RustBTreeDyingStackAt]
                                        refine Entails.trans (by sep_perm : _ ⊢
                                          (deallocOps.block curPtr 200 ∗
                                           BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                                             curPtr (dyingStackParent stack) (dyingStackParentIdx stack) es ∗
                                           ptsTo (curPtr + 104#64) .full (leBytes64 cp0) ∗
                                           ptsTo (curPtr + 104#64 + 8#64) .full (usizeListBytes cps) ∗
                                           ptsToUninit (curPtr + BitVec.ofNat 64 (104 + 8 * (cp0 :: cps).length))
                                             (8 * (BTREE_MAX_EDGES - (cp0 :: cps).length)) ∗
                                           RustBTreeChildrenAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep
                                             (fun _ _ => emp) curPtr (0 + 1) cps csRest) ∗ _) ?_
                                        exact Entails.trans (sepConj_mono_left _ hf0Fold) (by sep_perm)
                    | succ m' ih =>
                        intro curPtr v0 v1 v2 v3 t stack hmLt hhWf heWf hkr hstWf
                        cases t with
                        | leaf _ => exact False.elim (btreeHeightWf_succ_leaf hhWf)
                        | internal es cs =>
                            rw [btreeHeightWf_internal_iff] at hhWf
                            rw [btreeEdgeCountWf_internal_iff] at heWf
                            cases cs with
                            | nil => simp at heWf
                            | cons c0 csRest =>
                                rw [rustBTreeNodeAt_internal_eq]
                                refine Entails.trans (by sep_perm : _ ⊢
                                  (∃ₛ childPtrs : List (BitVec 64),
                                    RustBTreeInternalAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep
                                      (fun _ _ => emp) curPtr (dyingStackParent stack) (dyingStackParentIdx stack)
                                      es childPtrs (c0 :: csRest)) ∗ _) ?_
                                rw [sepExists_sepConj_left]
                                refine sepExists_elim fun childPtrs => ?_
                                rw [rustBTreeInternalAt_usize_eq]
                                rw [sepConj_assoc]
                                refine pure_sepConj_elim_left fun ⟨hcpLen, hcsLen, h200⟩ => ?_
                                cases childPtrs with
                                | nil => simp at hcpLen
                                | cons cp0 cps =>
                                    simp only [rustBTreeChildrenAt_cons]
                                    refine Entails.trans (by sep_perm : _ ⊢
                                      BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                                        curPtr (dyingStackParent stack) (dyingStackParentIdx stack) es ∗ _) ?_
                                    refine Entails.trans (sepConj_mono_left _
                                      (btreeNodeDataAt_usize_bounds curPtr (dyingStackParent stack)
                                        (dyingStackParentIdx stack) es)) ?_
                                    rw [sepConj_assoc]
                                    refine pure_sepConj_elim_left fun ⟨_, hesLe⟩ => ?_
                                    have h264 : 8 * (cps.length + 1) ≤ 2 ^ 64 := by
                                      simp only [List.length_cons] at hcpLen hcsLen
                                      simp only [BTREE_CAPACITY, BTREE_B] at hesLe
                                      omega
                                    rw [ptsTo_usizeListBytes_cons (curPtr + 104#64) cp0 cps h264]
                                    prog_steps_block
                                    have hbvNe : (BitVec.ofNat 64 (m' + 1 + 1) != 1#64) = true := by
                                      rw [bne_iff_ne]
                                      intro hEq
                                      have h := congrArg BitVec.toNat hEq
                                      simp only [BitVec.toNat_ofNat] at h
                                      rw [Nat.mod_eq_of_lt hmLt] at h
                                      omega
                                    have hbvSub : BitVec.ofNat 64 (m' + 1 + 1) - 1#64 =
                                        BitVec.ofNat 64 (m' + 1) := by
                                      apply BitVec.eq_of_toNat_eq
                                      have hlt1 : m' + 1 < 2 ^ 64 := by omega
                                      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
                                        Nat.mod_eq_of_lt hmLt, Nat.mod_eq_of_lt hlt1]
                                      omega
                                    simp only [hbvNe, ↓reduceIte, hbvSub]
                                    let f0 : BTreeDyingPtrFrame := {
                                      nodePtr := curPtr
                                      prevKeys := []
                                      remKeys := es.map Prod.fst
                                      prevChildPtrs := []
                                      remChildPtrs := cps
                                      remChildren := csRest
                                    }
                                    have hf0Fold :
                                        (deallocOps.block curPtr 200 ∗
                                         BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                                           curPtr (dyingStackParent stack) (dyingStackParentIdx stack) es ∗
                                         ptsTo (curPtr + 104#64) .full (leBytes64 cp0) ∗
                                         ptsTo (curPtr + 104#64 + 8#64) .full (usizeListBytes cps) ∗
                                         ptsToUninit (curPtr + BitVec.ofNat 64 (104 + 8 * (cp0 :: cps).length))
                                           (8 * (BTREE_MAX_EDGES - (cp0 :: cps).length)) ∗
                                         RustBTreeChildrenAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep
                                           (fun _ _ => emp) curPtr (0 + 1) cps csRest) ⊢
                                        RustBTreeDyingFrameAt deallocOps.block (dyingStackParent stack)
                                          (dyingStackParentIdx stack) cp0 f0 := by
                                      unfold RustBTreeDyingFrameAt
                                      dsimp only [f0, BTreeDyingPtrFrame.curEdgeIdx, List.nil_append,
                                        List.length_nil]
                                      rw [list_unit_map_fst es]
                                      simp only [List.length_cons] at hcpLen hcsLen
                                      simp only [List.length_map]
                                      refine pure_sepConj_intro_left ⟨trivial, by omega, by omega, h200⟩ ?_
                                      rw [ptsTo_usizeListBytes_cons (curPtr + 104#64) cp0 cps h264]
                                      sep_perm
                                    have hkr' : k :: rest = c0.toList.map Prod.fst ++
                                        (f0 :: stack).flatMap BTreeDyingPtrFrame.remToList := by
                                      rw [hkr, btreeNode_internal_toList_head es c0 csRest]
                                      simp only [List.flatMap_cons, List.append_assoc,
                                        BTreeDyingPtrFrame.remToList, f0]
                                      rw [list_unit_map_fst es]
                                    have hwf' : ∀ (i : Nat) (g : BTreeDyingPtrFrame),
                                        (f0 :: stack)[i]? = some g →
                                        ∀ c ∈ g.remChildren, BTreeHeightWf (m' + 1 + i) c ∧ BTreeEdgeCountWf c := by
                                      intro i g hg c hc
                                      cases i with
                                      | zero =>
                                          simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
                                          subst hg
                                          exact ⟨hhWf c (List.mem_cons_of_mem _ hc),
                                            heWf.2 c (List.mem_cons_of_mem _ hc)⟩
                                      | succ j =>
                                          simp only [List.getElem?_cons_succ] at hg
                                          have h := hstWf j g hg c hc
                                          simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
                                    have hp0 : dyingStackParent (f0 :: stack) = curPtr := rfl
                                    have hi0 : dyingStackParentIdx (f0 :: stack) = some 0 := rfl
                                    refine Entails.trans ?_ (ih cp0 v0 v1 v2 v3 c0 (f0 :: stack)
                                      (by omega) (hhWf c0 (List.mem_cons_self ..))
                                      (heWf.2 c0 (List.mem_cons_self ..)) hkr' hwf')
                                    rw [hp0, hi0]
                                    simp only [RustBTreeDyingStackAt]
                                    refine Entails.trans (by sep_perm : _ ⊢
                                      (deallocOps.block curPtr 200 ∗
                                       BTreeNodeDataAt btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                                         curPtr (dyingStackParent stack) (dyingStackParentIdx stack) es ∗
                                       ptsTo (curPtr + 104#64) .full (leBytes64 cp0) ∗
                                       ptsTo (curPtr + 104#64 + 8#64) .full (usizeListBytes cps) ∗
                                       ptsToUninit (curPtr + BitVec.ofNat 64 (104 + 8 * (cp0 :: cps).length))
                                         (8 * (BTREE_MAX_EDGES - (cp0 :: cps).length)) ∗
                                       RustBTreeChildrenAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep
                                         (fun _ _ => emp) curPtr (0 + 1) cps csRest) ∗ _) ?_
                                    exact Entails.trans (sepConj_mono_left _ hf0Fold) (by sep_perm)
                  -- Dispatch 2b: Unstepped Root (tag = 2) vs Stepped Leaf (tag = 1)
                  -- Pull the inner sepOr to the left
                  refine Entails.trans (by sep_perm : _ ⊢
                    ((∃ₛ (rootPtr : BitVec 64) (h : Nat) (t : BTreeNode (BitVec 64) Unit),
                        ⌜BTreeHeightWf h t ∧ BTreeEdgeCountWf t ∧ h < 2 ^ 64 ∧
                          k :: rest = t.toList.map Prod.fst⌝ ∗
                        RustBTreeLazyHandleInitAt iterPtr (some (rootPtr, h)) ∗
                        RustBTreeNodeAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                          rootPtr 0#64 none t) ∨ₛ
                     (∃ₛ (leafPtr : BitVec 64) (prevKeys remLeafKeys : List (BitVec 64))
                        (stack : List BTreeDyingPtrFrame),
                        ⌜k :: rest = remLeafKeys ++ stack.flatMap BTreeDyingPtrFrame.remToList ∧
                          (∀ (i : Nat) (f : BTreeDyingPtrFrame), stack[i]? = some f →
                            ∀ c ∈ f.remChildren, BTreeHeightWf i c ∧ BTreeEdgeCountWf c)⌝ ∗
                        ptsToU64 iterPtr .full 1#64 ∗
                        ptsToU64 (iterPtr + 8#64) .full leafPtr ∗
                        ptsToU64 (iterPtr + 16#64) .full 0#64 ∗
                        ptsToU64 (iterPtr + 24#64) .full (BitVec.ofNat 64 prevKeys.length) ∗
                        RustBTreeLeafAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                          leafPtr (dyingStackParent stack) (dyingStackParentIdx stack)
                          ((prevKeys ++ remLeafKeys).map (·, ())) ∗
                        RustBTreeDyingStackAt deallocOps.block leafPtr stack)) ∗ _) ?_
                  rw [sepOr_sepConj_left]
                  refine sepOr_elim ?_ ?_
                  · -- 2b-i: Unstepped Root (tag = 1, node = 0, root = rootPtr, height = h)
                    rw [sepExists_sepConj_left]; refine sepExists_elim fun rootPtr => ?_
                    rw [sepExists_sepConj_left]; refine sepExists_elim fun h => ?_
                    rw [sepExists_sepConj_left]; refine sepExists_elim fun t => ?_
                    rw [sepConj_assoc]
                    refine pure_sepConj_elim_left fun ⟨hhWf, heWf, hhLt, hkr⟩ => ?_
                    dsimp only [RustBTreeLazyHandleInitAt]
                    prog_steps_block
                    have hlenBeq : (BitVec.ofNat 64 (k :: rest).length == 0#64) = false :=
                      beq_eq_false_iff_ne.mpr hlenNe
                    simp only [hlenBeq, Bool.false_eq_true, ↓reduceIte]
                    prog_steps_block
                    rw [hlenSub]
                    prog_steps_block
                    cases h with
                    | zero =>
                        cases t with
                        | internal _ _ => exact False.elim (btreeHeightWf_zero_internal hhWf)
                        | leaf leafEs =>
                            rw [rustBTreeNodeAt_leaf_eq]
                            prog_steps_block
                            refine Entails.trans ?_ (hBlk10 rootPtr 1#64 0#64 rootPtr 0#64 leafEs []
                              (by simpa [BTreeNode.toList_leaf] using hkr)
                              (fun _ _ hg => by cases hg))
                            simp only [RustBTreeDyingStackAt, dyingStackParent, dyingStackParentIdx]
                            sep_perm
                    | succ m =>
                        have hHnz : (BitVec.ofNat 64 (m + 1) == 0#64) = false := by
                          rw [beq_eq_false_iff_ne]
                          intro h0
                          have h := congrArg BitVec.toNat h0
                          simp only [BitVec.toNat_ofNat] at h
                          rw [Nat.mod_eq_of_lt hhLt] at h
                          omega
                        prog_steps_block
                        simp only [hHnz, Bool.false_eq_true, ↓reduceIte]
                        refine Entails.trans ?_ (hBlk9 m rootPtr 1#64 0#64 rootPtr (BitVec.ofNat 64 (m + 1))
                          t [] hhLt hhWf heWf (by simpa using hkr) (fun _ _ hg => by cases hg))
                        simp only [RustBTreeDyingStackAt, dyingStackParent, dyingStackParentIdx]
                        sep_perm
                  · -- 2b-ii: Stepped Leaf (tag = 1, node = leafPtr ≠ 0)
                    rw [sepExists_sepConj_left]; refine sepExists_elim fun leafPtr => ?_
                    rw [sepExists_sepConj_left]; refine sepExists_elim fun prevKeys => ?_
                    rw [sepExists_sepConj_left]; refine sepExists_elim fun remLeafKeys => ?_
                    rw [sepExists_sepConj_left]; refine sepExists_elim fun stack => ?_
                    rw [sepConj_assoc]
                    refine pure_sepConj_elim_left fun ⟨hkr, hstWf⟩ => ?_
                    have hLeafNe :
                        RustBTreeLeafAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                          leafPtr (dyingStackParent stack) (dyingStackParentIdx stack)
                          ((prevKeys ++ remLeafKeys).map (·, ())) ⊢
                        ⌜leafPtr ≠ 0#64⌝ ∗
                        RustBTreeLeafAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                          leafPtr (dyingStackParent stack) (dyingStackParentIdx stack)
                          ((prevKeys ++ remLeafKeys).map (·, ())) := by
                      rw [rustBTreeLeafAt_usize_eq]
                      refine Entails.trans (sepConj_mono_right _
                        (btreeNodeDataAt_usize_bounds leafPtr (dyingStackParent stack)
                          (dyingStackParentIdx stack) ((prevKeys ++ remLeafKeys).map (·, ())))) ?_
                      refine Entails.trans (by sep_perm : _ ⊢
                        ⌜leafPtr ≠ 0#64 ∧ ((prevKeys ++ remLeafKeys).map (·, ())).length ≤ BTREE_CAPACITY⌝ ∗ _) ?_
                      refine pure_sepConj_elim_left fun ⟨hne, _⟩ => ?_
                      exact pure_sepConj_intro_left hne (by sep_perm)
                    refine Entails.trans (by sep_perm : _ ⊢
                      RustBTreeLeafAt deallocOps.block btreeLayoutUsizeSet usizeKeyRep (fun _ _ => emp)
                        leafPtr (dyingStackParent stack) (dyingStackParentIdx stack)
                        ((prevKeys ++ remLeafKeys).map (·, ())) ∗ _) ?_
                    refine Entails.trans (sepConj_mono_left _ hLeafNe) ?_
                    rw [sepConj_assoc]
                    refine pure_sepConj_elim_left fun hleafNe => ?_
                    prog_steps_block
                    have hlenBeq : (BitVec.ofNat 64 (k :: rest).length == 0#64) = false :=
                      beq_eq_false_iff_ne.mpr hlenNe
                    simp only [hlenBeq, Bool.false_eq_true, ↓reduceIte]
                    prog_steps_block
                    rw [hlenSub]
                    prog_steps_block
                    have hleafBeq : (leafPtr == 0#64) = false := beq_eq_false_iff_ne.mpr hleafNe
                    simp only [hleafBeq, Bool.false_eq_true, ↓reduceIte]
                    prog_steps_block
                    refine Entails.trans ?_ (hBlk11 leafPtr leafPtr 0#64 (BitVec.ofNat 64 prevKeys.length)
                      prevKeys remLeafKeys stack hkr hstWf)
                    sep_perm)
      dyingNext_cc0_eq (Nat.le_refl _)
      (by simp [callees, cDealloc, Arm64ExtCallee.ofAbiCallOk])
      (by simp [callees, cDealloc, Arm64ExtCallee.ofAbiCallOk])
  exact abiCallOk_conseq_bupd hBupd (Nat.le_refl _) (fun _ => bupd_intro _) (fun _ _ => Entails.rfl)

/-! ## 5. Public Exports & `BTreeTemplates` Composition -/

private theorem btreeFreeReach_trans {B : Type} {step : B → Nat → B → Prop} {b0 b1 b2 : B}
    (h01 : BTreeFreeReach step b0 b1) (h12 : BTreeFreeReach step b1 b2) :
    BTreeFreeReach step b0 b2 := by
  induction h01 with
  | refl => exact h12
  | step hstep _ ih => exact BTreeFreeReach.step hstep (ih h12)

private theorem btreeDyingNextUsize_step_core_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (deallocOps : BTreeDeallocOps B onExit pl) (entry : BitVec 64)
    (b0 : B) (iterPtr outPtr : BitVec 64) (rem : List (BitVec 64))
    (hok : ∀ b : B, AbiCallOk onExit entry ctx
      (btreeDyingNextUsizeSpec deallocOps iterPtr outPtr rem b)) :
    AbiCallOk onExit entry ctx
      (btreeDyingNextStepSpec
        (btreeDyingIterPoolInv deallocOps b0 iterPtr)
        (ptsToUninit iterPtr 72 ∗ btreeDyingDonePoolInv deallocOps b0)
        (80 + deallocOps.deallocStackNeed) iterPtr outPtr rem) := by
  refine AbiCallOk.def_iff.mpr fun rb cap hsp hle => ?_
  dsimp only [btreeDyingNextStepSpec, btreeDyingIterPoolInv]
  refine Reaches.mono_pre
    (Entails.trans (by sep_perm : _ ⊢
      (⌜rb.x0 = iterPtr ∧ rb.x8 = outPtr⌝ ∗ ptsToUninit outPtr 24 ∗
       (|==> ∃ₛ b : B, ⌜BTreeFreeReach deallocOps.deallocStep b0 b⌝ ∗
         RustBTreeDyingIterAt deallocOps.block iterPtr rem ∗ deallocOps.pool b)) ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap))
      (Entails.of_eq (sepConj_assoc _ _ _))) ?_
  refine Reaches.pure_left fun hrb => ?_
  refine Reaches.bupd_in_pre
    (A := |==> ∃ₛ b : B, ⌜BTreeFreeReach deallocOps.deallocStep b0 b⌝ ∗
      RustBTreeDyingIterAt deallocOps.block iterPtr rem ∗ deallocOps.pool b)
    (Pre := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit outPtr 24)
    (by sep_perm) Entails.rfl ?_
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    (∃ₛ b : B, ⌜BTreeFreeReach deallocOps.deallocStep b0 b⌝ ∗
      RustBTreeDyingIterAt deallocOps.block iterPtr rem ∗ deallocOps.pool b) ∗ _) ?_
  refine Reaches.mono_pre (Entails.of_eq (sepExists_sepConj_left _ _)) ?_
  refine Reaches.exists_left fun b => ?_
  refine Reaches.mono_pre (Entails.of_eq (sepConj_assoc _ _ _)) ?_
  refine Reaches.pure_left fun hreach0 => ?_
  refine Reaches.bupd_post ?_
  have hPre :
      (RustBTreeDyingIterAt deallocOps.block iterPtr rem ∗ deallocOps.pool b) ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit outPtr 24) ⊢
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (btreeDyingNextUsizeSpec deallocOps iterPtr outPtr rem b).pre rb := by
    dsimp only [btreeDyingNextUsizeSpec]
    have hrbIntro :
        (ptsToUninit outPtr 24 ∗ RustBTreeDyingIterAt deallocOps.block iterPtr rem ∗ deallocOps.pool b) ⊢
        (⌜rb.x0 = iterPtr ∧ rb.x8 = outPtr⌝ ∗ ptsToUninit outPtr 24 ∗
          RustBTreeDyingIterAt deallocOps.block iterPtr rem ∗ deallocOps.pool b) :=
      pure_sepConj_intro_left hrb Entails.rfl
    refine Entails.trans (by sep_perm : _ ⊢
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      (ptsToUninit outPtr 24 ∗ RustBTreeDyingIterAt deallocOps.block iterPtr rem ∗ deallocOps.pool b)) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hrbIntro))
  refine Reaches.mono_pre hPre ?_
  refine Reaches.mono_post (fun pc' => ?_)
    (AbiCallOk.def_iff.mp (hok b) rb cap hsp hle)
  have hpost :
      (btreeDyingNextUsizeSpec deallocOps iterPtr outPtr rem b).post rb default ⊢
        |==> (btreeDyingNextStepSpec
          (btreeDyingIterPoolInv deallocOps b0 iterPtr)
          (ptsToUninit iterPtr 72 ∗ btreeDyingDonePoolInv deallocOps b0)
          (80 + deallocOps.deallocStackNeed) iterPtr outPtr rem).post rb default := by
    cases rem with
    | nil =>
        dsimp only [btreeDyingNextUsizeSpec, btreeDyingNextStepSpec,
          RustBTreeDyingNextOutAt, btreeDyingDonePoolInv]
        refine sepExists_elim fun b' => ?_
        refine pure_sepConj_elim_left fun hreach1 => ?_
        refine Entails.trans (by sep_perm : _ ⊢
          RustBTreeDyingIterDoneAt iterPtr ∗
            (ptsToU64 outPtr .full 0#64 ∗ ptsToUninit (outPtr + 8#64) 16 ∗ deallocOps.pool b')) ?_
        refine Entails.trans (sepConj_mono_left _ (rustBTreeDyingIterDoneAt_to_uninit iterPtr)) ?_
        refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
        have hpool : deallocOps.pool b' ⊢
            ∃ₛ b'' : B, ⌜BTreeFreeReach deallocOps.deallocStep b0 b''⌝ ∗ deallocOps.pool b'' := by
          refine Entails.trans ?_ (sepExists_intro _ b')
          exact pure_sepConj_intro_left (btreeFreeReach_trans hreach0 hreach1) Entails.rfl
        refine Entails.trans (by sep_perm : _ ⊢ deallocOps.pool b' ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ hpool) ?_
        sep_perm
    | cons k rest =>
        dsimp only [btreeDyingNextUsizeSpec, btreeDyingNextStepSpec,
          RustBTreeDyingNextOutAt, btreeDyingIterPoolInv]
        refine sepExists_elim fun nodePtr => sepExists_elim fun h =>
          sepExists_elim fun kvIdx => sepExists_elim fun b' => ?_
        refine pure_sepConj_elim_left fun hreach1 => ?_
        refine Entails.trans (by sep_perm : _ ⊢ ⌜nodePtr ≠ 0#64⌝ ∗ _) ?_
        refine pure_sepConj_elim_left fun hne => ?_
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 (outPtr + 8#64) .full (BitVec.ofNat 64 h) ∗
           ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 kvIdx)) ∗
          (ptsToU64 outPtr .full nodePtr ∗
           RustBTreeDyingIterAt deallocOps.block iterPtr rest ∗ deallocOps.pool b')) ?_
        refine Entails.trans (sepConj_mono_left _
          (ptsToU64_pair_reclaim_16 outPtr (BitVec.ofNat 64 h) (BitVec.ofNat 64 kvIdx))) ?_
        refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
        have htag : ptsToU64 outPtr .full nodePtr ⊢
            ∃ₛ tag : BitVec 64, ⌜tag ≠ 0#64⌝ ∗ ptsToU64 outPtr .full tag := by
          refine Entails.trans ?_ (sepExists_intro _ nodePtr)
          exact pure_sepConj_intro_left hne Entails.rfl
        have hiter :
            (RustBTreeDyingIterAt deallocOps.block iterPtr rest ∗ deallocOps.pool b') ⊢
            |==> (∃ₛ b'' : B, ⌜BTreeFreeReach deallocOps.deallocStep b0 b''⌝ ∗
              RustBTreeDyingIterAt deallocOps.block iterPtr rest ∗ deallocOps.pool b'') := by
          refine Entails.trans ?_ (bupd_intro _)
          refine Entails.trans ?_ (sepExists_intro _ b')
          exact pure_sepConj_intro_left (btreeFreeReach_trans hreach0 hreach1) Entails.rfl
        refine Entails.trans (by sep_perm : _ ⊢
          ptsToU64 outPtr .full nodePtr ∗
          (RustBTreeDyingIterAt deallocOps.block iterPtr rest ∗ deallocOps.pool b') ∗
          ptsToUninit (outPtr + 8#64) 16) ?_
        refine Entails.trans (sepConj_mono htag (sepConj_mono_left _ hiter)) ?_
        sep_perm
  have hpostEq : ∀ rb' : MachineRegs,
      (btreeDyingNextUsizeSpec deallocOps iterPtr outPtr rem b).post rb rb' =
        (btreeDyingNextUsizeSpec deallocOps iterPtr outPtr rem b).post rb default := by
    intro _; cases rem <;> rfl
  have hstepEq : ∀ rb' : MachineRegs,
      (btreeDyingNextStepSpec
        (btreeDyingIterPoolInv deallocOps b0 iterPtr)
        (ptsToUninit iterPtr 72 ∗ btreeDyingDonePoolInv deallocOps b0)
        (80 + deallocOps.deallocStackNeed) iterPtr outPtr rem).post rb rb' =
      (btreeDyingNextStepSpec
        (btreeDyingIterPoolInv deallocOps b0 iterPtr)
        (ptsToUninit iterPtr 72 ∗ btreeDyingDonePoolInv deallocOps b0)
        (80 + deallocOps.deallocStackNeed) iterPtr outPtr rem).post rb default := by
    intro _; cases rem <;> rfl
  refine Entails.trans
    (sepConj_mono_right (⌜pc' = rb.x30⌝)
      (sepExists_mono (Ψ := fun rb' =>
        |==> (⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb.sp cap ∗
          (btreeDyingNextStepSpec
            (btreeDyingIterPoolInv deallocOps b0 iterPtr)
            (ptsToUninit iterPtr 72 ∗ btreeDyingDonePoolInv deallocOps b0)
            (80 + deallocOps.deallocStackNeed) iterPtr outPtr rem).post rb rb')) fun rb' => ?_)) ?_
  · rw [hpostEq rb', hstepEq rb']
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hpost))) ?_
    exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_l _ _)))
      (Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) (bupd_frame_l _ _))
  · exact Entails.trans (sepConj_mono_right _ (bupd_sepExists _)) (bupd_frame_l _ _)

public section

/-- Placement-generic `AbiCallOk` verification of `IntoIter<usize, SetValZST>::dying_next`
    (with general veneer support via `AtomVeneersLoaded`). -/
theorem btree_dying_next_usize_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (deallocOps : BTreeDeallocOps B onExit pl)
    (target : BTreeDeallocTarget) (atom : CodeAtom)
    (hmatch : isBTreeDyingNextUsizeAtom atom target = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hdealloc_ctx : ctx ⊢ deallocOps.Ctx)
    (hdealloc_tgt : pl.resolveTarget target.dealloc 0 = pl.symAddr deallocOps.deallocSym)
    (iterPtr outPtr : BitVec 64) (rem : List (BitVec 64)) (b0 : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeDyingNextUsizeSpec deallocOps iterPtr outPtr rem b0) :=
  btreeDyingNextUsize_core_ok deallocOps target atom
    (Entails.trans hcode (codeAtomLoaded_of_isBTreeDyingNextUsizeAtom hmatch))
    (Entails.trans hven
      (Entails.trans atomLiveVeneersLoaded_of_atomVeneersLoaded
        (atomLiveVeneersLoaded_of_isBTreeDyingNextUsizeAtom hmatch)))
    hdealloc_ctx hdealloc_tgt iterPtr outPtr rem b0

/-- Placement-generic `AbiCallOk` verification of `IntoIter<usize, SetValZST>::dying_next`
    when the atom has no linker veneers. -/
theorem btree_dying_next_usize_atom_ok_no_veneers {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (deallocOps : BTreeDeallocOps B onExit pl)
    (target : BTreeDeallocTarget) (atom : CodeAtom)
    (hmatch : isBTreeDyingNextUsizeAtom atom target = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hdealloc_ctx : ctx ⊢ deallocOps.Ctx)
    (hdealloc_tgt : pl.resolveTarget target.dealloc 0 = pl.symAddr deallocOps.deallocSym)
    (iterPtr outPtr : BitVec 64) (rem : List (BitVec 64)) (b0 : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeDyingNextUsizeSpec deallocOps iterPtr outPtr rem b0) :=
  btreeDyingNextUsize_core_ok deallocOps target atom
    (Entails.trans hcode (codeAtomLoaded_of_isBTreeDyingNextUsizeAtom hmatch))
    (atomLiveVeneersLoaded_of_isBTreeDyingNextUsize_no_veneers (t := target) ctx hven)
    hdealloc_ctx hdealloc_tgt iterPtr outPtr rem b0

/-- V2 `FnSpecAt` export of `IntoIter<usize, SetValZST>::dying_next` (`CallSpec.sret1`). -/
theorem btree_dying_next_usize_fnSpecAt {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (deallocOps : BTreeDeallocOps B onExit pl)
    (target : BTreeDeallocTarget) (atom : CodeAtom)
    (hmatch : isBTreeDyingNextUsizeAtom atom target = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hdealloc_ctx : ctx ⊢ deallocOps.Ctx)
    (hdealloc_tgt : pl.resolveTarget target.dealloc 0 = pl.symAddr deallocOps.deallocSym)
    (iterPtr outPtr : BitVec 64) (rem : List (BitVec 64)) (b0 : B) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (btreeDyingNextUsizeCallSpec deallocOps iterPtr outPtr rem b0) :=
  fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (btree_dying_next_usize_atom_ok deallocOps target atom hmatch hcode hven
      hdealloc_ctx hdealloc_tgt iterPtr outPtr rem b0)

/-- Direct `BTreeTemplates.btreeDyingNextStepSpec` instantiation for
    `IntoIter<usize, SetValZST>::dying_next`, ready for composition with
    `BTreeTemplates.btree_set_drop_template_atom_ok` and
    `BTreeTemplates.btree_set_into_iter_drop_template_atom_ok`. -/
theorem btree_dying_next_usize_step_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (deallocOps : BTreeDeallocOps B onExit pl)
    (target : BTreeDeallocTarget) (atom : CodeAtom)
    (hmatch : isBTreeDyingNextUsizeAtom atom target = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hdealloc_ctx : ctx ⊢ deallocOps.Ctx)
    (hdealloc_tgt : pl.resolveTarget target.dealloc 0 = pl.symAddr deallocOps.deallocSym)
    (b0 : B) (iterPtr outPtr : BitVec 64) (rem : List (BitVec 64)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeDyingNextStepSpec
        (btreeDyingIterPoolInv deallocOps b0 iterPtr)
        (ptsToUninit iterPtr 72 ∗ btreeDyingDonePoolInv deallocOps b0)
        (80 + deallocOps.deallocStackNeed) iterPtr outPtr rem) :=
  btreeDyingNextUsize_step_core_ok deallocOps (pl.atomAddr atom.id) b0 iterPtr outPtr rem
    (fun b => btree_dying_next_usize_atom_ok deallocOps target atom hmatch hcode hven
      hdealloc_ctx hdealloc_tgt iterPtr outPtr rem b)

/-- Veneer-free `BTreeTemplates.btreeDyingNextStepSpec` instantiation for
    `IntoIter<usize, SetValZST>::dying_next`. -/
theorem btree_dying_next_usize_step_ok_no_veneers {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (deallocOps : BTreeDeallocOps B onExit pl)
    (target : BTreeDeallocTarget) (atom : CodeAtom)
    (hmatch : isBTreeDyingNextUsizeAtom atom target = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hdealloc_ctx : ctx ⊢ deallocOps.Ctx)
    (hdealloc_tgt : pl.resolveTarget target.dealloc 0 = pl.symAddr deallocOps.deallocSym)
    (b0 : B) (iterPtr outPtr : BitVec 64) (rem : List (BitVec 64)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeDyingNextStepSpec
        (btreeDyingIterPoolInv deallocOps b0 iterPtr)
        (ptsToUninit iterPtr 72 ∗ btreeDyingDonePoolInv deallocOps b0)
        (80 + deallocOps.deallocStackNeed) iterPtr outPtr rem) :=
  btreeDyingNextUsize_step_core_ok deallocOps (pl.atomAddr atom.id) b0 iterPtr outPtr rem
    (fun b => btree_dying_next_usize_atom_ok_no_veneers deallocOps target atom hmatch hcode hven
      hdealloc_ctx hdealloc_tgt iterPtr outPtr rem b)

/-- Turnkey composition of `BTreeTemplates.btree_set_drop_template_atom_ok` with
    `btree_dying_next_usize_step_ok`, giving a complete end-to-end proof of the thin
    24-instruction `drop_in_place<BTreeSet<usize>>` atom. -/
theorem btree_set_usize_thin_drop_bundled_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (deallocOps : BTreeDeallocOps B onExit pl)
    {dyingNextTarget : TargetRef} {dropAtom dyingNextAtom : CodeAtom}
    (deallocTarget : BTreeDeallocTarget)
    (hdropMatch : BTreeSetDropAtomOk dyingNextTarget dropAtom)
    (hdropNdef : pl.isUndefWeakTarget dyingNextTarget = false)
    (hdropVen : ∀ off, pl.veneerAt dropAtom.id off = none)
    (hdropCode : ctx ⊢ CodeAtomLoaded dropAtom pl)
    (hdyingTgt : pl.resolveTarget dyingNextTarget 0 = pl.atomAddr dyingNextAtom.id)
    (hdyingMatch : isBTreeDyingNextUsizeAtom dyingNextAtom deallocTarget = true)
    (hdyingCode : ctx ⊢ CodeAtomLoaded dyingNextAtom pl)
    (hdyingVen : ctx ⊢ AtomVeneersLoaded dyingNextAtom pl)
    (hdealloc_ctx : ctx ⊢ deallocOps.Ctx)
    (hdealloc_tgt : pl.resolveTarget deallocTarget.dealloc 0 = pl.symAddr deallocOps.deallocSym)
    (b0 : B) (setPtr : BitVec 64) (root : BTreeRoot (BitVec 64) Unit)
    (hbounds : match root with | .empty => True | .root h t => h < 2 ^ 64 ∧ t.size < 2 ^ 64) :
    AbiCallOk onExit (pl.atomAddr dropAtom.id) ctx
      (btreeSetDropSpec deallocOps.block btreeLayoutUsizeSet StrictOrder.bv64 usizeKeyRep
        (deallocOps.pool b0) (btreeDyingDonePoolInv deallocOps b0)
        (80 + deallocOps.deallocStackNeed) setPtr root) := by
  refine btree_set_drop_template_atom_ok hdropMatch hdropNdef hdropVen hdropCode
    deallocOps.block btreeLayoutUsizeSet StrictOrder.bv64 usizeKeyRep
    (btreeDyingIterPoolInv deallocOps b0)
    (deallocOps.pool b0) (btreeDyingDonePoolInv deallocOps b0)
    (80 + deallocOps.deallocStackNeed) (by omega)
    setPtr root (root.toList.map Prod.fst) ?_ ?_
  · intro iterPtr
    dsimp only [btreeDyingIterPoolInv]
    refine Entails.trans (sepConj_mono_left _
      (rustBTreeIntoIterInitAt_to_dyingIterAt deallocOps.block iterPtr root hbounds)) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    refine Entails.trans ?_ (sepExists_intro _ b0)
    exact pure_sepConj_intro_left (BTreeFreeReach.refl b0) Entails.rfl
  · intro iterPtr outPtr xs
    rw [hdyingTgt]
    exact btree_dying_next_usize_step_ok deallocOps deallocTarget dyingNextAtom
      hdyingMatch hdyingCode hdyingVen hdealloc_ctx hdealloc_tgt b0 iterPtr outPtr xs

end

end VerifiedLibraries.RustStd.Collections
