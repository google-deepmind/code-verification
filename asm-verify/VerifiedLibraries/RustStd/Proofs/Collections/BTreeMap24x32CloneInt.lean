/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32CloneBase

/-!
# `BTreeMap<K, TaggedVal32>::clone_subtree` — Internal-Node Branch (ProofLib V5)

Proves `clone24x32_int_ok`: the internal-node (`height = h + 1`) branch of
`btreeMap24x32CloneSubtreeCanonAtom` (`BTreeMap<K, TaggedVal32>::clone_subtree`,
`kSize = 24, vSize = 32, align = 8`).

Also exports `btree_uniformHeight_le_32`: any well-formed `BTreeNode` with
`BTreeUniformHeight h node ∧ BTreeLenWf true node ∧ node.size < 2 ^ 63` satisfies
`h ≤ 32`, used both to rule out `h + 1` overflow in the internal branch and to bound
nested `tag = 5` recursion fuel in `BTreeMap24x32CloneSubtree.lean`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.BTreeMap

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Pure.BTree VerifiedLibraries.RustStd.Collections
open VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32CloneSubtreeDecomp

/-! ## 1. Height Bound & Internal-Node Ownership Helpers -/

private theorem list_sum_ge_mul_length {xs : List Nat} {m : Nat}
    (h : ∀ x ∈ xs, m ≤ x) : xs.length * m ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
      simp only [List.length_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
      have ha : m ≤ a := h a List.mem_cons_self
      have hr : rest.length * m ≤ rest.sum :=
        ih fun x hx => h x (List.mem_cons_of_mem a hx)
      omega

private theorem btree_nonRoot_size_ge_pow6 {K V : Type} :
    ∀ (h : Nat) (t : BTreeNode K V),
      BTreeUniformHeight h t → BTreeLenWf false t → 5 * 6 ^ h ≤ t.size
  | 0, .leaf es, _, hLen => by
      rw [btreeLenWf_leaf_iff] at hLen
      simp only [BTREE_MIN_LEN, BTREE_B, Bool.false_eq_true, ↓reduceIte] at hLen
      rw [BTreeNode.size_leaf, Nat.pow_zero, Nat.mul_one]
      omega
  | 0, .internal _ _, hUH, _ => False.elim hUH
  | _ + 1, .leaf _, hUH, _ => False.elim hUH
  | h + 1, .internal es cs, hUH, hLen => by
      rw [btreeLenWf_internal_iff] at hLen
      simp only [BTREE_MIN_LEN, BTREE_B, Bool.false_eq_true, ↓reduceIte] at hLen
      rcases hLen with ⟨hMin, _, hCsLen, hCsWf⟩
      have hEach : ∀ x ∈ cs.map BTreeNode.size, 5 * 6 ^ h ≤ x := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
        exact btree_nonRoot_size_ge_pow6 h c (hUH c hc) (hCsWf c hc)
      have hSum := list_sum_ge_mul_length hEach
      rw [List.length_map] at hSum
      have h6 : 6 * (5 * 6 ^ h) ≤ cs.length * (5 * 6 ^ h) :=
        Nat.mul_le_mul_right _ (by omega)
      have hPow : 5 * 6 ^ (h + 1) = 6 * (5 * 6 ^ h) := by
        rw [Nat.pow_succ]; omega
      rw [BTreeNode.size_internal es cs hCsLen]
      omega

/-- Every well-formed `BTreeNode` with `size < 2 ^ 63` has uniform height `≤ 32`. -/
public theorem btree_uniformHeight_le_32 {K V : Type} :
    ∀ {h : Nat} {t : BTreeNode K V},
      BTreeUniformHeight h t → BTreeLenWf true t → t.size < 2 ^ 63 → h ≤ 32
  | 0, _, _, _, _ => by omega
  | _ + 1, .leaf _, hUH, _, _ => False.elim hUH
  | h + 1, .internal es cs, hUH, hLen, hSz => by
      rw [btreeLenWf_internal_iff] at hLen
      rcases hLen with ⟨hMin, _, hCsLen, hCsWf⟩
      have hCsPos : 0 < cs.length := by omega
      have hc0Mem : cs[0]'hCsPos ∈ cs := List.getElem_mem hCsPos
      have hc0Sz := btree_nonRoot_size_ge_pow6 h (cs[0]'hCsPos) (hUH _ hc0Mem) (hCsWf _ hc0Mem)
      have hc0Le := btree_child_size_le hCsLen hc0Mem
      by_cases hLe : h + 1 ≤ 32
      · exact hLe
      · have hGe : 32 ≤ h := by omega
        have hPow : 6 ^ 32 ≤ 6 ^ h := Nat.pow_le_pow_right (by omega) hGe
        have hBig : 2 ^ 63 < 5 * 6 ^ 32 := by decide
        omega

private theorem val_ty_w64_exists {v : Val} (h : v.ty = Ty.int W.w64) :
    ∃ x : BitVec 64, v = Val.int W.w64 x := by
  cases v with
  | int w x =>
      simp only [Val.ty, Ty.int.injEq] at h
      subst h
      exact ⟨x, rfl⟩
  | _ => simp [Val.ty] at h

private theorem tag_le5_cases {t : BitVec 8} (h : t.toNat ≤ 5) :
    t = 0#8 ∨ t = 1#8 ∨ t = 2#8 ∨ t = 3#8 ∨ t = 4#8 ∨ t = 5#8 := by
  have hcases : t.toNat = 0 ∨ t.toNat = 1 ∨ t.toNat = 2 ∨ t.toNat = 3 ∨ t.toNat = 4 ∨ t.toNat = 5 := by
    omega
  rcases hcases with h0 | h1 | h2 | h3 | h4 | h5
  · left; exact BitVec.eq_of_toNat_eq h0
  · right; left; exact BitVec.eq_of_toNat_eq h1
  · right; right; left; exact BitVec.eq_of_toNat_eq h2
  · right; right; right; left; exact BitVec.eq_of_toNat_eq h3
  · right; right; right; right; left; exact BitVec.eq_of_toNat_eq h4
  · right; right; right; right; right; exact BitVec.eq_of_toNat_eq h5

private theorem ptsTo_edges_split_at {base : BitVec 64} {edges : List (BitVec 64)}
    {i : Nat} (hi : i < edges.length) (h64 : 8 * edges.length ≤ 2 ^ 64) :
    ptsTo base .full (edges.map AsmCore.leBytes64).flatten =
      (ptsTo base .full ((edges.take i).map AsmCore.leBytes64).flatten ∗
       ptsToU64 (base + BitVec.ofNat 64 (8 * i)) .full (edges[i]'hi) ∗
       ptsTo (base + BitVec.ofNat 64 (8 * (i + 1))) .full
         ((edges.drop (i + 1)).map AsmCore.leBytes64).flatten) := by
  have hAll : AllLen 8 (edges.map AsmCore.leBytes64) := by
    intro bs hbs
    rcases List.mem_map.mp hbs with ⟨w, _, rfl⟩
    simp
  have hLen : i < (edges.map AsmCore.leBytes64).length := by simpa using hi
  have hSp := ptsTo_allLen_split_slot (base := base) (stride := 8)
    (xs := edges.map AsmCore.leBytes64) hAll hLen (by simpa using h64)
  simpa [List.map_take, List.map_drop, ptsToU64] using hSp

private theorem ptsTo_edges_append_singleton {base : BitVec 64}
    {edges : List (BitVec 64)} (w : BitVec 64) (h64 : 8 * (edges.length + 1) ≤ 2 ^ 64) :
    (ptsTo base .full (edges.map AsmCore.leBytes64).flatten ∗
     ptsToU64 (base + BitVec.ofNat 64 (8 * edges.length)) .full w) =
      ptsTo base .full (((edges ++ [w]).map AsmCore.leBytes64).flatten) := by
  have hA1 : AllLen 8 (edges.map AsmCore.leBytes64) := by
    intro bs hbs; rcases List.mem_map.mp hbs with ⟨x, _, rfl⟩; simp
  have hA2 : AllLen 8 ([w].map AsmCore.leBytes64) := by
    intro bs hbs; simp at hbs; subst hbs; simp
  have hAp := ptsTo_allLen_append (base := base) (stride := 8) hA1 hA2 (by simpa using h64)
  simpa [List.map_append, ptsToU64] using hAp.symm

private theorem ptsToUninit_edges_pop_head {base : BitVec 64} {k : Nat} (hk : k < 12) :
    ptsToUninit (base + BitVec.ofNat 64 (8 * k)) (8 * (12 - k)) =
      (ptsToUninit (base + BitVec.ofNat 64 (8 * k)) 8 ∗
       ptsToUninit (base + BitVec.ofNat 64 (8 * (k + 1))) (8 * (12 - (k + 1)))) :=
  stackFrame_split_step_eq (by omega) (by omega) (by omega)
    (by rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

private theorem btreeChildrenOwnKV_append_singleton {K V : Type}
    (block : BitVec 64 → Nat → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (parentPtr : BitVec 64) {cps : List (BitVec 64)} {cs : List (BTreeNode K V)}
    (hlen : cps.length = cs.length) (cp : BitVec 64) (c : BTreeNode K V) :
    (BTreeChildrenOwnKV block btreeLayout24x32 keyHeap valHeap parentPtr 0 cps cs ∗
     BTreeNodeOwnKV block btreeLayout24x32 keyHeap valHeap cp parentPtr (some cps.length) c) =
      BTreeChildrenOwnKV block btreeLayout24x32 keyHeap valHeap parentPtr 0
        (cps ++ [cp]) (cs ++ [c]) := by
  rw [btreeChildrenOwnKV_append (block := block) (L := btreeLayout24x32)
    (keyHeap := keyHeap) (valHeap := valHeap) parentPtr 0 cps [cp] cs [c] hlen]
  simp only [Nat.zero_add, btreeChildrenOwnKV_cons, btreeChildrenOwnKV_nil, sepConj_emp]

private theorem ptsToU64_pair_eq_u128 (p a b : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) =
      ptsToU128 p .full (AsmCore.word128OfBytesLE (AsmCore.leBytes64 a ++ AsmCore.leBytes64 b) 0) := by
  unfold ptsToU64 ptsToU128
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero,
      List.take_of_length_le (by simp)]
  have h1 : AllLen 8 [AsmCore.leBytes64 a] := by intro bs h; simp at h; subst h; simp
  have h2 : AllLen 8 [AsmCore.leBytes64 b] := by intro bs h; simp at h; subst h; simp
  have hAp := ptsTo_allLen_append (base := p) (stride := 8) h1 h2 (by simp)
  simpa using hAp.symm

private theorem ptsToU64_triple_bupd_uninit (s a b c : BitVec 64) :
    (ptsToU64 s .full a ∗ ptsToU64 (s + 8#64) .full b ∗ ptsToU64 (s + 16#64) .full c) ⊢
      |==> ptsToUninit s 24 := by
  let q := AsmCore.word128OfBytesLE (AsmCore.leBytes64 a ++ AsmCore.leBytes64 b) 0
  have h1 : (ptsToU64 s .full a ∗ ptsToU64 (s + 8#64) .full b) = ptsToU128 s .full q :=
    ptsToU64_pair_eq_u128 s a b
  refine Entails.trans ?_ (ptsTo_24_bupd_uninit s q c)
  rw [← h1]; sep_perm

private theorem int_reach_step {K V B : Type}
    {allocStep : B → Nat → B → Prop}
    {keyCloneStep : B → K → B → Prop}
    {valCloneStep : B → V → B → Prop}
    {es : List (K × V)} {csTail : List (BTreeNode K V)} {i : Nat}
    (hLen : csTail.length = es.length) (hi : i < es.length)
    {b1 bCur bMid bVal bAfter : B}
    (hPre : BTreeCloneOpReach allocStep keyCloneStep valCloneStep
      (btreeClone24x32IntTailOps (es.take i) (csTail.take i)) b1 bCur)
    (hK : keyCloneStep bCur (es[i]'hi).1 bMid)
    (hV : valCloneStep bMid (es[i]'hi).2 bVal)
    (hC : BTreeClone24x32Reach allocStep keyCloneStep valCloneStep bVal (csTail[i]'(by omega)) bAfter) :
    BTreeCloneOpReach allocStep keyCloneStep valCloneStep
      (btreeClone24x32IntTailOps (es.take (i + 1)) (csTail.take (i + 1))) b1 bAfter := by
  have hiC : i < csTail.length := by omega
  rw [List.take_succ_eq_append_getElem hi, List.take_succ_eq_append_getElem hiC,
      btreeClone24x32IntTailOps_append _ _ _ _ (by simp [List.length_take]; omega),
      btreeCloneOpReach_append]
  refine ⟨bCur, hPre, ?_⟩
  rw [show [es[i]'hi] = [((es[i]'hi).1, (es[i]'hi).2)] from rfl]
  simp only [btreeClone24x32IntTailOps_cons, btreeClone24x32IntTailOps_nil_left,
    List.append_nil, BTreeCloneOpReach]
  exact ⟨bMid, hK, ⟨bVal, hV, hC⟩⟩

private theorem btreeNodeOwnKV_int_close {K V : Type}
    (block : BitVec 64 → Nat → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    {nodePtr parentPtr : BitVec 64} {parentIdx? : Option Nat}
    {es : List (K × V)} {cs : List (BTreeNode K V)}
    {valsBs keysBs : List (List (BitVec 8))} {edgePtrs : List (BitVec 64)}
    (hEdgeLen : edgePtrs.length = cs.length) (hCsLen : cs.length = es.length + 1)
    (hNz : nodePtr ≠ 0#64) (hAl : nodePtr.toNat % 8 = 0)
    (hW : nodePtr.toNat + 728 ≤ 2 ^ 64) (hCap : es.length ≤ 11)
    (hKLen : keysBs.length = es.length) (hKAll : AllLen 24 keysBs)
    (hVLen : valsBs.length = es.length) (hVAll : AllLen 32 valsBs) :
    (BTreeParentHdrAt btreeLayout24x32 nodePtr parentPtr parentIdx? ∗
     block nodePtr 728 ∗
     ptsTo (nodePtr + 0x168#64) .full keysBs.flatten ∗
     ptsToUninit (nodePtr + BitVec.ofNat 64 (0x168 + 24 * es.length)) (24 * (11 - es.length)) ∗
     ptsTo nodePtr .full valsBs.flatten ∗
     ptsToUninit (nodePtr + BitVec.ofNat 64 (32 * es.length)) (32 * (11 - es.length)) ∗
     ptsToU16 (nodePtr + 0x272#64) .full (BitVec.ofNat 16 es.length) ∗
     ptsToUninit (nodePtr + 0x274#64) 4 ∗
     ptsTo (nodePtr + 0x278#64) .full (edgePtrs.map AsmCore.leBytes64).flatten ∗
     ptsToUninit (nodePtr + BitVec.ofNat 64 (0x278 + 8 * edgePtrs.length))
       (8 * (12 - edgePtrs.length)) ∗
     HeapElemsOwn keyHeap keysBs (es.map Prod.fst) ∗
     HeapElemsOwn valHeap valsBs (es.map Prod.snd) ∗
     BTreeChildrenOwnKV block btreeLayout24x32 keyHeap valHeap nodePtr 0 edgePtrs cs) ⊢
      BTreeNodeOwnKV block btreeLayout24x32 keyHeap valHeap nodePtr parentPtr parentIdx?
        (.internal es cs) := by
  rw [btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_internal_raw]
  refine Entails.trans (by sep_perm) (sepConj_mono Entails.rfl ?_)
  refine Entails.trans ?_ (sepExists_intro _ valsBs)
  refine Entails.trans ?_ (sepExists_intro _ keysBs)
  refine Entails.trans ?_ (sepExists_intro _ edgePtrs)
  have hL :
      (btreeLayout24x32.nodeAlign = 8 ∧ btreeLayout24x32.leafBytes = 632 ∧
       btreeLayout24x32.internalBytes = 728 ∧ btreeLayout24x32.keysOff = 0x168 ∧
       btreeLayout24x32.keySize = 24 ∧ btreeLayout24x32.valsOff = 0 ∧
       btreeLayout24x32.valSize = 32 ∧ btreeLayout24x32.edgesOff = 0x278 ∧
       btreeLayout24x32.lenPtr nodePtr = nodePtr + 0x272#64 ∧
       btreeLayout24x32.leafPadOwn nodePtr = ptsToUninit (nodePtr + 0x274#64) 4 ∧
       btreeLayout24x32.internalPadOwn nodePtr = emp ∧
       BTREE_CAPACITY = 11 ∧ BTREE_MAX_EDGES = 12) := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl⟩
    · simp [BTreeNodeLayout.leafPadOwn, BTreeNodeLayout.padSegsOwn, btreeLayout24x32, sepConj_emp]
    · simp [BTreeNodeLayout.internalPadOwn, btreeLayout24x32]
  simp only [hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2.1,
    hL.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.2.2.1,
    hL.2.2.2.2.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.2.2.2.2.2,
    emp_sepConj, BitVec.add_zero, Nat.zero_add]
  refine pure_sepConj_intro_left ⟨hEdgeLen, hCsLen⟩ ?_
  refine pure_sepConj_intro_left
    ⟨hNz, hAl, by omega, hCap, hKLen, hKAll, hVLen, hVAll⟩ ?_
  refine pure_sepConj_intro_left ⟨hW, by omega⟩ ?_
  sep_perm

private theorem clone24x32Post_int_intro {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeMap24x32CloneOps K V B onExit pl)
    {nodePtr parentPtr newRootPtr sretPtr : BitVec 64} {parentIdx? : Option Nat}
    {h : Nat} {es : List (K × V)} {cs newCs : List (BTreeNode K V)} {b0 b' : B}
    (hNz : newRootPtr ≠ 0#64)
    (hCsLen : cs.length = newCs.length)
    (hShape : BTreeSameShapeList cs newCs)
    (hCsToList : newCs.map BTreeNode.toList = cs.map BTreeNode.toList)
    (hReach : BTreeClone24x32Reach ops.allocOps.allocStep ops.keyCloneStep ops.valCloneStep
      b0 (.internal es cs) b') :
    (BTreeNodeOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
        nodePtr parentPtr parentIdx? (.internal es cs) ∗
     ptsToU64 sretPtr .full newRootPtr ∗
     ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 (h + 1)) ∗
     ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (BTreeNode.internal es cs).size) ∗
     BTreeNodeOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
       newRootPtr 0#64 none (.internal es newCs) ∗
     ops.allocOps.pool b') ⊢
      clone24x32Post ops nodePtr parentPtr parentIdx? (h + 1) (.internal es cs) sretPtr b0 := by
  unfold clone24x32Post RustBTreeCloneOutAt
  refine sepConj_mono Entails.rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ newRootPtr)
  refine Entails.trans ?_ (sepExists_intro _ (BTreeNode.internal es newCs))
  refine Entails.trans ?_ (sepExists_intro _ b')
  have hToList : (BTreeNode.internal es newCs).toList = (BTreeNode.internal es cs).toList := by
    simp only [BTreeNode.toList_internal, hCsToList]
  refine pure_sepConj_intro_left ⟨hNz, ⟨rfl, hCsLen, hShape⟩, hToList, hReach⟩ ?_
  simp only [sepConj_assoc]
  refine pure_sepConj_intro_left hNz ?_
  sep_perm

/-! ## 2. Internal-Loop State & Return Continuation -/

private def intWpRet {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (ab : AllocaId → BitVec 64)
    (nodePtr parentPtr sretPtr : BitVec 64) (parentIdx? : Option Nat)
    (h : Nat) (es : List (K × V)) (cs : List (BTreeNode K V)) (b0 : B) : List Val → SepProp :=
  fun rets =>
    |==> (midAllocaRes arm64V4Arch.logic btreeMap24x32CloneSubtree_l2.allocas ab ∗
      ⌜rets = []⌝ ∗
      clone24x32Post ops nodePtr parentPtr parentIdx? (h + 1) (.internal es cs) sretPtr b0)

/-- Shared internal-loop frame resources independent of the iteration index `i`. -/
private def intLoopStatic {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (ab : AllocaId → BitVec 64)
    (nodePtr parentPtr newInt sretPtr : BitVec 64) (parentIdx? : Option Nat)
    (h : Nat) (es : List (K × V)) (cs : List (BTreeNode K V))
    (sEdgePtrs : List (BitVec 64)) : SepProp :=
  ⌜(ab 0).toNat + 192 ≤ 2 ^ 64 ∧ h + 1 ≤ 32 ∧
    newInt ≠ 0#64 ∧ newInt.toNat % 8 = 0 ∧ newInt.toNat + 728 ≤ 2 ^ 64 ∧
    nodePtr ≠ 0#64 ∧ nodePtr.toNat % 8 = 0 ∧ nodePtr.toNat + 728 ≤ 2 ^ 64 ∧
    es.length ≤ 11 ∧ sEdgePtrs.length = cs.length ∧ cs.length = es.length + 1⌝ ∗
  ptsToU64 (ab 0) .full sretPtr ∗
  ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 h) ∗
  ptsToUninit (ab 0 + 16#64) 24 ∗
  ptsToUninit (ab 0 + 40#64) 24 ∗
  ptsToUninit (ab 0 + 64#64) 8 ∗
  ptsToUninit (ab 0 + 96#64) 2 ∗
  ptsToU64 (ab 0 + 128#64) .full newInt ∗
  ptsToU64 (ab 0 + 128#64 + 8#64) .full (BitVec.ofNat 64 (h + 1)) ∗
  ptsToUninit (ab 0 + 128#64 + 16#64) 8 ∗
  ptsToUninit (ab 0 + 152#64) 8 ∗
  ptsToUninit (ab 0 + 160#64) 24 ∗
  ptsToUninit (ab 0 + 184#64) 8 ∗
  ptsToUninit sretPtr 24 ∗
  BTreeParentHdrAt btreeLayout24x32 nodePtr parentPtr parentIdx? ∗
  ops.allocOps.block nodePtr 728 ∗
  ptsToUninit (nodePtr + BitVec.ofNat 64 (0x168 + 24 * es.length)) (24 * (11 - es.length)) ∗
  ptsToUninit (nodePtr + BitVec.ofNat 64 (32 * es.length)) (32 * (11 - es.length)) ∗
  ptsToU16 (nodePtr + 0x272#64) .full (BitVec.ofNat 16 es.length) ∗
  ptsToUninit (nodePtr + 0x274#64) 4 ∗
  ptsTo (nodePtr + 0x278#64) .full (sEdgePtrs.map AsmCore.leBytes64).flatten ∗
  ptsToUninit (nodePtr + BitVec.ofNat 64 (0x278 + 8 * sEdgePtrs.length))
    (8 * (12 - sEdgePtrs.length)) ∗
  ops.allocOps.block newInt 728 ∗
  ptsToU64 (newInt + 0x160#64) .full 0#64 ∗
  ptsToUninit (newInt + 0x270#64) 2 ∗
  ptsToUninit (newInt + 0x274#64) 4

/-- Internal-loop state predicate at B6 header (`i < es.length`). -/
private def intLoopState {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (ab : AllocaId → BitVec 64)
    (nodePtr parentPtr newInt sretPtr : BitVec 64) (parentIdx? : Option Nat)
    (h : Nat) (es : List (K × V)) (cs : List (BTreeNode K V))
    (sKeysBs sValsBs : List (List (BitVec 8))) (sEdgePtrs : List (BitVec 64))
    (i : Nat) (dKeysBs dValsBs : List (List (BitVec 8)))
    (dEdgePtrs : List (BitVec 64)) (dChildren : List (BTreeNode K V))
    (scratch : List (BitVec 8)) (bCur : B) : SepProp :=
  intLoopStatic ops ab nodePtr parentPtr newInt sretPtr parentIdx? h es cs sEdgePtrs ∗
  ptsToUninit (ab 0 + 72#64) 24 ∗
  ptsTo (ab 0 + 98#64) .full scratch ∗
  ptsTo (nodePtr + 0x168#64) .full sKeysBs.flatten ∗
  ptsTo nodePtr .full sValsBs.flatten ∗
  HeapElemsOwn ops.keyHeap sKeysBs (es.map Prod.fst) ∗
  HeapElemsOwn ops.valHeap sValsBs (es.map Prod.snd) ∗
  BTreeChildrenOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
    nodePtr 0 sEdgePtrs cs ∗
  ptsTo (newInt + 0x168#64) .full dKeysBs.flatten ∗
  ptsToUninit (newInt + BitVec.ofNat 64 (0x168 + 24 * i)) (24 * (11 - i)) ∗
  ptsTo newInt .full dValsBs.flatten ∗
  ptsToUninit (newInt + BitVec.ofNat 64 (32 * i)) (32 * (11 - i)) ∗
  ptsToU16 (newInt + 0x272#64) .full (BitVec.ofNat 16 i) ∗
  ptsTo (newInt + 0x278#64) .full (dEdgePtrs.map AsmCore.leBytes64).flatten ∗
  ptsToUninit (newInt + BitVec.ofNat 64 (0x278 + 8 * (i + 1))) (8 * (12 - (i + 1))) ∗
  HeapElemsOwn ops.keyHeap dKeysBs ((es.take i).map Prod.fst) ∗
  HeapElemsOwn ops.valHeap dValsBs ((es.take i).map Prod.snd) ∗
  BTreeChildrenOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
    newInt 0 dEdgePtrs dChildren ∗
  ops.allocOps.pool bCur

/-! ## 3. Shared Exit Block B29 (Store `sret` + Reclaim Alloca) -/

private theorem int_exit_b29 {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (cfg : Arm64CallCfg) (fuel h : Nat) (ab : AllocaId → BitVec 64)
    (hab : (ab 0).toNat + 192 ≤ 2 ^ 64)
    (nodePtr parentPtr newInt sretPtr : BitVec 64) (parentIdx? : Option Nat)
    (es : List (K × V)) (cs : List (BTreeNode K V)) (b0 : B)
    (scratch' : List (BitVec 8)) (hScrLen' : scratch'.length = 30)
    (accFinal : Nat) (F : SepProp)
    (hRet :
      (F ∗
       ptsToU64 sretPtr .full newInt ∗
       ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 (h + 1)) ∗
       ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 accFinal)) ⊢
        clone24x32Post ops nodePtr parentPtr parentIdx? (h + 1) (.internal es cs) sretPtr b0) :
    (F ∗
     ptsToU64 (ab 0) .full sretPtr ∗
     ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 h) ∗
     ptsToUninit (ab 0 + 16#64) 24 ∗
     ptsToUninit (ab 0 + 40#64) 24 ∗
     ptsToUninit (ab 0 + 64#64) 8 ∗
     ptsToUninit (ab 0 + 72#64) 24 ∗
     ptsToUninit (ab 0 + 96#64) 2 ∗
     ptsTo (ab 0 + 98#64) .full scratch' ∗
     ptsToU64 (ab 0 + 128#64) .full newInt ∗
     ptsToU64 (ab 0 + 128#64 + 8#64) .full (BitVec.ofNat 64 (h + 1)) ∗
     ptsToUninit (ab 0 + 128#64 + 16#64) 8 ∗
     ptsToUninit (ab 0 + 152#64) 8 ∗
     ptsToUninit (ab 0 + 160#64) 24 ∗
     ptsToUninit (ab 0 + 184#64) 8 ∗
     ptsToUninit sretPtr 24) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased clone24x32Prog (clone24x32Ext ops) cfg
        (fun o _ => onExit o) fuel) .erased (clone24x32Ext ops) cfg
        btreeMap24x32CloneSubtree_l2 ab
        (intWpRet ops ab nodePtr parentPtr sretPtr parentIdx? h es cs b0)
        (intWpRet ops ab nodePtr parentPtr sretPtr parentIdx? h es cs b0)
        (fun o _ => onExit o) 29
        [.int .w64 (ab 0 + 192#64), .int .w64 (BitVec.ofNat 64 accFinal)] := by
  ipm enter as [hF, hA0, hA8, hA16, hA40, hA64, hA72, hA96, hScr',
    hA128, hA136, hA144, hA152, hA160, hA184, hOut]
  ipm have hA128Q0 consuming [hA128, hA136] by
    (Entails.of_eq (ptsToU64_pair_eq_u128 (ab 0 + 128#64) newInt (BitVec.ofNat 64 (h + 1))))
  ipm have hA144' consuming hA144 by
    (Entails.of_eq (show ptsToUninit (ab 0 + 128#64 + 16#64) 8 = ptsToUninit (ab 0 + 144#64) 8 by
      rw [show ab 0 + 128#64 + 16#64 = ab 0 + 144#64 by bv_omega]))
  ipm have [hOutLo, hOutHi] consuming hOut by
    (Entails.of_eq (ptsToUninit_24_split_v128_u64 sretPtr))
  v5_ipm_do prog_steps_block
  v5_ipm_do prog_steps_block
  v5_ipm_do prog_steps_block
  dsimp only [intWpRet]
  ipm update hA0Un consuming hA0 by (ptsToU64_to_uninit (ab 0) sretPtr)
  ipm update hA8Un consuming hA8 by (ptsToU64_to_uninit (ab 0 + 8#64) (BitVec.ofNat 64 h))
  ipm update hA98Un consuming hScr' by (spatial_ptsTo_bupd_uninit_0 Entails.rfl hScrLen' rfl)
  have hA128Bupd :
      (ptsToU128 (ab 0 + 128#64) .full
          (AsmCore.word128OfBytesLE (AsmCore.leBytes64 newInt ++ AsmCore.leBytes64 (BitVec.ofNat 64 (h + 1))) 0) ∗
       ptsToU64 (ab 0 + 144#64) .full (BitVec.ofNat 64 accFinal)) ⊢ |==> ptsToUninit (ab 0 + 128#64) 24 := by
    rw [show ab 0 + 144#64 = ab 0 + 128#64 + 16#64 by bv_omega]
    exact ptsTo_24_bupd_uninit (ab 0 + 128#64) _ (BitVec.ofNat 64 accFinal)
  ipm update hA128Un consuming [hA128Q0, H11] by hA128Bupd
  ipm have [hOut0, hOut8] consuming H1 by
    (Entails.of_eq (ptsToU64_pair_eq_u128 sretPtr newInt (BitVec.ofNat 64 (h + 1))).symm)
  ipm exit
  prog_reclaim
  dsimp only [Val.encodeLE]
  exact Entails.trans (sepConj_elim_right _ _)
    (Entails.trans (by unfold ptsToU64; sep_perm) hRet)

/-- Factored internal-node write block B28 (`+01c8`..`+023c`) with opaque frame `F`. -/
private theorem int_write_b28 {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (cfg : Arm64CallCfg) (fuel h : Nat) (ab : AllocaId → BitVec 64)
    (nodePtr parentPtr newInt sretPtr ciNewPtr : BitVec 64) (parentIdx? : Option Nat)
    (es : List (K × V)) (cs : List (BTreeNode K V)) (b0 : B)
    (i : Nat) (hi : i < es.length) (hcap : es.length ≤ 11)
    (newKeyBs : List (BitVec 8)) (hNKLen : newKeyBs.length = 24)
    (scratch' : List (BitVec 8)) (hScrLen' : scratch'.length = 30)
    (tag : BitVec 8) (w27' : BitVec 64)
    (ciSize accSize acc' : Nat)
    (hAccNext : BitVec.ofNat 64 ciSize + BitVec.ofNat 64 accSize + 1#64 = BitVec.ofNat 64 acc')
    (F : SepProp)
    (hContLoop : i + 1 < es.length →
      (F ∗
       ptsToUninit (ab 0 + 40#64) 24 ∗
       ptsToUninit (ab 0 + 72#64) 24 ∗
       ptsTo (ab 0 + 98#64) .full scratch' ∗
       ptsTo (newInt + BitVec.ofNat 64 (360 + 24 * i)) .full newKeyBs ∗
       ptsTo (newInt + BitVec.ofNat 64 (32 * i)) .full (tag :: w27'.truncate 8 :: scratch') ∗
       ptsToU16 (newInt + 0x272#64) .full (BitVec.ofNat 16 (i + 1)) ∗
       ptsToU64 (newInt + BitVec.ofNat 64 (0x278 + 8 * (i + 1))) .full ciNewPtr ∗
       ptsToU64 (ciNewPtr + 0x160#64) .full newInt ∗
       ptsToU16 (ciNewPtr + 0x270#64) .full (BitVec.ofNat 16 (i + 1)) ∗
       ptsToU16 (nodePtr + 0x272#64) .full (BitVec.ofNat 16 es.length)) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased clone24x32Prog (clone24x32Ext ops) cfg
          (fun o _ => onExit o) fuel) .erased (clone24x32Ext ops) cfg
          btreeMap24x32CloneSubtree_l2 ab
          (intWpRet ops ab nodePtr parentPtr sretPtr parentIdx? h es cs b0)
          (intWpRet ops ab nodePtr parentPtr sretPtr parentIdx? h es cs b0)
          (fun o _ => onExit o) 6
          [.int .w64 nodePtr, .int .w64 (BitVec.ofNat 64 (32 * (i + 1))),
           .int .w64 (ab 0 + 192#64), .int .w64 (BitVec.ofNat 64 (360 + 24 * (i + 1))),
           .int .w64 (BitVec.ofNat 64 h), .int .w64 newInt,
           .int .w64 (BitVec.ofNat 64 (80 + (i + 1))), .int .w64 w27',
           .int .w64 (BitVec.ofNat 64 acc')])
    (hContExit : ¬ i + 1 < es.length →
      (F ∗
       ptsToUninit (ab 0 + 40#64) 24 ∗
       ptsToUninit (ab 0 + 72#64) 24 ∗
       ptsTo (ab 0 + 98#64) .full scratch' ∗
       ptsTo (newInt + BitVec.ofNat 64 (360 + 24 * i)) .full newKeyBs ∗
       ptsTo (newInt + BitVec.ofNat 64 (32 * i)) .full (tag :: w27'.truncate 8 :: scratch') ∗
       ptsToU16 (newInt + 0x272#64) .full (BitVec.ofNat 16 (i + 1)) ∗
       ptsToU64 (newInt + BitVec.ofNat 64 (0x278 + 8 * (i + 1))) .full ciNewPtr ∗
       ptsToU64 (ciNewPtr + 0x160#64) .full newInt ∗
       ptsToU16 (ciNewPtr + 0x270#64) .full (BitVec.ofNat 16 (i + 1)) ∗
       ptsToU16 (nodePtr + 0x272#64) .full (BitVec.ofNat 16 es.length)) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased clone24x32Prog (clone24x32Ext ops) cfg
          (fun o _ => onExit o) fuel) .erased (clone24x32Ext ops) cfg
          btreeMap24x32CloneSubtree_l2 ab
          (intWpRet ops ab nodePtr parentPtr sretPtr parentIdx? h es cs b0)
          (intWpRet ops ab nodePtr parentPtr sretPtr parentIdx? h es cs b0)
          (fun o _ => onExit o) 29
          [.int .w64 (ab 0 + 192#64), .int .w64 (BitVec.ofNat 64 acc')]) :
    (F ∗
     ptsToU64 (ab 0 + 40#64) .full ciNewPtr ∗
     ptsToU64 (ab 0 + 40#64 + 8#64) .full (BitVec.ofNat 64 h) ∗
     ptsToU64 (ab 0 + 40#64 + 16#64) .full (BitVec.ofNat 64 ciSize) ∗
     ptsTo (ab 0 + 72#64) .full newKeyBs ∗
     ptsTo (ab 0 + 98#64) .full scratch' ∗
     ptsToUninit (newInt + BitVec.ofNat 64 (360 + 24 * i)) 24 ∗
     ptsToUninit (newInt + BitVec.ofNat 64 (32 * i)) 32 ∗
     ptsToU16 (newInt + 0x272#64) .full (BitVec.ofNat 16 i) ∗
     ptsToUninit (newInt + BitVec.ofNat 64 (0x278 + 8 * (i + 1))) 8 ∗
     ptsToU64 (ciNewPtr + 0x160#64) .full 0#64 ∗
     ptsToUninit (ciNewPtr + 0x270#64) 2 ∗
     ptsToU16 (nodePtr + 0x272#64) .full (BitVec.ofNat 16 es.length)) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased clone24x32Prog (clone24x32Ext ops) cfg
        (fun o _ => onExit o) fuel) .erased (clone24x32Ext ops) cfg
        btreeMap24x32CloneSubtree_l2 ab
        (intWpRet ops ab nodePtr parentPtr sretPtr parentIdx? h es cs b0)
        (intWpRet ops ab nodePtr parentPtr sretPtr parentIdx? h es cs b0)
        (fun o _ => onExit o) 28
        [.int .w64 ciNewPtr, .int .w64 (BitVec.ofNat 64 i), .int .w64 nodePtr,
         .int .w64 (BitVec.ofNat 64 (32 * i)), .int .w64 (ab 0 + 192#64),
         .int .w64 (BitVec.ofNat 64 (360 + 24 * i)), .int .w64 (BitVec.ofNat 64 ciSize),
         .int .w64 (BitVec.ofNat 64 h), .int .w64 newInt, .int .w64 (BitVec.ofNat 64 (80 + i)),
         .int .w64 (BitVec.zeroExtend 64 tag), .int .w64 w27',
         .int .w64 (BitVec.ofNat 64 accSize)] := by
  ipm enter as [hF, hCiOut0, hCiOut8, hCiOut16, hNKMem, hScr, hDKSlot, hDVSlot, hDLen, hDESlot, hCiPar, hCiPIdx, hSLen]
  have hNKSplit : ptsTo (ab 0 + 72#64) .full newKeyBs =
      (ptsToU128 (ab 0 + 72#64) .full (AsmCore.word128OfBytesLE newKeyBs 0) ∗
       ptsToU64 (ab 0 + 88#64) .full (AsmCore.word64OfBytesLE newKeyBs 16)) := by
    rw [ptsTo_24_split_v128_u64 hNKLen, show ab 0 + 72#64 + 16#64 = ab 0 + 88#64 by bv_omega]
  ipm have [hNKLo, hNKHi] consuming hNKMem by (Entails.of_eq hNKSplit)
  ipm have [hDKSlotLo, hDKSlotHi] consuming hDKSlot by
    (Entails.of_eq (ptsToUninit_24_split_v128_u64 (newInt + BitVec.ofNat 64 (360 + 24 * i))))
  ipm have [hDVU16, hDVLo16, hDVHi14] consuming hDVSlot by
    (Entails.of_eq (dstVal32_split_u16_unaligned (newInt + BitVec.ofNat 64 (32 * i))))
  ipm have [hScrLo, hScrDrop16] consuming hScr by (Entails.of_eq (scratch30_split_lo16 hScrLen'))
  have hti32 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 i)) = BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hUmaddlKey :
      newInt + 360#64 + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 i)) * 24#64 =
        newInt + BitVec.ofNat 64 (360 + 24 * i) := by
    rw [hti32, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    have h1 : 360 % 2 ^ 64 = 360 := by decide
    have h2 : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
    have h3 : 24 % 2 ^ 64 = 24 := by decide
    have h4 : (i * 24) % 2 ^ 64 = i * 24 := Nat.mod_eq_of_lt (by omega)
    have h5 : (360 + i * 24) % 2 ^ 64 = 360 + i * 24 := Nat.mod_eq_of_lt (by omega)
    have h6 : (360 + 24 * i) % 2 ^ 64 = 360 + 24 * i := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2, h3, h4, h5, h6]; omega
  have hLslVal :
      newInt + BitVec.ofNat 64 i <<< 5 = newInt + BitVec.ofNat 64 (32 * i) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have hLslEdge :
      newInt + 632#64 + ((BitVec.ofNat 64 i + 1#64) <<< 3) =
        newInt + BitVec.ofNat 64 (0x278 + 8 * (i + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  v5_ipm_do prog_steps_block
  rw [hUmaddlKey, hLslVal]
  -- Rejoin `scratch'` and re-split hi16 at `ab 0 + 112`; prepare `newInt + 32*i + 16`
  ipm have hDLenRaw consuming H111 by Entails.rfl
  ipm have hScrMid consuming [hScrLo, hScrDrop16] by
    (Entails.of_eq (scratch30_split_lo16 hScrLen').symm)
  have hScrHiSplit : ptsTo (ab 0 + 98#64) .full scratch' =
      (ptsTo (ab 0 + 98#64) .full (scratch'.take 14) ∗
       ptsToU128 (ab 0 + 112#64) .full (AsmCore.word128OfBytesLE scratch' 14)) := by
    rw [scratch30_split_hi16 hScrLen', show ab 0 + 98#64 + 14#64 = ab 0 + 112#64 by bv_omega]
  ipm have [hScrTake14, hScrHi] consuming hScrMid by (Entails.of_eq hScrHiSplit)
  ipm update [hDV14, hDVHi16] consuming [H, hDVHi14] by
    (dstVal32_prep_hi16 (newInt + BitVec.ofNat 64 (32 * i)) (AsmCore.word128OfBytesLE scratch' 0))
  have hA72Bupd :
      (ptsToU128 (ab 0 + 72#64) .full (AsmCore.word128OfBytesLE newKeyBs 0) ∗
       ptsToU64 (ab 0 + 88#64) .full (AsmCore.word64OfBytesLE newKeyBs 16)) ⊢
        |==> ptsToUninit (ab 0 + 72#64) 24 := by
    rw [show ab 0 + 88#64 = ab 0 + 72#64 + 16#64 by bv_omega]
    exact ptsTo_24_bupd_uninit (ab 0 + 72#64) _ _
  ipm update hA72Un consuming [hNKLo, hNKHi] by hA72Bupd
  ipm update hA40Un consuming [hCiOut0, hCiOut8, hCiOut16] by
    (ptsToU64_triple_bupd_uninit (ab 0 + 40#64) ciNewPtr (BitVec.ofNat 64 h)
      (BitVec.ofNat 64 ciSize))
  have hDKSlotJoin :
      (ptsTo (newInt + BitVec.ofNat 64 (360 + 24 * i)) .full (AsmCore.leBytes128 (AsmCore.word128OfBytesLE newKeyBs 0)) ∗
       ptsTo (newInt + BitVec.ofNat 64 (360 + 24 * i) + 16#64) .full (AsmCore.leBytes64 (AsmCore.word64OfBytesLE newKeyBs 16))) =
        ptsTo (newInt + BitVec.ofNat 64 (360 + 24 * i)) .full newKeyBs :=
    (ptsTo_24_split_v128_u64 (p := newInt + BitVec.ofNat 64 (360 + 24 * i)) hNKLen).symm
  ipm have hDKSlot' consuming [H11, H1] by (Entails.of_eq hDKSlotJoin)
  v5_ipm_do prog_steps_block
  ipm have hScr' consuming [hScrTake14, hScrHi] by (Entails.of_eq hScrHiSplit.symm)
  ipm have hDVSlot' consuming [H1111, hDV14, H111] by
    (Entails.of_eq (dstVal32_join_u16 (dst := newInt + BitVec.ofNat 64 (32 * i)) hScrLen' tag (w27'.truncate 8)))
  have hDLen16 : BitVec.truncate 16 (BitVec.truncate 32 (BitVec.ofNat 64 i) + 1#32) =
      BitVec.ofNat 16 (i + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
    have h2 : i % 2 ^ 32 = i := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]; omega
  have hIdx16 : BitVec.truncate 16 (BitVec.ofNat 64 i + 1#64) = BitVec.ofNat 16 (i + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
    rw [h1]; omega
  have hCmpEq :
      (BitVec.ofNat 64 (80 + i) + 1#64 - 80#64).ult (BitVec.zeroExtend 64 (BitVec.ofNat 16 es.length)) =
        decide (i + 1 < es.length) := by
    simp only [BitVec.ult, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have h1 : (80 + i) % 2 ^ 64 = 80 + i := Nat.mod_eq_of_lt (by omega)
    have h2 : 1 % 2 ^ 64 = 1 := by decide
    have h3 : (80 + i + 1) % 2 ^ 64 = 80 + i + 1 := Nat.mod_eq_of_lt (by omega)
    have h4 : 80 % 2 ^ 64 = 80 := by decide
    have h5 : (2 ^ 64 - 80 + (80 + i + 1)) % 2 ^ 64 = i + 1 := by omega
    have h6 : es.length % 2 ^ 16 = es.length := Nat.mod_eq_of_lt (by omega)
    have h7 : es.length % 2 ^ 64 = es.length := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2, h3, h4, h5, h6, h7]
  rw [hCmpEq]
  by_cases hNext : i + 1 < es.length
  · simp only [hNext, decide_true, ↓reduceIte]
    have hNextVal : BitVec.ofNat 64 (32 * i) + 32#64 = BitVec.ofNat 64 (32 * (i + 1)) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hNextKey : BitVec.ofNat 64 (360 + 24 * i) + 24#64 = BitVec.ofNat 64 (360 + 24 * (i + 1)) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hNextEdge : BitVec.ofNat 64 (80 + i) + 1#64 = BitVec.ofNat 64 (80 + (i + 1)) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hNextVal, hNextKey, hNextEdge, hAccNext]
    ipm exit
    refine Entails.trans (sepConj_elim_right _ _) (Entails.trans ?_ (hContLoop hNext))
    rw [hDLen16, hIdx16]; dsimp only [Val.encodeLE]; unfold ptsToU64 ptsToU16; sep_perm
  · simp only [hNext, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [hAccNext]
    ipm exit
    refine Entails.trans (sepConj_elim_right _ _) (Entails.trans ?_ (hContExit hNext))
    rw [hDLen16, hIdx16]; dsimp only [Val.encodeLE]; unfold ptsToU64 ptsToU16; sep_perm

/-! ## 4. Shared Join Block B22 (Child `i + 1` Clone + Node Update + Loop/Exit) -/

private theorem int_iter_join_b22 {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (cfg : Arm64CallCfg) (fuel depthBound h : Nat)
    (hRecChild : ∀ (cPtr cPar : BitVec 64) (cIdx? : Option Nat)
      (cNode : BTreeNode K V) (cSret : BitVec 64) (cB : B),
      Clone24x32CallOk ops cfg fuel depthBound h cPtr cPar cIdx? cNode cSret cB)
    (ab : AllocaId → BitVec 64)
    (nodePtr parentPtr newInt sretPtr : BitVec 64) (parentIdx? : Option Nat)
    (es : List (K × V)) (c0 : BTreeNode K V) (csTail : List (BTreeNode K V))
    (sKeysBs sValsBs : List (List (BitVec 8))) (sEdgePtrs : List (BitVec 64))
    (b0 bC0 b1 : B)
    (hC0Reach : BTreeClone24x32Reach ops.allocOps.allocStep ops.keyCloneStep ops.valCloneStep
      b0 c0 bC0)
    (hAllocStep : ops.allocOps.allocStep bC0 728 b1)
    (hUH : BTreeUniformHeight (h + 1) (.internal es (c0 :: csTail)))
    (hCsNonRoot : ∀ c ∈ (c0 :: csTail), BTreeLenWf false c)
    (hSz : (BTreeNode.internal es (c0 :: csTail)).size < 2 ^ 63)
    (hDepth : ∀ p ∈ (BTreeNode.internal es (c0 :: csTail)).toList, ops.valDepth p.2 ≤ depthBound)
    (hSKLen : sKeysBs.length = es.length) (hSKAll : AllLen 24 sKeysBs)
    (hSVLen : sValsBs.length = es.length) (hSVAll : AllLen 32 sValsBs)
    (i : Nat) (hi : i < es.length)
    (dKeysBs dValsBs : List (List (BitVec 8)))
    (hDKLen : dKeysBs.length = i) (hDKAll : AllLen 24 dKeysBs)
    (hDVLen : dValsBs.length = i) (hDVAll : AllLen 32 dValsBs)
    (dEdgePtrs : List (BitVec 64)) (dChildren : List (BTreeNode K V))
    (hDELen : dEdgePtrs.length = i + 1) (hDCLen : dChildren.length = i + 1)
    (hDShape : BTreeSameShapeList ((c0 :: csTail).take (i + 1)) dChildren)
    (hDToList : dChildren.map BTreeNode.toList = ((c0 :: csTail).take (i + 1)).map BTreeNode.toList)
    (newKeyBs : List (BitVec 8)) (hNKLen : newKeyBs.length = 24)
    (scratch' : List (BitVec 8)) (hScrLen' : scratch'.length = 30)
    (tag : BitVec 8) (w27' : BitVec 64)
    (accSize : Nat)
    (hAccEq : accSize = i + (((c0 :: csTail).take (i + 1)).map BTreeNode.size).sum)
    (bCur bMid bVal : B)
    (hReachCur : BTreeCloneOpReach ops.allocOps.allocStep ops.keyCloneStep ops.valCloneStep
      (btreeClone24x32IntTailOps (es.take i) (csTail.take i)) b1 bCur)
    (hKeyStep : ops.keyCloneStep bCur (es[i]'hi).1 bMid)
    (hValStep : ops.valCloneStep bMid (es[i]'hi).2 bVal)
    (hCsTailLen : csTail.length = es.length)
    (hBudChildAndRest : BTreeCloneOpBudget ops.allocOps.canAlloc ops.allocOps.allocStep
      ops.canCloneKey ops.keyCloneStep ops.canCloneVal ops.valCloneStep
      (btreeClone24x32Ops (csTail[i]'(by omega)) ++
        btreeClone24x32IntTailOps (es.drop (i + 1)) (csTail.drop (i + 1))) bVal)
    (hLoopCont : ∀ (_hNext : i + 1 < es.length)
      (dKeys' dVals' : List (List (BitVec 8)))
      (dEdges' : List (BitVec 64)) (dCh' : List (BTreeNode K V))
      (scr : List (BitVec 8)) (w : BitVec 64) (acc' : Nat) (b' : B),
      dKeys'.length = i + 1 → AllLen 24 dKeys' →
      dVals'.length = i + 1 → AllLen 32 dVals' →
      dEdges'.length = i + 2 → dCh'.length = i + 2 →
      BTreeSameShapeList ((c0 :: csTail).take (i + 2)) dCh' →
      dCh'.map BTreeNode.toList = ((c0 :: csTail).take (i + 2)).map BTreeNode.toList →
      scr.length = 30 →
      acc' = (i + 1) + (((c0 :: csTail).take (i + 2)).map BTreeNode.size).sum →
      BTreeCloneOpReach ops.allocOps.allocStep ops.keyCloneStep ops.valCloneStep
        (btreeClone24x32IntTailOps (es.take (i + 1)) (csTail.take (i + 1))) b1 b' →
      BTreeCloneOpBudget ops.allocOps.canAlloc ops.allocOps.allocStep
        ops.canCloneKey ops.keyCloneStep ops.canCloneVal ops.valCloneStep
        (btreeClone24x32IntTailOps (es.drop (i + 1)) (csTail.drop (i + 1))) b' →
      intLoopState ops ab nodePtr parentPtr newInt sretPtr parentIdx? h es (c0 :: csTail)
        sKeysBs sValsBs sEdgePtrs (i + 1) dKeys' dVals' dEdges' dCh' scr b' ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased clone24x32Prog (clone24x32Ext ops) cfg
          (fun o _ => onExit o) fuel) .erased (clone24x32Ext ops) cfg
          btreeMap24x32CloneSubtree_l2 ab
          (intWpRet ops ab nodePtr parentPtr sretPtr parentIdx? h es (c0 :: csTail) b0)
          (intWpRet ops ab nodePtr parentPtr sretPtr parentIdx? h es (c0 :: csTail) b0)
          (fun o _ => onExit o) 6
          [.int .w64 nodePtr, .int .w64 (BitVec.ofNat 64 (32 * (i + 1))),
           .int .w64 (ab 0 + 192#64), .int .w64 (BitVec.ofNat 64 (360 + 24 * (i + 1))),
           .int .w64 (BitVec.ofNat 64 h), .int .w64 newInt,
           .int .w64 (BitVec.ofNat 64 (80 + (i + 1))), .int .w64 w,
           .int .w64 (BitVec.ofNat 64 acc')]) :
    (intLoopStatic ops ab nodePtr parentPtr newInt sretPtr parentIdx? h es (c0 :: csTail) sEdgePtrs ∗
     ptsTo (ab 0 + 72#64) .full newKeyBs ∗
     ops.keyHeap newKeyBs (es[i]'hi).1 ∗
     ops.valHeap (tag :: w27'.truncate 8 :: scratch') (es[i]'hi).2 ∗
     ptsTo (ab 0 + 98#64) .full scratch' ∗
     ptsTo (nodePtr + 0x168#64) .full sKeysBs.flatten ∗
     ptsTo nodePtr .full sValsBs.flatten ∗
     HeapElemsOwn ops.keyHeap sKeysBs (es.map Prod.fst) ∗
     HeapElemsOwn ops.valHeap sValsBs (es.map Prod.snd) ∗
     BTreeChildrenOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
       nodePtr 0 sEdgePtrs (c0 :: csTail) ∗
     ptsTo (newInt + 0x168#64) .full dKeysBs.flatten ∗
     ptsToUninit (newInt + BitVec.ofNat 64 (0x168 + 24 * i)) (24 * (11 - i)) ∗
     ptsTo newInt .full dValsBs.flatten ∗
     ptsToUninit (newInt + BitVec.ofNat 64 (32 * i)) (32 * (11 - i)) ∗
     ptsToU16 (newInt + 0x272#64) .full (BitVec.ofNat 16 i) ∗
     ptsTo (newInt + 0x278#64) .full (dEdgePtrs.map AsmCore.leBytes64).flatten ∗
     ptsToUninit (newInt + BitVec.ofNat 64 (0x278 + 8 * (i + 1))) (8 * (12 - (i + 1))) ∗
     HeapElemsOwn ops.keyHeap dKeysBs ((es.take i).map Prod.fst) ∗
     HeapElemsOwn ops.valHeap dValsBs ((es.take i).map Prod.snd) ∗
     BTreeChildrenOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
       newInt 0 dEdgePtrs dChildren ∗
     ops.allocOps.pool bVal) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased clone24x32Prog (clone24x32Ext ops) cfg
        (fun o _ => onExit o) fuel) .erased (clone24x32Ext ops) cfg
        btreeMap24x32CloneSubtree_l2 ab
        (intWpRet ops ab nodePtr parentPtr sretPtr parentIdx? h es (c0 :: csTail) b0)
        (intWpRet ops ab nodePtr parentPtr sretPtr parentIdx? h es (c0 :: csTail) b0)
        (fun o _ => onExit o) 22
        [.int .w64 nodePtr, .int .w64 (BitVec.ofNat 64 (32 * i)),
         .int .w64 (ab 0 + 192#64), .int .w64 (BitVec.ofNat 64 (360 + 24 * i)),
         .int .w64 (BitVec.ofNat 64 h), .int .w64 newInt,
         .int .w64 (BitVec.ofNat 64 (80 + i)), .int .w64 (BitVec.zeroExtend 64 tag),
         .int .w64 w27', .int .w64 (BitVec.ofNat 64 accSize)] := by
  unfold intLoopStatic
  ipm enter as [[pure hStatP, hA0, hA8, hA16, hA40, hA64, hA96, hA128, hA136, hA144, hA152,
      hA160, hA184, hOut, hSHdr, hSBlk, hSKeysUn, hSValsUn, hSLen, hSPad, hSEdges, hSEdgesUn,
      hNBlk, hNPar, hNPIdx, hNPad],
    hNKMem, hNKHeap, hNVHeap, hScr, hSKeys, hSVals, hSKH, hSVH, hSCh,
    hDKeys, hDKeysUn, hDVals, hDValsUn, hDLen, hDEdges, hDEdgesUn, hDKH, hDVH, hDCh, hPoolVal]
  rcases hStatP with ⟨hab, hHLe32, hnew_nz, hnew_al, hnew_w, hs_nz, hs_al, hs_w, hcap, hSELen, hCsLen⟩
  -- Split `sEdgePtrs[i + 1]` and child `csTail[i]` (`= (c0 :: csTail)[i + 1]`)
  have hiSE : i + 1 < sEdgePtrs.length := by omega
  have hiC : i < csTail.length := by omega
  have hiCs : i + 1 < (c0 :: csTail).length := by simp; omega
  have hSEdgeSplit := ptsTo_edges_split_at (base := nodePtr + 0x278#64) hiSE (by omega)
  have hEdgeAddr : nodePtr + (BitVec.ofNat 64 (80 + i) <<< 3) =
      nodePtr + 0x278#64 + BitVec.ofNat 64 (8 * (i + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega
  ipm have [hSEPre, hSECur, hSESuf] consuming hSEdges by (Entails.of_eq hSEdgeSplit)
  have hSChSplit :
      BTreeChildrenOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
          nodePtr 0 sEdgePtrs (c0 :: csTail) =
        (BTreeChildrenOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
            nodePtr 0 (sEdgePtrs.take (i + 1)) ((c0 :: csTail).take (i + 1)) ∗
         BTreeNodeOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
            (sEdgePtrs[i + 1]'hiSE) nodePtr (some (i + 1)) (csTail[i]'hiC) ∗
         BTreeChildrenOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
            nodePtr (i + 2) (sEdgePtrs.drop (i + 2)) ((c0 :: csTail).drop (i + 2))) := by
    rw [btreeChildrenOwnKV_split_at (block := ops.allocOps.block) (L := btreeLayout24x32)
      (keyHeap := ops.keyHeap) (valHeap := ops.valHeap) nodePtr 0 hSELen (i := i + 1) (by omega)]
    rw [List.drop_eq_getElem_cons hiSE, List.drop_eq_getElem_cons hiCs,
        Nat.zero_add, btreeChildrenOwnKV_cons]
    simp only [List.getElem_cons_succ]
  ipm have [hSChPre, hSChCur, hSChSuf] consuming hSCh by (Entails.of_eq hSChSplit)
  -- Step B22 to recursive `clone_subtree` call for child `csTail[i]`
  v5_ipm_do (prog_steps 6)
  rw [hEdgeAddr]
  rw [btreeCloneOpBudget_append] at hBudChildAndRest
  rcases hBudChildAndRest with ⟨hBudCi, hBudRestFn⟩
  have hCiMem : csTail[i]'hiC ∈ (c0 :: csTail) := List.mem_cons_of_mem c0 (List.getElem_mem hiC)
  have hCiUH : BTreeUniformHeight h (csTail[i]'hiC) := hUH _ hCiMem
  have hCiWf : BTreeLenWf true (csTail[i]'hiC) := btreeLenWf_nonRoot_to_root (hCsNonRoot _ hCiMem)
  have hCiSz : (csTail[i]'hiC).size < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (btree_child_size_le hCsLen hCiMem) hSz
  have hCiDepth : ∀ p ∈ (csTail[i]'hiC).toList, ops.valDepth p.2 ≤ depthBound := fun p hp =>
    hDepth p (btree_toList_mem_of_mem_child hCsLen hCiMem hp)
  v5_ipm_do (prog_call! (hRecChild (sEdgePtrs[i + 1]'hiSE) nodePtr (some (i + 1)) (csTail[i]'hiC)
    (ab 0 + 40#64) bVal hCiUH hCiWf hCiSz hCiDepth hBudCi) => _)
  have hCiPostUnf :
      clone24x32Post ops (sEdgePtrs[i + 1]'hiSE) nodePtr (some (i + 1)) h (csTail[i]'hiC)
          (ab 0 + 40#64) bVal =
        (BTreeNodeOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
            (sEdgePtrs[i + 1]'hiSE) nodePtr (some (i + 1)) (csTail[i]'hiC) ∗
         ∃ₛ (ciNewPtr : BitVec 64) (ciNew : BTreeNode K V) (bAfter : B),
           ⌜ciNewPtr ≠ 0#64 ∧ BTreeSameShape (csTail[i]'hiC) ciNew ∧
             ciNew.toList = (csTail[i]'hiC).toList ∧
             BTreeClone24x32Reach ops.allocOps.allocStep ops.keyCloneStep ops.valCloneStep
               bVal (csTail[i]'hiC) bAfter⌝ ∗
           RustBTreeCloneOutAt (ab 0 + 40#64) ciNewPtr h (csTail[i]'hiC).size ∗
           BTreeNodeOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
             ciNewPtr 0#64 none ciNew ∗
           ops.allocOps.pool bAfter) := rfl
  ipm have [hSChCur', [exists ciNewPtr, exists ciNew, exists bAfter,
      [pure hCiResP, hCiOut, hCiNewOwn, hPoolAfter]]]
    consuming H by (Entails.of_eq hCiPostUnf)
  rcases hCiResP with ⟨hCiNewNz, hCiShape, hCiList, hCiReach⟩
  -- Rejoin source edges & source children
  ipm have hSEdges' consuming [hSEPre, hSECur, hSESuf] by (Entails.of_eq hSEdgeSplit.symm)
  ipm have hSCh' consuming [hSChPre, hSChCur', hSChSuf] by (Entails.of_eq hSChSplit.symm)
  -- Unpack `ab 0 + 40` output, check `ciNewPtr ≠ 0` and `ciH = h`
  ipm have [pure _, hCiOut0, hCiOut8, hCiOut16] consuming hCiOut by
    (Entails.of_eq (show RustBTreeCloneOutAt (ab 0 + 40#64) ciNewPtr h (csTail[i]'hiC).size =
      (⌜ciNewPtr ≠ 0#64⌝ ∗ ptsToU64 (ab 0 + 40#64) .full ciNewPtr ∗
       ptsToU64 (ab 0 + 40#64 + 8#64) .full (BitVec.ofNat 64 h) ∗
       ptsToU64 (ab 0 + 40#64 + 16#64) .full (BitVec.ofNat 64 (csTail[i]'hiC).size)) by
      unfold RustBTreeCloneOutAt; sep_perm))
  v5_ipm_do prog_steps_block
  have hCiNzF : (ciNewPtr == 0#64) = false := by simp [hCiNewNz]
  rw [hCiNzF]; simp only [Bool.false_eq_true, ↓reduceIte]
  v5_ipm_do prog_steps_block
  simp only [beq_self_eq_true, ↓reduceIte]
  -- Check `dstLen = i < 11`
  v5_ipm_do prog_steps_block
  have hNotGe11 : (11#32).ule (BitVec.zeroExtend 32 (BitVec.ofNat 16 i)) = false := by
    simp only [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have h16 : i % 2 ^ 16 = i := Nat.mod_eq_of_lt (by omega)
    have h32 : i % 2 ^ 32 = i := Nat.mod_eq_of_lt (by omega)
    rw [h16, h32]; omega
  rw [hNotGe11]; simp only [Bool.false_eq_true, ↓reduceIte]
  -- Split destination slots and child header for `int_write_b28`
  have hDKeyUnSplit :
      ptsToUninit (newInt + BitVec.ofNat 64 (0x168 + 24 * i)) (24 * (11 - i)) =
        (ptsToUninit (newInt + BitVec.ofNat 64 (0x168 + 24 * i)) 24 ∗
         ptsToUninit (newInt + BitVec.ofNat 64 (0x168 + 24 * (i + 1))) (24 * (11 - (i + 1)))) :=
    stackFrame_split_step_eq (by omega) (by omega) (by omega)
      (by rw [BitVec.add_assoc]; congr 1; rw [← BitVec.ofNat_add]; congr 1)
  ipm have [hDKSlot, hDKeysUn'] consuming hDKeysUn by (Entails.of_eq hDKeyUnSplit)
  have hDValUnSplit :
      ptsToUninit (newInt + BitVec.ofNat 64 (32 * i)) (32 * (11 - i)) =
        (ptsToUninit (newInt + BitVec.ofNat 64 (32 * i)) 32 ∗
         ptsToUninit (newInt + BitVec.ofNat 64 (32 * (i + 1))) (32 * (11 - (i + 1)))) :=
    stackFrame_split_step_eq (by omega) (by omega) (by omega)
      (by rw [BitVec.add_assoc]; congr 1; rw [← BitVec.ofNat_add]; congr 1)
  ipm have [hDVSlot, hDValsUn'] consuming hDValsUn by (Entails.of_eq hDValUnSplit)
  have hDEdgeUnSplit :
      ptsToUninit (newInt + BitVec.ofNat 64 (0x278 + 8 * (i + 1))) (8 * (12 - (i + 1))) =
        (ptsToUninit (newInt + BitVec.ofNat 64 (0x278 + 8 * (i + 1))) 8 ∗
         ptsToUninit (newInt + BitVec.ofNat 64 (0x278 + 8 * (i + 2))) (8 * (12 - (i + 2)))) :=
    stackFrame_split_step_eq (by omega) (by omega) (by omega)
      (by rw [BitVec.add_assoc]; congr 1; rw [← BitVec.ofNat_add]; congr 1)
  ipm have [hDESlot, hDEdgesUn'] consuming hDEdgesUn by (Entails.of_eq hDEdgeUnSplit)
  ipm have [hCiPar, hCiPIdx, hCiBody] consuming hCiNewOwn by
    (Entails.of_eq (btreeNodeOwnKV_open_root_hdr ops.allocOps.block ops.keyHeap ops.valHeap
      ciNewPtr ciNew))
  -- Append key/val heap ownerships, compute next `accSize`, shape, toList, reach, budget
  have hDKHJoin :
      (HeapElemsOwn ops.keyHeap dKeysBs ((es.take i).map Prod.fst) ∗
       ops.keyHeap newKeyBs (es[i]'hi).1) =
        HeapElemsOwn ops.keyHeap (dKeysBs ++ [newKeyBs]) ((es.take (i + 1)).map Prod.fst) := by
    rw [List.take_succ_eq_append_getElem hi, List.map_append, List.map_singleton,
        HeapElemsOwn_append ops.keyHeap dKeysBs [newKeyBs] ((es.take i).map Prod.fst) [(es[i]'hi).1]
          (by simp [hDKLen]; omega)]
    simp
  ipm have hDKH' consuming [hDKH, hNKHeap] by (Entails.of_eq hDKHJoin)
  have hDVHJoin :
      (HeapElemsOwn ops.valHeap dValsBs ((es.take i).map Prod.snd) ∗
       ops.valHeap (tag :: w27'.truncate 8 :: scratch') (es[i]'hi).2) =
        HeapElemsOwn ops.valHeap (dValsBs ++ [tag :: w27'.truncate 8 :: scratch'])
          ((es.take (i + 1)).map Prod.snd) := by
    rw [List.take_succ_eq_append_getElem hi, List.map_append, List.map_singleton,
        HeapElemsOwn_append ops.valHeap dValsBs [tag :: w27'.truncate 8 :: scratch']
          ((es.take i).map Prod.snd) [(es[i]'hi).2] (by simp [hDVLen]; omega)]
    simp
  ipm have hDVH' consuming [hDVH, hNVHeap] by (Entails.of_eq hDVHJoin)
  let acc' := (i + 1) + (((c0 :: csTail).take (i + 2)).map BTreeNode.size).sum
  have hAccNext : BitVec.ofNat 64 (csTail[i]'hiC).size + BitVec.ofNat 64 accSize + 1#64 =
      BitVec.ofNat 64 acc' := by
    have hTakeSum : (((c0 :: csTail).take (i + 2)).map BTreeNode.size).sum =
        (((c0 :: csTail).take (i + 1)).map BTreeNode.size).sum + (csTail[i]'hiC).size := by
      have h := list_take_succ_sum (xs := (c0 :: csTail).map BTreeNode.size) (k := i + 1)
        (by simp; omega)
      simpa [List.map_take] using h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, acc', hAccEq, hTakeSum]
    omega
  have hDShape' : BTreeSameShapeList ((c0 :: csTail).take (i + 2)) (dChildren ++ [ciNew]) := by
    rw [List.take_succ_eq_append_getElem hiCs]
    exact btreeSameShapeList_append_singleton hDShape (by simpa using hCiShape)
  have hDToList' : (dChildren ++ [ciNew]).map BTreeNode.toList =
      ((c0 :: csTail).take (i + 2)).map BTreeNode.toList := by
    rw [List.take_succ_eq_append_getElem hiCs, List.map_append, List.map_append,
        List.map_singleton, List.map_singleton, hDToList]
    simp [hCiList]
  have hReachNext := int_reach_step hCsTailLen hi hReachCur hKeyStep hValStep hCiReach
  have hBudNext := hBudRestFn bAfter hCiReach
  have hNewValLen : (tag :: w27'.truncate 8 :: scratch').length = 32 := by simp [hScrLen']
  have hDKeysJoin :
      (ptsTo (newInt + 0x168#64) .full dKeysBs.flatten ∗
       ptsTo (newInt + BitVec.ofNat 64 (360 + 24 * i)) .full newKeyBs) =
        ptsTo (newInt + 0x168#64) .full (dKeysBs ++ [newKeyBs]).flatten := by
    have hAp := ptsTo_allLen_append (base := newInt + 0x168#64) (stride := 24)
      (xs := dKeysBs) (ys := [newKeyBs])
      hDKAll (by intro bs hmem; simp only [List.mem_singleton] at hmem; subst hmem; exact hNKLen)
      (by simp [hDKLen]; omega)
    rw [hDKLen, BitVec.add_assoc, show 0x168#64 + BitVec.ofNat 64 (24 * i) = BitVec.ofNat 64 (360 + 24 * i) by
      rw [← BitVec.ofNat_add]] at hAp
    simpa using hAp.symm
  have hDValsJoin :
      (ptsTo newInt .full dValsBs.flatten ∗
       ptsTo (newInt + BitVec.ofNat 64 (32 * i)) .full (tag :: w27'.truncate 8 :: scratch')) =
        ptsTo newInt .full (dValsBs ++ [tag :: w27'.truncate 8 :: scratch']).flatten := by
    have hAp := ptsTo_allLen_append (base := newInt) (stride := 32)
      (xs := dValsBs) (ys := [tag :: w27'.truncate 8 :: scratch'])
      hDVAll (by intro bs hmem; simp only [List.mem_singleton] at hmem; subst hmem; exact hNewValLen)
      (by simp [hDVLen]; omega)
    rw [hDVLen] at hAp
    simpa using hAp.symm
  have hDEdgesJoin :
      (ptsTo (newInt + 0x278#64) .full (dEdgePtrs.map AsmCore.leBytes64).flatten ∗
       ptsToU64 (newInt + 0x278#64 + BitVec.ofNat 64 (8 * (i + 1))) .full ciNewPtr) =
        ptsTo (newInt + 0x278#64) .full ((dEdgePtrs ++ [ciNewPtr]).map AsmCore.leBytes64).flatten := by
    have h := ptsTo_edges_append_singleton (base := newInt + 0x278#64) (edges := dEdgePtrs) ciNewPtr
      (by omega)
    simpa [hDELen] using h
  have hDEdgesJoin' :
      (ptsTo (newInt + 0x278#64) .full (dEdgePtrs.map AsmCore.leBytes64).flatten ∗
       ptsToU64 (newInt + BitVec.ofNat 64 (0x278 + 8 * (i + 1))) .full ciNewPtr) =
        ptsTo (newInt + 0x278#64) .full ((dEdgePtrs ++ [ciNewPtr]).map AsmCore.leBytes64).flatten := by
    rw [show newInt + BitVec.ofNat 64 (0x278 + 8 * (i + 1)) =
        newInt + 0x278#64 + BitVec.ofNat 64 (8 * (i + 1)) by
      rw [BitVec.add_assoc]; congr 1; rw [← BitVec.ofNat_add]]
    exact hDEdgesJoin
  have hz64 : BitVec.zeroExtend 64 (BitVec.ofNat 16 i) = BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [hz64]
  ipm have hB28In consuming [hCiOut0, hCiOut8, hCiOut16, hNKMem, hScr, hDKSlot, hDVSlot, hDLen, hDESlot, hCiPar, hCiPIdx, hSLen] by Entails.rfl
  ipm exit
  refine Entails.trans (sepConj_elim_right _ _) ?_
  refine int_write_b28 ops cfg fuel h ab nodePtr parentPtr newInt sretPtr ciNewPtr parentIdx?
    es (c0 :: csTail) b0 i hi hcap newKeyBs hNKLen scratch' hScrLen' tag w27'
    (csTail[i]'hiC).size accSize acc' hAccNext _ ?_ ?_
  · -- Loop continues (`i + 1 < es.length`)
    intro hNext
    refine Entails.trans ?_ (hLoopCont hNext (dKeysBs ++ [newKeyBs])
      (dValsBs ++ [tag :: w27'.truncate 8 :: scratch']) (dEdgePtrs ++ [ciNewPtr])
      (dChildren ++ [ciNew]) scratch' w27' acc' bAfter
      (by simp [hDKLen]) (allLen_append_singleton hDKAll hNKLen)
      (by simp [hDVLen]) (allLen_append_singleton hDVAll hNewValLen)
      (by simp [hDELen]) (by simp [hDCLen]) hDShape' hDToList' hScrLen' rfl hReachNext hBudNext)
    simp only [sepConj_assoc]
    ipm enter as [hA0, hA8, hA16, hA64, hA96, hA128, hA136, hA144, hA152, hA160, hA184, hOut,
      hSHdr, hSBlk, hSKeysUn, hSValsUn, hSPad, hSEdgesUn, hNBlk, hNPar, hNPIdx, hNPad,
      hSKeys, hSVals, hSKH, hSVH, hDKeys, hDVals, hDEdges, hDCh, hPoolAfter, hSEdges', hSCh',
      hDKeysUn', hDValsUn', hDEdgesUn', hCiBody, hDKH', hDVH',
      hA40Un, hA72Un, hScr', hDKSlot', hDVSlot', hDLen', hDESlot', hCiPar', hCiPIdx', hSLen]
    ipm have hDKeys' consuming [hDKeys, hDKSlot'] by (Entails.of_eq hDKeysJoin)
    ipm have hDVals' consuming [hDVals, hDVSlot'] by (Entails.of_eq hDValsJoin)
    ipm have hDEdges' consuming [hDEdges, hDESlot'] by (Entails.of_eq hDEdgesJoin')
    ipm have hCiClosed consuming [hCiPar', hCiPIdx', hCiBody] by
      (Entails.of_eq (btreeNodeOwnKV_close_child_hdr ops.allocOps.block ops.keyHeap ops.valHeap
        ciNewPtr newInt (i + 1) ciNew))
    ipm have hDCh' consuming [hDCh, hCiClosed] by
      (Entails.of_eq (by
        have h := btreeChildrenOwnKV_append_singleton ops.allocOps.block ops.keyHeap ops.valHeap
          newInt (by omega : dEdgePtrs.length = dChildren.length) ciNewPtr ciNew
        simpa [hDELen] using h))
    ipm exit
    refine Entails.trans (sepConj_elim_right _ _) ?_
    unfold intLoopState intLoopStatic
    simp only [sepConj_assoc]
    refine pure_sepConj_intro_left
      ⟨hab, hHLe32, hnew_nz, hnew_al, hnew_w, hs_nz, hs_al, hs_w, hcap, hSELen, hCsLen⟩ ?_
    sep_perm
  · -- Loop finished (`i + 1 = es.length`)
    intro hNotNext
    have hiEnd : i + 1 = es.length := by omega
    have hAccFinal : acc' = (BTreeNode.internal es (c0 :: csTail)).size := by
      dsimp only [acc']
      rw [hiEnd, List.take_of_length_le (by omega), BTreeNode.size_internal es (c0 :: csTail) hCsLen]
    rw [hAccFinal]
    simp only [sepConj_assoc]
    ipm enter as [hA0, hA8, hA16, hA64, hA96, hA128, hA136, hA144, hA152, hA160, hA184, hOut,
      hSHdr, hSBlk, hSKeysUn, hSValsUn, hSPad, hSEdgesUn, hNBlk, hNPar, hNPIdx, hNPad,
      hSKeys, hSVals, hSKH, hSVH, hDKeys, hDVals, hDEdges, hDCh, hPoolAfter, hSEdges', hSCh',
      hDKeysUn', hDValsUn', hDEdgesUn', hCiBody, hDKH', hDVH',
      hA40Un, hA72Un, hScr', hDKSlot', hDVSlot', hDLen', hDESlot', hCiPar', hCiPIdx', hSLen]
    ipm have hDKeys' consuming [hDKeys, hDKSlot'] by (Entails.of_eq hDKeysJoin)
    ipm have hDVals' consuming [hDVals, hDVSlot'] by (Entails.of_eq hDValsJoin)
    ipm have hDEdges' consuming [hDEdges, hDESlot'] by (Entails.of_eq hDEdgesJoin')
    ipm have hCiClosed consuming [hCiPar', hCiPIdx', hCiBody] by
      (Entails.of_eq (btreeNodeOwnKV_close_child_hdr ops.allocOps.block ops.keyHeap ops.valHeap
        ciNewPtr newInt (i + 1) ciNew))
    ipm have hDCh' consuming [hDCh, hCiClosed] by
      (Entails.of_eq (by
        have h := btreeChildrenOwnKV_append_singleton ops.allocOps.block ops.keyHeap ops.valHeap
          newInt (by omega : dEdgePtrs.length = dChildren.length) ciNewPtr ciNew
        simpa [hDELen] using h))
    have hSrcClosed := btreeNodeOwnKV_int_close ops.allocOps.block ops.keyHeap ops.valHeap
      (nodePtr := nodePtr) (parentPtr := parentPtr) (parentIdx? := parentIdx?)
      (es := es) (cs := c0 :: csTail) (valsBs := sValsBs) (keysBs := sKeysBs) (edgePtrs := sEdgePtrs)
      hSELen hCsLen hs_nz hs_al hs_w hcap hSKLen hSKAll hSVLen hSVAll
    ipm have hSrcNodeC consuming [hSHdr, hSBlk, hSKeys, hSKeysUn, hSVals, hSValsUn, hSLen, hSPad,
        hSEdges', hSEdgesUn, hSKH, hSVH, hSCh'] by hSrcClosed
    have hNewClosed :
        (ptsToU64 (newInt + 0x160#64) .full 0#64 ∗
         ptsToUninit (newInt + 0x270#64) 2 ∗
         ops.allocOps.block newInt 728 ∗
         ptsTo (newInt + 0x168#64) .full (dKeysBs ++ [newKeyBs]).flatten ∗
         ptsToUninit (newInt + BitVec.ofNat 64 (0x168 + 24 * (i + 1))) (24 * (11 - (i + 1))) ∗
         ptsTo newInt .full (dValsBs ++ [tag :: w27'.truncate 8 :: scratch']).flatten ∗
         ptsToUninit (newInt + BitVec.ofNat 64 (32 * (i + 1))) (32 * (11 - (i + 1))) ∗
         ptsToU16 (newInt + 0x272#64) .full (BitVec.ofNat 16 (i + 1)) ∗
         ptsToUninit (newInt + 0x274#64) 4 ∗
         ptsTo (newInt + 0x278#64) .full ((dEdgePtrs ++ [ciNewPtr]).map AsmCore.leBytes64).flatten ∗
         ptsToUninit (newInt + BitVec.ofNat 64 (0x278 + 8 * (i + 2))) (8 * (12 - (i + 2))) ∗
         HeapElemsOwn ops.keyHeap (dKeysBs ++ [newKeyBs]) ((es.take (i + 1)).map Prod.fst) ∗
         HeapElemsOwn ops.valHeap (dValsBs ++ [tag :: w27'.truncate 8 :: scratch'])
           ((es.take (i + 1)).map Prod.snd) ∗
         BTreeChildrenOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
           newInt 0 (dEdgePtrs ++ [ciNewPtr]) (dChildren ++ [ciNew])) ⊢
          BTreeNodeOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
            newInt 0#64 none (.internal es (dChildren ++ [ciNew])) := by
      have hc := btreeNodeOwnKV_int_close ops.allocOps.block ops.keyHeap ops.valHeap
        (nodePtr := newInt) (parentPtr := 0#64) (parentIdx? := none)
        (es := es) (cs := dChildren ++ [ciNew])
        (valsBs := dValsBs ++ [tag :: w27'.truncate 8 :: scratch'])
        (keysBs := dKeysBs ++ [newKeyBs]) (edgePtrs := dEdgePtrs ++ [ciNewPtr])
        (by simp [hDELen, hDCLen]) (by simp [hDCLen]; omega)
        hnew_nz hnew_al hnew_w hcap
        (by simp [hDKLen]; omega) (allLen_append_singleton hDKAll hNKLen)
        (by simp [hDVLen]; omega) (allLen_append_singleton hDVAll hNewValLen)
      refine Entails.trans ?_ hc
      simp only [BTreeParentHdrAt, BTreeParentIdxAt, BTreeNodeLayout.parentPtr,
        BTreeNodeLayout.parentIdxPtr, btreeLayout24x32, hiEnd, List.take_of_length_le (Nat.le_refl _)]
      have hEdgeLenEq : (dEdgePtrs ++ [ciNewPtr]).length = es.length + 1 := by simp [hDELen]; omega
      have hi2 : i + 2 = es.length + 1 := by omega
      rw [hEdgeLenEq, hi2]
      sep_perm
    ipm have hNewNodeC consuming [hNPar, hNPIdx, hNBlk, hDKeys', hDKeysUn', hDVals', hDValsUn',
        hDLen', hNPad, hDEdges', hDEdgesUn', hDKH', hDVH', hDCh'] by hNewClosed
    have hReachFinal :
        BTreeClone24x32Reach ops.allocOps.allocStep ops.keyCloneStep ops.valCloneStep
          b0 (.internal es (c0 :: csTail)) bAfter := by
      rw [BTreeClone24x32Reach, btreeClone24x32Ops_internal_cons, btreeCloneOpReach_append]
      refine ⟨bC0, hC0Reach, ⟨b1, hAllocStep, ?_⟩⟩
      rw [hiEnd, List.take_length, List.take_of_length_le (by omega)] at hReachNext
      exact hReachNext
    have hShapeFinal : BTreeSameShapeList (c0 :: csTail) (dChildren ++ [ciNew]) := by
      rw [show i + 2 = (c0 :: csTail).length by simp [hCsTailLen]; omega, List.take_length] at hDShape'
      exact hDShape'
    have hToListFinal : (dChildren ++ [ciNew]).map BTreeNode.toList =
        (c0 :: csTail).map BTreeNode.toList := by
      rw [show i + 2 = (c0 :: csTail).length by simp [hCsTailLen]; omega, List.take_length] at hDToList'
      exact hDToList'
    ipm have hExitFrame consuming [hSrcNodeC, hNewNodeC, hPoolAfter] by Entails.rfl
    ipm exit
    refine Entails.trans (sepConj_elim_right _ _) ?_
    refine Entails.trans (by sep_perm) (int_exit_b29 ops cfg fuel h ab hab nodePtr parentPtr newInt
      sretPtr parentIdx? es (c0 :: csTail) b0 scratch' hScrLen'
      (BTreeNode.internal es (c0 :: csTail)).size
      (BTreeNodeOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
          nodePtr parentPtr parentIdx? (.internal es (c0 :: csTail)) ∗
       BTreeNodeOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
         newInt 0#64 none (.internal es (dChildren ++ [ciNew])) ∗
       ops.allocOps.pool bAfter) ?_)
    refine Entails.trans ?_ (clone24x32Post_int_intro ops hnew_nz (by simp [hDCLen]; omega)
      hShapeFinal hToListFinal hReachFinal)
    sep_perm

/-! ## 4. Shared Tag-5 Copy Tail (B20 → B21 → B22) -/

private theorem int_tag5_b20_tail {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (cfg : Arm64CallCfg) (fuel : Nat) (ab : AllocaId → BitVec 64)
    (nodePtr parentPtr newInt sretPtr : BitVec 64) (parentIdx? : Option Nat)
    (h : Nat) (es : List (K × V)) (cs : List (BTreeNode K V))
    (b0 : B) (i : Nat) (w27 : BitVec 64) (accSize : Nat)
    (scratch : List (BitVec 8)) (hScrLen : scratch.length = 30)
    (q0 : BitVec 128) (x8 : BitVec 64) (F : SepProp)
    (hCont :
      (ptsToUninit (ab 0 + 40#64) 24 ∗
       ptsToUninit (ab 0 + 160#64) 24 ∗
       ptsTo (ab 0 + 98#64) .full (scratch.take 6 ++ AsmCore.leBytes128 q0 ++ AsmCore.leBytes64 x8) ∗
       F) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased clone24x32Prog (clone24x32Ext ops) cfg
          (fun o _ => onExit o) fuel) .erased (clone24x32Ext ops) cfg
          btreeMap24x32CloneSubtree_l2 ab
          (intWpRet ops ab nodePtr parentPtr sretPtr parentIdx? h es cs b0)
          (intWpRet ops ab nodePtr parentPtr sretPtr parentIdx? h es cs b0)
          (fun o _ => onExit o) 22
          [.int .w64 nodePtr, .int .w64 (BitVec.ofNat 64 (32 * i)),
           .int .w64 (ab 0 + 192#64), .int .w64 (BitVec.ofNat 64 (360 + 24 * i)),
           .int .w64 (BitVec.ofNat 64 h), .int .w64 newInt,
           .int .w64 (BitVec.ofNat 64 (80 + i)), .int .w64 (BitVec.zeroExtend 64 5#8),
           .int .w64 w27, .int .w64 (BitVec.ofNat 64 accSize)]) :
    (ptsToU128 (ab 0 + 40#64) .full q0 ∗
     ptsToU64 (ab 0 + 40#64 + 16#64) .full x8 ∗
     ptsToUninit (ab 0 + 160#64) 24 ∗
     ptsTo (ab 0 + 98#64) .full scratch ∗
     F) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased clone24x32Prog (clone24x32Ext ops) cfg
        (fun o _ => onExit o) fuel) .erased (clone24x32Ext ops) cfg
        btreeMap24x32CloneSubtree_l2 ab
        (intWpRet ops ab nodePtr parentPtr sretPtr parentIdx? h es cs b0)
        (intWpRet ops ab nodePtr parentPtr sretPtr parentIdx? h es cs b0)
        (fun o _ => onExit o) 20
        [.int .w64 nodePtr, .int .w64 (BitVec.ofNat 64 (32 * i)),
         .int .w64 (ab 0 + 192#64), .int .w64 (BitVec.ofNat 64 (360 + 24 * i)),
         .int .w64 (BitVec.ofNat 64 h), .int .w64 newInt,
         .int .w64 (BitVec.ofNat 64 (80 + i)), .int .w64 (BitVec.zeroExtend 64 5#8),
         .int .w64 w27, .int .w64 (BitVec.ofNat 64 accSize)] := by
  ipm enter as [hA40Lo, hA40Hi, hA160, hScr, hF]
  ipm have [hA160Lo, hA160Hi] consuming hA160 by
    (Entails.of_eq (ptsToUninit_24_split_v128_u64 (ab 0 + 160#64)))
  v5_ipm_do prog_steps_block
  ipm update [hScrPre6, hScrMid16, hScrPost8] consuming hScr by (scratch30_split_6_24_uninit hScrLen)
  ipm update hA40Un consuming [hA40Lo, hA40Hi] by (ptsTo_24_bupd_uninit (ab 0 + 40#64) q0 x8)
  ipm update hA160Un consuming [H1, H] by (ptsTo_24_bupd_uninit (ab 0 + 160#64) q0 x8)
  v5_ipm_do prog_steps_block
  ipm have hScr' consuming [hScrPre6, H1, H] by
    (Entails.of_eq (scratch30_join_write24 hScrLen q0 x8))
  ipm exit
  exact Entails.trans (sepConj_elim_right _ _) (Entails.trans (by sep_perm) hCont)

/-! ## 5. Factored Value-Clone Dispatchers (Opaque Frame `F : SepProp`) -/

private theorem int_val_le2_b7 {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (cfg : Arm64CallCfg) (fuel h : Nat) (ab : AllocaId → BitVec 64)
    (nodePtr parentPtr newInt sretPtr : BitVec 64) (parentIdx? : Option Nat)
    (es : List (K × V)) (cs : List (BTreeNode K V)) (b0 bMid : B)
    (i : Nat) (hi : i < es.length)
    (srcValBs : List (BitVec 8)) (hSViLen : srcValBs.length = 32)
    (tag : BitVec 8) (hTagDef : srcValBs.getD 0 0#8 = tag)
    (hTagCases : tag = 0#8 ∨ tag = 1#8 ∨ tag = 2#8)
    (scratch : List (BitVec 8)) (hScrLen : scratch.length = 30)
    (w27 : BitVec 64) (accSize : Nat)
    (hCanVal : ops.canCloneVal bMid (es[i]'hi).2) (F : SepProp)
    (hJoin : ∀ (scr' : List (BitVec 8)) (w' : BitVec 64) (bVal : B),
      scr'.length = 30 →
      ops.valCloneStep bMid (es[i]'hi).2 bVal →
      (F ∗
       ptsToUninit (ab 0 + 40#64) 24 ∗
       ptsToUninit (ab 0 + 160#64) 24 ∗
       ptsTo (ab 0 + 98#64) .full scr' ∗
       ptsTo (nodePtr + BitVec.ofNat 64 (32 * i)) .full srcValBs ∗
       ops.valHeap srcValBs (es[i]'hi).2 ∗
       ops.valHeap (tag :: w'.truncate 8 :: scr') (es[i]'hi).2 ∗
       ops.allocOps.pool bVal) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased clone24x32Prog (clone24x32Ext ops) cfg
          (fun o _ => onExit o) fuel) .erased (clone24x32Ext ops) cfg
          btreeMap24x32CloneSubtree_l2 ab
          (intWpRet ops ab nodePtr parentPtr sretPtr parentIdx? h es cs b0)
          (intWpRet ops ab nodePtr parentPtr sretPtr parentIdx? h es cs b0)
          (fun o _ => onExit o) 22
          [.int .w64 nodePtr, .int .w64 (BitVec.ofNat 64 (32 * i)),
           .int .w64 (ab 0 + 192#64), .int .w64 (BitVec.ofNat 64 (360 + 24 * i)),
           .int .w64 (BitVec.ofNat 64 h), .int .w64 newInt,
           .int .w64 (BitVec.ofNat 64 (80 + i)), .int .w64 (BitVec.zeroExtend 64 tag),
           .int .w64 w', .int .w64 (BitVec.ofNat 64 accSize)]) :
    (F ∗
     ptsToUninit (ab 0 + 40#64) 24 ∗
     ptsToUninit (ab 0 + 160#64) 24 ∗
     ptsTo (ab 0 + 98#64) .full scratch ∗
     ptsTo (nodePtr + BitVec.ofNat 64 (32 * i)) .full srcValBs ∗
     ops.valHeap srcValBs (es[i]'hi).2 ∗
     ops.allocOps.pool bMid) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased clone24x32Prog (clone24x32Ext ops) cfg
        (fun o _ => onExit o) fuel) .erased (clone24x32Ext ops) cfg
        btreeMap24x32CloneSubtree_l2 ab
        (intWpRet ops ab nodePtr parentPtr sretPtr parentIdx? h es cs b0)
        (intWpRet ops ab nodePtr parentPtr sretPtr parentIdx? h es cs b0)
        (fun o _ => onExit o) 7
        [.int .w64 nodePtr, .int .w64 (BitVec.ofNat 64 (32 * i)),
         .int .w64 (ab 0 + 192#64), .int .w64 (BitVec.ofNat 64 (360 + 24 * i)),
         .int .w64 (BitVec.ofNat 64 h), .int .w64 newInt,
         .int .w64 (BitVec.ofNat 64 (80 + i)), .int .w64 (BitVec.zeroExtend 64 tag),
         .int .w64 w27, .int .w64 (BitVec.ofNat 64 accSize)] := by
  ipm enter as [hF, hA40, hA160, hScr, hSValI, hSValIH, hPoolMid]
  rcases hTagCases with rfl | rfl | rfl
  · -- tag = 0
    v5_ipm_do prog_steps_block
    simp (config := { decide := true }) only [↓reduceIte]
    ipm have [pure hValCl0, hSValIH, hValWand0] consuming hSValIH by
      (ops.taggedVal.tag0_clone srcValBs (es[i]'hi).2 hSViLen hTagDef)
    have hValStep : ops.valCloneStep bMid (es[i]'hi).2 bMid := hValCl0 bMid hCanVal
    ipm have hNewValH from hyp hValWand0 with
      [val (0#8 :: w27.truncate 8 :: scratch), proof ⟨by simp [hScrLen], rfl⟩]
    ipm exit
    exact Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (by sep_perm) (hJoin scratch w27 bMid hScrLen hValStep))
  · -- tag = 1
    v5_ipm_do prog_steps_block
    simp (config := { decide := true }) only [↓reduceIte]
    v5_ipm_do prog_steps_block
    simp (config := { decide := true }) only [↓reduceIte]
    ipm have [hSV0, hSV1, hSVDrop2] consuming hSValI by (Entails.of_eq (ptsTo_32_split_tag1 hSViLen))
    v5_ipm_do prog_steps_block
    ipm have hSValI consuming [hSV0, hSV1, hSVDrop2] by
      (Entails.of_eq (ptsTo_32_split_tag1 hSViLen).symm)
    ipm have [pure hValCl1, hSValIH, hValWand1] consuming hSValIH by
      (ops.taggedVal.tag1_clone srcValBs (es[i]'hi).2 hSViLen hTagDef)
    have hValStep : ops.valCloneStep bMid (es[i]'hi).2 bMid := hValCl1 bMid hCanVal
    ipm have hNewValH from hyp hValWand1 with
      [val (1#8 :: (BitVec.zeroExtend 64 (srcValBs.getD 1 0#8)).truncate 8 :: scratch),
       proof ⟨by simp [hScrLen], rfl, by simp⟩]
    ipm exit
    exact Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (by sep_perm)
        (hJoin scratch (BitVec.zeroExtend 64 (srcValBs.getD 1 0#8)) bMid hScrLen hValStep))
  · -- tag = 2
    v5_ipm_do prog_steps_block
    simp (config := { decide := true }) only [↓reduceIte]
    v5_ipm_do prog_steps_block
    simp (config := { decide := true }) only [↓reduceIte]
    ipm have [hSVPre8, hSVQ0, hSVPost24] consuming hSValI by
      (Entails.of_eq (ptsTo_32_split_tag2 hSViLen))
    v5_ipm_do prog_steps_block
    ipm update [hScrPre6, hScrMid16, hScrPost8] consuming hScr by (scratch30_split_6_16_8 hScrLen)
    v5_ipm_do prog_steps_block
    ipm have hSValI consuming [hSVPre8, hSVQ0, hSVPost24] by
      (Entails.of_eq (ptsTo_32_split_tag2 hSViLen).symm)
    ipm have hScr' consuming [hScrPre6, H, hScrPost8] by
      (Entails.of_eq (scratch30_join_write16 hScrLen (AsmCore.word128OfBytesLE srcValBs 8)))
    let scr2 := scratch.take 6 ++ AsmCore.leBytes128 (AsmCore.word128OfBytesLE srcValBs 8) ++
      scratch.drop 22
    have hScr2Len : scr2.length = 30 := by simp [scr2, hScrLen]
    have hEx2 : (2#8 :: w27.truncate 8 :: scr2).extract 8 24 = srcValBs.extract 8 24 := by
      rw [extract_tag_b1_buf_8_24, extract_buf_update16_6_22 hScrLen,
          AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.extract_eq_take_drop]
    ipm have [pure hValCl2, hSValIH, hValWand2] consuming hSValIH by
      (ops.taggedVal.tag2_clone srcValBs (es[i]'hi).2 hSViLen hTagDef)
    have hValStep : ops.valCloneStep bMid (es[i]'hi).2 bMid := hValCl2 bMid hCanVal
    ipm have hNewValH from hyp hValWand2 with
      [val (2#8 :: w27.truncate 8 :: scr2), proof ⟨by simp [hScr2Len], rfl, hEx2⟩]
    ipm exit
    exact Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (by sep_perm) (hJoin scr2 w27 bMid hScr2Len hValStep))

private theorem int_val_tag5_b16 {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (cfg : Arm64CallCfg) (fuel depthBound h : Nat)
    (hRecSub : ∀ (subD subH : Nat) (subPtr subPar : BitVec 64) (subIdx? : Option Nat)
      (subNode : BTreeNode K V) (subSret : BitVec 64) (subB : B),
      subD < depthBound →
      Clone24x32CallOk ops cfg fuel subD subH subPtr subPar subIdx? subNode subSret subB)
    (ab : AllocaId → BitVec 64)
    (nodePtr parentPtr newInt sretPtr : BitVec 64) (parentIdx? : Option Nat)
    (es : List (K × V)) (cs : List (BTreeNode K V)) (b0 bMid : B)
    (i : Nat) (hi : i < es.length)
    (hCurDepth : ops.valDepth (es[i]'hi).2 ≤ depthBound)
    (srcValBs : List (BitVec 8)) (hSViLen : srcValBs.length = 32)
    (hTagDef : srcValBs.getD 0 0#8 = 5#8)
    (scratch : List (BitVec 8)) (hScrLen : scratch.length = 30)
    (w27 : BitVec 64) (accSize : Nat)
    (hCanVal : ops.canCloneVal bMid (es[i]'hi).2) (F : SepProp)
    (hJoin : ∀ (scr' : List (BitVec 8)) (w' : BitVec 64) (bVal : B),
      scr'.length = 30 →
      ops.valCloneStep bMid (es[i]'hi).2 bVal →
      (F ∗
       ptsToUninit (ab 0 + 40#64) 24 ∗
       ptsToUninit (ab 0 + 160#64) 24 ∗
       ptsTo (ab 0 + 98#64) .full scr' ∗
       ptsTo (nodePtr + BitVec.ofNat 64 (32 * i)) .full srcValBs ∗
       ops.valHeap srcValBs (es[i]'hi).2 ∗
       ops.valHeap (5#8 :: w'.truncate 8 :: scr') (es[i]'hi).2 ∗
       ops.allocOps.pool bVal) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased clone24x32Prog (clone24x32Ext ops) cfg
          (fun o _ => onExit o) fuel) .erased (clone24x32Ext ops) cfg
          btreeMap24x32CloneSubtree_l2 ab
          (intWpRet ops ab nodePtr parentPtr sretPtr parentIdx? h es cs b0)
          (intWpRet ops ab nodePtr parentPtr sretPtr parentIdx? h es cs b0)
          (fun o _ => onExit o) 22
          [.int .w64 nodePtr, .int .w64 (BitVec.ofNat 64 (32 * i)),
           .int .w64 (ab 0 + 192#64), .int .w64 (BitVec.ofNat 64 (360 + 24 * i)),
           .int .w64 (BitVec.ofNat 64 h), .int .w64 newInt,
           .int .w64 (BitVec.ofNat 64 (80 + i)), .int .w64 (BitVec.zeroExtend 64 5#8),
           .int .w64 w', .int .w64 (BitVec.ofNat 64 accSize)]) :
    (F ∗
     ptsToUninit (ab 0 + 40#64) 24 ∗
     ptsToUninit (ab 0 + 160#64) 24 ∗
     ptsTo (ab 0 + 98#64) .full scratch ∗
     ptsTo (nodePtr + BitVec.ofNat 64 (32 * i)) .full srcValBs ∗
     ops.valHeap srcValBs (es[i]'hi).2 ∗
     ops.allocOps.pool bMid) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased clone24x32Prog (clone24x32Ext ops) cfg
        (fun o _ => onExit o) fuel) .erased (clone24x32Ext ops) cfg
        btreeMap24x32CloneSubtree_l2 ab
        (intWpRet ops ab nodePtr parentPtr sretPtr parentIdx? h es cs b0)
        (intWpRet ops ab nodePtr parentPtr sretPtr parentIdx? h es cs b0)
        (fun o _ => onExit o) 16
        [.int .w64 (nodePtr + BitVec.ofNat 64 (32 * i)), .int .w64 nodePtr,
         .int .w64 (BitVec.ofNat 64 (32 * i)), .int .w64 (ab 0 + 192#64),
         .int .w64 (BitVec.ofNat 64 (360 + 24 * i)), .int .w64 (BitVec.ofNat 64 h),
         .int .w64 newInt, .int .w64 (BitVec.ofNat 64 (80 + i)),
         .int .w64 (BitVec.zeroExtend 64 5#8), .int .w64 w27,
         .int .w64 (BitVec.ofNat 64 accSize)] := by
  ipm enter as [hF, hA40, hA160, hScr, hSValI, hSValIH, hPoolMid]
  ipm have [hSVPre8, hSV8, hSV16, hSV24] consuming hSValI by
    (Entails.of_eq (ptsTo_32_split_tag5 hSViLen))
  v5_ipm_do prog_steps_block
  by_cases hSubLen : AsmCore.word64OfBytesLE srcValBs 24 = 0#64
  · -- tag = 5, empty nested map
    simp only [hSubLen, beq_self_eq_true, ↓reduceIte]
    ipm have [hA40_0, hA40_8, hA40_16] consuming hA40 by
      (Entails.of_eq (ptsToUninit_24_split_8_8_8 (ab 0 + 40#64)))
    v5_ipm_do prog_steps_block
    have hRej5e :
        (ptsTo (nodePtr + BitVec.ofNat 64 (32 * i)) .full (srcValBs.take 8) ∗
         ptsToU64 (nodePtr + BitVec.ofNat 64 (32 * i) + 8#64) .full (AsmCore.word64OfBytesLE srcValBs 8) ∗
         ptsToU64 (nodePtr + BitVec.ofNat 64 (32 * i) + 16#64) .full (AsmCore.word64OfBytesLE srcValBs 16) ∗
         ptsToU64 (nodePtr + BitVec.ofNat 64 (32 * i) + 24#64) .full 0#64) =
          ptsTo (nodePtr + BitVec.ofNat 64 (32 * i)) .full srcValBs := by
      rw [← hSubLen]; exact (ptsTo_32_split_tag5 hSViLen).symm
    ipm have hSValI consuming [hSVPre8, hSV8, hSV16, hSV24] by (Entails.of_eq hRej5e)
    ipm have [pure hValCl5, hSValIH, hValWand5] consuming hSValIH by
      (ops.taggedVal.tag5_empty_clone srcValBs (es[i]'hi).2 hSViLen hTagDef hSubLen)
    have hValStep : ops.valCloneStep bMid (es[i]'hi).2 bMid := hValCl5 bMid hCanVal
    ipm exit
    prog_steps 2
    refine Entails.trans (sepConj_elim_right _ _) ?_
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 40#64 + 8#64) 8 ∗ _) ?_
    refine (instElimUninitWpOpsLoad (progArchN arm64V4Arch .erased clone24x32Prog
      (clone24x32Ext ops) cfg (fun o _ => onExit o) fuel) (clone24x32Ext ops) cfg ab
      (fun o _ => onExit o) .w128 _ _ _ _).elim_uninit (ab 0 + 40#64 + 8#64) 8 _ fun mid hMidLen => ?_
    change (ptsTo (ab 0 + 40#64 + 8#64) .full mid ∗ _) ⊢ _
    let q0 := AsmCore.word128OfBytesLE (AsmCore.leBytes64 0#64 ++ mid) 0
    let scr5e := scratch.take 6 ++ AsmCore.leBytes128 q0 ++ AsmCore.leBytes64 0#64
    have hScr5eLen : scr5e.length = 30 := by simp [scr5e, hScrLen]
    have hW8 : AsmCore.word64OfBytesLE (5#8 :: w27.truncate 8 :: scr5e) 8 = 0#64 := by
      rw [word64OfBytesLE_tag_b1_buf_8, word64OfBytesLE_buf_update24_6 hScrLen]
      exact word64OfBytesLE_zero_mid_0 hMidLen
    have hW24 : AsmCore.word64OfBytesLE (5#8 :: w27.truncate 8 :: scr5e) 24 = 0#64 := by
      rw [word64OfBytesLE_tag_b1_buf_24, word64OfBytesLE_buf_update24_22 hScrLen]
    have hJoinQ0 : (ptsTo (ab 0 + 40#64) .full (AsmCore.leBytes64 0#64) ∗
        ptsTo (ab 0 + 40#64 + 8#64) .full mid) = ptsToU128 (ab 0 + 40#64) .full q0 :=
      ptsToU64_zero_join_u128 (ab 0 + 40#64) hMidLen
    have hApplyW :
        (∀ₛ bs', ⌜bs'.length = 32 ∧ bs'.getD 0 0#8 = 5#8 ∧
          AsmCore.word64OfBytesLE bs' 8 = 0#64 ∧ AsmCore.word64OfBytesLE bs' 24 = 0#64⌝ -∗
          ops.valHeap bs' (es[i]'hi).2) ⊢
          ops.valHeap (5#8 :: w27.truncate 8 :: scr5e) (es[i]'hi).2 := by
      ipm enter as hW
      ipm have hV from hyp hW with [val (5#8 :: w27.truncate 8 :: scr5e),
        proof ⟨by simp [hScr5eLen], rfl, hW8, hW24⟩]
      ipm exit
      exact Entails.trans (sepConj_elim_right _ _) Entails.rfl
    refine Entails.trans (by rw [← hJoinQ0]; unfold ptsToU64; sep_perm :
      _ ⊢ ptsToU128 (ab 0 + 40#64) .full q0 ∗
          ptsToU64 (ab 0 + 40#64 + 16#64) .full 0#64 ∗
          ptsToUninit (ab 0 + 160#64) 24 ∗
          ptsTo (ab 0 + 98#64) .full scratch ∗
          (∀ₛ bs', ⌜bs'.length = 32 ∧ bs'.getD 0 0#8 = 5#8 ∧
            AsmCore.word64OfBytesLE bs' 8 = 0#64 ∧ AsmCore.word64OfBytesLE bs' 24 = 0#64⌝ -∗
            ops.valHeap bs' (es[i]'hi).2) ∗ _) ?_
    ipm enter as [hA40Lo, hA40Hi, hA160, hScr, hValWand5, hRest]
    ipm have hNewValH consuming hValWand5 by hApplyW
    ipm have [hA160Lo, hA160Hi] consuming hA160 by
      (Entails.of_eq (ptsToUninit_24_split_v128_u64 (ab 0 + 160#64)))
    v5_ipm_do prog_steps_block
    ipm update [hScrPre6, hScrMid16, hScrPost8] consuming hScr by
      (scratch30_split_6_24_uninit hScrLen)
    ipm update hA40Un consuming [hA40Lo, hA40Hi] by
      (ptsTo_24_bupd_uninit (ab 0 + 40#64) q0 0#64)
    ipm update hA160Un consuming [H1, H] by
      (ptsTo_24_bupd_uninit (ab 0 + 160#64) q0 0#64)
    v5_ipm_do prog_steps_block
    ipm have hScr' consuming [hScrPre6, H1, H] by
      (Entails.of_eq (scratch30_join_write24 hScrLen q0 0#64))
    ipm exit
    exact Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (by sep_perm) (hJoin scr5e w27 bMid hScr5eLen hValStep))
  · -- tag = 5, non-empty nested map
    have hSubLenNe : (AsmCore.word64OfBytesLE srcValBs 24 == 0#64) = false := by simp [hSubLen]
    rw [hSubLenNe]; simp only [Bool.false_eq_true, ↓reduceIte]
    ipm have [exists subNode, [pure hSubP, hSubOwn, hSubRestore, hSubCloneW]] consuming hSValIH by
      (ops.taggedVal.tag5_nonempty_open srcValBs (es[i]'hi).2 hSViLen hTagDef hSubLen)
    rcases hSubP with ⟨hSubRootNz, hSubUH, hSubLenWf, hSubSzEq, hSubSzLt, hSubDepth,
      hSubBudFn, hSubReachFn⟩
    have hSubSzPos : 0 < subNode.size := by
      have hne : subNode.size ≠ 0 := by
        intro h0
        exact hSubLen (BitVec.eq_of_toNat_eq (by rw [← hSubSzEq, h0]; rfl))
      omega
    have hSubDPos : 0 < depthBound := by
      cases hSubNode : subNode with
      | leaf subEs =>
          rw [hSubNode, BTreeNode.size_leaf] at hSubSzPos
          rcases List.exists_mem_of_length_pos hSubSzPos with ⟨p, hp⟩
          have hlt := hSubDepth p (by rw [hSubNode, BTreeNode.toList_leaf]; exact hp)
          omega
      | internal subEs subCs =>
          rw [hSubNode, btreeLenWf_internal_iff] at hSubLenWf
          have hPosEs : 0 < subEs.length := by
            have := hSubLenWf.1
            simp only [↓reduceIte] at this
            omega
          rcases List.exists_mem_of_length_pos hPosEs with ⟨p, hp⟩
          have hlt := hSubDepth p (by
            rw [hSubNode]
            exact btree_toList_mem_of_mem_entries hSubLenWf.2.2.1 hp)
          omega
    have hSubDepthBound : ∀ p ∈ subNode.toList, ops.valDepth p.2 ≤ depthBound - 1 := by
      intro p hp; have hlt := hSubDepth p hp; omega
    have hSubBud := hSubBudFn bMid hCanVal
    v5_ipm_do prog_steps_block
    have hSubRootNzF : (AsmCore.word64OfBytesLE srcValBs 8 == 0#64) = false := by
      simp [hSubRootNz]
    rw [hSubRootNzF]; simp only [Bool.false_eq_true, ↓reduceIte]
    v5_ipm_do prog_steps_block
    have hSubHEq : BitVec.ofNat 64 (AsmCore.word64OfBytesLE srcValBs 16).toNat =
        AsmCore.word64OfBytesLE srcValBs 16 := by simp
    rw [← hSubHEq]
    v5_ipm_do (prog_call! (hRecSub (depthBound - 1) (AsmCore.word64OfBytesLE srcValBs 16).toNat
      (AsmCore.word64OfBytesLE srcValBs 8) 0#64 none subNode (ab 0 + 40#64) bMid (by omega)
      hSubUH hSubLenWf hSubSzLt hSubDepthBound hSubBud) => _)
    have hPostUnf :
        clone24x32Post ops (AsmCore.word64OfBytesLE srcValBs 8) 0#64 none
            (AsmCore.word64OfBytesLE srcValBs 16).toNat subNode (ab 0 + 40#64) bMid =
          (BTreeNodeOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
              (AsmCore.word64OfBytesLE srcValBs 8) 0#64 none subNode ∗
           ∃ₛ (newSubRoot : BitVec 64) (newSubNode : BTreeNode K V) (bVal : B),
             ⌜newSubRoot ≠ 0#64 ∧ BTreeSameShape subNode newSubNode ∧
               newSubNode.toList = subNode.toList ∧
               BTreeClone24x32Reach ops.allocOps.allocStep ops.keyCloneStep ops.valCloneStep
                 bMid subNode bVal⌝ ∗
             RustBTreeCloneOutAt (ab 0 + 40#64) newSubRoot
               (AsmCore.word64OfBytesLE srcValBs 16).toNat subNode.size ∗
             BTreeNodeOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
               newSubRoot 0#64 none newSubNode ∗
             ops.allocOps.pool bVal) := rfl
    ipm have [hSubOwn', [exists newSubRoot, exists newSubNode, exists bVal,
        [pure hSubResP, hSubOut, hNewSubOwn, hPoolVal]]]
      consuming H by (Entails.of_eq hPostUnf)
    rcases hSubResP with ⟨hNewSubNz, hSubShape, hSubList, hSubReach⟩
    have hValStep : ops.valCloneStep bMid (es[i]'hi).2 bVal :=
      hSubReachFn bMid bVal hCanVal hSubReach
    ipm have hSValIH from hyp hSubRestore with [hyp hSubOwn']
    have hRej5n :
        (ptsTo (nodePtr + BitVec.ofNat 64 (32 * i)) .full (srcValBs.take 8) ∗
         ptsToU64 (nodePtr + BitVec.ofNat 64 (32 * i) + 8#64) .full (AsmCore.word64OfBytesLE srcValBs 8) ∗
         ptsToU64 (nodePtr + BitVec.ofNat 64 (32 * i) + 16#64) .full
           (BitVec.ofNat 64 (AsmCore.word64OfBytesLE srcValBs 16).toNat) ∗
         ptsToU64 (nodePtr + BitVec.ofNat 64 (32 * i) + 24#64) .full (AsmCore.word64OfBytesLE srcValBs 24)) =
          ptsTo (nodePtr + BitVec.ofNat 64 (32 * i)) .full srcValBs := by
      rw [hSubHEq]; exact (ptsTo_32_split_tag5 hSViLen).symm
    ipm have hSValI consuming [hSVPre8, hSV8, hSV16, hSV24] by (Entails.of_eq hRej5n)
    ipm have [pure _, hOutQ0, hOutX8] consuming hSubOut by
      (Entails.of_eq (rustBTreeCloneOutAt_split_q0_x8 (ab 0 + 40#64) newSubRoot
        (AsmCore.word64OfBytesLE srcValBs 16).toNat subNode.size))
    let q0 := AsmCore.word128OfBytesLE
      (AsmCore.leBytes64 newSubRoot ++ AsmCore.leBytes64 (BitVec.ofNat 64 (AsmCore.word64OfBytesLE srcValBs 16).toNat)) 0
    let x8 := BitVec.ofNat 64 subNode.size
    let scr5n := scratch.take 6 ++ AsmCore.leBytes128 q0 ++ AsmCore.leBytes64 x8
    have hScr5nLen : scr5n.length = 30 := by simp [scr5n, hScrLen]
    have hSubSzBv : x8 = AsmCore.word64OfBytesLE srcValBs 24 := by
      dsimp only [x8]; rw [hSubSzEq]; simp
    have hEx5n : (5#8 :: w27.truncate 8 :: scr5n).extract 8 32 =
        AsmCore.leBytes64 newSubRoot ++
          AsmCore.leBytes64 (BitVec.ofNat 64 (AsmCore.word64OfBytesLE srcValBs 16).toNat) ++
          AsmCore.leBytes64 (AsmCore.word64OfBytesLE srcValBs 24) := by
      rw [extract_tag_b1_buf_8_32, extract_buf_update24_6_30 hScrLen, hSubSzBv]
      dsimp only [q0]
      rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero,
          List.take_of_length_le (by simp)]
    ipm have hNewValH from hyp hSubCloneW with
      [val newSubRoot, val newSubNode, val (5#8 :: w27.truncate 8 :: scr5n),
       proof ⟨hNewSubNz, hSubShape, hSubList, by simp [hScr5nLen], rfl, hEx5n⟩,
       hyp hNewSubOwn]
    v5_ipm_do (prog_steps 1)
    ipm have hTail4 consuming [hOutQ0, hOutX8, hA160, hScr] by Entails.rfl
    ipm exit
    refine Entails.trans (sepConj_elim_right _ _) ?_
    rw [sepConj_comm]
    simp only [sepConj_assoc]
    exact int_tag5_b20_tail ops cfg fuel ab nodePtr parentPtr newInt sretPtr parentIdx?
      h es cs b0 i w27 accSize scratch hScrLen q0 x8 _
      (Entails.trans (by sep_perm) (hJoin scr5n w27 bVal hScr5nLen hValStep))

private theorem int_val_gt2_b10 {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (cfg : Arm64CallCfg) (fuel depthBound h : Nat)
    (hRecSub : ∀ (subD subH : Nat) (subPtr subPar : BitVec 64) (subIdx? : Option Nat)
      (subNode : BTreeNode K V) (subSret : BitVec 64) (subB : B),
      subD < depthBound →
      Clone24x32CallOk ops cfg fuel subD subH subPtr subPar subIdx? subNode subSret subB)
    (ab : AllocaId → BitVec 64)
    (nodePtr parentPtr newInt sretPtr : BitVec 64) (parentIdx? : Option Nat)
    (es : List (K × V)) (cs : List (BTreeNode K V)) (b0 bMid : B)
    (i : Nat) (hi : i < es.length)
    (hCurDepth : ops.valDepth (es[i]'hi).2 ≤ depthBound)
    (srcValBs : List (BitVec 8)) (hSViLen : srcValBs.length = 32)
    (tag : BitVec 8) (hTagDef : srcValBs.getD 0 0#8 = tag)
    (hTagCases : tag = 3#8 ∨ tag = 4#8 ∨ tag = 5#8)
    (scratch : List (BitVec 8)) (hScrLen : scratch.length = 30)
    (w27 : BitVec 64) (accSize : Nat)
    (hCanVal : ops.canCloneVal bMid (es[i]'hi).2) (F : SepProp)
    (hJoin : ∀ (scr' : List (BitVec 8)) (w' : BitVec 64) (bVal : B),
      scr'.length = 30 →
      ops.valCloneStep bMid (es[i]'hi).2 bVal →
      (F ∗
       ptsToUninit (ab 0 + 40#64) 24 ∗
       ptsToUninit (ab 0 + 160#64) 24 ∗
       ptsTo (ab 0 + 98#64) .full scr' ∗
       ptsTo (nodePtr + BitVec.ofNat 64 (32 * i)) .full srcValBs ∗
       ops.valHeap srcValBs (es[i]'hi).2 ∗
       ops.valHeap (tag :: w'.truncate 8 :: scr') (es[i]'hi).2 ∗
       ops.allocOps.pool bVal) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased clone24x32Prog (clone24x32Ext ops) cfg
          (fun o _ => onExit o) fuel) .erased (clone24x32Ext ops) cfg
          btreeMap24x32CloneSubtree_l2 ab
          (intWpRet ops ab nodePtr parentPtr sretPtr parentIdx? h es cs b0)
          (intWpRet ops ab nodePtr parentPtr sretPtr parentIdx? h es cs b0)
          (fun o _ => onExit o) 22
          [.int .w64 nodePtr, .int .w64 (BitVec.ofNat 64 (32 * i)),
           .int .w64 (ab 0 + 192#64), .int .w64 (BitVec.ofNat 64 (360 + 24 * i)),
           .int .w64 (BitVec.ofNat 64 h), .int .w64 newInt,
           .int .w64 (BitVec.ofNat 64 (80 + i)), .int .w64 (BitVec.zeroExtend 64 tag),
           .int .w64 w', .int .w64 (BitVec.ofNat 64 accSize)]) :
    (F ∗
     ptsToUninit (ab 0 + 40#64) 24 ∗
     ptsToUninit (ab 0 + 160#64) 24 ∗
     ptsTo (ab 0 + 98#64) .full scratch ∗
     ptsTo (nodePtr + BitVec.ofNat 64 (32 * i)) .full srcValBs ∗
     ops.valHeap srcValBs (es[i]'hi).2 ∗
     ops.allocOps.pool bMid) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased clone24x32Prog (clone24x32Ext ops) cfg
        (fun o _ => onExit o) fuel) .erased (clone24x32Ext ops) cfg
        btreeMap24x32CloneSubtree_l2 ab
        (intWpRet ops ab nodePtr parentPtr sretPtr parentIdx? h es cs b0)
        (intWpRet ops ab nodePtr parentPtr sretPtr parentIdx? h es cs b0)
        (fun o _ => onExit o) 10
        [.int .w64 nodePtr, .int .w64 (BitVec.ofNat 64 (32 * i)),
         .int .w64 (ab 0 + 192#64), .int .w64 (BitVec.ofNat 64 (360 + 24 * i)),
         .int .w64 (BitVec.ofNat 64 h), .int .w64 newInt,
         .int .w64 (BitVec.ofNat 64 (80 + i)), .int .w64 (BitVec.zeroExtend 64 tag),
         .int .w64 w27, .int .w64 (BitVec.ofNat 64 accSize)] := by
  ipm enter as [hF, hA40, hA160, hScr, hSValI, hSValIH, hPoolMid]
  rcases hTagCases with rfl | rfl | rfl
  · -- tag = 3
    v5_ipm_do prog_steps_block
    simp (config := { decide := true }) only [↓reduceIte]
    ipm have [hSVPre8, hSVPay24] consuming hSValI by (Entails.of_eq (ptsTo_32_split_tag3 hSViLen))
    v5_ipm_do prog_steps_block
    v5_ipm_do (prog_ext_call! (clone24x32Ext_strValClone ops
      (nodePtr + BitVec.ofNat 64 (32 * i)) (ab 0 + 40#64) srcValBs (es[i]'hi).2 bMid
      hSViLen hTagDef hCanVal) => _)
    ipm have [exists dst24, exists bVal, [pure hS3P, hA40Full, hValWand3, hPoolVal]]
      consuming H21 by Entails.rfl
    rcases hS3P with ⟨hDst24Len, hValStep⟩
    ipm have hSValI consuming [hSVPre8, hSVPay24] by
      (Entails.of_eq (ptsTo_32_split_tag3 hSViLen).symm)
    ipm have [hA40Lo, hA40Hi] consuming hA40Full by
      (Entails.of_eq (ptsTo_24_split_v128_u64 hDst24Len))
    v5_ipm_do prog_steps_block
    ipm update [hScrPre6, hScrMid16, hScrPost8] consuming hScr by
      (scratch30_split_6_24_uninit hScrLen)
    ipm update hA40Un consuming [hA40Lo, hA40Hi] by
      (ptsTo_24_bupd_uninit (ab 0 + 40#64) (AsmCore.word128OfBytesLE dst24 0)
        (AsmCore.word64OfBytesLE dst24 16))
    v5_ipm_do prog_steps_block
    ipm have hScr' consuming [hScrPre6, H1, H] by
      (Entails.of_eq (scratch30_join_write24 hScrLen
        (AsmCore.word128OfBytesLE dst24 0) (AsmCore.word64OfBytesLE dst24 16)))
    let scr3 := scratch.take 6 ++ AsmCore.leBytes128 (AsmCore.word128OfBytesLE dst24 0) ++
      AsmCore.leBytes64 (AsmCore.word64OfBytesLE dst24 16)
    have hScr3Len : scr3.length = 30 := by simp [scr3, hScrLen]
    have hEx3 : (3#8 :: w27.truncate 8 :: scr3).extract 8 32 = dst24 := by
      rw [extract_tag_b1_buf_8_32, extract_buf_update24_6_30 hScrLen,
          AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
          AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
          List.drop_zero, List.take_of_length_le (l := dst24.drop 16) (by simp [hDst24Len]),
          List.take_append_drop]
    ipm have hNewValH from hyp hValWand3 with
      [val (3#8 :: w27.truncate 8 :: scr3), proof ⟨by simp [hScr3Len], rfl, hEx3⟩]
    ipm exit
    exact Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (by sep_perm) (hJoin scr3 w27 bVal hScr3Len hValStep))
  · -- tag = 4
    v5_ipm_do prog_steps_block
    simp (config := { decide := true }) only [↓reduceIte]
    v5_ipm_do prog_steps_block
    simp (config := { decide := true }) only [↓reduceIte]
    ipm have [hSVPre16, hSV16, hSV24] consuming hSValI by
      (Entails.of_eq (ptsTo_32_split_tag4 hSViLen))
    v5_ipm_do prog_steps_block
    v5_ipm_do (prog_ext_call! (clone24x32Ext_vecValClone ops (ab 0 + 40#64) srcValBs
      (es[i]'hi).2 bMid hSViLen hTagDef hCanVal) => _)
    ipm have [exists dst24, exists bVal, [pure hS4P, hA40Full, hValWand4, hPoolVal]]
      consuming H2 by Entails.rfl
    rcases hS4P with ⟨hDst24Len, hValStep⟩
    ipm have hSValI consuming [hSVPre16, hSV16, hSV24] by
      (Entails.of_eq (ptsTo_32_split_tag4 hSViLen).symm)
    ipm have [hA40Lo, hA40Hi] consuming hA40Full by
      (Entails.of_eq (ptsTo_24_split_v128_u64 hDst24Len))
    v5_ipm_do prog_steps_block
    ipm update [hScrPre6, hScrMid16, hScrPost8] consuming hScr by
      (scratch30_split_6_24_uninit hScrLen)
    ipm update hA40Un consuming [hA40Lo, hA40Hi] by
      (ptsTo_24_bupd_uninit (ab 0 + 40#64) (AsmCore.word128OfBytesLE dst24 0)
        (AsmCore.word64OfBytesLE dst24 16))
    v5_ipm_do prog_steps_block
    ipm have hScr' consuming [hScrPre6, H1, H] by
      (Entails.of_eq (scratch30_join_write24 hScrLen
        (AsmCore.word128OfBytesLE dst24 0) (AsmCore.word64OfBytesLE dst24 16)))
    let scr4 := scratch.take 6 ++ AsmCore.leBytes128 (AsmCore.word128OfBytesLE dst24 0) ++
      AsmCore.leBytes64 (AsmCore.word64OfBytesLE dst24 16)
    have hScr4Len : scr4.length = 30 := by simp [scr4, hScrLen]
    have hEx4 : (4#8 :: w27.truncate 8 :: scr4).extract 8 32 = dst24 := by
      rw [extract_tag_b1_buf_8_32, extract_buf_update24_6_30 hScrLen,
          AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
          AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
          List.drop_zero, List.take_of_length_le (l := dst24.drop 16) (by simp [hDst24Len]),
          List.take_append_drop]
    ipm have hNewValH from hyp hValWand4 with
      [val (4#8 :: w27.truncate 8 :: scr4), proof ⟨by simp [hScr4Len], rfl, hEx4⟩]
    ipm exit
    exact Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (by sep_perm) (hJoin scr4 w27 bVal hScr4Len hValStep))
  · -- tag = 5
    v5_ipm_do prog_steps_block
    simp (config := { decide := true }) only [↓reduceIte]
    v5_ipm_do prog_steps_block
    simp (config := { decide := true }) only [↓reduceIte]
    ipm exit
    exact Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (by sep_perm)
        (int_val_tag5_b16 ops cfg fuel depthBound h hRecSub ab nodePtr parentPtr newInt sretPtr
          parentIdx? es cs b0 bMid i hi hCurDepth srcValBs hSViLen hTagDef scratch hScrLen
          w27 accSize hCanVal F hJoin))

/-! ## 6. One Iteration of the Internal Loop (B6 → Value Dispatch → B22) -/

private theorem int_loop_step {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (cfg : Arm64CallCfg) (fuel depthBound h : Nat)
    (hRecChild : ∀ (cPtr cPar : BitVec 64) (cIdx? : Option Nat)
      (cNode : BTreeNode K V) (cSret : BitVec 64) (cB : B),
      Clone24x32CallOk ops cfg fuel depthBound h cPtr cPar cIdx? cNode cSret cB)
    (hRecSub : ∀ (subD subH : Nat) (subPtr subPar : BitVec 64) (subIdx? : Option Nat)
      (subNode : BTreeNode K V) (subSret : BitVec 64) (subB : B),
      subD < depthBound →
      Clone24x32CallOk ops cfg fuel subD subH subPtr subPar subIdx? subNode subSret subB)
    (ab : AllocaId → BitVec 64)
    (nodePtr parentPtr newInt sretPtr : BitVec 64) (parentIdx? : Option Nat)
    (es : List (K × V)) (c0 : BTreeNode K V) (csTail : List (BTreeNode K V))
    (sKeysBs sValsBs : List (List (BitVec 8))) (sEdgePtrs : List (BitVec 64))
    (b0 bC0 b1 : B)
    (hC0Reach : BTreeClone24x32Reach ops.allocOps.allocStep ops.keyCloneStep ops.valCloneStep
      b0 c0 bC0)
    (hAllocStep : ops.allocOps.allocStep bC0 728 b1)
    (hUH : BTreeUniformHeight (h + 1) (.internal es (c0 :: csTail)))
    (hCsNonRoot : ∀ c ∈ (c0 :: csTail), BTreeLenWf false c)
    (hSz : (BTreeNode.internal es (c0 :: csTail)).size < 2 ^ 63)
    (hDepth : ∀ p ∈ (BTreeNode.internal es (c0 :: csTail)).toList, ops.valDepth p.2 ≤ depthBound)
    (hCsTailLen : csTail.length = es.length)
    (hSKLen : sKeysBs.length = es.length) (hSKAll : AllLen 24 sKeysBs)
    (hSVLen : sValsBs.length = es.length) (hSVAll : AllLen 32 sValsBs)
    (i : Nat) (hi : i < es.length)
    (dKeysBs dValsBs : List (List (BitVec 8)))
    (hDKLen : dKeysBs.length = i) (hDKAll : AllLen 24 dKeysBs)
    (hDVLen : dValsBs.length = i) (hDVAll : AllLen 32 dValsBs)
    (dEdgePtrs : List (BitVec 64)) (dChildren : List (BTreeNode K V))
    (hDELen : dEdgePtrs.length = i + 1) (hDCLen : dChildren.length = i + 1)
    (hDShape : BTreeSameShapeList ((c0 :: csTail).take (i + 1)) dChildren)
    (hDToList : dChildren.map BTreeNode.toList = ((c0 :: csTail).take (i + 1)).map BTreeNode.toList)
    (scratch : List (BitVec 8)) (hScrLen : scratch.length = 30)
    (w27 : BitVec 64) (accSize : Nat)
    (hAccEq : accSize = i + (((c0 :: csTail).take (i + 1)).map BTreeNode.size).sum)
    (bCur : B)
    (hReachCur : BTreeCloneOpReach ops.allocOps.allocStep ops.keyCloneStep ops.valCloneStep
      (btreeClone24x32IntTailOps (es.take i) (csTail.take i)) b1 bCur)
    (hBudCur : BTreeCloneOpBudget ops.allocOps.canAlloc ops.allocOps.allocStep
      ops.canCloneKey ops.keyCloneStep ops.canCloneVal ops.valCloneStep
      (btreeClone24x32IntTailOps (es.drop i) (csTail.drop i)) bCur)
    (hLoopCont : ∀ (_hNext : i + 1 < es.length)
      (dKeys' dVals' : List (List (BitVec 8)))
      (dEdges' : List (BitVec 64)) (dCh' : List (BTreeNode K V))
      (scr : List (BitVec 8)) (w : BitVec 64) (acc' : Nat) (b' : B),
      dKeys'.length = i + 1 → AllLen 24 dKeys' →
      dVals'.length = i + 1 → AllLen 32 dVals' →
      dEdges'.length = i + 2 → dCh'.length = i + 2 →
      BTreeSameShapeList ((c0 :: csTail).take (i + 2)) dCh' →
      dCh'.map BTreeNode.toList = ((c0 :: csTail).take (i + 2)).map BTreeNode.toList →
      scr.length = 30 →
      acc' = (i + 1) + (((c0 :: csTail).take (i + 2)).map BTreeNode.size).sum →
      BTreeCloneOpReach ops.allocOps.allocStep ops.keyCloneStep ops.valCloneStep
        (btreeClone24x32IntTailOps (es.take (i + 1)) (csTail.take (i + 1))) b1 b' →
      BTreeCloneOpBudget ops.allocOps.canAlloc ops.allocOps.allocStep
        ops.canCloneKey ops.keyCloneStep ops.canCloneVal ops.valCloneStep
        (btreeClone24x32IntTailOps (es.drop (i + 1)) (csTail.drop (i + 1))) b' →
      intLoopState ops ab nodePtr parentPtr newInt sretPtr parentIdx? h es (c0 :: csTail)
        sKeysBs sValsBs sEdgePtrs (i + 1) dKeys' dVals' dEdges' dCh' scr b' ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased clone24x32Prog (clone24x32Ext ops) cfg
          (fun o _ => onExit o) fuel) .erased (clone24x32Ext ops) cfg
          btreeMap24x32CloneSubtree_l2 ab
          (intWpRet ops ab nodePtr parentPtr sretPtr parentIdx? h es (c0 :: csTail) b0)
          (intWpRet ops ab nodePtr parentPtr sretPtr parentIdx? h es (c0 :: csTail) b0)
          (fun o _ => onExit o) 6
          [.int .w64 nodePtr, .int .w64 (BitVec.ofNat 64 (32 * (i + 1))),
           .int .w64 (ab 0 + 192#64), .int .w64 (BitVec.ofNat 64 (360 + 24 * (i + 1))),
           .int .w64 (BitVec.ofNat 64 h), .int .w64 newInt,
           .int .w64 (BitVec.ofNat 64 (80 + (i + 1))), .int .w64 w,
           .int .w64 (BitVec.ofNat 64 acc')]) :
    intLoopState ops ab nodePtr parentPtr newInt sretPtr parentIdx? h es (c0 :: csTail)
      sKeysBs sValsBs sEdgePtrs i dKeysBs dValsBs dEdgePtrs dChildren scratch bCur ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased clone24x32Prog (clone24x32Ext ops) cfg
        (fun o _ => onExit o) fuel) .erased (clone24x32Ext ops) cfg
        btreeMap24x32CloneSubtree_l2 ab
        (intWpRet ops ab nodePtr parentPtr sretPtr parentIdx? h es (c0 :: csTail) b0)
        (intWpRet ops ab nodePtr parentPtr sretPtr parentIdx? h es (c0 :: csTail) b0)
        (fun o _ => onExit o) 6
        [.int .w64 nodePtr, .int .w64 (BitVec.ofNat 64 (32 * i)),
         .int .w64 (ab 0 + 192#64), .int .w64 (BitVec.ofNat 64 (360 + 24 * i)),
         .int .w64 (BitVec.ofNat 64 h), .int .w64 newInt,
         .int .w64 (BitVec.ofNat 64 (80 + i)), .int .w64 w27,
         .int .w64 (BitVec.ofNat 64 accSize)] := by
  unfold intLoopState intLoopStatic
  ipm enter as [[pure hStatP, hA0, hA8, hA16, hA40, hA64, hA96, hA128, hA136, hA144, hA152,
      hA160, hA184, hOut, hSHdr, hSBlk, hSKeysUn, hSValsUn, hSLen, hSPad, hSEdges, hSEdgesUn,
      hNBlk, hNPar, hNPIdx, hNPad],
    hA72, hScr, hSKeys, hSVals, hSKH, hSVH, hSCh,
    hDKeys, hDKeysUn, hDVals, hDValsUn, hDLen, hDEdges, hDEdgesUn, hDKH, hDVH, hDCh, hPool]
  rcases hStatP with ⟨hab, hHLe32, hnew_nz, hnew_al, hnew_w, hs_nz, hs_al, hs_w, hcap, hSELen, hCsLen⟩
  -- Unpack current entry budget: key clone, val clone, then child `csTail[i]` + rest
  have hiC : i < csTail.length := by omega
  have hDropEs : es.drop i = ((es[i]'hi).1, (es[i]'hi).2) :: es.drop (i + 1) :=
    List.drop_eq_getElem_cons hi
  have hDropCs : csTail.drop i = (csTail[i]'hiC) :: csTail.drop (i + 1) :=
    List.drop_eq_getElem_cons hiC
  rw [hDropEs, hDropCs, btreeClone24x32IntTailOps_cons, BTreeCloneOpBudget] at hBudCur
  rcases hBudCur with ⟨hCanKey, hBudAfterKey⟩
  -- Split source key slot `i` and call `key_clone` into `ab 0 + 72`
  have hSKi : i < sKeysBs.length := by omega
  have hSKiLen : (sKeysBs[i]'hSKi).length = 24 := hSKAll _ (List.getElem_mem hSKi)
  have hSKeySplit : ptsTo (nodePtr + 0x168#64) .full sKeysBs.flatten =
      (ptsTo (nodePtr + 0x168#64) .full (sKeysBs.take i).flatten ∗
       ptsTo (nodePtr + BitVec.ofNat 64 (360 + 24 * i)) .full (sKeysBs[i]'hSKi) ∗
       ptsTo (nodePtr + BitVec.ofNat 64 (360 + 24 * (i + 1))) .full (sKeysBs.drop (i + 1)).flatten) := by
    rw [ptsTo_allLen_split_slot hSKAll hSKi (by omega), BitVec.add_assoc, BitVec.add_assoc,
        show 0x168#64 + BitVec.ofNat 64 (24 * i) = BitVec.ofNat 64 (360 + 24 * i) by
          rw [← BitVec.ofNat_add],
        show 0x168#64 + BitVec.ofNat 64 (24 * (i + 1)) = BitVec.ofNat 64 (360 + 24 * (i + 1)) by
          rw [← BitVec.ofNat_add]]
  ipm have [hSKPre, hSKeyI, hSKPost] consuming hSKeys by (Entails.of_eq hSKeySplit)
  have hSKHSplit : HeapElemsOwn ops.keyHeap sKeysBs (es.map Prod.fst) =
      (HeapElemsOwn ops.keyHeap (sKeysBs.take i) ((es.map Prod.fst).take i) ∗
       ops.keyHeap (sKeysBs[i]'hSKi) (es[i]'hi).1 ∗
       HeapElemsOwn ops.keyHeap (sKeysBs.drop (i + 1)) ((es.map Prod.fst).drop (i + 1))) := by
    rw [HeapElemsOwn_split_slot ops.keyHeap (bss := sKeysBs) (xs := es.map Prod.fst)
      (by simp [hSKLen]) (i := i) (by simp [hi])]
    simp only [List.getElem_map]
  ipm have [hSKHPre, hSKeyIH, hSKHPost] consuming hSKH by (Entails.of_eq hSKHSplit)
  v5_ipm_do (prog_steps 3)
  v5_ipm_do (prog_ext_call! (clone24x32Ext_keyClone ops (nodePtr + BitVec.ofNat 64 (360 + 24 * i))
    (ab 0 + 72#64) (sKeysBs[i]'hSKi) (es[i]'hi).1 bCur hCanKey) => _)
  have hRelocEq : relocRep 24 ops.keyHeap (ab 0 + 72#64) (es[i]'hi).1 =
      (∃ₛ bs : List (BitVec 8), ⌜bs.length = 24⌝ ∗ ptsTo (ab 0 + 72#64) .full bs ∗
        ops.keyHeap bs (es[i]'hi).1) := rfl
  ipm have [exists newKeyBs, [pure hNKLen, hNKMem, hNKHeap]] consuming H21 by
    (Entails.of_eq hRelocEq)
  ipm have [exists bMid, [pure hKeyStep, hPoolMid]] consuming H211 by Entails.rfl
  -- Rejoin source key slots & key heap
  ipm have hSKeys' consuming [hSKPre, hSKeyI, hSKPost] by (Entails.of_eq hSKeySplit.symm)
  ipm have hSKH' consuming [hSKHPre, hSKeyIH, hSKHPost] by (Entails.of_eq hSKHSplit.symm)
  have hBudVal := hBudAfterKey bMid hKeyStep
  rw [BTreeCloneOpBudget] at hBudVal
  rcases hBudVal with ⟨hCanVal, hBudAfterVal⟩
  -- Split source value slot `i` and extract valid tag ≤ 5
  have hSVi : i < sValsBs.length := by omega
  obtain ⟨srcValBs, hSrcValEq⟩ : ∃ bs, sValsBs[i]'hSVi = bs := ⟨_, rfl⟩
  have hSViLen : srcValBs.length = 32 := by rw [← hSrcValEq]; exact hSVAll _ (List.getElem_mem hSVi)
  have hSValSplit : ptsTo nodePtr .full sValsBs.flatten =
      (ptsTo nodePtr .full (sValsBs.take i).flatten ∗
       ptsTo (nodePtr + BitVec.ofNat 64 (32 * i)) .full srcValBs ∗
       ptsTo (nodePtr + BitVec.ofNat 64 (32 * (i + 1))) .full (sValsBs.drop (i + 1)).flatten) := by
    rw [← hSrcValEq]; exact ptsTo_allLen_split_slot hSVAll hSVi (by omega)
  ipm have [hSVPre, hSValI, hSVPost] consuming hSVals by (Entails.of_eq hSValSplit)
  have hSVHSplit : HeapElemsOwn ops.valHeap sValsBs (es.map Prod.snd) =
      (HeapElemsOwn ops.valHeap (sValsBs.take i) ((es.map Prod.snd).take i) ∗
       ops.valHeap srcValBs (es[i]'hi).2 ∗
       HeapElemsOwn ops.valHeap (sValsBs.drop (i + 1)) ((es.map Prod.snd).drop (i + 1))) := by
    rw [← hSrcValEq, HeapElemsOwn_split_slot ops.valHeap (bss := sValsBs) (xs := es.map Prod.snd)
      (by simp [hSVLen]) (i := i) (by simp [hi])]
    simp only [List.getElem_map]
  ipm have [hSVHPre, hSValIH, hSVHPost] consuming hSVH by (Entails.of_eq hSVHSplit)
  ipm have [pure hValTagP, hSValIH] consuming hSValIH by
    (ops.taggedVal.valid_tag srcValBs (es[i]'hi).2)
  rcases hValTagP with ⟨_, hTagLe5⟩
  obtain ⟨tag, hTagDef⟩ : ∃ t, srcValBs.getD 0 0#8 = t := ⟨_, rfl⟩
  rw [hTagDef] at hTagLe5
  have hSVTagSplit : ptsTo (nodePtr + BitVec.ofNat 64 (32 * i)) .full srcValBs =
      (ptsToU8 (nodePtr + BitVec.ofNat 64 (32 * i)) .full tag ∗
       ptsTo (nodePtr + BitVec.ofNat 64 (32 * i) + 1#64) .full (srcValBs.drop 1)) := by
    rw [← hTagDef]; exact ptsTo_32_split_tag hSViLen
  ipm have [hSVTag, hSVDrop1] consuming hSValI by (Entails.of_eq hSVTagSplit)
  let FStatic : SepProp :=
    ptsToU64 (ab 0) .full sretPtr ∗
    ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 h) ∗
    ptsToUninit (ab 0 + 16#64) 24 ∗
    ptsToUninit (ab 0 + 64#64) 8 ∗
    ptsToUninit (ab 0 + 96#64) 2 ∗
    ptsToU64 (ab 0 + 128#64) .full newInt ∗
    ptsToU64 (ab 0 + 128#64 + 8#64) .full (BitVec.ofNat 64 (h + 1)) ∗
    ptsToUninit (ab 0 + 128#64 + 16#64) 8 ∗
    ptsToUninit (ab 0 + 152#64) 8 ∗
    ptsToUninit (ab 0 + 184#64) 8 ∗
    ptsToUninit sretPtr 24 ∗
    BTreeParentHdrAt btreeLayout24x32 nodePtr parentPtr parentIdx? ∗
    ops.allocOps.block nodePtr 728 ∗
    ptsToUninit (nodePtr + BitVec.ofNat 64 (0x168 + 24 * es.length)) (24 * (11 - es.length)) ∗
    ptsToUninit (nodePtr + BitVec.ofNat 64 (32 * es.length)) (32 * (11 - es.length)) ∗
    ptsToU16 (nodePtr + 0x272#64) .full (BitVec.ofNat 16 es.length) ∗
    ptsToUninit (nodePtr + 0x274#64) 4 ∗
    ptsTo (nodePtr + 0x278#64) .full (sEdgePtrs.map AsmCore.leBytes64).flatten ∗
    ptsToUninit (nodePtr + BitVec.ofNat 64 (0x278 + 8 * sEdgePtrs.length))
      (8 * (12 - sEdgePtrs.length)) ∗
    ops.allocOps.block newInt 728 ∗
    ptsToU64 (newInt + 0x160#64) .full 0#64 ∗
    ptsToUninit (newInt + 0x270#64) 2 ∗
    ptsToUninit (newInt + 0x274#64) 4 ∗
    ptsTo (ab 0 + 72#64) .full newKeyBs ∗
    ops.keyHeap newKeyBs (es[i]'hi).1 ∗
    ptsTo (nodePtr + 0x168#64) .full sKeysBs.flatten ∗
    ptsTo nodePtr .full (sValsBs.take i).flatten ∗
    ptsTo (nodePtr + BitVec.ofNat 64 (32 * (i + 1))) .full (sValsBs.drop (i + 1)).flatten ∗
    HeapElemsOwn ops.keyHeap sKeysBs (es.map Prod.fst) ∗
    HeapElemsOwn ops.valHeap (sValsBs.take i) ((es.map Prod.snd).take i) ∗
    HeapElemsOwn ops.valHeap (sValsBs.drop (i + 1)) ((es.map Prod.snd).drop (i + 1)) ∗
    BTreeChildrenOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
      nodePtr 0 sEdgePtrs (c0 :: csTail) ∗
    ptsTo (newInt + 0x168#64) .full dKeysBs.flatten ∗
    ptsToUninit (newInt + BitVec.ofNat 64 (0x168 + 24 * i)) (24 * (11 - i)) ∗
    ptsTo newInt .full dValsBs.flatten ∗
    ptsToUninit (newInt + BitVec.ofNat 64 (32 * i)) (32 * (11 - i)) ∗
    ptsToU16 (newInt + 0x272#64) .full (BitVec.ofNat 16 i) ∗
    ptsTo (newInt + 0x278#64) .full (dEdgePtrs.map AsmCore.leBytes64).flatten ∗
    ptsToUninit (newInt + BitVec.ofNat 64 (0x278 + 8 * (i + 1))) (8 * (12 - (i + 1))) ∗
    HeapElemsOwn ops.keyHeap dKeysBs ((es.take i).map Prod.fst) ∗
    HeapElemsOwn ops.valHeap dValsBs ((es.take i).map Prod.snd) ∗
    BTreeChildrenOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
      newInt 0 dEdgePtrs dChildren
  -- Bundle all 42 untouched resources into a single opaque frame `hFrame : FStatic`
  ipm have hFrame consuming [hA0, hA8, hA16, hA64, hA96, hA128, hA136, hA144, hA152, hA184,
      hOut, hSHdr, hSBlk, hSKeysUn, hSValsUn, hSLen, hSPad, hSEdges, hSEdgesUn,
      hNBlk, hNPar, hNPIdx, hNPad, hNKMem, hNKHeap, hSKeys', hSVPre, hSVPost,
      hSKH', hSVHPre, hSVHPost, hSCh, hDKeys, hDKeysUn, hDVals, hDValsUn, hDLen,
      hDEdges, hDEdgesUn, hDKH, hDVH, hDCh] by (Entails.rfl : FStatic ⊢ FStatic)
  -- Local helper to enter shared join B22 once value `i` is cloned into `(tag, w', scr')`
  have hJoinB22 : ∀ (scr' : List (BitVec 8)) (w' : BitVec 64) (bVal : B),
      scr'.length = 30 →
      ops.valCloneStep bMid (es[i]'hi).2 bVal →
      (FStatic ∗
       ptsToUninit (ab 0 + 40#64) 24 ∗
       ptsToUninit (ab 0 + 160#64) 24 ∗
       ptsTo (ab 0 + 98#64) .full scr' ∗
       ptsTo (nodePtr + BitVec.ofNat 64 (32 * i)) .full srcValBs ∗
       ops.valHeap srcValBs (es[i]'hi).2 ∗
       ops.valHeap (tag :: w'.truncate 8 :: scr') (es[i]'hi).2 ∗
       ops.allocOps.pool bVal) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased clone24x32Prog (clone24x32Ext ops) cfg
          (fun o _ => onExit o) fuel) .erased (clone24x32Ext ops) cfg
          btreeMap24x32CloneSubtree_l2 ab
          (intWpRet ops ab nodePtr parentPtr sretPtr parentIdx? h es (c0 :: csTail) b0)
          (intWpRet ops ab nodePtr parentPtr sretPtr parentIdx? h es (c0 :: csTail) b0)
          (fun o _ => onExit o) 22
          [.int .w64 nodePtr, .int .w64 (BitVec.ofNat 64 (32 * i)),
           .int .w64 (ab 0 + 192#64), .int .w64 (BitVec.ofNat 64 (360 + 24 * i)),
           .int .w64 (BitVec.ofNat 64 h), .int .w64 newInt,
           .int .w64 (BitVec.ofNat 64 (80 + i)), .int .w64 (BitVec.zeroExtend 64 tag),
           .int .w64 w', .int .w64 (BitVec.ofNat 64 accSize)] := by
    intro scr' w' bVal hScr' hValStep
    have hBudC := hBudAfterVal bVal hValStep
    refine Entails.trans ?_ (int_iter_join_b22 ops cfg fuel depthBound h hRecChild ab nodePtr
      parentPtr newInt sretPtr parentIdx? es c0 csTail sKeysBs sValsBs sEdgePtrs b0 bC0 b1
      hC0Reach hAllocStep hUH hCsNonRoot hSz hDepth hSKLen hSKAll hSVLen hSVAll
      i hi dKeysBs dValsBs hDKLen hDKAll hDVLen hDVAll dEdgePtrs dChildren hDELen hDCLen
      hDShape hDToList newKeyBs hNKLen scr' hScr' tag w' accSize hAccEq bCur bMid bVal
      hReachCur hKeyStep hValStep hCsTailLen hBudC hLoopCont)
    unfold intLoopStatic
    dsimp only [FStatic]
    simp only [sepConj_assoc]
    refine pure_sepConj_intro_left
      ⟨hab, hHLe32, hnew_nz, hnew_al, hnew_w, hs_nz, hs_al, hs_w, hcap, hSELen, hCsLen⟩ ?_
    rw [hSValSplit, hSVHSplit]
    sep_perm
  -- Step B6 (`ldrb tag`, `cmp tag, #2; b.gt`) and rejoin `srcValBs`
  v5_ipm_do prog_steps_block
  ipm have hSValI consuming [hSVTag, hSVDrop1] by (Entails.of_eq hSVTagSplit.symm)
  have hCurDepth : ops.valDepth (es[i]'hi).2 ≤ depthBound :=
    hDepth (es[i]'hi) (btree_toList_mem_of_mem_entries hCsLen (List.getElem_mem hi))
  rcases tag_le5_cases hTagLe5 with hTag | hTag | hTag | hTag | hTag | hTag
  · subst hTag; simp (config := { decide := true }) only [↓reduceIte]
    ipm exit
    exact Entails.trans (sepConj_elim_right _ _) (Entails.trans (by sep_perm)
      (int_val_le2_b7 ops cfg fuel h ab nodePtr parentPtr newInt sretPtr parentIdx? es (c0 :: csTail)
        b0 bMid i hi srcValBs hSViLen 0#8 hTagDef (.inl rfl) scratch hScrLen w27 accSize hCanVal
        FStatic hJoinB22))
  · subst hTag; simp (config := { decide := true }) only [↓reduceIte]
    ipm exit
    exact Entails.trans (sepConj_elim_right _ _) (Entails.trans (by sep_perm)
      (int_val_le2_b7 ops cfg fuel h ab nodePtr parentPtr newInt sretPtr parentIdx? es (c0 :: csTail)
        b0 bMid i hi srcValBs hSViLen 1#8 hTagDef (.inr (.inl rfl)) scratch hScrLen w27 accSize hCanVal
        FStatic hJoinB22))
  · subst hTag; simp (config := { decide := true }) only [↓reduceIte]
    ipm exit
    exact Entails.trans (sepConj_elim_right _ _) (Entails.trans (by sep_perm)
      (int_val_le2_b7 ops cfg fuel h ab nodePtr parentPtr newInt sretPtr parentIdx? es (c0 :: csTail)
        b0 bMid i hi srcValBs hSViLen 2#8 hTagDef (.inr (.inr rfl)) scratch hScrLen w27 accSize hCanVal
        FStatic hJoinB22))
  · subst hTag; simp (config := { decide := true }) only [↓reduceIte]
    ipm exit
    exact Entails.trans (sepConj_elim_right _ _) (Entails.trans (by sep_perm)
      (int_val_gt2_b10 ops cfg fuel depthBound h hRecSub ab nodePtr parentPtr newInt sretPtr parentIdx?
        es (c0 :: csTail) b0 bMid i hi hCurDepth srcValBs hSViLen 3#8 hTagDef (.inl rfl) scratch hScrLen
        w27 accSize hCanVal FStatic hJoinB22))
  · subst hTag; simp (config := { decide := true }) only [↓reduceIte]
    ipm exit
    exact Entails.trans (sepConj_elim_right _ _) (Entails.trans (by sep_perm)
      (int_val_gt2_b10 ops cfg fuel depthBound h hRecSub ab nodePtr parentPtr newInt sretPtr parentIdx?
        es (c0 :: csTail) b0 bMid i hi hCurDepth srcValBs hSViLen 4#8 hTagDef (.inr (.inl rfl)) scratch
        hScrLen w27 accSize hCanVal FStatic hJoinB22))
  · subst hTag; simp (config := { decide := true }) only [↓reduceIte]
    ipm exit
    exact Entails.trans (sepConj_elim_right _ _) (Entails.trans (by sep_perm)
      (int_val_gt2_b10 ops cfg fuel depthBound h hRecSub ab nodePtr parentPtr newInt sretPtr parentIdx?
        es (c0 :: csTail) b0 bMid i hi hCurDepth srcValBs hSViLen 5#8 hTagDef (.inr (.inr rfl)) scratch
        hScrLen w27 accSize hCanVal FStatic hJoinB22))

/-! ## 6. Loop Induction & Top-Level Internal Branch -/

private theorem int_loop_ok {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (cfg : Arm64CallCfg) (fuel depthBound h : Nat)
    (hRecChild : ∀ (cPtr cPar : BitVec 64) (cIdx? : Option Nat)
      (cNode : BTreeNode K V) (cSret : BitVec 64) (cB : B),
      Clone24x32CallOk ops cfg fuel depthBound h cPtr cPar cIdx? cNode cSret cB)
    (hRecSub : ∀ (subD subH : Nat) (subPtr subPar : BitVec 64) (subIdx? : Option Nat)
      (subNode : BTreeNode K V) (subSret : BitVec 64) (subB : B),
      subD < depthBound →
      Clone24x32CallOk ops cfg fuel subD subH subPtr subPar subIdx? subNode subSret subB)
    (ab : AllocaId → BitVec 64)
    (nodePtr parentPtr newInt sretPtr : BitVec 64) (parentIdx? : Option Nat)
    (es : List (K × V)) (c0 : BTreeNode K V) (csTail : List (BTreeNode K V))
    (sKeysBs sValsBs : List (List (BitVec 8))) (sEdgePtrs : List (BitVec 64))
    (b0 bC0 b1 : B)
    (hC0Reach : BTreeClone24x32Reach ops.allocOps.allocStep ops.keyCloneStep ops.valCloneStep
      b0 c0 bC0)
    (hAllocStep : ops.allocOps.allocStep bC0 728 b1)
    (hUH : BTreeUniformHeight (h + 1) (.internal es (c0 :: csTail)))
    (hCsNonRoot : ∀ c ∈ (c0 :: csTail), BTreeLenWf false c)
    (hSz : (BTreeNode.internal es (c0 :: csTail)).size < 2 ^ 63)
    (hDepth : ∀ p ∈ (BTreeNode.internal es (c0 :: csTail)).toList, ops.valDepth p.2 ≤ depthBound)
    (hCsTailLen : csTail.length = es.length)
    (hSKLen : sKeysBs.length = es.length) (hSKAll : AllLen 24 sKeysBs)
    (hSVLen : sValsBs.length = es.length) (hSVAll : AllLen 32 sValsBs) :
    ∀ (rem i : Nat) (_hi : i < es.length) (_ : es.length - i = rem)
      (dKeysBs dValsBs : List (List (BitVec 8)))
      (_ : dKeysBs.length = i) (_ : AllLen 24 dKeysBs)
      (_ : dValsBs.length = i) (_ : AllLen 32 dValsBs)
      (dEdgePtrs : List (BitVec 64)) (dChildren : List (BTreeNode K V))
      (_ : dEdgePtrs.length = i + 1) (_ : dChildren.length = i + 1)
      (_ : BTreeSameShapeList ((c0 :: csTail).take (i + 1)) dChildren)
      (_ : dChildren.map BTreeNode.toList = ((c0 :: csTail).take (i + 1)).map BTreeNode.toList)
      (scratch : List (BitVec 8)) (_ : scratch.length = 30)
      (w27 : BitVec 64) (accSize : Nat)
      (_ : accSize = i + (((c0 :: csTail).take (i + 1)).map BTreeNode.size).sum)
      (bCur : B)
      (_ : BTreeCloneOpReach ops.allocOps.allocStep ops.keyCloneStep ops.valCloneStep
        (btreeClone24x32IntTailOps (es.take i) (csTail.take i)) b1 bCur)
      (_ : BTreeCloneOpBudget ops.allocOps.canAlloc ops.allocOps.allocStep
        ops.canCloneKey ops.keyCloneStep ops.canCloneVal ops.valCloneStep
        (btreeClone24x32IntTailOps (es.drop i) (csTail.drop i)) bCur),
      intLoopState ops ab nodePtr parentPtr newInt sretPtr parentIdx? h es (c0 :: csTail)
        sKeysBs sValsBs sEdgePtrs i dKeysBs dValsBs dEdgePtrs dChildren scratch bCur ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased clone24x32Prog (clone24x32Ext ops) cfg
          (fun o _ => onExit o) fuel) .erased (clone24x32Ext ops) cfg
          btreeMap24x32CloneSubtree_l2 ab
          (intWpRet ops ab nodePtr parentPtr sretPtr parentIdx? h es (c0 :: csTail) b0)
          (intWpRet ops ab nodePtr parentPtr sretPtr parentIdx? h es (c0 :: csTail) b0)
          (fun o _ => onExit o) 6
          [.int .w64 nodePtr, .int .w64 (BitVec.ofNat 64 (32 * i)),
           .int .w64 (ab 0 + 192#64), .int .w64 (BitVec.ofNat 64 (360 + 24 * i)),
           .int .w64 (BitVec.ofNat 64 h), .int .w64 newInt,
           .int .w64 (BitVec.ofNat 64 (80 + i)), .int .w64 w27,
           .int .w64 (BitVec.ofNat 64 accSize)]
  | 0, i, _hi, hRem => by omega
  | rem + 1, i, hi, hRem =>
      fun dKeysBs dValsBs hDKLen hDKAll hDVLen hDVAll dEdgePtrs dChildren hDELen hDCLen
          hDShape hDToList scratch hScrLen w27 accSize hAccEq bCur hReach hBud =>
        int_loop_step ops cfg fuel depthBound h hRecChild hRecSub ab nodePtr parentPtr newInt
          sretPtr parentIdx? es c0 csTail sKeysBs sValsBs sEdgePtrs b0 bC0 b1
          hC0Reach hAllocStep hUH hCsNonRoot hSz hDepth hCsTailLen hSKLen hSKAll hSVLen hSVAll
          i hi dKeysBs dValsBs hDKLen hDKAll hDVLen hDVAll dEdgePtrs dChildren hDELen hDCLen
          hDShape hDToList scratch hScrLen w27 accSize hAccEq bCur hReach hBud
          (fun hNext dKeys' dVals' dEdges' dCh' scr w acc' b' hDK' hDKA' hDV' hDVA'
              hDE' hDC' hDS' hDL' hScr' hAcc' hR' hB' =>
            int_loop_ok ops cfg fuel depthBound h hRecChild hRecSub ab nodePtr parentPtr newInt
              sretPtr parentIdx? es c0 csTail sKeysBs sValsBs sEdgePtrs b0 bC0 b1
              hC0Reach hAllocStep hUH hCsNonRoot hSz hDepth hCsTailLen hSKLen hSKAll hSVLen hSVAll
              rem (i + 1) hNext (by omega) dKeys' dVals' hDK' hDKA' hDV' hDVA'
              dEdges' dCh' hDE' hDC' hDS' hDL' scr hScr' w acc' hAcc' b' hR' hB')

/-- Internal-node branch (`height = h + 1`): proves `Clone24x32CallOk` at fuel `fuel + 1`
    assuming recursive `Clone24x32CallOk` at fuel `fuel` for height-`h` children and for
    nested `tag = 5` values with strictly smaller depth. -/
public theorem clone24x32_int_ok {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (cfg : Arm64CallCfg) (fuel depthBound h : Nat)
    (hRecChild : ∀ (cPtr cPar : BitVec 64) (cIdx? : Option Nat)
      (cNode : BTreeNode K V) (cSret : BitVec 64) (cB : B),
      Clone24x32CallOk ops cfg fuel depthBound h cPtr cPar cIdx? cNode cSret cB)
    (hRecSub : ∀ (subD subH : Nat) (subPtr subPar : BitVec 64) (subIdx? : Option Nat)
      (subNode : BTreeNode K V) (subSret : BitVec 64) (subB : B),
      subD < depthBound →
      Clone24x32CallOk ops cfg fuel subD subH subPtr subPar subIdx? subNode subSret subB)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (es : List (K × V)) (cs : List (BTreeNode K V))
    (sretPtr : BitVec 64) (b0 : B) :
    Clone24x32CallOk ops cfg (fuel + 1) depthBound (h + 1) nodePtr parentPtr parentIdx?
      (.internal es cs) sretPtr b0 := by
  intro hUH hLenWf hSz hDepth hBud
  have hHLe32 : h + 1 ≤ 32 := btree_uniformHeight_le_32 hUH hLenWf hSz
  rw [btreeLenWf_internal_iff] at hLenWf
  rcases hLenWf with ⟨hEsMin, hEsCap, hCsLen, hCsNonRoot⟩
  simp only [↓reduceIte] at hEsMin
  cases cs with
  | nil => simp at hCsLen
  | cons c0 csTail =>
      have hCsTailLen : csTail.length = es.length := by simp at hCsLen; omega
      have hC0UH : BTreeUniformHeight h c0 := hUH c0 List.mem_cons_self
      have hC0Wf : BTreeLenWf true c0 := btreeLenWf_nonRoot_to_root (hCsNonRoot c0 List.mem_cons_self)
      have hC0Sz : c0.size < 2 ^ 63 :=
        Nat.lt_of_le_of_lt (btree_child_size_le hCsLen List.mem_cons_self) hSz
      have hC0Depth : ∀ p ∈ c0.toList, ops.valDepth p.2 ≤ depthBound := fun p hp =>
        hDepth p (btree_toList_mem_of_mem_child hCsLen List.mem_cons_self hp)
      rw [BTreeClone24x32Budget, btreeClone24x32Ops_internal_cons, btreeCloneOpBudget_append] at hBud
      rcases hBud with ⟨hBudC0, hBudAfterC0⟩
      prog_inline
      intro ab _
      prog_alloca_split (ab 0) into [8, 8, 24, 24, 8, 24, 2, 30, 24, 8, 24, 8]
      prog_enter
      prog_steps_block
      have hHeightNe : (BitVec.ofNat 64 (h + 1) == 0#64) = false := by
        simp only [beq_eq_false_iff_ne]
        intro heq
        have htn := congrArg BitVec.toNat heq
        simp [BitVec.toNat_ofNat] at htn
        omega
      rw [hHeightNe]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hSrcOpen :
          BTreeNodeOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
              nodePtr parentPtr parentIdx? (.internal es (c0 :: csTail)) =
            (BTreeParentHdrAt btreeLayout24x32 nodePtr parentPtr parentIdx? ∗
             ∃ₛ (sValsBs sKeysBs : List (List (BitVec 8))) (sEdgePtrs : List (BitVec 64)),
               ⌜sEdgePtrs.length = (c0 :: csTail).length ∧ (c0 :: csTail).length = es.length + 1⌝ ∗
               ⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % 8 = 0 ∧ nodePtr.toNat + 632 ≤ 2 ^ 64 ∧
                 es.length ≤ 11 ∧ sKeysBs.length = es.length ∧ AllLen 24 sKeysBs ∧
                 sValsBs.length = es.length ∧ AllLen 32 sValsBs⌝ ∗
               ⌜nodePtr.toNat + 728 ≤ 2 ^ 64 ∧ sEdgePtrs.length ≤ 12⌝ ∗
               ops.allocOps.block nodePtr 728 ∗
               ptsTo (nodePtr + 0x168#64) .full sKeysBs.flatten ∗
               ptsToUninit (nodePtr + BitVec.ofNat 64 (0x168 + 24 * es.length)) (24 * (11 - es.length)) ∗
               ptsTo nodePtr .full sValsBs.flatten ∗
               ptsToUninit (nodePtr + BitVec.ofNat 64 (32 * es.length)) (32 * (11 - es.length)) ∗
               ptsToU16 (nodePtr + 0x272#64) .full (BitVec.ofNat 16 es.length) ∗
               ptsToUninit (nodePtr + 0x274#64) 4 ∗
               ptsTo (nodePtr + 0x278#64) .full (sEdgePtrs.map AsmCore.leBytes64).flatten ∗
               ptsToUninit (nodePtr + BitVec.ofNat 64 (0x278 + 8 * sEdgePtrs.length))
                 (8 * (12 - sEdgePtrs.length)) ∗
               HeapElemsOwn ops.keyHeap sKeysBs (es.map Prod.fst) ∗
               HeapElemsOwn ops.valHeap sValsBs (es.map Prod.snd) ∗
               BTreeChildrenOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
                 nodePtr 0 sEdgePtrs (c0 :: csTail)) := by
        rw [btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_internal_raw]
        have hL :
            (btreeLayout24x32.nodeAlign = 8 ∧ btreeLayout24x32.leafBytes = 632 ∧
             btreeLayout24x32.internalBytes = 728 ∧ btreeLayout24x32.keysOff = 0x168 ∧
             btreeLayout24x32.keySize = 24 ∧ btreeLayout24x32.valsOff = 0 ∧
             btreeLayout24x32.valSize = 32 ∧ btreeLayout24x32.edgesOff = 0x278 ∧
             btreeLayout24x32.lenPtr nodePtr = nodePtr + 0x272#64 ∧
             btreeLayout24x32.leafPadOwn nodePtr = ptsToUninit (nodePtr + 0x274#64) 4 ∧
             btreeLayout24x32.internalPadOwn nodePtr = emp ∧
             BTREE_CAPACITY = 11 ∧ BTREE_MAX_EDGES = 12) := by
          refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl⟩
          · simp [BTreeNodeLayout.leafPadOwn, BTreeNodeLayout.padSegsOwn, btreeLayout24x32, sepConj_emp]
          · simp [BTreeNodeLayout.internalPadOwn, btreeLayout24x32]
        simp only [hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2.1,
          hL.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.2.2.1,
          hL.2.2.2.2.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.2.2.2.2.2,
          emp_sepConj, BitVec.add_zero, Nat.zero_add]
      ipm enter as [[hSrcNode, hOut, hPool],
        [pure hab, [hA0, hA8, hA16, hA40, hA64, hA72, hA96, hA98, hA128, hA152, hA160, hA184], _]]
      ipm have [hSHdr, [exists sValsBs, exists sKeysBs, exists sEdgePtrs,
          [pure hSELenP, pure hSrcP, pure hSrcP2, hSBlk, hSKeys, hSKeysUn, hSVals, hSValsUn,
           hSLen, hSPad, hSEdges, hSEdgesUn, hSKH, hSVH, hSCh]]]
        consuming hSrcNode by (Entails.of_eq hSrcOpen)
      rcases hSELenP with ⟨hSELen, _⟩
      rcases hSrcP with ⟨hs_nz, hs_al, _, hcap, hSKLen, hSKAll, hSVLen, hSVAll⟩
      rcases hSrcP2 with ⟨hs_w, _⟩
      cases sEdgePtrs with
      | nil => simp at hSELen
      | cons c0Ptr sEdgesTail =>
          have hSEdgesSplit :
              ptsTo (nodePtr + 0x278#64) .full ((c0Ptr :: sEdgesTail).map AsmCore.leBytes64).flatten =
                (ptsToU64 (nodePtr + 0x278#64) .full c0Ptr ∗
                 ptsTo (nodePtr + 0x280#64) .full (sEdgesTail.map AsmCore.leBytes64).flatten) := by
            have hSp := ptsTo_edges_split_at (base := nodePtr + 0x278#64)
              (edges := c0Ptr :: sEdgesTail) (i := 0) (by simp) (by simp at hSELen; omega)
            have hA : nodePtr + 0x278#64 + 8#64 = nodePtr + 0x280#64 := by
              rw [BitVec.add_assoc]; congr 1
            simpa [ptsTo_nil, emp_sepConj, BitVec.add_zero, hA] using hSp
          ipm have [hSE0, hSETail] consuming hSEdges by (Entails.of_eq hSEdgesSplit)
          ipm have [hC0Own, hChTail] consuming hSCh by (Entails.of_eq (btreeChildrenOwnKV_cons
            (block := ops.allocOps.block) (L := btreeLayout24x32)
            (keyHeap := ops.keyHeap) (valHeap := ops.valHeap)
            nodePtr 0 c0Ptr sEdgesTail c0 csTail))
          v5_ipm_do prog_steps_block
          have hSub1 : BitVec.ofNat 64 (h + 1) - 1#64 = BitVec.ofNat 64 h := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
          rw [hSub1]
          -- Materialize `ab 0 + 98` (30 B scratch) at B1's `Op.call` boundary
          ipm exit
          refine Entails.trans (sepConj_elim_right _ _) ?_
          refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 98#64) 30 ∗ _) ?_
          refine (instElimUninitWpOpsProgCallN arm64V4Arch clone24x32Prog (clone24x32Ext ops) cfg ab
            (fun o _ => onExit o) fuel 0 0 _ _ _ _).elim_uninit (ab 0 + 98#64) 30 _
            fun scratch hScrLen => ?_
          change (ptsTo (ab 0 + 98#64) .full scratch ∗ _) ⊢ _
          -- Recursive call: clone child c0 into `ab 0 + 128`
          have hC0Call := hRecChild c0Ptr nodePtr (some 0) c0 (ab 0 + 128#64) b0
            hC0UH hC0Wf hC0Sz hC0Depth hBudC0
          prog_call! hC0Call => _
          ipm enter as [hC0Post, hRestC0]
          have hC0PostUnf :
              clone24x32Post ops c0Ptr nodePtr (some 0) h c0 (ab 0 + 128#64) b0 =
                (BTreeNodeOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
                    c0Ptr nodePtr (some 0) c0 ∗
                 ∃ₛ (c0NewPtr : BitVec 64) (c0New : BTreeNode K V) (bC0 : B),
                   ⌜c0NewPtr ≠ 0#64 ∧ BTreeSameShape c0 c0New ∧ c0New.toList = c0.toList ∧
                     BTreeClone24x32Reach ops.allocOps.allocStep ops.keyCloneStep ops.valCloneStep
                       b0 c0 bC0⌝ ∗
                   RustBTreeCloneOutAt (ab 0 + 128#64) c0NewPtr h c0.size ∗
                   BTreeNodeOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
                     c0NewPtr 0#64 none c0New ∗
                   ops.allocOps.pool bC0) := rfl
          ipm have [hC0Own', [exists c0NewPtr, exists c0New, exists bC0,
              [pure hC0ResP, hC0Out, hC0NewOwn, hPoolC0]]]
            consuming hC0Post by (Entails.of_eq hC0PostUnf)
          rcases hC0ResP with ⟨hC0NewNz, hC0Shape, hC0List, hC0Reach⟩
          have hBudAfter := hBudAfterC0 bC0 hC0Reach
          rw [BTreeCloneOpBudget] at hBudAfter
          rcases hBudAfter with ⟨hCanAllocInt, hBudTail⟩
          ipm have [pure _, hC0Out0, hC0Out8, hC0Out16] consuming hC0Out by
            (Entails.of_eq (show RustBTreeCloneOutAt (ab 0 + 128#64) c0NewPtr h c0.size =
              (⌜c0NewPtr ≠ 0#64⌝ ∗ ptsToU64 (ab 0 + 128#64) .full c0NewPtr ∗
               ptsToU64 (ab 0 + 128#64 + 8#64) .full (BitVec.ofNat 64 h) ∗
               ptsToU64 (ab 0 + 128#64 + 16#64) .full (BitVec.ofNat 64 c0.size)) by
              unfold RustBTreeCloneOutAt; sep_perm))
          v5_ipm_do prog_steps_block
          have hC0NzF : (c0NewPtr == 0#64) = false := by simp [hC0NewNz]
          rw [hC0NzF]; simp only [Bool.false_eq_true, ↓reduceIte]
          v5_ipm_do prog_steps_block
          -- B2: no_alloc_shim, then alloc(728, 8)
          ipm exit
          refine Entails.trans (sepConj_elim_right _ _) ?_
          prog_ext_call! (clone24x32Ext_noAlloc ops) => _
          prog_steps_block
          prog_ext_call! (clone24x32Ext_alloc ops bC0 728 hCanAllocInt) => newInt
          have hNewEq : CallSpec.a64 (List.map AbiVal.gpr [newInt]) 0 = newInt := rfl
          simp only [hNewEq]
          ipm enter as [[exists b1, [pure hAllocP, hNBlk, hNMem, hPool1]], _, hRestAlloc]
          rcases hAllocP with ⟨hValAlloc, hAllocStep⟩
          rcases ops.allocOps.validAlloc_basic newInt 728 hValAlloc with ⟨hnew_nz, hnew_al, _, hnew_w⟩
          ipm have [hNValsUn, hNParUn, hNKeysUn, hNPIdx, hNLenUn, hNPad, hNEdgesUn]
            consuming hNMem by (Entails.of_eq (ptsToUninit_728_split_empty_int newInt))
          ipm have [hNEdge0Un, hNEdgesTailUn] consuming hNEdgesUn by
            (Entails.of_eq (show ptsToUninit (newInt + 0x278#64) 96 =
              (ptsToUninit (newInt + 0x278#64) 8 ∗ ptsToUninit (newInt + 0x280#64) 88) by
              have h := ptsToUninit_edges_pop_head (base := newInt + 0x278#64) (k := 0) (by omega)
              simpa [BitVec.add_assoc] using h))
          v5_ipm_do prog_steps_block
          have hNewNzF : (newInt == 0#64) = false := by simp [hnew_nz]
          rw [hNewNzF]; simp only [Bool.false_eq_true, ↓reduceIte]
          v5_ipm_do prog_steps_block
          have hNoOvf : evalOvfPred OvfPred.addU W.w64 (BitVec.ofNat 64 h) 1#64 = false := by
            simp only [evalOvfPred, decide_eq_false_iff_not, BitVec.toNat_ofNat, W.bits]
            omega
          rw [hNoOvf]; simp only [Bool.false_eq_true, ↓reduceIte]
          -- Open `c0NewPtr` root header so B5 can store `parent = newInt, parent_idx = 0`
          ipm have [hC0Par, hC0PIdx, hC0Body] consuming H94 by
            (Entails.of_eq (btreeNodeOwnKV_open_root_hdr ops.allocOps.block ops.keyHeap ops.valHeap
              c0NewPtr c0New))
          v5_ipm_do prog_steps_block
          have hEsNe0 : (BitVec.zeroExtend 32 (BitVec.ofNat 16 es.length) == 0#32) = false := by
            simp only [beq_eq_false_iff_ne]
            intro heq
            have htn := congrArg BitVec.toNat heq
            simp [BitVec.toNat_ofNat] at htn
            omega
          rw [hEsNe0]; simp only [Bool.false_eq_true, ↓reduceIte]
          v5_ipm_do prog_steps_block
          rcases val_ty_w64_exists ‹_› with ⟨w27, rfl⟩
          -- Rejoin source edge0/tail and source child0/tail, close `c0NewPtr` as child 0 of `newInt`,
          -- and release `[ab 0 + 144]` to `ptsToUninit`
          ipm have hSEdgesAll consuming [H98, H97] by (Entails.of_eq hSEdgesSplit.symm)
          ipm have hSChAll consuming [H95, H96] by (Entails.of_eq (btreeChildrenOwnKV_cons
            (block := ops.allocOps.block) (L := btreeLayout24x32)
            (keyHeap := ops.keyHeap) (valHeap := ops.valHeap)
            nodePtr 0 c0Ptr sEdgesTail c0 csTail).symm)
          ipm have hC0Attached consuming [H111, H11, hC0Body] by
            (Entails.of_eq (by
              have hc := btreeNodeOwnKV_close_child_hdr ops.allocOps.block ops.keyHeap ops.valHeap
                c0NewPtr newInt 0 c0New
              simpa [ptsToU64, ptsToU16] using hc))
          ipm update hA144Un consuming H91 by
            (ptsToU64_to_uninit (ab 0 + 128#64 + 16#64) (BitVec.ofNat 64 c0.size))
          ipm exit
          have hEsPos : 0 < es.length := by omega
          have hBud0 : BTreeCloneOpBudget ops.allocOps.canAlloc ops.allocOps.allocStep
              ops.canCloneKey ops.keyCloneStep ops.canCloneVal ops.valCloneStep
              (btreeClone24x32IntTailOps (es.drop 0) (csTail.drop 0)) b1 := by
            simpa using hBudTail b1 hAllocStep
          have hReach0 : BTreeCloneOpReach ops.allocOps.allocStep ops.keyCloneStep ops.valCloneStep
              (btreeClone24x32IntTailOps (es.take 0) (csTail.take 0)) b1 b1 := rfl
          have hDShape0 : BTreeSameShapeList ((c0 :: csTail).take 1) [c0New] :=
            ⟨hC0Shape, trivial⟩
          have hDToList0 : [c0New].map BTreeNode.toList = ((c0 :: csTail).take 1).map BTreeNode.toList := by
            simp [hC0List]
          have hAcc0 : c0.size = 0 + (((c0 :: csTail).take 1).map BTreeNode.size).sum := by simp
          have hHPlus1 : BitVec.ofNat 64 h + 1#64 = BitVec.ofNat 64 (h + 1) := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
          refine Entails.trans (sepConj_elim_right _ _) ?_
          refine Entails.trans ?_ (int_loop_ok ops cfg fuel depthBound h hRecChild hRecSub ab
            nodePtr parentPtr newInt sretPtr parentIdx? es c0 csTail sKeysBs sValsBs
            (c0Ptr :: sEdgesTail) b0 bC0 b1 hC0Reach hAllocStep hUH hCsNonRoot hSz hDepth
            hCsTailLen hSKLen hSKAll hSVLen hSVAll
            es.length 0 hEsPos (by omega) [] [] rfl (fun _ h => by cases h) rfl (fun _ h => by cases h)
            [c0NewPtr] [c0New] rfl rfl hDShape0 hDToList0 scratch hScrLen w27 c0.size hAcc0
            b1 hReach0 hBud0)
          unfold intLoopState intLoopStatic
          simp only [List.flatten_nil, List.take_zero, List.map_nil, HeapElemsOwn_nil, ptsTo_nil,
            Nat.mul_zero, Nat.add_zero, Nat.sub_zero, BitVec.add_zero, emp_sepConj,
            btreeChildrenOwnKV_cons, btreeChildrenOwnKV_nil, sepConj_emp, List.map_cons,
            List.flatten_cons, List.append_nil, sepConj_assoc]
          refine pure_sepConj_intro_left
            ⟨hab, hHLe32, hnew_nz, hnew_al, hnew_w, hs_nz, hs_al, hs_w, hcap, hSELen, hCsLen⟩ ?_
          rw [hHPlus1]
          have hEdgeTailAddr : newInt + 632#64 + 8#64 = newInt + 640#64 := by
            rw [BitVec.add_assoc]; congr 1
          rw [show newInt + BitVec.ofNat 64 (632 + 8 * 1) = newInt + 640#64 from rfl]
          dsimp only [Val.encodeLE]
          unfold ptsToU64 ptsToU16
          sep_perm

end VerifiedLibraries.RustStd.BTreeMap
