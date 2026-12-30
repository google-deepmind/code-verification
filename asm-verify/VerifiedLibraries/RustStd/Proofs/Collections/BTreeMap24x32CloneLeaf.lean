/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32CloneBase

/-!
# Leaf-Branch V5 `MidProg` Proof for `BTreeMap<K, TaggedVal32>::clone_subtree`

Proves the `height = 0` (`BTreeNode.leaf es`) case of `Clone24x32CallOk` at fuel `fuel + 1`,
assuming `Clone24x32CallOk` at fuel `fuel` for strictly smaller nesting depths (`tag = 5`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.BTreeMap

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Pure.BTree VerifiedLibraries.RustStd.Collections
open VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32CloneSubtreeDecomp

private theorem btreeNodeOwnKV_leaf_close {K V : Type}
    (block : BitVec 64 → Nat → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    {nodePtr parentPtr : BitVec 64} {parentIdx? : Option Nat}
    {es : List (K × V)} {valsBs keysBs : List (List (BitVec 8))}
    (hnz : nodePtr ≠ 0#64) (hal : nodePtr.toNat % 8 = 0) (hw : nodePtr.toNat + 632 ≤ 2 ^ 64)
    (hcap : es.length ≤ 11)
    (hklen : keysBs.length = es.length) (hka : AllLen 24 keysBs)
    (hvlen : valsBs.length = es.length) (hva : AllLen 32 valsBs) :
    (BTreeParentHdrAt btreeLayout24x32 nodePtr parentPtr parentIdx? ∗
     block nodePtr 632 ∗
     ptsTo (nodePtr + 0x168#64) .full keysBs.flatten ∗
     ptsToUninit (nodePtr + BitVec.ofNat 64 (0x168 + 24 * es.length)) (24 * (11 - es.length)) ∗
     ptsTo nodePtr .full valsBs.flatten ∗
     ptsToUninit (nodePtr + BitVec.ofNat 64 (32 * es.length)) (32 * (11 - es.length)) ∗
     ptsToU16 (nodePtr + 0x272#64) .full (BitVec.ofNat 16 es.length) ∗
     ptsToUninit (nodePtr + 0x274#64) 4 ∗
     HeapElemsOwn keyHeap keysBs (es.map Prod.fst) ∗
     HeapElemsOwn valHeap valsBs (es.map Prod.snd)) ⊢
      BTreeNodeOwnKV block btreeLayout24x32 keyHeap valHeap nodePtr parentPtr parentIdx? (.leaf es) := by
  rw [btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_leaf_raw]
  refine sepConj_mono Entails.rfl (Entails.trans ?_ (sepExists_intro _ valsBs))
  refine Entails.trans ?_ (sepExists_intro _ keysBs)
  refine pure_sepConj_intro_left ⟨hnz, hal, hw, hcap, hklen, hka, hvlen, hva⟩ ?_
  simp only [btreeLayout24x32, BTreeNodeLayout.lenPtr, BTreeNodeLayout.leafPadOwn,
    BTreeNodeLayout.padSegsOwn, BTREE_CAPACITY, BTREE_B, sepConj_emp, BitVec.add_zero,
    Nat.zero_add, show 2 * 6 - 1 = 11 from rfl]
  exact Entails.rfl

private theorem clone24x32Post_leaf_intro {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeMap24x32CloneOps K V B onExit pl)
    {nodePtr parentPtr newLeaf sretPtr : BitVec 64} {parentIdx? : Option Nat}
    {es : List (K × V)} {b0 b1 : B}
    (hnew_nz : newLeaf ≠ 0#64)
    (hReach : BTreeClone24x32Reach ops.allocOps.allocStep ops.keyCloneStep ops.valCloneStep
      b0 (.leaf es) b1) :
    (BTreeNodeOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
        nodePtr parentPtr parentIdx? (.leaf es) ∗
     ptsToU64 sretPtr .full newLeaf ∗
     ptsToU64 (sretPtr + 8#64) .full 0#64 ∗
     ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 es.length) ∗
     BTreeNodeOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
        newLeaf 0#64 none (.leaf es) ∗
     ops.allocOps.pool b1) ⊢
      clone24x32Post ops nodePtr parentPtr parentIdx? 0 (.leaf es) sretPtr b0 := by
  unfold clone24x32Post RustBTreeCloneOutAt
  simp only [BTreeNode.size_leaf]
  refine sepConj_mono Entails.rfl (Entails.trans ?_ (sepExists_intro _ newLeaf))
  refine Entails.trans ?_ (sepExists_intro _ (BTreeNode.leaf es))
  refine Entails.trans ?_ (sepExists_intro _ b1)
  refine pure_sepConj_intro_left ⟨hnew_nz, rfl, rfl, hReach⟩ ?_
  refine Entails.trans ?_ (sepConj_mono (pure_sepConj_intro_left hnew_nz Entails.rfl) Entails.rfl)
  sep_perm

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

private theorem leaf_reach_step {K V B : Type}
    {allocStep : B → Nat → B → Prop}
    {keyCloneStep : B → K → B → Prop}
    {valCloneStep : B → V → B → Prop}
    {es : List (K × V)} {i : Nat} (hi : i < es.length)
    {b1 bCur bMid bAfter : B}
    (hPre : BTreeCloneOpReach allocStep keyCloneStep valCloneStep
      (btreeClone24x32LeafEntriesOps (es.take i)) b1 bCur)
    (hK : keyCloneStep bCur (es[i]'hi).1 bMid)
    (hV : valCloneStep bMid (es[i]'hi).2 bAfter) :
    BTreeCloneOpReach allocStep keyCloneStep valCloneStep
      (btreeClone24x32LeafEntriesOps (es.take (i + 1))) b1 bAfter := by
  rw [List.take_succ_eq_append_getElem hi, btreeClone24x32LeafEntriesOps_append,
      btreeCloneOpReach_append]
  exact ⟨bCur, hPre, ⟨bMid, hK, ⟨bAfter, hV, rfl⟩⟩⟩

/-- Shared leaf-loop frame resources independent of the iteration index `i`. -/
private def leafLoopStatic {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (ab : AllocaId → BitVec 64)
    (nodePtr parentPtr newLeaf sretPtr : BitVec 64) (parentIdx? : Option Nat)
    (es : List (K × V)) : SepProp :=
  ⌜(ab 0).toNat + 192 ≤ 2 ^ 64 ∧ newLeaf ≠ 0#64 ∧ newLeaf.toNat % 8 = 0 ∧
    newLeaf.toNat + 632 ≤ 2 ^ 64 ∧ nodePtr ≠ 0#64 ∧ nodePtr.toNat % 8 = 0 ∧
    nodePtr.toNat + 632 ≤ 2 ^ 64 ∧ es.length ≤ 11⌝ ∗
  ptsToU64 (ab 0) .full sretPtr ∗
  ptsToUninit (ab 0 + 8#64) 8 ∗
  ptsToUninit (ab 0 + 70#64) 58 ∗
  ptsToUninit (ab 0 + 128#64) 24 ∗
  ptsToUninit (ab 0 + 152#64) 8 ∗
  ptsToUninit (ab 0 + 160#64) 24 ∗
  ptsToUninit (ab 0 + 184#64) 8 ∗
  ptsToUninit sretPtr 24 ∗
  BTreeParentHdrAt btreeLayout24x32 nodePtr parentPtr parentIdx? ∗
  ops.allocOps.block nodePtr 632 ∗
  ptsToUninit (nodePtr + BitVec.ofNat 64 (0x168 + 24 * es.length)) (24 * (11 - es.length)) ∗
  ptsToUninit (nodePtr + BitVec.ofNat 64 (32 * es.length)) (32 * (11 - es.length)) ∗
  ptsToU16 (nodePtr + 0x272#64) .full (BitVec.ofNat 16 es.length) ∗
  ptsToUninit (nodePtr + 0x274#64) 4 ∗
  ops.allocOps.block newLeaf 632 ∗
  ptsToU64 (newLeaf + 0x160#64) .full 0#64 ∗
  ptsToUninit (newLeaf + 0x270#64) 2 ∗
  ptsToUninit (newLeaf + 0x274#64) 4

/-- Leaf-loop state predicate at B34 header (`i < es.length`). -/
private def leafLoopState {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (ab : AllocaId → BitVec 64)
    (nodePtr parentPtr newLeaf sretPtr : BitVec 64) (parentIdx? : Option Nat)
    (es : List (K × V)) (sKeysBs sValsBs : List (List (BitVec 8)))
    (i : Nat) (dKeysBs dValsBs : List (List (BitVec 8)))
    (scratch : List (BitVec 8)) (bCur : B) : SepProp :=
  leafLoopStatic ops ab nodePtr parentPtr newLeaf sretPtr parentIdx? es ∗
  ptsToUninit (ab 0 + 16#64) 24 ∗
  ptsTo (ab 0 + 40#64) .full scratch ∗
  ptsTo (nodePtr + 0x168#64) .full sKeysBs.flatten ∗
  ptsTo nodePtr .full sValsBs.flatten ∗
  HeapElemsOwn ops.keyHeap sKeysBs (es.map Prod.fst) ∗
  HeapElemsOwn ops.valHeap sValsBs (es.map Prod.snd) ∗
  ptsTo (newLeaf + 0x168#64) .full dKeysBs.flatten ∗
  ptsToUninit (newLeaf + BitVec.ofNat 64 (0x168 + 24 * i)) (24 * (11 - i)) ∗
  ptsTo newLeaf .full dValsBs.flatten ∗
  ptsToUninit (newLeaf + BitVec.ofNat 64 (32 * i)) (32 * (11 - i)) ∗
  ptsToU16 (newLeaf + 0x272#64) .full (BitVec.ofNat 16 i) ∗
  HeapElemsOwn ops.keyHeap dKeysBs ((es.take i).map Prod.fst) ∗
  HeapElemsOwn ops.valHeap dValsBs ((es.take i).map Prod.snd) ∗
  ops.allocOps.pool bCur

private def leafWpRet {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (ab : AllocaId → BitVec 64)
    (nodePtr parentPtr sretPtr : BitVec 64) (parentIdx? : Option Nat)
    (es : List (K × V)) (b0 : B) : List Val → SepProp :=
  fun rets =>
    |==> (midAllocaRes arm64V4Arch.logic btreeMap24x32CloneSubtree_l2.allocas ab ∗
      ⌜rets = []⌝ ∗ clone24x32Post ops nodePtr parentPtr parentIdx? 0 (.leaf es) sretPtr b0)

/-- Shared join block B50 → B51 → (B34 loop back or B52 → B53 exit). -/
private theorem leaf_iter_join_b50 {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (cfg : Arm64CallCfg) (fuel : Nat) (ab : AllocaId → BitVec 64)
    (nodePtr parentPtr newLeaf sretPtr : BitVec 64) (parentIdx? : Option Nat)
    (es : List (K × V)) (sKeysBs sValsBs : List (List (BitVec 8)))
    (b0 b1 : B) (hAllocStep : ops.allocOps.allocStep b0 632 b1)
    (hSKLen : sKeysBs.length = es.length) (hSKAll : AllLen 24 sKeysBs)
    (hSVLen : sValsBs.length = es.length) (hSVAll : AllLen 32 sValsBs)
    (i : Nat) (hi : i < es.length)
    (dKeysBs dValsBs : List (List (BitVec 8)))
    (hDKLen : dKeysBs.length = i) (hDKAll : AllLen 24 dKeysBs)
    (hDVLen : dValsBs.length = i) (hDVAll : AllLen 32 dValsBs)
    (newKeyBs : List (BitVec 8)) (hNKLen : newKeyBs.length = 24)
    (scratch' : List (BitVec 8)) (hScrLen' : scratch'.length = 30)
    (tag : BitVec 8) (w27' : BitVec 64) (bAfter : B)
    (hReachNext : BTreeCloneOpReach ops.allocOps.allocStep ops.keyCloneStep ops.valCloneStep
      (btreeClone24x32LeafEntriesOps (es.take (i + 1))) b1 bAfter)
    (hBudNext : BTreeCloneOpBudget ops.allocOps.canAlloc ops.allocOps.allocStep
      ops.canCloneKey ops.keyCloneStep ops.canCloneVal ops.valCloneStep
      (btreeClone24x32LeafEntriesOps (es.drop (i + 1))) bAfter)
    (hLoopCont : ∀ (_hNext : i + 1 < es.length)
      (dKeys' dVals' : List (List (BitVec 8))) (scr : List (BitVec 8)) (w : BitVec 64) (b' : B),
      dKeys'.length = i + 1 → AllLen 24 dKeys' →
      dVals'.length = i + 1 → AllLen 32 dVals' →
      scr.length = 30 →
      BTreeCloneOpReach ops.allocOps.allocStep ops.keyCloneStep ops.valCloneStep
        (btreeClone24x32LeafEntriesOps (es.take (i + 1))) b1 b' →
      BTreeCloneOpBudget ops.allocOps.canAlloc ops.allocOps.allocStep
        ops.canCloneKey ops.keyCloneStep ops.canCloneVal ops.valCloneStep
        (btreeClone24x32LeafEntriesOps (es.drop (i + 1))) b' →
      leafLoopState ops ab nodePtr parentPtr newLeaf sretPtr parentIdx? es sKeysBs sValsBs
        (i + 1) dKeys' dVals' scr b' ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased clone24x32Prog (clone24x32Ext ops) cfg
          (fun o _ => onExit o) fuel) .erased (clone24x32Ext ops) cfg
          btreeMap24x32CloneSubtree_l2 ab
          (leafWpRet ops ab nodePtr parentPtr sretPtr parentIdx? es b0)
          (leafWpRet ops ab nodePtr parentPtr sretPtr parentIdx? es b0)
          (fun o _ => onExit o) 34
          [.int .w64 nodePtr, .int .w64 (newLeaf + 360#64), .int .w64 (ab 0 + 192#64),
           .int .w64 (BitVec.ofNat 64 (i + 1)), .int .w64 newLeaf, .int .w64 (ab 0 + 40#64),
           .int .w64 (nodePtr + BitVec.ofNat 64 (360 + 24 * (i + 1))),
           .int .w64 (nodePtr + BitVec.ofNat 64 (16 + 32 * (i + 1))),
           .int .w64 24#64, .int .w64 w]) :
    (leafLoopStatic ops ab nodePtr parentPtr newLeaf sretPtr parentIdx? es ∗
     ptsTo (ab 0 + 16#64) .full newKeyBs ∗
     ops.keyHeap newKeyBs (es[i]'hi).1 ∗
     ops.valHeap (tag :: w27'.truncate 8 :: scratch') (es[i]'hi).2 ∗
     ptsTo (ab 0 + 40#64) .full scratch' ∗
     ptsTo (nodePtr + 0x168#64) .full sKeysBs.flatten ∗
     ptsTo nodePtr .full sValsBs.flatten ∗
     HeapElemsOwn ops.keyHeap sKeysBs (es.map Prod.fst) ∗
     HeapElemsOwn ops.valHeap sValsBs (es.map Prod.snd) ∗
     ptsTo (newLeaf + 0x168#64) .full dKeysBs.flatten ∗
     ptsToUninit (newLeaf + BitVec.ofNat 64 (0x168 + 24 * i)) (24 * (11 - i)) ∗
     ptsTo newLeaf .full dValsBs.flatten ∗
     ptsToUninit (newLeaf + BitVec.ofNat 64 (32 * i)) (32 * (11 - i)) ∗
     ptsToU16 (newLeaf + 0x272#64) .full (BitVec.ofNat 16 i) ∗
     HeapElemsOwn ops.keyHeap dKeysBs ((es.take i).map Prod.fst) ∗
     HeapElemsOwn ops.valHeap dValsBs ((es.take i).map Prod.snd) ∗
     ops.allocOps.pool bAfter) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased clone24x32Prog (clone24x32Ext ops) cfg
        (fun o _ => onExit o) fuel) .erased (clone24x32Ext ops) cfg
        btreeMap24x32CloneSubtree_l2 ab
        (leafWpRet ops ab nodePtr parentPtr sretPtr parentIdx? es b0)
        (leafWpRet ops ab nodePtr parentPtr sretPtr parentIdx? es b0)
        (fun o _ => onExit o) 50
        [.int .w64 nodePtr,
         .int .w64 (newLeaf + 360#64),
         .int .w64 (ab 0 + 192#64),
         .int .w64 (BitVec.ofNat 64 i),
         .int .w64 newLeaf,
         .int .w64 (ab 0 + 40#64),
         .int .w64 (nodePtr + BitVec.ofNat 64 (360 + 24 * i)),
         .int .w64 (nodePtr + BitVec.ofNat 64 (16 + 32 * i)),
         .int .w64 24#64,
         .int .w64 w27',
         .int .w64 (BitVec.zeroExtend 64 tag)] := by
  unfold leafLoopStatic
  ipm enter as [[pure hStP, hA0, hA8, hA70, hA128, hA152, hA160, hA184, hOut,
    hSHdr, hSBlk, hSKeysUn, hSValsUn, hSLen, hSPad, hNBlk, hNPar, hNPIdx, hNPad],
    hNKMem, hNKHeap, hNVHeap, hScr, hSKeys, hSVals, hSKH, hSVH,
    hDKeys, hDKeysUn, hDVals, hDValsUn, hDLen, hDKH, hDVH, hPool]
  rcases hStP with ⟨hab, hnew_nz, hnew_al, hnew_w, hs_nz, hs_al, hs_w, hcap⟩
  -- B50: check dstLen < 11
  v5_ipm_do prog_steps_block
  have hgeFalse : (11#32).ule (BitVec.zeroExtend 32 (BitVec.ofNat 16 i)) = false := by
    have h1 : (BitVec.zeroExtend 32 (BitVec.ofNat 16 i)).toNat = i := by
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    simp [BitVec.ule, h1]; omega
  rw [hgeFalse]; simp only [Bool.false_eq_true, ↓reduceIte]
  -- Prepare dst key slot, key temp buffer, scratch lo16, dst val unaligned split
  ipm have [hNKLo, hNKHi] consuming hNKMem by
    (Entails.of_eq (ptsTo_24_split_v128_u64 hNKLen))
  have hDKeyUnSplit : ptsToUninit (newLeaf + BitVec.ofNat 64 (0x168 + 24 * i)) (24 * (11 - i)) =
      (ptsToUninit (newLeaf + BitVec.ofNat 64 (0x168 + 24 * i)) 24 ∗
       ptsToUninit (newLeaf + BitVec.ofNat 64 (0x168 + 24 * (i + 1))) (24 * (11 - (i + 1)))) := by
    rw [show 24 * (11 - i) = 24 + 24 * (11 - (i + 1)) by omega,
        ptsToUninit_split _ 24 _ (by omega), BitVec.add_assoc,
        show BitVec.ofNat 64 (0x168 + 24 * i) + BitVec.ofNat 64 24 =
          BitVec.ofNat 64 (0x168 + 24 * (i + 1)) by
          rw [← BitVec.ofNat_add]; congr 1]
  ipm have [hDKeyIUn, hDKeysUnRest] consuming hDKeysUn by (Entails.of_eq hDKeyUnSplit)
  ipm have [hDKeyILo, hDKeyIHi] consuming hDKeyIUn by
    (Entails.of_eq (ptsToUninit_24_split_v128_u64 _))
  have hDValUnSplit : ptsToUninit (newLeaf + BitVec.ofNat 64 (32 * i)) (32 * (11 - i)) =
      (ptsToUninit (newLeaf + BitVec.ofNat 64 (32 * i)) 32 ∗
       ptsToUninit (newLeaf + BitVec.ofNat 64 (32 * (i + 1))) (32 * (11 - (i + 1)))) := by
    rw [show 32 * (11 - i) = 32 + 32 * (11 - (i + 1)) by omega,
        ptsToUninit_split _ 32 _ (by omega), BitVec.add_assoc,
        show BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 32 =
          BitVec.ofNat 64 (32 * (i + 1)) by
          rw [← BitVec.ofNat_add]; congr 1]
  ipm have [hDValIUn, hDValsUnRest] consuming hDValsUn by (Entails.of_eq hDValUnSplit)
  ipm have [hDVal01, hDVal2, hDVal18] consuming hDValIUn by
    (Entails.of_eq (dstVal32_split_u16_unaligned _))
  ipm have [hScrLo, hScrRest] consuming hScr by
    (Entails.of_eq (scratch30_split_lo16 hScrLen'))
  -- Rewrite `BitVec.zeroExtend 64 (BitVec.ofNat 16 i)` -> `BitVec.ofNat 64 i`
  have hz64 : BitVec.zeroExtend 64 (BitVec.ofNat 16 i) = BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have h16 : i < 2 ^ 16 := by omega
    have h64 : i < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt h16, Nat.mod_eq_of_lt h64]
  rw [hz64]
  v5_ipm_do prog_steps_block
  ipm have hDLenRaw consuming H by Entails.rfl
  -- Normalize key & value slot addresses and updated length in B51
  have hti32 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 i)) = BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hkeyAddr :
      newLeaf + 360#64 + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 i)) * 24#64 =
        newLeaf + BitVec.ofNat 64 (0x168 + 24 * i) := by
    rw [hti32, BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    have h1 : 360 % 2 ^ 64 = 360 := by decide
    have h2 : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
    have h3 : 24 % 2 ^ 64 = 24 := by decide
    have h4 : (i * 24) % 2 ^ 64 = i * 24 := Nat.mod_eq_of_lt (by omega)
    have h5 : (360 + i * 24) % 2 ^ 64 = 360 + i * 24 := Nat.mod_eq_of_lt (by omega)
    have h6 : (0x168 + 24 * i) % 2 ^ 64 = 0x168 + 24 * i := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2, h3, h4, h5, h6]; omega
  have hvalAddr : newLeaf + BitVec.ofNat 64 i <<< 5 = newLeaf + BitVec.ofNat 64 (32 * i) := by
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  rw [hkeyAddr, hvalAddr]
  v5_ipm_do prog_steps_block
  -- Re-split scratch for hi16 load at `ab 0 + 54` and prep `dstVal + 16`
  ipm have hScrWhole consuming [hScrLo, hScrRest] by
    (Entails.of_eq (scratch30_split_lo16 hScrLen').symm)
  have hScrHiSplit : ptsTo (ab 0 + 40#64) .full scratch' =
      (ptsTo (ab 0 + 40#64) .full (scratch'.take 14) ∗
       ptsToU128 (ab 0 + 54#64) .full (AsmCore.word128OfBytesLE scratch' 14)) := by
    rw [scratch30_split_hi16 hScrLen', show ab 0 + 40#64 + 14#64 = ab 0 + 54#64 by bv_omega]
  ipm have [hScrPre14, hScrHi] consuming hScrWhole by (Entails.of_eq hScrHiSplit)
  ipm update [hDVal2_14, hDVal16] consuming [H, hDVal18] by
    (dstVal32_prep_hi16 (newLeaf + BitVec.ofNat 64 (32 * i)) (AsmCore.word128OfBytesLE scratch' 0))
  ipm update hA16Un consuming [hNKLo, hNKHi] by
    (ptsTo_24_bupd_uninit (ab 0 + 16#64) (AsmCore.word128OfBytesLE newKeyBs 0)
      (AsmCore.word64OfBytesLE newKeyBs 16))
  have hDKeyIJoin :
      (ptsTo (newLeaf + BitVec.ofNat 64 (0x168 + 24 * i)) .full
          (AsmCore.leBytes128 (AsmCore.word128OfBytesLE newKeyBs 0)) ∗
       ptsTo (newLeaf + BitVec.ofNat 64 (0x168 + 24 * i) + 16#64) .full
          (AsmCore.leBytes64 (AsmCore.word64OfBytesLE newKeyBs 16))) =
        ptsTo (newLeaf + BitVec.ofNat 64 (0x168 + 24 * i)) .full newKeyBs :=
    (ptsTo_24_split_v128_u64 hNKLen).symm
  ipm have hDKeyI consuming [H11, H1] by (Entails.of_eq hDKeyIJoin)
  v5_ipm_do prog_steps_block
  -- Rejoin scratch, join new key & val slots into dKeysBs / dValsBs
  ipm have hScrWhole2 consuming [hScrPre14, hScrHi] by (Entails.of_eq hScrHiSplit.symm)
  have hDKeysJoin :
      (ptsTo (newLeaf + 0x168#64) .full dKeysBs.flatten ∗
       ptsTo (newLeaf + BitVec.ofNat 64 (0x168 + 24 * i)) .full newKeyBs) =
        ptsTo (newLeaf + 0x168#64) .full (dKeysBs ++ [newKeyBs]).flatten := by
    have hfl : dKeysBs.flatten.length = 24 * i := by
      rw [allLen_flatten_length hDKAll, hDKLen]
    rw [List.flatten_append, List.flatten_singleton, ptsTo_append (by rw [hfl, hNKLen]; omega),
        hfl, BitVec.add_assoc,
        show 0x168#64 + BitVec.ofNat 64 (24 * i) = BitVec.ofNat 64 (0x168 + 24 * i) by
          rw [← BitVec.ofNat_add]]
  ipm have hDKeys' consuming [hDKeys, hDKeyI] by (Entails.of_eq hDKeysJoin)
  ipm have hDValI consuming [H1, hDVal2_14, H] by
    (Entails.of_eq (dstVal32_join_u16 hScrLen' tag (w27'.truncate 8)))
  have hDValsJoin :
      (ptsTo newLeaf .full dValsBs.flatten ∗
       ptsTo (newLeaf + BitVec.ofNat 64 (32 * i)) .full (tag :: w27'.truncate 8 :: scratch')) =
        ptsTo newLeaf .full (dValsBs ++ [tag :: w27'.truncate 8 :: scratch']).flatten := by
    have hfl : dValsBs.flatten.length = 32 * i := by
      rw [allLen_flatten_length hDVAll, hDVLen]
    rw [List.flatten_append, List.flatten_singleton, ptsTo_append (by simp [hfl, hScrLen']; omega),
        hfl]
  ipm have hDVals' consuming [hDVals, hDValI] by (Entails.of_eq hDValsJoin)
  have hLenNext :
      BitVec.truncate 16 (BitVec.truncate 32 (BitVec.ofNat 64 i) + 1#32) =
        BitVec.ofNat 16 (i + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hDLen' :
      ptsTo (newLeaf + 626#64) .full
          (AsmCore.leBytes16 (BitVec.truncate 16 (BitVec.truncate 32 (BitVec.ofNat 64 i) + 1#32))) =
        ptsToU16 (newLeaf + 0x272#64) .full (BitVec.ofNat 16 (i + 1)) := by
    rw [hLenNext]; rfl
  ipm have hDLenNext consuming hDLenRaw by (Entails.of_eq hDLen')
  have hDKHJoin :
      (HeapElemsOwn ops.keyHeap dKeysBs ((es.take i).map Prod.fst) ∗
       ops.keyHeap newKeyBs (es[i]'hi).1) =
        HeapElemsOwn ops.keyHeap (dKeysBs ++ [newKeyBs]) ((es.take (i + 1)).map Prod.fst) := by
    rw [List.take_succ_eq_append_getElem hi, List.map_append, List.map_singleton,
        HeapElemsOwn_append _ _ _ _ _ (by simp [hDKLen]; omega)]
    simp
  ipm have hDKH' consuming [hDKH, hNKHeap] by (Entails.of_eq hDKHJoin)
  have hDVHJoin :
      (HeapElemsOwn ops.valHeap dValsBs ((es.take i).map Prod.snd) ∗
       ops.valHeap (tag :: w27'.truncate 8 :: scratch') (es[i]'hi).2) =
        HeapElemsOwn ops.valHeap (dValsBs ++ [tag :: w27'.truncate 8 :: scratch'])
          ((es.take (i + 1)).map Prod.snd) := by
    rw [List.take_succ_eq_append_getElem hi, List.map_append, List.map_singleton,
        HeapElemsOwn_append _ _ _ _ _ (by simp [hDVLen]; omega)]
    simp
  ipm have hDVH' consuming [hDVH, hNVHeap] by (Entails.of_eq hDVHJoin)
  -- Split on `i + 1 < es.length` vs `i + 1 = es.length`
  have hCmpVal :
      (BitVec.ofNat 64 i + 1#64).ult (BitVec.zeroExtend 64 (BitVec.ofNat 16 es.length)) =
        decide (i + 1 < es.length) := by
    have h1 : (BitVec.ofNat 64 i + 1#64).toNat = i + 1 := by
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have h2 : (BitVec.zeroExtend 64 (BitVec.ofNat 16 es.length)).toNat = es.length := by
      simp [BitVec.toNat_ofNat]; omega
    simp [BitVec.ult, h1, h2]
  rw [hCmpVal]
  by_cases hNext : i + 1 < es.length
  · simp only [hNext, decide_true, ↓reduceIte]
    have hI1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
      rw [← BitVec.ofNat_add]
    have hK24 : nodePtr + BitVec.ofNat 64 (360 + 24 * i) + 24#64 =
        nodePtr + BitVec.ofNat 64 (360 + 24 * (i + 1)) := by
      rw [BitVec.add_assoc, show BitVec.ofNat 64 (360 + 24 * i) + 24#64 =
        BitVec.ofNat 64 (360 + 24 * (i + 1)) by rw [← BitVec.ofNat_add]; congr 1]
    have hV32 : nodePtr + BitVec.ofNat 64 (16 + 32 * i) + 32#64 =
        nodePtr + BitVec.ofNat 64 (16 + 32 * (i + 1)) := by
      rw [BitVec.add_assoc, show BitVec.ofNat 64 (16 + 32 * i) + 32#64 =
        BitVec.ofNat 64 (16 + 32 * (i + 1)) by rw [← BitVec.ofNat_add]; congr 1]
    rw [hI1, hK24, hV32]
    ipm exit
    refine Entails.trans ?_ (hLoopCont hNext (dKeysBs ++ [newKeyBs])
      (dValsBs ++ [tag :: w27'.truncate 8 :: scratch']) scratch' w27' bAfter
      (by simp [hDKLen]) (allLen_append_singleton hDKAll hNKLen)
      (by simp [hDVLen]) (allLen_append_singleton hDVAll (by simp [hScrLen']))
      hScrLen' hReachNext hBudNext)
    unfold leafLoopState leafLoopStatic
    simp only [sepConj_assoc]
    refine pure_sepConj_intro_left ⟨hab, hnew_nz, hnew_al, hnew_w, hs_nz, hs_al, hs_w, hcap⟩ ?_
    sep_perm
  · simp only [hNext, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hEqLen : i + 1 = es.length := by omega
    -- B52: store sretPtr[0] = newLeaf, sretPtr[8] = 0, sretPtr[16] = es.length
    have hOutSplit : ptsToUninit sretPtr 24 =
        (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗ ptsToUninit (sretPtr + 16#64) 8) :=
      ptsToUninit_24_split_8_8_8 sretPtr
    ipm have [hOut0, hOut8, hOut16] consuming hOut by (Entails.of_eq hOutSplit)
    v5_ipm_do prog_steps_block
    v5_ipm_do prog_steps_block
    -- B53 is `Term.ret []`, goal is now `leafWpRet ... []` (`|==> ...`)
    unfold leafWpRet
    ipm update hA0Un consuming hA0 by (ptsToU64_to_uninit (ab 0) sretPtr)
    ipm update hA40Un consuming hScrWhole2 by
      (spatial_ptsTo_bupd_uninit_0 Entails.rfl hScrLen' rfl)
    have hDKeysTake : (es.take (i + 1)) = es := by rw [hEqLen, List.take_length]
    have hReachAll : BTreeClone24x32Reach ops.allocOps.allocStep ops.keyCloneStep ops.valCloneStep
        b0 (.leaf es) bAfter := by
      rw [BTreeClone24x32Reach, btreeClone24x32Ops_leaf, BTreeCloneOpReach]
      refine ⟨b1, hAllocStep, ?_⟩
      simpa [hDKeysTake] using hReachNext
    have hSrcNode :
        (BTreeParentHdrAt btreeLayout24x32 nodePtr parentPtr parentIdx? ∗
         ops.allocOps.block nodePtr 632 ∗
         ptsTo (nodePtr + 0x168#64) .full sKeysBs.flatten ∗
         ptsToUninit (nodePtr + BitVec.ofNat 64 (0x168 + 24 * es.length)) (24 * (11 - es.length)) ∗
         ptsTo nodePtr .full sValsBs.flatten ∗
         ptsToUninit (nodePtr + BitVec.ofNat 64 (32 * es.length)) (32 * (11 - es.length)) ∗
         ptsToU16 (nodePtr + 0x272#64) .full (BitVec.ofNat 16 es.length) ∗
         ptsToUninit (nodePtr + 0x274#64) 4 ∗
         HeapElemsOwn ops.keyHeap sKeysBs (es.map Prod.fst) ∗
         HeapElemsOwn ops.valHeap sValsBs (es.map Prod.snd)) ⊢
          BTreeNodeOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
            nodePtr parentPtr parentIdx? (.leaf es) :=
      btreeNodeOwnKV_leaf_close ops.allocOps.block ops.keyHeap ops.valHeap
        hs_nz hs_al hs_w hcap hSKLen hSKAll hSVLen hSVAll
    ipm have hSrcClosed consuming [hSHdr, hSBlk, hSKeys, hSKeysUn, hSVals, hSValsUn, hSLen, hSPad,
        hSKH, hSVH] by hSrcNode
    have hNewHdr :
        (ptsToU64 (newLeaf + 0x160#64) .full 0#64 ∗ ptsToUninit (newLeaf + 0x270#64) 2) =
          BTreeParentHdrAt btreeLayout24x32 newLeaf 0#64 none := rfl
    ipm have hNewHdrClosed consuming [hNPar, hNPIdx] by (Entails.of_eq hNewHdr)
    have hNewNode :
        (BTreeParentHdrAt btreeLayout24x32 newLeaf 0#64 none ∗
         ops.allocOps.block newLeaf 632 ∗
         ptsTo (newLeaf + 0x168#64) .full (dKeysBs ++ [newKeyBs]).flatten ∗
         ptsToUninit (newLeaf + BitVec.ofNat 64 (0x168 + 24 * (i + 1))) (24 * (11 - (i + 1))) ∗
         ptsTo newLeaf .full (dValsBs ++ [tag :: w27'.truncate 8 :: scratch']).flatten ∗
         ptsToUninit (newLeaf + BitVec.ofNat 64 (32 * (i + 1))) (32 * (11 - (i + 1))) ∗
         ptsToU16 (newLeaf + 0x272#64) .full (BitVec.ofNat 16 (i + 1)) ∗
         ptsToUninit (newLeaf + 0x274#64) 4 ∗
         HeapElemsOwn ops.keyHeap (dKeysBs ++ [newKeyBs]) ((es.take (i + 1)).map Prod.fst) ∗
         HeapElemsOwn ops.valHeap (dValsBs ++ [tag :: w27'.truncate 8 :: scratch'])
           ((es.take (i + 1)).map Prod.snd)) ⊢
          BTreeNodeOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
            newLeaf 0#64 none (.leaf es) := by
      rw [hDKeysTake, hEqLen]
      exact btreeNodeOwnKV_leaf_close ops.allocOps.block ops.keyHeap ops.valHeap
        hnew_nz hnew_al hnew_w hcap (by simp [hDKLen, hEqLen])
        (allLen_append_singleton hDKAll hNKLen)
        (by simp [hDVLen, hEqLen])
        (allLen_append_singleton hDVAll (by simp [hScrLen']))
    ipm have hNewClosed consuming [hNewHdrClosed, hNBlk, hDKeys', hDKeysUnRest, hDVals',
        hDValsUnRest, hDLenNext, hNPad, hDKH', hDVH'] by hNewNode
    have hI1Eq : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 es.length := by
      rw [← hEqLen, ← BitVec.ofNat_add]
    ipm exit
    have hRet :
        (ptsTo (sretPtr + 16#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 i + 1#64)) ∗
         ptsTo (sretPtr + 8#64) .full (AsmCore.leBytes64 0#64) ∗
         ptsTo sretPtr .full (AsmCore.leBytes64 newLeaf) ∗
         BTreeNodeOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
           nodePtr parentPtr parentIdx? (.leaf es) ∗
         BTreeNodeOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
           newLeaf 0#64 none (.leaf es) ∗
         ops.allocOps.pool bAfter) ⊢
          clone24x32Post ops nodePtr parentPtr parentIdx? 0 (.leaf es) sretPtr b0 := by
      rw [hI1Eq]
      refine Entails.trans ?_ (clone24x32Post_leaf_intro ops hnew_nz hReachAll)
      unfold ptsToU64; sep_perm
    prog_reclaim
    dsimp only [Val.encodeLE]
    exact Entails.trans (sepConj_elim_right _ _) (Entails.trans (by sep_perm) hRet)

/-- Shared `tag = 5` tail: B48 (`ldur q0/x8` from `ab 0 + 160`, copy to `ab 0 + 128`) →
    B49 (copy to `ab 0 + 46/62`) → B50. Reclaims `ab 0 + 160` and `ab 0 + 128` to uninit. -/
private theorem leaf_tag5_b48_tail {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (cfg : Arm64CallCfg) (fuel : Nat) (ab : AllocaId → BitVec 64)
    (nodePtr parentPtr newLeaf sretPtr : BitVec 64) (parentIdx? : Option Nat)
    (es : List (K × V)) (b0 : B)
    (i : Nat) (w27 : BitVec 64)
    (scratch : List (BitVec 8)) (hScrLen : scratch.length = 30)
    (q0 : BitVec 128) (x8 : BitVec 64) (F : SepProp)
    (hB50 :
      (ptsToUninit (ab 0 + 160#64) 24 ∗
       ptsToUninit (ab 0 + 128#64) 24 ∗
       ptsTo (ab 0 + 40#64) .full (scratch.take 6 ++ AsmCore.leBytes128 q0 ++ AsmCore.leBytes64 x8) ∗
       F) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased clone24x32Prog (clone24x32Ext ops) cfg
          (fun o _ => onExit o) fuel) .erased (clone24x32Ext ops) cfg
          btreeMap24x32CloneSubtree_l2 ab
          (leafWpRet ops ab nodePtr parentPtr sretPtr parentIdx? es b0)
          (leafWpRet ops ab nodePtr parentPtr sretPtr parentIdx? es b0)
          (fun o _ => onExit o) 50
          [.int .w64 nodePtr, .int .w64 (newLeaf + 360#64), .int .w64 (ab 0 + 192#64),
           .int .w64 (BitVec.ofNat 64 i), .int .w64 newLeaf, .int .w64 (ab 0 + 40#64),
           .int .w64 (nodePtr + BitVec.ofNat 64 (360 + 24 * i)),
           .int .w64 (nodePtr + BitVec.ofNat 64 (16 + 32 * i)),
           .int .w64 24#64, .int .w64 w27, .int .w64 (BitVec.zeroExtend 64 5#8)]) :
    (ptsToU128 (ab 0 + 160#64) .full q0 ∗
     ptsToU64 (ab 0 + 160#64 + 16#64) .full x8 ∗
     ptsToUninit (ab 0 + 128#64) 24 ∗
     ptsTo (ab 0 + 40#64) .full scratch ∗
     F) ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased clone24x32Prog (clone24x32Ext ops) cfg
        (fun o _ => onExit o) fuel) .erased (clone24x32Ext ops) cfg
        btreeMap24x32CloneSubtree_l2 ab
        (leafWpRet ops ab nodePtr parentPtr sretPtr parentIdx? es b0)
        (leafWpRet ops ab nodePtr parentPtr sretPtr parentIdx? es b0)
        (fun o _ => onExit o) 48
        [.int .w64 nodePtr, .int .w64 (newLeaf + 360#64), .int .w64 (ab 0 + 192#64),
         .int .w64 (BitVec.ofNat 64 i), .int .w64 newLeaf, .int .w64 (ab 0 + 40#64),
         .int .w64 (nodePtr + BitVec.ofNat 64 (360 + 24 * i)),
         .int .w64 (nodePtr + BitVec.ofNat 64 (16 + 32 * i)),
         .int .w64 24#64, .int .w64 w27, .int .w64 (BitVec.zeroExtend 64 5#8)] := by
  ipm enter as [hA160Lo, hA160Hi, hA128, hScr, hF]
  ipm have [hA128Lo, hA128Hi] consuming hA128 by
    (Entails.of_eq (ptsToUninit_24_split_v128_u64 (ab 0 + 128#64)))
  -- Step B48: ldur q0, [ab 0 + 160]; ldur x8, [ab 0 + 176]; stur q0, [ab 0 + 128]; stur x8, [ab 0 + 144]
  v5_ipm_do prog_steps_block
  -- Now at B49: split scratch to write q0 @ +6 and x8 @ +22, and reclaim ab 0 + 160 & ab 0 + 128
  v5_ipm_do prog_steps_block
  ipm update [hScrPre6, hScrMid16, hScrPost8] consuming hScr by (scratch30_split_6_24_uninit hScrLen)
  ipm update hA160Un consuming [hA160Lo, hA160Hi] by (ptsTo_24_bupd_uninit (ab 0 + 160#64) q0 x8)
  ipm update hA128Un consuming [H1, H] by (ptsTo_24_bupd_uninit (ab 0 + 128#64) q0 x8)
  v5_ipm_do prog_steps_block
  ipm have hScr' consuming [hScrPre6, H1, H] by
    (Entails.of_eq (scratch30_join_write24 hScrLen q0 x8))
  ipm exit
  exact Entails.trans (sepConj_elim_right _ _) (Entails.trans (by sep_perm) hB50)

/-- Single iteration of the leaf entry-cloning loop (B34..B49 → B50). -/
private theorem leaf_loop_step {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (cfg : Arm64CallCfg) (fuel depthBound : Nat)
    (hRec : ∀ (subD subH : Nat) (subPtr subPar : BitVec 64) (subIdx? : Option Nat)
      (subNode : BTreeNode K V) (subSret : BitVec 64) (subB : B),
      subD < depthBound →
      Clone24x32CallOk ops cfg fuel subD subH subPtr subPar subIdx? subNode subSret subB)
    (ab : AllocaId → BitVec 64)
    (nodePtr parentPtr newLeaf sretPtr : BitVec 64) (parentIdx? : Option Nat)
    (es : List (K × V)) (sKeysBs sValsBs : List (List (BitVec 8)))
    (b0 b1 : B) (hAllocStep : ops.allocOps.allocStep b0 632 b1)
    (hDepth : ∀ p ∈ (BTreeNode.leaf es).toList, ops.valDepth p.2 ≤ depthBound)
    (hSKLen : sKeysBs.length = es.length) (hSKAll : AllLen 24 sKeysBs)
    (hSVLen : sValsBs.length = es.length) (hSVAll : AllLen 32 sValsBs)
    (i : Nat) (hi : i < es.length)
    (dKeysBs dValsBs : List (List (BitVec 8)))
    (hDKLen : dKeysBs.length = i) (hDKAll : AllLen 24 dKeysBs)
    (hDVLen : dValsBs.length = i) (hDVAll : AllLen 32 dValsBs)
    (scratch : List (BitVec 8)) (hScrLen : scratch.length = 30)
    (w27 : BitVec 64) (bCur : B)
    (hReachCur : BTreeCloneOpReach ops.allocOps.allocStep ops.keyCloneStep ops.valCloneStep
      (btreeClone24x32LeafEntriesOps (es.take i)) b1 bCur)
    (hBudCur : BTreeCloneOpBudget ops.allocOps.canAlloc ops.allocOps.allocStep
      ops.canCloneKey ops.keyCloneStep ops.canCloneVal ops.valCloneStep
      (btreeClone24x32LeafEntriesOps (es.drop i)) bCur)
    (hLoopCont : ∀ (_hNext : i + 1 < es.length)
      (dKeys' dVals' : List (List (BitVec 8))) (scr : List (BitVec 8)) (w : BitVec 64) (b' : B),
      dKeys'.length = i + 1 → AllLen 24 dKeys' →
      dVals'.length = i + 1 → AllLen 32 dVals' →
      scr.length = 30 →
      BTreeCloneOpReach ops.allocOps.allocStep ops.keyCloneStep ops.valCloneStep
        (btreeClone24x32LeafEntriesOps (es.take (i + 1))) b1 b' →
      BTreeCloneOpBudget ops.allocOps.canAlloc ops.allocOps.allocStep
        ops.canCloneKey ops.keyCloneStep ops.canCloneVal ops.valCloneStep
        (btreeClone24x32LeafEntriesOps (es.drop (i + 1))) b' →
      leafLoopState ops ab nodePtr parentPtr newLeaf sretPtr parentIdx? es sKeysBs sValsBs
        (i + 1) dKeys' dVals' scr b' ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased clone24x32Prog (clone24x32Ext ops) cfg
          (fun o _ => onExit o) fuel) .erased (clone24x32Ext ops) cfg
          btreeMap24x32CloneSubtree_l2 ab
          (leafWpRet ops ab nodePtr parentPtr sretPtr parentIdx? es b0)
          (leafWpRet ops ab nodePtr parentPtr sretPtr parentIdx? es b0)
          (fun o _ => onExit o) 34
          [.int .w64 nodePtr, .int .w64 (newLeaf + 360#64), .int .w64 (ab 0 + 192#64),
           .int .w64 (BitVec.ofNat 64 (i + 1)), .int .w64 newLeaf, .int .w64 (ab 0 + 40#64),
           .int .w64 (nodePtr + BitVec.ofNat 64 (360 + 24 * (i + 1))),
           .int .w64 (nodePtr + BitVec.ofNat 64 (16 + 32 * (i + 1))),
           .int .w64 24#64, .int .w64 w]) :
    leafLoopState ops ab nodePtr parentPtr newLeaf sretPtr parentIdx? es sKeysBs sValsBs
      i dKeysBs dValsBs scratch bCur ⊢
      wpBlockTerm (progArchN arm64V4Arch .erased clone24x32Prog (clone24x32Ext ops) cfg
        (fun o _ => onExit o) fuel) .erased (clone24x32Ext ops) cfg
        btreeMap24x32CloneSubtree_l2 ab
        (leafWpRet ops ab nodePtr parentPtr sretPtr parentIdx? es b0)
        (leafWpRet ops ab nodePtr parentPtr sretPtr parentIdx? es b0)
        (fun o _ => onExit o) 34
        [.int .w64 nodePtr, .int .w64 (newLeaf + 360#64), .int .w64 (ab 0 + 192#64),
         .int .w64 (BitVec.ofNat 64 i), .int .w64 newLeaf, .int .w64 (ab 0 + 40#64),
         .int .w64 (nodePtr + BitVec.ofNat 64 (360 + 24 * i)),
         .int .w64 (nodePtr + BitVec.ofNat 64 (16 + 32 * i)),
         .int .w64 24#64, .int .w64 w27] := by
  unfold leafLoopState leafLoopStatic
  ipm enter as [[pure hStP, hA0, hA8, hA70, hA128, hA152, hA160, hA184, hOut,
    hSHdr, hSBlk, hSKeysUn, hSValsUn, hSLen, hSPad, hNBlk, hNPar, hNPIdx, hNPad],
    hA16, hScr, hSKeys, hSVals, hSKH, hSVH,
    hDKeys, hDKeysUn, hDVals, hDValsUn, hDLen, hDKH, hDVH, hPool]
  rcases hStP with ⟨hab, hnew_nz, hnew_al, hnew_w, hs_nz, hs_al, hs_w, hcap⟩
  -- Unpack current entry budget: key clone then value clone
  have hDropEq : es.drop i = (es[i]'hi) :: es.drop (i + 1) := List.drop_eq_getElem_cons hi
  rw [hDropEq, btreeClone24x32LeafEntriesOps_cons, BTreeCloneOpBudget] at hBudCur
  rcases hBudCur with ⟨hCanKey, hBudAfterKey⟩
  -- Split source key slot `i` and call `key_clone`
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
  -- Step B34 to `key_clone`
  v5_ipm_do prog_steps_block
  v5_ipm_do (prog_ext_call! (clone24x32Ext_keyClone ops
    (nodePtr + BitVec.ofNat 64 (360 + 24 * i)) (ab 0 + 16#64)
    (sKeysBs[i]'hSKi) (es[i]'hi).1 bCur hCanKey) => _)
  have hRelocEq : relocRep 24 ops.keyHeap (ab 0 + 16#64) (es[i]'hi).1 =
      (∃ₛ bs : List (BitVec 8), ⌜bs.length = 24⌝ ∗ ptsTo (ab 0 + 16#64) .full bs ∗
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
  -- Split source value slot `i` and extract its valid tag ≤ 5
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
  -- Expose byte 0 of `srcValBs` for `ldurb w28, [x25, #-0x10]`
  ipm have [hSValTag, hSValTail1] consuming hSValI by (Entails.of_eq (ptsTo_32_split_tag hSViLen))
  -- Step through `ldurb w28, [x25, #-0x10]` to the tag > 2 branch
  v5_ipm_do prog_steps_block
  -- Rejoin `srcValBs` before branching on `tag`
  ipm have hSValI consuming [hSValTag, hSValTail1] by (Entails.of_eq (ptsTo_32_split_tag hSViLen).symm)
  rw [hTagDef]
  -- Helper to close any branch once we land at B50
  have hJoinB50 : ∀ (scr' : List (BitVec 8)) (w' : BitVec 64) (bAfter : B),
      scr'.length = 30 →
      ops.valCloneStep bMid (es[i]'hi).2 bAfter →
      (ptsTo (nodePtr + BitVec.ofNat 64 (32 * i)) .full srcValBs ∗
       ops.valHeap srcValBs (es[i]'hi).2 ∗
       ops.valHeap (tag :: w'.truncate 8 :: scr') (es[i]'hi).2 ∗
       ptsTo (ab 0 + 16#64) .full newKeyBs ∗
       ops.keyHeap newKeyBs (es[i]'hi).1 ∗
       ptsTo (ab 0 + 40#64) .full scr' ∗
       ptsToUninit (ab 0 + 128#64) 24 ∗
       ptsToUninit (ab 0 + 160#64) 24 ∗
       ops.allocOps.pool bAfter ∗
       ptsTo (nodePtr + 0x168#64) .full sKeysBs.flatten ∗
       ptsTo nodePtr .full (sValsBs.take i).flatten ∗
       ptsTo (nodePtr + BitVec.ofNat 64 (32 * (i + 1))) .full (sValsBs.drop (i + 1)).flatten ∗
       HeapElemsOwn ops.keyHeap sKeysBs (es.map Prod.fst) ∗
       HeapElemsOwn ops.valHeap (sValsBs.take i) ((es.map Prod.snd).take i) ∗
       HeapElemsOwn ops.valHeap (sValsBs.drop (i + 1)) ((es.map Prod.snd).drop (i + 1)) ∗
       ptsToU64 (ab 0) .full sretPtr ∗
       ptsToUninit (ab 0 + 8#64) 8 ∗
       ptsToUninit (ab 0 + 70#64) 58 ∗
       ptsToUninit (ab 0 + 152#64) 8 ∗
       ptsToUninit (ab 0 + 184#64) 8 ∗
       ptsToUninit sretPtr 24 ∗
       BTreeParentHdrAt btreeLayout24x32 nodePtr parentPtr parentIdx? ∗
       ops.allocOps.block nodePtr 632 ∗
       ptsToUninit (nodePtr + BitVec.ofNat 64 (0x168 + 24 * es.length)) (24 * (11 - es.length)) ∗
       ptsToUninit (nodePtr + BitVec.ofNat 64 (32 * es.length)) (32 * (11 - es.length)) ∗
       ptsToU16 (nodePtr + 0x272#64) .full (BitVec.ofNat 16 es.length) ∗
       ptsToUninit (nodePtr + 0x274#64) 4 ∗
       ops.allocOps.block newLeaf 632 ∗
       ptsToU64 (newLeaf + 0x160#64) .full 0#64 ∗
       ptsToUninit (newLeaf + 0x270#64) 2 ∗
       ptsToUninit (newLeaf + 0x274#64) 4 ∗
       ptsTo (newLeaf + 0x168#64) .full dKeysBs.flatten ∗
       ptsToUninit (newLeaf + BitVec.ofNat 64 (0x168 + 24 * i)) (24 * (11 - i)) ∗
       ptsTo newLeaf .full dValsBs.flatten ∗
       ptsToUninit (newLeaf + BitVec.ofNat 64 (32 * i)) (32 * (11 - i)) ∗
       ptsToU16 (newLeaf + 0x272#64) .full (BitVec.ofNat 16 i) ∗
       HeapElemsOwn ops.keyHeap dKeysBs ((es.take i).map Prod.fst) ∗
       HeapElemsOwn ops.valHeap dValsBs ((es.take i).map Prod.snd)) ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased clone24x32Prog (clone24x32Ext ops) cfg
          (fun o _ => onExit o) fuel) .erased (clone24x32Ext ops) cfg
          btreeMap24x32CloneSubtree_l2 ab
          (leafWpRet ops ab nodePtr parentPtr sretPtr parentIdx? es b0)
          (leafWpRet ops ab nodePtr parentPtr sretPtr parentIdx? es b0)
          (fun o _ => onExit o) 50
          [.int .w64 nodePtr, .int .w64 (newLeaf + 360#64), .int .w64 (ab 0 + 192#64),
           .int .w64 (BitVec.ofNat 64 i), .int .w64 newLeaf, .int .w64 (ab 0 + 40#64),
           .int .w64 (nodePtr + BitVec.ofNat 64 (360 + 24 * i)),
           .int .w64 (nodePtr + BitVec.ofNat 64 (16 + 32 * i)),
           .int .w64 24#64, .int .w64 w', .int .w64 (BitVec.zeroExtend 64 tag)] := by
    intro scr' w' bAfter hScr' hValStep
    have hReachNext := leaf_reach_step hi hReachCur hKeyStep hValStep
    have hBudNext := hBudAfterVal bAfter hValStep
    refine Entails.trans ?_ (leaf_iter_join_b50 ops cfg fuel ab nodePtr parentPtr newLeaf sretPtr
      parentIdx? es sKeysBs sValsBs b0 b1 hAllocStep hSKLen hSKAll hSVLen hSVAll
      i hi dKeysBs dValsBs hDKLen hDKAll hDVLen hDVAll newKeyBs hNKLen scr' hScr'
      tag w' bAfter hReachNext hBudNext hLoopCont)
    unfold leafLoopStatic
    rw [hSValSplit, hSVHSplit]
    simp only [sepConj_assoc]
    refine pure_sepConj_intro_left ⟨hab, hnew_nz, hnew_al, hnew_w, hs_nz, hs_al, hs_w, hcap⟩ ?_
    sep_perm
  have hOff16 : nodePtr + BitVec.ofNat 64 (16 + 32 * i) =
      nodePtr + BitVec.ofNat 64 (32 * i) + 16#64 := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 (32 * i) + 16#64 = BitVec.ofNat 64 (16 + 32 * i) by
      rw [← BitVec.ofNat_add]; congr 1; omega]
  have hSub8 : nodePtr + BitVec.ofNat 64 (16 + 32 * i) - 8#64 =
      nodePtr + BitVec.ofNat 64 (32 * i) + 8#64 := by
    rw [hOff16, BitVec.sub_eq_add_neg, BitVec.add_assoc,
        show (16#64 : BitVec 64) + -8#64 = 8#64 by decide]
  rcases tag_le5_cases hTagLe5 with rfl | rfl | rfl | rfl | rfl | rfl
  · -- tag = 0
    simp (config := { decide := true }) only [↓reduceIte]
    v5_ipm_do prog_steps_block
    simp (config := { decide := true }) only [↓reduceIte]
    ipm have [pure hValCl0, hSValIH, hValWand0] consuming hSValIH by
      (ops.taggedVal.tag0_clone srcValBs (es[i]'hi).2 hSViLen hTagDef)
    have hValStep : ops.valCloneStep bMid (es[i]'hi).2 bMid := hValCl0 bMid hCanVal
    ipm have hNewValH from hyp hValWand0 with
      [val (0#8 :: w27.truncate 8 :: scratch), proof (by simp [hScrLen])]
    ipm exit
    exact Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (by sep_perm) (hJoinB50 scratch w27 bMid hScrLen hValStep))
  · -- tag = 1
    simp (config := { decide := true }) only [↓reduceIte]
    ipm have [hSV0, hSV1, hSVTail2] consuming hSValI by (Entails.of_eq (ptsTo_32_split_tag1 hSViLen))
    v5_ipm_do prog_steps_block
    simp (config := { decide := true }) only [↓reduceIte]
    v5_ipm_do prog_steps_block
    simp (config := { decide := true }) only [↓reduceIte]
    v5_ipm_do prog_steps_block
    ipm have hSValI consuming [hSV0, hSV1, hSVTail2] by
      (Entails.of_eq (ptsTo_32_split_tag1 hSViLen).symm)
    ipm have [pure hValCl1, hSValIH, hValWand1] consuming hSValIH by
      (ops.taggedVal.tag1_clone srcValBs (es[i]'hi).2 hSViLen hTagDef)
    have hValStep : ops.valCloneStep bMid (es[i]'hi).2 bMid := hValCl1 bMid hCanVal
    have hB1Tr : (BitVec.zeroExtend 64 (srcValBs.getD 1 0#8)).truncate 8 = srcValBs.getD 1 0#8 := by
      apply BitVec.eq_of_toNat_eq; simp
    ipm have hNewValH from hyp hValWand1 with
      [val (1#8 :: (BitVec.zeroExtend 64 (srcValBs.getD 1 0#8)).truncate 8 :: scratch),
       proof (by simp [hScrLen])]
    ipm exit
    exact Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (by sep_perm)
        (hJoinB50 scratch (BitVec.zeroExtend 64 (srcValBs.getD 1 0#8)) bMid hScrLen hValStep))
  · -- tag = 2
    simp (config := { decide := true }) only [↓reduceIte]
    ipm have [hSVPre8, hSVQ, hSVPost24] consuming hSValI by (Entails.of_eq (ptsTo_32_split_tag2 hSViLen))
    v5_ipm_do prog_steps_block
    simp (config := { decide := true }) only [↓reduceIte]
    v5_ipm_do prog_steps_block
    simp (config := { decide := true }) only [↓reduceIte]
    v5_ipm_do prog_steps_block
    ipm update [hScrPre6, hScrMid16, hScrPost22] consuming hScr by (scratch30_split_6_16_8 hScrLen)
    v5_ipm_do prog_steps_block
    ipm have hSValI consuming [hSVPre8, hSVQ, hSVPost24] by
      (Entails.of_eq (ptsTo_32_split_tag2 hSViLen).symm)
    ipm have hScr' consuming [hScrPre6, H, hScrPost22] by
      (Entails.of_eq (scratch30_join_write16 hScrLen (AsmCore.word128OfBytesLE srcValBs 8)))
    let scr2 := scratch.take 6 ++ AsmCore.leBytes128 (AsmCore.word128OfBytesLE srcValBs 8) ++ scratch.drop 22
    have hScr2Len : scr2.length = 30 := by simp [scr2, hScrLen]
    have hEx2 : (2#8 :: w27.truncate 8 :: scr2).extract 8 24 = srcValBs.extract 8 24 := by
      rw [extract_tag_b1_buf_8_24, extract_buf_update16_6_22 hScrLen,
          AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.extract_eq_take_drop]
    ipm have [pure hValCl2, hSValIH, hValWand2] consuming hSValIH by
      (ops.taggedVal.tag2_clone srcValBs (es[i]'hi).2 hSViLen hTagDef)
    have hValStep : ops.valCloneStep bMid (es[i]'hi).2 bMid := hValCl2 bMid hCanVal
    ipm have hNewValH from hyp hValWand2 with
      [val (2#8 :: w27.truncate 8 :: scr2), proof (by simp [hScr2Len, hEx2])]
    ipm exit
    exact Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (by sep_perm) (hJoinB50 scr2 w27 bMid hScr2Len hValStep))
  · -- tag = 3
    simp (config := { decide := true }) only [↓reduceIte]
    ipm have [hSVPre8, hSVPay24] consuming hSValI by (Entails.of_eq (ptsTo_32_split_tag3 hSViLen))
    v5_ipm_do prog_steps_block
    simp (config := { decide := true }) only [↓reduceIte]
    v5_ipm_do prog_steps_block
    rw [hSub8]
    v5_ipm_do (prog_ext_call! (clone24x32Ext_strValClone ops
      (nodePtr + BitVec.ofNat 64 (32 * i)) (ab 0 + 160#64) srcValBs (es[i]'hi).2 bMid
      hSViLen hTagDef hCanVal) => _)
    ipm have [exists dst24, exists bAfter, [pure hStrP, hDst24Mem, hStrWand, hPoolAfter]]
      consuming H21 by Entails.rfl
    rcases hStrP with ⟨hDst24Len, hValStep⟩
    ipm have [hD24Lo, hD24Hi] consuming hDst24Mem by (Entails.of_eq (ptsTo_24_split_v128_u64 hDst24Len))
    v5_ipm_do prog_steps_block
    ipm update [hScrPre6, hScrMid16, hScrPost8] consuming hScr by (scratch30_split_6_24_uninit hScrLen)
    ipm update hA160Un consuming [hD24Lo, hD24Hi] by
      (ptsTo_24_bupd_uninit (ab 0 + 160#64) (AsmCore.word128OfBytesLE dst24 0)
        (AsmCore.word64OfBytesLE dst24 16))
    v5_ipm_do prog_steps_block
    ipm have hSValI consuming [hSVPre8, hSVPay24] by (Entails.of_eq (ptsTo_32_split_tag3 hSViLen).symm)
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
    ipm have hNewValH from hyp hStrWand with
      [val (3#8 :: w27.truncate 8 :: scr3), proof (by simp [hScr3Len, hEx3])]
    ipm exit
    exact Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (by sep_perm) (hJoinB50 scr3 w27 bAfter hScr3Len hValStep))
  · -- tag = 4
    simp (config := { decide := true }) only [↓reduceIte]
    ipm have [hSVPre16, hSV16, hSV24] consuming hSValI by (Entails.of_eq (ptsTo_32_split_tag4 hSViLen))
    v5_ipm_do prog_steps_block
    simp (config := { decide := true }) only [↓reduceIte]
    v5_ipm_do prog_steps_block
    simp (config := { decide := true }) only [↓reduceIte]
    v5_ipm_do prog_steps_block
    v5_ipm_do (prog_ext_call! (clone24x32Ext_vecValClone ops
      (ab 0 + 160#64) srcValBs (es[i]'hi).2 bMid hSViLen hTagDef hCanVal) => _)
    ipm have [exists dst24, exists bAfter, [pure hVecP, hDst24Mem, hVecWand, hPoolAfter]]
      consuming H2 by Entails.rfl
    rcases hVecP with ⟨hDst24Len, hValStep⟩
    ipm have [hD24Lo, hD24Hi] consuming hDst24Mem by (Entails.of_eq (ptsTo_24_split_v128_u64 hDst24Len))
    v5_ipm_do prog_steps_block
    ipm update [hScrPre6, hScrMid16, hScrPost8] consuming hScr by (scratch30_split_6_24_uninit hScrLen)
    ipm update hA160Un consuming [hD24Lo, hD24Hi] by
      (ptsTo_24_bupd_uninit (ab 0 + 160#64) (AsmCore.word128OfBytesLE dst24 0)
        (AsmCore.word64OfBytesLE dst24 16))
    v5_ipm_do prog_steps_block
    ipm have hSValI consuming [hSVPre16, hSV16, hSV24] by
      (Entails.of_eq (ptsTo_32_split_tag4 hSViLen).symm)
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
    ipm have hNewValH from hyp hVecWand with
      [val (4#8 :: w27.truncate 8 :: scr4), proof (by simp [hScr4Len, hEx4])]
    ipm exit
    exact Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (by sep_perm) (hJoinB50 scr4 w27 bAfter hScr4Len hValStep))
  · -- tag = 5
    simp (config := { decide := true }) only [↓reduceIte]
    ipm have [hSVPre8, hSV8, hSV16, hSV24] consuming hSValI by
      (Entails.of_eq (ptsTo_32_split_tag5 hSViLen))
    v5_ipm_do prog_steps_block
    simp (config := { decide := true }) only [↓reduceIte]
    v5_ipm_do prog_steps_block
    simp (config := { decide := true }) only [↓reduceIte]
    v5_ipm_do prog_steps_block
    by_cases hSubLen : AsmCore.word64OfBytesLE srcValBs 24 = 0#64
    · -- tag = 5, empty nested map
      simp only [hSubLen, beq_self_eq_true, ↓reduceIte]
      ipm have [hA160_0, hA160_8, hA160_16] consuming hA160 by
        (Entails.of_eq (ptsToUninit_24_split_8_8_8 (ab 0 + 160#64)))
      v5_ipm_do prog_steps_block
      -- Rejoin source value slot and apply tag5_empty_clone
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
      -- Materialize `ab 0 + 168` at B48 entry (`Op.load`), then step B48 → B49 → B50
      ipm exit
      prog_steps 2
      refine Entails.trans (sepConj_elim_right _ _) ?_
      refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 160#64 + 8#64) 8 ∗ _) ?_
      refine (instElimUninitWpOpsLoad (progArchN arm64V4Arch .erased clone24x32Prog
        (clone24x32Ext ops) cfg (fun o _ => onExit o) fuel) (clone24x32Ext ops) cfg ab
        (fun o _ => onExit o) .w128 _ _ _ _).elim_uninit (ab 0 + 160#64 + 8#64) 8 _ fun mid hMidLen => ?_
      change (ptsTo (ab 0 + 160#64 + 8#64) .full mid ∗ _) ⊢ _
      let q0 := AsmCore.word128OfBytesLE (AsmCore.leBytes64 0#64 ++ mid) 0
      let scr5e := scratch.take 6 ++ AsmCore.leBytes128 q0 ++ AsmCore.leBytes64 0#64
      have hScr5eLen : scr5e.length = 30 := by simp [scr5e, hScrLen]
      have hW8 : AsmCore.word64OfBytesLE (5#8 :: w27.truncate 8 :: scr5e) 8 = 0#64 := by
        rw [word64OfBytesLE_tag_b1_buf_8, word64OfBytesLE_buf_update24_6 hScrLen]
        exact word64OfBytesLE_zero_mid_0 hMidLen
      have hW24 : AsmCore.word64OfBytesLE (5#8 :: w27.truncate 8 :: scr5e) 24 = 0#64 := by
        rw [word64OfBytesLE_tag_b1_buf_24, word64OfBytesLE_buf_update24_22 hScrLen]
      have hJoinQ0 : (ptsTo (ab 0 + 160#64) .full (AsmCore.leBytes64 0#64) ∗
          ptsTo (ab 0 + 160#64 + 8#64) .full mid) = ptsToU128 (ab 0 + 160#64) .full q0 :=
        ptsToU64_zero_join_u128 (ab 0 + 160#64) hMidLen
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
        _ ⊢ ptsToU128 (ab 0 + 160#64) .full q0 ∗
            ptsToU64 (ab 0 + 160#64 + 16#64) .full 0#64 ∗
            ptsToUninit (ab 0 + 128#64) 24 ∗
            ptsTo (ab 0 + 40#64) .full scratch ∗
            (∀ₛ bs', ⌜bs'.length = 32 ∧ bs'.getD 0 0#8 = 5#8 ∧
              AsmCore.word64OfBytesLE bs' 8 = 0#64 ∧ AsmCore.word64OfBytesLE bs' 24 = 0#64⌝ -∗
              ops.valHeap bs' (es[i]'hi).2) ∗ _) ?_
      ipm enter as [hA160Lo, hA160Hi, hA128, hScr, hValWand5, hRest]
      ipm have hNewValH consuming hValWand5 by hApplyW
      ipm have [hA128Lo, hA128Hi] consuming hA128 by
        (Entails.of_eq (ptsToUninit_24_split_v128_u64 (ab 0 + 128#64)))
      v5_ipm_do prog_steps_block
      v5_ipm_do prog_steps_block
      ipm update [hScrPre6, hScrMid16, hScrPost8] consuming hScr by (scratch30_split_6_24_uninit hScrLen)
      ipm update hA160Un consuming [hA160Lo, hA160Hi] by (ptsTo_24_bupd_uninit (ab 0 + 160#64) q0 0#64)
      ipm update hA128Un consuming [H1, H] by (ptsTo_24_bupd_uninit (ab 0 + 128#64) q0 0#64)
      v5_ipm_do prog_steps_block
      ipm have hScr' consuming [hScrPre6, H1, H] by
        (Entails.of_eq (scratch30_join_write24 hScrLen q0 0#64))
      ipm exit
      exact Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (by sep_perm) (hJoinB50 scr5e w27 bMid hScr5eLen hValStep))
    · -- tag = 5, non-empty nested map
      have hSubLenNe : (AsmCore.word64OfBytesLE srcValBs 24 == 0#64) = false := by simp [hSubLen]
      rw [hSubLenNe]; simp only [Bool.false_eq_true, ↓reduceIte]
      ipm have [exists subNode, [pure hSubP, hSubOwn, hSubRestore, hSubCloneW]] consuming hSValIH by
        (ops.taggedVal.tag5_nonempty_open srcValBs (es[i]'hi).2 hSViLen hTagDef hSubLen)
      rcases hSubP with ⟨hSubRootNz, hSubUH, hSubLenWf, hSubSzEq, hSubSzLt, hSubDepth,
        hSubBudFn, hSubReachFn⟩
      have hValDepthLe : ops.valDepth (es[i]'hi).2 ≤ depthBound := by
        apply hDepth (es[i]'hi)
        rw [BTreeNode.toList_leaf]
        exact List.getElem_mem hi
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
      have hSubBud := hSubBudFn bMid hCanVal
      have hSubDepthBound : ∀ p ∈ subNode.toList, ops.valDepth p.2 ≤ depthBound - 1 := by
        intro p hp; have := hSubDepth p hp; omega
      v5_ipm_do prog_steps_block
      have hSubNzFalse : (AsmCore.word64OfBytesLE srcValBs 8 == 0#64) = false := by
        simp [hSubRootNz]
      rw [hSubNzFalse]; simp only [Bool.false_eq_true, ↓reduceIte]
      v5_ipm_do prog_steps_block
      have hSubHEq : BitVec.ofNat 64 (AsmCore.word64OfBytesLE srcValBs 16).toNat =
          AsmCore.word64OfBytesLE srcValBs 16 := by simp
      rw [← hSubHEq]
      v5_ipm_do (prog_call! (hRec (depthBound - 1) (AsmCore.word64OfBytesLE srcValBs 16).toNat
        (AsmCore.word64OfBytesLE srcValBs 8) 0#64 none subNode (ab 0 + 160#64) bMid (by omega)
        hSubUH hSubLenWf hSubSzLt hSubDepthBound hSubBud) => _)
      -- Unpack `clone24x32Post` and restore source `valHeap`
      have hPostUnf :
          clone24x32Post ops (AsmCore.word64OfBytesLE srcValBs 8) 0#64 none
              (AsmCore.word64OfBytesLE srcValBs 16).toNat subNode (ab 0 + 160#64) bMid =
            (BTreeNodeOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
                (AsmCore.word64OfBytesLE srcValBs 8) 0#64 none subNode ∗
             ∃ₛ (newSubRoot : BitVec 64) (newSubNode : BTreeNode K V) (bAfter : B),
               ⌜newSubRoot ≠ 0#64 ∧ BTreeSameShape subNode newSubNode ∧
                 newSubNode.toList = subNode.toList ∧
                 BTreeClone24x32Reach ops.allocOps.allocStep ops.keyCloneStep ops.valCloneStep
                   bMid subNode bAfter⌝ ∗
               RustBTreeCloneOutAt (ab 0 + 160#64) newSubRoot
                 (AsmCore.word64OfBytesLE srcValBs 16).toNat subNode.size ∗
               BTreeNodeOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
                 newSubRoot 0#64 none newSubNode ∗
               ops.allocOps.pool bAfter) := rfl
      ipm have [hSubOwn', [exists newSubRoot, exists newSubNode, exists bAfter,
          [pure hSubResP, hSubOut, hNewSubOwn, hPoolAfter]]]
        consuming H by (Entails.of_eq hPostUnf)
      rcases hSubResP with ⟨hNewSubNz, hSubShape, hSubList, hSubReach⟩
      have hValStep : ops.valCloneStep bMid (es[i]'hi).2 bAfter :=
        hSubReachFn bMid bAfter hCanVal hSubReach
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
        (Entails.of_eq (rustBTreeCloneOutAt_split_q0_x8 (ab 0 + 160#64) newSubRoot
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
      ipm have hTail4 consuming [hOutQ0, hOutX8, hA128, hScr] by Entails.rfl
      ipm exit
      refine Entails.trans (sepConj_elim_right _ _) ?_
      rw [sepConj_comm]
      simp only [sepConj_assoc]
      exact leaf_tag5_b48_tail ops cfg fuel ab nodePtr parentPtr newLeaf sretPtr
        parentIdx? es b0 i w27 scratch hScrLen q0 x8 _
        (Entails.trans (by sep_perm) (hJoinB50 scr5n w27 bAfter hScr5nLen hValStep))

/-- Induction wrapper for the leaf entry-cloning loop over `rem = es.length - i`. -/
private theorem leaf_loop_ok {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (cfg : Arm64CallCfg) (fuel depthBound : Nat)
    (hRec : ∀ (subD subH : Nat) (subPtr subPar : BitVec 64) (subIdx? : Option Nat)
      (subNode : BTreeNode K V) (subSret : BitVec 64) (subB : B),
      subD < depthBound →
      Clone24x32CallOk ops cfg fuel subD subH subPtr subPar subIdx? subNode subSret subB)
    (ab : AllocaId → BitVec 64)
    (nodePtr parentPtr newLeaf sretPtr : BitVec 64) (parentIdx? : Option Nat)
    (es : List (K × V)) (sKeysBs sValsBs : List (List (BitVec 8)))
    (b0 b1 : B) (hAllocStep : ops.allocOps.allocStep b0 632 b1)
    (hDepth : ∀ p ∈ (BTreeNode.leaf es).toList, ops.valDepth p.2 ≤ depthBound)
    (hSKLen : sKeysBs.length = es.length) (hSKAll : AllLen 24 sKeysBs)
    (hSVLen : sValsBs.length = es.length) (hSVAll : AllLen 32 sValsBs) :
    ∀ (rem i : Nat) (_hi : i < es.length) (_ : es.length - i = rem)
      (dKeysBs dValsBs : List (List (BitVec 8)))
      (_ : dKeysBs.length = i) (_ : AllLen 24 dKeysBs)
      (_ : dValsBs.length = i) (_ : AllLen 32 dValsBs)
      (scratch : List (BitVec 8)) (_ : scratch.length = 30)
      (w27 : BitVec 64) (bCur : B)
      (_ : BTreeCloneOpReach ops.allocOps.allocStep ops.keyCloneStep ops.valCloneStep
        (btreeClone24x32LeafEntriesOps (es.take i)) b1 bCur)
      (_ : BTreeCloneOpBudget ops.allocOps.canAlloc ops.allocOps.allocStep
        ops.canCloneKey ops.keyCloneStep ops.canCloneVal ops.valCloneStep
        (btreeClone24x32LeafEntriesOps (es.drop i)) bCur),
      leafLoopState ops ab nodePtr parentPtr newLeaf sretPtr parentIdx? es sKeysBs sValsBs
        i dKeysBs dValsBs scratch bCur ⊢
        wpBlockTerm (progArchN arm64V4Arch .erased clone24x32Prog (clone24x32Ext ops) cfg
          (fun o _ => onExit o) fuel) .erased (clone24x32Ext ops) cfg
          btreeMap24x32CloneSubtree_l2 ab
          (leafWpRet ops ab nodePtr parentPtr sretPtr parentIdx? es b0)
          (leafWpRet ops ab nodePtr parentPtr sretPtr parentIdx? es b0)
          (fun o _ => onExit o) 34
          [.int .w64 nodePtr, .int .w64 (newLeaf + 360#64), .int .w64 (ab 0 + 192#64),
           .int .w64 (BitVec.ofNat 64 i), .int .w64 newLeaf, .int .w64 (ab 0 + 40#64),
           .int .w64 (nodePtr + BitVec.ofNat 64 (360 + 24 * i)),
           .int .w64 (nodePtr + BitVec.ofNat 64 (16 + 32 * i)),
           .int .w64 24#64, .int .w64 w27]
  | 0, i, _hi, hRem => by omega
  | rem + 1, i, hi, hRem =>
      fun dKeysBs dValsBs hDKLen hDKAll hDVLen hDVAll scratch hScrLen w27 bCur hReach hBud =>
        leaf_loop_step ops cfg fuel depthBound hRec ab nodePtr parentPtr newLeaf sretPtr
          parentIdx? es sKeysBs sValsBs b0 b1 hAllocStep hDepth hSKLen hSKAll hSVLen hSVAll
          i hi dKeysBs dValsBs hDKLen hDKAll hDVLen hDVAll scratch hScrLen w27 bCur hReach hBud
          (fun hNext dKeys' dVals' scr w b' hDK' hDKA' hDV' hDVA' hScr' hR' hB' =>
            leaf_loop_ok ops cfg fuel depthBound hRec ab nodePtr parentPtr newLeaf sretPtr
              parentIdx? es sKeysBs sValsBs b0 b1 hAllocStep hDepth hSKLen hSKAll hSVLen hSVAll
              rem (i + 1) hNext (by omega) dKeys' dVals' hDK' hDKA' hDV' hDVA' scr hScr' w b' hR' hB')

/-- Leaf branch (`height = 0`): proves `Clone24x32CallOk` at fuel `fuel + 1` assuming recursive
    `Clone24x32CallOk` at fuel `fuel` for nested `tag = 5` values with strictly smaller depth. -/
public theorem clone24x32_leaf_ok {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (cfg : Arm64CallCfg) (fuel depthBound : Nat)
    (hRec : ∀ (subD subH : Nat) (subPtr subPar : BitVec 64) (subIdx? : Option Nat)
      (subNode : BTreeNode K V) (subSret : BitVec 64) (subB : B),
      subD < depthBound →
      Clone24x32CallOk ops cfg fuel subD subH subPtr subPar subIdx? subNode subSret subB)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (es : List (K × V)) (sretPtr : BitVec 64) (b0 : B) :
    Clone24x32CallOk ops cfg (fuel + 1) depthBound 0 nodePtr parentPtr parentIdx?
      (.leaf es) sretPtr b0 := by
  intro _ hLenWf hSz hDepth hBud
  rw [BTreeClone24x32Budget, btreeClone24x32Ops_leaf, BTreeCloneOpBudget] at hBud
  rcases hBud with ⟨hCanAlloc, hBudAfterAlloc⟩
  prog_inline
  intro ab _
  prog_alloca_split (ab 0) into [8, 8, 24, 30, 58, 24, 8, 24, 8]
  prog_enter
  prog_steps_block
  prog_steps_block
  -- Materialize `ab 0 + 40` (30 B scratch) once at B31's `Op.call` boundary
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 40#64) 30 ∗ _) ?_
  refine (instElimUninitWpOpsProgCallN arm64V4Arch clone24x32Prog (clone24x32Ext ops) cfg ab
    (fun o _ => onExit o) fuel 1 1 [] _ _ _).elim_uninit (ab 0 + 40#64) 30 _ fun scratch hScrLen => ?_
  -- B31: no_alloc_shim, then alloc(632, 8)
  prog_ext_call! (clone24x32Ext_noAlloc ops) => _
  prog_steps_block
  prog_ext_call! (clone24x32Ext_alloc ops b0 632 hCanAlloc) => newLeaf
  have hNewEq : CallSpec.a64 (List.map AbiVal.gpr [newLeaf]) 0 = newLeaf := rfl
  simp only [hNewEq]
  ipm enter as [[exists b1, [pure hAllocP, hNBlk, hNMem, hPool]],
    _, [hA40, hSrcNode, hOut, [pure hab, hA0, hA8, hA16, hA70, hA128, hA152, hA160, hA184]]]
  rcases hAllocP with ⟨hValAlloc, hAllocStep⟩
  rcases ops.allocOps.validAlloc_basic newLeaf 632 hValAlloc with ⟨hnew_nz, hnew_al, _, hnew_w⟩
  have hNZFalse : (newLeaf == 0#64) = false := by simp [hnew_nz]
  -- Split newly allocated 632 B leaf and unpack source leaf node
  ipm have [hNValsUn, hNParUn, hNKeysUn, hNPIdx, hNLenUn, hNPad] consuming hNMem by
    (Entails.of_eq (ptsToUninit_632_split_empty_leaf newLeaf))
  have hSrcOpen :
      BTreeNodeOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
          nodePtr parentPtr parentIdx? (.leaf es) =
        (BTreeParentHdrAt btreeLayout24x32 nodePtr parentPtr parentIdx? ∗
         ∃ₛ (sValsBs sKeysBs : List (List (BitVec 8))),
           ⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % 8 = 0 ∧ nodePtr.toNat + 632 ≤ 2 ^ 64 ∧
             es.length ≤ 11 ∧ sKeysBs.length = es.length ∧ AllLen 24 sKeysBs ∧
             sValsBs.length = es.length ∧ AllLen 32 sValsBs⌝ ∗
           ops.allocOps.block nodePtr 632 ∗
           ptsTo (nodePtr + 0x168#64) .full sKeysBs.flatten ∗
           ptsToUninit (nodePtr + BitVec.ofNat 64 (0x168 + 24 * es.length)) (24 * (11 - es.length)) ∗
           ptsTo nodePtr .full sValsBs.flatten ∗
           ptsToUninit (nodePtr + BitVec.ofNat 64 (32 * es.length)) (32 * (11 - es.length)) ∗
           ptsToU16 (nodePtr + 0x272#64) .full (BitVec.ofNat 16 es.length) ∗
           ptsToUninit (nodePtr + 0x274#64) 4 ∗
           HeapElemsOwn ops.keyHeap sKeysBs (es.map Prod.fst) ∗
           HeapElemsOwn ops.valHeap sValsBs (es.map Prod.snd)) := by
    rw [btreeNodeOwnKV_eq_hdr_body, btreeNodeBodyKV_leaf_raw]
    simp only [btreeLayout24x32, BTreeNodeLayout.lenPtr, BTreeNodeLayout.leafPadOwn,
      BTreeNodeLayout.padSegsOwn, BTREE_CAPACITY, BTREE_B, sepConj_emp, BitVec.add_zero,
      Nat.zero_add, show 2 * 6 - 1 = 11 from rfl]
  ipm have [hSHdr, [exists sValsBs, exists sKeysBs,
      [pure hSrcP, hSBlk, hSKeys, hSKeysUn, hSVals, hSValsUn, hSLen, hSPad, hSKH, hSVH]]]
    consuming hSrcNode by (Entails.of_eq hSrcOpen)
  rcases hSrcP with ⟨hs_nz, hs_al, hs_w, hcap, hSKLen, hSKAll, hSVLen, hSVAll⟩
  v5_ipm_do prog_steps_block
  rw [hNZFalse]; simp only [Bool.false_eq_true, ↓reduceIte]
  v5_ipm_do prog_steps_block
  -- Split on `es.length = 0` vs `0 < es.length`
  have hEmptyCmp : (BitVec.zeroExtend 32 (BitVec.ofNat 16 es.length) == 0#32) = decide (es.length = 0) := by
    have h1 : (BitVec.zeroExtend 32 (BitVec.ofNat 16 es.length)).toNat = es.length := by
      simp [BitVec.toNat_ofNat]; omega
    by_cases h0 : es.length = 0
    · simp [h0]
    · simp only [h0, decide_false, beq_eq_false_iff_ne]
      intro heq
      have htn := congrArg BitVec.toNat heq
      exact h0 (by simpa [h1] using htn)
  rw [hEmptyCmp]
  by_cases hEsZero : es.length = 0
  · simp only [hEsZero, decide_true, ↓reduceIte]
    have hEsNil : es = [] := List.eq_nil_of_length_eq_zero hEsZero
    subst hEsNil
    have hOutSplit : ptsToUninit sretPtr 24 =
        (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗ ptsToUninit (sretPtr + 16#64) 8) :=
      ptsToUninit_24_split_8_8_8 sretPtr
    ipm have [hOut0, hOut8, hOut16] consuming hOut by (Entails.of_eq hOutSplit)
    v5_ipm_do prog_steps_block
    v5_ipm_do prog_steps_block
    -- Close empty leaf clone
    ipm update hA0Un consuming H11125 by (ptsToU64_to_uninit (ab 0) sretPtr)
    ipm update hA40Un consuming hA40 by (spatial_ptsTo_bupd_uninit_0 Entails.rfl hScrLen rfl)
    have hReachNil : BTreeClone24x32Reach ops.allocOps.allocStep ops.keyCloneStep ops.valCloneStep
        b0 (.leaf []) b1 := by
      rw [BTreeClone24x32Reach, btreeClone24x32Ops_leaf, BTreeCloneOpReach]
      exact ⟨b1, hAllocStep, rfl⟩
    have hSrcClosed :
        (BTreeParentHdrAt btreeLayout24x32 nodePtr parentPtr parentIdx? ∗
         ops.allocOps.block nodePtr 632 ∗
         ptsTo (nodePtr + 0x168#64) .full sKeysBs.flatten ∗
         ptsToUninit (nodePtr + BitVec.ofNat 64 (0x168 + 24 * 0)) (24 * (11 - 0)) ∗
         ptsTo nodePtr .full sValsBs.flatten ∗
         ptsToUninit (nodePtr + BitVec.ofNat 64 (32 * 0)) (32 * (11 - 0)) ∗
         ptsToU16 (nodePtr + 0x272#64) .full (BitVec.ofNat 16 0) ∗
         ptsToUninit (nodePtr + 0x274#64) 4 ∗
         HeapElemsOwn ops.keyHeap sKeysBs ([] : List K) ∗
         HeapElemsOwn ops.valHeap sValsBs ([] : List V)) ⊢
          BTreeNodeOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
            nodePtr parentPtr parentIdx? (.leaf []) :=
      btreeNodeOwnKV_leaf_close ops.allocOps.block ops.keyHeap ops.valHeap
        hs_nz hs_al hs_w hcap hSKLen hSKAll hSVLen hSVAll
    ipm have hSrcC consuming [hSHdr, hSBlk, hSKeys, hSKeysUn, hSVals, hSValsUn, hSLen, hSPad,
        hSKH, hSVH] by hSrcClosed
    have hNewClosed :
        (ptsTo (newLeaf + 352#64) .full (AsmCore.leBytes64 0#64) ∗
         ptsToUninit (newLeaf + 624#64) 2 ∗
         ops.allocOps.block newLeaf 632 ∗
         ptsToUninit (newLeaf + 360#64) 264 ∗
         ptsToUninit newLeaf 352 ∗
         ptsTo (newLeaf + 626#64) .full (AsmCore.leBytes16 0#16) ∗
         ptsToUninit (newLeaf + 628#64) 4) ⊢
          BTreeNodeOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
            newLeaf 0#64 none (.leaf []) := by
      have hc := btreeNodeOwnKV_leaf_close ops.allocOps.block ops.keyHeap ops.valHeap
        (nodePtr := newLeaf) (parentPtr := 0#64) (parentIdx? := none)
        (es := ([] : List (K × V))) (valsBs := []) (keysBs := [])
        hnew_nz hnew_al hnew_w (Nat.zero_le 11) rfl (fun _ h => by cases h) rfl (fun _ h => by cases h)
      refine Entails.trans ?_ hc
      simp only [BTreeParentHdrAt, BTreeParentIdxAt, BTreeNodeLayout.parentPtr,
        BTreeNodeLayout.parentIdxPtr, btreeLayout24x32, List.flatten_nil,
        List.map_nil, HeapElemsOwn_nil, ptsTo_nil, emp_sepConj, sepConj_emp, List.length_nil,
        Nat.mul_zero, Nat.add_zero, Nat.sub_zero, BitVec.add_zero]
      unfold ptsToU64 ptsToU16
      sep_perm
    ipm have hNewC consuming [H11126, hNPIdx, hNBlk, hNKeysUn, hNValsUn, H111, hNPad] by hNewClosed
    ipm exit
    have hRet :
        (ptsTo (sretPtr + 16#64) .full (AsmCore.leBytes64 0#64) ∗
         ptsTo (sretPtr + 8#64) .full (AsmCore.leBytes64 0#64) ∗
         ptsTo sretPtr .full (AsmCore.leBytes64 newLeaf) ∗
         BTreeNodeOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
           nodePtr parentPtr parentIdx? (.leaf []) ∗
         BTreeNodeOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
           newLeaf 0#64 none (.leaf []) ∗
         ops.allocOps.pool b1) ⊢
          clone24x32Post ops nodePtr parentPtr parentIdx? 0 (.leaf []) sretPtr b0 := by
      refine Entails.trans ?_ (clone24x32Post_leaf_intro ops hnew_nz hReachNil)
      unfold ptsToU64; sep_perm
    prog_reclaim
    dsimp only [Val.encodeLE]
    exact Entails.trans (sepConj_elim_right _ _) (Entails.trans (by sep_perm) hRet)
  · simp only [hEsZero, decide_false, Bool.false_eq_true, ↓reduceIte]
    v5_ipm_do prog_steps_block
    rcases val_ty_w64_exists ‹_› with ⟨w27, rfl⟩
    ipm exit
    have hEsPos : 0 < es.length := by omega
    have hBud0 : BTreeCloneOpBudget ops.allocOps.canAlloc ops.allocOps.allocStep
        ops.canCloneKey ops.keyCloneStep ops.canCloneVal ops.valCloneStep
        (btreeClone24x32LeafEntriesOps (es.drop 0)) b1 := by
      simpa using hBudAfterAlloc b1 hAllocStep
    have hReach0 : BTreeCloneOpReach ops.allocOps.allocStep ops.keyCloneStep ops.valCloneStep
        (btreeClone24x32LeafEntriesOps (es.take 0)) b1 b1 := rfl
    refine Entails.trans (sepConj_elim_right _ _) ?_
    refine Entails.trans ?_ (leaf_loop_ok ops cfg fuel depthBound hRec ab nodePtr parentPtr newLeaf
      sretPtr parentIdx? es sKeysBs sValsBs b0 b1 hAllocStep hDepth hSKLen hSKAll hSVLen hSVAll
      es.length 0 hEsPos (by omega) [] [] rfl (fun _ h => by cases h) rfl (fun _ h => by cases h)
      scratch hScrLen w27 b1 hReach0 hBud0)
    unfold leafLoopState leafLoopStatic
    simp only [List.flatten_nil, List.take_zero, List.map_nil, HeapElemsOwn_nil, ptsTo_nil,
      Nat.mul_zero, Nat.add_zero, Nat.sub_zero, BitVec.add_zero, emp_sepConj, 
      sepConj_assoc]
    refine pure_sepConj_intro_left ⟨hab, hnew_nz, hnew_al, hnew_w, hs_nz, hs_al, hs_w, hcap⟩ ?_
    dsimp only [Val.encodeLE]
    unfold ptsToU64 ptsToU16
    sep_perm

end VerifiedLibraries.RustStd.BTreeMap
