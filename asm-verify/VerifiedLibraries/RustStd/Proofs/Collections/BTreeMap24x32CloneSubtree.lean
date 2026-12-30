/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertDefs
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32InsertAtoms

import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32CloneBase
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32CloneLeaf
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32CloneInt

/-!
# Top-Level Verification of `BTreeMap<K, TaggedVal32>::clone_subtree` (`24x32`)

Combines the leaf-branch (`clone24x32_leaf_ok`) and internal-node-branch (`clone24x32_int_ok`)
ProofLib V5 `MidProg` proofs by strong induction on recursion fuel
`n ≥ depthBound * 33 + height + 1`, links the canonical `btreeMap24x32CloneSubtreeCanonAtom`
with `Arm64ProgLinkedDepth`, and exports placement-generic `AbiCallOk` and ProofLib V2
`FnSpecAt` theorems for any binary atom matching `isBTreeMap24x32CloneSubtreeAtom`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.BTreeMap

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Pure.BTree VerifiedLibraries.RustStd.Collections
open VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32CloneSubtreeDecomp

/-! ## 1. Strong Induction on Fuel (`depthBound * 33 + height + 1`) -/

private theorem clone24x32_callOk_strong {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (cfg : Arm64CallCfg) :
    ∀ (n : Nat) (depthBound height : Nat) (nodePtr parentPtr : BitVec 64)
      (parentIdx? : Option Nat) (node : BTreeNode K V) (sretPtr : BitVec 64) (b0 : B),
      depthBound * 33 + height + 1 ≤ n →
      Clone24x32CallOk ops cfg n depthBound height nodePtr parentPtr parentIdx? node sretPtr b0
  | 0, depthBound, height, _, _, _, _, _, _, hLe => by omega
  | n + 1, depthBound, height, nodePtr, parentPtr, parentIdx?, .leaf es, sretPtr, b0, hLe => by
      cases height with
      | zero =>
          exact clone24x32_leaf_ok ops cfg n depthBound
            (fun subD subH subPtr subPar subIdx? subNode subSret subB hSubD => by
              intro hSubUH hSubWf hSubSz hSubDepth hSubBud
              have hSubHLe32 : subH ≤ 32 := btree_uniformHeight_le_32 hSubUH hSubWf hSubSz
              exact clone24x32_callOk_strong ops cfg n subD subH subPtr subPar subIdx?
                subNode subSret subB (by omega) hSubUH hSubWf hSubSz hSubDepth hSubBud)
            nodePtr parentPtr parentIdx? es sretPtr b0
      | succ _ =>
          intro hUH; exact False.elim hUH
  | n + 1, depthBound, height, nodePtr, parentPtr, parentIdx?, .internal es cs, sretPtr, b0, hLe => by
      cases height with
      | zero =>
          intro hUH; exact False.elim hUH
      | succ h =>
          exact clone24x32_int_ok ops cfg n depthBound h
            (fun cPtr cPar cIdx? cNode cSret cB =>
              clone24x32_callOk_strong ops cfg n depthBound h cPtr cPar cIdx? cNode cSret cB
                (by omega))
            (fun subD subH subPtr subPar subIdx? subNode subSret subB hSubD => by
              intro hSubUH hSubWf hSubSz hSubDepth hSubBud
              have hSubHLe32 : subH ≤ 32 := btree_uniformHeight_le_32 hSubUH hSubWf hSubSz
              exact clone24x32_callOk_strong ops cfg n subD subH subPtr subPar subIdx?
                subNode subSret subB (by omega) hSubUH hSubWf hSubSz hSubDepth hSubBud)
            nodePtr parentPtr parentIdx? es cs sretPtr b0

/-! ## 2. Canonical Atom `AbiCallOk` via `Arm64ProgLinkedDepth` -/

private theorem btreeMap24x32_clone_subtree_canon_ok {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (hCode : ctx ⊢ CodeAtomLoaded btreeMap24x32CloneSubtreeCanonAtom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded btreeMap24x32CloneSubtreeCanonAtom
      btreeMap24x32CloneSubtree_hints pl)
    (hOpsCtx : ctx ⊢ ops.Ctx)
    (hNoAlloc : pl.symAddr btreeSymNoAllocShim = pl.symAddr ops.allocOps.noAllocSym)
    (hAlloc : pl.symAddr btreeSymAlloc = pl.symAddr ops.allocOps.allocSym)
    (hKeyClone : pl.symAddr btreeSymKeyClone = pl.resolveTarget ops.keyCloneSym 0)
    (hStrValClone : pl.symAddr btreeSymStrValClone = pl.resolveTarget ops.strValCloneSym 0)
    (hVecValClone : pl.symAddr btreeSymVecValClone = pl.resolveTarget ops.vecValCloneSym 0)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (depthBound height : Nat) (node : BTreeNode K V)
    (sretPtr : BitVec 64) (b0 : B) :
    AbiCallOk onExit (pl.atomAddr btreeMap24x32CloneSubtreeCanonAtom.id) ctx
      (btreeMap24x32CloneSubtreeSpec ops nodePtr parentPtr parentIdx? depthBound height node
        sretPtr b0) := by
  have hLinked := clone24x32_linked ops hCode hVen hOpsCtx hNoAlloc hAlloc
    hKeyClone hStrValClone hVecValClone
  let maxD := depthBound * 33 + height + 1
  let preFn : BitVec 64 → List (BitVec 64) → SepProp := fun s xs =>
    ⌜xs = [nodePtr, BitVec.ofNat 64 height] ∧ s = sretPtr ∧
      BTreeUniformHeight height node ∧ BTreeLenWf true node ∧
      node.size < 2 ^ 63 ∧
      (∀ p ∈ node.toList, ops.valDepth p.2 ≤ depthBound) ∧
      BTreeClone24x32Budget ops.allocOps.canAlloc ops.allocOps.allocStep
        ops.canCloneKey ops.keyCloneStep ops.canCloneVal ops.valCloneStep b0 node⌝ ∗
    BTreeNodeOwnKV ops.allocOps.block btreeLayout24x32 ops.keyHeap ops.valHeap
      nodePtr parentPtr parentIdx? node ∗
    ptsToUninit sretPtr 24 ∗
    ops.allocOps.pool b0
  let postFn : BitVec 64 → List (BitVec 64) → SepProp := fun _ _ =>
    clone24x32Post ops nodePtr parentPtr parentIdx? height node sretPtr b0
  let v4Spec := mkV4SretSpec 0 2 preFn postFn
  have hWp : ∀ args : List Val,
      v4Spec.pre args ⊢
        wpProgCallN arm64V4Arch .erased clone24x32Prog (clone24x32Ext ops) { tlsBase := 0#64 }
          (fun o _ => onExit o) maxD 0 0 args (v4Spec.post args) := by
    intro args
    dsimp only [v4Spec, mkV4SretSpec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec]
    refine ProofLib.Arm64.V4.Bridges.matchGprList_elim (2 + 1) args _
      (fun a => wpProgCallN arm64V4Arch .erased clone24x32Prog (clone24x32Ext ops) { tlsBase := 0#64 }
        (fun o _ => onExit o) maxD 0 0 a (fun rets =>
          ProofLib.Arm64.V4.Bridges.matchGprList (2 + 1) a fun xs =>
            ProofLib.Arm64.V4.Bridges.matchGprList 0 rets fun _ =>
              match xs.reverse with | sretPtr :: revArgs => postFn sretPtr revArgs.reverse | [] => ⌜False⌝))
      fun xs hLen => ?_
    rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a8, _ | _⟩⟩⟩ <;> simp at hLen
    dsimp only [preFn, postFn, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append]
    refine pure_sepConj_elim_left fun ⟨hXs, hS, hUH, hWf, hSz, hDepth, hBud⟩ => ?_
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.cons.injEq, and_true] at hXs
    rcases hXs with ⟨hA0, hA1⟩
    rw [hA0, hA1, hS]
    have hCall := clone24x32_callOk_strong ops { tlsBase := 0#64 } maxD depthBound height
      nodePtr parentPtr parentIdx? node sretPtr b0 (Nat.le_refl _) hUH hWf hSz hDepth hBud
    refine Entails.trans hCall ?_
    have hMap : List.map (Val.int W.w64) [nodePtr, BitVec.ofNat 64 height, sretPtr] =
        [Val.int W.w64 nodePtr, Val.int W.w64 (BitVec.ofNat 64 height), Val.int W.w64 sretPtr] := rfl
    rw [hMap]
    refine wpProgCallN_mono_k arm64V4Arch .erased clone24x32Prog (clone24x32Ext ops) { tlsBase := 0#64 }
      (fun o _ => onExit o) maxD (fun rets => ?_) 0 0 _
    refine pure_sepConj_elim_left fun hRets => ?_
    subst hRets
    dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    exact Entails.rfl
  have hCore := abiCallOk_of_wpProgCallN_noTpidr (spec := v4Spec) hLinked maxD clone24x32_cc0_eq
    (ProofLib.Arm64.V4.Bridges.callConvToCallSig?_aapcs64Sret 2 _ .sysv (by decide)) hWp
  have hStackEq : clone24x32StackOf (clone24x32MaxOtherStack ops) maxD 0 =
      btreeMap24x32CloneSubtreeStackNeed ops depthBound height :=
    clone24x32StackOf_eq_stackNeed ops depthBound height
  have hEntry : (clone24x32Ext ops).symAddr 0 =
      pl.atomAddr btreeMap24x32CloneSubtreeCanonAtom.id := rfl
  rw [hEntry] at hCore
  rw [AbiCallOk.def_iff] at hCore ⊢
  intro rb cap hsp hcap
  have hcap' : clone24x32StackOf (clone24x32MaxOtherStack ops) maxD 0 ≤ cap := by
    rw [hStackEq]; exact hcap
  have hReadArgs : readCallConvArgs (aapcs64Sret 2) rb =
      [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x8] := rfl
  refine Reaches.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (by
      dsimp only [V4CallSpec.toAbiSpec, v4Spec, mkV4SretSpec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
        btreeMap24x32CloneSubtreeSpec]
      rw [hReadArgs]
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, preFn]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.cons.injEq, and_true, and_assoc]
      exact Entails.rfl))))
    (fun pc' => sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (by
        have hReadRets : readCallConvRets (aapcs64Sret 2) rb' = [] := rfl
        dsimp only [V4CallSpec.toAbiSpec, v4Spec, mkV4SretSpec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
          btreeMap24x32CloneSubtreeSpec]
        rw [hReadArgs, hReadRets]
        dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, postFn, clone24x32Post,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
        exact Entails.rfl)))))
    (hCore rb cap hsp hcap')

/-! ## 3. Placement-Generic Public Theorems -/

private theorem btreeMap24x32_clone_subtree_atom_ok_live {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (targets : BTreeMap24x32CloneTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32CloneSubtreeAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomLiveVeneersLoaded btreeMap24x32CloneSubtreeCanonAtom
      btreeMap24x32CloneSubtree_hints
      (pullPlacementBTreeMap24x32 pl btreeMap24x32CloneSubtreeCanonAtom atom targets.symMap))
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr ops.allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr ops.allocOps.allocSym)
    (hkey_clone_tgt : pl.resolveTarget targets.keyClone 0 = pl.resolveTarget ops.keyCloneSym 0)
    (hstr_val_clone_tgt : pl.resolveTarget targets.strValClone 0 = pl.resolveTarget ops.strValCloneSym 0)
    (hvec_val_clone_tgt : pl.resolveTarget targets.vecValClone 0 = pl.resolveTarget ops.vecValCloneSym 0)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (depthBound height : Nat) (node : BTreeNode K V)
    (sretPtr : BitVec 64) (b0 : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeMap24x32CloneSubtreeSpec ops nodePtr parentPtr parentIdx? depthBound height node
        sretPtr b0) := by
  let pl' := pullPlacementBTreeMap24x32 pl btreeMap24x32CloneSubtreeCanonAtom atom targets.symMap
  have hNoAlloc : pl'.symAddr btreeSymNoAllocShim = pl.symAddr ops.allocOps.noAllocSym := by
    have h := pullPlacementBTreeMap24x32_resolveTarget_noAllocShim pl
      btreeMap24x32CloneSubtreeCanonAtom atom targets.symMap false 0
    have hMap : targets.symMap btreeSymNoAllocShim = targets.noAllocShim := by
      simp [BTreeMap24x32CloneTargets.symMap]
    rw [hMap, hno_alloc_tgt] at h
    simpa [pl', LinkPlacement.resolveTarget, LinkPlacement.targetBase] using h
  have hAlloc : pl'.symAddr btreeSymAlloc = pl.symAddr ops.allocOps.allocSym := by
    have h := pullPlacementBTreeMap24x32_resolveTarget_alloc pl
      btreeMap24x32CloneSubtreeCanonAtom atom targets.symMap false 0
    have hMap : targets.symMap btreeSymAlloc = targets.alloc := by
      simp [BTreeMap24x32CloneTargets.symMap, btreeSymAlloc, btreeSymNoAllocShim]
    rw [hMap, halloc_tgt] at h
    simpa [pl', LinkPlacement.resolveTarget, LinkPlacement.targetBase] using h
  have hKeyClone : pl'.resolveTarget (.sym btreeSymKeyClone false) 0 =
      pl.resolveTarget ops.keyCloneSym 0 := by
    have h := pullPlacementBTreeMap24x32_resolveTarget_keyClone pl
      btreeMap24x32CloneSubtreeCanonAtom atom targets.symMap false 0
    have hMap : targets.symMap btreeSymKeyClone = targets.keyClone := by
      simp [BTreeMap24x32CloneTargets.symMap, btreeSymKeyClone, btreeSymAlloc, btreeSymNoAllocShim]
    rw [hMap, hkey_clone_tgt] at h
    exact h
  have hStrValClone : pl'.resolveTarget (.sym btreeSymStrValClone false) 0 =
      pl.resolveTarget ops.strValCloneSym 0 := by
    have h := pullPlacementBTreeMap24x32_resolveTarget_strValClone pl
      btreeMap24x32CloneSubtreeCanonAtom atom targets.symMap false 0
    have hMap : targets.symMap btreeSymStrValClone = targets.strValClone := by
      simp [BTreeMap24x32CloneTargets.symMap, btreeSymStrValClone, btreeSymKeyClone,
        btreeSymAlloc, btreeSymNoAllocShim]
    rw [hMap, hstr_val_clone_tgt] at h
    exact h
  have hVecValClone : pl'.resolveTarget (.sym btreeSymVecValClone false) 0 =
      pl.resolveTarget ops.vecValCloneSym 0 := by
    have h := pullPlacementBTreeMap24x32_resolveTarget_vecValClone pl
      btreeMap24x32CloneSubtreeCanonAtom atom targets.symMap false 0
    have hMap : targets.symMap btreeSymVecValClone = targets.vecValClone := by
      simp [BTreeMap24x32CloneTargets.symMap, btreeSymVecValClone, btreeSymStrValClone,
        btreeSymKeyClone, btreeSymAlloc, btreeSymNoAllocShim]
    rw [hMap, hvec_val_clone_tgt] at h
    exact h
  let ops' : BTreeMap24x32CloneOps K V B onExit pl' :=
    ops.rebind btreeSymNoAllocShim btreeSymAlloc
      (.sym btreeSymKeyClone false) (.sym btreeSymStrValClone false) (.sym btreeSymVecValClone false)
      hNoAlloc hAlloc hKeyClone hStrValClone hVecValClone
  have hCode' : ctx ⊢ CodeAtomLoaded btreeMap24x32CloneSubtreeCanonAtom pl' :=
    Entails.trans hcode (codeAtomLoaded_of_isBTreeMap24x32CloneSubtreeAtom hmatch)
  have hCanon := btreeMap24x32_clone_subtree_canon_ok ops' hCode' hven hops_ctx
    rfl rfl
    (by simp [ops', BTreeMap24x32CloneOps.rebind, LinkPlacement.resolveTarget, LinkPlacement.targetBase])
    (by simp [ops', BTreeMap24x32CloneOps.rebind, LinkPlacement.resolveTarget, LinkPlacement.targetBase])
    (by simp [ops', BTreeMap24x32CloneOps.rebind, LinkPlacement.resolveTarget, LinkPlacement.targetBase])
    nodePtr parentPtr parentIdx? depthBound height node sretPtr b0
  dsimp only [pl', ops', BTreeMap24x32CloneOps.rebind, BTreeAllocOps.rebind,
    btreeMap24x32CloneSubtreeSpec, btreeMap24x32CloneSubtreeStackNeed] at hCanon ⊢
  rw [pullPlacementBTreeMap24x32_atomAddr_self] at hCanon
  exact hCanon

/-- Placement-generic `AbiCallOk` contract for any atom matching `isBTreeMap24x32CloneSubtreeAtom`
    with loaded veneers (`AtomVeneersLoaded`). -/
public theorem btreeMap24x32_clone_subtree_atom_ok {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (targets : BTreeMap24x32CloneTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32CloneSubtreeAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr ops.allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr ops.allocOps.allocSym)
    (hkey_clone_tgt : pl.resolveTarget targets.keyClone 0 = pl.resolveTarget ops.keyCloneSym 0)
    (hstr_val_clone_tgt : pl.resolveTarget targets.strValClone 0 = pl.resolveTarget ops.strValCloneSym 0)
    (hvec_val_clone_tgt : pl.resolveTarget targets.vecValClone 0 = pl.resolveTarget ops.vecValCloneSym 0)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (depthBound height : Nat) (node : BTreeNode K V)
    (sretPtr : BitVec 64) (b0 : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeMap24x32CloneSubtreeSpec ops nodePtr parentPtr parentIdx? depthBound height node
        sretPtr b0) :=
  btreeMap24x32_clone_subtree_atom_ok_live ops targets atom hmatch hcode
    (Entails.trans (Entails.trans hven (atomVeneersLoaded_of_isBTreeMap24x32CloneSubtreeAtom hmatch))
      atomLiveVeneersLoaded_of_atomVeneersLoaded)
    hops_ctx hno_alloc_tgt halloc_tgt hkey_clone_tgt hstr_val_clone_tgt hvec_val_clone_tgt
    nodePtr parentPtr parentIdx? depthBound height node sretPtr b0

/-- Placement-generic `AbiCallOk` contract for any atom matching `isBTreeMap24x32CloneSubtreeAtom`
    in a veneer-free link placement (`∀ off, pl.veneerAt atom.id off = none`). -/
public theorem btreeMap24x32_clone_subtree_atom_ok_no_veneers {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (targets : BTreeMap24x32CloneTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32CloneSubtreeAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr ops.allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr ops.allocOps.allocSym)
    (hkey_clone_tgt : pl.resolveTarget targets.keyClone 0 = pl.resolveTarget ops.keyCloneSym 0)
    (hstr_val_clone_tgt : pl.resolveTarget targets.strValClone 0 = pl.resolveTarget ops.strValCloneSym 0)
    (hvec_val_clone_tgt : pl.resolveTarget targets.vecValClone 0 = pl.resolveTarget ops.vecValCloneSym 0)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (depthBound height : Nat) (node : BTreeNode K V)
    (sretPtr : BitVec 64) (b0 : B) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeMap24x32CloneSubtreeSpec ops nodePtr parentPtr parentIdx? depthBound height node
        sretPtr b0) :=
  btreeMap24x32_clone_subtree_atom_ok_live ops targets atom hmatch hcode
    (atomLiveVeneersLoaded_of_isBTreeMap24x32CloneSubtree_no_veneers ctx hven)
    hops_ctx hno_alloc_tgt halloc_tgt hkey_clone_tgt hstr_val_clone_tgt hvec_val_clone_tgt
    nodePtr parentPtr parentIdx? depthBound height node sretPtr b0

/-- ProofLib V2 `FnSpecAt` contract for `BTreeMap<K, TaggedVal32>::clone_subtree`
    (`btreeMap24x32CloneSubtreeCallSpec`, `CallSig.sret 2`) with loaded veneers. -/
public theorem btreeMap24x32_clone_subtree_fnSpecAt {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (targets : BTreeMap24x32CloneTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32CloneSubtreeAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr ops.allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr ops.allocOps.allocSym)
    (hkey_clone_tgt : pl.resolveTarget targets.keyClone 0 = pl.resolveTarget ops.keyCloneSym 0)
    (hstr_val_clone_tgt : pl.resolveTarget targets.strValClone 0 = pl.resolveTarget ops.strValCloneSym 0)
    (hvec_val_clone_tgt : pl.resolveTarget targets.vecValClone 0 = pl.resolveTarget ops.vecValCloneSym 0)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (depthBound height : Nat) (node : BTreeNode K V)
    (sretPtr : BitVec 64) (b0 : B) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (btreeMap24x32CloneSubtreeCallSpec ops nodePtr parentPtr parentIdx? depthBound height node
        sretPtr b0) :=
  fnSpecAt_of_abiCallOk_sret 2
    (btreeMap24x32_clone_subtree_atom_ok ops targets atom hmatch hcode hven hops_ctx
      hno_alloc_tgt halloc_tgt hkey_clone_tgt hstr_val_clone_tgt hvec_val_clone_tgt
      nodePtr parentPtr parentIdx? depthBound height node sretPtr b0)
    (fun _ => rfl) (fun _ _ => rfl)

/-- ProofLib V2 `FnSpecAt` contract for `BTreeMap<K, TaggedVal32>::clone_subtree`
    in a veneer-free link placement. -/
public theorem btreeMap24x32_clone_subtree_fnSpecAt_no_veneers {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : BTreeMap24x32CloneOps K V B onExit pl)
    (targets : BTreeMap24x32CloneTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32CloneSubtreeAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hno_alloc_tgt : pl.resolveTarget targets.noAllocShim 0 = pl.symAddr ops.allocOps.noAllocSym)
    (halloc_tgt : pl.resolveTarget targets.alloc 0 = pl.symAddr ops.allocOps.allocSym)
    (hkey_clone_tgt : pl.resolveTarget targets.keyClone 0 = pl.resolveTarget ops.keyCloneSym 0)
    (hstr_val_clone_tgt : pl.resolveTarget targets.strValClone 0 = pl.resolveTarget ops.strValCloneSym 0)
    (hvec_val_clone_tgt : pl.resolveTarget targets.vecValClone 0 = pl.resolveTarget ops.vecValCloneSym 0)
    (nodePtr parentPtr : BitVec 64) (parentIdx? : Option Nat)
    (depthBound height : Nat) (node : BTreeNode K V)
    (sretPtr : BitVec 64) (b0 : B) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (btreeMap24x32CloneSubtreeCallSpec ops nodePtr parentPtr parentIdx? depthBound height node
        sretPtr b0) :=
  fnSpecAt_of_abiCallOk_sret 2
    (btreeMap24x32_clone_subtree_atom_ok_no_veneers ops targets atom hmatch hcode hven hops_ctx
      hno_alloc_tgt halloc_tgt hkey_clone_tgt hstr_val_clone_tgt hvec_val_clone_tgt
      nodePtr parentPtr parentIdx? depthBound height node sretPtr b0)
    (fun _ => rfl) (fun _ _ => rfl)

end VerifiedLibraries.RustStd.BTreeMap
