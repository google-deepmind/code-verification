/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32Atoms
public import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32Defs
public import ProofLib.Arm64.ABI.V2

import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32BulkStealLeft
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32BulkStealRight
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32Merge
import VerifiedLibraries.RustStd.Proofs.Collections.BTreeMap24x32RemoveLeafKvLoop
import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd.Proofs.V5Helpers
import VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32RemoveLeafKvDecomp
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Sep.Focus

set_option autoImplicit false

open AsmCore AsmCore.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5 ProofLib.Core.V5
open VerifiedLibraries.MuslRust VerifiedLibraries.RustStd.Pure VerifiedLibraries.RustStd.Pure.BTree
open VerifiedLibraries.RustStd.Collections
open VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32RemoveLeafKvDecomp

namespace VerifiedLibraries.RustStd.BTreeMap

/-! ## 1. External Callee Family Specs, `Arm64EnvCtx`, & `Arm64ProgLinked` -/

private structure RlkMemmoveParam where
  base : BitVec 64
  bufBs : List (BitVec 8)
  dstOff : Nat
  srcOff : Nat

private structure RlkMemcpyParam where
  srcBs : List (BitVec 8)

private structure RlkDeallocParam (B : Type) where
  b : B
  ptr : BitVec 64
  sz : Nat
  hsz : 8 ≤ sz

private structure RlkBulkStealParam where
  ctxPtr : BitVec 64
  parentPtr : BitVec 64
  leftEdgeIdx : Nat
  childH : Nat
  leftPtr : BitVec 64
  rightPtr : BitVec 64
  sepK : List (BitVec 8)
  sepV : List (BitVec 8)
  lVals : List (List (BitVec 8))
  lKeys : List (List (BitVec 8))
  rVals : List (List (BitVec 8))
  rKeys : List (List (BitVec 8))
  lEdges : List (BitVec 64)
  rEdges : List (BitVec 64)
  count : Nat

private structure RlkMergeParam (B : Type) where
  ctxPtr : BitVec 64
  sretPtr : BitVec 64
  parentPtr : BitVec 64
  leftEdgeIdx : Nat
  childH : Nat
  leftPtr : BitVec 64
  rightPtr : BitVec 64
  isRight : Bool
  trackedIdx : Nat
  pVals : List (List (BitVec 8))
  pKeys : List (List (BitVec 8))
  lVals : List (List (BitVec 8))
  lKeys : List (List (BitVec 8))
  rVals : List (List (BitVec 8))
  rKeys : List (List (BitVec 8))
  pEdges : List (BitVec 64)
  lEdges : List (BitVec 64)
  rEdges : List (BitVec 64)
  b0 : B

private def rlkMemmovePre (p : RlkMemmoveParam) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [x0, x1, x2] =>
    ⌜x0 = p.base + BitVec.ofNat 64 p.dstOff ∧
      x1 = p.base + BitVec.ofNat 64 p.srcOff ∧
      p.dstOff + x2.toNat ≤ p.bufBs.length ∧
      p.srcOff + x2.toNat ≤ p.bufBs.length ∧
      x2.toNat < 2 ^ 63 ∧
      p.base.toNat + p.bufBs.length ≤ 2 ^ 64⌝ ∗
    ptsTo p.base .full p.bufBs
  | _ => ⌜False⌝

private def rlkMemmovePost (p : RlkMemmoveParam) (xs _ : List (BitVec 64)) : SepProp :=
  match xs with
  | [_, _, x2] =>
    ptsTo p.base .full
      (AtomSep.Pure.writeSlice p.bufBs p.dstOff
        (AtomSep.Pure.readSlice p.bufBs p.srcOff x2.toNat))
  | _ => ⌜False⌝

private def rlkMemcpyPre (p : RlkMemcpyParam) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [x0, x1, x2] =>
    ⌜p.srcBs.length = x2.toNat ∧
      x0.toNat + x2.toNat ≤ 2 ^ 64 ∧
      x1.toNat + x2.toNat ≤ 2 ^ 64⌝ ∗
    ptsToUninit x0 x2.toNat ∗
    ptsTo x1 .full p.srcBs
  | _ => ⌜False⌝

private def rlkMemcpyPost (p : RlkMemcpyParam) (xs _ : List (BitVec 64)) : SepProp :=
  match xs with
  | [x0, x1, _] =>
    ptsTo x0 .full p.srcBs ∗
    ptsTo x1 .full p.srcBs
  | _ => ⌜False⌝

private def rlkDeallocPre {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (deallocOps : BTreeDeallocOps B onExit pl)
    (p : RlkDeallocParam B) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [x0, x1, x2] =>
    ⌜x0 = p.ptr ∧ x1 = BitVec.ofNat 64 p.sz ∧ x2 = 8#64⌝ ∗
    ptsToUninit p.ptr p.sz ∗ deallocOps.block p.ptr p.sz ∗ deallocOps.pool p.b
  | _ => ⌜False⌝

private def rlkDeallocPost {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (deallocOps : BTreeDeallocOps B onExit pl)
    (p : RlkDeallocParam B) (_ _ : List (BitVec 64)) : SepProp :=
  ∃ₛ b' : B, ⌜deallocOps.deallocStep p.b p.sz b'⌝ ∗ deallocOps.pool b'

private def rlkBulkStealLeftPre (p : RlkBulkStealParam) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [x0, x1] =>
    ⌜x0 = p.ctxPtr ∧ x1 = BitVec.ofNat 64 p.count ∧
      1 ≤ p.count ∧ p.count ≤ p.lKeys.length ∧
      p.rKeys.length + p.count ≤ BTREE_CAPACITY ∧ p.lKeys.length ≤ BTREE_CAPACITY ∧
      p.leftEdgeIdx < BTREE_CAPACITY ∧ p.childH + 1 < 2 ^ 64 ∧
      p.sepK.length = 24 ∧ p.sepV.length = 32⌝ ∗
    BTreeBalancingCtxHdrAt p.ctxPtr p.parentPtr (p.childH + 1) p.leftEdgeIdx
      p.leftPtr p.childH p.rightPtr p.childH ∗
    ptsTo (btreeLayout24x32.keyPtr p.parentPtr p.leftEdgeIdx) .full p.sepK ∗
    ptsTo (btreeLayout24x32.valPtr p.parentPtr p.leftEdgeIdx) .full p.sepV ∗
    BTreeRawNodeSlotsAt btreeLayout24x32 p.leftPtr p.lVals p.lKeys p.lKeys.length ∗
    BTreeRawNodeSlotsAt btreeLayout24x32 p.rightPtr p.rVals p.rKeys p.rKeys.length ∗
    (if p.childH = 0 then emp else
      ⌜p.lEdges.length = p.lKeys.length + 1 ∧ p.rEdges.length = p.rKeys.length + 1⌝ ∗
      BTreeRawEdgesSlotsAt btreeLayout24x32 p.leftPtr p.lEdges ∗
      BTreeRawEdgesSlotsAt btreeLayout24x32 p.rightPtr p.rEdges ∗
      BTreeParentHdrsAt btreeLayout24x32 p.leftPtr (p.lKeys.length - p.count + 1)
        (p.lEdges.drop (p.lKeys.length - p.count + 1)) ∗
      BTreeParentHdrsAt btreeLayout24x32 p.rightPtr 0 p.rEdges)
  | _ => ⌜False⌝

private def rlkBulkStealLeftPost (p : RlkBulkStealParam) (_ _ : List (BitVec 64)) : SepProp :=
  BTreeBalancingCtxHdrAt p.ctxPtr p.parentPtr (p.childH + 1) p.leftEdgeIdx
    p.leftPtr p.childH p.rightPtr p.childH ∗
  ptsTo (btreeLayout24x32.keyPtr p.parentPtr p.leftEdgeIdx) .full
    (p.lKeys.getD (p.lKeys.length - p.count) []) ∗
  ptsTo (btreeLayout24x32.valPtr p.parentPtr p.leftEdgeIdx) .full
    (p.lVals.getD (p.lKeys.length - p.count) []) ∗
  BTreeRawNodeSlotsAt btreeLayout24x32 p.leftPtr
    (bslNewLeft p.lVals p.count) (bslNewLeft p.lKeys p.count) (p.lKeys.length - p.count) ∗
  BTreeRawNodeSlotsAt btreeLayout24x32 p.rightPtr
    (bslNewRight p.lVals p.sepV p.rVals p.count) (bslNewRight p.lKeys p.sepK p.rKeys p.count)
    (p.rKeys.length + p.count) ∗
  (if p.childH = 0 then emp else
    BTreeRawEdgesSlotsAt btreeLayout24x32 p.leftPtr (bslNewLeftEdges p.lEdges p.count) ∗
    BTreeRawEdgesSlotsAt btreeLayout24x32 p.rightPtr (bslNewRightEdges p.lEdges p.rEdges p.count) ∗
    BTreeParentHdrsAt btreeLayout24x32 p.rightPtr 0 (bslNewRightEdges p.lEdges p.rEdges p.count))

private def rlkBulkStealRightPre (p : RlkBulkStealParam) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [x0, x1] =>
    ⌜x0 = p.ctxPtr ∧ x1 = BitVec.ofNat 64 p.count ∧
      1 ≤ p.count ∧ p.count ≤ p.rKeys.length ∧
      p.lKeys.length + p.count ≤ BTREE_CAPACITY ∧ p.rKeys.length ≤ BTREE_CAPACITY ∧
      (p.childH = 0 ∨ p.count ≤ 5) ∧
      p.leftEdgeIdx < BTREE_CAPACITY ∧ p.childH + 1 < 2 ^ 64 ∧
      p.sepK.length = 24 ∧ p.sepV.length = 32⌝ ∗
    BTreeBalancingCtxHdrAt p.ctxPtr p.parentPtr (p.childH + 1) p.leftEdgeIdx
      p.leftPtr p.childH p.rightPtr p.childH ∗
    ptsTo (btreeLayout24x32.keyPtr p.parentPtr p.leftEdgeIdx) .full p.sepK ∗
    ptsTo (btreeLayout24x32.valPtr p.parentPtr p.leftEdgeIdx) .full p.sepV ∗
    BTreeRawNodeSlotsAt btreeLayout24x32 p.leftPtr p.lVals p.lKeys p.lKeys.length ∗
    BTreeRawNodeSlotsAt btreeLayout24x32 p.rightPtr p.rVals p.rKeys p.rKeys.length ∗
    (if p.childH = 0 then emp else
      ⌜p.lEdges.length = p.lKeys.length + 1 ∧ p.rEdges.length = p.rKeys.length + 1⌝ ∗
      BTreeRawEdgesSlotsAt btreeLayout24x32 p.leftPtr p.lEdges ∗
      BTreeRawEdgesSlotsAt btreeLayout24x32 p.rightPtr p.rEdges ∗
      BTreeParentHdrsAt btreeLayout24x32 p.rightPtr 0 p.rEdges)
  | _ => ⌜False⌝

private def rlkBulkStealRightPost (p : RlkBulkStealParam) (_ _ : List (BitVec 64)) : SepProp :=
  BTreeBalancingCtxHdrAt p.ctxPtr p.parentPtr (p.childH + 1) p.leftEdgeIdx
    p.leftPtr p.childH p.rightPtr p.childH ∗
  ptsTo (btreeLayout24x32.keyPtr p.parentPtr p.leftEdgeIdx) .full (p.rKeys.getD (p.count - 1) []) ∗
  ptsTo (btreeLayout24x32.valPtr p.parentPtr p.leftEdgeIdx) .full (p.rVals.getD (p.count - 1) []) ∗
  BTreeRawNodeSlotsAt btreeLayout24x32 p.leftPtr
    (bsrNewLeft p.lVals p.sepV p.rVals p.count) (bsrNewLeft p.lKeys p.sepK p.rKeys p.count)
    (p.lKeys.length + p.count) ∗
  BTreeRawNodeSlotsAt btreeLayout24x32 p.rightPtr
    (bsrNewRight p.rVals p.count) (bsrNewRight p.rKeys p.count) (p.rKeys.length - p.count) ∗
  (if p.childH = 0 then emp else
    BTreeRawEdgesSlotsAt btreeLayout24x32 p.leftPtr (bsrNewLeftEdges p.lEdges p.rEdges p.count) ∗
    BTreeRawEdgesSlotsAt btreeLayout24x32 p.rightPtr (bsrNewRightEdges p.rEdges p.count) ∗
    BTreeParentHdrsAt btreeLayout24x32 p.leftPtr (p.lKeys.length + 1) (p.rEdges.take p.count) ∗
    BTreeParentHdrsAt btreeLayout24x32 p.rightPtr 0 (p.rEdges.drop p.count))

private def rlkMergePre {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (deallocOps : BTreeDeallocOps B onExit pl)
    (p : RlkMergeParam B) (sretPtr : BitVec 64) (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [x0, x1, x2] =>
    ⌜x0 = p.ctxPtr ∧
      x1 = (if p.isRight then 1#64 else 0#64) ∧
      x2 = BitVec.ofNat 64 p.trackedIdx ∧
      sretPtr = p.sretPtr ∧
      p.leftEdgeIdx < p.pKeys.length ∧ p.pKeys.length ≤ BTREE_CAPACITY ∧
      p.lKeys.length + 1 + p.rKeys.length ≤ BTREE_CAPACITY ∧
      p.trackedIdx ≤ (if p.isRight then p.rKeys.length else p.lKeys.length) ∧
      p.childH + 1 < 2 ^ 64 ∧
      p.pEdges.length = p.pKeys.length + 1 ∧
      p.pEdges[p.leftEdgeIdx]? = some p.leftPtr ∧
      p.pEdges[p.leftEdgeIdx + 1]? = some p.rightPtr ∧
      p.sretPtr ≠ 0#64 ∧ p.sretPtr.toNat % 8 = 0 ∧ p.sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    BTreeBalancingCtxHdrAt p.ctxPtr p.parentPtr (p.childH + 1) p.leftEdgeIdx
      p.leftPtr p.childH p.rightPtr p.childH ∗
    ptsToUninit p.sretPtr 24 ∗
    deallocOps.pool p.b0 ∗
    BTreeRawNodeSlotsAt btreeLayout24x32 p.parentPtr p.pVals p.pKeys p.pKeys.length ∗
    BTreeRawEdgesSlotsAt btreeLayout24x32 p.parentPtr p.pEdges ∗
    BTreeParentHdrsAt btreeLayout24x32 p.parentPtr (p.leftEdgeIdx + 2) (p.pEdges.drop (p.leftEdgeIdx + 2)) ∗
    BTreeRawNodeSlotsAt btreeLayout24x32 p.leftPtr p.lVals p.lKeys p.lKeys.length ∗
    BTreeRawNodeSlotsAt btreeLayout24x32 p.rightPtr p.rVals p.rKeys p.rKeys.length ∗
    BTreeParentHdrAt btreeLayout24x32 p.rightPtr p.parentPtr (some (p.leftEdgeIdx + 1)) ∗
    deallocOps.block p.rightPtr (nodeAllocBytes24x32 p.childH) ∗
    (if p.childH = 0 then emp else
      ⌜p.lEdges.length = p.lKeys.length + 1 ∧ p.rEdges.length = p.rKeys.length + 1⌝ ∗
      BTreeRawEdgesSlotsAt btreeLayout24x32 p.leftPtr p.lEdges ∗
      BTreeRawEdgesSlotsAt btreeLayout24x32 p.rightPtr p.rEdges ∗
      BTreeParentHdrsAt btreeLayout24x32 p.rightPtr 0 p.rEdges)
  | _ => ⌜False⌝

private def rlkMergePost {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (deallocOps : BTreeDeallocOps B onExit pl)
    (p : RlkMergeParam B) (_ : BitVec 64) (_ : List (BitVec 64)) : SepProp :=
  ∃ₛ b1 : B,
    ⌜deallocOps.deallocStep p.b0 (nodeAllocBytes24x32 p.childH) b1⌝ ∗
    deallocOps.pool b1 ∗
    BTreeBalancingCtxHdrAt p.ctxPtr p.parentPtr (p.childH + 1) p.leftEdgeIdx
      p.leftPtr p.childH p.rightPtr p.childH ∗
    BTreeMergeTrackingSretAt p.sretPtr p.leftPtr p.childH
      ((if p.isRight then p.lKeys.length + 1 else 0) + p.trackedIdx) ∗
    BTreeRawNodeSlotsAt btreeLayout24x32 p.parentPtr
      (mtNewParent p.pVals p.leftEdgeIdx) (mtNewParent p.pKeys p.leftEdgeIdx) (p.pKeys.length - 1) ∗
    BTreeRawEdgesSlotsAt btreeLayout24x32 p.parentPtr (mtNewParentEdges p.pEdges p.leftEdgeIdx) ∗
    BTreeParentHdrsAt btreeLayout24x32 p.parentPtr (p.leftEdgeIdx + 1) (p.pEdges.drop (p.leftEdgeIdx + 2)) ∗
    BTreeRawNodeSlotsAt btreeLayout24x32 p.leftPtr
      (mtNewLeft p.lVals (p.pVals.getD p.leftEdgeIdx []) p.rVals)
      (mtNewLeft p.lKeys (p.pKeys.getD p.leftEdgeIdx []) p.rKeys)
      (p.lKeys.length + 1 + p.rKeys.length) ∗
    (if p.childH = 0 then emp else
      BTreeRawEdgesSlotsAt btreeLayout24x32 p.leftPtr (mtNewLeftEdges p.lEdges p.rEdges) ∗
      BTreeParentHdrsAt btreeLayout24x32 p.leftPtr (p.lKeys.length + 1) p.rEdges)

private def rlkMaxCalleeStack (deallocStackNeed : Nat) : Nat :=
  Nat.max 288 (176 + deallocStackNeed)

private def rlkStackOf (deallocStackNeed : Nat) : SymId → Nat
  | 0 => 0
  | 1 => 176 + deallocStackNeed
  | 2 => 288
  | 3 => 256
  | 4 => deallocStackNeed
  | 5 => 0
  | 6 => 416 + rlkMaxCalleeStack deallocStackNeed
  | _ => 0

private def rlkSymAddr (pl : LinkPlacement) (targets : BTreeRemoveLeafKvTargets)
    (atom : CodeAtom) : SymId → BitVec 64
  | 0 => pl.resolveTarget targets.memmove 0
  | 1 => pl.resolveTarget targets.mergeTracking 0
  | 2 => pl.resolveTarget targets.bulkStealLeft 0
  | 3 => pl.resolveTarget targets.bulkStealRight 0
  | 4 => pl.resolveTarget targets.dealloc 0
  | 5 => pl.resolveTarget targets.memcpy 0
  | 6 => pl.atomAddr atom.id
  | _ => 0#64

private def rlkBaseEnv (pl : LinkPlacement) (targets : BTreeRemoveLeafKvTargets)
    (atom : CodeAtom) : Arm64EnvCtx :=
  Arm64EnvCtx.empty (rlkSymAddr pl targets atom) btreeMap24x32RemoveLeafKv_ccTable

private def rlkExt {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (deallocOps : BTreeDeallocOps B onExit pl)
    (targets : BTreeRemoveLeafKvTargets) (atom : CodeAtom) : Arm64EnvCtx :=
  let e0 := (rlkBaseEnv pl targets atom).withCallFam 0 1 fun p : RlkMemmoveParam =>
    mkV4GprSpec 1 3 0 (rlkMemmovePre p) (rlkMemmovePost p)
  let e1 := e0.withCallFam 5 1 fun p : RlkMemcpyParam =>
    mkV4GprSpec 1 3 0 (rlkMemcpyPre p) (rlkMemcpyPost p)
  let e2 := e1.withCallFam 4 1 fun p : RlkDeallocParam B =>
    mkV4GprSpec 1 3 0 (rlkDeallocPre deallocOps p) (rlkDeallocPost deallocOps p)
  let e3 := e2.withCallFam 2 3 fun p : RlkBulkStealParam =>
    mkV4GprSpec 3 2 0 (rlkBulkStealLeftPre p) (rlkBulkStealLeftPost p)
  let e4 := e3.withCallFam 3 3 fun p : RlkBulkStealParam =>
    mkV4GprSpec 3 2 0 (rlkBulkStealRightPre p) (rlkBulkStealRightPost p)
  e4.withCallFam 1 2 fun p : RlkMergeParam B =>
    mkV4SretSpec 2 3 (rlkMergePre deallocOps p) (rlkMergePost deallocOps p)

private def rlkMidFn : MidFn where
  fn := btreeMap24x32RemoveLeafKv_l2
  cc := 0
  abPred := FrameChunksAbLayout btreeMap24x32RemoveLeafKv_hints.frameSize
    btreeMap24x32RemoveLeafKv_hints.chunks

private def rlkProg : MidProg :=
  MidProg.add MidProg.empty 6 rlkMidFn

private theorem rlk_cc0_eq :
    btreeMap24x32RemoveLeafKv_ccTable.lookup 0 = some (aapcs64Sret 2) := by
  decide

private theorem rlk_cc1_eq :
    btreeMap24x32RemoveLeafKv_ccTable.lookup 1 = some (aapcs64CallConv 3 0 0 0 false) := by
  decide

private theorem rlk_cc2_eq :
    btreeMap24x32RemoveLeafKv_ccTable.lookup 2 = some (aapcs64Sret 3) := by
  decide

private theorem rlk_cc3_eq :
    btreeMap24x32RemoveLeafKv_ccTable.lookup 3 = some (aapcs64CallConv 2 0 0 0 false) := by
  decide

private theorem rlk_cc_eq :
    btreeMap24x32RemoveLeafKv_cc = aapcs64Sret 2 := by
  decide

private theorem rlkExt_memmove {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (deallocOps : BTreeDeallocOps B onExit pl) (targets : BTreeRemoveLeafKvTargets) (atom : CodeAtom)
    (p : RlkMemmoveParam) :
    (rlkExt deallocOps targets atom).calls 0 1
      (mkV4GprSpec 1 3 0 (rlkMemmovePre p) (rlkMemmovePost p)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
      (Arm64EnvCtx.withCallFam_self _ 0 1 _ p)))))

private theorem rlkExt_memcpy {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (deallocOps : BTreeDeallocOps B onExit pl) (targets : BTreeRemoveLeafKvTargets) (atom : CodeAtom)
    (p : RlkMemcpyParam) :
    (rlkExt deallocOps targets atom).calls 5 1
      (mkV4GprSpec 1 3 0 (rlkMemcpyPre p) (rlkMemcpyPost p)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ 5 1 _ p))))

private theorem rlkExt_dealloc {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (deallocOps : BTreeDeallocOps B onExit pl) (targets : BTreeRemoveLeafKvTargets) (atom : CodeAtom)
    (p : RlkDeallocParam B) :
    (rlkExt deallocOps targets atom).calls 4 1
      (mkV4GprSpec 1 3 0 (rlkDeallocPre deallocOps p) (rlkDeallocPost deallocOps p)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_self _ 4 1 _ p)))

private theorem rlkExt_bulkStealLeft {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (deallocOps : BTreeDeallocOps B onExit pl) (targets : BTreeRemoveLeafKvTargets) (atom : CodeAtom)
    (p : RlkBulkStealParam) :
    (rlkExt deallocOps targets atom).calls 2 3
      (mkV4GprSpec 3 2 0 (rlkBulkStealLeftPre p) (rlkBulkStealLeftPost p)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCallFam_self _ 2 3 _ p))

private theorem rlkExt_bulkStealRight {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (deallocOps : BTreeDeallocOps B onExit pl) (targets : BTreeRemoveLeafKvTargets) (atom : CodeAtom)
    (p : RlkBulkStealParam) :
    (rlkExt deallocOps targets atom).calls 3 3
      (mkV4GprSpec 3 2 0 (rlkBulkStealRightPre p) (rlkBulkStealRightPost p)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ 3 3 _ p)

private theorem rlkExt_merge {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (deallocOps : BTreeDeallocOps B onExit pl) (targets : BTreeRemoveLeafKvTargets) (atom : CodeAtom)
    (p : RlkMergeParam B) :
    (rlkExt deallocOps targets atom).calls 1 2
      (mkV4SretSpec 2 3 (rlkMergePre deallocOps p) (rlkMergePost deallocOps p)) :=
  Arm64EnvCtx.withCallFam_self _ 1 2 _ p

private abbrev v64 (x : BitVec 64) : Val := .int .w64 x

private theorem rlk_call_memmove {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {deallocOps : BTreeDeallocOps B onExit pl} {targets : BTreeRemoveLeafKvTargets}
    {atom : CodeAtom} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {argVars : List VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {Pre F : SepProp}
    {x0 x1 x2 : BitVec 64} (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat)
    (hArgs : envGetList env argVars = [v64 x0, v64 x1, v64 x2])
    (hX0 : x0 = base + BitVec.ofNat 64 dstOff)
    (hX1 : x1 = base + BitVec.ofNat 64 srcOff)
    (hDst : dstOff + x2.toNat ≤ bufBs.length)
    (hSrc : srcOff + x2.toNat ≤ bufBs.length)
    (hLt : x2.toNat < 2 ^ 63)
    (hBd : base.toNat + bufBs.length ≤ 2 ^ 64)
    (hPre : Pre ⊢ ptsTo base .full bufBs ∗ F)
    (hCont : (ptsTo base .full (AtomSep.Pure.writeSlice bufBs dstOff
        (AtomSep.Pure.readSlice bufBs srcOff x2.toNat)) ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased rlkProg (rlkExt deallocOps targets atom) cfg
        (fun oc _ => onExit oc)) .erased (rlkExt deallocOps targets atom) cfg ab
        (fun oc _ => onExit oc) rest env k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased rlkProg (rlkExt deallocOps targets atom) cfg
        (fun oc _ => onExit oc)) .erased (rlkExt deallocOps targets atom) cfg ab
        (fun oc _ => onExit oc) (.call 0 1 argVars :: rest) env k := by
  refine wpProgOps_call_ext_gpr0 (xs := [x0, x1, x2]) (F := F)
    (by decide) (rlkExt_memmove deallocOps targets atom ⟨base, bufBs, dstOff, srcOff⟩)
    hArgs rfl ?_ ?_
  · refine Entails.trans hPre (sepConj_mono ?_ Entails.rfl)
    exact pure_sepConj_intro_left ⟨hX0, hX1, hDst, hSrc, hLt, hBd⟩ Entails.rfl
  · exact hCont

private theorem rlk_call_memcpy {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {deallocOps : BTreeDeallocOps B onExit pl} {targets : BTreeRemoveLeafKvTargets}
    {atom : CodeAtom} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {argVars : List VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {Pre F : SepProp}
    {x0 x1 x2 : BitVec 64} (srcBs : List (BitVec 8))
    (hArgs : envGetList env argVars = [v64 x0, v64 x1, v64 x2])
    (hLen : srcBs.length = x2.toNat)
    (hBd0 : x0.toNat + x2.toNat ≤ 2 ^ 64)
    (hBd1 : x1.toNat + x2.toNat ≤ 2 ^ 64)
    (hPre : Pre ⊢ ptsToUninit x0 x2.toNat ∗ ptsTo x1 .full srcBs ∗ F)
    (hCont : (ptsTo x0 .full srcBs ∗ ptsTo x1 .full srcBs ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased rlkProg (rlkExt deallocOps targets atom) cfg
        (fun oc _ => onExit oc)) .erased (rlkExt deallocOps targets atom) cfg ab
        (fun oc _ => onExit oc) rest env k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased rlkProg (rlkExt deallocOps targets atom) cfg
        (fun oc _ => onExit oc)) .erased (rlkExt deallocOps targets atom) cfg ab
        (fun oc _ => onExit oc) (.call 5 1 argVars :: rest) env k := by
  refine wpProgOps_call_ext_gpr0 (xs := [x0, x1, x2]) (F := F)
    (by decide) (rlkExt_memcpy deallocOps targets atom ⟨srcBs⟩)
    hArgs rfl ?_ ?_
  · refine Entails.trans hPre (Entails.trans (Entails.of_eq (by sep_perm : _ =
      ((ptsToUninit x0 x2.toNat ∗ ptsTo x1 .full srcBs) ∗ F))) (sepConj_mono ?_ Entails.rfl))
    exact pure_sepConj_intro_left ⟨hLen, hBd0, hBd1⟩ Entails.rfl
  · dsimp only [rlkMemcpyPost]
    exact Entails.trans (Entails.of_eq (by sep_perm)) hCont

private theorem rlk_call_dealloc {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {deallocOps : BTreeDeallocOps B onExit pl} {targets : BTreeRemoveLeafKvTargets}
    {atom : CodeAtom} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {argVars : List VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {Pre F : SepProp}
    {ptr x1 : BitVec 64} (b : B) (sz : Nat) (hsz : 8 ≤ sz)
    (hArgs : envGetList env argVars = [v64 ptr, v64 x1, v64 8#64])
    (hX1 : x1 = BitVec.ofNat 64 sz)
    (hPre : Pre ⊢ |==> (ptsToUninit ptr sz ∗ deallocOps.block ptr sz ∗ deallocOps.pool b ∗ F))
    (hCont : ∀ b' : B, deallocOps.deallocStep b sz b' →
      (deallocOps.pool b' ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased rlkProg (rlkExt deallocOps targets atom) cfg
        (fun oc _ => onExit oc)) .erased (rlkExt deallocOps targets atom) cfg ab
        (fun oc _ => onExit oc) rest env k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased rlkProg (rlkExt deallocOps targets atom) cfg
        (fun oc _ => onExit oc)) .erased (rlkExt deallocOps targets atom) cfg ab
        (fun oc _ => onExit oc) (.call 4 1 argVars :: rest) env k := by
  refine wpProgOps_call_ext_gpr0_bupd (xs := [ptr, x1, 8#64]) (F := F)
    (by decide) (rlkExt_dealloc deallocOps targets atom ⟨b, ptr, sz, hsz⟩)
    hArgs rfl ?_ ?_
  · refine Entails.trans hPre (bupd_mono ?_)
    refine Entails.trans (Entails.of_eq (by sep_perm : _ =
      ((ptsToUninit ptr sz ∗ deallocOps.block ptr sz ∗ deallocOps.pool b) ∗ F)))
      (sepConj_mono ?_ Entails.rfl)
    exact pure_sepConj_intro_left ⟨rfl, hX1, rfl⟩ Entails.rfl
  · dsimp only [rlkDeallocPost]
    ipm enter as [[exists b', [pure hstep, hPool]], hF]
    ipm exit
    exact Entails.trans (sepConj_elim_right _ _) (hCont b' hstep)

private theorem rlk_call_bulkStealLeft {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {deallocOps : BTreeDeallocOps B onExit pl} {targets : BTreeRemoveLeafKvTargets}
    {atom : CodeAtom} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {argVars : List VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {Pre F : SepProp}
    {x0 x1 : BitVec 64} (p : RlkBulkStealParam)
    (hArgs : envGetList env argVars = [v64 x0, v64 x1])
    (hPre : Pre ⊢ rlkBulkStealLeftPre p [x0, x1] ∗ F)
    (hCont : (rlkBulkStealLeftPost p [x0, x1] [] ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased rlkProg (rlkExt deallocOps targets atom) cfg
        (fun oc _ => onExit oc)) .erased (rlkExt deallocOps targets atom) cfg ab
        (fun oc _ => onExit oc) rest env k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased rlkProg (rlkExt deallocOps targets atom) cfg
        (fun oc _ => onExit oc)) .erased (rlkExt deallocOps targets atom) cfg ab
        (fun oc _ => onExit oc) (.call 2 3 argVars :: rest) env k :=
  wpProgOps_call_ext_gpr0 (xs := [x0, x1]) (F := F)
    (by decide) (rlkExt_bulkStealLeft deallocOps targets atom p) hArgs rfl hPre hCont

private theorem rlk_call_bulkStealRight {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {deallocOps : BTreeDeallocOps B onExit pl} {targets : BTreeRemoveLeafKvTargets}
    {atom : CodeAtom} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {argVars : List VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {Pre F : SepProp}
    {x0 x1 : BitVec 64} (p : RlkBulkStealParam)
    (hArgs : envGetList env argVars = [v64 x0, v64 x1])
    (hPre : Pre ⊢ rlkBulkStealRightPre p [x0, x1] ∗ F)
    (hCont : (rlkBulkStealRightPost p [x0, x1] [] ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased rlkProg (rlkExt deallocOps targets atom) cfg
        (fun oc _ => onExit oc)) .erased (rlkExt deallocOps targets atom) cfg ab
        (fun oc _ => onExit oc) rest env k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased rlkProg (rlkExt deallocOps targets atom) cfg
        (fun oc _ => onExit oc)) .erased (rlkExt deallocOps targets atom) cfg ab
        (fun oc _ => onExit oc) (.call 3 3 argVars :: rest) env k :=
  wpProgOps_call_ext_gpr0 (xs := [x0, x1]) (F := F)
    (by decide) (rlkExt_bulkStealRight deallocOps targets atom p) hArgs rfl hPre hCont

private theorem rlk_call_merge {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {deallocOps : BTreeDeallocOps B onExit pl} {targets : BTreeRemoveLeafKvTargets}
    {atom : CodeAtom} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {argVars : List VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {Pre F : SepProp}
    {x0 x1 x2 sretPtr : BitVec 64} (p : RlkMergeParam B)
    (hArgs : envGetList env argVars = [v64 x0, v64 x1, v64 x2, v64 sretPtr])
    (hPre : Pre ⊢ |==> (rlkMergePre deallocOps p sretPtr [x0, x1, x2] ∗ F))
    (hCont : (rlkMergePost deallocOps p sretPtr [x0, x1, x2] ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased rlkProg (rlkExt deallocOps targets atom) cfg
        (fun oc _ => onExit oc)) .erased (rlkExt deallocOps targets atom) cfg ab
        (fun oc _ => onExit oc) rest env k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased rlkProg (rlkExt deallocOps targets atom) cfg
        (fun oc _ => onExit oc)) .erased (rlkExt deallocOps targets atom) cfg ab
        (fun oc _ => onExit oc) (.call 1 2 argVars :: rest) env k :=
  wpProgOps_call_ext_sret_bupd (xs := [x0, x1, x2]) (sretPtr := sretPtr) (F := F)
    (by decide) (rlkExt_merge deallocOps targets atom p) hArgs rfl hPre hCont

private theorem rlk_bupd_elim {P Q R : SepProp} [AtomSep.IPM.ElimBupd R]
    (h1 : P ⊢ |==> Q) (h2 : Q ⊢ R) : P ⊢ R :=
  Entails.trans h1 (Entails.trans (bupd_mono h2) (AtomSep.IPM.ElimBupd.elim_bupd (Q := R)))

private theorem rlkExtSound {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl)
    (deallocOps : BTreeDeallocOps B onExit pl)
    (targets : BTreeRemoveLeafKvTargets) (atom : CodeAtom)
    (hmem_ctx : ctx ⊢ memOps.Ctx) (hdealloc_ctx : ctx ⊢ deallocOps.Ctx)
    (hmm_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmc_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hde_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr deallocOps.deallocSym)
    (hstealL : ∀ ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sepK sepV
        lVals lKeys rVals rKeys lEdges rEdges count,
      AbiCallOk onExit (pl.resolveTarget targets.bulkStealLeft 0) ctx
        (btreeMap24x32BulkStealLeftRawSpec ctxPtr parentPtr leftEdgeIdx childH
          leftPtr rightPtr sepK sepV lVals lKeys rVals rKeys lEdges rEdges count))
    (hstealR : ∀ ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sepK sepV
        lVals lKeys rVals rKeys lEdges rEdges count,
      AbiCallOk onExit (pl.resolveTarget targets.bulkStealRight 0) ctx
        (btreeMap24x32BulkStealRightRawSpec ctxPtr parentPtr leftEdgeIdx childH
          leftPtr rightPtr sepK sepV lVals lKeys rVals rKeys lEdges rEdges count))
    (hmerge : ∀ ctxPtr sretPtr parentPtr leftEdgeIdx childH leftPtr rightPtr
        isRight trackedIdx pVals pKeys lVals lKeys rVals rKeys pEdges lEdges rEdges b0,
      AbiCallOk onExit (pl.resolveTarget targets.mergeTracking 0) ctx
        (btreeMap24x32MergeTrackingRawSpec deallocOps ctxPtr sretPtr parentPtr
          leftEdgeIdx childH leftPtr rightPtr isRight trackedIdx
          pVals pKeys lVals lKeys rVals rKeys pEdges lEdges rEdges b0)) :
    Arm64ExtSound onExit ctx (rlkExt deallocOps targets atom)
      (rlkStackOf deallocOps.deallocStackNeed) .sysv := by
  have hBase : Arm64ExtSound onExit ctx (rlkBaseEnv pl targets atom)
      (rlkStackOf deallocOps.deallocStackNeed) .sysv :=
    arm64ExtSound_empty (rlkSymAddr pl targets atom) btreeMap24x32RemoveLeafKv_ccTable
      (rlkStackOf deallocOps.deallocStackNeed)
  have h0 : Arm64ExtSound onExit ctx
      ((rlkBaseEnv pl targets atom).withCallFam 0 1 fun p : RlkMemmoveParam =>
        mkV4GprSpec 1 3 0 (rlkMemmovePre p) (rlkMemmovePost p))
      (rlkStackOf deallocOps.deallocStackNeed) .sysv := by
    refine arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun p : RlkMemmoveParam => memmoveInBufSpec p.base p.bufBs p.dstOff p.srcOff)
      (preFn := rlkMemmovePre) (postFn := rlkMemmovePost)
      hBase rlk_cc1_eq (fun _ => Nat.le_refl _) ?_ ?_ ?_
    · intro p rb; exact Entails.rfl
    · intro p rb rb'
      simp only [memmoveInBufSpec, rlkMemmovePost, aapcs64GprVals]
      exact sepConj_elim_left _ _
    · intro p
      change AbiCallOk onExit (pl.resolveTarget targets.memmove 0) ctx _
      rw [hmm_tgt]
      exact (memOps.memmove_in_buf_ok p.base p.bufBs p.dstOff p.srcOff).mono_ctx hmem_ctx
  have h5 : Arm64ExtSound onExit ctx
      (((rlkBaseEnv pl targets atom)
        |>.withCallFam 0 1 fun p : RlkMemmoveParam =>
            mkV4GprSpec 1 3 0 (rlkMemmovePre p) (rlkMemmovePost p))
        |>.withCallFam 5 1 fun p : RlkMemcpyParam =>
            mkV4GprSpec 1 3 0 (rlkMemcpyPre p) (rlkMemcpyPost p))
      (rlkStackOf deallocOps.deallocStackNeed) .sysv := by
    refine arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun p : RlkMemcpyParam => memcpyUninitSpec .full p.srcBs)
      (preFn := rlkMemcpyPre) (postFn := rlkMemcpyPost)
      h0 rlk_cc1_eq (fun _ => Nat.le_refl _) ?_ ?_ ?_
    · intro p rb; exact Entails.rfl
    · intro p rb rb'
      simp only [memcpyUninitSpec, rlkMemcpyPost, aapcs64GprVals]
      refine Entails.trans (Entails.of_eq (by sep_perm : _ =
        ((ptsTo rb.x0 .full p.srcBs ∗ ptsTo rb.x1 .full p.srcBs) ∗ ⌜rb'.x0 = rb.x0⌝))) ?_
      exact sepConj_elim_left _ _
    · intro p
      change AbiCallOk onExit (pl.resolveTarget targets.memcpy 0) ctx _
      rw [hmc_tgt]
      exact (memOps.memcpy_uninit_ok .full p.srcBs).mono_ctx hmem_ctx
  have h4 : Arm64ExtSound onExit ctx
      ((((rlkBaseEnv pl targets atom)
        |>.withCallFam 0 1 fun p : RlkMemmoveParam =>
            mkV4GprSpec 1 3 0 (rlkMemmovePre p) (rlkMemmovePost p))
        |>.withCallFam 5 1 fun p : RlkMemcpyParam =>
            mkV4GprSpec 1 3 0 (rlkMemcpyPre p) (rlkMemcpyPost p))
        |>.withCallFam 4 1 fun p : RlkDeallocParam B =>
            mkV4GprSpec 1 3 0 (rlkDeallocPre deallocOps p) (rlkDeallocPost deallocOps p))
      (rlkStackOf deallocOps.deallocStackNeed) .sysv := by
    refine arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun p : RlkDeallocParam B =>
        btreeDeallocSpec deallocOps.pool deallocOps.block deallocOps.deallocStep
          p.b p.ptr p.sz deallocOps.deallocStackNeed)
      (preFn := rlkDeallocPre deallocOps) (postFn := rlkDeallocPost deallocOps)
      h5 rlk_cc1_eq (fun _ => Nat.le_refl _) ?_ ?_ ?_
    · intro p rb; exact Entails.rfl
    · intro p rb rb'; exact Entails.rfl
    · intro p
      change AbiCallOk onExit (pl.resolveTarget targets.dealloc 0) ctx _
      rw [hde_tgt]
      exact (deallocOps.rust_dealloc_ok p.b p.ptr p.sz p.hsz).mono_ctx hdealloc_ctx
  have h2 := arm64ExtSound_withCallFam_abiCallOk_gpr
    (sym := 2) (ccId := 3) (nArgs := 2) (nRets := 0)
    (abiSpec := fun p : RlkBulkStealParam =>
      btreeMap24x32BulkStealLeftRawSpec p.ctxPtr p.parentPtr p.leftEdgeIdx p.childH
        p.leftPtr p.rightPtr p.sepK p.sepV p.lVals p.lKeys p.rVals p.rKeys
        p.lEdges p.rEdges p.count)
    (preFn := rlkBulkStealLeftPre) (postFn := rlkBulkStealLeftPost)
    h4 rlk_cc3_eq (fun _ => Nat.le_refl _)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by
      change AbiCallOk onExit (pl.resolveTarget targets.bulkStealLeft 0) ctx _
      exact hstealL p.ctxPtr p.parentPtr p.leftEdgeIdx p.childH p.leftPtr p.rightPtr
        p.sepK p.sepV p.lVals p.lKeys p.rVals p.rKeys p.lEdges p.rEdges p.count)
  have h3 := arm64ExtSound_withCallFam_abiCallOk_gpr
    (sym := 3) (ccId := 3) (nArgs := 2) (nRets := 0)
    (abiSpec := fun p : RlkBulkStealParam =>
      btreeMap24x32BulkStealRightRawSpec p.ctxPtr p.parentPtr p.leftEdgeIdx p.childH
        p.leftPtr p.rightPtr p.sepK p.sepV p.lVals p.lKeys p.rVals p.rKeys
        p.lEdges p.rEdges p.count)
    (preFn := rlkBulkStealRightPre) (postFn := rlkBulkStealRightPost)
    h2 rlk_cc3_eq (fun _ => Nat.le_refl _)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by
      change AbiCallOk onExit (pl.resolveTarget targets.bulkStealRight 0) ctx _
      exact hstealR p.ctxPtr p.parentPtr p.leftEdgeIdx p.childH p.leftPtr p.rightPtr
        p.sepK p.sepV p.lVals p.lKeys p.rVals p.rKeys p.lEdges p.rEdges p.count)
  exact arm64ExtSound_withCallFam_sret
    (sym := 1) (ccId := 2) (nArgs := 3)
    (abiSpec := fun p : RlkMergeParam B =>
      btreeMap24x32MergeTrackingRawSpec deallocOps p.ctxPtr p.sretPtr p.parentPtr
        p.leftEdgeIdx p.childH p.leftPtr p.rightPtr p.isRight p.trackedIdx
        p.pVals p.pKeys p.lVals p.lKeys p.rVals p.rKeys p.pEdges p.lEdges p.rEdges p.b0)
    (preFn := rlkMergePre deallocOps) (postFn := rlkMergePost deallocOps)
    h3 rlk_cc2_eq (fun _ => Nat.le_refl _)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => by
      change AbiCallOk onExit (pl.resolveTarget targets.mergeTracking 0) ctx _
      exact hmerge p.ctxPtr p.sretPtr p.parentPtr p.leftEdgeIdx p.childH p.leftPtr p.rightPtr
        p.isRight p.trackedIdx p.pVals p.pKeys p.lVals p.lKeys p.rVals p.rKeys
        p.pEdges p.lEdges p.rEdges p.b0)

private theorem rlkProgLinked {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (deallocOps : BTreeDeallocOps B onExit pl)
    (targets : BTreeRemoveLeafKvTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32RemoveLeafKvAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven' : ctx ⊢ AtomVeneersLoaded btreeMap24x32RemoveLeafKvCanonAtom
      (pullPlacementBTree pl btreeMap24x32RemoveLeafKvCanonAtom atom targets.symMap))
    (hExt : Arm64ExtSound onExit ctx (rlkExt deallocOps targets atom)
      (rlkStackOf deallocOps.deallocStackNeed) .sysv) :
    Arm64ProgLinked onExit ctx rlkProg (rlkExt deallocOps targets atom)
      (rlkStackOf deallocOps.deallocStackNeed) .sysv := by
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rlk_cc0_eq ?_
  intro envCtx _ _ _ hEnvCalls
  let pl' := pullPlacementBTree pl btreeMap24x32RemoveLeafKvCanonAtom atom targets.symMap
  have hcode' : ctx ⊢ CodeAtomLoaded btreeMap24x32RemoveLeafKvCanonAtom pl' :=
    Entails.trans hcode (codeAtomLoaded_of_isBTreeMap24x32RemoveLeafKvAtom hmatch)
  have hLower := btreeMap24x32RemoveLeafKv_lowerSoundWith onExit pl' ctx envCtx
    (rlkMaxCalleeStack deallocOps.deallocStackNeed)
    (fun d => rlkStackOf deallocOps.deallocStackNeed d.sym)
    hcode' hven'
    (by
      intro d hd
      change d ∈ btreeMap24x32RemoveLeafKv_hints.callees at hd
      simp only [btreeMap24x32RemoveLeafKv_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [rlkStackOf, rlkMaxCalleeStack]; simp only [Nat.max_def]; split <;> omega))
    (by
      intro d calleeCc sig spec hd hCc hSig hCall
      have hCall' : ctx ⊢ FnSpecAt onExit (rlkSymAddr pl targets atom d.sym)
          (V4CallSpec.toCallSpec sig spec) := by
        have hCc' : (rlkExt deallocOps targets atom).callConvs.lookup d.ccId = some calleeCc := by
          simpa [rlkExt, rlkBaseEnv, Arm64EnvCtx.empty] using hCc
        have hSig' : callConvToCallSig? calleeCc (rlkStackOf deallocOps.deallocStackNeed d.sym) .sysv = some sig := by
          simp only [btreeMap24x32RemoveLeafKv_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hSig
        have h := hEnvCalls d.sym d.ccId calleeCc sig spec hCc' hSig' hCall
        simpa [rlkExt, rlkBaseEnv, Arm64EnvCtx.empty] using h
      simp only [btreeMap24x32RemoveLeafKv_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨rfl, ?_⟩
        dsimp only at hCall' ⊢
        change ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym btreeSymMemmove false) 0) _
        rw [pullPlacementBTree_resolveTarget_memmove]
        simpa [BTreeRemoveLeafKvTargets.symMap, rlkSymAddr, btreeSymMemmove] using hCall'
      · refine ⟨rfl, ?_⟩
        dsimp only at hCall' ⊢
        change ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym btreeSymMergeTracking false) 0) _
        rw [pullPlacementBTree_resolveTarget_mergeTracking]
        simpa [BTreeRemoveLeafKvTargets.symMap, rlkSymAddr, btreeSymMergeTracking,
          btreeSymMemmove, btreeSymMemcpy, btreeSymDealloc, btreeSymBulkStealLeft,
          btreeSymBulkStealRight] using hCall'
      · refine ⟨rfl, ?_⟩
        dsimp only at hCall' ⊢
        change ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym btreeSymBulkStealLeft false) 0) _
        rw [pullPlacementBTree_resolveTarget_bulkStealLeft]
        simpa [BTreeRemoveLeafKvTargets.symMap, rlkSymAddr, btreeSymBulkStealLeft,
          btreeSymMemmove, btreeSymMemcpy, btreeSymDealloc] using hCall'
      · refine ⟨rfl, ?_⟩
        dsimp only at hCall' ⊢
        change ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym btreeSymBulkStealRight false) 0) _
        rw [pullPlacementBTree_resolveTarget_bulkStealRight]
        simpa [BTreeRemoveLeafKvTargets.symMap, rlkSymAddr, btreeSymBulkStealRight,
          btreeSymMemmove, btreeSymMemcpy, btreeSymDealloc, btreeSymBulkStealLeft] using hCall'
      · refine ⟨rfl, ?_⟩
        dsimp only at hCall' ⊢
        change ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym btreeSymDealloc false) 0) _
        rw [pullPlacementBTree_resolveTarget_dealloc]
        simpa [BTreeRemoveLeafKvTargets.symMap, rlkSymAddr, btreeSymDealloc,
          btreeSymMemmove, btreeSymMemcpy] using hCall'
      · refine ⟨rfl, ?_⟩
        dsimp only at hCall' ⊢
        change ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym btreeSymMemcpy false) 0) _
        rw [pullPlacementBTree_resolveTarget_memcpy]
        simpa [BTreeRemoveLeafKvTargets.symMap, rlkSymAddr, btreeSymMemcpy,
          btreeSymMemmove] using hCall')
  have hEntry : pl'.atomAddr btreeMap24x32RemoveLeafKvCanonAtom.id =
      (rlkExt deallocOps targets atom).symAddr 6 := by
    simp [pl', rlkExt, rlkBaseEnv, Arm64EnvCtx.empty, rlkSymAddr, pullPlacementBTree_atomAddr_self]
  have hSn : btreeMap24x32RemoveLeafKv_hints.frameSize + rlkMaxCalleeStack deallocOps.deallocStackNeed =
      rlkStackOf deallocOps.deallocStackNeed 6 := rfl
  rw [hEntry, rlk_cc_eq, hSn] at hLower
  exact hLower

/-! ## 2. Pure & Separation-Logic Utilities -/

private theorem memmove_shiftLeft_eq {hd tl : List (BitVec 8)} {k : Nat}
    (hk : hd.length = k) :
    ∃ stale : List (BitVec 8), stale.length = k ∧
      AtomSep.Pure.writeSlice (hd ++ tl) 0
        (AtomSep.Pure.readSlice (hd ++ tl) k tl.length) = tl ++ stale := by
  have hread : AtomSep.Pure.readSlice (hd ++ tl) k tl.length = tl := by
    simp [AtomSep.Pure.readSlice, ← hk]
  rw [hread]
  refine ⟨(hd ++ tl).drop tl.length, ?_, ?_⟩
  · simp [hk]
  · simp [AtomSep.Pure.writeSlice]

private theorem ptsTo_56_split_epilogue {p : BitVec 64} {kbs vbs : List (BitVec 8)}
    (hk : kbs.length = 24) (hv : vbs.length = 32) :
    (ptsTo p .full kbs ∗ ptsTo (p + 24#64) .full vbs) =
      (ptsToU128 p .full (AsmCore.word128OfBytesLE (kbs ++ vbs) 0) ∗
       ptsToU128 (p + 16#64) .full (AsmCore.word128OfBytesLE (kbs ++ vbs) 16) ∗
       ptsToU128 (p + 32#64) .full (AsmCore.word128OfBytesLE (kbs ++ vbs) 32) ∗
       ptsToU64 (p + 48#64) .full (AsmCore.word64OfBytesLE (kbs ++ vbs) 48)) := by
  have hlen : (kbs ++ vbs).length = 56 := by simp [hk, hv]
  have hjoin : (ptsTo p .full kbs ∗ ptsTo (p + 24#64) .full vbs) =
      ptsTo p .full (kbs ++ vbs) := by
    have h := ptsTo_append (addr := p) (dq := .full) (bs1 := kbs) (bs2 := vbs) (by omega)
    simpa [hk] using h.symm
  rw [hjoin]
  let bs := kbs ++ vbs
  change ptsTo p .full bs = _
  have hbs : bs.length = 56 := hlen
  have hsplit1 := ptsTo_split_at_eq (base := p) (dq := .full) (bs := bs) (k := 16) (by omega) (by omega)
  have hsplit2 := ptsTo_split_at_eq (base := p + 16#64) (dq := .full) (bs := bs.drop 16) (k := 16)
    (by simp [hbs]) (by simp [hbs])
  have hsplit3 := ptsTo_split_at_eq (base := p + 32#64) (dq := .full) (bs := bs.drop 32) (k := 16)
    (by simp [hbs]) (by simp [hbs])
  have hw0 : ptsTo p .full (bs.take 16) = ptsToU128 p .full (AsmCore.word128OfBytesLE bs 0) := by
    rw [ptsToU128]; congr 1
    simpa using (AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega)).symm
  have hw1 : ptsTo (p + 16#64) .full ((bs.drop 16).take 16) =
      ptsToU128 (p + 16#64) .full (AsmCore.word128OfBytesLE bs 16) := by
    rw [ptsToU128]; congr 1
    exact (AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 16) (by omega)).symm
  have hw2 : ptsTo (p + 32#64) .full ((bs.drop 32).take 16) =
      ptsToU128 (p + 32#64) .full (AsmCore.word128OfBytesLE bs 32) := by
    rw [ptsToU128]; congr 1
    exact (AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 32) (by omega)).symm
  have hw3 : ptsTo (p + 48#64) .full (bs.drop 48) =
      ptsToU64 (p + 48#64) .full (AsmCore.word64OfBytesLE bs 48) := by
    rw [ptsToU64]; congr 1
    have h48 : (bs.drop 48).length = 8 := by simp [hbs]
    have hle := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 48) (by omega)
    have htake : (bs.drop 48).take 8 = bs.drop 48 := List.take_of_length_le (by omega)
    simpa [htake] using hle.symm
  rw [hsplit1]
  have ha16 : p + 16#64 + 16#64 = p + 32#64 := by bv_omega
  have ha32 : p + 32#64 + 16#64 = p + 48#64 := by bv_omega
  rw [hsplit2, ha16, List.drop_drop, hsplit3, ha32, List.drop_drop]
  simp only [Nat.reduceAdd]
  rw [hw0, hw1, hw2, hw3]

private theorem ptsTo_56_join_epilogue {p : BitVec 64} {kbs vbs : List (BitVec 8)}
    (hk : kbs.length = 24) (hv : vbs.length = 32) :
    (ptsToU128 p .full (AsmCore.word128OfBytesLE (kbs ++ vbs) 0) ∗
     ptsToU128 (p + 16#64) .full (AsmCore.word128OfBytesLE (kbs ++ vbs) 16) ∗
     ptsToU128 (p + 32#64) .full (AsmCore.word128OfBytesLE (kbs ++ vbs) 32) ∗
     ptsToU64 (p + 48#64) .full (AsmCore.word64OfBytesLE (kbs ++ vbs) 48)) =
      (ptsTo p .full kbs ∗ ptsTo (p + 24#64) .full vbs) :=
  (ptsTo_56_split_epilogue hk hv).symm

private theorem alloca_ab0_sret48_ok {ab0 : BitVec 64}
    (hal : ab0.toNat % 16 = 0) (hbd : ab0.toNat + 320 ≤ 2 ^ 64) :
    ab0 + 0x48#64 ≠ 0#64 ∧ (ab0 + 0x48#64).toNat % 8 = 0 ∧
      (ab0 + 0x48#64).toNat + 24 ≤ 2 ^ 64 := by
  have hto : (ab0 + 0x48#64).toNat = ab0.toNat + 0x48 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  refine ⟨?_, by omega, by omega⟩
  intro h0
  have := congrArg BitVec.toNat h0
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this
  omega

/-! ## 3. Shared Epilogue Lemmas (`B15` & `B14`) -/

private abbrev rlkWpBlk {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (deallocOps : BTreeDeallocOps B onExit pl)
    (targets : BTreeRemoveLeafKvTargets) (atom : CodeAtom)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post : List Val → SepProp) (blk : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm
    (progArch arm64V4Arch .erased rlkProg (rlkExt deallocOps targets atom) cfg (fun oc _ => onExit oc))
    .erased (rlkExt deallocOps targets atom) cfg btreeMap24x32RemoveLeafKv_l2 ab
    post (fun _ => ⌜False⌝) (fun oc _ => onExit oc) blk args

private theorem rlk_epilogue_b15 {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (targets : BTreeRemoveLeafKvTargets) (atom : CodeAtom)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (handlePtr flagPtr sretPtr rootPtr leafPtr newLeafPtr : BitVec 64)
    (leafEntries : List (K × V)) (z : List (BTreeZipPtrFrame K V))
    (idx newEdgeIdx : Nat) (flagByte : BitVec 8) (b0 : B)
    (remK : K) (remV : V) (remKbs remVbs : List (BitVec 8))
    (S1 S2 P_tree : SepProp)
    (hS1 : S1 ⊢ |==> ptsToUninit (ab 0) 0x60)
    (hS2 : S2 ⊢ |==> ptsToUninit (ab 0 + 0x98#64) 0xa8)
    (hTree : P_tree ⊢ |==> BTreeMap24x32PostTreeKV deallocOps keyHeap valHeap flagPtr rootPtr
      leafEntries z idx flagByte b0 newLeafPtr newEdgeIdx)
    (hget : leafEntries[idx]? = some (remK, remV))
    (hk : remKbs.length = 24) (hv : remVbs.length = 32)
    (hal : (ab 0).toNat % 16 = 0) (hbd : (ab 0).toNat + 320 ≤ 2 ^ 64) :
    (S1 ∗
     ptsTo (ab 0 + 0x60#64) .full remKbs ∗
     ptsTo (ab 0 + 0x78#64) .full remVbs ∗
     S2 ∗
     ptsToUninit sretPtr 80 ∗
     keyHeap remKbs remK ∗ valHeap remVbs remV ∗
     RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
     P_tree) ⊢
      rlkWpBlk deallocOps targets atom cfg ab
        (fun rets => ⌜rets = []⌝ ∗ BTreeMap24x32RemovePostKV deallocOps keyHeap valHeap
            handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z idx flagByte b0 ∗
          |==> allocaRes btreeMap24x32RemoveLeafKv_l2.allocas ab)
        15 [v64 0#64, v64 sretPtr, v64 (BitVec.ofNat 64 newEdgeIdx), v64 newLeafPtr] := by
  have hsp : (ptsTo (ab 0 + 0x60#64) .full remKbs ∗ ptsTo (ab 0 + 0x78#64) .full remVbs) =
      (ptsToU128 (ab 0 + 0x60#64) .full (AsmCore.word128OfBytesLE (remKbs ++ remVbs) 0) ∗
       ptsToU128 (ab 0 + 0x70#64) .full (AsmCore.word128OfBytesLE (remKbs ++ remVbs) 16) ∗
       ptsToU128 (ab 0 + 0x80#64) .full (AsmCore.word128OfBytesLE (remKbs ++ remVbs) 32) ∗
       ptsToU64 (ab 0 + 0x90#64) .full (AsmCore.word64OfBytesLE (remKbs ++ remVbs) 48)) := by
    have h := ptsTo_56_split_epilogue (p := ab 0 + 0x60#64) hk hv
    have ha1 : ab 0 + 0x60#64 + 24#64 = ab 0 + 0x78#64 := by bv_omega
    have ha2 : ab 0 + 0x60#64 + 16#64 = ab 0 + 0x70#64 := by bv_omega
    have ha3 : ab 0 + 0x60#64 + 32#64 = ab 0 + 0x80#64 := by bv_omega
    have ha4 : ab 0 + 0x60#64 + 48#64 = ab 0 + 0x90#64 := by bv_omega
    rw [ha1, ha2, ha3, ha4] at h
    exact h
  have hsretSplit : ptsToUninit sretPtr 80 =
      (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 16 ∗
       ptsToUninit (sretPtr + 32#64) 16 ∗ ptsToUninit (sretPtr + 48#64) 8 ∗
       ptsToUninit (sretPtr + 56#64) 8 ∗ ptsToUninit (sretPtr + 64#64) 8 ∗
       ptsToUninit (sretPtr + 72#64) 8) := by
    have h1 := ptsToUninit_split sretPtr 16 64 (by decide)
    have h2 := ptsToUninit_split (sretPtr + 16#64) 16 48 (by decide)
    have h3 := ptsToUninit_split (sretPtr + 32#64) 16 32 (by decide)
    have h4 := ptsToUninit_split (sretPtr + 48#64) 8 24 (by decide)
    have h5 := ptsToUninit_split (sretPtr + 56#64) 8 16 (by decide)
    have h6 := ptsToUninit_split (sretPtr + 64#64) 8 8 (by decide)
    have a1 : sretPtr + 16#64 + 16#64 = sretPtr + 32#64 := by bv_omega
    have a2 : sretPtr + 32#64 + 16#64 = sretPtr + 48#64 := by bv_omega
    have a3 : sretPtr + 48#64 + 8#64 = sretPtr + 56#64 := by bv_omega
    have a4 : sretPtr + 56#64 + 8#64 = sretPtr + 64#64 := by bv_omega
    have a5 : sretPtr + 64#64 + 8#64 = sretPtr + 72#64 := by bv_omega
    rw [h1, h2, a1, h3, a2, h4, a3, h5, a4, h6, a5]
  refine Entails.trans (Entails.of_eq (by
    calc _ = (P_tree ∗
              (S1 ∗
               (ptsTo (ab 0 + 0x60#64) .full remKbs ∗ ptsTo (ab 0 + 0x78#64) .full remVbs) ∗
               S2 ∗
               ptsToUninit sretPtr 80 ∗
               keyHeap remKbs remK ∗ valHeap remVbs remV ∗
               RustBTreeLeafHandleAt handlePtr leafPtr 0 idx)) := by sep_perm
      _ = _ := by rw [hsp, hsretSplit])) ?_
  prog_steps 1
  refine Entails.trans (sepConj_mono hTree Entails.rfl)
    (Entails.trans (bupd_frame_r _ _)
      (Entails.trans (bupd_mono ?_)
        (instElimBupdArm64ProgWpOpsLoad rlkProg (rlkExt deallocOps targets atom) cfg ab
          (fun oc _ => onExit oc) _ _ _ _ _).elim_bupd))
  conv => arg 1; rw [sepConj_assoc]
  prog_steps_block
  have hAlloca :
      (S1 ∗
       ptsToU128 (ab 0 + 0x60#64) .full (AsmCore.word128OfBytesLE (remKbs ++ remVbs) 0) ∗
       ptsToU128 (ab 0 + 0x70#64) .full (AsmCore.word128OfBytesLE (remKbs ++ remVbs) 16) ∗
       ptsToU128 (ab 0 + 0x80#64) .full (AsmCore.word128OfBytesLE (remKbs ++ remVbs) 32) ∗
       ptsToU64 (ab 0 + 0x90#64) .full (AsmCore.word64OfBytesLE (remKbs ++ remVbs) 48) ∗
       S2) ⊢ |==> allocaRes btreeMap24x32RemoveLeafKv_l2.allocas ab := by
    refine Entails.trans
      (bupd_pair hS1
        (bupd_pair (ptsToU128_to_uninit (ab 0 + 0x60#64) _)
          (bupd_pair (ptsToU128_to_uninit (ab 0 + 0x70#64) _)
            (bupd_pair (ptsToU128_to_uninit (ab 0 + 0x80#64) _)
              (bupd_pair (ptsToU64_to_uninit (ab 0 + 0x90#64) _) hS2)))))
      (bupd_mono ?_)
    have hm1 := ptsToUninit_split (ab 0) 0x60 16 (by decide)
    have hm2 := ptsToUninit_split (ab 0) 0x70 16 (by decide)
    have hm3 := ptsToUninit_split (ab 0) 0x80 16 (by decide)
    have hm4 := ptsToUninit_split (ab 0) 0x90 8 (by decide)
    have hm5 := ptsToUninit_split (ab 0) 0x98 0xa8 (by decide)
    have hjoin320 :
        (ptsToUninit (ab 0) 0x60 ∗ ptsToUninit (ab 0 + 0x60#64) 16 ∗
         ptsToUninit (ab 0 + 0x70#64) 16 ∗ ptsToUninit (ab 0 + 0x80#64) 16 ∗
         ptsToUninit (ab 0 + 0x90#64) 8 ∗ ptsToUninit (ab 0 + 0x98#64) 0xa8) =
        ptsToUninit (ab 0) 320 := by
      change _ = ptsToUninit (ab 0) (0x98 + 0xa8)
      rw [hm5, hm4, hm3, hm2, hm1]; sep_perm
    rw [hjoin320]
    have hAl : btreeMap24x32RemoveLeafKv_l2.allocas = [{ size := 320, align := 16 }] := by decide
    rw [hAl]
    simp only [allocaRes, allocaResAux, sepConj_emp]
    exact pure_sepConj_intro_left hbd Entails.rfl
  have hsretJoin := ptsTo_56_join_epilogue (p := sretPtr) hk hv
  have hout :
      (ptsTo sretPtr .full remKbs ∗ keyHeap remKbs remK ∗
       ptsTo (sretPtr + 0x18#64) .full remVbs ∗ valHeap remVbs remV ∗
       ptsToU64 (sretPtr + 0x38#64) .full newLeafPtr ∗
       ptsToU64 (sretPtr + 0x40#64) .full 0#64 ∗
       ptsToU64 (sretPtr + 0x48#64) .full (BitVec.ofNat 64 newEdgeIdx)) ⊢
      BTreeMap24x32RemoveOutAt keyHeap valHeap sretPtr remK remV newLeafPtr 0 newEdgeIdx := by
    unfold BTreeMap24x32RemoveOutAt RustBTreeLeafHandleAt relocRep
    have ha1 : sretPtr + 0x38#64 + 8#64 = sretPtr + 0x40#64 := by bv_omega
    have ha2 : sretPtr + 0x38#64 + 16#64 = sretPtr + 0x48#64 := by bv_omega
    rw [ha1, ha2]
    refine Entails.trans (Entails.of_eq (by sep_perm : _ =
      ((ptsTo sretPtr .full remKbs ∗ keyHeap remKbs remK) ∗
       (ptsTo (sretPtr + 0x18#64) .full remVbs ∗ valHeap remVbs remV) ∗
       (ptsToU64 (sretPtr + 0x38#64) .full newLeafPtr ∗
        ptsToU64 (sretPtr + 0x40#64) .full (BitVec.ofNat 64 0) ∗
        ptsToU64 (sretPtr + 0x48#64) .full (BitVec.ofNat 64 newEdgeIdx))))) ?_
    refine sepConj_mono ?_ (sepConj_mono ?_ Entails.rfl)
    · exact Entails.trans (pure_sepConj_intro_left hk Entails.rfl)
        (sepExists_intro (fun bs => ⌜bs.length = 24⌝ ∗ ptsTo sretPtr .full bs ∗ keyHeap bs remK) remKbs)
    · exact Entails.trans (pure_sepConj_intro_left hv Entails.rfl)
        (sepExists_intro (fun bs => ⌜bs.length = 32⌝ ∗ ptsTo (sretPtr + 0x18#64) .full bs ∗ valHeap bs remV) remVbs)
  refine Entails.trans (Entails.of_eq (by
    calc _ = ((RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
               ((ptsToU128 sretPtr .full (AsmCore.word128OfBytesLE (remKbs ++ remVbs) 0) ∗
                 ptsToU128 (sretPtr + 16#64) .full (AsmCore.word128OfBytesLE (remKbs ++ remVbs) 16) ∗
                 ptsToU128 (sretPtr + 32#64) .full (AsmCore.word128OfBytesLE (remKbs ++ remVbs) 32) ∗
                 ptsToU64 (sretPtr + 48#64) .full (AsmCore.word64OfBytesLE (remKbs ++ remVbs) 48)) ∗
                keyHeap remKbs remK ∗ valHeap remVbs remV ∗
                ptsToU64 (sretPtr + 0x38#64) .full newLeafPtr ∗
                ptsToU64 (sretPtr + 0x40#64) .full 0#64 ∗
                ptsToU64 (sretPtr + 0x48#64) .full (BitVec.ofNat 64 newEdgeIdx)) ∗
               BTreeMap24x32PostTreeKV deallocOps keyHeap valHeap flagPtr rootPtr leafEntries z idx
                 flagByte b0 newLeafPtr newEdgeIdx) ∗
              (S1 ∗
               ptsToU128 (ab 0 + 0x60#64) .full (AsmCore.word128OfBytesLE (remKbs ++ remVbs) 0) ∗
               ptsToU128 (ab 0 + 0x70#64) .full (AsmCore.word128OfBytesLE (remKbs ++ remVbs) 16) ∗
               ptsToU128 (ab 0 + 0x80#64) .full (AsmCore.word128OfBytesLE (remKbs ++ remVbs) 32) ∗
               ptsToU64 (ab 0 + 0x90#64) .full (AsmCore.word64OfBytesLE (remKbs ++ remVbs) 48) ∗
               S2)) := by sep_perm
      _ = ((RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
            (ptsTo sretPtr .full remKbs ∗ keyHeap remKbs remK ∗
             ptsTo (sretPtr + 0x18#64) .full remVbs ∗ valHeap remVbs remV ∗
             ptsToU64 (sretPtr + 0x38#64) .full newLeafPtr ∗
             ptsToU64 (sretPtr + 0x40#64) .full 0#64 ∗
             ptsToU64 (sretPtr + 0x48#64) .full (BitVec.ofNat 64 newEdgeIdx)) ∗
            BTreeMap24x32PostTreeKV deallocOps keyHeap valHeap flagPtr rootPtr leafEntries z idx
              flagByte b0 newLeafPtr newEdgeIdx) ∗
           (S1 ∗
            ptsToU128 (ab 0 + 0x60#64) .full (AsmCore.word128OfBytesLE (remKbs ++ remVbs) 0) ∗
            ptsToU128 (ab 0 + 0x70#64) .full (AsmCore.word128OfBytesLE (remKbs ++ remVbs) 16) ∗
            ptsToU128 (ab 0 + 0x80#64) .full (AsmCore.word128OfBytesLE (remKbs ++ remVbs) 32) ∗
            ptsToU64 (ab 0 + 0x90#64) .full (AsmCore.word64OfBytesLE (remKbs ++ remVbs) 48) ∗
            S2)) := by rw [hsretJoin]; sep_perm)) ?_
  refine pure_sepConj_intro_left rfl ?_
  refine sepConj_mono ?_ hAlloca
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono hout Entails.rfl)) ?_
  exact btreeMap24x32PostTreeKV_to_removePostKV deallocOps keyHeap valHeap
    handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z idx flagByte b0
    remK remV newLeafPtr newEdgeIdx hget

private theorem rlk_epilogue_b14 {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (targets : BTreeRemoveLeafKvTargets) (atom : CodeAtom)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (handlePtr flagPtr sretPtr rootPtr leafPtr newLeafPtr : BitVec 64)
    (leafEntries : List (K × V)) (z : List (BTreeZipPtrFrame K V))
    (idx newEdgeIdx : Nat) (flagByte : BitVec 8) (b0 : B)
    (remK : K) (remV : V) (remKbs remVbs : List (BitVec 8))
    (S30 S98 : SepProp)
    (hS30 : S30 ⊢ |==> ptsToUninit (ab 0 + 0x30#64) 0x30)
    (hS98 : S98 ⊢ |==> ptsToUninit (ab 0 + 0x98#64) 0xa8)
    (hget : leafEntries[idx]? = some (remK, remV))
    (hk : remKbs.length = 24) (hv : remVbs.length = 32)
    (hal : (ab 0).toNat % 16 = 0) (hbd : (ab 0).toNat + 320 ≤ 2 ^ 64) :
    (ptsToUninit (ab 0) 8 ∗
     ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
     ptsToU64 (ab 0 + 0x10#64) .full newLeafPtr ∗
     ptsToU64 (ab 0 + 0x18#64) .full (BitVec.ofNat 64 newEdgeIdx) ∗
     ptsToU64 (ab 0 + 0x20#64) .full sretPtr ∗
     ptsToU64 (ab 0 + 0x28#64) .full 0#64 ∗
     S30 ∗
     ptsTo (ab 0 + 0x60#64) .full remKbs ∗
     ptsTo (ab 0 + 0x78#64) .full remVbs ∗
     S98 ∗
     ptsToUninit sretPtr 80 ∗
     keyHeap remKbs remK ∗ valHeap remVbs remV ∗
     RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
     BTreeMap24x32PostTreeKV deallocOps keyHeap valHeap flagPtr rootPtr leafEntries z idx
       flagByte b0 newLeafPtr newEdgeIdx) ⊢
      rlkWpBlk deallocOps targets atom cfg ab
        (fun rets => ⌜rets = []⌝ ∗ BTreeMap24x32RemovePostKV deallocOps keyHeap valHeap
            handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z idx flagByte b0 ∗
          |==> allocaRes btreeMap24x32RemoveLeafKv_l2.allocas ab)
        14 [] := by
  prog_steps_block
  have hrec :
      (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
       ptsToU64 (ab 0 + 0x10#64) .full newLeafPtr ∗
       ptsToU64 (ab 0 + 0x18#64) .full (BitVec.ofNat 64 newEdgeIdx) ∗
       ptsToU64 (ab 0 + 0x20#64) .full sretPtr ∗
       ptsToU64 (ab 0 + 0x28#64) .full 0#64 ∗
       S30) ⊢ |==> ptsToUninit (ab 0) 0x60 := by
    refine Entails.trans
      (bupd_pair (bupd_intro _)
        (bupd_pair (ptsToU64_to_uninit (ab 0 + 8#64) flagPtr)
          (bupd_pair (ptsToU64_to_uninit (ab 0 + 0x10#64) newLeafPtr)
            (bupd_pair (ptsToU64_to_uninit (ab 0 + 0x18#64) _)
              (bupd_pair (ptsToU64_to_uninit (ab 0 + 0x20#64) sretPtr)
                (bupd_pair (ptsToU64_to_uninit (ab 0 + 0x28#64) 0#64) hS30))))))
      (bupd_mono ?_)
    have h1 := ptsToUninit_split (ab 0) 8 8 (by decide)
    have h2 := ptsToUninit_split (ab 0) 16 8 (by decide)
    have h3 := ptsToUninit_split (ab 0) 24 8 (by decide)
    have h4 := ptsToUninit_split (ab 0) 32 8 (by decide)
    have h5 := ptsToUninit_split (ab 0) 40 8 (by decide)
    have h6 := ptsToUninit_split (ab 0) 48 48 (by decide)
    change _ ⊢ ptsToUninit (ab 0) (48 + 48)
    rw [h6, h5, h4, h3, h2, h1]; sep_perm
  refine Entails.trans (Entails.of_eq (by sep_perm : _ =
    ((ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
      ptsToU64 (ab 0 + 0x10#64) .full newLeafPtr ∗
      ptsToU64 (ab 0 + 0x18#64) .full (BitVec.ofNat 64 newEdgeIdx) ∗
      ptsToU64 (ab 0 + 0x20#64) .full sretPtr ∗
      ptsToU64 (ab 0 + 0x28#64) .full 0#64 ∗ S30) ∗
     ptsTo (ab 0 + 0x60#64) .full remKbs ∗ ptsTo (ab 0 + 0x78#64) .full remVbs ∗
     S98 ∗ ptsToUninit sretPtr 80 ∗
     keyHeap remKbs remK ∗ valHeap remVbs remV ∗
     RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
     BTreeMap24x32PostTreeKV deallocOps keyHeap valHeap flagPtr rootPtr leafEntries z idx
       flagByte b0 newLeafPtr newEdgeIdx))) ?_
  exact rlk_epilogue_b15 deallocOps keyHeap valHeap targets atom cfg ab
    handlePtr flagPtr sretPtr rootPtr leafPtr newLeafPtr leafEntries z idx newEdgeIdx
    flagByte b0 remK remV remKbs remVbs _ S98 _ hrec hS98 (bupd_intro _) hget hk hv hal hbd

private theorem bv64_edge_addr (p : BitVec 64) {i : Nat} (hi : i ≤ 12) :
    p + (BitVec.ofNat 64 i <<< 3) + 0x278#64 = p + BitVec.ofNat 64 (0x278 + 8 * i) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => bv_omega
  | _ + 13 => omega

private theorem bv64_trunc16 {i : Nat} (hi : i ≤ 12) :
    BitVec.truncate 16 (BitVec.ofNat 64 i) = BitVec.ofNat 16 i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => decide
  | _ + 13 => omega

/-! ## 4. Counted Reparenting Loop Helpers (`B28` & `B32`) -/

private theorem rlk_wpOps_call_bupd_head {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {deallocOps : BTreeDeallocOps B onExit pl} {targets : BTreeRemoveLeafKvTargets}
    {atom : CodeAtom} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp} {A B' R : SepProp}
    (h1 : A ⊢ |==> B')
    (h2 : (B' ∗ R) ⊢ wpOps (progArch arm64V4Arch .erased rlkProg (rlkExt deallocOps targets atom) cfg
        (fun oc _ => onExit oc)) .erased (rlkExt deallocOps targets atom) cfg ab
        (fun oc _ => onExit oc) (.call sym cc argVars :: rest) env k) :
    (A ∗ R) ⊢ wpOps (progArch arm64V4Arch .erased rlkProg (rlkExt deallocOps targets atom) cfg
        (fun oc _ => onExit oc)) .erased (rlkExt deallocOps targets atom) cfg ab
        (fun oc _ => onExit oc) (.call sym cc argVars :: rest) env k :=
  Entails.trans (sepConj_mono h1 Entails.rfl)
    (Entails.trans (bupd_frame_r _ _)
      (Entails.trans (bupd_mono h2)
        (instElimBupdArm64WpOpsProgCall rlkProg (rlkExt deallocOps targets atom) cfg ab
          (fun oc _ => onExit oc) sym cc argVars rest env k).elim_bupd))

private theorem rlk_wpOps_load_bupd_head {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {deallocOps : BTreeDeallocOps B onExit pl} {targets : BTreeRemoveLeafKvTargets}
    {atom : CodeAtom} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {w : MemW} {addrVar : VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp} {A B' R : SepProp}
    (h1 : A ⊢ |==> B')
    (h2 : (B' ∗ R) ⊢ wpOps (progArch arm64V4Arch .erased rlkProg (rlkExt deallocOps targets atom) cfg
        (fun oc _ => onExit oc)) .erased (rlkExt deallocOps targets atom) cfg ab
        (fun oc _ => onExit oc) (.load w addrVar :: rest) env k) :
    (A ∗ R) ⊢ wpOps (progArch arm64V4Arch .erased rlkProg (rlkExt deallocOps targets atom) cfg
        (fun oc _ => onExit oc)) .erased (rlkExt deallocOps targets atom) cfg ab
        (fun oc _ => onExit oc) (.load w addrVar :: rest) env k :=
  Entails.trans (sepConj_mono h1 Entails.rfl)
    (Entails.trans (bupd_frame_r _ _)
      (Entails.trans (bupd_mono h2)
        (instElimBupdArm64ProgWpOpsLoad rlkProg (rlkExt deallocOps targets atom) cfg ab
          (fun oc _ => onExit oc) w addrVar rest env k).elim_bupd))

private theorem rlk_reparent_b28 {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (deallocOps : BTreeDeallocOps B onExit pl)
    (targets : BTreeRemoveLeafKvTargets) (atom : CodeAtom)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post : List Val → SepProp)
    (gpPtr : BitVec 64) (pEdges : List (BitVec 64))
    (a0 a3 a4 a5 a7 a8 : Val)
    (hLen : pEdges.length ≤ BTREE_MAX_EDGES) :
    ∀ (k i : Nat) (F : SepProp),
      i + k = pEdges.length → 0 < k →
      ((BTreeRawEdgesSlotsAt btreeLayout24x32 gpPtr pEdges ∗
        BTreeParentHdrsAt btreeLayout24x32 gpPtr i (pEdges.drop i) ∗ F) ⊢
          rlkWpBlk deallocOps targets atom cfg ab post 29
            [a0, a3, a4, a5, v64 gpPtr, a7, a8]) →
      ((|==> BTreeRawEdgesSlotsAt btreeLayout24x32 gpPtr pEdges) ∗
       BTreeParentHdrsAt btreeLayout24x32 gpPtr (i + 1) (pEdges.drop i) ∗ F) ⊢
        rlkWpBlk deallocOps targets atom cfg ab post 28
          [a0, v64 (BitVec.ofNat 64 pEdges.length), v64 (BitVec.ofNat 64 i),
           a3, a4, a5, v64 gpPtr, a7, a8] := by
  intro k
  induction k with
  | zero => intro _ _ _ hk; omega
  | succ k' ih =>
    intro i F hik _ hCont
    have hi : i < pEdges.length := by omega
    have hi12 : i ≤ 12 := by change pEdges.length ≤ 12 at hLen; omega
    have hdrop : pEdges.drop i = (pEdges[i]'hi) :: pEdges.drop (i + 1) :=
      List.drop_eq_getElem_cons hi
    rw [hdrop, BTreeParentHdrsAt_cons] at hCont ⊢
    prog_steps_block
    refine rlk_wpOps_load_bupd_head Entails.rfl ?_
    ipm enter as [hEdges, [hHdr, hHdrs], hF]
    ipm have [exists rest, [pure hp, hSlot, hRest]] consuming hEdges by
      btreeRawEdgesSlotsAt_24x32_focus_edge gpPtr pEdges i hi
    rcases hp with ⟨_, _, hPut⟩
    ipm exit
    simp only [BTreeParentHdrAt, BTreeParentIdxAt, btreeLayout24x32_edgePtr,
      btreeLayout24x32_parentPtr, btreeLayout24x32_parentIdxPtr] at hPut ⊢
    rw [← bv64_edge_addr gpPtr hi12]
    prog_steps_block
    have hPut' :
        (ptsToU64 (gpPtr + (BitVec.ofNat 64 i <<< 3) + 0x278#64) .full (pEdges[i]'hi) ∗ rest) ⊢
        BTreeRawEdgesSlotsAt btreeLayout24x32 gpPtr pEdges := by
      rw [bv64_edge_addr gpPtr hi12]; exact hPut
    have hHdrNew :
        (ptsTo (pEdges[i] + 0x160#64) .full (Val.encodeLE MemW.w64 (v64 gpPtr)) ∗
         ptsTo (pEdges[i] + 0x270#64) .full
           (Val.encodeLE MemW.w16 (Val.int W.w16 (BitVec.ofNat 16 i)))) ⊢
        BTreeParentHdrAt btreeLayout24x32 (pEdges[i]'hi) gpPtr (some i) := by
      simp only [BTreeParentHdrAt, BTreeParentIdxAt, btreeLayout24x32_parentPtr,
        btreeLayout24x32_parentIdxPtr, Val.encodeLE, ptsToU64, ptsToU16]
      exact Entails.rfl
    have hNextEq : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    cases k' with
    | zero =>
      have hFalse : (BitVec.ofNat 64 pEdges.length != BitVec.ofNat 64 i + 1#64) = false := by
        rw [hNextEq]
        have : pEdges.length = i + 1 := by omega
        simp [this]
      prog_branch_false
      rw [bv64_trunc16 hi12]
      have hDropNil : pEdges.drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
      simp only [hDropNil, BTreeParentHdrsAt_nil] at hCont ⊢
      refine Entails.trans ?_ hCont
      refine Entails.trans (Entails.of_eq (by sep_perm : _ =
        ((ptsToU64 (gpPtr + (BitVec.ofNat 64 i <<< 3) + 0x278#64) .full (pEdges[i]'hi) ∗ rest) ∗
         ((ptsTo (pEdges[i] + 0x160#64) .full (Val.encodeLE MemW.w64 (v64 gpPtr)) ∗
           ptsTo (pEdges[i] + 0x270#64) .full
             (Val.encodeLE MemW.w16 (Val.int W.w16 (BitVec.ofNat 16 i)))) ∗ emp) ∗
         (F ∗ □ emp)))) ?_
      exact sepConj_mono hPut' (sepConj_mono (sepConj_mono hHdrNew Entails.rfl) (sepConj_elim_left _ _))
    | succ k'' =>
      have hTrue : (BitVec.ofNat 64 pEdges.length != BitVec.ofNat 64 i + 1#64) = true := by
        rw [hNextEq]
        simp only [bne_iff_ne, ne_eq]
        intro heq
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.reducePow] at this
        have : pEdges.length ≤ 12 := hLen
        omega
      prog_branch_true
      rw [hNextEq, bv64_trunc16 hi12]
      refine Entails.trans (Entails.of_eq (by sep_perm : _ =
        ((ptsToU64 (gpPtr + (BitVec.ofNat 64 i <<< 3) + 0x278#64) .full (pEdges[i]'hi) ∗ rest) ∗
         BTreeParentHdrsAt btreeLayout24x32 gpPtr (i + 1 + 1) (pEdges.drop (i + 1)) ∗
         (((ptsTo (pEdges[i] + 0x160#64) .full (Val.encodeLE MemW.w64 (v64 gpPtr)) ∗
            ptsTo (pEdges[i] + 0x270#64) .full
              (Val.encodeLE MemW.w16 (Val.int W.w16 (BitVec.ofNat 16 i)))) ∗ F) ∗ □ emp)))) ?_
      refine Entails.trans (sepConj_mono (Entails.trans hPut' (bupd_intro _)) (sepConj_mono Entails.rfl
        (Entails.trans (sepConj_elim_left _ _) (sepConj_mono hHdrNew Entails.rfl)))) ?_
      refine ih (i + 1) (BTreeParentHdrAt btreeLayout24x32 (pEdges[i]'hi) gpPtr (some i) ∗ F)
        (by omega) (by omega) ?_
      refine Entails.trans (Entails.of_eq (by sep_perm)) hCont

private theorem rlk_reparent_b32 {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (deallocOps : BTreeDeallocOps B onExit pl)
    (targets : BTreeRemoveLeafKvTargets) (atom : CodeAtom)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post : List Val → SepProp)
    (leftPtr rightPtr : BitVec 64) (lEdges : List (BitVec 64))
    (a1 a2 a3 a4 : Val)
    (hLen : lEdges.length ≤ BTREE_MAX_EDGES) :
    ∀ (k j off : Nat) (F : SepProp),
      j + k = lEdges.length → 0 < k →
      ((BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr lEdges ∗
        BTreeParentHdrsAt btreeLayout24x32 leftPtr j (lEdges.drop j) ∗ F) ⊢
          rlkWpBlk deallocOps targets atom cfg ab post 33 [a1, a2, a3, a4]) →
      (BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr lEdges ∗
       BTreeParentHdrsAt btreeLayout24x32 rightPtr off (lEdges.drop j) ∗ F) ⊢
        rlkWpBlk deallocOps targets atom cfg ab post 32
          [v64 (BitVec.ofNat 64 lEdges.length), a1, a2, a3, a4,
           v64 leftPtr, v64 (BitVec.ofNat 64 j)] := by
  intro k
  induction k with
  | zero => intro _ _ _ _ hk; omega
  | succ k' ih =>
    intro j off F hjk _ hCont
    have hj : j < lEdges.length := by omega
    have hj12 : j ≤ 12 := by change lEdges.length ≤ 12 at hLen; omega
    have hdrop : lEdges.drop j = (lEdges[j]'hj) :: lEdges.drop (j + 1) :=
      List.drop_eq_getElem_cons hj
    rw [hdrop, BTreeParentHdrsAt_cons] at hCont ⊢
    ipm enter as [hEdges, [hHdr, hHdrs], hF]
    ipm have [exists rest, [pure hp, hSlot, hRest]] consuming hEdges by
      btreeRawEdgesSlotsAt_24x32_focus_edge leftPtr lEdges j hj
    rcases hp with ⟨_, _, hPut⟩
    ipm exit
    simp only [BTreeParentHdrAt, BTreeParentIdxAt, btreeLayout24x32_edgePtr,
      btreeLayout24x32_parentPtr, btreeLayout24x32_parentIdxPtr] at hPut ⊢
    rw [← bv64_edge_addr leftPtr hj12]
    prog_steps_block
    have hPut' :
        (ptsToU64 (leftPtr + (BitVec.ofNat 64 j <<< 3) + 0x278#64) .full (lEdges[j]'hj) ∗ rest) ⊢
        BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr lEdges := by
      rw [bv64_edge_addr leftPtr hj12]; exact hPut
    have hHdrNew :
        (ptsTo (lEdges[j] + 0x160#64) .full (Val.encodeLE MemW.w64 (v64 leftPtr)) ∗
         ptsTo (lEdges[j] + 0x270#64) .full
           (Val.encodeLE MemW.w16 (Val.int W.w16 (BitVec.ofNat 16 j)))) ⊢
        BTreeParentHdrAt btreeLayout24x32 (lEdges[j]'hj) leftPtr (some j) := by
      simp only [BTreeParentHdrAt, BTreeParentIdxAt, btreeLayout24x32_parentPtr,
        btreeLayout24x32_parentIdxPtr, Val.encodeLE, ptsToU64, ptsToU16]
      exact Entails.rfl
    have hNextEq : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    cases k' with
    | zero =>
      have hFalse : (BitVec.ofNat 64 lEdges.length != BitVec.ofNat 64 j + 1#64) = false := by
        rw [hNextEq]
        have : lEdges.length = j + 1 := by omega
        simp [this]
      prog_branch_false
      rw [bv64_trunc16 hj12]
      have hDropNil : lEdges.drop (j + 1) = [] := List.drop_eq_nil_of_le (by omega)
      simp only [hDropNil, BTreeParentHdrsAt_nil] at hCont ⊢
      refine Entails.trans ?_ hCont
      refine Entails.trans (Entails.of_eq (by sep_perm : _ =
        ((ptsToU64 (leftPtr + (BitVec.ofNat 64 j <<< 3) + 0x278#64) .full (lEdges[j]'hj) ∗ rest) ∗
         ((ptsTo (lEdges[j] + 0x160#64) .full (Val.encodeLE MemW.w64 (v64 leftPtr)) ∗
           ptsTo (lEdges[j] + 0x270#64) .full
             (Val.encodeLE MemW.w16 (Val.int W.w16 (BitVec.ofNat 16 j)))) ∗ emp) ∗
         (F ∗ □ emp)))) ?_
      exact sepConj_mono hPut' (sepConj_mono (sepConj_mono hHdrNew Entails.rfl) (sepConj_elim_left _ _))
    | succ k'' =>
      have hTrue : (BitVec.ofNat 64 lEdges.length != BitVec.ofNat 64 j + 1#64) = true := by
        rw [hNextEq]
        simp only [bne_iff_ne, ne_eq]
        intro heq
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat, Nat.reducePow] at this
        have : lEdges.length ≤ 12 := hLen
        omega
      prog_branch_true
      rw [hNextEq, bv64_trunc16 hj12]
      refine Entails.trans (Entails.of_eq (by sep_perm : _ =
        ((ptsToU64 (leftPtr + (BitVec.ofNat 64 j <<< 3) + 0x278#64) .full (lEdges[j]'hj) ∗ rest) ∗
         BTreeParentHdrsAt btreeLayout24x32 rightPtr (off + 1) (lEdges.drop (j + 1)) ∗
         (((ptsTo (lEdges[j] + 0x160#64) .full (Val.encodeLE MemW.w64 (v64 leftPtr)) ∗
            ptsTo (lEdges[j] + 0x270#64) .full
              (Val.encodeLE MemW.w16 (Val.int W.w16 (BitVec.ofNat 16 j)))) ∗ F) ∗ □ emp)))) ?_
      refine Entails.trans (sepConj_mono hPut' (sepConj_mono Entails.rfl
        (Entails.trans (sepConj_elim_left _ _) (sepConj_mono hHdrNew Entails.rfl)))) ?_
      refine ih (j + 1) (off + 1) (BTreeParentHdrAt btreeLayout24x32 (lEdges[j]'hj) leftPtr (some j) ∗ F)
        (by omega) (by omega) ?_
      refine Entails.trans (Entails.of_eq (by sep_perm)) hCont

/-! ## 5. Inlined Upward Merge (`B27 → B28 → B29 → B30 → B31 → B32 → B33 → B18`) -/

private theorem bv64_zext16 {n : Nat} (hn : n < 2 ^ 16) :
    BitVec.zeroExtend 64 (BitVec.ofNat 16 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow]
  omega

private theorem ptsTo_32_split_2v128 {p : BitVec 64} {bs : List (BitVec 8)}
    (hlen : bs.length = 32) :
    ptsTo p .full bs =
      (ptsToU128 p .full (AsmCore.word128OfBytesLE bs 0) ∗
       ptsToU128 (p + 16#64) .full (AsmCore.word128OfBytesLE bs 16)) := by
  have hsplit := ptsTo_split_at_eq (base := p) (dq := .full) (bs := bs) (k := 16) (by omega) (by omega)
  have hw0 : ptsTo p .full (bs.take 16) = ptsToU128 p .full (AsmCore.word128OfBytesLE bs 0) := by
    rw [ptsToU128]; congr 1
    simpa using (AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega)).symm
  have hw1 : ptsTo (p + 16#64) .full (bs.drop 16) =
      ptsToU128 (p + 16#64) .full (AsmCore.word128OfBytesLE bs 16) := by
    rw [ptsToU128]; congr 1
    have htake : (bs.drop 16).take 16 = bs.drop 16 := List.take_of_length_le (by simp [hlen])
    simpa [htake] using (AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 16) (by omega)).symm
  rw [hsplit, hw0, hw1]

private theorem bv64_mul24 {k : Nat} (hk : k ≤ 11) :
    (BitVec.ofNat 64 k + (BitVec.ofNat 64 k <<< 1)) <<< 3 = BitVec.ofNat 64 (24 * k) := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => decide
  | _ + 12 => omega

private theorem bv64_mul32 {k : Nat} (hk : k ≤ 11) :
    BitVec.ofNat 64 k <<< 5 = BitVec.ofNat 64 (32 * k) := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => decide
  | _ + 12 => omega

private theorem bv64_mul8 {k : Nat} (hk : k ≤ 12) :
    BitVec.ofNat 64 k <<< 3 = BitVec.ofNat 64 (8 * k) := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => decide
  | _ + 13 => omega

private theorem bv64_count_sub {n i : Nat} (hi : i < n) (hn : n ≤ 11) :
    BitVec.ofNat 64 n + ~~~(BitVec.ofNat 64 i) = BitVec.ofNat 64 (n - 1 - i) := by
  have hnot : ~~~(BitVec.ofNat 64 i) = -BitVec.ofNat 64 (i + 1) := by
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => decide
    | _ + 11 => omega
  rw [hnot]
  have h1 : BitVec.ofNat 64 n = BitVec.ofNat 64 (n - 1 - i) + BitVec.ofNat 64 (i + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]
    omega
  rw [h1]; bv_omega

private theorem bv64_key_sext_addr (p : BitVec 64) {i : Nat} (hi : i ≤ 11) :
    p + BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 i)) * 24#64 + 0x168#64 =
      p + BitVec.ofNat 64 (0x168 + 24 * i) := by
  rw [BitVec.add_assoc]; congr 1
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => decide
  | _ + 12 => omega

private theorem bv64_key_sext_addr16 (p : BitVec 64) {i : Nat} (hi : i ≤ 11) :
    p + BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 i)) * 24#64 + 0x178#64 =
      p + BitVec.ofNat 64 (0x168 + 24 * i) + 16#64 := by
  rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => decide
  | _ + 12 => omega

private theorem bv64_key_sext_addr24 (p : BitVec 64) {i : Nat} (hi : i ≤ 11) :
    p + BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 i)) * 24#64 + 0x180#64 =
      p + BitVec.ofNat 64 (0x168 + 24 * i) + 24#64 := by
  rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => decide
  | _ + 12 => omega

private theorem bv64_key_zext_addr (p : BitVec 64) {i : Nat} (hi : i ≤ 11) :
    p + 0x168#64 + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 i)) * 24#64 =
      p + BitVec.ofNat 64 (0x168 + 24 * i) := by
  rw [BitVec.add_assoc]; congr 1
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => decide
  | _ + 12 => omega

private theorem bv64_key_madd_addr (p : BitVec 64) {i : Nat} (hi : i ≤ 11) :
    p + 0x168#64 + BitVec.ofNat 64 i * 24#64 =
      p + BitVec.ofNat 64 (0x168 + 24 * i) := by
  rw [BitVec.add_assoc]; congr 1
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => decide
  | _ + 12 => omega

private theorem btreeRawNodeSlotsAt_24x32_unpack (nodePtr : BitVec 64)
    (valsBs keysBs : List (List (BitVec 8))) (len : Nat) :
    BTreeRawNodeSlotsAt btreeLayout24x32 nodePtr valsBs keysBs len ⊢
      ⌜nodePtr ≠ 0#64 ∧ nodePtr.toNat % 8 = 0 ∧ nodePtr.toNat + 632 ≤ 2 ^ 64 ∧
        len ≤ 11 ∧ keysBs.length = len ∧ AllLen 24 keysBs ∧
        valsBs.length = len ∧ AllLen 32 valsBs⌝ ∗
      ptsTo (nodePtr + 0x168#64) .full keysBs.flatten ∗
      ptsToUninit (nodePtr + BitVec.ofNat 64 (0x168 + 24 * len)) (24 * (11 - len)) ∗
      ptsTo (nodePtr + 0#64) .full valsBs.flatten ∗
      ptsToUninit (nodePtr + BitVec.ofNat 64 (32 * len)) (32 * (11 - len)) ∗
      ptsToU16 (nodePtr + 0x272#64) .full (BitVec.ofNat 16 len) ∗
      ptsToUninit (nodePtr + 0x274#64) 4 := by
  unfold BTreeRawNodeSlotsAt
  simp only [btreeLayout24x32_lenPtr, btreeLayout24x32_leafPadOwn]
  simp only [btreeLayout24x32, BTREE_CAPACITY, BTREE_B, Nat.zero_add]
  exact Entails.rfl

private theorem btreeRawEdgesSlotsAt_24x32_unpack (nodePtr : BitVec 64)
    (edgePtrs : List (BitVec 64)) :
    BTreeRawEdgesSlotsAt btreeLayout24x32 nodePtr edgePtrs ⊢
      ⌜nodePtr.toNat + 728 ≤ 2 ^ 64 ∧ edgePtrs.length ≤ 12⌝ ∗
      ptsTo (nodePtr + 0x278#64) .full (edgePtrs.map AsmCore.leBytes64).flatten ∗
      ptsToUninit (nodePtr + BitVec.ofNat 64 (0x278 + 8 * edgePtrs.length))
        (8 * (12 - edgePtrs.length)) := by
  unfold BTreeRawEdgesSlotsAt
  simp only [btreeLayout24x32_internalPadOwn, emp_sepConj]
  exact Entails.rfl

private theorem btreeRawNodeSlotsAt_24x32_pack (nodePtr : BitVec 64)
    (valsBs keysBs : List (List (BitVec 8))) (len : Nat)
    (hne : nodePtr ≠ 0#64) (hal : nodePtr.toNat % 8 = 0)
    (h632 : nodePtr.toNat + 632 ≤ 2 ^ 64) (hcap : len ≤ 11)
    (hkLen : keysBs.length = len) (hkAll : AllLen 24 keysBs)
    (hvLen : valsBs.length = len) (hvAll : AllLen 32 valsBs) :
    (ptsTo (nodePtr + 0x168#64) .full keysBs.flatten ∗
     ptsToUninit (nodePtr + BitVec.ofNat 64 (0x168 + 24 * len)) (24 * (11 - len)) ∗
     ptsTo (nodePtr + 0#64) .full valsBs.flatten ∗
     ptsToUninit (nodePtr + BitVec.ofNat 64 (32 * len)) (32 * (11 - len)) ∗
     ptsToU16 (nodePtr + 0x272#64) .full (BitVec.ofNat 16 len) ∗
     ptsToUninit (nodePtr + 0x274#64) 4) ⊢
      BTreeRawNodeSlotsAt btreeLayout24x32 nodePtr valsBs keysBs len := by
  unfold BTreeRawNodeSlotsAt
  simp only [btreeLayout24x32_lenPtr, btreeLayout24x32_leafPadOwn]
  simp only [btreeLayout24x32, BTREE_CAPACITY, BTREE_B, Nat.zero_add]
  exact pure_sepConj_intro_left ⟨hne, hal, h632, hcap, hkLen, hkAll, hvLen, hvAll⟩ Entails.rfl

private theorem btreeRawEdgesSlotsAt_24x32_pack (nodePtr : BitVec 64)
    (edgePtrs : List (BitVec 64))
    (h728 : nodePtr.toNat + 728 ≤ 2 ^ 64) (hcap : edgePtrs.length ≤ 12) :
    (ptsTo (nodePtr + 0x278#64) .full (edgePtrs.map AsmCore.leBytes64).flatten ∗
     ptsToUninit (nodePtr + BitVec.ofNat 64 (0x278 + 8 * edgePtrs.length))
       (8 * (12 - edgePtrs.length))) ⊢
      BTreeRawEdgesSlotsAt btreeLayout24x32 nodePtr edgePtrs := by
  unfold BTreeRawEdgesSlotsAt
  simp only [btreeLayout24x32_internalPadOwn, emp_sepConj]
  exact pure_sepConj_intro_left ⟨h728, hcap⟩ Entails.rfl

private theorem rlk_up_merge_b29 {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (deallocOps : BTreeDeallocOps B onExit pl)
    (targets : BTreeRemoveLeafKvTargets) (atom : CodeAtom)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post : List Val → SepProp)
    (gpPtr leftPtr rightPtr : BitVec 64)
    (leftEdgeIdx gpH : Nat)
    (pVals pKeys lVals lKeys rVals rKeys : List (List (BitVec 8)))
    (pEdges lEdges rEdges : List (BitVec 64))
    (staleK staleV : List (BitVec 8))
    (bCur : B) (F : SepProp)
    (hGpNe : gpPtr ≠ 0#64) (hGpAl : gpPtr.toNat % 8 = 0)
    (hGp632 : gpPtr.toNat + 632 ≤ 2 ^ 64) (hGpCap : pKeys.length ≤ 11)
    (hGpKAll : AllLen 24 pKeys) (hGpVLen : pVals.length = pKeys.length) (hGpVAll : AllLen 32 pVals)
    (hLeft728 : leftPtr.toNat + 728 ≤ 2 ^ 64)
    (hRight728 : rightPtr.toNat + 728 ≤ 2 ^ 64) (hRightECap : rEdges.length ≤ 12)
    (hEdgeLt : leftEdgeIdx < pKeys.length)
    (hMergedCap : lKeys.length + 1 + rKeys.length ≤ 11)
    (hGpH : 2 ≤ gpH) (hGpH_lt : gpH < 2 ^ 64)
    (hlEdgesLen : lEdges.length = lKeys.length + 1)
    (hrEdgesLen : rEdges.length = rKeys.length + 1)
    (hStaleKLen : staleK.length = 24) (hStaleVLen : staleV.length = 32)
    (hCont : ∀ (bNext : B) (newGpLen : Nat),
      deallocOps.deallocStep bCur 728 bNext →
      newGpLen = pKeys.length - 1 →
      (deallocOps.pool bNext ∗
       BTreeRawNodeSlotsAt btreeLayout24x32 gpPtr
         (mtNewParent pVals leftEdgeIdx) (mtNewParent pKeys leftEdgeIdx) (pKeys.length - 1) ∗
       BTreeRawEdgesSlotsAt btreeLayout24x32 gpPtr (mtNewParentEdges pEdges leftEdgeIdx) ∗
       BTreeParentHdrsAt btreeLayout24x32 gpPtr (leftEdgeIdx + 1) (pEdges.drop (leftEdgeIdx + 2)) ∗
       BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr
         (mtNewLeft lVals (pVals.getD leftEdgeIdx []) rVals)
         (mtNewLeft lKeys (pKeys.getD leftEdgeIdx []) rKeys) (lKeys.length + 1 + rKeys.length) ∗
       BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr (mtNewLeftEdges lEdges rEdges) ∗
       BTreeParentHdrsAt btreeLayout24x32 leftPtr (lKeys.length + 1) rEdges ∗
       ptsToUninit (ab 0 + 0x30#64) 24 ∗ ptsToUninit (ab 0 + 0x110#64) 32 ∗ F) ⊢
        if 4 < newGpLen then
          rlkWpBlk deallocOps targets atom cfg ab post 14 []
        else
          rlkWpBlk deallocOps targets atom cfg ab post 19
            [v64 (BitVec.ofNat 64 newGpLen), v64 gpPtr, v64 (ab 0 + 0x140#64),
             v64 (BitVec.ofNat 64 gpH)]) :
    (deallocOps.pool bCur ∗
     ptsToU16 (gpPtr + 0x272#64) .full (BitVec.ofNat 16 pKeys.length) ∗
     ptsTo (gpPtr + 0x168#64) .full (pKeys.take leftEdgeIdx).flatten ∗
     ptsTo (gpPtr + BitVec.ofNat 64 (0x168 + 24 * leftEdgeIdx)) .full
       ((pKeys.drop (leftEdgeIdx + 1)).flatten ++ staleK) ∗
     ptsToUninit (gpPtr + BitVec.ofNat 64 (0x168 + 24 * pKeys.length)) (24 * (11 - pKeys.length)) ∗
     ptsTo (gpPtr + 0#64) .full (pVals.take leftEdgeIdx).flatten ∗
     ptsTo (gpPtr + BitVec.ofNat 64 (32 * leftEdgeIdx)) .full
       ((pVals.drop (leftEdgeIdx + 1)).flatten ++ staleV) ∗
     ptsToUninit (gpPtr + BitVec.ofNat 64 (32 * pKeys.length)) (32 * (11 - pKeys.length)) ∗
     ptsToUninit (gpPtr + 0x274#64) 4 ∗
     (|==> BTreeRawEdgesSlotsAt btreeLayout24x32 gpPtr (mtNewParentEdges pEdges leftEdgeIdx)) ∗
     BTreeParentHdrsAt btreeLayout24x32 gpPtr (leftEdgeIdx + 1) (pEdges.drop (leftEdgeIdx + 2)) ∗
     BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr
       (mtNewLeft lVals (pVals.getD leftEdgeIdx []) rVals)
       (mtNewLeft lKeys (pKeys.getD leftEdgeIdx []) rKeys) (lKeys.length + 1 + rKeys.length) ∗
     ptsTo (leftPtr + 0x278#64) .full (lEdges.map leBytes64).flatten ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (0x278 + 8 * lEdges.length)) (8 * (12 - lEdges.length)) ∗
     BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr rVals rKeys rKeys.length ∗
     BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr rEdges ∗
     BTreeParentHdrAt btreeLayout24x32 rightPtr gpPtr (some (leftEdgeIdx + 1)) ∗
     BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 rEdges ∗
     deallocOps.block rightPtr 728 ∗
     ptsToU64 (ab 0 + 0x30#64) .full (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length)) ∗
     ptsToU64 (ab 0 + 0x38#64) .full (BitVec.ofNat 64 rKeys.length) ∗
     ptsToU64 (ab 0 + 0x40#64) .full (BitVec.ofNat 64 gpH) ∗
     ptsToU128 (ab 0 + 0x110#64) .full (word128OfBytesLE (pVals.getD leftEdgeIdx []) 0) ∗
     ptsToU128 (ab 0 + 0x120#64) .full (word128OfBytesLE (pVals.getD leftEdgeIdx []) 16) ∗
     F) ⊢
      rlkWpBlk deallocOps targets atom cfg ab post 29
        [v64 (BitVec.ofNat 64 lKeys.length),
         v64 rightPtr,
         v64 (ab 0 + 0x140#64),
         v64 (BitVec.ofNat 64 rKeys.length),
         v64 gpPtr,
         v64 leftPtr,
         v64 (BitVec.ofNat 64 (lKeys.length + 1))] := by
  let F_stay : SepProp :=
    deallocOps.pool bCur ∗
    (|==> BTreeRawEdgesSlotsAt btreeLayout24x32 gpPtr (mtNewParentEdges pEdges leftEdgeIdx)) ∗
    BTreeParentHdrsAt btreeLayout24x32 gpPtr (leftEdgeIdx + 1) (pEdges.drop (leftEdgeIdx + 2)) ∗
    BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr
      (mtNewLeft lVals (pVals.getD leftEdgeIdx []) rVals)
      (mtNewLeft lKeys (pKeys.getD leftEdgeIdx []) rKeys) (lKeys.length + 1 + rKeys.length) ∗
    BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr rVals rKeys rKeys.length ∗
    BTreeParentHdrAt btreeLayout24x32 rightPtr gpPtr (some (leftEdgeIdx + 1)) ∗
    deallocOps.block rightPtr 728 ∗
    ptsToU64 (ab 0 + 0x38#64) .full (BitVec.ofNat 64 rKeys.length) ∗
    ptsToU128 (ab 0 + 0x110#64) .full (word128OfBytesLE (pVals.getD leftEdgeIdx []) 0) ∗
    ptsToU128 (ab 0 + 0x120#64) .full (word128OfBytesLE (pVals.getD leftEdgeIdx []) 16) ∗ F
  let F_gpBody : SepProp :=
    ptsTo (gpPtr + 0x168#64) .full (pKeys.take leftEdgeIdx).flatten ∗
    ptsTo (gpPtr + BitVec.ofNat 64 (0x168 + 24 * leftEdgeIdx)) .full
      ((pKeys.drop (leftEdgeIdx + 1)).flatten ++ staleK) ∗
    ptsToUninit (gpPtr + BitVec.ofNat 64 (0x168 + 24 * pKeys.length)) (24 * (11 - pKeys.length)) ∗
    ptsTo (gpPtr + 0#64) .full (pVals.take leftEdgeIdx).flatten ∗
    ptsTo (gpPtr + BitVec.ofNat 64 (32 * leftEdgeIdx)) .full
      ((pVals.drop (leftEdgeIdx + 1)).flatten ++ staleV) ∗
    ptsToUninit (gpPtr + BitVec.ofNat 64 (32 * pKeys.length)) (32 * (11 - pKeys.length)) ∗
    ptsToUninit (gpPtr + 0x274#64) 4
  refine Entails.trans (Entails.of_eq (by
    dsimp only [F_stay, F_gpBody]; sep_perm : _ =
    (ptsToU16 (gpPtr + 0x272#64) .full (BitVec.ofNat 16 pKeys.length) ∗
     ptsToU64 (ab 0 + 0x40#64) .full (BitVec.ofNat 64 gpH) ∗
     ptsToU64 (ab 0 + 0x30#64) .full (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length)) ∗
     ptsTo (leftPtr + 0x278#64) .full (lEdges.map leBytes64).flatten ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (0x278 + 8 * lEdges.length)) (8 * (12 - lEdges.length)) ∗
     BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr rEdges ∗
     BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 rEdges ∗
     F_gpBody ∗ F_stay))) ?_
  prog_steps_block
  have hGpHGe2 : (BitVec.ult (BitVec.ofNat 64 gpH) 2#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.reducePow, decide_eq_false_iff_not]; omega
  prog_branch_false
  prog_steps_block
  have hB30Ne : (BitVec.ofNat 64 rKeys.length + 1#64 !=
      BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length) - BitVec.ofNat 64 lKeys.length) = false := by
    simp only [bne_eq_false_iff_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  prog_branch_false
  prog_steps_block
  have hGpLenSub : BitVec.truncate 16 (BitVec.zeroExtend 32 (BitVec.ofNat 16 pKeys.length) - 1#32) =
      BitVec.ofNat 16 (pKeys.length - 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_sub,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have hGpNewRaw :
      (ptsTo (gpPtr + 0x272#64) .full
         (leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 32 (BitVec.ofNat 16 pKeys.length) - 1#32))) ∗
       F_gpBody) ⊢
      |==> BTreeRawNodeSlotsAt btreeLayout24x32 gpPtr
        (mtNewParent pVals leftEdgeIdx) (mtNewParent pKeys leftEdgeIdx) (pKeys.length - 1) := by
    rw [hGpLenSub]
    refine Entails.trans ?_
      (btreeRawNodeSlotsAt_24x32_erase_repack gpPtr pVals pKeys pKeys.length leftEdgeIdx
        staleK staleV hGpNe hGpAl hGp632 hGpCap hEdgeLt rfl hGpKAll hGpVLen hGpVAll hStaleKLen hStaleVLen)
    exact Entails.of_eq (by
      dsimp only [F_gpBody, ptsToU16, BTREE_CAPACITY, BTREE_B]; sep_perm)
  have hLeftEUSplit :
      ptsToUninit (leftPtr + BitVec.ofNat 64 (0x278 + 8 * lEdges.length)) (8 * (12 - lEdges.length)) =
      (ptsToUninit (leftPtr + BitVec.ofNat 64 (0x278 + 8 * lEdges.length)) (8 * rEdges.length) ∗
       ptsToUninit (leftPtr + BitVec.ofNat 64 (0x278 + 8 * (lEdges.length + rEdges.length)))
         (8 * (12 - (lEdges.length + rEdges.length)))) := by
    have hcap : 8 * (12 - lEdges.length) =
        8 * rEdges.length + 8 * (12 - (lEdges.length + rEdges.length)) := by omega
    rw [hcap]
    have hs := ptsToUninit_split (leftPtr + BitVec.ofNat 64 (0x278 + 8 * lEdges.length))
      (8 * rEdges.length) (8 * (12 - (lEdges.length + rEdges.length))) (by omega)
    have ha : leftPtr + BitVec.ofNat 64 (0x278 + 8 * lEdges.length) +
        BitVec.ofNat 64 (8 * rEdges.length) =
        leftPtr + BitVec.ofNat 64 (0x278 + 8 * (lEdges.length + rEdges.length)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; omega
    rw [ha] at hs; exact hs
  rw [hLeftEUSplit]
  dsimp only [Val.encodeLE]
  refine Entails.trans (Entails.of_eq (by
    sep_perm : _ =
    ((ptsTo (gpPtr + 0x272#64) .full
        (leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 32 (BitVec.ofNat 16 pKeys.length) - 1#32))) ∗
      F_gpBody) ∗
     (ptsToU64 (ab 0 + 0x40#64) .full (BitVec.ofNat 64 gpH) ∗
      ptsToU64 (ab 0 + 0x30#64) .full (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length)) ∗
      ptsTo (leftPtr + 0x278#64) .full (lEdges.map leBytes64).flatten ∗
      ptsToUninit (leftPtr + BitVec.ofNat 64 (0x278 + 8 * lEdges.length)) (8 * rEdges.length) ∗
      ptsToUninit (leftPtr + BitVec.ofNat 64 (0x278 + 8 * (lEdges.length + rEdges.length)))
        (8 * (12 - (lEdges.length + rEdges.length))) ∗
      BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr rEdges ∗
      BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 rEdges ∗
      F_stay)))) ?_
  refine rlk_wpOps_call_bupd_head hGpNewRaw ?_
  ipm enter as [hGpRawNew, hSp40, hSp30, hLeftE0, hLeftEU0, hLeftEU1, hRightE, hRightChHdrs, hStay]
  ipm have [pure _, hRE, hREU] consuming hRightE by btreeRawEdgesSlotsAt_24x32_unpack rightPtr rEdges
  ipm exit
  have hRLenP1 : BitVec.ofNat 64 rKeys.length + 1#64 = BitVec.ofNat 64 rEdges.length := by
    rw [hrEdgesLen]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have hRELen8 : (BitVec.ofNat 64 rKeys.length + 1#64) <<< 3 = BitVec.ofNat 64 (8 * rEdges.length) := by
    rw [hRLenP1, bv64_mul8 (by omega : rEdges.length ≤ 12)]
  have hLeftEDst : leftPtr + 0x278#64 + (BitVec.ofNat 64 (lKeys.length + 1) <<< 3) =
      leftPtr + BitVec.ofNat 64 (0x278 + 8 * lEdges.length) := by
    rw [← hlEdgesLen, bv64_mul8 (by omega : lEdges.length ≤ 12), BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; omega
  have hREBytesLen : (rEdges.map leBytes64).flatten.length = 8 * rEdges.length := by
    rw [allLen_flatten_length (allLen_map_leBytes64 rEdges)]; simp
  have hLeftEDstToNat : (leftPtr + BitVec.ofNat 64 (0x278 + 8 * lEdges.length)).toNat =
      leftPtr.toNat + 0x278 + 8 * lEdges.length := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega
  have hRightEToNat : (rightPtr + 0x278#64).toNat = rightPtr.toNat + 0x278 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega
  have hRELen8ToNat : (BitVec.ofNat 64 (8 * rEdges.length)).toNat = 8 * rEdges.length := by
    simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega
  refine Entails.trans (Entails.of_eq (by
    sep_perm : _ =
    (ptsToUninit (leftPtr + BitVec.ofNat 64 (0x278 + 8 * lEdges.length)) (8 * rEdges.length) ∗
     ptsTo (rightPtr + 0x278#64) .full (rEdges.map leBytes64).flatten ∗
     ptsToUninit (rightPtr + BitVec.ofNat 64 (0x278 + 8 * rEdges.length)) (8 * (12 - rEdges.length)) ∗
     ptsTo (leftPtr + 0x278#64) .full (lEdges.map leBytes64).flatten ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (0x278 + 8 * (lEdges.length + rEdges.length)))
       (8 * (12 - (lEdges.length + rEdges.length))) ∗
     BTreeRawNodeSlotsAt btreeLayout24x32 gpPtr
       (mtNewParent pVals leftEdgeIdx) (mtNewParent pKeys leftEdgeIdx) (pKeys.length - 1) ∗
     BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 rEdges ∗
     ptsToU64 (ab 0 + 0x40#64) .full (BitVec.ofNat 64 gpH) ∗
     ptsToU64 (ab 0 + 0x30#64) .full (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length)) ∗
     F_stay ∗ □ emp))) ?_
  apply rlk_call_memcpy (srcBs := (rEdges.map leBytes64).flatten)
  · rfl
  · rw [hRELen8, hREBytesLen, hRELen8ToNat]
  · rw [hLeftEDst, hRELen8, hLeftEDstToNat, hRELen8ToNat]; omega
  · rw [hRELen8, hRightEToNat, hRELen8ToNat]; omega
  · rw [hLeftEDst, hRELen8, hRELen8ToNat]; exact Entails.rfl
  rw [hLeftEDst]
  prog_steps_block
  have hMergedEdgesLen : BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length) + 1#64 =
      BitVec.ofNat 64 (mtNewLeftEdges lEdges rEdges).length := by
    simp only [mtNewLeftEdges, List.length_append, hlEdgesLen, hrEdgesLen]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  rw [hMergedEdgesLen]
  have hDropMt : (mtNewLeftEdges lEdges rEdges).drop (lKeys.length + 1) = rEdges := by
    simp [mtNewLeftEdges, ← hlEdgesLen]
  refine Entails.trans ?_
    (rlk_reparent_b32 deallocOps targets atom cfg ab post leftPtr rightPtr
      (mtNewLeftEdges lEdges rEdges)
      (v64 (BitVec.ofNat 64 gpH)) (v64 rightPtr) (v64 (ab 0 + 0x140#64)) (v64 gpPtr)
      (by simp [mtNewLeftEdges, hlEdgesLen, hrEdgesLen]; change lKeys.length + 1 + rKeys.length + 1 ≤ 12; omega)
      rEdges.length (lKeys.length + 1) 0
      (BTreeRawNodeSlotsAt btreeLayout24x32 gpPtr
        (mtNewParent pVals leftEdgeIdx) (mtNewParent pKeys leftEdgeIdx) (pKeys.length - 1) ∗
       BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr rEdges ∗
       ptsToU64 (ab 0 + 0x40#64) .full (BitVec.ofNat 64 gpH) ∗
       ptsToU64 (ab 0 + 0x30#64) .full (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length)) ∗
       F_stay)
      (by simp [mtNewLeftEdges, hlEdgesLen, hrEdgesLen])
      (by omega) ?_)
  · rw [hDropMt]
    ipm enter as [hLE1, hRE0, hREU, hLE0, hLEU, hGpRaw, hRChHdrs, hSp40, hSp30, hStay, hE1]
    ipm have hLE consuming [hLE0, hLE1, hLEU] by
      btreeRawEdgesSlotsAt_24x32_append_repack leftPtr lEdges rEdges hLeft728
        (by change lEdges.length + rEdges.length ≤ 12; omega)
    ipm have hRE consuming [hRE0, hREU] by
      btreeRawEdgesSlotsAt_24x32_pack rightPtr rEdges hRight728 hRightECap
    ipm frame!
  rw [hDropMt]
  prog_steps_block
  prog_steps_block
  have hReclaimRight :
      (BTreeParentHdrAt btreeLayout24x32 rightPtr gpPtr (some (leftEdgeIdx + 1)) ∗
       BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr rVals rKeys rKeys.length ∗
       BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr rEdges) ⊢
      |==> ptsToUninit rightPtr 728 :=
    btreeRawInternalSlotsAt_24x32_reclaim rightPtr gpPtr (some (leftEdgeIdx + 1))
      rVals rKeys rKeys.length rEdges
  let F_dealloc : SepProp :=
    BTreeRawNodeSlotsAt btreeLayout24x32 gpPtr
      (mtNewParent pVals leftEdgeIdx) (mtNewParent pKeys leftEdgeIdx) (pKeys.length - 1) ∗
    (|==> BTreeRawEdgesSlotsAt btreeLayout24x32 gpPtr (mtNewParentEdges pEdges leftEdgeIdx)) ∗
    BTreeParentHdrsAt btreeLayout24x32 gpPtr (leftEdgeIdx + 1) (pEdges.drop (leftEdgeIdx + 2)) ∗
    BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr
      (mtNewLeft lVals (pVals.getD leftEdgeIdx []) rVals)
      (mtNewLeft lKeys (pKeys.getD leftEdgeIdx []) rKeys) (lKeys.length + 1 + rKeys.length) ∗
    BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr (mtNewLeftEdges lEdges rEdges) ∗
    BTreeParentHdrsAt btreeLayout24x32 leftPtr (lKeys.length + 1) rEdges ∗
    ptsToU64 (ab 0 + 0x30#64) .full (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length)) ∗
    ptsToU64 (ab 0 + 0x38#64) .full (BitVec.ofNat 64 rKeys.length) ∗
    ptsToU64 (ab 0 + 0x40#64) .full (BitVec.ofNat 64 gpH) ∗
    ptsToU128 (ab 0 + 0x110#64) .full (word128OfBytesLE (pVals.getD leftEdgeIdx []) 0) ∗
    ptsToU128 (ab 0 + 0x120#64) .full (word128OfBytesLE (pVals.getD leftEdgeIdx []) 16) ∗
    F
  refine Entails.trans (Entails.of_eq (by
    dsimp only [F_stay, F_dealloc]; sep_perm : _ =
    (((BTreeParentHdrAt btreeLayout24x32 rightPtr gpPtr (some (leftEdgeIdx + 1)) ∗
       BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr rVals rKeys rKeys.length ∗
       BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr rEdges) ∗
      (deallocOps.block rightPtr 728 ∗ deallocOps.pool bCur)) ∗ F_dealloc))) ?_
  apply rlk_call_dealloc (b := bCur) (sz := 728) (hsz := by decide) (F := F_dealloc)
  · rfl
  · decide
  · exact Entails.trans
      (sepConj_mono (Entails.trans (sepConj_mono hReclaimRight Entails.rfl) (bupd_frame_r _ _)) Entails.rfl)
      (Entails.trans (bupd_frame_r _ _) (bupd_mono (Entails.of_eq (by sep_perm))))
  intro bNext hDeallocStep
  have hReclaimSp :
      ((|==> BTreeRawEdgesSlotsAt btreeLayout24x32 gpPtr (mtNewParentEdges pEdges leftEdgeIdx)) ∗
       ptsToU64 (ab 0 + 0x30#64) .full (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length)) ∗
       ptsToU64 (ab 0 + 0x38#64) .full (BitVec.ofNat 64 rKeys.length) ∗
       ptsToU64 (ab 0 + 0x40#64) .full (BitVec.ofNat 64 gpH) ∗
       ptsToU128 (ab 0 + 0x110#64) .full (word128OfBytesLE (pVals.getD leftEdgeIdx []) 0) ∗
       ptsToU128 (ab 0 + 0x120#64) .full (word128OfBytesLE (pVals.getD leftEdgeIdx []) 16)) ⊢
      |==> (BTreeRawEdgesSlotsAt btreeLayout24x32 gpPtr (mtNewParentEdges pEdges leftEdgeIdx) ∗
            ptsToUninit (ab 0 + 0x30#64) 24 ∗ ptsToUninit (ab 0 + 0x110#64) 32) := by
    have u1 := ptsToU64_to_uninit (ab 0 + 0x30#64) (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length))
    have u2 := ptsToU64_to_uninit (ab 0 + 0x38#64) (BitVec.ofNat 64 rKeys.length)
    have u3 := ptsToU64_to_uninit (ab 0 + 0x40#64) (BitVec.ofNat 64 gpH)
    have u4 := ptsToU128_to_uninit (ab 0 + 0x110#64) (word128OfBytesLE (pVals.getD leftEdgeIdx []) 0)
    have u5 := ptsToU128_to_uninit (ab 0 + 0x120#64) (word128OfBytesLE (pVals.getD leftEdgeIdx []) 16)
    have s24 : ptsToUninit (ab 0 + 0x30#64) 24 =
        (ptsToUninit (ab 0 + 0x30#64) 8 ∗ ptsToUninit (ab 0 + 0x38#64) 8 ∗
         ptsToUninit (ab 0 + 0x40#64) 8) := by
      have h1 := ptsToUninit_split (ab 0 + 0x30#64) 8 16 (by decide)
      have h2 := ptsToUninit_split (ab 0 + 0x38#64) 8 8 (by decide)
      have a1 : ab 0 + 0x30#64 + 8#64 = ab 0 + 0x38#64 := by bv_omega
      have a2 : ab 0 + 0x38#64 + 8#64 = ab 0 + 0x40#64 := by bv_omega
      rw [h1, a1, h2, a2]
    have s32 : ptsToUninit (ab 0 + 0x110#64) 32 =
        (ptsToUninit (ab 0 + 0x110#64) 16 ∗ ptsToUninit (ab 0 + 0x120#64) 16) := by
      have h1 := ptsToUninit_split (ab 0 + 0x110#64) 16 16 (by decide)
      have a1 : ab 0 + 0x110#64 + 16#64 = ab 0 + 0x120#64 := by bv_omega
      rw [h1, a1]
    rw [s24, s32]
    ipm enter as [hGpE, h1, h2, h3, h4, h5]
    ipm update hGpE' consuming hGpE by Entails.rfl
    ipm update h1' consuming h1 by u1
    ipm update h2' consuming h2 by u2
    ipm update h3' consuming h3 by u3
    ipm update h4' consuming h4 by u4
    ipm update h5' consuming h5 by u5
    ipm update intro
    ipm frame!
  prog_steps 2
  refine Entails.trans (Entails.of_eq (by
    dsimp only [F_dealloc]; sep_perm : _ =
    (((|==> BTreeRawEdgesSlotsAt btreeLayout24x32 gpPtr (mtNewParentEdges pEdges leftEdgeIdx)) ∗
      ptsToU64 (ab 0 + 0x30#64) .full (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length)) ∗
      ptsToU64 (ab 0 + 0x38#64) .full (BitVec.ofNat 64 rKeys.length) ∗
      ptsToU64 (ab 0 + 0x40#64) .full (BitVec.ofNat 64 gpH) ∗
      ptsToU128 (ab 0 + 0x110#64) .full (word128OfBytesLE (pVals.getD leftEdgeIdx []) 0) ∗
      ptsToU128 (ab 0 + 0x120#64) .full (word128OfBytesLE (pVals.getD leftEdgeIdx []) 16)) ∗
     (deallocOps.pool bNext ∗
      BTreeRawNodeSlotsAt btreeLayout24x32 gpPtr
        (mtNewParent pVals leftEdgeIdx) (mtNewParent pKeys leftEdgeIdx) (pKeys.length - 1) ∗
      BTreeParentHdrsAt btreeLayout24x32 gpPtr (leftEdgeIdx + 1) (pEdges.drop (leftEdgeIdx + 2)) ∗
      BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr
        (mtNewLeft lVals (pVals.getD leftEdgeIdx []) rVals)
        (mtNewLeft lKeys (pKeys.getD leftEdgeIdx []) rKeys) (lKeys.length + 1 + rKeys.length) ∗
      BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr (mtNewLeftEdges lEdges rEdges) ∗
      BTreeParentHdrsAt btreeLayout24x32 leftPtr (lKeys.length + 1) rEdges ∗ F)))) ?_
  refine rlk_wpOps_load_bupd_head hReclaimSp ?_
  ipm enter as [[hGpE, hSp30', hSp110'], hPool, hGpRaw, hGpHdrs, hLRaw, hLE, hRChHdrs, hF]
  ipm have [exists gpRest, [pure hGpFoc, hGpLen, hGpRest]] consuming hGpRaw by
    btreeRawNodeSlotsAt_24x32_focus_len gpPtr
      (mtNewParent pVals leftEdgeIdx) (mtNewParent pKeys leftEdgeIdx) (pKeys.length - 1)
  ipm exit
  rcases hGpFoc with ⟨_, _, _, _, _, _, _, _, hGpPut⟩
  prog_steps_block
  have hCmpEq : BitVec.ult 4#32 (BitVec.zeroExtend 32 (BitVec.ofNat 16 (pKeys.length - 1))) =
      decide (4 < pKeys.length - 1) := by
    simp only [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    have : (pKeys.length - 1) % 65536 % 4294967296 = pKeys.length - 1 := by omega
    rw [this]
  by_cases hGt4 : 4 < pKeys.length - 1
  · have hTrue : BitVec.ult 4#32 (BitVec.zeroExtend 32 (BitVec.ofNat 16 (pKeys.length - 1))) = true := by
      rw [hCmpEq]; simp [hGt4]
    prog_branch_true
    have hC := hCont bNext (pKeys.length - 1) hDeallocStep rfl
    simp only [hGt4, ↓reduceIte] at hC
    refine Entails.trans ?_ hC
    refine Entails.trans (sepConj_elim_right _ _) ?_
    refine Entails.trans (Entails.of_eq (by
      sep_perm : _ =
      ((ptsToU16 (gpPtr + 0x272#64) .full (BitVec.ofNat 16 (pKeys.length - 1)) ∗ gpRest) ∗
       (deallocOps.pool bNext ∗
        BTreeRawEdgesSlotsAt btreeLayout24x32 gpPtr (mtNewParentEdges pEdges leftEdgeIdx) ∗
        BTreeParentHdrsAt btreeLayout24x32 gpPtr (leftEdgeIdx + 1) (pEdges.drop (leftEdgeIdx + 2)) ∗
        BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr
          (mtNewLeft lVals (pVals.getD leftEdgeIdx []) rVals)
          (mtNewLeft lKeys (pKeys.getD leftEdgeIdx []) rKeys) (lKeys.length + 1 + rKeys.length) ∗
        BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr (mtNewLeftEdges lEdges rEdges) ∗
        BTreeParentHdrsAt btreeLayout24x32 leftPtr (lKeys.length + 1) rEdges ∗
        ptsToUninit (ab 0 + 0x30#64) 24 ∗ ptsToUninit (ab 0 + 0x110#64) 32 ∗ F)))) ?_
    exact Entails.trans (sepConj_mono hGpPut Entails.rfl) (Entails.of_eq (by sep_perm))
  · have hFalse : BitVec.ult 4#32 (BitVec.zeroExtend 32 (BitVec.ofNat 16 (pKeys.length - 1))) = false := by
      rw [hCmpEq]; simp [hGt4]
    prog_branch_false
    rw [bv64_zext16 (by omega)]
    have hC := hCont bNext (pKeys.length - 1) hDeallocStep rfl
    simp only [hGt4, ↓reduceIte] at hC
    refine Entails.trans ?_ hC
    refine Entails.trans (sepConj_elim_right _ _) ?_
    refine Entails.trans (Entails.of_eq (by
      sep_perm : _ =
      ((ptsToU16 (gpPtr + 0x272#64) .full (BitVec.ofNat 16 (pKeys.length - 1)) ∗ gpRest) ∗
       (deallocOps.pool bNext ∗
        BTreeRawEdgesSlotsAt btreeLayout24x32 gpPtr (mtNewParentEdges pEdges leftEdgeIdx) ∗
        BTreeParentHdrsAt btreeLayout24x32 gpPtr (leftEdgeIdx + 1) (pEdges.drop (leftEdgeIdx + 2)) ∗
        BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr
          (mtNewLeft lVals (pVals.getD leftEdgeIdx []) rVals)
          (mtNewLeft lKeys (pKeys.getD leftEdgeIdx []) rKeys) (lKeys.length + 1 + rKeys.length) ∗
        BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr (mtNewLeftEdges lEdges rEdges) ∗
        BTreeParentHdrsAt btreeLayout24x32 leftPtr (lKeys.length + 1) rEdges ∗
        ptsToUninit (ab 0 + 0x30#64) 24 ∗ ptsToUninit (ab 0 + 0x110#64) 32 ∗ F)))) ?_
    exact Entails.trans (sepConj_mono hGpPut Entails.rfl) (Entails.of_eq (by sep_perm))

private theorem rlk_up_merge_b27 {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (deallocOps : BTreeDeallocOps B onExit pl)
    (targets : BTreeRemoveLeafKvTargets) (atom : CodeAtom)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post : List Val → SepProp)
    (gpPtr leftPtr rightPtr : BitVec 64)
    (leftEdgeIdx gpH : Nat)
    (pVals pKeys lVals lKeys rVals rKeys : List (List (BitVec 8)))
    (pEdges lEdges rEdges : List (BitVec 64))
    (bCur : B) (F : SepProp)
    (hEdgeLt : leftEdgeIdx < pKeys.length)
    (hMergedCap : lKeys.length + 1 + rKeys.length ≤ BTREE_CAPACITY)
    (hGpH : 2 ≤ gpH) (hGpH_lt : gpH < 2 ^ 64)
    (hpEdgesLen : pEdges.length = pKeys.length + 1)
    (hlEdgesLen : lEdges.length = lKeys.length + 1)
    (hrEdgesLen : rEdges.length = rKeys.length + 1)
    (hCont : ∀ (bNext : B) (newGpLen : Nat),
      deallocOps.deallocStep bCur 728 bNext →
      newGpLen = pKeys.length - 1 →
      (deallocOps.pool bNext ∗
       BTreeRawNodeSlotsAt btreeLayout24x32 gpPtr
         (mtNewParent pVals leftEdgeIdx) (mtNewParent pKeys leftEdgeIdx) (pKeys.length - 1) ∗
       BTreeRawEdgesSlotsAt btreeLayout24x32 gpPtr (mtNewParentEdges pEdges leftEdgeIdx) ∗
       BTreeParentHdrsAt btreeLayout24x32 gpPtr (leftEdgeIdx + 1) (pEdges.drop (leftEdgeIdx + 2)) ∗
       BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr
         (mtNewLeft lVals (pVals.getD leftEdgeIdx []) rVals)
         (mtNewLeft lKeys (pKeys.getD leftEdgeIdx []) rKeys)
         (lKeys.length + 1 + rKeys.length) ∗
       BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr (mtNewLeftEdges lEdges rEdges) ∗
       BTreeParentHdrsAt btreeLayout24x32 leftPtr (lKeys.length + 1) rEdges ∗
       ptsToUninit (ab 0 + 0x30#64) 0x18 ∗
       ptsToUninit (ab 0 + 0x110#64) 32 ∗ F) ⊢
        if 4 < newGpLen then
          rlkWpBlk deallocOps targets atom cfg ab post 14 []
        else
          rlkWpBlk deallocOps targets atom cfg ab post 19
            [v64 (BitVec.ofNat 64 newGpLen), v64 gpPtr, v64 (ab 0 + 0x140#64),
             v64 (BitVec.ofNat 64 gpH)]) :
    (deallocOps.pool bCur ∗
     BTreeRawNodeSlotsAt btreeLayout24x32 gpPtr pVals pKeys pKeys.length ∗
     BTreeRawEdgesSlotsAt btreeLayout24x32 gpPtr pEdges ∗
     BTreeParentHdrsAt btreeLayout24x32 gpPtr (leftEdgeIdx + 2) (pEdges.drop (leftEdgeIdx + 2)) ∗
     BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr lVals lKeys lKeys.length ∗
     BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr lEdges ∗
     BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr rVals rKeys rKeys.length ∗
     BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr rEdges ∗
     BTreeParentHdrAt btreeLayout24x32 rightPtr gpPtr (some (leftEdgeIdx + 1)) ∗
     BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 rEdges ∗
     deallocOps.block rightPtr 728 ∗
     ptsToUninit (ab 0 + 0x30#64) 8 ∗
     ptsToU64 (ab 0 + 0x38#64) .full (BitVec.ofNat 64 rKeys.length) ∗
     ptsToU64 (ab 0 + 0x40#64) .full (BitVec.ofNat 64 gpH) ∗
     ptsToUninit (ab 0 + 0x110#64) 32 ∗ F) ⊢
      rlkWpBlk deallocOps targets atom cfg ab post 27
        [v64 (BitVec.ofNat 64 lKeys.length),
         v64 (BitVec.ofNat 64 leftEdgeIdx),
         v64 rightPtr,
         v64 (ab 0 + 0x140#64),
         v64 gpPtr,
         v64 leftPtr,
         v64 (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length)),
         v64 (BitVec.ofNat 64 (lKeys.length + 1))] := by
  -- Unpack raw node/edge slot predicates for gpPtr, leftPtr, rightPtr
  ipm enter as [hPool, hGpRaw, hGpEdges, hGpHdrs, hLeftRaw, hLeftEdges,
    hRightRaw, hRightEdges, hRightHdr, hRightChHdrs, hRightBlk,
    hSp30, hSp38, hSp40, hSp110, hF]
  ipm have [pure hGpP, hGpKeys, hGpKeysU, hGpVals, hGpValsU, hGpLen, hGpPad] consuming hGpRaw by
    btreeRawNodeSlotsAt_24x32_unpack gpPtr pVals pKeys pKeys.length
  ipm have [pure hGpEP, hGpEBytes, hGpEU] consuming hGpEdges by
    btreeRawEdgesSlotsAt_24x32_unpack gpPtr pEdges
  ipm have [pure hLeftP, hLeftKeys, hLeftKeysU, hLeftVals, hLeftValsU, hLeftLen, hLeftPad] consuming hLeftRaw by
    btreeRawNodeSlotsAt_24x32_unpack leftPtr lVals lKeys lKeys.length
  ipm have [pure hLeftEP, hLeftEBytes, hLeftEU] consuming hLeftEdges by
    btreeRawEdgesSlotsAt_24x32_unpack leftPtr lEdges
  ipm have [pure hRightP, hRightKeys, hRightKeysU, hRightVals, hRightValsU, hRightLen, hRightPad] consuming hRightRaw by
    btreeRawNodeSlotsAt_24x32_unpack rightPtr rVals rKeys rKeys.length
  ipm have [pure hRightEP, hRightEBytes, hRightEU] consuming hRightEdges by
    btreeRawEdgesSlotsAt_24x32_unpack rightPtr rEdges
  ipm exit
  rcases hGpP with ⟨hGpNe, hGpAl, hGp632, hGpCap, _, hGpKAll, hGpVLen, hGpVAll⟩
  rcases hGpEP with ⟨hGp728, hGpECap⟩
  rcases hLeftP with ⟨hLeftNe, hLeftAl, hLeft632, hLeftCap, _, hLeftKAll, hLeftVLen, hLeftVAll⟩
  rcases hLeftEP with ⟨hLeft728, hLeftECap⟩
  rcases hRightP with ⟨hRightNe, hRightAl, hRight632, hRightCap, _, hRightKAll, hRightVLen, hRightVAll⟩
  rcases hRightEP with ⟨hRight728, hRightECap⟩
  change lKeys.length + 1 + rKeys.length ≤ 11 at hMergedCap
  -- Split parent keys/vals at `leftEdgeIdx`, parent edges at `leftEdgeIdx + 1`
  have hGpKSplit := ptsTo_allLen_split_at (base := gpPtr + 0x168#64) (stride := 24)
    (xs := pKeys) (i := leftEdgeIdx) hGpKAll (by omega) (by omega)
  have hGpVSplit := ptsTo_allLen_split_at (base := gpPtr + 0#64) (stride := 32)
    (xs := pVals) (i := leftEdgeIdx) hGpVAll (by omega) (by omega)
  have hGpESplit := ptsTo_allLen_split_at (base := gpPtr + 0x278#64) (stride := 8)
    (xs := pEdges.map AsmCore.leBytes64) (i := leftEdgeIdx + 1) (allLen_map_leBytes64 pEdges)
    (by simp [hpEdgesLen]; omega) (by simp [hpEdgesLen]; omega)
  -- Split sep key (24B = 16 + 8) from `pKeys.drop leftEdgeIdx`, sep val (32B = 16 + 16) from `pVals.drop leftEdgeIdx`
  have hSepKLen : (pKeys.getD leftEdgeIdx []).length = 24 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hEdgeLt]; exact hGpKAll _ (List.getElem_mem hEdgeLt)
  have hSepVLen : (pVals.getD leftEdgeIdx []).length = 32 := by
    have hv : leftEdgeIdx < pVals.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv]; exact hGpVAll _ (List.getElem_mem hv)
  have hGpKDrop : (pKeys.drop leftEdgeIdx).flatten =
      pKeys.getD leftEdgeIdx [] ++ (pKeys.drop (leftEdgeIdx + 1)).flatten := by
    rw [List.drop_eq_getElem_cons hEdgeLt, List.flatten_cons, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hEdgeLt]; rfl
  have hGpVDrop : (pVals.drop leftEdgeIdx).flatten =
      pVals.getD leftEdgeIdx [] ++ (pVals.drop (leftEdgeIdx + 1)).flatten := by
    have hv : leftEdgeIdx < pVals.length := by omega
    rw [List.drop_eq_getElem_cons hv, List.flatten_cons, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hv]; rfl
  have hGpKDropLen : (pKeys.drop leftEdgeIdx).flatten.length = 24 * (pKeys.length - leftEdgeIdx) := by
    rw [allLen_flatten_length (allLen_drop hGpKAll leftEdgeIdx)]; simp
  have hGpVDropLen : (pVals.drop leftEdgeIdx).flatten.length = 32 * (pKeys.length - leftEdgeIdx) := by
    rw [allLen_flatten_length (allLen_drop hGpVAll leftEdgeIdx)]; simp [hGpVLen]
  -- Split [ab 0 + 0x110..0x130) (32B) into 16 + 8 + 8 for sepK and 16 + 16 for sepV
  have hSp110_24 : ptsToUninit (ab 0 + 0x110#64) 32 =
      (ptsToUninit (ab 0 + 0x110#64) 16 ∗ ptsToUninit (ab 0 + 0x120#64) 8 ∗
       ptsToUninit (ab 0 + 0x128#64) 8) := by
    have h1 := ptsToUninit_split (ab 0 + 0x110#64) 16 16 (by decide)
    have h2 := ptsToUninit_split (ab 0 + 0x120#64) 8 8 (by decide)
    have a1 : ab 0 + 0x110#64 + 16#64 = ab 0 + 0x120#64 := by rw [BitVec.add_assoc]; congr 1
    have a2 : ab 0 + 0x120#64 + 8#64 = ab 0 + 0x128#64 := by rw [BitVec.add_assoc]; congr 1
    rw [h1, a1, h2, a2]
  -- Split leftPtr uninit keys/vals/edges into sep + right + remaining uninit
  have hLeftKUSplit :
      ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length))
        (24 * (11 - lKeys.length)) =
      (ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length)) 16 ∗
       ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) + 16#64) 8 ∗
       ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + 1))) (24 * rKeys.length) ∗
       ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + 1 + rKeys.length)))
         (24 * (11 - (lKeys.length + 1 + rKeys.length)))) := by
    have hcap : 24 * (11 - lKeys.length) =
        24 + (24 * rKeys.length + 24 * (11 - (lKeys.length + 1 + rKeys.length))) := by omega
    rw [hcap]
    have h1 := ptsToUninit_split (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length))
      24 (24 * rKeys.length + 24 * (11 - (lKeys.length + 1 + rKeys.length))) (by omega)
    have h2 := ptsToUninit_split (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length)) 16 8 (by decide)
    have h3 := ptsToUninit_split (leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + 1)))
      (24 * rKeys.length) (24 * (11 - (lKeys.length + 1 + rKeys.length))) (by omega)
    have a1 : leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) + 24#64 =
        leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; omega
    have a2 : leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + 1)) +
        BitVec.ofNat 64 (24 * rKeys.length) =
        leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + 1 + rKeys.length)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; omega
    rw [h1, h2, a1, h3, a2]; sep_perm
  have hLeftVUSplit :
      ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length))
        (32 * (11 - lKeys.length)) =
      (ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length)) 16 ∗
       ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length) + 16#64) 16 ∗
       ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length + 1))) (32 * rKeys.length) ∗
       ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length + 1 + rKeys.length)))
         (32 * (11 - (lKeys.length + 1 + rKeys.length)))) := by
    have hcap : 32 * (11 - lKeys.length) =
        32 + (32 * rKeys.length + 32 * (11 - (lKeys.length + 1 + rKeys.length))) := by omega
    rw [hcap]
    have h1 := ptsToUninit_split (leftPtr + BitVec.ofNat 64 (32 * lKeys.length))
      32 (32 * rKeys.length + 32 * (11 - (lKeys.length + 1 + rKeys.length))) (by omega)
    have h2 := ptsToUninit_split (leftPtr + BitVec.ofNat 64 (32 * lKeys.length)) 16 16 (by decide)
    have h3 := ptsToUninit_split (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length + 1)))
      (32 * rKeys.length) (32 * (11 - (lKeys.length + 1 + rKeys.length))) (by omega)
    have a1 : leftPtr + BitVec.ofNat 64 (32 * lKeys.length) + 32#64 =
        leftPtr + BitVec.ofNat 64 (32 * (lKeys.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; omega
    have a2 : leftPtr + BitVec.ofNat 64 (32 * (lKeys.length + 1)) +
        BitVec.ofNat 64 (32 * rKeys.length) =
        leftPtr + BitVec.ofNat 64 (32 * (lKeys.length + 1 + rKeys.length)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; omega
    rw [h1, h2, a1, h3, a2]; sep_perm
  -- Split gpPtr keys drop into sepK (16 + 8) + tail for the initial load before memmove
  have hGpKDropSplit :
      ptsTo (gpPtr + BitVec.ofNat 64 (0x168 + 24 * leftEdgeIdx)) .full (pKeys.drop leftEdgeIdx).flatten =
      (ptsToU128 (gpPtr + BitVec.ofNat 64 (0x168 + 24 * leftEdgeIdx)) .full
          (AsmCore.word128OfBytesLE (pKeys.getD leftEdgeIdx []) 0) ∗
       ptsToU64 (gpPtr + BitVec.ofNat 64 (0x168 + 24 * leftEdgeIdx) + 16#64) .full
          (AsmCore.word64OfBytesLE (pKeys.getD leftEdgeIdx []) 16) ∗
       ptsTo (gpPtr + BitVec.ofNat 64 (0x168 + 24 * leftEdgeIdx) + 24#64) .full
          (pKeys.drop (leftEdgeIdx + 1)).flatten) := by
    rw [hGpKDrop, ptsTo_append (by rw [hSepKLen, allLen_flatten_length (allLen_drop hGpKAll _)]; simp; omega)]
    rw [hSepKLen, ptsTo_24_split_v128_u64 hSepKLen]
    sep_perm
  -- 6 small opaque bundles so sep_perm / ipm stay tiny (< 16 conjuncts) throughout B27
  let F_outer : SepProp :=
    deallocOps.pool bCur ∗
    BTreeParentHdrAt btreeLayout24x32 rightPtr gpPtr (some (leftEdgeIdx + 1)) ∗
    BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 rEdges ∗
    deallocOps.block rightPtr 728 ∗
    ptsTo (leftPtr + 0x278#64) .full (lEdges.map leBytes64).flatten ∗
    ptsToUninit (leftPtr + BitVec.ofNat 64 (0x278 + 8 * lEdges.length)) (8 * (12 - lEdges.length)) ∗
    ptsToU64 (ab 0 + 0x40#64) .full (BitVec.ofNat 64 gpH) ∗ F
  let F_pRest : SepProp :=
    ptsTo (gpPtr + 0x168#64) .full (pKeys.take leftEdgeIdx).flatten ∗
    ptsToUninit (gpPtr + BitVec.ofNat 64 (0x168 + 24 * pKeys.length)) (24 * (11 - pKeys.length)) ∗
    ptsTo (gpPtr + 0#64) .full (pVals.take leftEdgeIdx).flatten ∗
    ptsToUninit (gpPtr + BitVec.ofNat 64 (32 * pKeys.length)) (32 * (11 - pKeys.length)) ∗
    ptsToUninit (gpPtr + 0x274#64) 4
  let F_pERest : SepProp :=
    ptsTo (gpPtr + 0x278#64) .full ((pEdges.map leBytes64).take (leftEdgeIdx + 1)).flatten ∗
    ptsToUninit (gpPtr + BitVec.ofNat 64 (0x278 + 8 * pEdges.length)) (8 * (12 - pEdges.length))
  let F_lRest : SepProp :=
    ptsTo (leftPtr + 0x168#64) .full lKeys.flatten ∗
    ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + 1 + rKeys.length)))
      (24 * (11 - (lKeys.length + 1 + rKeys.length))) ∗
    ptsTo (leftPtr + 0#64) .full lVals.flatten ∗
    ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length + 1 + rKeys.length)))
      (32 * (11 - (lKeys.length + 1 + rKeys.length))) ∗
    ptsToUninit (leftPtr + 0x274#64) 4
  let F_rRest : SepProp :=
    ptsToUninit (rightPtr + BitVec.ofNat 64 (0x168 + 24 * rKeys.length)) (24 * (11 - rKeys.length)) ∗
    ptsToUninit (rightPtr + BitVec.ofNat 64 (32 * rKeys.length)) (32 * (11 - rKeys.length)) ∗
    ptsToU16 (rightPtr + 0x272#64) .full (BitVec.ofNat 16 rKeys.length) ∗
    ptsToUninit (rightPtr + 0x274#64) 4
  let F_rE : SepProp :=
    ptsTo (rightPtr + 0x278#64) .full (rEdges.map leBytes64).flatten ∗
    ptsToUninit (rightPtr + BitVec.ofNat 64 (0x278 + 8 * rEdges.length)) (8 * (12 - rEdges.length))
  let F_hold : SepProp :=
    BTreeParentHdrsAt btreeLayout24x32 gpPtr (leftEdgeIdx + 2) (pEdges.drop (leftEdgeIdx + 2)) ∗
    F_outer ∗ F_pRest ∗ F_pERest ∗ F_lRest ∗ F_rRest ∗ F_rE
  have hGpKAddr : gpPtr + 0x168#64 + BitVec.ofNat 64 (24 * leftEdgeIdx) =
      gpPtr + BitVec.ofNat 64 (0x168 + 24 * leftEdgeIdx) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; omega
  have hGpVAddr : gpPtr + 0#64 + BitVec.ofNat 64 (32 * leftEdgeIdx) =
      gpPtr + BitVec.ofNat 64 (32 * leftEdgeIdx) := by
    simp [BitVec.add_zero]
  have hGpEAddr : gpPtr + 0x278#64 + BitVec.ofNat 64 (8 * (leftEdgeIdx + 1)) =
      gpPtr + BitVec.ofNat 64 (0x278 + 8 * (leftEdgeIdx + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; omega
  have hSp110Eq : ab 0 + 0x140#64 - 0x30#64 = ab 0 + 0x110#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; congr 1
  have hSp120Eq : ab 0 + 0x140#64 + (0xffffffffffffffe0#64 : BitVec 64) = ab 0 + 0x120#64 := by
    rw [BitVec.add_assoc]; congr 1
  have hCountEq : BitVec.ofNat 64 pKeys.length + ~~~BitVec.ofNat 64 leftEdgeIdx =
      BitVec.ofNat 64 (pKeys.length - 1 - leftEdgeIdx) :=
    bv64_count_sub hEdgeLt hGpCap
  -- Group everything outside the active keys/vals/edges slots into F_hold
  have hRightV0 : rightPtr + 0#64 = rightPtr := BitVec.add_zero _
  refine Entails.trans (Entails.of_eq (by
    rw [hGpKSplit, hGpVSplit, hGpESplit, hSp110_24, hLeftKUSplit, hLeftVUSplit,
        hGpKAddr, hGpVAddr, hGpEAddr, hGpKDropSplit, hRightV0]
    dsimp only [F_hold, F_outer, F_pRest, F_pERest, F_lRest, F_rRest, F_rE]; sep_perm : _ =
    (ptsToU16 (gpPtr + 0x272#64) .full (BitVec.ofNat 16 pKeys.length) ∗
     ptsToU16 (leftPtr + 0x272#64) .full (BitVec.ofNat 16 lKeys.length) ∗
     ptsToU128 (gpPtr + BitVec.ofNat 64 (0x168 + 24 * leftEdgeIdx)) .full
       (word128OfBytesLE (pKeys.getD leftEdgeIdx []) 0) ∗
     ptsToU64 (gpPtr + BitVec.ofNat 64 (0x168 + 24 * leftEdgeIdx) + 16#64) .full
       (word64OfBytesLE (pKeys.getD leftEdgeIdx []) 16) ∗
     ptsTo (gpPtr + BitVec.ofNat 64 (0x168 + 24 * leftEdgeIdx) + 24#64) .full
       (pKeys.drop (leftEdgeIdx + 1)).flatten ∗
     ptsToUninit (ab 0 + 0x30#64) 8 ∗
     ptsToU64 (ab 0 + 0x38#64) .full (BitVec.ofNat 64 rKeys.length) ∗
     ptsToUninit (ab 0 + 0x110#64) 16 ∗
     ptsToUninit (ab 0 + 0x120#64) 8 ∗
     ptsToUninit (ab 0 + 0x128#64) 8 ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length)) 16 ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) + 16#64) 8 ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + 1))) (24 * rKeys.length) ∗
     ptsTo (rightPtr + 0x168#64) .full rKeys.flatten ∗
     ptsTo (gpPtr + BitVec.ofNat 64 (32 * leftEdgeIdx)) .full (pVals.drop leftEdgeIdx).flatten ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length)) 16 ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length) + 16#64) 16 ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length + 1))) (32 * rKeys.length) ∗
     ptsTo rightPtr .full rVals.flatten ∗
     ptsTo (gpPtr + BitVec.ofNat 64 (0x278 + 8 * (leftEdgeIdx + 1))) .full
       ((pEdges.map leBytes64).drop (leftEdgeIdx + 1)).flatten ∗
     F_hold ∗ □ emp))) ?_
  -- Step to Call 1 (memmove parent keys)
  rw [← hSp110Eq, ← hSp120Eq,
      ← bv64_key_sext_addr16 gpPtr (by omega : leftEdgeIdx ≤ 11),
      ← bv64_key_sext_addr gpPtr (by omega : leftEdgeIdx ≤ 11)]
  prog_steps_block
  rw [bv64_key_sext_addr gpPtr (by omega : leftEdgeIdx ≤ 11),
      bv64_key_sext_addr16 gpPtr (by omega : leftEdgeIdx ≤ 11),
      hSp110Eq, hSp120Eq]
  -- Call 1: memmove parent keys left by 24
  have hGpKLen24 : (((BitVec.zeroExtend 64 (BitVec.ofNat 16 pKeys.length) + ~~~BitVec.ofNat 64 leftEdgeIdx) +
      ((BitVec.zeroExtend 64 (BitVec.ofNat 16 pKeys.length) + ~~~BitVec.ofNat 64 leftEdgeIdx) <<< 1)) <<< 3) =
      BitVec.ofNat 64 (24 * (pKeys.length - 1 - leftEdgeIdx)) := by
    rw [bv64_zext16 (by omega), hCountEq, bv64_mul24 (by omega : pKeys.length - 1 - leftEdgeIdx ≤ 11)]
  have hGpKBaseToNat : (gpPtr + BitVec.ofNat 64 (0x168 + 24 * leftEdgeIdx)).toNat =
      gpPtr.toNat + 0x168 + 24 * leftEdgeIdx := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega
  refine Entails.trans (Entails.of_eq (by
    rw [hGpKDropSplit]
    sep_perm : _ =
    (ptsTo (gpPtr + BitVec.ofNat 64 (0x168 + 24 * leftEdgeIdx)) .full (pKeys.drop leftEdgeIdx).flatten ∗
     ptsTo (ab 0 + 0x120#64) .full (leBytes64 (word64OfBytesLE (pKeys.getD leftEdgeIdx []) 16)) ∗
     ptsTo (ab 0 + 0x110#64) .full (leBytes128 (word128OfBytesLE (pKeys.getD leftEdgeIdx []) 0)) ∗
     ptsTo (ab 0 + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length))) ∗
     ptsTo (leftPtr + 0x272#64) .full
       (leBytes16 (BitVec.truncate 16 (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length)))) ∗
     ptsToU16 (gpPtr + 0x272#64) .full (BitVec.ofNat 16 pKeys.length) ∗
     ptsToU64 (ab 0 + 0x38#64) .full (BitVec.ofNat 64 rKeys.length) ∗
     ptsToUninit (ab 0 + 0x128#64) 8 ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length)) 16 ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) + 16#64) 8 ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + 1))) (24 * rKeys.length) ∗
     ptsTo (rightPtr + 0x168#64) .full rKeys.flatten ∗
     ptsTo (gpPtr + BitVec.ofNat 64 (32 * leftEdgeIdx)) .full (pVals.drop leftEdgeIdx).flatten ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length)) 16 ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length) + 16#64) 16 ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length + 1))) (32 * rKeys.length) ∗
     ptsTo rightPtr .full rVals.flatten ∗
     ptsTo (gpPtr + BitVec.ofNat 64 (0x278 + 8 * (leftEdgeIdx + 1))) .full
       ((pEdges.map leBytes64).drop (leftEdgeIdx + 1)).flatten ∗
     F_hold ∗ □ emp))) ?_
  apply rlk_call_memmove
    (base := gpPtr + BitVec.ofNat 64 (0x168 + 24 * leftEdgeIdx))
    (bufBs := (pKeys.drop leftEdgeIdx).flatten) (dstOff := 0) (srcOff := 24)
  · rfl
  · rw [BitVec.add_zero]
  · exact bv64_key_sext_addr24 gpPtr (by omega : leftEdgeIdx ≤ 11)
  · rw [hGpKLen24, hGpKDropLen]; simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega
  · rw [hGpKLen24, hGpKDropLen]; simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega
  · rw [hGpKLen24, BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  · rw [hGpKDropLen, hGpKBaseToNat]; omega
  · exact Entails.rfl
  have ⟨staleK, hStaleKLen, hMmKRes⟩ :=
    memmove_shiftLeft_eq (hd := pKeys.getD leftEdgeIdx [])
      (tl := (pKeys.drop (leftEdgeIdx + 1)).flatten) hSepKLen
  have hMmKSimp :
      AtomSep.Pure.writeSlice (pKeys.drop leftEdgeIdx).flatten 0
        (AtomSep.Pure.readSlice (pKeys.drop leftEdgeIdx).flatten 24
          (((BitVec.zeroExtend 64 (BitVec.ofNat 16 pKeys.length) + ~~~BitVec.ofNat 64 leftEdgeIdx) +
            ((BitVec.zeroExtend 64 (BitVec.ofNat 16 pKeys.length) + ~~~BitVec.ofNat 64 leftEdgeIdx) <<< 1)) <<< 3).toNat) =
      (pKeys.drop (leftEdgeIdx + 1)).flatten ++ staleK := by
    rw [hGpKLen24, hGpKDrop]
    have htl : (pKeys.drop (leftEdgeIdx + 1)).flatten.length = 24 * (pKeys.length - 1 - leftEdgeIdx) := by
      rw [allLen_flatten_length (allLen_drop hGpKAll (leftEdgeIdx + 1))]; simp; omega
    have hto : (BitVec.ofNat 64 (24 * (pKeys.length - 1 - leftEdgeIdx))).toNat =
        (pKeys.drop (leftEdgeIdx + 1)).flatten.length := by
      rw [htl]; simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega
    rw [hto]; exact hMmKRes
  rw [hMmKSimp]
  -- Step to Call 2 (memcpy right keys -> left)
  have hSp110' : ptsTo (ab 0 + 0x110#64) .full (leBytes128 (word128OfBytesLE (pKeys.getD leftEdgeIdx []) 0)) =
      ptsToU128 (ab 0 + 0x140#64 - 0x30#64) .full (word128OfBytesLE (pKeys.getD leftEdgeIdx []) 0) := by
    rw [hSp110Eq]; rfl
  have hSp120' : ptsTo (ab 0 + 0x120#64) .full (leBytes64 (word64OfBytesLE (pKeys.getD leftEdgeIdx []) 16)) =
      ptsToU64 (ab 0 + 0x140#64 + 0xffffffffffffffe0#64) .full (word64OfBytesLE (pKeys.getD leftEdgeIdx []) 16) := by
    rw [hSp120Eq]; rfl
  rw [hSp110', hSp120', ← bv64_key_zext_addr leftPtr (by omega : lKeys.length ≤ 11)]
  prog_steps_block
  rw [bv64_key_zext_addr leftPtr (by omega : lKeys.length ≤ 11)]
  -- Call 2: memcpy right keys -> left
  have hRKL24 : ((BitVec.ofNat 64 rKeys.length + (BitVec.ofNat 64 rKeys.length <<< 1)) <<< 3) =
      BitVec.ofNat 64 (24 * rKeys.length) := bv64_mul24 (by omega : rKeys.length ≤ 11)
  have hRKL : rKeys.flatten.length = 24 * rKeys.length := allLen_flatten_length hRightKAll
  have hLeftK1ToNat : (leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + 1))).toNat =
      leftPtr.toNat + 0x168 + 24 * (lKeys.length + 1) := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega
  have hRightKToNat : (rightPtr + 0x168#64).toNat = rightPtr.toNat + 0x168 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega
  have hRKL24ToNat : (BitVec.ofNat 64 (24 * rKeys.length)).toNat = 24 * rKeys.length := by
    simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega
  refine Entails.trans (Entails.of_eq (by
    sep_perm : _ =
    (ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + 1))) (24 * rKeys.length) ∗
     ptsTo (rightPtr + 0x168#64) .full rKeys.flatten ∗
     ptsToU128 (ab 0 + 0x140#64 - 0x30#64) .full (word128OfBytesLE (pKeys.getD leftEdgeIdx []) 0) ∗
     ptsToU64 (ab 0 + 0x140#64 + 0xffffffffffffffe0#64) .full (word64OfBytesLE (pKeys.getD leftEdgeIdx []) 16) ∗
     ptsToUninit (ab 0 + 0x128#64) 8 ∗
     ptsTo (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length)) .full
       (leBytes128 (word128OfBytesLE (pKeys.getD leftEdgeIdx []) 0)) ∗
     ptsTo (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) + 16#64) .full
       (leBytes64 (word64OfBytesLE (pKeys.getD leftEdgeIdx []) 16)) ∗
     ptsTo (gpPtr + BitVec.ofNat 64 (0x168 + 24 * leftEdgeIdx)) .full
       ((pKeys.drop (leftEdgeIdx + 1)).flatten ++ staleK) ∗
     ptsTo (ab 0 + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length))) ∗
     ptsTo (leftPtr + 0x272#64) .full
       (leBytes16 (BitVec.truncate 16 (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length)))) ∗
     ptsToU16 (gpPtr + 0x272#64) .full (BitVec.ofNat 16 pKeys.length) ∗
     ptsToU64 (ab 0 + 0x38#64) .full (BitVec.ofNat 64 rKeys.length) ∗
     ptsTo (gpPtr + BitVec.ofNat 64 (32 * leftEdgeIdx)) .full (pVals.drop leftEdgeIdx).flatten ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length)) 16 ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length) + 16#64) 16 ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length + 1))) (32 * rKeys.length) ∗
     ptsTo rightPtr .full rVals.flatten ∗
     ptsTo (gpPtr + BitVec.ofNat 64 (0x278 + 8 * (leftEdgeIdx + 1))) .full
       ((pEdges.map leBytes64).drop (leftEdgeIdx + 1)).flatten ∗
     F_hold ∗ □ emp))) ?_
  apply rlk_call_memcpy (srcBs := rKeys.flatten)
  · rfl
  · rw [hRKL24, hRKL, hRKL24ToNat]
  · rw [bv64_key_madd_addr leftPtr (by omega : lKeys.length + 1 ≤ 11), hRKL24, hLeftK1ToNat, hRKL24ToNat]; omega
  · rw [hRKL24, hRightKToNat, hRKL24ToNat]; omega
  · rw [bv64_key_madd_addr leftPtr (by omega : lKeys.length + 1 ≤ 11), hRKL24, hRKL24ToNat]
    exact Entails.rfl
  rw [bv64_key_madd_addr leftPtr (by omega : lKeys.length + 1 ≤ 11)]
  -- Reclaim [ab 0 + 0x110..0x130) (sepK scratch 16+8+8) into 16+16 uninit for sepV scratch,
  -- and split gpPtr vals drop into sepV (16+16) + tail
  have hSp110Reclaim :
      (ptsToU128 (ab 0 + 0x140#64 - 0x30#64) .full (word128OfBytesLE (pKeys.getD leftEdgeIdx []) 0) ∗
       ptsToU64 (ab 0 + 0x140#64 + 0xffffffffffffffe0#64) .full (word64OfBytesLE (pKeys.getD leftEdgeIdx []) 16) ∗
       ptsToUninit (ab 0 + 0x128#64) 8) ⊢
      |==> (ptsToUninit (ab 0 + 0x110#64) 16 ∗ ptsToUninit (ab 0 + 0x120#64) 16) := by
    rw [hSp110Eq, hSp120Eq]
    have h1 := ptsToU128_to_uninit (ab 0 + 0x110#64) (word128OfBytesLE (pKeys.getD leftEdgeIdx []) 0)
    have h2 := ptsToU64_to_uninit (ab 0 + 0x120#64) (word64OfBytesLE (pKeys.getD leftEdgeIdx []) 16)
    have h16 : ptsToUninit (ab 0 + 0x120#64) 16 =
        (ptsToUninit (ab 0 + 0x120#64) 8 ∗ ptsToUninit (ab 0 + 0x128#64) 8) := by
      have hs := ptsToUninit_split (ab 0 + 0x120#64) 8 8 (by decide)
      have ha : ab 0 + 0x120#64 + 8#64 = ab 0 + 0x128#64 := by rw [BitVec.add_assoc]; congr 1
      rw [ha] at hs; exact hs
    rw [h16]
    ipm enter as [ha, hb, hc]
    ipm update ha' consuming ha by h1
    ipm update hb' consuming hb by h2
    ipm update intro
    ipm frame!
  have hGpVDropSplit :
      ptsTo (gpPtr + BitVec.ofNat 64 (32 * leftEdgeIdx)) .full (pVals.drop leftEdgeIdx).flatten =
      (ptsToU128 (gpPtr + BitVec.ofNat 64 (32 * leftEdgeIdx)) .full
          (word128OfBytesLE (pVals.getD leftEdgeIdx []) 0) ∗
       ptsToU128 (gpPtr + BitVec.ofNat 64 (32 * leftEdgeIdx) + 16#64) .full
          (word128OfBytesLE (pVals.getD leftEdgeIdx []) 16) ∗
       ptsTo (gpPtr + BitVec.ofNat 64 (32 * leftEdgeIdx) + 32#64) .full
          (pVals.drop (leftEdgeIdx + 1)).flatten) := by
    rw [hGpVDrop, ptsTo_append (by rw [hSepVLen, allLen_flatten_length (allLen_drop hGpVAll _)]; simp [hGpVLen]; omega)]
    rw [hSepVLen, ptsTo_32_split_2v128 hSepVLen]
    sep_perm
  -- Step pure ops up to load so ElimBupd fires immediately, then reclaim [ab 0 + 0x110..0x130)
  have hSp110_16' : ab 0 + 0x110#64 + 16#64 = ab 0 + 0x120#64 := by
    rw [BitVec.add_assoc]; congr 1
  conv => arg 1; rw [hGpVDropSplit, ← bv64_mul32 (by omega : leftEdgeIdx ≤ 11)]
  prog_steps 1
  let F_c3 : SepProp :=
    ptsTo (leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + 1))) .full rKeys.flatten ∗
    ptsTo (rightPtr + 0x168#64) .full rKeys.flatten ∗
    ptsTo (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length)) .full
      (leBytes128 (word128OfBytesLE (pKeys.getD leftEdgeIdx []) 0)) ∗
    ptsTo (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) + 16#64) .full
      (leBytes64 (word64OfBytesLE (pKeys.getD leftEdgeIdx []) 16)) ∗
    ptsTo (gpPtr + BitVec.ofNat 64 (0x168 + 24 * leftEdgeIdx)) .full
      ((pKeys.drop (leftEdgeIdx + 1)).flatten ++ staleK) ∗
    ptsTo (ab 0 + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length))) ∗
    ptsTo (leftPtr + 0x272#64) .full
      (leBytes16 (BitVec.truncate 16 (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length)))) ∗
    ptsToU16 (gpPtr + 0x272#64) .full (BitVec.ofNat 16 pKeys.length) ∗
    ptsToU64 (ab 0 + 0x38#64) .full (BitVec.ofNat 64 rKeys.length) ∗
    ptsTo (gpPtr + (BitVec.ofNat 64 leftEdgeIdx <<< 5) + 32#64) .full
      (pVals.drop (leftEdgeIdx + 1)).flatten ∗
    ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length)) 16 ∗
    ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length) + 16#64) 16 ∗
    ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length + 1))) (32 * rKeys.length) ∗
    ptsTo rightPtr .full rVals.flatten ∗
    ptsTo (gpPtr + BitVec.ofNat 64 (0x278 + 8 * (leftEdgeIdx + 1))) .full
      ((pEdges.map leBytes64).drop (leftEdgeIdx + 1)).flatten ∗
    F_hold ∗ □ emp
  refine Entails.trans (Entails.of_eq (by
    dsimp only [F_c3]; sep_perm : _ =
    ((ptsToU128 (ab 0 + 0x140#64 - 0x30#64) .full (word128OfBytesLE (pKeys.getD leftEdgeIdx []) 0) ∗
      ptsToU64 (ab 0 + 0x140#64 + 0xffffffffffffffe0#64) .full (word64OfBytesLE (pKeys.getD leftEdgeIdx []) 16) ∗
      ptsToUninit (ab 0 + 0x128#64) 8) ∗
     (ptsToU128 (gpPtr + (BitVec.ofNat 64 leftEdgeIdx <<< 5)) .full
        (word128OfBytesLE (pVals.getD leftEdgeIdx []) 0) ∗
      ptsToU128 (gpPtr + (BitVec.ofNat 64 leftEdgeIdx <<< 5) + 16#64) .full
        (word128OfBytesLE (pVals.getD leftEdgeIdx []) 16) ∗
      F_c3)))) ?_
  refine rlk_wpOps_load_bupd_head hSp110Reclaim ?_
  -- Step loads & stores to Call 3 (memmove parent vals left by 32)
  conv => arg 1; rw [sepConj_assoc]
  prog_steps_block
  -- Call 3: memmove parent vals left by 32
  have hGpVLen32 : (BitVec.zeroExtend 64 (BitVec.ofNat 16 pKeys.length) + ~~~BitVec.ofNat 64 leftEdgeIdx) <<< 5 =
      BitVec.ofNat 64 (32 * (pKeys.length - 1 - leftEdgeIdx)) := by
    rw [bv64_zext16 (by omega), hCountEq, bv64_mul32 (by omega : pKeys.length - 1 - leftEdgeIdx ≤ 11)]
  have hGpVBaseToNat : (gpPtr + BitVec.ofNat 64 (32 * leftEdgeIdx)).toNat =
      gpPtr.toNat + 32 * leftEdgeIdx := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega
  refine Entails.trans (Entails.of_eq (by
    dsimp only [F_c3]
    rw [bv64_mul32 (by omega : leftEdgeIdx ≤ 11), hGpVDropSplit]
    sep_perm : _ =
    (ptsTo (gpPtr + BitVec.ofNat 64 (32 * leftEdgeIdx)) .full (pVals.drop leftEdgeIdx).flatten ∗
     ptsTo (ab 0 + 0x120#64) .full (leBytes128 (word128OfBytesLE (pVals.getD leftEdgeIdx []) 16)) ∗
     ptsTo (ab 0 + 0x110#64) .full (leBytes128 (word128OfBytesLE (pVals.getD leftEdgeIdx []) 0)) ∗
     ptsTo (leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + 1))) .full rKeys.flatten ∗
     ptsTo (rightPtr + 0x168#64) .full rKeys.flatten ∗
     ptsTo (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length)) .full
       (leBytes128 (word128OfBytesLE (pKeys.getD leftEdgeIdx []) 0)) ∗
     ptsTo (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) + 16#64) .full
       (leBytes64 (word64OfBytesLE (pKeys.getD leftEdgeIdx []) 16)) ∗
     ptsTo (gpPtr + BitVec.ofNat 64 (0x168 + 24 * leftEdgeIdx)) .full
       ((pKeys.drop (leftEdgeIdx + 1)).flatten ++ staleK) ∗
     ptsTo (ab 0 + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length))) ∗
     ptsTo (leftPtr + 0x272#64) .full
       (leBytes16 (BitVec.truncate 16 (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length)))) ∗
     ptsToU16 (gpPtr + 0x272#64) .full (BitVec.ofNat 16 pKeys.length) ∗
     ptsToU64 (ab 0 + 0x38#64) .full (BitVec.ofNat 64 rKeys.length) ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length)) 16 ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length) + 16#64) 16 ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length + 1))) (32 * rKeys.length) ∗
     ptsTo rightPtr .full rVals.flatten ∗
     ptsTo (gpPtr + BitVec.ofNat 64 (0x278 + 8 * (leftEdgeIdx + 1))) .full
       ((pEdges.map leBytes64).drop (leftEdgeIdx + 1)).flatten ∗
     F_hold ∗ □ emp))) ?_
  apply rlk_call_memmove
    (base := gpPtr + BitVec.ofNat 64 (32 * leftEdgeIdx))
    (bufBs := (pVals.drop leftEdgeIdx).flatten) (dstOff := 0) (srcOff := 32)
  · rfl
  · rw [bv64_mul32 (by omega : leftEdgeIdx ≤ 11), BitVec.add_zero]
  · rw [bv64_mul32 (by omega : leftEdgeIdx ≤ 11)]
  · rw [hGpVLen32, hGpVDropLen]; simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega
  · rw [hGpVLen32, hGpVDropLen]; simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega
  · rw [hGpVLen32, BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  · rw [hGpVDropLen, hGpVBaseToNat]; omega
  · exact Entails.rfl
  have ⟨staleV, hStaleVLen, hMmVRes⟩ :=
    memmove_shiftLeft_eq (hd := pVals.getD leftEdgeIdx [])
      (tl := (pVals.drop (leftEdgeIdx + 1)).flatten) hSepVLen
  have hMmVSimp :
      AtomSep.Pure.writeSlice (pVals.drop leftEdgeIdx).flatten 0
        (AtomSep.Pure.readSlice (pVals.drop leftEdgeIdx).flatten 32
          ((BitVec.zeroExtend 64 (BitVec.ofNat 16 pKeys.length) + ~~~BitVec.ofNat 64 leftEdgeIdx) <<< 5).toNat) =
      (pVals.drop (leftEdgeIdx + 1)).flatten ++ staleV := by
    rw [hGpVLen32, hGpVDrop]
    have htl : (pVals.drop (leftEdgeIdx + 1)).flatten.length = 32 * (pKeys.length - 1 - leftEdgeIdx) := by
      rw [allLen_flatten_length (allLen_drop hGpVAll (leftEdgeIdx + 1))]; simp [hGpVLen]; omega
    have hto : (BitVec.ofNat 64 (32 * (pKeys.length - 1 - leftEdgeIdx))).toNat =
        (pVals.drop (leftEdgeIdx + 1)).flatten.length := by
      rw [htl]; simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega
    rw [hto]; exact hMmVRes
  conv => arg 1; rw [hMmVSimp]
  -- Step to Call 4 (memcpy right vals -> left)
  have hSp110v0 : ptsTo (ab 0 + 0x110#64) .full (leBytes128 (word128OfBytesLE (pVals.getD leftEdgeIdx []) 0)) =
      ptsToU128 (ab 0 + 0x110#64) .full (word128OfBytesLE (pVals.getD leftEdgeIdx []) 0) := rfl
  have hSp110v1 : ptsTo (ab 0 + 0x120#64) .full (leBytes128 (word128OfBytesLE (pVals.getD leftEdgeIdx []) 16)) =
      ptsToU128 (ab 0 + 0x120#64) .full (word128OfBytesLE (pVals.getD leftEdgeIdx []) 16) := rfl
  conv => arg 1; rw [hSp110v0, hSp110v1, ← bv64_mul32 (by omega : lKeys.length ≤ 11)]
  prog_steps_block
  -- Call 4: memcpy right vals -> left
  have hRVL32 : BitVec.ofNat 64 rKeys.length <<< 5 = BitVec.ofNat 64 (32 * rKeys.length) :=
    bv64_mul32 (by omega : rKeys.length ≤ 11)
  have hRVL : rVals.flatten.length = 32 * rKeys.length := by
    rw [allLen_flatten_length hRightVAll, hRightVLen]
  have hLeftV1ToNat : (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length + 1))).toNat =
      leftPtr.toNat + 32 * (lKeys.length + 1) := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega
  have hRVL32ToNat : (BitVec.ofNat 64 (32 * rKeys.length)).toNat = 32 * rKeys.length := by
    simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega
  refine Entails.trans (Entails.of_eq (by
    rw [bv64_mul32 (by omega : lKeys.length ≤ 11)]
    sep_perm : _ =
    (ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length + 1))) (32 * rKeys.length) ∗
     ptsTo rightPtr .full rVals.flatten ∗
     ptsTo (leftPtr + BitVec.ofNat 64 (32 * lKeys.length)) .full
       (leBytes128 (word128OfBytesLE (pVals.getD leftEdgeIdx []) 0)) ∗
     ptsTo (leftPtr + BitVec.ofNat 64 (32 * lKeys.length) + 16#64) .full
       (leBytes128 (word128OfBytesLE (pVals.getD leftEdgeIdx []) 16)) ∗
     ptsTo (gpPtr + BitVec.ofNat 64 (32 * leftEdgeIdx)) .full
       ((pVals.drop (leftEdgeIdx + 1)).flatten ++ staleV) ∗
     ptsToU128 (ab 0 + 0x120#64) .full (word128OfBytesLE (pVals.getD leftEdgeIdx []) 16) ∗
     ptsToU128 (ab 0 + 0x110#64) .full (word128OfBytesLE (pVals.getD leftEdgeIdx []) 0) ∗
     ptsTo (leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + 1))) .full rKeys.flatten ∗
     ptsTo (rightPtr + 0x168#64) .full rKeys.flatten ∗
     ptsTo (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length)) .full
       (leBytes128 (word128OfBytesLE (pKeys.getD leftEdgeIdx []) 0)) ∗
     ptsTo (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) + 16#64) .full
       (leBytes64 (word64OfBytesLE (pKeys.getD leftEdgeIdx []) 16)) ∗
     ptsTo (gpPtr + BitVec.ofNat 64 (0x168 + 24 * leftEdgeIdx)) .full
       ((pKeys.drop (leftEdgeIdx + 1)).flatten ++ staleK) ∗
     ptsTo (ab 0 + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length))) ∗
     ptsTo (leftPtr + 0x272#64) .full
       (leBytes16 (BitVec.truncate 16 (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length)))) ∗
     ptsToU16 (gpPtr + 0x272#64) .full (BitVec.ofNat 16 pKeys.length) ∗
     ptsToU64 (ab 0 + 0x38#64) .full (BitVec.ofNat 64 rKeys.length) ∗
     ptsTo (gpPtr + BitVec.ofNat 64 (0x278 + 8 * (leftEdgeIdx + 1))) .full
       ((pEdges.map leBytes64).drop (leftEdgeIdx + 1)).flatten ∗
     F_hold ∗ □ emp))) ?_
  apply rlk_call_memcpy (srcBs := rVals.flatten)
  · rfl
  · rw [hRVL32, hRVL, hRVL32ToNat]
  · rw [bv64_mul32 (by omega : lKeys.length + 1 ≤ 11), hRVL32, hLeftV1ToNat, hRVL32ToNat]; omega
  · rw [hRVL32, hRVL32ToNat]; omega
  · rw [bv64_mul32 (by omega : lKeys.length + 1 ≤ 11), hRVL32, hRVL32ToNat]
    exact Entails.rfl
  conv => arg 1; rw [bv64_mul32 (by omega : lKeys.length + 1 ≤ 11)]
  -- Step to Call 5 (memmove parent edges left by 8)
  prog_steps_block
  have hEdgeIdxP1 : BitVec.ofNat 64 leftEdgeIdx + 1#64 = BitVec.ofNat 64 (leftEdgeIdx + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have hGpEAddr0 : gpPtr + ((BitVec.ofNat 64 leftEdgeIdx + 1#64) <<< 3) + 0x278#64 =
      gpPtr + BitVec.ofNat 64 (0x278 + 8 * (leftEdgeIdx + 1)) := by
    rw [hEdgeIdxP1, bv64_mul8 (by omega : leftEdgeIdx + 1 ≤ 12), BitVec.add_assoc]
    apply congrArg (gpPtr + ·)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; omega
  have hGpEAddr8 : gpPtr + ((BitVec.ofNat 64 leftEdgeIdx + 1#64) <<< 3) + 0x280#64 =
      gpPtr + BitVec.ofNat 64 (0x278 + 8 * (leftEdgeIdx + 1)) + 8#64 := by
    rw [← hGpEAddr0, BitVec.add_assoc (gpPtr + ((BitVec.ofNat 64 leftEdgeIdx + 1#64) <<< 3))]
    rfl
  have hGpELen8 : (BitVec.zeroExtend 64 (BitVec.ofNat 16 pKeys.length) + ~~~BitVec.ofNat 64 leftEdgeIdx) <<< 3 =
      BitVec.ofNat 64 (8 * (pKeys.length - 1 - leftEdgeIdx)) := by
    rw [bv64_zext16 (by omega), hCountEq, bv64_mul8 (by omega : pKeys.length - 1 - leftEdgeIdx ≤ 12)]
  have hGpEDropLen : ((pEdges.map leBytes64).drop (leftEdgeIdx + 1)).flatten.length =
      8 * (pKeys.length - leftEdgeIdx) := by
    rw [allLen_flatten_length (allLen_drop (allLen_map_leBytes64 pEdges) (leftEdgeIdx + 1))]
    simp [hpEdgesLen]
  have hGpEBaseToNat : (gpPtr + BitVec.ofNat 64 (0x278 + 8 * (leftEdgeIdx + 1))).toNat =
      gpPtr.toNat + 0x278 + 8 * (leftEdgeIdx + 1) := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega
  refine Entails.trans (Entails.of_eq (by
    sep_perm : _ =
    (ptsTo (gpPtr + BitVec.ofNat 64 (0x278 + 8 * (leftEdgeIdx + 1))) .full
       ((pEdges.map leBytes64).drop (leftEdgeIdx + 1)).flatten ∗
     ptsTo (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length + 1))) .full rVals.flatten ∗
     ptsTo rightPtr .full rVals.flatten ∗
     ptsTo (leftPtr + BitVec.ofNat 64 (32 * lKeys.length)) .full
       (leBytes128 (word128OfBytesLE (pVals.getD leftEdgeIdx []) 0)) ∗
     ptsTo (leftPtr + BitVec.ofNat 64 (32 * lKeys.length) + 16#64) .full
       (leBytes128 (word128OfBytesLE (pVals.getD leftEdgeIdx []) 16)) ∗
     ptsTo (gpPtr + BitVec.ofNat 64 (32 * leftEdgeIdx)) .full
       ((pVals.drop (leftEdgeIdx + 1)).flatten ++ staleV) ∗
     ptsToU128 (ab 0 + 0x120#64) .full (word128OfBytesLE (pVals.getD leftEdgeIdx []) 16) ∗
     ptsToU128 (ab 0 + 0x110#64) .full (word128OfBytesLE (pVals.getD leftEdgeIdx []) 0) ∗
     ptsTo (leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + 1))) .full rKeys.flatten ∗
     ptsTo (rightPtr + 0x168#64) .full rKeys.flatten ∗
     ptsTo (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length)) .full
       (leBytes128 (word128OfBytesLE (pKeys.getD leftEdgeIdx []) 0)) ∗
     ptsTo (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) + 16#64) .full
       (leBytes64 (word64OfBytesLE (pKeys.getD leftEdgeIdx []) 16)) ∗
     ptsTo (gpPtr + BitVec.ofNat 64 (0x168 + 24 * leftEdgeIdx)) .full
       ((pKeys.drop (leftEdgeIdx + 1)).flatten ++ staleK) ∗
     ptsTo (ab 0 + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length))) ∗
     ptsTo (leftPtr + 0x272#64) .full
       (leBytes16 (BitVec.truncate 16 (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length)))) ∗
     ptsToU16 (gpPtr + 0x272#64) .full (BitVec.ofNat 16 pKeys.length) ∗
     ptsToU64 (ab 0 + 0x38#64) .full (BitVec.ofNat 64 rKeys.length) ∗
     F_hold ∗ □ emp))) ?_
  apply rlk_call_memmove
    (base := gpPtr + BitVec.ofNat 64 (0x278 + 8 * (leftEdgeIdx + 1)))
    (bufBs := ((pEdges.map leBytes64).drop (leftEdgeIdx + 1)).flatten) (dstOff := 0) (srcOff := 8)
  · rfl
  · rw [hGpEAddr0, BitVec.add_zero]
  · exact hGpEAddr8
  · rw [hGpELen8, hGpEDropLen]; simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega
  · rw [hGpELen8, hGpEDropLen]; simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega
  · rw [hGpELen8, BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  · rw [hGpEDropLen, hGpEBaseToNat]; omega
  · exact Entails.rfl
  have hEdgeLtP : leftEdgeIdx + 1 < (pEdges.map leBytes64).length := by simp [hpEdgesLen]; omega
  have hSepELen : ((pEdges.map leBytes64).getD (leftEdgeIdx + 1) []).length = 8 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hEdgeLtP]
    exact allLen_map_leBytes64 pEdges _ (List.getElem_mem hEdgeLtP)
  have hGpEDrop : ((pEdges.map leBytes64).drop (leftEdgeIdx + 1)).flatten =
      (pEdges.map leBytes64).getD (leftEdgeIdx + 1) [] ++
        ((pEdges.map leBytes64).drop (leftEdgeIdx + 2)).flatten := by
    rw [List.drop_eq_getElem_cons hEdgeLtP, List.flatten_cons, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hEdgeLtP]; rfl
  have ⟨staleE, hStaleELen, hMmERes⟩ :=
    memmove_shiftLeft_eq (hd := (pEdges.map leBytes64).getD (leftEdgeIdx + 1) [])
      (tl := ((pEdges.map leBytes64).drop (leftEdgeIdx + 2)).flatten) hSepELen
  have hMmESimp :
      AtomSep.Pure.writeSlice ((pEdges.map leBytes64).drop (leftEdgeIdx + 1)).flatten 0
        (AtomSep.Pure.readSlice ((pEdges.map leBytes64).drop (leftEdgeIdx + 1)).flatten 8
          ((BitVec.zeroExtend 64 (BitVec.ofNat 16 pKeys.length) + ~~~BitVec.ofNat 64 leftEdgeIdx) <<< 3).toNat) =
      ((pEdges.map leBytes64).drop (leftEdgeIdx + 2)).flatten ++ staleE := by
    rw [hGpELen8, hGpEDrop]
    have htl : ((pEdges.map leBytes64).drop (leftEdgeIdx + 2)).flatten.length =
        8 * (pKeys.length - 1 - leftEdgeIdx) := by
      rw [allLen_flatten_length (allLen_drop (allLen_map_leBytes64 pEdges) (leftEdgeIdx + 2))]
      simp [hpEdgesLen]; omega
    have hto : (BitVec.ofNat 64 (8 * (pKeys.length - 1 - leftEdgeIdx))).toNat =
        ((pEdges.map leBytes64).drop (leftEdgeIdx + 2)).flatten.length := by
      rw [htl]; simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega
    rw [hto]; exact hMmERes
  conv => arg 1; rw [hMmESimp]
  -- Step to end of B27 (branch to B28 or B29)
  prog_steps_block
  -- Small focused repack lemmas (each on 3..10 atoms, instant)
  have hPackGpE :
      (ptsTo (gpPtr + BitVec.ofNat 64 (0x278 + 8 * (leftEdgeIdx + 1))) .full
         (((pEdges.map leBytes64).drop (leftEdgeIdx + 2)).flatten ++ staleE) ∗ F_pERest) ⊢
      |==> BTreeRawEdgesSlotsAt btreeLayout24x32 gpPtr (mtNewParentEdges pEdges leftEdgeIdx) := by
    have h1 : ((pEdges.take (leftEdgeIdx + 1)).map leBytes64).flatten =
        ((pEdges.map leBytes64).take (leftEdgeIdx + 1)).flatten := by rw [List.map_take]
    have h2 : ((pEdges.drop (leftEdgeIdx + 2)).map leBytes64).flatten =
        ((pEdges.map leBytes64).drop (leftEdgeIdx + 2)).flatten := by rw [List.map_drop]
    refine Entails.trans ?_
      (btreeRawEdgesSlotsAt_24x32_erase_repack gpPtr pEdges leftEdgeIdx staleE
        hGp728 hGpECap (by omega) hStaleELen)
    exact Entails.of_eq (by
      dsimp only [F_pERest, BTREE_MAX_EDGES, BTREE_CAPACITY, BTREE_B]
      rw [← h1, ← h2]; sep_perm)
  have hPackLeftRaw :
      (ptsTo (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length)) .full
         (leBytes128 (word128OfBytesLE (pKeys.getD leftEdgeIdx []) 0)) ∗
       ptsTo (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) + 16#64) .full
         (leBytes64 (word64OfBytesLE (pKeys.getD leftEdgeIdx []) 16)) ∗
       ptsTo (leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + 1))) .full rKeys.flatten ∗
       ptsTo (leftPtr + BitVec.ofNat 64 (32 * lKeys.length)) .full
         (leBytes128 (word128OfBytesLE (pVals.getD leftEdgeIdx []) 0)) ∗
       ptsTo (leftPtr + BitVec.ofNat 64 (32 * lKeys.length) + 16#64) .full
         (leBytes128 (word128OfBytesLE (pVals.getD leftEdgeIdx []) 16)) ∗
       ptsTo (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length + 1))) .full rVals.flatten ∗
       ptsTo (leftPtr + 0x272#64) .full
         (leBytes16 (BitVec.truncate 16 (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length)))) ∗
       F_lRest) ⊢
      BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr
        (mtNewLeft lVals (pVals.getD leftEdgeIdx []) rVals)
        (mtNewLeft lKeys (pKeys.getD leftEdgeIdx []) rKeys) (lKeys.length + 1 + rKeys.length) := by
    have hLeftLenEq : BitVec.truncate 16 (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length)) =
        BitVec.ofNat 16 (lKeys.length + 1 + rKeys.length) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow]; omega
    rw [hLeftLenEq]
    refine Entails.trans (Entails.of_eq (by
      dsimp only [F_lRest]
      rw [ptsTo_24_split_v128_u64 hSepKLen, ptsTo_32_split_2v128 hSepVLen]
      sep_perm : _ =
      (ptsTo (leftPtr + 0x168#64) .full lKeys.flatten ∗
       ptsTo (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length)) .full (pKeys.getD leftEdgeIdx []) ∗
       ptsTo (leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + 1))) .full rKeys.flatten ∗
       ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + 1 + rKeys.length)))
         (24 * (11 - (lKeys.length + 1 + rKeys.length))) ∗
       ptsTo (leftPtr + 0#64) .full lVals.flatten ∗
       ptsTo (leftPtr + BitVec.ofNat 64 (32 * lKeys.length)) .full (pVals.getD leftEdgeIdx []) ∗
       ptsTo (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length + 1))) .full rVals.flatten ∗
       ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length + 1 + rKeys.length)))
         (32 * (11 - (lKeys.length + 1 + rKeys.length))) ∗
       ptsToU16 (leftPtr + 0x272#64) .full (BitVec.ofNat 16 (lKeys.length + 1 + rKeys.length)) ∗
       ptsToUninit (leftPtr + 0x274#64) 4))) ?_
    exact btreeRawNodeSlotsAt_24x32_append_repack leftPtr lVals lKeys rVals rKeys
      (pVals.getD leftEdgeIdx []) (pKeys.getD leftEdgeIdx [])
      hLeftNe hLeftAl hLeft632 hMergedCap hLeftKAll hLeftVLen hLeftVAll hRightKAll hRightVLen hRightVAll
      hSepKLen hSepVLen
  have hPackRightRaw :
      (ptsTo (rightPtr + 0x168#64) .full rKeys.flatten ∗
       ptsTo rightPtr .full rVals.flatten ∗ F_rRest) ⊢
      BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr rVals rKeys rKeys.length := by
    have h0 := btreeRawNodeSlotsAt_24x32_pack rightPtr rVals rKeys rKeys.length
      hRightNe hRightAl hRight632 hRightCap rfl hRightKAll hRightVLen hRightVAll
    simp only [BitVec.add_zero] at h0
    exact Entails.trans (Entails.of_eq (by dsimp only [F_rRest]; sep_perm)) h0
  have hPackRightE : F_rE ⊢ BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr rEdges :=
    btreeRawEdgesSlotsAt_24x32_pack rightPtr rEdges hRight728 hRightECap
  have hB29 := rlk_up_merge_b29 deallocOps targets atom cfg ab post
    gpPtr leftPtr rightPtr leftEdgeIdx gpH pVals pKeys lVals lKeys rVals rKeys pEdges lEdges rEdges
    staleK staleV bCur F hGpNe hGpAl hGp632 hGpCap hGpKAll hGpVLen hGpVAll
    hLeft728 hRight728 hRightECap hEdgeLt hMergedCap hGpH hGpH_lt hlEdgesLen hrEdgesLen
    hStaleKLen hStaleVLen hCont
  let F_b29Rest : SepProp :=
    ptsToU16 (gpPtr + 0x272#64) .full (BitVec.ofNat 16 pKeys.length) ∗
    ptsTo (gpPtr + BitVec.ofNat 64 (0x168 + 24 * leftEdgeIdx)) .full
      ((pKeys.drop (leftEdgeIdx + 1)).flatten ++ staleK) ∗
    ptsTo (gpPtr + BitVec.ofNat 64 (32 * leftEdgeIdx)) .full
      ((pVals.drop (leftEdgeIdx + 1)).flatten ++ staleV) ∗
    F_pRest ∗
    BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr
      (mtNewLeft lVals (pVals.getD leftEdgeIdx []) rVals)
      (mtNewLeft lKeys (pKeys.getD leftEdgeIdx []) rKeys) (lKeys.length + 1 + rKeys.length) ∗
    BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr rVals rKeys rKeys.length ∗
    BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr rEdges ∗
    ptsToU64 (ab 0 + 0x30#64) .full (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length)) ∗
    ptsToU64 (ab 0 + 0x38#64) .full (BitVec.ofNat 64 rKeys.length) ∗
    ptsToU128 (ab 0 + 0x110#64) .full (word128OfBytesLE (pVals.getD leftEdgeIdx []) 0) ∗
    ptsToU128 (ab 0 + 0x120#64) .full (word128OfBytesLE (pVals.getD leftEdgeIdx []) 16) ∗
    F_outer
  have hB29' :
      ((|==> BTreeRawEdgesSlotsAt btreeLayout24x32 gpPtr (mtNewParentEdges pEdges leftEdgeIdx)) ∗
       BTreeParentHdrsAt btreeLayout24x32 gpPtr (leftEdgeIdx + 1) (pEdges.drop (leftEdgeIdx + 2)) ∗
       F_b29Rest) ⊢
      rlkWpBlk deallocOps targets atom cfg ab post 29
        [v64 (BitVec.ofNat 64 lKeys.length),
         v64 rightPtr,
         v64 (ab 0 + 0x140#64),
         v64 (BitVec.ofNat 64 rKeys.length),
         v64 gpPtr,
         v64 leftPtr,
         v64 (BitVec.ofNat 64 (lKeys.length + 1))] :=
    Entails.trans (Entails.of_eq (by dsimp only [F_b29Rest, F_pRest, F_outer]; sep_perm)) hB29
  have hCmpB27 : (!BitVec.ult (BitVec.ofNat 64 leftEdgeIdx + 1#64)
      (BitVec.zeroExtend 64 (BitVec.ofNat 16 pKeys.length))) =
      decide (pKeys.length ≤ leftEdgeIdx + 1) := by
    rw [hEdgeIdxP1, bv64_zext16 (by omega)]
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.reducePow]
    have h1 : (leftEdgeIdx + 1) % 18446744073709551616 = leftEdgeIdx + 1 := by omega
    have h2 : pKeys.length % 18446744073709551616 = pKeys.length := by omega
    rw [h1, h2]
    by_cases h : leftEdgeIdx + 1 < pKeys.length <;> simp [h] <;> omega
  by_cases hMore : leftEdgeIdx + 1 < pKeys.length
  · have hFalse : (!BitVec.ult (BitVec.ofNat 64 leftEdgeIdx + 1#64)
        (BitVec.zeroExtend 64 (BitVec.ofNat 16 pKeys.length))) = false := by
      rw [hCmpB27]; simp; omega
    prog_branch_false
    rw [hEdgeIdxP1, bv64_zext16 (by omega)]
    have hNewPLen : (mtNewParentEdges pEdges leftEdgeIdx).length = pKeys.length := by
      simp [mtNewParentEdges, List.length_take, List.length_drop, hpEdgesLen]; omega
    have hNewPDrop : (mtNewParentEdges pEdges leftEdgeIdx).drop (leftEdgeIdx + 1) =
        pEdges.drop (leftEdgeIdx + 2) := by
      simp only [mtNewParentEdges]
      rw [List.drop_append_of_le_length (by simp [List.length_take, hpEdgesLen]; omega)]
      simp
    conv => arg 2; rw [← hNewPLen]
    refine Entails.trans ?_
      (rlk_reparent_b28 deallocOps targets atom cfg ab post gpPtr
        (mtNewParentEdges pEdges leftEdgeIdx)
        (v64 (BitVec.ofNat 64 lKeys.length)) (v64 rightPtr) (v64 (ab 0 + 0x140#64))
        (v64 (BitVec.ofNat 64 rKeys.length)) (v64 leftPtr) (v64 (BitVec.ofNat 64 (lKeys.length + 1)))
        (by rw [hNewPLen]; change pKeys.length ≤ 12; omega)
        (pKeys.length - (leftEdgeIdx + 1)) (leftEdgeIdx + 1) F_b29Rest
        (by rw [hNewPLen]; omega) (by omega)
        (by rw [hNewPDrop]; exact Entails.trans (sepConj_mono (bupd_intro _) Entails.rfl) hB29'))
    dsimp only [F_hold]
    rw [hNewPDrop]
    refine Entails.trans (Entails.of_eq (by
      sep_perm : _ =
      ((ptsTo (gpPtr + BitVec.ofNat 64 (0x278 + 8 * (leftEdgeIdx + 1))) .full
          (((pEdges.map leBytes64).drop (leftEdgeIdx + 2)).flatten ++ staleE) ∗ F_pERest) ∗
       (ptsTo (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length)) .full
          (leBytes128 (word128OfBytesLE (pKeys.getD leftEdgeIdx []) 0)) ∗
        ptsTo (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) + 16#64) .full
          (leBytes64 (word64OfBytesLE (pKeys.getD leftEdgeIdx []) 16)) ∗
        ptsTo (leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + 1))) .full rKeys.flatten ∗
        ptsTo (leftPtr + BitVec.ofNat 64 (32 * lKeys.length)) .full
          (leBytes128 (word128OfBytesLE (pVals.getD leftEdgeIdx []) 0)) ∗
        ptsTo (leftPtr + BitVec.ofNat 64 (32 * lKeys.length) + 16#64) .full
          (leBytes128 (word128OfBytesLE (pVals.getD leftEdgeIdx []) 16)) ∗
        ptsTo (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length + 1))) .full rVals.flatten ∗
        ptsTo (leftPtr + 0x272#64) .full
          (leBytes16 (BitVec.truncate 16 (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length)))) ∗
        F_lRest) ∗
       (ptsTo (rightPtr + 0x168#64) .full rKeys.flatten ∗
        ptsTo rightPtr .full rVals.flatten ∗ F_rRest) ∗
       F_rE ∗
       (BTreeParentHdrsAt btreeLayout24x32 gpPtr (leftEdgeIdx + 2) (pEdges.drop (leftEdgeIdx + 2)) ∗
        ptsToU16 (gpPtr + 0x272#64) .full (BitVec.ofNat 16 pKeys.length) ∗
        ptsTo (gpPtr + BitVec.ofNat 64 (0x168 + 24 * leftEdgeIdx)) .full
          ((pKeys.drop (leftEdgeIdx + 1)).flatten ++ staleK) ∗
        ptsTo (gpPtr + BitVec.ofNat 64 (32 * leftEdgeIdx)) .full
          ((pVals.drop (leftEdgeIdx + 1)).flatten ++ staleV) ∗
        F_pRest ∗
        ptsToU64 (ab 0 + 0x30#64) .full (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length)) ∗
        ptsToU64 (ab 0 + 0x38#64) .full (BitVec.ofNat 64 rKeys.length) ∗
        ptsToU128 (ab 0 + 0x110#64) .full (word128OfBytesLE (pVals.getD leftEdgeIdx []) 0) ∗
        ptsToU128 (ab 0 + 0x120#64) .full (word128OfBytesLE (pVals.getD leftEdgeIdx []) 16) ∗
        F_outer) ∗ □ emp))) ?_
    refine Entails.trans (sepConj_mono hPackGpE (sepConj_mono hPackLeftRaw
      (sepConj_mono hPackRightRaw (sepConj_mono hPackRightE (sepConj_elim_left _ _))))) ?_
    exact Entails.of_eq (by dsimp only [F_b29Rest]; sep_perm)
  · have hTrue : (!BitVec.ult (BitVec.ofNat 64 leftEdgeIdx + 1#64)
        (BitVec.zeroExtend 64 (BitVec.ofNat 16 pKeys.length))) = true := by
      rw [hCmpB27]; simp; omega
    prog_branch_true
    have hDropNil : pEdges.drop (leftEdgeIdx + 2) = [] := List.drop_eq_nil_of_le (by omega)
    refine Entails.trans ?_ hB29'
    dsimp only [F_hold]
    rw [hDropNil, BTreeParentHdrsAt_nil]
    refine Entails.trans (Entails.of_eq (by
      sep_perm : _ =
      ((ptsTo (gpPtr + BitVec.ofNat 64 (0x278 + 8 * (leftEdgeIdx + 1))) .full
          (((pEdges.map leBytes64).drop (leftEdgeIdx + 2)).flatten ++ staleE) ∗ F_pERest) ∗
       (ptsTo (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length)) .full
          (leBytes128 (word128OfBytesLE (pKeys.getD leftEdgeIdx []) 0)) ∗
        ptsTo (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) + 16#64) .full
          (leBytes64 (word64OfBytesLE (pKeys.getD leftEdgeIdx []) 16)) ∗
        ptsTo (leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length + 1))) .full rKeys.flatten ∗
        ptsTo (leftPtr + BitVec.ofNat 64 (32 * lKeys.length)) .full
          (leBytes128 (word128OfBytesLE (pVals.getD leftEdgeIdx []) 0)) ∗
        ptsTo (leftPtr + BitVec.ofNat 64 (32 * lKeys.length) + 16#64) .full
          (leBytes128 (word128OfBytesLE (pVals.getD leftEdgeIdx []) 16)) ∗
        ptsTo (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length + 1))) .full rVals.flatten ∗
        ptsTo (leftPtr + 0x272#64) .full
          (leBytes16 (BitVec.truncate 16 (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length)))) ∗
        F_lRest) ∗
       (ptsTo (rightPtr + 0x168#64) .full rKeys.flatten ∗
        ptsTo rightPtr .full rVals.flatten ∗ F_rRest) ∗
       F_rE ∗
       (emp ∗
        ptsToU16 (gpPtr + 0x272#64) .full (BitVec.ofNat 16 pKeys.length) ∗
        ptsTo (gpPtr + BitVec.ofNat 64 (0x168 + 24 * leftEdgeIdx)) .full
          ((pKeys.drop (leftEdgeIdx + 1)).flatten ++ staleK) ∗
        ptsTo (gpPtr + BitVec.ofNat 64 (32 * leftEdgeIdx)) .full
          ((pVals.drop (leftEdgeIdx + 1)).flatten ++ staleV) ∗
        F_pRest ∗
        ptsToU64 (ab 0 + 0x30#64) .full (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length)) ∗
        ptsToU64 (ab 0 + 0x38#64) .full (BitVec.ofNat 64 rKeys.length) ∗
        ptsToU128 (ab 0 + 0x110#64) .full (word128OfBytesLE (pVals.getD leftEdgeIdx []) 0) ∗
        ptsToU128 (ab 0 + 0x120#64) .full (word128OfBytesLE (pVals.getD leftEdgeIdx []) 16) ∗
        F_outer) ∗ □ emp))) ?_
    refine Entails.trans (sepConj_mono hPackGpE (sepConj_mono hPackLeftRaw
      (sepConj_mono hPackRightRaw (sepConj_mono hPackRightE (sepConj_elim_left _ _))))) ?_
    exact Entails.of_eq (by rw [BTreeParentHdrsAt_nil]; dsimp only [F_b29Rest]; sep_perm)

/-! ## 6. Upward Internal Rebalance Loop (`B19 → B34/B35/B20 → B21/B36/B22/B23 | B24/B25/B37/B26`) -/

private theorem ptsToUninit_56_split_7u64 (p : BitVec 64) :
    ptsToUninit p 56 =
      (ptsToUninit p 8 ∗
       ptsToUninit (p + 8#64) 8 ∗
       ptsToUninit (p + 16#64) 8 ∗
       ptsToUninit (p + 24#64) 8 ∗
       ptsToUninit (p + 32#64) 8 ∗
       ptsToUninit (p + 40#64) 8 ∗
       ptsToUninit (p + 48#64) 8) := by
  have h1 := ptsToUninit_split p 8 48 (by decide)
  have h2 := ptsToUninit_split (p + 8#64) 8 40 (by decide)
  have h3 := ptsToUninit_split (p + 16#64) 8 32 (by decide)
  have h4 := ptsToUninit_split (p + 24#64) 8 24 (by decide)
  have h5 := ptsToUninit_split (p + 32#64) 8 16 (by decide)
  have h6 := ptsToUninit_split (p + 40#64) 8 8 (by decide)
  have a2 : p + 8#64 + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  have a3 : p + 16#64 + 8#64 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
  have a4 : p + 24#64 + 8#64 = p + 32#64 := by rw [BitVec.add_assoc]; rfl
  have a5 : p + 32#64 + 8#64 = p + 40#64 := by rw [BitVec.add_assoc]; rfl
  have a6 : p + 40#64 + 8#64 = p + 48#64 := by rw [BitVec.add_assoc]; rfl
  rw [h1, h2, a2, h3, a3, h4, a4, h5, a5, h6, a6]

private theorem ptsToUninit_24_split_3u64 (p : BitVec 64) :
    ptsToUninit p 24 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) := by
  have h1 := ptsToUninit_split p 8 16 (by decide)
  have h2 := ptsToUninit_split (p + 8#64) 8 8 (by decide)
  have a2 : p + 8#64 + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [h1, h2, a2]

private theorem ptsToUninit_168_split_up (ab0 : BitVec 64) :
    ptsToUninit (ab0 + 0x98#64) 0xa8 =
      (ptsToUninit (ab0 + 0x98#64) 8 ∗
       ptsToUninit (ab0 + 0xa0#64) 56 ∗
       ptsToUninit (ab0 + 0xd8#64) 56 ∗
       ptsToUninit (ab0 + 0x110#64) 32 ∗
       ptsToUninit (ab0 + 0x130#64) 16) := by
  have h1 := ptsToUninit_split (ab0 + 0x98#64) 8 160 (by decide)
  have h2 := ptsToUninit_split (ab0 + 0xa0#64) 56 104 (by decide)
  have h3 := ptsToUninit_split (ab0 + 0xd8#64) 56 48 (by decide)
  have h4 := ptsToUninit_split (ab0 + 0x110#64) 32 16 (by decide)
  have a1 : ab0 + 0x98#64 + 8#64 = ab0 + 0xa0#64 := by rw [BitVec.add_assoc]; rfl
  have a2 : ab0 + 0xa0#64 + 56#64 = ab0 + 0xd8#64 := by rw [BitVec.add_assoc]; rfl
  have a3 : ab0 + 0xd8#64 + 56#64 = ab0 + 0x110#64 := by rw [BitVec.add_assoc]; rfl
  have a4 : ab0 + 0x110#64 + 32#64 = ab0 + 0x130#64 := by rw [BitVec.add_assoc]; rfl
  rw [h1, a1, h2, a2, h3, a3, h4, a4]

private theorem ptsToUninit_48_split_24 (ab0 : BitVec 64) :
    ptsToUninit (ab0 + 0x30#64) 0x30 =
      (ptsToUninit (ab0 + 0x30#64) 24 ∗ ptsToUninit (ab0 + 0x48#64) 24) := by
  have h1 := ptsToUninit_split (ab0 + 0x30#64) 24 24 (by decide)
  have a1 : ab0 + 0x30#64 + 24#64 = ab0 + 0x48#64 := by rw [BitVec.add_assoc]; rfl
  rw [h1, a1]

private theorem btreeBalancingCtxHdrAt_pack (ctxPtr parentPtr : BitVec 64)
    (parentH leftEdgeIdx : Nat) (leftPtr : BitVec 64) (leftH : Nat)
    (rightPtr : BitVec 64) (rightH : Nat) :
    (ptsTo ctxPtr .full (leBytes64 parentPtr) ∗
     ptsTo (ctxPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 parentH)) ∗
     ptsTo (ctxPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 leftEdgeIdx)) ∗
     ptsTo (ctxPtr + 24#64) .full (leBytes64 leftPtr) ∗
     ptsTo (ctxPtr + 32#64) .full (leBytes64 (BitVec.ofNat 64 leftH)) ∗
     ptsTo (ctxPtr + 40#64) .full (leBytes64 rightPtr) ∗
     ptsTo (ctxPtr + 48#64) .full (leBytes64 (BitVec.ofNat 64 rightH))) =
      BTreeBalancingCtxHdrAt ctxPtr parentPtr parentH leftEdgeIdx leftPtr leftH rightPtr rightH := rfl

private theorem ptsTo_w64_v64 (a v : BitVec 64) :
    ptsTo a .full (Val.encodeLE MemW.w64 (v64 v)) = ptsToU64 a .full v := rfl

private theorem rlk_bupd_ctxLR {S_ctxL S_ctxR : SepProp} {ab0 : BitVec 64}
    (hCtxL : S_ctxL ⊢ |==> ptsToUninit (ab0 + 0xa0#64) 56)
    (hCtxR : S_ctxR ⊢ |==> ptsToUninit (ab0 + 0xd8#64) 56) :
    (S_ctxL ∗ S_ctxR) ⊢
      |==> (ptsToUninit (ab0 + 0xa0#64) 56 ∗ ptsToUninit (ab0 + 0xd8#64) 56) := by
  ipm enter as [hL, hR]
  ipm update hL' consuming hL by hCtxL
  ipm update hR' consuming hR by hCtxR
  ipm update intro
  ipm frame!

private theorem rlk_reclaim_s98 {S_ctxL S_ctxR : SepProp} {ab0 : BitVec 64}
    (hCtxL : S_ctxL ⊢ |==> ptsToUninit (ab0 + 0xa0#64) 56)
    (hCtxR : S_ctxR ⊢ |==> ptsToUninit (ab0 + 0xd8#64) 56) :
    (ptsToUninit (ab0 + 0x98#64) 8 ∗ S_ctxL ∗ S_ctxR ∗
     ptsToUninit (ab0 + 0x110#64) 32 ∗ ptsToUninit (ab0 + 0x130#64) 16) ⊢
      |==> ptsToUninit (ab0 + 0x98#64) 0xa8 := by
  rw [ptsToUninit_168_split_up ab0]
  ipm enter as [h98, hL, hR, h110, h130]
  ipm update hL' consuming hL by hCtxL
  ipm update hR' consuming hR by hCtxR
  ipm update intro
  ipm frame!

private theorem rlk_reclaim_s30_with_40 {ab0 : BitVec 64} {v40 : BitVec 64} :
    (ptsToUninit (ab0 + 0x30#64) 8 ∗ ptsToUninit (ab0 + 0x38#64) 8 ∗
     ptsToU64 (ab0 + 0x40#64) .full v40 ∗ ptsToUninit (ab0 + 0x48#64) 24) ⊢
      |==> ptsToUninit (ab0 + 0x30#64) 0x30 := by
  rw [ptsToUninit_48_split_24 ab0, ptsToUninit_24_split_3u64 (ab0 + 0x30#64)]
  have a1 : ab0 + 0x30#64 + 8#64 = ab0 + 0x38#64 := by rw [BitVec.add_assoc]; rfl
  have a2 : ab0 + 0x30#64 + 16#64 = ab0 + 0x40#64 := by rw [BitVec.add_assoc]; rfl
  rw [a1, a2]
  ipm enter as [h30, h38, h40, h48]
  ipm update h40' consuming h40 by ptsToU64_to_uninit (ab0 + 0x40#64) v40
  ipm update intro
  ipm frame!

/-- Shared epilogue frame carried untouched through the upward rebalance loop (`B19..B37`). -/
private def rlkUpEpiFrame {K V : Type}
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (ab : AllocaId → BitVec 64)
    (handlePtr sretPtr leafPtr newLeafPtr : BitVec 64)
    (idx newEdgeIdx : Nat)
    (remK : K) (remV : V) (remKbs remVbs : List (BitVec 8)) : SepProp :=
  ptsToUninit (ab 0) 8 ∗
  ptsToU64 (ab 0 + 0x10#64) .full newLeafPtr ∗
  ptsToU64 (ab 0 + 0x18#64) .full (BitVec.ofNat 64 newEdgeIdx) ∗
  ptsToU64 (ab 0 + 0x20#64) .full sretPtr ∗
  ptsToU64 (ab 0 + 0x28#64) .full 0#64 ∗
  ptsToUninit (ab 0 + 0x48#64) 24 ∗
  ptsTo (ab 0 + 0x60#64) .full remKbs ∗
  ptsTo (ab 0 + 0x78#64) .full remVbs ∗
  ptsToUninit (ab 0 + 0x98#64) 8 ∗
  ptsToUninit (ab 0 + 0x130#64) 16 ∗
  ptsToUninit sretPtr 80 ∗
  keyHeap remKbs remK ∗ valHeap remVbs remV ∗
  RustBTreeLeafHandleAt handlePtr leafPtr 0 idx

private theorem rlk_up_to_b14 {K V B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (targets : BTreeRemoveLeafKvTargets) (atom : CodeAtom)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (handlePtr flagPtr sretPtr rootPtr leafPtr newLeafPtr : BitVec 64)
    (leafEntries : List (K × V)) (z : List (BTreeZipPtrFrame K V))
    (idx newEdgeIdx : Nat) (flagByte : BitVec 8) (b0 : B)
    (remK : K) (remV : V) (remKbs remVbs : List (BitVec 8))
    (S30a S_ctxL S_ctxR : SepProp)
    (hS30a : S30a ⊢ |==> ptsToUninit (ab 0 + 0x30#64) 24)
    (hCtxL : S_ctxL ⊢ |==> ptsToUninit (ab 0 + 0xa0#64) 56)
    (hCtxR : S_ctxR ⊢ |==> ptsToUninit (ab 0 + 0xd8#64) 56)
    (hget : leafEntries[idx]? = some (remK, remV))
    (hk : remKbs.length = 24) (hv : remVbs.length = 32)
    (hal : (ab 0).toNat % 16 = 0) (hbd : (ab 0).toNat + 320 ≤ 2 ^ 64) :
    (rlkUpEpiFrame keyHeap valHeap ab handlePtr sretPtr leafPtr newLeafPtr idx newEdgeIdx
       remK remV remKbs remVbs ∗
     ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
     S30a ∗ S_ctxL ∗ S_ctxR ∗ ptsToUninit (ab 0 + 0x110#64) 32 ∗
     BTreeMap24x32PostTreeKV deallocOps keyHeap valHeap flagPtr rootPtr leafEntries z idx
       flagByte b0 newLeafPtr newEdgeIdx) ⊢
      rlkWpBlk deallocOps targets atom cfg ab
        (fun rets => ⌜rets = []⌝ ∗ BTreeMap24x32RemovePostKV deallocOps keyHeap valHeap
            handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z idx flagByte b0 ∗
          |==> allocaRes btreeMap24x32RemoveLeafKv_l2.allocas ab)
        14 [] := by
  have hS30 : (S30a ∗ ptsToUninit (ab 0 + 0x48#64) 24) ⊢ |==> ptsToUninit (ab 0 + 0x30#64) 0x30 := by
    rw [ptsToUninit_48_split_24 (ab 0)]
    exact Entails.trans (sepConj_mono hS30a Entails.rfl) (bupd_frame_r _ _)
  have hS98 := rlk_reclaim_s98 hCtxL hCtxR
  refine Entails.trans ?_
    (rlk_epilogue_b14 deallocOps keyHeap valHeap targets atom cfg ab
      handlePtr flagPtr sretPtr rootPtr leafPtr newLeafPtr leafEntries z idx newEdgeIdx
      flagByte b0 remK remV remKbs remVbs
      (S30a ∗ ptsToUninit (ab 0 + 0x48#64) 24)
      (ptsToUninit (ab 0 + 0x98#64) 8 ∗ S_ctxL ∗ S_ctxR ∗
       ptsToUninit (ab 0 + 0x110#64) 32 ∗ ptsToUninit (ab 0 + 0x130#64) 16)
      hS30 hS98 hget hk hv hal hbd)
  exact Entails.of_eq (by dsimp only [rlkUpEpiFrame]; sep_perm)

private theorem rlk_upLoopInv_gp_holeIdx_le {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (rootPtr : BitVec 64) (leafEntries : List (K × V)) (z : List (BTreeZipPtrFrame K V))
    (idx : Nat) (b0 : B) (newLeafPtr : BitVec 64) (leafL leafR : List (K × V))
    (lowerInit : List (BTreeZipPtrFrame K V)) (fTop gp : BTreeZipPtrFrame K V)
    (upperZ' : List (BTreeZipPtrFrame K V)) (bCur : B) :
    BTreeMap24x32UpLoopInv deallocOps keyHeap valHeap rootPtr leafEntries z idx b0
      newLeafPtr leafL leafR lowerInit fTop (gp :: upperZ') bCur ⊢
      ⌜gp.holeIdx ≤ BTREE_CAPACITY ∧ lowerInit.length + 2 ≤ z.length⌝ ∗
      BTreeMap24x32UpLoopInv deallocOps keyHeap valHeap rootPtr leafEntries z idx b0
        newLeafPtr leafL leafR lowerInit fTop (gp :: upperZ') bCur := by
  unfold BTreeMap24x32UpLoopInv
  ipm enter as [[pure hP], hE, hZ, hPool]
  rcases hP with ⟨hNe, hPure, hFree⟩
  have hLenEq : lowerInit.length + 2 ≤ z.length := by
    have := hPure.1; simp only [List.length_cons] at this; omega
  have hUpLen : BTreeZipper.LenWf ((gp :: upperZ').map BTreeZipPtrFrame.toPure) := hPure.2.2.2.2.2.2.2.2.2.2.1
  have hGpWf := (btreeZipper_lenWf_cons_iff gp.toPure (upperZ'.map BTreeZipPtrFrame.toPure)).mp (by simpa using hUpLen)
  have hHole : gp.holeIdx ≤ BTREE_CAPACITY := by
    have hcap : gp.toPure.totalEntries ≤ BTREE_CAPACITY := hGpWf.1.2.1
    simp only [BTreeZipPtrFrame.holeIdx, BTreeZipPtrFrame.toPure, BTreeZipFrame.totalEntries] at hcap ⊢
    omega
  ipm exit
  refine pure_sepConj_intro_left ⟨hHole, hLenEq⟩ ?_
  refine pure_sepConj_intro_left ⟨hNe, hPure, hFree⟩ ?_
  exact Entails.trans (sepConj_elim_right _ _) (Entails.of_eq (by sep_perm))

private theorem bv64_zext32_ofNat64 {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow]
  omega

private theorem bv64_add_one {n : Nat} (_hn : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

private theorem bv64_sub_one {n : Nat} (_hn : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

private theorem bv64_sub_5 {n : Nat} (hn : n ≤ 4) :
    5#64 - BitVec.ofNat 64 n = BitVec.ofNat 64 (5 - n) := by
  match n with
  | 0 | 1 | 2 | 3 | 4 => decide
  | _ + 5 => omega

private theorem bv64_cmp_ge12 {a b : Nat} (ha : a ≤ 11) (hb : b ≤ 11) :
    (!BitVec.ult (BitVec.ofNat 64 a + BitVec.ofNat 64 b + 1#64) 12#64) =
      decide (12 ≤ a + b + 1) := by
  have hsum : BitVec.ofNat 64 a + BitVec.ofNat 64 b + 1#64 = BitVec.ofNat 64 (a + b + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  rw [hsum]
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.reducePow]
  have h1 : (a + b + 1) % 18446744073709551616 = a + b + 1 := by omega
  have h2 : 12 % 18446744073709551616 = 12 := by decide
  rw [h1, h2]
  by_cases h : a + b + 1 < 12 <;> simp [h] <;> omega

private theorem bv64_cmp_ge12_mid {a b : Nat} (ha : a ≤ 11) (hb : b ≤ 11) :
    (!BitVec.ult (BitVec.ofNat 64 a + 1#64 + BitVec.ofNat 64 b) 12#64) =
      decide (12 ≤ a + 1 + b) := by
  have hsum : BitVec.ofNat 64 a + 1#64 + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + 1 + b) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  rw [hsum]
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.reducePow]
  have h1 : (a + 1 + b) % 18446744073709551616 = a + 1 + b := by omega
  have h2 : 12 % 18446744073709551616 = 12 := by decide
  rw [h1, h2]
  by_cases h : a + 1 + b < 12 <;> simp [h] <;> omega

private theorem rlk_up_left_b21 {K V B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (targets : BTreeRemoveLeafKvTargets) (atom : CodeAtom)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (handlePtr flagPtr sretPtr rootPtr leafPtr newLeafPtr : BitVec 64)
    (leafEntries : List (K × V)) (z : List (BTreeZipPtrFrame K V))
    (idx : Nat) (flagByte : BitVec 8) (b0 : B)
    (remK : K) (remV : V) (remKbs remVbs : List (BitVec 8))
    (leafL leafR : List (K × V)) (lowerInit : List (BTreeZipPtrFrame K V))
    (fTop gp : BTreeZipPtrFrame K V) (upperZ' : List (BTreeZipPtrFrame K V)) (bCur : B)
    (hidx : idx < leafEntries.length) (hget : leafEntries[idx]? = some (remK, remV))
    (hLenZ : BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure))
    (hzLt : z.length + 1 < 2 ^ 64)
    (hk : remKbs.length = 24) (hv : remVbs.length = 32)
    (hal : (ab 0).toNat % 16 = 0) (hbd : (ab 0).toNat + 320 ≤ 2 ^ 64)
    (hCurLe : fTop.toPure.totalEntries ≤ 4) (hHolePos : 0 < gp.holeIdx)
    (hNext : ∀ (lowerInit' : List (BTreeZipPtrFrame K V)) (fTop' : BTreeZipPtrFrame K V)
      (bNext : B) (S_ctxL' S_ctxR' : SepProp),
      fTop'.toPure.totalEntries ≤ 4 →
      (S_ctxL' ⊢ |==> ptsToUninit (ab 0 + 0xa0#64) 56) →
      (S_ctxR' ⊢ |==> ptsToUninit (ab 0 + 0xd8#64) 56) →
      (rlkUpEpiFrame keyHeap valHeap ab handlePtr sretPtr leafPtr newLeafPtr idx leafL.length
         remK remV remKbs remVbs ∗
       ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
       ptsToU8 flagPtr .full flagByte ∗
       ptsToUninit (ab 0 + 0x30#64) 24 ∗
       S_ctxL' ∗ S_ctxR' ∗ ptsToUninit (ab 0 + 0x110#64) 32 ∗
       BTreeMap24x32UpLoopInv deallocOps keyHeap valHeap rootPtr leafEntries z idx b0
         newLeafPtr leafL leafR lowerInit' fTop' upperZ' bNext) ⊢
        rlkWpBlk deallocOps targets atom cfg ab
          (fun rets => ⌜rets = []⌝ ∗ BTreeMap24x32RemovePostKV deallocOps keyHeap valHeap
              handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z idx flagByte b0 ∗
            |==> allocaRes btreeMap24x32RemoveLeafKv_l2.allocas ab)
          19
          [v64 (BitVec.ofNat 64 fTop'.toPure.totalEntries),
           v64 fTop'.nodePtr,
           v64 (ab 0 + 0x140#64),
           v64 (BitVec.ofNat 64 (lowerInit'.length + 1))]) :
    (rlkUpEpiFrame keyHeap valHeap ab handlePtr sretPtr leafPtr newLeafPtr idx leafL.length
       remK remV remKbs remVbs ∗
     ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
     ptsToU8 flagPtr .full flagByte ∗
     ptsToUninit (ab 0 + 0x30#64) 8 ∗
     ptsToUninit (ab 0 + 0x38#64) 8 ∗
     ptsToU64 (ab 0 + 0x40#64) .full (BitVec.ofNat 64 (lowerInit.length + 2)) ∗
     ptsToUninit (ab 0 + 0xa0#64) 56 ∗
     ptsToUninit (ab 0 + 0xd8#64) 56 ∗
     ptsToUninit (ab 0 + 0x110#64) 32 ∗
     BTreeMap24x32UpLoopInv deallocOps keyHeap valHeap rootPtr leafEntries z idx b0
       newLeafPtr leafL leafR lowerInit fTop (gp :: upperZ') bCur) ⊢
      rlkWpBlk deallocOps targets atom cfg ab
        (fun rets => ⌜rets = []⌝ ∗ BTreeMap24x32RemovePostKV deallocOps keyHeap valHeap
            handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z idx flagByte b0 ∗
          |==> allocaRes btreeMap24x32RemoveLeafKv_l2.allocas ab)
        21
        [v64 (BitVec.ofNat 64 fTop.toPure.totalEntries),
         v64 fTop.nodePtr,
         v64 (ab 0 + 0x140#64),
         v64 (BitVec.ofNat 64 (lowerInit.length + 1)),
         v64 (BitVec.ofNat 64 gp.holeIdx),
         v64 (BitVec.ofNat 64 (lowerInit.length + 2)),
         v64 gp.nodePtr] := by
  ipm enter as [hEpi, hFlagPtr, hFlag, hSp30, hSp38, hSp40, hCtxL, hCtxR, hSp110, hInv]
  ipm have [exists pLks, exists sep, exists pLps, exists leftSibPtr, exists pLcs,
    exists lEs, exists lCs, exists midPtr, exists pVals, exists pKeys, exists lVals, exists lKeys,
    exists rVals, exists rKeys, exists lEdges,
    [pure hOpen, hGpHdr, hGpBlk, hGpRaw, hGpEdges, hGpHK, hGpHV, hGpLCh, hGpRHdrs, hGpRBody,
     hLHdr, hLBlk, hLRaw, hLEdges, hLHK, hLHV, hLChHdrs, hLChBody,
     hRHdr, hRBlk, hRRaw, hREdges, hRHK, hRHV, hRChHdrs, hRChBody, hZipSeg, hPool]]
    consuming hInv by
      btreeMap24x32_up_left_open deallocOps keyHeap valHeap rootPtr leafEntries z idx b0
        newLeafPtr leafL leafR lowerInit fTop gp upperZ' bCur hHolePos
  rcases hOpen with ⟨hLeafNe, hPure, hFree, hpLks, hpLps, hpLcs, hpLpsLen, hpLcsLen,
    hpRpsLen, hpRcsLen, hGpHoleEq, htLpsLen, htLcsLen, htRpsLen, htRcsLen,
    hlEdgesLen, hlCsLen, hCurEdgesLen, hpEdgesLen, hpEdgeLeft, hpEdgeCur, hLeftSibNe, hCurNe⟩
  have hCurEsLen : (fTop.leftEntries ++ fTop.rightEntries).length = fTop.toPure.totalEntries := by
    simp [BTreeZipPtrFrame.toPure, BTreeZipFrame.totalEntries, List.length_append]
  have hCurH_lt : lowerInit.length + 2 < 2 ^ 64 := by
    have := hPure.1; simp only [List.length_cons] at this; omega
  have hpEdgeIdxLt : pLks.length < (pLps ++ leftSibPtr :: fTop.nodePtr :: gp.rightChildPtrs).length := by
    simp [hpLpsLen]
  have hpEdgeGet : (pLps ++ leftSibPtr :: fTop.nodePtr :: gp.rightChildPtrs)[pLks.length]'hpEdgeIdxLt =
      leftSibPtr := by
    have h1 := List.getElem?_eq_getElem hpEdgeIdxLt
    rw [hpEdgeLeft] at h1; exact Option.some.inj h1.symm
  ipm have [exists gpERest, [pure hGpEFoc, hGpESlot, hGpERest]] consuming hGpEdges by
    btreeRawEdgesSlotsAt_24x32_focus_edge gp.nodePtr
      (pLps ++ leftSibPtr :: fTop.nodePtr :: gp.rightChildPtrs) pLks.length hpEdgeIdxLt
  rcases hGpEFoc with ⟨hGp728, hGpECap, hGpEPut⟩
  ipm have [exists lRest, [pure hLFoc, hLLen, hLRest]] consuming hLRaw by
    btreeRawNodeSlotsAt_24x32_focus_len leftSibPtr lVals lKeys lEs.length
  rcases hLFoc with ⟨_, _, _, hLCap, hLKLen, hLKAll, hLVLen, hLVAll, hLPut⟩
  ipm exit
  rw [hpEdgeGet] at hGpEPut
  conv => arg 1; rw [hpEdgeGet]
  have hLIdx12 : pLks.length ≤ 12 := by
    simp only [BTREE_MAX_EDGES, BTREE_B] at hGpECap; omega
  have hGpHoleSub : BitVec.ofNat 64 gp.holeIdx - 1#64 = BitVec.ofNat 64 pLks.length := by
    rw [hGpHoleEq]; exact bv64_sub_one (by omega)
  let F_leftStay : SepProp :=
    rlkUpEpiFrame keyHeap valHeap ab handlePtr sretPtr leafPtr newLeafPtr idx leafL.length
      remK remV remKbs remVbs ∗
    ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
    ptsToU8 flagPtr .full flagByte ∗
    ptsToUninit (ab 0 + 0x30#64) 8 ∗
    ptsToUninit (ab 0 + 0x38#64) 8 ∗
    ptsToU64 (ab 0 + 0x40#64) .full (BitVec.ofNat 64 (lowerInit.length + 2)) ∗
    ptsToUninit (ab 0 + 0xd8#64) 56 ∗
    ptsToUninit (ab 0 + 0x110#64) 32 ∗
    BTreeParentHdrAt btreeLayout24x32 gp.nodePtr
      (zipHoleParent 0#64 upperZ') (zipHoleParentIdx none upperZ') ∗
    deallocOps.block gp.nodePtr 728 ∗
    BTreeRawNodeSlotsAt btreeLayout24x32 gp.nodePtr pVals pKeys (pLks ++ sep :: gp.rightEntries).length ∗
    HeapElemsOwn keyHeap pKeys ((pLks ++ sep :: gp.rightEntries).map Prod.fst) ∗
    HeapElemsOwn valHeap pVals ((pLks ++ sep :: gp.rightEntries).map Prod.snd) ∗
    BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap gp.nodePtr 0 pLps pLcs ∗
    BTreeParentHdrsAt btreeLayout24x32 gp.nodePtr (pLks.length + 2) gp.rightChildPtrs ∗
    BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap gp.rightChildPtrs gp.rightChildren ∗
    BTreeParentHdrAt btreeLayout24x32 leftSibPtr gp.nodePtr (some pLks.length) ∗
    deallocOps.block leftSibPtr 728 ∗
    BTreeRawEdgesSlotsAt btreeLayout24x32 leftSibPtr lEdges ∗
    HeapElemsOwn keyHeap lKeys (lEs.map Prod.fst) ∗
    HeapElemsOwn valHeap lVals (lEs.map Prod.snd) ∗
    BTreeParentHdrsAt btreeLayout24x32 leftSibPtr 0 lEdges ∗
    BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap lEdges lCs ∗
    BTreeParentHdrAt btreeLayout24x32 fTop.nodePtr gp.nodePtr (some (pLks.length + 1)) ∗
    deallocOps.block fTop.nodePtr 728 ∗
    BTreeRawNodeSlotsAt btreeLayout24x32 fTop.nodePtr rVals rKeys (fTop.leftEntries ++ fTop.rightEntries).length ∗
    BTreeRawEdgesSlotsAt btreeLayout24x32 fTop.nodePtr (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs) ∗
    HeapElemsOwn keyHeap rKeys ((fTop.leftEntries ++ fTop.rightEntries).map Prod.fst) ∗
    HeapElemsOwn valHeap rVals ((fTop.leftEntries ++ fTop.rightEntries).map Prod.snd) ∗
    BTreeParentHdrsAt btreeLayout24x32 fTop.nodePtr 0 (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs) ∗
    BTreeChildrenFocusBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap
      newLeafPtr leafL leafR lowerInit (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs)
      (fTop.leftChildren ++
        BTreeZipper.plug (lowerInit.map BTreeZipPtrFrame.toPure) (.leaf (leafL ++ leafR)) ::
        fTop.rightChildren) fTop.holeIdx ∗
    BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
      gp.nodePtr (zipHoleParent 0#64 upperZ') (zipHoleParentIdx none upperZ')
      rootPtr 0#64 none upperZ' ∗
    deallocOps.pool bCur ∗
    gpERest ∗ lRest ∗ □ emp
  have hA0_8 : ab 0 + 0xa0#64 + 8#64 = ab 0 + 0xa8#64 := by rw [BitVec.add_assoc]; rfl
  have hA0_16 : ab 0 + 0xa0#64 + 16#64 = ab 0 + 0xb0#64 := by rw [BitVec.add_assoc]; rfl
  have hA0_24 : ab 0 + 0xa0#64 + 24#64 = ab 0 + 0xb8#64 := by rw [BitVec.add_assoc]; rfl
  have hA0_32 : ab 0 + 0xa0#64 + 32#64 = ab 0 + 0xc0#64 := by rw [BitVec.add_assoc]; rfl
  have hA0_40 : ab 0 + 0xa0#64 + 40#64 = ab 0 + 0xc8#64 := by rw [BitVec.add_assoc]; rfl
  have hA0_48 : ab 0 + 0xa0#64 + 48#64 = ab 0 + 0xd0#64 := by rw [BitVec.add_assoc]; rfl
  refine Entails.trans (Entails.of_eq (by
    rw [ptsToUninit_56_split_7u64 (ab 0 + 0xa0#64), hA0_8, hA0_16, hA0_24, hA0_32, hA0_40, hA0_48,
      btreeLayout24x32_edgePtr, ← bv64_edge_addr gp.nodePtr hLIdx12, ← hGpHoleSub]
    dsimp only [F_leftStay]; sep_perm : _ =
    (ptsToUninit (ab 0 + 0xa0#64) 8 ∗
     ptsToUninit (ab 0 + 0xa8#64) 8 ∗
     ptsToUninit (ab 0 + 0xb0#64) 8 ∗
     ptsToUninit (ab 0 + 0xb8#64) 8 ∗
     ptsToUninit (ab 0 + 0xc0#64) 8 ∗
     ptsToUninit (ab 0 + 0xc8#64) 8 ∗
     ptsToUninit (ab 0 + 0xd0#64) 8 ∗
     ptsToU64 (gp.nodePtr + ((BitVec.ofNat 64 gp.holeIdx - 1#64) <<< 3) + 0x278#64) .full leftSibPtr ∗
     ptsToU16 (leftSibPtr + 0x272#64) .full (BitVec.ofNat 16 lEs.length) ∗
     F_leftStay))) ?_
  prog_steps_block
  have hCtxPack :
      (ptsTo (ab 0 + 0xa0#64) .full (Val.encodeLE MemW.w64 (v64 gp.nodePtr)) ∗
       ptsTo (ab 0 + 0xa8#64) .full (Val.encodeLE MemW.w64 (v64 (BitVec.ofNat 64 (lowerInit.length + 2)))) ∗
       ptsTo (ab 0 + 0xb0#64) .full (Val.encodeLE MemW.w64 (v64 (BitVec.ofNat 64 gp.holeIdx - 1#64))) ∗
       ptsTo (ab 0 + 0xb8#64) .full (Val.encodeLE MemW.w64 (v64 leftSibPtr)) ∗
       ptsTo (ab 0 + 0xc0#64) .full (Val.encodeLE MemW.w64 (v64 (BitVec.ofNat 64 (lowerInit.length + 1)))) ∗
       ptsTo (ab 0 + 0xc8#64) .full (Val.encodeLE MemW.w64 (v64 fTop.nodePtr)) ∗
       ptsTo (ab 0 + 0xd0#64) .full (Val.encodeLE MemW.w64 (v64 (BitVec.ofNat 64 (lowerInit.length + 1))))) =
      BTreeBalancingCtxHdrAt (ab 0 + 0xa0#64) gp.nodePtr (lowerInit.length + 2) pLks.length
        leftSibPtr (lowerInit.length + 1) fTop.nodePtr (lowerInit.length + 1) := by
    rw [hGpHoleSub, ← hA0_8, ← hA0_16, ← hA0_24, ← hA0_32, ← hA0_40, ← hA0_48]
    rfl
  have hLCap11 : lEs.length ≤ 11 := hLCap
  have hCmpB21 : (!BitVec.ult (BitVec.ofNat 64 fTop.toPure.totalEntries +
        BitVec.zeroExtend 64 (BitVec.ofNat 16 lEs.length) + 1#64) 12#64) =
      decide (12 ≤ fTop.toPure.totalEntries + lEs.length + 1) := by
    rw [bv64_zext16 (by omega)]
    exact bv64_cmp_ge12 (by omega) hLCap11
  -- Put back gp edges & leftSibPtr raw slots
  have hPutBack :
      (ptsToU64 (gp.nodePtr + ((BitVec.ofNat 64 gp.holeIdx - 1#64) <<< 3) + 0x278#64) .full leftSibPtr ∗
       gpERest ∗
       ptsToU16 (leftSibPtr + 0x272#64) .full (BitVec.ofNat 16 lEs.length) ∗
       lRest) ⊢
      (BTreeRawEdgesSlotsAt btreeLayout24x32 gp.nodePtr
         (pLps ++ leftSibPtr :: fTop.nodePtr :: gp.rightChildPtrs) ∗
       BTreeRawNodeSlotsAt btreeLayout24x32 leftSibPtr lVals lKeys lEs.length) := by
    rw [hGpHoleSub, bv64_edge_addr gp.nodePtr hLIdx12]
    rw [btreeLayout24x32_edgePtr] at hGpEPut
    refine Entails.trans (Entails.of_eq (by sep_perm : _ =
      ((ptsToU64 (gp.nodePtr + BitVec.ofNat 64 (0x278 + 8 * pLks.length)) .full leftSibPtr ∗ gpERest) ∗
       (ptsToU16 (leftSibPtr + 0x272#64) .full (BitVec.ofNat 16 lEs.length) ∗ lRest)))) ?_
    exact sepConj_mono hGpEPut hLPut
  by_cases hGe12 : 12 ≤ lEs.length + fTop.toPure.totalEntries + 1
  · -- Branch B36: bulk_steal_left (count = 5 - curLen) -> B14
    have hTrue : (!BitVec.ult (BitVec.ofNat 64 fTop.toPure.totalEntries +
          BitVec.zeroExtend 64 (BitVec.ofNat 16 lEs.length) + 1#64) 12#64) = true := by
      rw [hCmpB21]; simp; omega
    prog_branch_true
    prog_steps_block
    -- Focus gp's sep slot & rRaw lengths
    have hpIdxLt : pLks.length < (pLks ++ sep :: gp.rightEntries).length := by simp
    let count := 5 - fTop.toPure.totalEntries
    have hLMin : BTREE_MIN_LEN ≤ lEs.length := by
      have hUpLen := hPure.2.2.2.2.2.2.2.2.2.2.1
      have hGpWf := (btreeZipper_lenWf_cons_iff gp.toPure (upperZ'.map BTreeZipPtrFrame.toPure)).mp (by simpa using hUpLen)
      have hmem : BTreeNode.internal lEs lCs ∈ gp.leftChildren := by rw [hpLcs]; simp
      have hwf := hGpWf.1.2.2.2.2.1 _ hmem
      rw [btreeLenWf_internal_iff] at hwf; exact hwf.1
    have hStB := btree24x32_steal_bounds hCurLe hLMin hLCap hGe12
    dsimp only at hStB
    have hCountGe1 : 1 ≤ count := hStB.1
    have hCountLeL : count ≤ lEs.length := hStB.2.2.1
    let F_stRest : SepProp :=
      rlkUpEpiFrame keyHeap valHeap ab handlePtr sretPtr leafPtr newLeafPtr idx leafL.length
        remK remV remKbs remVbs ∗
      ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
      ptsToU8 flagPtr .full flagByte ∗
      ptsToUninit (ab 0 + 0x30#64) 8 ∗
      ptsToUninit (ab 0 + 0x38#64) 8 ∗
      ptsToU64 (ab 0 + 0x40#64) .full (BitVec.ofNat 64 (lowerInit.length + 2)) ∗
      ptsToUninit (ab 0 + 0xd8#64) 56 ∗
      ptsToUninit (ab 0 + 0x110#64) 32 ∗
      BTreeParentHdrAt btreeLayout24x32 gp.nodePtr
        (zipHoleParent 0#64 upperZ') (zipHoleParentIdx none upperZ') ∗
      deallocOps.block gp.nodePtr 728 ∗
      HeapElemsOwn keyHeap pKeys ((pLks ++ sep :: gp.rightEntries).map Prod.fst) ∗
      HeapElemsOwn valHeap pVals ((pLks ++ sep :: gp.rightEntries).map Prod.snd) ∗
      BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap gp.nodePtr 0 pLps pLcs ∗
      BTreeParentHdrsAt btreeLayout24x32 gp.nodePtr (pLks.length + 2) gp.rightChildPtrs ∗
      BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap gp.rightChildPtrs gp.rightChildren ∗
      BTreeParentHdrAt btreeLayout24x32 leftSibPtr gp.nodePtr (some pLks.length) ∗
      deallocOps.block leftSibPtr 728 ∗
      HeapElemsOwn keyHeap lKeys (lEs.map Prod.fst) ∗
      HeapElemsOwn valHeap lVals (lEs.map Prod.snd) ∗
      BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap lEdges lCs ∗
      BTreeParentHdrAt btreeLayout24x32 fTop.nodePtr gp.nodePtr (some (pLks.length + 1)) ∗
      deallocOps.block fTop.nodePtr 728 ∗
      HeapElemsOwn keyHeap rKeys ((fTop.leftEntries ++ fTop.rightEntries).map Prod.fst) ∗
      HeapElemsOwn valHeap rVals ((fTop.leftEntries ++ fTop.rightEntries).map Prod.snd) ∗
      BTreeChildrenFocusBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap
        newLeafPtr leafL leafR lowerInit (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs)
        (fTop.leftChildren ++
          BTreeZipper.plug (lowerInit.map BTreeZipPtrFrame.toPure) (.leaf (leafL ++ leafR)) ::
          fTop.rightChildren) fTop.holeIdx ∗
      BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
        gp.nodePtr (zipHoleParent 0#64 upperZ') (zipHoleParentIdx none upperZ')
        rootPtr 0#64 none upperZ' ∗
      deallocOps.pool bCur
    -- Reassemble gp edges + left raw slots, then focus gp sep slot & split leftSibPtr parent hdrs
    refine Entails.trans (Entails.of_eq (by
      dsimp only [F_leftStay, F_stRest]
      rw [← hCtxPack]
      sep_perm : _ =
      ((ptsToU64 (gp.nodePtr + ((BitVec.ofNat 64 gp.holeIdx - 1#64) <<< 3) + 0x278#64) .full leftSibPtr ∗
        gpERest ∗
        ptsToU16 (leftSibPtr + 0x272#64) .full (BitVec.ofNat 16 lEs.length) ∗
        lRest) ∗
       (BTreeBalancingCtxHdrAt (ab 0 + 0xa0#64) gp.nodePtr (lowerInit.length + 2) pLks.length
          leftSibPtr (lowerInit.length + 1) fTop.nodePtr (lowerInit.length + 1) ∗
        BTreeRawNodeSlotsAt btreeLayout24x32 gp.nodePtr pVals pKeys (pLks ++ sep :: gp.rightEntries).length ∗
        BTreeRawNodeSlotsAt btreeLayout24x32 fTop.nodePtr rVals rKeys (fTop.leftEntries ++ fTop.rightEntries).length ∗
        BTreeRawEdgesSlotsAt btreeLayout24x32 leftSibPtr lEdges ∗
        BTreeRawEdgesSlotsAt btreeLayout24x32 fTop.nodePtr (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs) ∗
        BTreeParentHdrsAt btreeLayout24x32 leftSibPtr 0 lEdges ∗
        BTreeParentHdrsAt btreeLayout24x32 fTop.nodePtr 0 (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs) ∗
        F_stRest ∗ □ emp)))) ?_
    refine Entails.trans (sepConj_mono hPutBack Entails.rfl) ?_
    ipm enter as [[hGpE, hLRaw], hCtx, hGpRaw, hRRaw, hLE, hRE, hLHdrs, hRHdrs, hRest, hEmp]
    ipm have [exists gpSlotRest, [pure hGpSF, hSepK, hSepV, hGpSRest]] consuming hGpRaw by
      btreeRawNodeSlotsAt_24x32_focus_slot gp.nodePtr pVals pKeys
        (pLks ++ sep :: gp.rightEntries).length pLks.length hpIdxLt
    rcases hGpSF with ⟨_, _, _, hGpCap, hpKLen, _, hpVLen, _, hSepKLen, hSepVLen, hGpSPut⟩
    ipm have [exists rLenRest, [pure hRF, hRLen, hRRest]] consuming hRRaw by
      btreeRawNodeSlotsAt_24x32_focus_len fTop.nodePtr rVals rKeys
        (fTop.leftEntries ++ fTop.rightEntries).length
    rcases hRF with ⟨_, _, _, _, hrKLen, _, hrVLen, _, hRPut⟩
    ipm have hRRaw' consuming [hRLen, hRRest] by hRPut
    ipm exit
    let pSt : RlkBulkStealParam :=
      { ctxPtr := ab 0 + 0xa0#64
        parentPtr := gp.nodePtr
        leftEdgeIdx := pLks.length
        childH := lowerInit.length + 1
        leftPtr := leftSibPtr
        rightPtr := fTop.nodePtr
        sepK := pKeys.getD pLks.length []
        sepV := pVals.getD pLks.length []
        lVals := lVals, lKeys := lKeys, rVals := rVals, rKeys := rKeys
        lEdges := lEdges, rEdges := fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs
        count := count }
    have hLHdrsSplit := BTreeParentHdrsAt_split_at btreeLayout24x32 leftSibPtr 0 lEdges
      (i := lKeys.length - count + 1) (by omega)
    simp only [Nat.zero_add] at hLHdrsSplit
    have hSub5 : 5#64 - BitVec.ofNat 64 fTop.toPure.totalEntries = BitVec.ofNat 64 count :=
      bv64_sub_5 hCurLe
    apply rlk_call_bulkStealLeft pSt (F :=
      BTreeRawEdgesSlotsAt btreeLayout24x32 gp.nodePtr
        (pLps ++ leftSibPtr :: fTop.nodePtr :: gp.rightChildPtrs) ∗
      BTreeParentHdrsAt btreeLayout24x32 leftSibPtr 0 (lEdges.take (lKeys.length - count + 1)) ∗
      gpSlotRest ∗ F_stRest ∗ □ emp)
    · rfl
    · dsimp only [rlkBulkStealLeftPre, pSt]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hPrePure :
          True ∧
          5#64 - BitVec.ofNat 64 fTop.toPure.totalEntries = BitVec.ofNat 64 count ∧
          1 ≤ count ∧ count ≤ lKeys.length ∧
          rKeys.length + count ≤ BTREE_CAPACITY ∧ lKeys.length ≤ BTREE_CAPACITY ∧
          pLks.length < BTREE_CAPACITY ∧ lowerInit.length + 1 + 1 < 2 ^ 64 ∧
          (pKeys.getD pLks.length []).length = 24 ∧ (pVals.getD pLks.length []).length = 32 := by
        refine ⟨trivial, hSub5, hCountGe1, by omega, ?_, by omega, ?_, by omega, hSepKLen, hSepVLen⟩
        · change rKeys.length + count ≤ 11; omega
        · change pLks.length < 11; change (pLks ++ sep :: gp.rightEntries).length ≤ 11 at hGpCap
          simp at hGpCap; omega
      have hEdgesPure : lEdges.length = lKeys.length + 1 ∧
          (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs).length = rKeys.length + 1 := by
        omega
      rw [hLHdrsSplit, ← hLKLen, ← hrKLen]
      refine Entails.trans (Entails.of_eq (by
        sep_perm : _ =
        ((BTreeBalancingCtxHdrAt (ab 0 + 0xa0#64) gp.nodePtr (lowerInit.length + 2) pLks.length
            leftSibPtr (lowerInit.length + 1) fTop.nodePtr (lowerInit.length + 1) ∗
          ptsTo (btreeLayout24x32.keyPtr gp.nodePtr pLks.length) .full (pKeys.getD pLks.length []) ∗
          ptsTo (btreeLayout24x32.valPtr gp.nodePtr pLks.length) .full (pVals.getD pLks.length []) ∗
          BTreeRawNodeSlotsAt btreeLayout24x32 leftSibPtr lVals lKeys lKeys.length ∗
          BTreeRawNodeSlotsAt btreeLayout24x32 fTop.nodePtr rVals rKeys rKeys.length ∗
          BTreeRawEdgesSlotsAt btreeLayout24x32 leftSibPtr lEdges ∗
          BTreeRawEdgesSlotsAt btreeLayout24x32 fTop.nodePtr (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs) ∗
          BTreeParentHdrsAt btreeLayout24x32 leftSibPtr (lKeys.length - count + 1)
            (lEdges.drop (lKeys.length - count + 1)) ∗
          BTreeParentHdrsAt btreeLayout24x32 fTop.nodePtr 0 (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs)) ∗
         (BTreeRawEdgesSlotsAt btreeLayout24x32 gp.nodePtr
            (pLps ++ leftSibPtr :: fTop.nodePtr :: gp.rightChildPtrs) ∗
          BTreeParentHdrsAt btreeLayout24x32 leftSibPtr 0 (lEdges.take (lKeys.length - count + 1)) ∗
          gpSlotRest ∗ F_stRest ∗ □ emp)))) ?_
      refine sepConj_mono ?_ Entails.rfl
      refine pure_sepConj_intro_left hPrePure ?_
      refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))))
      exact pure_sepConj_intro_left hEdgesPure Entails.rfl
    -- Post bulk_steal_left -> jump B14
    prog_steps 1
    have hNewKLen : (lKeys.getD (lKeys.length - count) []).length = 24 := by
      have hi : lKeys.length - count < lKeys.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact hLKAll _ (List.getElem_mem hi)
    have hNewVLen : (lVals.getD (lKeys.length - count) []).length = 32 := by
      have hi : lKeys.length - count < lVals.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact hLVAll _ (List.getElem_mem hi)
    have hGpRawNew := hGpSPut (lKeys.getD (lKeys.length - count) []) (lVals.getD (lKeys.length - count) [])
      hNewKLen hNewVLen
    have hS30a :
        (ptsToUninit (ab 0 + 0x30#64) 8 ∗ ptsToUninit (ab 0 + 0x38#64) 8 ∗
         ptsToU64 (ab 0 + 0x40#64) .full (BitVec.ofNat 64 (lowerInit.length + 2))) ⊢
        |==> ptsToUninit (ab 0 + 0x30#64) 24 := by
      rw [ptsToUninit_24_split_3u64 (ab 0 + 0x30#64)]
      have a1 : ab 0 + 0x30#64 + 8#64 = ab 0 + 0x38#64 := by rw [BitVec.add_assoc]; rfl
      have a2 : ab 0 + 0x30#64 + 16#64 = ab 0 + 0x40#64 := by rw [BitVec.add_assoc]; rfl
      rw [a1, a2]
      ipm enter as [h1, h2, h3]
      ipm update h3' consuming h3 by ptsToU64_to_uninit (ab 0 + 0x40#64) _
      ipm update intro; ipm frame!
    refine Entails.trans ?_
      (rlk_up_to_b14 deallocOps keyHeap valHeap targets atom cfg ab
        handlePtr flagPtr sretPtr rootPtr leafPtr newLeafPtr leafEntries z idx leafL.length
        flagByte b0 remK remV remKbs remVbs
        (ptsToUninit (ab 0 + 0x30#64) 8 ∗ ptsToUninit (ab 0 + 0x38#64) 8 ∗
         ptsToU64 (ab 0 + 0x40#64) .full (BitVec.ofNat 64 (lowerInit.length + 2)))
        (BTreeBalancingCtxHdrAt (ab 0 + 0xa0#64) gp.nodePtr (lowerInit.length + 2) pLks.length
          leftSibPtr (lowerInit.length + 1) fTop.nodePtr (lowerInit.length + 1))
        (ptsToUninit (ab 0 + 0xd8#64) 56)
        hS30a (btreeBalancingCtxHdrAt_to_uninit _ _ _ _ _ _ _ _) (bupd_intro _)
        hget hk hv hal hbd)
    dsimp only [rlkBulkStealLeftPost, pSt]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hPostTree := btreeMap24x32_up_stealLeft_to_post deallocOps keyHeap valHeap
      flagPtr rootPtr newLeafPtr leftSibPtr midPtr leafEntries leafL leafR pLks lEs sep
      pLps lEdges pLcs lCs z lowerInit fTop gp upperZ' idx flagByte b0 bCur
      pVals pKeys lVals lKeys rVals rKeys hidx hLeafNe hLenZ hPure hFree hCurLe hGe12
      hpLks hpLps hpLcs hpLpsLen hpLcsLen hpRpsLen hpRcsLen htLpsLen htRpsLen
      hlEdgesLen hlCsLen hpKLen hpVLen hLKLen hLVLen hrKLen hrVLen
    dsimp only at hPostTree
    refine Entails.trans (Entails.of_eq (by
      dsimp only [F_stRest]; sep_perm : _ =
      (rlkUpEpiFrame keyHeap valHeap ab handlePtr sretPtr leafPtr newLeafPtr idx leafL.length
         remK remV remKbs remVbs ∗
       ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
       (ptsToUninit (ab 0 + 0x30#64) 8 ∗ ptsToUninit (ab 0 + 0x38#64) 8 ∗
        ptsToU64 (ab 0 + 0x40#64) .full (BitVec.ofNat 64 (lowerInit.length + 2))) ∗
       BTreeBalancingCtxHdrAt (ab 0 + 0xa0#64) gp.nodePtr (lowerInit.length + 2) pLks.length
         leftSibPtr (lowerInit.length + 1) fTop.nodePtr (lowerInit.length + 1) ∗
       ptsToUninit (ab 0 + 0xd8#64) 56 ∗
       ptsToUninit (ab 0 + 0x110#64) 32 ∗
       (((ptsTo (btreeLayout24x32.keyPtr gp.nodePtr pLks.length) .full (lKeys.getD (lKeys.length - count) []) ∗
         ptsTo (btreeLayout24x32.valPtr gp.nodePtr pLks.length) .full (lVals.getD (lKeys.length - count) []) ∗
         gpSlotRest) ∗
        (BTreeParentHdrAt btreeLayout24x32 gp.nodePtr
           (zipHoleParent 0#64 upperZ') (zipHoleParentIdx none upperZ') ∗
         deallocOps.block gp.nodePtr 728 ∗
         BTreeRawEdgesSlotsAt btreeLayout24x32 gp.nodePtr
           (pLps ++ leftSibPtr :: fTop.nodePtr :: gp.rightChildPtrs) ∗
         HeapElemsOwn keyHeap pKeys ((pLks ++ sep :: gp.rightEntries).map Prod.fst) ∗
         HeapElemsOwn valHeap pVals ((pLks ++ sep :: gp.rightEntries).map Prod.snd) ∗
         BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap gp.nodePtr 0 pLps pLcs ∗
         BTreeParentHdrsAt btreeLayout24x32 gp.nodePtr (pLks.length + 2) gp.rightChildPtrs ∗
         BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap gp.rightChildPtrs gp.rightChildren ∗
         BTreeParentHdrAt btreeLayout24x32 leftSibPtr gp.nodePtr (some pLks.length) ∗
         deallocOps.block leftSibPtr 728 ∗
         BTreeRawNodeSlotsAt btreeLayout24x32 leftSibPtr
           (bslNewLeft lVals count) (bslNewLeft lKeys count) (lKeys.length - count) ∗
         BTreeRawEdgesSlotsAt btreeLayout24x32 leftSibPtr (bslNewLeftEdges lEdges count) ∗
         HeapElemsOwn keyHeap lKeys (lEs.map Prod.fst) ∗
         HeapElemsOwn valHeap lVals (lEs.map Prod.snd) ∗
         BTreeParentHdrsAt btreeLayout24x32 leftSibPtr 0 (lEdges.take (lKeys.length - count + 1)) ∗
         BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap lEdges lCs ∗
         BTreeParentHdrAt btreeLayout24x32 fTop.nodePtr gp.nodePtr (some (pLks.length + 1)) ∗
         deallocOps.block fTop.nodePtr 728 ∗
         BTreeRawNodeSlotsAt btreeLayout24x32 fTop.nodePtr
           (bslNewRight lVals (pVals.getD pLks.length []) rVals count)
           (bslNewRight lKeys (pKeys.getD pLks.length []) rKeys count) (rKeys.length + count) ∗
         BTreeRawEdgesSlotsAt btreeLayout24x32 fTop.nodePtr
           (bslNewRightEdges lEdges (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs) count) ∗
         HeapElemsOwn keyHeap rKeys ((fTop.leftEntries ++ fTop.rightEntries).map Prod.fst) ∗
         HeapElemsOwn valHeap rVals ((fTop.leftEntries ++ fTop.rightEntries).map Prod.snd) ∗
         BTreeParentHdrsAt btreeLayout24x32 fTop.nodePtr 0
           (bslNewRightEdges lEdges (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs) count) ∗
         BTreeChildrenFocusBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap
           newLeafPtr leafL leafR lowerInit (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs)
           (fTop.leftChildren ++
             BTreeZipper.plug (lowerInit.map BTreeZipPtrFrame.toPure) (.leaf (leafL ++ leafR)) ::
             fTop.rightChildren) fTop.holeIdx ∗
         BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
           gp.nodePtr (zipHoleParent 0#64 upperZ') (zipHoleParentIdx none upperZ')
           rootPtr 0#64 none upperZ' ∗
         deallocOps.pool bCur ∗
         ptsToU8 flagPtr .full flagByte)) ∗ □ emp)))) ?_
    refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)))))
    refine Entails.trans (sepConj_elim_left _ _) ?_
    refine Entails.trans (sepConj_mono hGpRawNew Entails.rfl) ?_
    exact Entails.trans (Entails.of_eq (by sep_perm)) hPostTree
  · -- Branch B22 -> B23 -> B27 (inlined upward merge left!)
    have hLt12 : lEs.length + fTop.toPure.totalEntries + 1 < 12 := by omega
    have hFalseB21 : (!BitVec.ult (BitVec.ofNat 64 fTop.toPure.totalEntries +
          BitVec.zeroExtend 64 (BitVec.ofNat 16 lEs.length) + 1#64) 12#64) = false := by
      rw [hCmpB21]; simp; omega
    prog_branch_false
    -- B22: dead panic check lLen + 1 + curLen >= 12 is false
    prog_steps_block
    have hFalseB22 : (!BitVec.ult (BitVec.zeroExtend 64 (BitVec.ofNat 16 lEs.length) + 1#64 +
          BitVec.ofNat 64 fTop.toPure.totalEntries) 12#64) = false := by
      rw [bv64_zext16 (by omega), bv64_cmp_ge12_mid hLCap11 (by omega)]
      simp; omega
    prog_branch_false
    -- B23: str curLen, [ab 0 + 0x38], br B27
    conv => arg 1; dsimp only [F_leftStay]
    prog_steps_block
    -- Extract pKeys/pVals/rKeys lengths before calling rlk_up_merge_b27
    have hB27Args :
        [v64 (BitVec.zeroExtend 64 (BitVec.ofNat 16 lEs.length)),
         v64 (BitVec.ofNat 64 gp.holeIdx - 1#64),
         v64 fTop.nodePtr,
         v64 (ab 0 + 0x140#64),
         v64 gp.nodePtr,
         v64 leftSibPtr,
         v64 (BitVec.zeroExtend 64 (BitVec.ofNat 16 lEs.length) + 1#64 +
           BitVec.ofNat 64 fTop.toPure.totalEntries),
         v64 (BitVec.zeroExtend 64 (BitVec.ofNat 16 lEs.length) + 1#64)] =
        [v64 (BitVec.ofNat 64 lKeys.length),
         v64 (BitVec.ofNat 64 pLks.length),
         v64 fTop.nodePtr,
         v64 (ab 0 + 0x140#64),
         v64 gp.nodePtr,
         v64 leftSibPtr,
         v64 (BitVec.ofNat 64 (lKeys.length + 1 + (fTop.leftEntries ++ fTop.rightEntries).length)),
         v64 (BitVec.ofNat 64 (lKeys.length + 1))] := by
      rw [bv64_zext16 (by omega), hGpHoleSub, hLKLen, hCurEsLen]
      have h1 : BitVec.ofNat 64 lEs.length + 1#64 = BitVec.ofNat 64 (lEs.length + 1) :=
        bv64_add_one (by omega)
      have h2 : BitVec.ofNat 64 lEs.length + 1#64 + BitVec.ofNat 64 fTop.toPure.totalEntries =
          BitVec.ofNat 64 (lEs.length + 1 + fTop.toPure.totalEntries) := by
        rw [h1]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; omega
      rw [h2, h1]
    -- Put back gp edges & left raw slots and extract lengths of pKeys, pVals, rKeys
    refine Entails.trans (Entails.of_eq (by
      rw [← hCtxPack]
      sep_perm : _ =
      ((ptsToU64 (gp.nodePtr + ((BitVec.ofNat 64 gp.holeIdx - 1#64) <<< 3) + 0x278#64) .full leftSibPtr ∗
        gpERest ∗
        ptsToU16 (leftSibPtr + 0x272#64) .full (BitVec.ofNat 16 lEs.length) ∗
        lRest) ∗
       (BTreeRawNodeSlotsAt btreeLayout24x32 gp.nodePtr pVals pKeys (pLks ++ sep :: gp.rightEntries).length ∗
        BTreeRawNodeSlotsAt btreeLayout24x32 fTop.nodePtr rVals rKeys (fTop.leftEntries ++ fTop.rightEntries).length ∗
        ptsTo (ab 0 + 0x38#64) .full (Val.encodeLE MemW.w64 (v64 (BitVec.ofNat 64 fTop.toPure.totalEntries))) ∗
        BTreeBalancingCtxHdrAt (ab 0 + 0xa0#64) gp.nodePtr (lowerInit.length + 2) pLks.length
          leftSibPtr (lowerInit.length + 1) fTop.nodePtr (lowerInit.length + 1) ∗
        rlkUpEpiFrame keyHeap valHeap ab handlePtr sretPtr leafPtr newLeafPtr idx leafL.length
          remK remV remKbs remVbs ∗
        ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
        ptsToU8 flagPtr .full flagByte ∗
        ptsToUninit (ab 0 + 0x30#64) 8 ∗
        ptsToU64 (ab 0 + 0x40#64) .full (BitVec.ofNat 64 (lowerInit.length + 2)) ∗
        ptsToUninit (ab 0 + 0xd8#64) 56 ∗
        ptsToUninit (ab 0 + 0x110#64) 32 ∗
        BTreeParentHdrAt btreeLayout24x32 gp.nodePtr
          (zipHoleParent 0#64 upperZ') (zipHoleParentIdx none upperZ') ∗
        deallocOps.block gp.nodePtr 728 ∗
        HeapElemsOwn keyHeap pKeys ((pLks ++ sep :: gp.rightEntries).map Prod.fst) ∗
        HeapElemsOwn valHeap pVals ((pLks ++ sep :: gp.rightEntries).map Prod.snd) ∗
        BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap gp.nodePtr 0 pLps pLcs ∗
        BTreeParentHdrsAt btreeLayout24x32 gp.nodePtr (pLks.length + 2) gp.rightChildPtrs ∗
        BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap gp.rightChildPtrs gp.rightChildren ∗
        BTreeParentHdrAt btreeLayout24x32 leftSibPtr gp.nodePtr (some pLks.length) ∗
        deallocOps.block leftSibPtr 728 ∗
        BTreeRawEdgesSlotsAt btreeLayout24x32 leftSibPtr lEdges ∗
        HeapElemsOwn keyHeap lKeys (lEs.map Prod.fst) ∗
        HeapElemsOwn valHeap lVals (lEs.map Prod.snd) ∗
        BTreeParentHdrsAt btreeLayout24x32 leftSibPtr 0 lEdges ∗
        BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap lEdges lCs ∗
        BTreeParentHdrAt btreeLayout24x32 fTop.nodePtr gp.nodePtr (some (pLks.length + 1)) ∗
        deallocOps.block fTop.nodePtr 728 ∗
        BTreeRawEdgesSlotsAt btreeLayout24x32 fTop.nodePtr (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs) ∗
        HeapElemsOwn keyHeap rKeys ((fTop.leftEntries ++ fTop.rightEntries).map Prod.fst) ∗
        HeapElemsOwn valHeap rVals ((fTop.leftEntries ++ fTop.rightEntries).map Prod.snd) ∗
        BTreeParentHdrsAt btreeLayout24x32 fTop.nodePtr 0 (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs) ∗
        BTreeChildrenFocusBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap
          newLeafPtr leafL leafR lowerInit (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs)
          (fTop.leftChildren ++
            BTreeZipper.plug (lowerInit.map BTreeZipPtrFrame.toPure) (.leaf (leafL ++ leafR)) ::
            fTop.rightChildren) fTop.holeIdx ∗
        BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
          gp.nodePtr (zipHoleParent 0#64 upperZ') (zipHoleParentIdx none upperZ')
          rootPtr 0#64 none upperZ' ∗
        deallocOps.pool bCur ∗ □ emp)))) ?_
    refine Entails.trans (sepConj_mono hPutBack Entails.rfl) ?_
    ipm enter as [[hGpE, hLRaw], hGpRaw, hRRaw, hSp38, hCtx, hRest]
    ipm have [exists gpLRest, [pure hGpLF, hGpLen', hGpLRest]] consuming hGpRaw by
      btreeRawNodeSlotsAt_24x32_focus_len gp.nodePtr pVals pKeys (pLks ++ sep :: gp.rightEntries).length
    rcases hGpLF with ⟨_, _, _, _, hpKLen, _, hpVLen, _, hGpLPut⟩
    ipm have hGpRaw' consuming [hGpLen', hGpLRest] by hGpLPut
    ipm have [exists rLRest, [pure hRLF, hRLen', hRLRest]] consuming hRRaw by
      btreeRawNodeSlotsAt_24x32_focus_len fTop.nodePtr rVals rKeys (fTop.leftEntries ++ fTop.rightEntries).length
    rcases hRLF with ⟨_, _, _, _, hrKLen, _, hrVLen, _, hRLPut⟩
    ipm have hRRaw' consuming [hRLen', hRLRest] by hRLPut
    ipm exit
    let pEdges := pLps ++ leftSibPtr :: fTop.nodePtr :: gp.rightChildPtrs
    let curEdges := fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs
    have hpDrop : pEdges.drop (pLks.length + 2) = gp.rightChildPtrs := by
      dsimp only [pEdges]
      rw [List.drop_append, hpLpsLen]; simp; omega
    let F_b27 : SepProp :=
      BTreeBalancingCtxHdrAt (ab 0 + 0xa0#64) gp.nodePtr (lowerInit.length + 2) pLks.length
        leftSibPtr (lowerInit.length + 1) fTop.nodePtr (lowerInit.length + 1) ∗
      rlkUpEpiFrame keyHeap valHeap ab handlePtr sretPtr leafPtr newLeafPtr idx leafL.length
        remK remV remKbs remVbs ∗
      ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
      ptsToU8 flagPtr .full flagByte ∗
      ptsToUninit (ab 0 + 0xd8#64) 56 ∗
      BTreeParentHdrAt btreeLayout24x32 gp.nodePtr
        (zipHoleParent 0#64 upperZ') (zipHoleParentIdx none upperZ') ∗
      deallocOps.block gp.nodePtr 728 ∗
      HeapElemsOwn keyHeap pKeys ((pLks ++ sep :: gp.rightEntries).map Prod.fst) ∗
      HeapElemsOwn valHeap pVals ((pLks ++ sep :: gp.rightEntries).map Prod.snd) ∗
      BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap gp.nodePtr 0 pLps pLcs ∗
      BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap gp.rightChildPtrs gp.rightChildren ∗
      BTreeParentHdrAt btreeLayout24x32 leftSibPtr gp.nodePtr (some pLks.length) ∗
      deallocOps.block leftSibPtr 728 ∗
      HeapElemsOwn keyHeap lKeys (lEs.map Prod.fst) ∗
      HeapElemsOwn valHeap lVals (lEs.map Prod.snd) ∗
      BTreeParentHdrsAt btreeLayout24x32 leftSibPtr 0 lEdges ∗
      BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap lEdges lCs ∗
      HeapElemsOwn keyHeap rKeys ((fTop.leftEntries ++ fTop.rightEntries).map Prod.fst) ∗
      HeapElemsOwn valHeap rVals ((fTop.leftEntries ++ fTop.rightEntries).map Prod.snd) ∗
      BTreeChildrenFocusBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap
        newLeafPtr leafL leafR lowerInit curEdges
        (fTop.leftChildren ++
          BTreeZipper.plug (lowerInit.map BTreeZipPtrFrame.toPure) (.leaf (leafL ++ leafR)) ::
          fTop.rightChildren) fTop.holeIdx ∗
      BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
        gp.nodePtr (zipHoleParent 0#64 upperZ') (zipHoleParentIdx none upperZ')
        rootPtr 0#64 none upperZ'
    have hB27 := rlk_up_merge_b27 deallocOps targets atom cfg ab
      (fun rets => ⌜rets = []⌝ ∗ BTreeMap24x32RemovePostKV deallocOps keyHeap valHeap
          handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z idx flagByte b0 ∗
        |==> allocaRes btreeMap24x32RemoveLeafKv_l2.allocas ab)
      gp.nodePtr leftSibPtr fTop.nodePtr pLks.length (lowerInit.length + 2)
      pVals pKeys lVals lKeys rVals rKeys pEdges lEdges curEdges bCur F_b27
      (by rw [hpKLen]; simp)
      (by change lKeys.length + 1 + rKeys.length ≤ 11; omega)
      (by omega) hCurH_lt
      (by dsimp only [pEdges]; rw [hpKLen]; exact hpEdgesLen)
      (by omega)
      (by dsimp only [curEdges]; omega)
      (fun bNext newGpLen hDeallocStep hNewGpLen => by
        let fMerged : BTreeZipPtrFrame K V :=
          { nodePtr := leftSibPtr
            leftEntries := lEs ++ sep :: fTop.leftEntries, rightEntries := fTop.rightEntries
            leftChildPtrs := lEdges ++ fTop.leftChildPtrs, rightChildPtrs := fTop.rightChildPtrs
            leftChildren := lCs ++ fTop.leftChildren, rightChildren := fTop.rightChildren }
        let fGp' : BTreeZipPtrFrame K V :=
          { nodePtr := gp.nodePtr, leftEntries := pLks, rightEntries := gp.rightEntries,
            leftChildPtrs := pLps, rightChildPtrs := gp.rightChildPtrs,
            leftChildren := pLcs, rightChildren := gp.rightChildren }
        have hGpTotEq : fGp'.toPure.totalEntries = newGpLen := by
          simp only [fGp', BTreeZipPtrFrame.toPure, BTreeZipFrame.totalEntries]
          rw [hNewGpLen, hpKLen]; simp
        have hUpInv := btreeMap24x32_up_mergeLeft_to_upLoop deallocOps keyHeap valHeap
          rootPtr newLeafPtr leftSibPtr midPtr leafEntries leafL leafR pLks lEs sep
          pLps lEdges pLcs lCs z lowerInit fTop gp upperZ' idx b0 bCur bNext
          pVals pKeys lVals lKeys rVals rKeys hLeafNe hPure hFree hDeallocStep hCurLe hLt12
          hpLks hpLps hpLcs hpLpsLen hpLcsLen hpRpsLen hpRcsLen htLpsLen htRpsLen
          hlEdgesLen hlCsLen hpKLen hpVLen hLKLen hLVLen hrKLen
        dsimp only at hUpInv
        split
        · rename_i hGt4
          refine Entails.trans ?_
            (rlk_up_to_b14 deallocOps keyHeap valHeap targets atom cfg ab
              handlePtr flagPtr sretPtr rootPtr leafPtr newLeafPtr leafEntries z idx leafL.length
              flagByte b0 remK remV remKbs remVbs
              (ptsToUninit (ab 0 + 0x30#64) 24)
              (BTreeBalancingCtxHdrAt (ab 0 + 0xa0#64) gp.nodePtr (lowerInit.length + 2) pLks.length
                leftSibPtr (lowerInit.length + 1) fTop.nodePtr (lowerInit.length + 1))
              (ptsToUninit (ab 0 + 0xd8#64) 56)
              (bupd_intro _) (btreeBalancingCtxHdrAt_to_uninit _ _ _ _ _ _ _ _) (bupd_intro _)
              hget hk hv hal hbd)
          refine Entails.trans (Entails.of_eq (by
            dsimp only [F_b27, pEdges, curEdges]; sep_perm : _ =
            (rlkUpEpiFrame keyHeap valHeap ab handlePtr sretPtr leafPtr newLeafPtr idx leafL.length
               remK remV remKbs remVbs ∗
             ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
             ptsToUninit (ab 0 + 0x30#64) 24 ∗
             BTreeBalancingCtxHdrAt (ab 0 + 0xa0#64) gp.nodePtr (lowerInit.length + 2) pLks.length
               leftSibPtr (lowerInit.length + 1) fTop.nodePtr (lowerInit.length + 1) ∗
             ptsToUninit (ab 0 + 0xd8#64) 56 ∗
             ptsToUninit (ab 0 + 0x110#64) 32 ∗
             ((BTreeParentHdrAt btreeLayout24x32 gp.nodePtr
                 (zipHoleParent 0#64 upperZ') (zipHoleParentIdx none upperZ') ∗
               deallocOps.block gp.nodePtr 728 ∗
               BTreeRawNodeSlotsAt btreeLayout24x32 gp.nodePtr
                 (mtNewParent pVals pLks.length) (mtNewParent pKeys pLks.length) (pKeys.length - 1) ∗
               BTreeRawEdgesSlotsAt btreeLayout24x32 gp.nodePtr (mtNewParentEdges pEdges pLks.length) ∗
               HeapElemsOwn keyHeap pKeys ((pLks ++ sep :: gp.rightEntries).map Prod.fst) ∗
               HeapElemsOwn valHeap pVals ((pLks ++ sep :: gp.rightEntries).map Prod.snd) ∗
               BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap gp.nodePtr 0 pLps pLcs ∗
               BTreeParentHdrsAt btreeLayout24x32 gp.nodePtr (pLks.length + 1) (pEdges.drop (pLks.length + 2)) ∗
               BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap gp.rightChildPtrs gp.rightChildren ∗
               BTreeParentHdrAt btreeLayout24x32 leftSibPtr gp.nodePtr (some pLks.length) ∗
               deallocOps.block leftSibPtr 728 ∗
               BTreeRawNodeSlotsAt btreeLayout24x32 leftSibPtr
                 (mtNewLeft lVals (pVals.getD pLks.length []) rVals)
                 (mtNewLeft lKeys (pKeys.getD pLks.length []) rKeys) (lKeys.length + 1 + rKeys.length) ∗
               BTreeRawEdgesSlotsAt btreeLayout24x32 leftSibPtr (mtNewLeftEdges lEdges curEdges) ∗
               HeapElemsOwn keyHeap lKeys (lEs.map Prod.fst) ∗
               HeapElemsOwn valHeap lVals (lEs.map Prod.snd) ∗
               BTreeParentHdrsAt btreeLayout24x32 leftSibPtr 0 lEdges ∗
               BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap lEdges lCs ∗
               HeapElemsOwn keyHeap rKeys ((fTop.leftEntries ++ fTop.rightEntries).map Prod.fst) ∗
               HeapElemsOwn valHeap rVals ((fTop.leftEntries ++ fTop.rightEntries).map Prod.snd) ∗
               BTreeParentHdrsAt btreeLayout24x32 leftSibPtr (lKeys.length + 1) curEdges ∗
               BTreeChildrenFocusBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap
                 newLeafPtr leafL leafR lowerInit curEdges
                 (fTop.leftChildren ++
                   BTreeZipper.plug (lowerInit.map BTreeZipPtrFrame.toPure) (.leaf (leafL ++ leafR)) ::
                   fTop.rightChildren) fTop.holeIdx ∗
               BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
                 gp.nodePtr (zipHoleParent 0#64 upperZ') (zipHoleParentIdx none upperZ')
                 rootPtr 0#64 none upperZ' ∗
               deallocOps.pool bNext) ∗
              ptsToU8 flagPtr .full flagByte)))) ?_
          refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
            (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)))))
          refine Entails.trans (sepConj_mono hUpInv Entails.rfl) ?_
          exact btreeMap24x32UpLoopInv_exit_ge_min deallocOps keyHeap valHeap flagPtr rootPtr
            leafEntries z idx flagByte b0 newLeafPtr leafL leafR (lowerInit ++ [fMerged]) fGp'
            upperZ' bNext hidx hLenZ (by change 5 ≤ fGp'.toPure.totalEntries; omega)
        · rename_i hLe4
          have hIH := hNext (lowerInit ++ [fMerged]) fGp' bNext
            (BTreeBalancingCtxHdrAt (ab 0 + 0xa0#64) gp.nodePtr (lowerInit.length + 2) pLks.length
              leftSibPtr (lowerInit.length + 1) fTop.nodePtr (lowerInit.length + 1))
            (ptsToUninit (ab 0 + 0xd8#64) 56)
            (by omega) (btreeBalancingCtxHdrAt_to_uninit _ _ _ _ _ _ _ _) (bupd_intro _)
          have hLenCons : (lowerInit ++ [fMerged]).length + 1 = lowerInit.length + 2 := by simp
          rw [hGpTotEq, hLenCons] at hIH
          refine Entails.trans ?_ hIH
          refine Entails.trans (Entails.of_eq (by
            dsimp only [F_b27, pEdges, curEdges]; sep_perm : _ =
            (rlkUpEpiFrame keyHeap valHeap ab handlePtr sretPtr leafPtr newLeafPtr idx leafL.length
               remK remV remKbs remVbs ∗
             ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
             ptsToU8 flagPtr .full flagByte ∗
             ptsToUninit (ab 0 + 0x30#64) 24 ∗
             BTreeBalancingCtxHdrAt (ab 0 + 0xa0#64) gp.nodePtr (lowerInit.length + 2) pLks.length
               leftSibPtr (lowerInit.length + 1) fTop.nodePtr (lowerInit.length + 1) ∗
             ptsToUninit (ab 0 + 0xd8#64) 56 ∗
             ptsToUninit (ab 0 + 0x110#64) 32 ∗
             (BTreeParentHdrAt btreeLayout24x32 gp.nodePtr
                (zipHoleParent 0#64 upperZ') (zipHoleParentIdx none upperZ') ∗
              deallocOps.block gp.nodePtr 728 ∗
              BTreeRawNodeSlotsAt btreeLayout24x32 gp.nodePtr
                (mtNewParent pVals pLks.length) (mtNewParent pKeys pLks.length) (pKeys.length - 1) ∗
              BTreeRawEdgesSlotsAt btreeLayout24x32 gp.nodePtr (mtNewParentEdges pEdges pLks.length) ∗
              HeapElemsOwn keyHeap pKeys ((pLks ++ sep :: gp.rightEntries).map Prod.fst) ∗
              HeapElemsOwn valHeap pVals ((pLks ++ sep :: gp.rightEntries).map Prod.snd) ∗
              BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap gp.nodePtr 0 pLps pLcs ∗
              BTreeParentHdrsAt btreeLayout24x32 gp.nodePtr (pLks.length + 1) (pEdges.drop (pLks.length + 2)) ∗
              BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap gp.rightChildPtrs gp.rightChildren ∗
              BTreeParentHdrAt btreeLayout24x32 leftSibPtr gp.nodePtr (some pLks.length) ∗
              deallocOps.block leftSibPtr 728 ∗
              BTreeRawNodeSlotsAt btreeLayout24x32 leftSibPtr
                (mtNewLeft lVals (pVals.getD pLks.length []) rVals)
                (mtNewLeft lKeys (pKeys.getD pLks.length []) rKeys) (lKeys.length + 1 + rKeys.length) ∗
              BTreeRawEdgesSlotsAt btreeLayout24x32 leftSibPtr (mtNewLeftEdges lEdges curEdges) ∗
              HeapElemsOwn keyHeap lKeys (lEs.map Prod.fst) ∗
              HeapElemsOwn valHeap lVals (lEs.map Prod.snd) ∗
              BTreeParentHdrsAt btreeLayout24x32 leftSibPtr 0 lEdges ∗
              BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap lEdges lCs ∗
              HeapElemsOwn keyHeap rKeys ((fTop.leftEntries ++ fTop.rightEntries).map Prod.fst) ∗
              HeapElemsOwn valHeap rVals ((fTop.leftEntries ++ fTop.rightEntries).map Prod.snd) ∗
              BTreeParentHdrsAt btreeLayout24x32 leftSibPtr (lKeys.length + 1) curEdges ∗
              BTreeChildrenFocusBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap
                newLeafPtr leafL leafR lowerInit curEdges
                (fTop.leftChildren ++
                  BTreeZipper.plug (lowerInit.map BTreeZipPtrFrame.toPure) (.leaf (leafL ++ leafR)) ::
                  fTop.rightChildren) fTop.holeIdx ∗
              BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
                gp.nodePtr (zipHoleParent 0#64 upperZ') (zipHoleParentIdx none upperZ')
                rootPtr 0#64 none upperZ' ∗
              deallocOps.pool bNext)))) ?_
          exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
            (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
              (sepConj_mono Entails.rfl hUpInv)))))))
    conv => arg 2; rw [hB27Args, ← hrKLen]
    refine Entails.trans ?_ hB27
    rw [ptsTo_w64_v64, hpDrop, ← hpKLen, ← hLKLen, ← hCurEsLen, ← hrKLen]
    refine Entails.trans (Entails.of_eq (by
      dsimp only [F_b27, pEdges, curEdges]; sep_perm : _ =
      (((deallocOps.pool bCur ∗
        BTreeRawNodeSlotsAt btreeLayout24x32 gp.nodePtr pVals pKeys pKeys.length ∗
        BTreeRawEdgesSlotsAt btreeLayout24x32 gp.nodePtr pEdges ∗
        BTreeParentHdrsAt btreeLayout24x32 gp.nodePtr (pLks.length + 2) gp.rightChildPtrs ∗
        BTreeRawNodeSlotsAt btreeLayout24x32 leftSibPtr lVals lKeys lKeys.length ∗
        BTreeRawEdgesSlotsAt btreeLayout24x32 leftSibPtr lEdges ∗
        BTreeRawNodeSlotsAt btreeLayout24x32 fTop.nodePtr rVals rKeys rKeys.length ∗
        BTreeRawEdgesSlotsAt btreeLayout24x32 fTop.nodePtr curEdges ∗
        BTreeParentHdrAt btreeLayout24x32 fTop.nodePtr gp.nodePtr (some (pLks.length + 1)) ∗
        BTreeParentHdrsAt btreeLayout24x32 fTop.nodePtr 0 curEdges ∗
        deallocOps.block fTop.nodePtr 728 ∗
        ptsToUninit (ab 0 + 0x30#64) 8 ∗
        ptsToU64 (ab 0 + 0x38#64) .full (BitVec.ofNat 64 rKeys.length) ∗
        ptsToU64 (ab 0 + 0x40#64) .full (BitVec.ofNat 64 (lowerInit.length + 2)) ∗
        ptsToUninit (ab 0 + 0x110#64) 32 ∗ F_b27) ∗ □ emp) ∗ □ emp))) ?_
    exact Entails.trans (sepConj_elim_left _ _) (sepConj_elim_left _ _)

private theorem rlk_up_right_b24 {K V B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (targets : BTreeRemoveLeafKvTargets) (atom : CodeAtom)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (handlePtr flagPtr sretPtr rootPtr leafPtr newLeafPtr : BitVec 64)
    (leafEntries : List (K × V)) (z : List (BTreeZipPtrFrame K V))
    (idx : Nat) (flagByte : BitVec 8) (b0 : B)
    (remK : K) (remV : V) (remKbs remVbs : List (BitVec 8))
    (leafL leafR : List (K × V))
    (lowerInit : List (BTreeZipPtrFrame K V))
    (fTop gp : BTreeZipPtrFrame K V)
    (upperZ' : List (BTreeZipPtrFrame K V)) (bCur : B)
    (hidx : idx < leafEntries.length)
    (hget : leafEntries[idx]? = some (remK, remV))
    (hLenZ : BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure))
    (hzLt : z.length + 1 < 2 ^ 64)
    (hk : remKbs.length = 24) (hv : remVbs.length = 32)
    (hal : (ab 0).toNat % 16 = 0) (hbd : (ab 0).toNat + 320 ≤ 2 ^ 64)
    (hCurLe : fTop.toPure.totalEntries ≤ 4)
    (hHoleZero : gp.holeIdx = 0)
    (hNext : ∀ (lowerInit' : List (BTreeZipPtrFrame K V)) (fTop' : BTreeZipPtrFrame K V)
        (bNext : B) (S_ctxL' S_ctxR' : SepProp),
        fTop'.toPure.totalEntries ≤ 4 →
        (S_ctxL' ⊢ |==> ptsToUninit (ab 0 + 0xa0#64) 56) →
        (S_ctxR' ⊢ |==> ptsToUninit (ab 0 + 0xd8#64) 56) →
        (rlkUpEpiFrame keyHeap valHeap ab handlePtr sretPtr leafPtr newLeafPtr idx leafL.length
           remK remV remKbs remVbs ∗
         ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
         ptsToU8 flagPtr .full flagByte ∗
         ptsToUninit (ab 0 + 0x30#64) 24 ∗
         S_ctxL' ∗ S_ctxR' ∗ ptsToUninit (ab 0 + 0x110#64) 32 ∗
         BTreeMap24x32UpLoopInv deallocOps keyHeap valHeap rootPtr leafEntries z idx b0
           newLeafPtr leafL leafR lowerInit' fTop' upperZ' bNext) ⊢
          rlkWpBlk deallocOps targets atom cfg ab
            (fun rets => ⌜rets = []⌝ ∗ BTreeMap24x32RemovePostKV deallocOps keyHeap valHeap
                handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z idx flagByte b0 ∗
              |==> allocaRes btreeMap24x32RemoveLeafKv_l2.allocas ab)
            19
            [v64 (BitVec.ofNat 64 fTop'.toPure.totalEntries),
             v64 fTop'.nodePtr,
             v64 (ab 0 + 0x140#64),
             v64 (BitVec.ofNat 64 (lowerInit'.length + 1))]) :
    (rlkUpEpiFrame keyHeap valHeap ab handlePtr sretPtr leafPtr newLeafPtr idx leafL.length
       remK remV remKbs remVbs ∗
     ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
     ptsToU8 flagPtr .full flagByte ∗
     ptsToUninit (ab 0 + 0x30#64) 8 ∗
     ptsToUninit (ab 0 + 0x38#64) 8 ∗
     ptsToU64 (ab 0 + 0x40#64) .full (BitVec.ofNat 64 (lowerInit.length + 2)) ∗
     ptsToUninit (ab 0 + 0xa0#64) 56 ∗
     ptsToUninit (ab 0 + 0xd8#64) 56 ∗
     ptsToUninit (ab 0 + 0x110#64) 32 ∗
     BTreeMap24x32UpLoopInv deallocOps keyHeap valHeap rootPtr leafEntries z idx b0
       newLeafPtr leafL leafR lowerInit fTop (gp :: upperZ') bCur) ⊢
      rlkWpBlk deallocOps targets atom cfg ab
        (fun rets => ⌜rets = []⌝ ∗ BTreeMap24x32RemovePostKV deallocOps keyHeap valHeap
            handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z idx flagByte b0 ∗
          |==> allocaRes btreeMap24x32RemoveLeafKv_l2.allocas ab)
        24
        [v64 (BitVec.ofNat 64 fTop.toPure.totalEntries),
         v64 fTop.nodePtr,
         v64 (ab 0 + 0x140#64),
         v64 (BitVec.ofNat 64 (lowerInit.length + 1)),
         v64 (BitVec.ofNat 64 (lowerInit.length + 2)),
         v64 gp.nodePtr] := by
  ipm enter as [hEpi, hFlagPtr, hFlag, hSp30, hSp38, hSp40, hCtxL, hCtxR, hSp110, hInv]
  ipm have [exists sep, exists pRks, exists rightSibPtr, exists pRps,
            exists rEs, exists rCs, exists pRcs, exists midPtr,
            exists pVals, exists pKeys, exists lVals, exists lKeys, exists rVals, exists rKeys,
            exists rEdges,
            [pure hOpen, hGpHdr, hGpBlk, hGpRaw, hGpEdges, hGpKH, hGpVH,
             hGpRHdrs, hGpRBody,
             hCurHdr, hCurBlk, hCurRaw, hCurEdges, hCurKH, hCurVH, hCurHdrs, hCurBody,
             hRHdr, hRBlk, hRRaw, hREdges, hRKH, hRVH, hRHdrs, hRBody,
             hZipSeg, hPool]] consuming hInv by
    btreeMap24x32_up_right_open deallocOps keyHeap valHeap rootPtr leafEntries z idx b0
      newLeafPtr leafL leafR lowerInit fTop gp upperZ' bCur hHoleZero
  rcases hOpen with
    ⟨hLeafNe, hPure, hFree, hleNil, hlpNil, hlcNil, hre, hrp, hrc,
     hpRpsLen, hpRcsLen, htLpsLen, htLcsLen, htRpsLen, htRcsLen,
     hrEdgesLen, hrCsLen, hCurEdgesLen, hpEdgesLen, hpEdgeCur, hpEdgeRight,
     hCurNe, hRightSibNe⟩
  have hCurEsLen : (fTop.leftEntries ++ fTop.rightEntries).length = fTop.toPure.totalEntries := by
    simp [BTreeZipPtrFrame.toPure, BTreeZipFrame.totalEntries]
  have hCurH_lt : lowerInit.length + 2 < 2 ^ 64 := by
    have hL := hPure.1; simp at hL; omega
  -- Focus gp's len for B24 cbz check
  ipm have [exists gpLRest, [pure hGpLFoc, hGpLen, hGpLRest]] consuming hGpRaw by
    btreeRawNodeSlotsAt_24x32_focus_len gp.nodePtr pVals pKeys (sep :: pRks).length
  rcases hGpLFoc with ⟨_, _, _, hGpCap, hpKLen, _, hpVLen, _, hGpLPut⟩
  -- Focus gp's edge 1 (rightSibPtr) and rightSibPtr's len for B25
  ipm have [exists gpERest, [pure hGpEFoc, hGpESlot, hGpERest]] consuming hGpEdges by
    btreeRawEdgesSlotsAt_24x32_focus_edge gp.nodePtr (fTop.nodePtr :: rightSibPtr :: pRps) 1 (by simp)
  rcases hGpEFoc with ⟨_, _, hGpEPut⟩
  ipm have [exists rRest, [pure hRFoc, hRLen, hRRest]] consuming hRRaw by
    btreeRawNodeSlotsAt_24x32_focus_len rightSibPtr rVals rKeys rEs.length
  rcases hRFoc with ⟨_, _, _, hRCap, hrKLen, hrKAll, hrVLen, hrVAll, hRPut⟩
  ipm exit
  have hEdge1Addr : btreeLayout24x32.edgePtr gp.nodePtr 1 = gp.nodePtr + 0x280#64 := rfl
  have hEdge1Get : (fTop.nodePtr :: rightSibPtr :: pRps)[1]'(by simp) = rightSibPtr := rfl
  rw [hEdge1Addr, hEdge1Get] at hGpEPut
  conv => arg 1; rw [hEdge1Addr, hEdge1Get]
  -- Step B24: ldrh w10, [x27, #0x272]; cbz w10
  prog_steps_block
  have hGpLenNe0 : (BitVec.zeroExtend 32 (BitVec.ofNat 16 (sep :: pRks).length) == 0#32) = false := by
    match h : (sep :: pRks).length with
    | 0 => simp at h
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => decide
    | _ + 12 => change (sep :: pRks).length ≤ 11 at hGpCap; omega
  prog_branch_false
  -- Prepare [ab 0 + 0xd8..0x110) as 7 uninit u64s for B25
  let F_rightStay : SepProp :=
    rlkUpEpiFrame keyHeap valHeap ab handlePtr sretPtr leafPtr newLeafPtr idx leafL.length
      remK remV remKbs remVbs ∗
    ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
    ptsToU8 flagPtr .full flagByte ∗
    ptsToUninit (ab 0 + 0x30#64) 8 ∗
    ptsToUninit (ab 0 + 0x38#64) 8 ∗
    ptsToU64 (ab 0 + 0x40#64) .full (BitVec.ofNat 64 (lowerInit.length + 2)) ∗
    ptsToUninit (ab 0 + 0xa0#64) 56 ∗
    ptsToUninit (ab 0 + 0x110#64) 32 ∗
    BTreeParentHdrAt btreeLayout24x32 gp.nodePtr
      (zipHoleParent 0#64 upperZ') (zipHoleParentIdx none upperZ') ∗
    deallocOps.block gp.nodePtr 728 ∗
    ptsToU16 (gp.nodePtr + 0x272#64) .full (BitVec.ofNat 16 (sep :: pRks).length) ∗
    gpLRest ∗
    HeapElemsOwn keyHeap pKeys ((sep :: pRks).map Prod.fst) ∗
    HeapElemsOwn valHeap pVals ((sep :: pRks).map Prod.snd) ∗
    BTreeParentHdrsAt btreeLayout24x32 gp.nodePtr 2 pRps ∗
    BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap pRps pRcs ∗
    BTreeParentHdrAt btreeLayout24x32 fTop.nodePtr gp.nodePtr (some 0) ∗
    deallocOps.block fTop.nodePtr 728 ∗
    BTreeRawNodeSlotsAt btreeLayout24x32 fTop.nodePtr lVals lKeys
      (fTop.leftEntries ++ fTop.rightEntries).length ∗
    BTreeRawEdgesSlotsAt btreeLayout24x32 fTop.nodePtr
      (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs) ∗
    HeapElemsOwn keyHeap lKeys ((fTop.leftEntries ++ fTop.rightEntries).map Prod.fst) ∗
    HeapElemsOwn valHeap lVals ((fTop.leftEntries ++ fTop.rightEntries).map Prod.snd) ∗
    BTreeParentHdrsAt btreeLayout24x32 fTop.nodePtr 0
      (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs) ∗
    BTreeChildrenFocusBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap
      newLeafPtr leafL leafR lowerInit (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs)
      (fTop.leftChildren ++
        BTreeZipper.plug (lowerInit.map BTreeZipPtrFrame.toPure) (.leaf (leafL ++ leafR)) ::
        fTop.rightChildren) fTop.holeIdx ∗
    BTreeParentHdrAt btreeLayout24x32 rightSibPtr gp.nodePtr (some 1) ∗
    deallocOps.block rightSibPtr 728 ∗
    BTreeRawEdgesSlotsAt btreeLayout24x32 rightSibPtr rEdges ∗
    HeapElemsOwn keyHeap rKeys (rEs.map Prod.fst) ∗
    HeapElemsOwn valHeap rVals (rEs.map Prod.snd) ∗
    BTreeParentHdrsAt btreeLayout24x32 rightSibPtr 0 rEdges ∗
    BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap rEdges rCs ∗
    BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
      gp.nodePtr (zipHoleParent 0#64 upperZ') (zipHoleParentIdx none upperZ')
      rootPtr 0#64 none upperZ' ∗
    deallocOps.pool bCur ∗ gpERest ∗ rRest ∗ □ emp
  have hD8_8 : ab 0 + 0xd8#64 + 8#64 = ab 0 + 0xe0#64 := by rw [BitVec.add_assoc]; rfl
  have hD8_16 : ab 0 + 0xd8#64 + 16#64 = ab 0 + 0xe8#64 := by rw [BitVec.add_assoc]; rfl
  have hD8_24 : ab 0 + 0xd8#64 + 24#64 = ab 0 + 0xf0#64 := by rw [BitVec.add_assoc]; rfl
  have hD8_32 : ab 0 + 0xd8#64 + 32#64 = ab 0 + 0xf8#64 := by rw [BitVec.add_assoc]; rfl
  have hD8_40 : ab 0 + 0xd8#64 + 40#64 = ab 0 + 0x100#64 := by rw [BitVec.add_assoc]; rfl
  have hD8_48 : ab 0 + 0xd8#64 + 48#64 = ab 0 + 0x108#64 := by rw [BitVec.add_assoc]; rfl
  refine Entails.trans (Entails.of_eq (by
    dsimp only [F_rightStay]
    rw [ptsToUninit_56_split_7u64 (ab 0 + 0xd8#64), hD8_8, hD8_16, hD8_24, hD8_32, hD8_40, hD8_48]
    sep_perm : _ =
    (ptsToU64 (gp.nodePtr + 0x280#64) .full rightSibPtr ∗
     ptsToU16 (rightSibPtr + 0x272#64) .full (BitVec.ofNat 16 rEs.length) ∗
     ptsToUninit (ab 0 + 0xd8#64) 8 ∗ ptsToUninit (ab 0 + 0xe0#64) 8 ∗
     ptsToUninit (ab 0 + 0xe8#64) 8 ∗ ptsToUninit (ab 0 + 0xf0#64) 8 ∗
     ptsToUninit (ab 0 + 0xf8#64) 8 ∗ ptsToUninit (ab 0 + 0x100#64) 8 ∗
     ptsToUninit (ab 0 + 0x108#64) 8 ∗ F_rightStay))) ?_
  -- Step B25: load rightSibPtr, store 56B BTreeBalancingCtxHdrAt at [ab 0 + 0xd8], load rightSibLen, cmp 12
  prog_steps_block
  have hCtxPack :
      (ptsTo (ab 0 + 0xd8#64) .full (Val.encodeLE MemW.w64 (v64 gp.nodePtr)) ∗
       ptsTo (ab 0 + 0xe0#64) .full (Val.encodeLE MemW.w64 (v64 (BitVec.ofNat 64 (lowerInit.length + 2)))) ∗
       ptsTo (ab 0 + 0xe8#64) .full (Val.encodeLE MemW.w64 (v64 0#64)) ∗
       ptsTo (ab 0 + 0xf0#64) .full (Val.encodeLE MemW.w64 (v64 fTop.nodePtr)) ∗
       ptsTo (ab 0 + 0xf8#64) .full (Val.encodeLE MemW.w64 (v64 (BitVec.ofNat 64 (lowerInit.length + 1)))) ∗
       ptsTo (ab 0 + 0x100#64) .full (Val.encodeLE MemW.w64 (v64 rightSibPtr)) ∗
       ptsTo (ab 0 + 0x108#64) .full (Val.encodeLE MemW.w64 (v64 (BitVec.ofNat 64 (lowerInit.length + 1))))) =
        BTreeBalancingCtxHdrAt (ab 0 + 0xd8#64) gp.nodePtr (lowerInit.length + 2) 0
          fTop.nodePtr (lowerInit.length + 1) rightSibPtr (lowerInit.length + 1) := by
    have hP := btreeBalancingCtxHdrAt_pack (ab 0 + 0xd8#64) gp.nodePtr (lowerInit.length + 2)
      0 fTop.nodePtr (lowerInit.length + 1) rightSibPtr (lowerInit.length + 1)
    rw [hD8_8, hD8_16, hD8_24, hD8_32, hD8_40, hD8_48] at hP
    exact hP
  refine Entails.trans (Entails.of_eq (by
    sep_perm : _ =
    ((ptsTo (ab 0 + 0xd8#64) .full (Val.encodeLE MemW.w64 (v64 gp.nodePtr)) ∗
      ptsTo (ab 0 + 0xe0#64) .full (Val.encodeLE MemW.w64 (v64 (BitVec.ofNat 64 (lowerInit.length + 2)))) ∗
      ptsTo (ab 0 + 0xe8#64) .full (Val.encodeLE MemW.w64 (v64 0#64)) ∗
      ptsTo (ab 0 + 0xf0#64) .full (Val.encodeLE MemW.w64 (v64 fTop.nodePtr)) ∗
      ptsTo (ab 0 + 0xf8#64) .full (Val.encodeLE MemW.w64 (v64 (BitVec.ofNat 64 (lowerInit.length + 1)))) ∗
      ptsTo (ab 0 + 0x100#64) .full (Val.encodeLE MemW.w64 (v64 rightSibPtr)) ∗
      ptsTo (ab 0 + 0x108#64) .full (Val.encodeLE MemW.w64 (v64 (BitVec.ofNat 64 (lowerInit.length + 1))))) ∗
     ptsToU64 (gp.nodePtr + 0x280#64) .full rightSibPtr ∗
     ptsToU16 (rightSibPtr + 0x272#64) .full (BitVec.ofNat 16 rEs.length) ∗
     F_rightStay))) ?_
  conv => arg 1; rw [hCtxPack]
  have hRCap11 : rEs.length ≤ 11 := by change rEs.length ≤ 11 at hRCap; omega
  have hCmpB25 :
      (!BitVec.ult (BitVec.ofNat 64 fTop.toPure.totalEntries + 1#64 +
          BitVec.zeroExtend 64 (BitVec.ofNat 16 rEs.length)) 12#64) =
        decide (12 ≤ fTop.toPure.totalEntries + 1 + rEs.length) := by
    rw [bv64_zext16 (by omega)]
    exact bv64_cmp_ge12_mid (by omega) hRCap11
  have hPutBack :
      (ptsToU16 (gp.nodePtr + 0x272#64) .full (BitVec.ofNat 16 (sep :: pRks).length) ∗ gpLRest ∗
       ptsToU64 (gp.nodePtr + 0x280#64) .full rightSibPtr ∗ gpERest ∗
       ptsToU16 (rightSibPtr + 0x272#64) .full (BitVec.ofNat 16 rEs.length) ∗ rRest) ⊢
        (BTreeRawNodeSlotsAt btreeLayout24x32 gp.nodePtr pVals pKeys (sep :: pRks).length ∗
         BTreeRawEdgesSlotsAt btreeLayout24x32 gp.nodePtr (fTop.nodePtr :: rightSibPtr :: pRps) ∗
         BTreeRawNodeSlotsAt btreeLayout24x32 rightSibPtr rVals rKeys rEs.length) := by
    ipm enter as [h1, h2, h3, h4, h5, h6]
    ipm have hGpR consuming [h1, h2] by hGpLPut
    ipm have hGpE consuming [h3, h4] by hGpEPut
    ipm have hRR consuming [h5, h6] by hRPut
    ipm frame!
  by_cases hGe12 : 12 ≤ fTop.toPure.totalEntries + 1 + rEs.length
  · -- Branch B37: bulk_steal_right(ab 0 + 0xd8, 5 - curLen) -> B14
    have hTrueB25 : (!BitVec.ult (BitVec.ofNat 64 fTop.toPure.totalEntries + 1#64 +
          BitVec.zeroExtend 64 (BitVec.ofNat 16 rEs.length)) 12#64) = true := by
      rw [hCmpB25]; simp [hGe12]
    prog_branch_true
    -- B37: mov w9, #5; sub x0, x29, #0x68; sub x1, x9, x8; bl bulk_steal_right; b B14
    prog_steps_block
    let count := 5 - fTop.toPure.totalEntries
    have hRMin : BTREE_MIN_LEN ≤ rEs.length := by
      have hUpLen := hPure.2.2.2.2.2.2.2.2.2.2.1
      have hGpWf := (btreeZipper_lenWf_cons_iff gp.toPure (upperZ'.map BTreeZipPtrFrame.toPure)).mp (by simpa using hUpLen)
      have hmem : BTreeNode.internal rEs rCs ∈ gp.rightChildren := by rw [hrc]; simp
      have hwf := hGpWf.1.2.2.2.2.2 _ hmem
      rw [btreeLenWf_internal_iff] at hwf; exact hwf.1
    have hStB := btree24x32_steal_bounds hCurLe hRMin hRCap (by omega)
    dsimp only at hStB
    have hCountGe1 : 1 ≤ count := hStB.1
    have hCountLe5 : count ≤ 5 := hStB.2.1
    have hCountLeR : count ≤ rEs.length := hStB.2.2.1
    -- Put gp raw / gp edges / rightSib raw back, then focus gp slot 0 and fTop len
    let F_stRest : SepProp :=
      rlkUpEpiFrame keyHeap valHeap ab handlePtr sretPtr leafPtr newLeafPtr idx leafL.length
        remK remV remKbs remVbs ∗
      ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
      ptsToU8 flagPtr .full flagByte ∗
      ptsToUninit (ab 0 + 0x30#64) 8 ∗
      ptsToUninit (ab 0 + 0x38#64) 8 ∗
      ptsToU64 (ab 0 + 0x40#64) .full (BitVec.ofNat 64 (lowerInit.length + 2)) ∗
      ptsToUninit (ab 0 + 0xa0#64) 56 ∗
      ptsToUninit (ab 0 + 0x110#64) 32 ∗
      BTreeParentHdrAt btreeLayout24x32 gp.nodePtr
        (zipHoleParent 0#64 upperZ') (zipHoleParentIdx none upperZ') ∗
      deallocOps.block gp.nodePtr 728 ∗
      HeapElemsOwn keyHeap pKeys ((sep :: pRks).map Prod.fst) ∗
      HeapElemsOwn valHeap pVals ((sep :: pRks).map Prod.snd) ∗
      BTreeParentHdrsAt btreeLayout24x32 gp.nodePtr 2 pRps ∗
      BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap pRps pRcs ∗
      BTreeParentHdrAt btreeLayout24x32 fTop.nodePtr gp.nodePtr (some 0) ∗
      deallocOps.block fTop.nodePtr 728 ∗
      HeapElemsOwn keyHeap lKeys ((fTop.leftEntries ++ fTop.rightEntries).map Prod.fst) ∗
      HeapElemsOwn valHeap lVals ((fTop.leftEntries ++ fTop.rightEntries).map Prod.snd) ∗
      BTreeParentHdrsAt btreeLayout24x32 fTop.nodePtr 0
        (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs) ∗
      BTreeChildrenFocusBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap
        newLeafPtr leafL leafR lowerInit (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs)
        (fTop.leftChildren ++
          BTreeZipper.plug (lowerInit.map BTreeZipPtrFrame.toPure) (.leaf (leafL ++ leafR)) ::
          fTop.rightChildren) fTop.holeIdx ∗
      BTreeParentHdrAt btreeLayout24x32 rightSibPtr gp.nodePtr (some 1) ∗
      deallocOps.block rightSibPtr 728 ∗
      HeapElemsOwn keyHeap rKeys (rEs.map Prod.fst) ∗
      HeapElemsOwn valHeap rVals (rEs.map Prod.snd) ∗
      BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap rEdges rCs ∗
      BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
        gp.nodePtr (zipHoleParent 0#64 upperZ') (zipHoleParentIdx none upperZ')
        rootPtr 0#64 none upperZ' ∗
      deallocOps.pool bCur
    refine Entails.trans (Entails.of_eq (by
      dsimp only [F_rightStay, F_stRest]; sep_perm : _ =
      ((ptsToU16 (gp.nodePtr + 0x272#64) .full (BitVec.ofNat 16 (sep :: pRks).length) ∗ gpLRest ∗
        ptsToU64 (gp.nodePtr + 0x280#64) .full rightSibPtr ∗ gpERest ∗
        ptsToU16 (rightSibPtr + 0x272#64) .full (BitVec.ofNat 16 rEs.length) ∗ rRest) ∗
       BTreeBalancingCtxHdrAt (ab 0 + 0xd8#64) gp.nodePtr (lowerInit.length + 2) 0
         fTop.nodePtr (lowerInit.length + 1) rightSibPtr (lowerInit.length + 1) ∗
       BTreeRawNodeSlotsAt btreeLayout24x32 fTop.nodePtr lVals lKeys
         (fTop.leftEntries ++ fTop.rightEntries).length ∗
       BTreeRawEdgesSlotsAt btreeLayout24x32 fTop.nodePtr
         (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs) ∗
       BTreeRawEdgesSlotsAt btreeLayout24x32 rightSibPtr rEdges ∗
       BTreeParentHdrsAt btreeLayout24x32 rightSibPtr 0 rEdges ∗
       F_stRest ∗ □ emp))) ?_
    refine Entails.trans (sepConj_mono hPutBack Entails.rfl) ?_
    ipm enter as [[hGpRaw, hGpE, hRRaw], hCtx, hLRaw, hLEdges, hREdges, hRHdrs, hRest, hEmp]
    ipm have [exists gpSlotRest, [pure hGpSF, hSepK, hSepV, hGpSRest]] consuming hGpRaw by
      btreeRawNodeSlotsAt_24x32_focus_slot gp.nodePtr pVals pKeys (sep :: pRks).length 0 (by simp)
    rcases hGpSF with ⟨_, _, _, _, _, _, _, _, hSepKLen, hSepVLen, hGpSPut⟩
    ipm have [exists lLenRest, [pure hLF, hLLen, hLRest]] consuming hLRaw by
      btreeRawNodeSlotsAt_24x32_focus_len fTop.nodePtr lVals lKeys
        (fTop.leftEntries ++ fTop.rightEntries).length
    rcases hLF with ⟨_, _, _, _, hlKLen, _, hlVLen, _, hLPut⟩
    ipm have hLRaw' consuming [hLLen, hLRest] by hLPut
    ipm exit
    let pSt : RlkBulkStealParam :=
      { ctxPtr := ab 0 + 0xd8#64
        parentPtr := gp.nodePtr
        leftEdgeIdx := 0
        childH := lowerInit.length + 1
        leftPtr := fTop.nodePtr
        rightPtr := rightSibPtr
        sepK := pKeys.getD 0 []
        sepV := pVals.getD 0 []
        lVals := lVals, lKeys := lKeys, rVals := rVals, rKeys := rKeys
        lEdges := fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs, rEdges := rEdges
        count := count }
    have hSub5 : 5#64 - BitVec.ofNat 64 fTop.toPure.totalEntries = BitVec.ofNat 64 count :=
      bv64_sub_5 hCurLe
    apply rlk_call_bulkStealRight pSt (F :=
      BTreeRawEdgesSlotsAt btreeLayout24x32 gp.nodePtr (fTop.nodePtr :: rightSibPtr :: pRps) ∗
      gpSlotRest ∗ F_stRest ∗ □ emp)
    · rfl
    · dsimp only [rlkBulkStealRightPre, pSt]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hPrePure :
          True ∧
          5#64 - BitVec.ofNat 64 fTop.toPure.totalEntries = BitVec.ofNat 64 count ∧
          1 ≤ count ∧ count ≤ rKeys.length ∧
          lKeys.length + count ≤ BTREE_CAPACITY ∧ rKeys.length ≤ BTREE_CAPACITY ∧
          (False ∨ count ≤ 5) ∧
          0 < BTREE_CAPACITY ∧ lowerInit.length + 1 + 1 < 2 ^ 64 ∧
          (pKeys.getD 0 []).length = 24 ∧ (pVals.getD 0 []).length = 32 := by
        refine ⟨trivial, hSub5, hCountGe1, by omega, ?_, by omega, Or.inr hCountLe5,
          by decide, by omega, hSepKLen, hSepVLen⟩
        change lKeys.length + count ≤ 11; omega
      have hEdgesPure :
          (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs).length = lKeys.length + 1 ∧
          rEdges.length = rKeys.length + 1 := by omega
      rw [← hlKLen, ← hrKLen]
      refine Entails.trans (Entails.of_eq (by
        sep_perm : _ =
        ((BTreeBalancingCtxHdrAt (ab 0 + 0xd8#64) gp.nodePtr (lowerInit.length + 2) 0
            fTop.nodePtr (lowerInit.length + 1) rightSibPtr (lowerInit.length + 1) ∗
          ptsTo (btreeLayout24x32.keyPtr gp.nodePtr 0) .full (pKeys.getD 0 []) ∗
          ptsTo (btreeLayout24x32.valPtr gp.nodePtr 0) .full (pVals.getD 0 []) ∗
          BTreeRawNodeSlotsAt btreeLayout24x32 fTop.nodePtr lVals lKeys lKeys.length ∗
          BTreeRawNodeSlotsAt btreeLayout24x32 rightSibPtr rVals rKeys rKeys.length ∗
          BTreeRawEdgesSlotsAt btreeLayout24x32 fTop.nodePtr
            (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs) ∗
          BTreeRawEdgesSlotsAt btreeLayout24x32 rightSibPtr rEdges ∗
          BTreeParentHdrsAt btreeLayout24x32 rightSibPtr 0 rEdges) ∗
         (BTreeRawEdgesSlotsAt btreeLayout24x32 gp.nodePtr (fTop.nodePtr :: rightSibPtr :: pRps) ∗
          gpSlotRest ∗ F_stRest ∗ □ emp)))) ?_
      refine sepConj_mono ?_ Entails.rfl
      refine pure_sepConj_intro_left hPrePure ?_
      refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))))
      exact pure_sepConj_intro_left hEdgesPure Entails.rfl
    -- Post bulk_steal_right -> jump B14
    prog_steps 1
    have hNewKLen : (rKeys.getD (count - 1) []).length = 24 := by
      have hi : count - 1 < rKeys.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact hrKAll _ (List.getElem_mem hi)
    have hNewVLen : (rVals.getD (count - 1) []).length = 32 := by
      have hi : count - 1 < rVals.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact hrVAll _ (List.getElem_mem hi)
    have hGpRawNew := hGpSPut (rKeys.getD (count - 1) []) (rVals.getD (count - 1) [])
      hNewKLen hNewVLen
    have hS30a :
        (ptsToUninit (ab 0 + 0x30#64) 8 ∗ ptsToUninit (ab 0 + 0x38#64) 8 ∗
         ptsToU64 (ab 0 + 0x40#64) .full (BitVec.ofNat 64 (lowerInit.length + 2))) ⊢
        |==> ptsToUninit (ab 0 + 0x30#64) 24 := by
      rw [ptsToUninit_24_split_3u64 (ab 0 + 0x30#64)]
      have a1 : ab 0 + 0x30#64 + 8#64 = ab 0 + 0x38#64 := by rw [BitVec.add_assoc]; rfl
      have a2 : ab 0 + 0x30#64 + 16#64 = ab 0 + 0x40#64 := by rw [BitVec.add_assoc]; rfl
      rw [a1, a2]
      ipm enter as [h1, h2, h3]
      ipm update h3' consuming h3 by ptsToU64_to_uninit (ab 0 + 0x40#64) _
      ipm update intro; ipm frame!
    refine Entails.trans ?_
      (rlk_up_to_b14 deallocOps keyHeap valHeap targets atom cfg ab
        handlePtr flagPtr sretPtr rootPtr leafPtr newLeafPtr leafEntries z idx leafL.length
        flagByte b0 remK remV remKbs remVbs
        (ptsToUninit (ab 0 + 0x30#64) 8 ∗ ptsToUninit (ab 0 + 0x38#64) 8 ∗
         ptsToU64 (ab 0 + 0x40#64) .full (BitVec.ofNat 64 (lowerInit.length + 2)))
        (ptsToUninit (ab 0 + 0xa0#64) 56)
        (BTreeBalancingCtxHdrAt (ab 0 + 0xd8#64) gp.nodePtr (lowerInit.length + 2) 0
          fTop.nodePtr (lowerInit.length + 1) rightSibPtr (lowerInit.length + 1))
        hS30a (bupd_intro _) (btreeBalancingCtxHdrAt_to_uninit _ _ _ _ _ _ _ _)
        hget hk hv hal hbd)
    dsimp only [rlkBulkStealRightPost, pSt]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hPostTree := btreeMap24x32_up_stealRight_to_post deallocOps keyHeap valHeap
      flagPtr rootPtr newLeafPtr rightSibPtr midPtr leafEntries leafL leafR pRks rEs sep
      pRps rEdges pRcs rCs z lowerInit fTop gp upperZ' idx flagByte b0 bCur
      pVals pKeys lVals lKeys rVals rKeys hidx hLeafNe hLenZ hPure hFree hCurLe hGe12
      hleNil hlpNil hlcNil hre hrp hrc hpRpsLen hpRcsLen htLpsLen htRpsLen
      hrEdgesLen hrCsLen hpKLen hpVLen hlKLen hlVLen hrKLen hrVLen
    dsimp only at hPostTree
    refine Entails.trans (Entails.of_eq (by
      dsimp only [F_stRest]; sep_perm : _ =
      (rlkUpEpiFrame keyHeap valHeap ab handlePtr sretPtr leafPtr newLeafPtr idx leafL.length
         remK remV remKbs remVbs ∗
       ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
       (ptsToUninit (ab 0 + 0x30#64) 8 ∗ ptsToUninit (ab 0 + 0x38#64) 8 ∗
        ptsToU64 (ab 0 + 0x40#64) .full (BitVec.ofNat 64 (lowerInit.length + 2))) ∗
       ptsToUninit (ab 0 + 0xa0#64) 56 ∗
       BTreeBalancingCtxHdrAt (ab 0 + 0xd8#64) gp.nodePtr (lowerInit.length + 2) 0
         fTop.nodePtr (lowerInit.length + 1) rightSibPtr (lowerInit.length + 1) ∗
       ptsToUninit (ab 0 + 0x110#64) 32 ∗
       (((ptsTo (btreeLayout24x32.keyPtr gp.nodePtr 0) .full (rKeys.getD (count - 1) []) ∗
          ptsTo (btreeLayout24x32.valPtr gp.nodePtr 0) .full (rVals.getD (count - 1) []) ∗
          gpSlotRest) ∗
         (BTreeParentHdrAt btreeLayout24x32 gp.nodePtr
            (zipHoleParent 0#64 upperZ') (zipHoleParentIdx none upperZ') ∗
          deallocOps.block gp.nodePtr 728 ∗
          BTreeRawEdgesSlotsAt btreeLayout24x32 gp.nodePtr (fTop.nodePtr :: rightSibPtr :: pRps) ∗
          HeapElemsOwn keyHeap pKeys ((sep :: pRks).map Prod.fst) ∗
          HeapElemsOwn valHeap pVals ((sep :: pRks).map Prod.snd) ∗
          BTreeParentHdrsAt btreeLayout24x32 gp.nodePtr 2 pRps ∗
          BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap pRps pRcs ∗
          BTreeParentHdrAt btreeLayout24x32 fTop.nodePtr gp.nodePtr (some 0) ∗
          deallocOps.block fTop.nodePtr 728 ∗
          BTreeRawNodeSlotsAt btreeLayout24x32 fTop.nodePtr
            (bsrNewLeft lVals (pVals.getD 0 []) rVals count)
            (bsrNewLeft lKeys (pKeys.getD 0 []) rKeys count) (lKeys.length + count) ∗
          BTreeRawEdgesSlotsAt btreeLayout24x32 fTop.nodePtr
            (bsrNewLeftEdges (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs) rEdges count) ∗
          HeapElemsOwn keyHeap lKeys ((fTop.leftEntries ++ fTop.rightEntries).map Prod.fst) ∗
          HeapElemsOwn valHeap lVals ((fTop.leftEntries ++ fTop.rightEntries).map Prod.snd) ∗
          BTreeParentHdrsAt btreeLayout24x32 fTop.nodePtr 0
            (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs) ∗
          BTreeParentHdrsAt btreeLayout24x32 fTop.nodePtr (lKeys.length + 1) (rEdges.take count) ∗
          BTreeChildrenFocusBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap
            newLeafPtr leafL leafR lowerInit (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs)
            (fTop.leftChildren ++
              BTreeZipper.plug (lowerInit.map BTreeZipPtrFrame.toPure) (.leaf (leafL ++ leafR)) ::
              fTop.rightChildren) fTop.holeIdx ∗
          BTreeParentHdrAt btreeLayout24x32 rightSibPtr gp.nodePtr (some 1) ∗
          deallocOps.block rightSibPtr 728 ∗
          BTreeRawNodeSlotsAt btreeLayout24x32 rightSibPtr
            (bsrNewRight rVals count) (bsrNewRight rKeys count) (rKeys.length - count) ∗
          BTreeRawEdgesSlotsAt btreeLayout24x32 rightSibPtr (bsrNewRightEdges rEdges count) ∗
          HeapElemsOwn keyHeap rKeys (rEs.map Prod.fst) ∗
          HeapElemsOwn valHeap rVals (rEs.map Prod.snd) ∗
          BTreeParentHdrsAt btreeLayout24x32 rightSibPtr 0 (rEdges.drop count) ∗
          BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap rEdges rCs ∗
          BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
            gp.nodePtr (zipHoleParent 0#64 upperZ') (zipHoleParentIdx none upperZ')
            rootPtr 0#64 none upperZ' ∗
          deallocOps.pool bCur ∗
          ptsToU8 flagPtr .full flagByte)) ∗ □ emp)))) ?_
    refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)))))
    refine Entails.trans (sepConj_elim_left _ _) ?_
    refine Entails.trans (sepConj_mono hGpRawNew Entails.rfl) ?_
    exact Entails.trans (Entails.of_eq (by sep_perm)) hPostTree
  · -- Branch B26 -> B27 (inlined upward merge right!)
    have hLt12 : fTop.toPure.totalEntries + 1 + rEs.length < 12 := by omega
    have hFalseB25 : (!BitVec.ult (BitVec.ofNat 64 fTop.toPure.totalEntries + 1#64 +
          BitVec.zeroExtend 64 (BitVec.ofNat 16 rEs.length)) 12#64) = false := by
      rw [hCmpB25]; simp; omega
    prog_branch_false
    -- B26: str rLen, [ab 0 + 0x38], br B27
    conv => arg 1; dsimp only [F_rightStay]
    prog_steps_block
    -- Put gp raw / gp edges / rightSib raw back and extract lKeys/lVals lengths
    refine Entails.trans (Entails.of_eq (by
      sep_perm : _ =
      ((ptsToU16 (gp.nodePtr + 0x272#64) .full (BitVec.ofNat 16 (sep :: pRks).length) ∗ gpLRest ∗
        ptsToU64 (gp.nodePtr + 0x280#64) .full rightSibPtr ∗ gpERest ∗
        ptsToU16 (rightSibPtr + 0x272#64) .full (BitVec.ofNat 16 rEs.length) ∗ rRest) ∗
       BTreeRawNodeSlotsAt btreeLayout24x32 fTop.nodePtr lVals lKeys
         (fTop.leftEntries ++ fTop.rightEntries).length ∗
       ptsTo (ab 0 + 0x38#64) .full
         (Val.encodeLE MemW.w64 (v64 (BitVec.zeroExtend 64 (BitVec.ofNat 16 rEs.length)))) ∗
       BTreeBalancingCtxHdrAt (ab 0 + 0xd8#64) gp.nodePtr (lowerInit.length + 2) 0
         fTop.nodePtr (lowerInit.length + 1) rightSibPtr (lowerInit.length + 1) ∗
       (rlkUpEpiFrame keyHeap valHeap ab handlePtr sretPtr leafPtr newLeafPtr idx leafL.length
          remK remV remKbs remVbs ∗
        ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
        ptsToU8 flagPtr .full flagByte ∗
        ptsToUninit (ab 0 + 0x30#64) 8 ∗
        ptsToU64 (ab 0 + 0x40#64) .full (BitVec.ofNat 64 (lowerInit.length + 2)) ∗
        ptsToUninit (ab 0 + 0xa0#64) 56 ∗
        ptsToUninit (ab 0 + 0x110#64) 32 ∗
        BTreeParentHdrAt btreeLayout24x32 gp.nodePtr
          (zipHoleParent 0#64 upperZ') (zipHoleParentIdx none upperZ') ∗
        deallocOps.block gp.nodePtr 728 ∗
        HeapElemsOwn keyHeap pKeys ((sep :: pRks).map Prod.fst) ∗
        HeapElemsOwn valHeap pVals ((sep :: pRks).map Prod.snd) ∗
        BTreeParentHdrsAt btreeLayout24x32 gp.nodePtr 2 pRps ∗
        BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap pRps pRcs ∗
        BTreeParentHdrAt btreeLayout24x32 fTop.nodePtr gp.nodePtr (some 0) ∗
        deallocOps.block fTop.nodePtr 728 ∗
        BTreeRawEdgesSlotsAt btreeLayout24x32 fTop.nodePtr
          (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs) ∗
        HeapElemsOwn keyHeap lKeys ((fTop.leftEntries ++ fTop.rightEntries).map Prod.fst) ∗
        HeapElemsOwn valHeap lVals ((fTop.leftEntries ++ fTop.rightEntries).map Prod.snd) ∗
        BTreeParentHdrsAt btreeLayout24x32 fTop.nodePtr 0
          (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs) ∗
        BTreeChildrenFocusBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap
          newLeafPtr leafL leafR lowerInit (fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs)
          (fTop.leftChildren ++
            BTreeZipper.plug (lowerInit.map BTreeZipPtrFrame.toPure) (.leaf (leafL ++ leafR)) ::
            fTop.rightChildren) fTop.holeIdx ∗
        BTreeParentHdrAt btreeLayout24x32 rightSibPtr gp.nodePtr (some 1) ∗
        deallocOps.block rightSibPtr 728 ∗
        BTreeRawEdgesSlotsAt btreeLayout24x32 rightSibPtr rEdges ∗
        HeapElemsOwn keyHeap rKeys (rEs.map Prod.fst) ∗
        HeapElemsOwn valHeap rVals (rEs.map Prod.snd) ∗
        BTreeParentHdrsAt btreeLayout24x32 rightSibPtr 0 rEdges ∗
        BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap rEdges rCs ∗
        BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
          gp.nodePtr (zipHoleParent 0#64 upperZ') (zipHoleParentIdx none upperZ')
          rootPtr 0#64 none upperZ' ∗
        deallocOps.pool bCur ∗ □ emp)))) ?_
    refine Entails.trans (sepConj_mono hPutBack Entails.rfl) ?_
    ipm enter as [[hGpRaw, hGpE, hRRaw], hLRaw, hSp38, hCtx, hRest]
    ipm have [exists lLenRest, [pure hLF, hLLen, hLRest]] consuming hLRaw by
      btreeRawNodeSlotsAt_24x32_focus_len fTop.nodePtr lVals lKeys
        (fTop.leftEntries ++ fTop.rightEntries).length
    rcases hLF with ⟨_, _, _, _, hlKLen, _, hlVLen, _, hLPut⟩
    ipm have hLRaw' consuming [hLLen, hLRest] by hLPut
    ipm exit
    have hB27Args :
        [v64 (BitVec.ofNat 64 fTop.toPure.totalEntries),
         v64 0#64,
         v64 rightSibPtr,
         v64 (ab 0 + 0x140#64),
         v64 gp.nodePtr,
         v64 fTop.nodePtr,
         v64 (BitVec.ofNat 64 fTop.toPure.totalEntries + 1#64 +
           BitVec.zeroExtend 64 (BitVec.ofNat 16 rEs.length)),
         v64 (BitVec.ofNat 64 fTop.toPure.totalEntries + 1#64)] =
        [v64 (BitVec.ofNat 64 lKeys.length),
         v64 (BitVec.ofNat 64 0),
         v64 rightSibPtr,
         v64 (ab 0 + 0x140#64),
         v64 gp.nodePtr,
         v64 fTop.nodePtr,
         v64 (BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length)),
         v64 (BitVec.ofNat 64 (lKeys.length + 1))] := by
      have h1 : BitVec.zeroExtend 64 (BitVec.ofNat 16 rEs.length) = BitVec.ofNat 64 rKeys.length := by
        rw [hrKLen]; exact bv64_zext16 (by omega)
      have h2 : BitVec.ofNat 64 fTop.toPure.totalEntries = BitVec.ofNat 64 lKeys.length := by
        rw [hlKLen, hCurEsLen]
      have h3 : BitVec.ofNat 64 lKeys.length + 1#64 = BitVec.ofNat 64 (lKeys.length + 1) :=
        bv64_add_one (by omega)
      have h4 : BitVec.ofNat 64 (lKeys.length + 1) + BitVec.ofNat 64 rKeys.length =
          BitVec.ofNat 64 (lKeys.length + 1 + rKeys.length) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [h1, h2, h3, h4]
    let pEdges := fTop.nodePtr :: rightSibPtr :: pRps
    let curEdges := fTop.leftChildPtrs ++ midPtr :: fTop.rightChildPtrs
    let F_b27 : SepProp :=
      BTreeBalancingCtxHdrAt (ab 0 + 0xd8#64) gp.nodePtr (lowerInit.length + 2) 0
        fTop.nodePtr (lowerInit.length + 1) rightSibPtr (lowerInit.length + 1) ∗
      rlkUpEpiFrame keyHeap valHeap ab handlePtr sretPtr leafPtr newLeafPtr idx leafL.length
        remK remV remKbs remVbs ∗
      ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
      ptsToU8 flagPtr .full flagByte ∗
      ptsToUninit (ab 0 + 0xa0#64) 56 ∗
      BTreeParentHdrAt btreeLayout24x32 gp.nodePtr
        (zipHoleParent 0#64 upperZ') (zipHoleParentIdx none upperZ') ∗
      deallocOps.block gp.nodePtr 728 ∗
      HeapElemsOwn keyHeap pKeys ((sep :: pRks).map Prod.fst) ∗
      HeapElemsOwn valHeap pVals ((sep :: pRks).map Prod.snd) ∗
      BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap pRps pRcs ∗
      BTreeParentHdrAt btreeLayout24x32 fTop.nodePtr gp.nodePtr (some 0) ∗
      deallocOps.block fTop.nodePtr 728 ∗
      HeapElemsOwn keyHeap lKeys ((fTop.leftEntries ++ fTop.rightEntries).map Prod.fst) ∗
      HeapElemsOwn valHeap lVals ((fTop.leftEntries ++ fTop.rightEntries).map Prod.snd) ∗
      BTreeParentHdrsAt btreeLayout24x32 fTop.nodePtr 0 curEdges ∗
      BTreeChildrenFocusBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap
        newLeafPtr leafL leafR lowerInit curEdges
        (fTop.leftChildren ++
          BTreeZipper.plug (lowerInit.map BTreeZipPtrFrame.toPure) (.leaf (leafL ++ leafR)) ::
          fTop.rightChildren) fTop.holeIdx ∗
      HeapElemsOwn keyHeap rKeys (rEs.map Prod.fst) ∗
      HeapElemsOwn valHeap rVals (rEs.map Prod.snd) ∗
      BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap rEdges rCs ∗
      BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
        gp.nodePtr (zipHoleParent 0#64 upperZ') (zipHoleParentIdx none upperZ')
        rootPtr 0#64 none upperZ'
    have hB27 := rlk_up_merge_b27 deallocOps targets atom cfg ab
      (fun rets => ⌜rets = []⌝ ∗ BTreeMap24x32RemovePostKV deallocOps keyHeap valHeap
          handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z idx flagByte b0 ∗
        |==> allocaRes btreeMap24x32RemoveLeafKv_l2.allocas ab)
      gp.nodePtr fTop.nodePtr rightSibPtr 0 (lowerInit.length + 2)
      pVals pKeys lVals lKeys rVals rKeys pEdges curEdges rEdges bCur F_b27
      (by rw [hpKLen]; simp)
      (by change lKeys.length + 1 + rKeys.length ≤ 11; omega)
      (by omega) hCurH_lt
      (by dsimp only [pEdges]; rw [hpKLen]; exact hpEdgesLen)
      (by dsimp only [curEdges]; omega)
      (by omega)
      (fun bNext newGpLen hDeallocStep hNewGpLen => by
        let fMerged : BTreeZipPtrFrame K V :=
          { nodePtr := fTop.nodePtr
            leftEntries := fTop.leftEntries, rightEntries := fTop.rightEntries ++ sep :: rEs
            leftChildPtrs := fTop.leftChildPtrs, rightChildPtrs := fTop.rightChildPtrs ++ rEdges
            leftChildren := fTop.leftChildren, rightChildren := fTop.rightChildren ++ rCs }
        let fGp' : BTreeZipPtrFrame K V :=
          { nodePtr := gp.nodePtr, leftEntries := [], rightEntries := pRks,
            leftChildPtrs := [], rightChildPtrs := pRps,
            leftChildren := [], rightChildren := pRcs }
        have hGpTotEq : fGp'.toPure.totalEntries = newGpLen := by
          simp only [fGp', BTreeZipPtrFrame.toPure, BTreeZipFrame.totalEntries]
          rw [hNewGpLen, hpKLen]; simp
        have hUpInv := btreeMap24x32_up_mergeRight_to_upLoop deallocOps keyHeap valHeap
          rootPtr newLeafPtr rightSibPtr midPtr leafEntries leafL leafR pRks rEs sep
          pRps rEdges pRcs rCs z lowerInit fTop gp upperZ' idx b0 bCur bNext
          pVals pKeys lVals lKeys rVals rKeys hLeafNe hPure hFree hDeallocStep hCurLe hLt12
          hleNil hlpNil hlcNil hre hrp hrc hpRpsLen hpRcsLen htLpsLen htRpsLen
          hrEdgesLen hrCsLen hpKLen hpVLen hlKLen hlVLen hrKLen
        dsimp only at hUpInv
        split
        · rename_i hGt4
          refine Entails.trans ?_
            (rlk_up_to_b14 deallocOps keyHeap valHeap targets atom cfg ab
              handlePtr flagPtr sretPtr rootPtr leafPtr newLeafPtr leafEntries z idx leafL.length
              flagByte b0 remK remV remKbs remVbs
              (ptsToUninit (ab 0 + 0x30#64) 24)
              (ptsToUninit (ab 0 + 0xa0#64) 56)
              (BTreeBalancingCtxHdrAt (ab 0 + 0xd8#64) gp.nodePtr (lowerInit.length + 2) 0
                fTop.nodePtr (lowerInit.length + 1) rightSibPtr (lowerInit.length + 1))
              (bupd_intro _) (bupd_intro _) (btreeBalancingCtxHdrAt_to_uninit _ _ _ _ _ _ _ _)
              hget hk hv hal hbd)
          refine Entails.trans (Entails.of_eq (by
            dsimp only [F_b27, pEdges, curEdges]; sep_perm : _ =
            (rlkUpEpiFrame keyHeap valHeap ab handlePtr sretPtr leafPtr newLeafPtr idx leafL.length
               remK remV remKbs remVbs ∗
             ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
             ptsToUninit (ab 0 + 0x30#64) 24 ∗
             ptsToUninit (ab 0 + 0xa0#64) 56 ∗
             BTreeBalancingCtxHdrAt (ab 0 + 0xd8#64) gp.nodePtr (lowerInit.length + 2) 0
               fTop.nodePtr (lowerInit.length + 1) rightSibPtr (lowerInit.length + 1) ∗
             ptsToUninit (ab 0 + 0x110#64) 32 ∗
             ((BTreeParentHdrAt btreeLayout24x32 gp.nodePtr
                 (zipHoleParent 0#64 upperZ') (zipHoleParentIdx none upperZ') ∗
               deallocOps.block gp.nodePtr 728 ∗
               BTreeRawNodeSlotsAt btreeLayout24x32 gp.nodePtr
                 (mtNewParent pVals 0) (mtNewParent pKeys 0) (pKeys.length - 1) ∗
               BTreeRawEdgesSlotsAt btreeLayout24x32 gp.nodePtr (mtNewParentEdges pEdges 0) ∗
               HeapElemsOwn keyHeap pKeys ((sep :: pRks).map Prod.fst) ∗
               HeapElemsOwn valHeap pVals ((sep :: pRks).map Prod.snd) ∗
               BTreeParentHdrsAt btreeLayout24x32 gp.nodePtr 1 (pEdges.drop 2) ∗
               BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap pRps pRcs ∗
               BTreeParentHdrAt btreeLayout24x32 fTop.nodePtr gp.nodePtr (some 0) ∗
               deallocOps.block fTop.nodePtr 728 ∗
               BTreeRawNodeSlotsAt btreeLayout24x32 fTop.nodePtr
                 (mtNewLeft lVals (pVals.getD 0 []) rVals)
                 (mtNewLeft lKeys (pKeys.getD 0 []) rKeys) (lKeys.length + 1 + rKeys.length) ∗
               BTreeRawEdgesSlotsAt btreeLayout24x32 fTop.nodePtr (mtNewLeftEdges curEdges rEdges) ∗
               HeapElemsOwn keyHeap lKeys ((fTop.leftEntries ++ fTop.rightEntries).map Prod.fst) ∗
               HeapElemsOwn valHeap lVals ((fTop.leftEntries ++ fTop.rightEntries).map Prod.snd) ∗
               BTreeParentHdrsAt btreeLayout24x32 fTop.nodePtr 0 curEdges ∗
               BTreeChildrenFocusBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap
                 newLeafPtr leafL leafR lowerInit curEdges
                 (fTop.leftChildren ++
                   BTreeZipper.plug (lowerInit.map BTreeZipPtrFrame.toPure) (.leaf (leafL ++ leafR)) ::
                   fTop.rightChildren) fTop.holeIdx ∗
               HeapElemsOwn keyHeap rKeys (rEs.map Prod.fst) ∗
               HeapElemsOwn valHeap rVals (rEs.map Prod.snd) ∗
               BTreeParentHdrsAt btreeLayout24x32 fTop.nodePtr (lKeys.length + 1) rEdges ∗
               BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap rEdges rCs ∗
               BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
                 gp.nodePtr (zipHoleParent 0#64 upperZ') (zipHoleParentIdx none upperZ')
                 rootPtr 0#64 none upperZ' ∗
               deallocOps.pool bNext) ∗
              ptsToU8 flagPtr .full flagByte)))) ?_
          refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
            (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)))))
          refine Entails.trans (sepConj_mono hUpInv Entails.rfl) ?_
          exact btreeMap24x32UpLoopInv_exit_ge_min deallocOps keyHeap valHeap flagPtr rootPtr
            leafEntries z idx flagByte b0 newLeafPtr leafL leafR (lowerInit ++ [fMerged]) fGp'
            upperZ' bNext hidx hLenZ (by change 5 ≤ fGp'.toPure.totalEntries; omega)
        · rename_i hLe4
          have hIH := hNext (lowerInit ++ [fMerged]) fGp' bNext
            (ptsToUninit (ab 0 + 0xa0#64) 56)
            (BTreeBalancingCtxHdrAt (ab 0 + 0xd8#64) gp.nodePtr (lowerInit.length + 2) 0
              fTop.nodePtr (lowerInit.length + 1) rightSibPtr (lowerInit.length + 1))
            (by omega) (bupd_intro _) (btreeBalancingCtxHdrAt_to_uninit _ _ _ _ _ _ _ _)
          have hLenCons : (lowerInit ++ [fMerged]).length + 1 = lowerInit.length + 2 := by simp
          rw [hGpTotEq, hLenCons] at hIH
          refine Entails.trans ?_ hIH
          refine Entails.trans (Entails.of_eq (by
            dsimp only [F_b27, pEdges, curEdges]; sep_perm : _ =
            (rlkUpEpiFrame keyHeap valHeap ab handlePtr sretPtr leafPtr newLeafPtr idx leafL.length
               remK remV remKbs remVbs ∗
             ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
             ptsToU8 flagPtr .full flagByte ∗
             ptsToUninit (ab 0 + 0x30#64) 24 ∗
             ptsToUninit (ab 0 + 0xa0#64) 56 ∗
             BTreeBalancingCtxHdrAt (ab 0 + 0xd8#64) gp.nodePtr (lowerInit.length + 2) 0
               fTop.nodePtr (lowerInit.length + 1) rightSibPtr (lowerInit.length + 1) ∗
             ptsToUninit (ab 0 + 0x110#64) 32 ∗
             (BTreeParentHdrAt btreeLayout24x32 gp.nodePtr
                (zipHoleParent 0#64 upperZ') (zipHoleParentIdx none upperZ') ∗
              deallocOps.block gp.nodePtr 728 ∗
              BTreeRawNodeSlotsAt btreeLayout24x32 gp.nodePtr
                (mtNewParent pVals 0) (mtNewParent pKeys 0) (pKeys.length - 1) ∗
              BTreeRawEdgesSlotsAt btreeLayout24x32 gp.nodePtr (mtNewParentEdges pEdges 0) ∗
              HeapElemsOwn keyHeap pKeys ((sep :: pRks).map Prod.fst) ∗
              HeapElemsOwn valHeap pVals ((sep :: pRks).map Prod.snd) ∗
              BTreeParentHdrsAt btreeLayout24x32 gp.nodePtr 1 (pEdges.drop 2) ∗
              BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap pRps pRcs ∗
              BTreeParentHdrAt btreeLayout24x32 fTop.nodePtr gp.nodePtr (some 0) ∗
              deallocOps.block fTop.nodePtr 728 ∗
              BTreeRawNodeSlotsAt btreeLayout24x32 fTop.nodePtr
                (mtNewLeft lVals (pVals.getD 0 []) rVals)
                (mtNewLeft lKeys (pKeys.getD 0 []) rKeys) (lKeys.length + 1 + rKeys.length) ∗
              BTreeRawEdgesSlotsAt btreeLayout24x32 fTop.nodePtr (mtNewLeftEdges curEdges rEdges) ∗
              HeapElemsOwn keyHeap lKeys ((fTop.leftEntries ++ fTop.rightEntries).map Prod.fst) ∗
              HeapElemsOwn valHeap lVals ((fTop.leftEntries ++ fTop.rightEntries).map Prod.snd) ∗
              BTreeParentHdrsAt btreeLayout24x32 fTop.nodePtr 0 curEdges ∗
              BTreeChildrenFocusBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap
                newLeafPtr leafL leafR lowerInit curEdges
                (fTop.leftChildren ++
                  BTreeZipper.plug (lowerInit.map BTreeZipPtrFrame.toPure) (.leaf (leafL ++ leafR)) ::
                  fTop.rightChildren) fTop.holeIdx ∗
              HeapElemsOwn keyHeap rKeys (rEs.map Prod.fst) ∗
              HeapElemsOwn valHeap rVals (rEs.map Prod.snd) ∗
              BTreeParentHdrsAt btreeLayout24x32 fTop.nodePtr (lKeys.length + 1) rEdges ∗
              BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap rEdges rCs ∗
              BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
                gp.nodePtr (zipHoleParent 0#64 upperZ') (zipHoleParentIdx none upperZ')
                rootPtr 0#64 none upperZ' ∗
              deallocOps.pool bNext)))) ?_
          exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
            (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
              (sepConj_mono Entails.rfl hUpInv)))))))
    conv => arg 2; rw [hB27Args]
    refine Entails.trans ?_ hB27
    have hZextR : BitVec.zeroExtend 64 (BitVec.ofNat 16 rEs.length) = BitVec.ofNat 64 rKeys.length := by
      rw [hrKLen]; exact bv64_zext16 (by omega)
    rw [ptsTo_w64_v64, hZextR, ← hpKLen, ← hrKLen, ← hlKLen]
    refine Entails.trans (Entails.of_eq (by
      dsimp only [F_b27, pEdges, curEdges]; sep_perm : _ =
      (((deallocOps.pool bCur ∗
        BTreeRawNodeSlotsAt btreeLayout24x32 gp.nodePtr pVals pKeys pKeys.length ∗
        BTreeRawEdgesSlotsAt btreeLayout24x32 gp.nodePtr pEdges ∗
        BTreeParentHdrsAt btreeLayout24x32 gp.nodePtr 2 pRps ∗
        BTreeRawNodeSlotsAt btreeLayout24x32 fTop.nodePtr lVals lKeys lKeys.length ∗
        BTreeRawEdgesSlotsAt btreeLayout24x32 fTop.nodePtr curEdges ∗
        BTreeRawNodeSlotsAt btreeLayout24x32 rightSibPtr rVals rKeys rKeys.length ∗
        BTreeRawEdgesSlotsAt btreeLayout24x32 rightSibPtr rEdges ∗
        BTreeParentHdrAt btreeLayout24x32 rightSibPtr gp.nodePtr (some 1) ∗
        BTreeParentHdrsAt btreeLayout24x32 rightSibPtr 0 rEdges ∗
        deallocOps.block rightSibPtr 728 ∗
        ptsToUninit (ab 0 + 0x30#64) 8 ∗
        ptsToU64 (ab 0 + 0x38#64) .full (BitVec.ofNat 64 rKeys.length) ∗
        ptsToU64 (ab 0 + 0x40#64) .full (BitVec.ofNat 64 (lowerInit.length + 2)) ∗
        ptsToUninit (ab 0 + 0x110#64) 32 ∗ F_b27) ∗ □ emp) ∗ □ emp))) ?_
    exact Entails.trans (sepConj_elim_left _ _) (sepConj_elim_left _ _)

private theorem rlk_up_loop_b19 {K V B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (targets : BTreeRemoveLeafKvTargets) (atom : CodeAtom)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (handlePtr flagPtr sretPtr rootPtr leafPtr newLeafPtr : BitVec 64)
    (leafEntries : List (K × V)) (z : List (BTreeZipPtrFrame K V))
    (idx : Nat) (flagByte : BitVec 8) (b0 : B)
    (remK : K) (remV : V) (remKbs remVbs : List (BitVec 8))
    (hidx : idx < leafEntries.length)
    (hget : leafEntries[idx]? = some (remK, remV))
    (hLenZ : BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure))
    (hzLt : z.length + 1 < 2 ^ 64)
    (hk : remKbs.length = 24) (hv : remVbs.length = 32)
    (hal : (ab 0).toNat % 16 = 0) (hbd : (ab 0).toNat + 320 ≤ 2 ^ 64) :
    ∀ (n : Nat) (leafL leafR : List (K × V))
      (lowerInit : List (BTreeZipPtrFrame K V))
      (fTop : BTreeZipPtrFrame K V)
      (upperZ : List (BTreeZipPtrFrame K V)) (bCur : B)
      (S_ctxL S_ctxR : SepProp),
      upperZ.length = n →
      fTop.toPure.totalEntries ≤ 4 →
      (S_ctxL ⊢ |==> ptsToUninit (ab 0 + 0xa0#64) 56) →
      (S_ctxR ⊢ |==> ptsToUninit (ab 0 + 0xd8#64) 56) →
      (rlkUpEpiFrame keyHeap valHeap ab handlePtr sretPtr leafPtr newLeafPtr idx leafL.length
         remK remV remKbs remVbs ∗
       ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
       ptsToU8 flagPtr .full flagByte ∗
       ptsToUninit (ab 0 + 0x30#64) 24 ∗
       S_ctxL ∗ S_ctxR ∗ ptsToUninit (ab 0 + 0x110#64) 32 ∗
       BTreeMap24x32UpLoopInv deallocOps keyHeap valHeap rootPtr leafEntries z idx b0
         newLeafPtr leafL leafR lowerInit fTop upperZ bCur) ⊢
        rlkWpBlk deallocOps targets atom cfg ab
          (fun rets => ⌜rets = []⌝ ∗ BTreeMap24x32RemovePostKV deallocOps keyHeap valHeap
              handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z idx flagByte b0 ∗
            |==> allocaRes btreeMap24x32RemoveLeafKv_l2.allocas ab)
          19
          [v64 (BitVec.ofNat 64 fTop.toPure.totalEntries),
           v64 fTop.nodePtr,
           v64 (ab 0 + 0x140#64),
           v64 (BitVec.ofNat 64 (lowerInit.length + 1))] := by
  intro n
  induction n with
  | zero =>
    intro leafL leafR lowerInit fTop upperZ bCur S_ctxL S_ctxR hn hCurLe hCtxL hCtxR
    have hNil : upperZ = [] := List.eq_nil_of_length_eq_zero hn
    subst hNil
    ipm enter as [hEpi, hFlagPtr, hFlag, hSp30, hL, hR, hSp110, hInv]
    ipm have [exists invRest, [pure hFoc, hHdr, hInvRest]] consuming hInv by
      btreeMap24x32UpLoopInv_curParent_focus deallocOps keyHeap valHeap rootPtr leafEntries z idx b0
        newLeafPtr leafL leafR lowerInit fTop [] bCur
    rcases hFoc with ⟨_, hInvPut⟩
    ipm exit
    simp only [zipHoleParent, zipHoleParentIdx, BTreeParentHdrAt, BTreeParentIdxAt,
      btreeLayout24x32_parentPtr, btreeLayout24x32_parentIdxPtr] at hInvPut ⊢
    prog_steps_block
    -- B34: cbnz w8 (curLen)
    prog_steps_block
    have hCmp34 : (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.ofNat 64 fTop.toPure.totalEntries))) != 0#32) =
        decide (0 < fTop.toPure.totalEntries) := by
      match h : fTop.toPure.totalEntries with
      | 0 | 1 | 2 | 3 | 4 => decide
      | _ + 5 => omega
    by_cases hPos : 0 < fTop.toPure.totalEntries
    · have hTrue : (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
          (BitVec.ofNat 64 fTop.toPure.totalEntries))) != 0#32) = true := by
        rw [hCmp34]; simp [hPos]
      prog_branch_true
      refine Entails.trans ?_
        (rlk_up_to_b14 deallocOps keyHeap valHeap targets atom cfg ab
          handlePtr flagPtr sretPtr rootPtr leafPtr newLeafPtr leafEntries z idx leafL.length
          flagByte b0 remK remV remKbs remVbs
          (ptsToUninit (ab 0 + 0x30#64) 24) S_ctxL S_ctxR
          (bupd_intro _) hCtxL hCtxR hget hk hv hal hbd)
      refine Entails.trans (Entails.of_eq (by
        sep_perm : _ =
        (rlkUpEpiFrame keyHeap valHeap ab handlePtr sretPtr leafPtr newLeafPtr idx leafL.length
           remK remV remKbs remVbs ∗
         ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
         ptsToUninit (ab 0 + 0x30#64) 24 ∗ S_ctxL ∗ S_ctxR ∗ ptsToUninit (ab 0 + 0x110#64) 32 ∗
         (((ptsToU64 (fTop.nodePtr + 0x160#64) .full 0#64 ∗
            ptsToUninit (fTop.nodePtr + 0x270#64) 2) ∗ invRest) ∗
          ptsToU8 flagPtr .full flagByte) ∗ □ emp))) ?_
      refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)))))
      refine Entails.trans (sepConj_elim_left _ _) ?_
      refine Entails.trans (sepConj_mono hInvPut Entails.rfl) ?_
      exact btreeMap24x32UpLoopInv_exit_root_pos deallocOps keyHeap valHeap flagPtr rootPtr
        leafEntries z idx flagByte b0 newLeafPtr leafL leafR lowerInit fTop bCur hidx hLenZ hPos
    · have hFalse : (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
          (BitVec.ofNat 64 fTop.toPure.totalEntries))) != 0#32) = false := by
        rw [hCmp34]; simp [hPos]
      have hZeroLen : fTop.toPure.totalEntries = 0 := by omega
      prog_branch_false
      -- B35: *flagPtr := 1#8 -> B14
      prog_steps_block
      refine Entails.trans ?_
        (rlk_up_to_b14 deallocOps keyHeap valHeap targets atom cfg ab
          handlePtr flagPtr sretPtr rootPtr leafPtr newLeafPtr leafEntries z idx leafL.length
          flagByte b0 remK remV remKbs remVbs
          (ptsToUninit (ab 0 + 0x30#64) 24) S_ctxL S_ctxR
          (bupd_intro _) hCtxL hCtxR hget hk hv hal hbd)
      refine Entails.trans (Entails.of_eq (by
        sep_perm : _ =
        (rlkUpEpiFrame keyHeap valHeap ab handlePtr sretPtr leafPtr newLeafPtr idx leafL.length
           remK remV remKbs remVbs ∗
         ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
         ptsToUninit (ab 0 + 0x30#64) 24 ∗ S_ctxL ∗ S_ctxR ∗ ptsToUninit (ab 0 + 0x110#64) 32 ∗
         (((ptsToU64 (fTop.nodePtr + 0x160#64) .full 0#64 ∗
            ptsToUninit (fTop.nodePtr + 0x270#64) 2) ∗ invRest) ∗
          ptsToU8 flagPtr .full 1#8) ∗ □ emp))) ?_
      refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)))))
      refine Entails.trans (sepConj_elim_left _ _) ?_
      refine Entails.trans (sepConj_mono hInvPut Entails.rfl) ?_
      exact btreeMap24x32UpLoopInv_exit_root_empty deallocOps keyHeap valHeap flagPtr rootPtr
        leafEntries z idx flagByte b0 newLeafPtr leafL leafR lowerInit fTop bCur hidx hLenZ hZeroLen
  | succ n' ih =>
    intro leafL leafR lowerInit fTop upperZ bCur S_ctxL S_ctxR hn hCurLe hCtxL hCtxR
    cases upperZ with
    | nil => simp at hn
    | cons gp upperZ' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hn
      ipm enter as [hEpi, hFlagPtr, hFlag, hSp30, hL, hR, hSp110, hInv]
      ipm have [[pure hHoleBnd], hInv] consuming hInv by
        rlk_upLoopInv_gp_holeIdx_le deallocOps keyHeap valHeap rootPtr leafEntries z idx b0
          newLeafPtr leafL leafR lowerInit fTop gp upperZ' bCur
      rcases hHoleBnd with ⟨hGpHoleCap, hCurHBound⟩
      ipm have [exists invRest, [pure hFoc, hHdr, hInvRest]] consuming hInv by
        btreeMap24x32UpLoopInv_curParent_focus deallocOps keyHeap valHeap rootPtr leafEntries z idx b0
          newLeafPtr leafL leafR lowerInit fTop (gp :: upperZ') bCur
      rcases hFoc with ⟨hGpNeAll, hInvPut⟩
      ipm exit
      have hGpNe : gp.nodePtr ≠ 0#64 := hGpNeAll gp upperZ' rfl
      simp only [zipHoleParent, zipHoleParentIdx, BTreeParentHdrAt, BTreeParentIdxAt,
        btreeLayout24x32_parentPtr, btreeLayout24x32_parentIdxPtr] at hInvPut ⊢
      prog_steps_block
      have hNeZero : (gp.nodePtr == 0#64) = false := beq_false_of_ne hGpNe
      prog_branch_false
      -- B20: load parentIdx, store gpH = curH + 1 at [ab 0 + 0x40], cbz parentIdx
      conv => arg 1; rw [ptsToUninit_24_split_3u64 (ab 0 + 0x30#64)]
      have hSp38a : ab 0 + 0x30#64 + 8#64 = ab 0 + 0x38#64 := by rw [BitVec.add_assoc]; rfl
      have hSp40a : ab 0 + 0x30#64 + 16#64 = ab 0 + 0x40#64 := by rw [BitVec.add_assoc]; rfl
      conv => arg 1; rw [hSp38a, hSp40a]
      -- First absorb S_ctxL & S_ctxR into fresh 56B uninit buffers at B20's head `.load`!
      prog_steps 1
      refine Entails.trans (Entails.of_eq (by
        sep_perm : _ =
        ((S_ctxL ∗ S_ctxR) ∗
         (rlkUpEpiFrame keyHeap valHeap ab handlePtr sretPtr leafPtr newLeafPtr idx leafL.length
            remK remV remKbs remVbs ∗
          ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
          ptsToU8 flagPtr .full flagByte ∗
          ptsToUninit (ab 0 + 0x30#64) 8 ∗
          ptsToUninit (ab 0 + 0x38#64) 8 ∗
          ptsToUninit (ab 0 + 0x40#64) 8 ∗
          ptsToUninit (ab 0 + 0x110#64) 32 ∗
          ptsToU64 (fTop.nodePtr + 0x160#64) .full gp.nodePtr ∗
          ptsToU16 (fTop.nodePtr + 0x270#64) .full (BitVec.ofNat 16 gp.holeIdx) ∗
          invRest ∗ □ emp)))) ?_
      refine rlk_wpOps_load_bupd_head (rlk_bupd_ctxLR hCtxL hCtxR) ?_
      conv => arg 1; rw [sepConj_assoc]
      prog_steps_block
      have hCurHAdd : BitVec.ofNat 64 (lowerInit.length + 1) + 1#64 =
          BitVec.ofNat 64 (lowerInit.length + 2) := bv64_add_one (by omega)
      have hCurLenZext :
          BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 fTop.toPure.totalEntries)) =
          BitVec.ofNat 64 fTop.toPure.totalEntries := bv64_zext32_ofNat64 (by omega)
      have hHoleZext16 : BitVec.zeroExtend 64 (BitVec.ofNat 16 gp.holeIdx) =
          BitVec.ofNat 64 gp.holeIdx :=
        bv64_zext16 (by change gp.holeIdx ≤ 11 at hGpHoleCap; omega)
      have hHoleCmp : (BitVec.zeroExtend 32 (BitVec.ofNat 16 gp.holeIdx) == 0#32) =
          decide (gp.holeIdx = 0) := by
        match h : gp.holeIdx with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => decide
        | _ + 12 => change gp.holeIdx ≤ 11 at hGpHoleCap; omega
      by_cases hHolePos : 0 < gp.holeIdx
      · have hFalse : (BitVec.zeroExtend 32 (BitVec.ofNat 16 gp.holeIdx) == 0#32) = false := by
          rw [hHoleCmp]; simp; omega
        prog_branch_false
        conv => arg 2; rw [hCurLenZext, hHoleZext16, hCurHAdd]
        conv => arg 1; rw [hCurHAdd, ptsTo_w64_v64]
        refine Entails.trans ?_
          (rlk_up_left_b21 deallocOps keyHeap valHeap targets atom cfg ab
            handlePtr flagPtr sretPtr rootPtr leafPtr newLeafPtr leafEntries z idx flagByte b0
            remK remV remKbs remVbs leafL leafR lowerInit fTop gp upperZ' bCur
            hidx hget hLenZ hzLt hk hv hal hbd hCurLe hHolePos
            (fun lowerInit' fTop' bNext S_ctxL' S_ctxR' hLe' hL' hR' =>
              ih leafL leafR lowerInit' fTop' upperZ' bNext S_ctxL' S_ctxR' hn hLe' hL' hR'))
        refine Entails.trans (Entails.of_eq (by
          sep_perm : _ =
          (rlkUpEpiFrame keyHeap valHeap ab handlePtr sretPtr leafPtr newLeafPtr idx leafL.length
             remK remV remKbs remVbs ∗
           ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
           ptsToU8 flagPtr .full flagByte ∗
           ptsToUninit (ab 0 + 0x30#64) 8 ∗
           ptsToUninit (ab 0 + 0x38#64) 8 ∗
           ptsToU64 (ab 0 + 0x40#64) .full (BitVec.ofNat 64 (lowerInit.length + 2)) ∗
           ptsToUninit (ab 0 + 0xa0#64) 56 ∗
           ptsToUninit (ab 0 + 0xd8#64) 56 ∗
           ptsToUninit (ab 0 + 0x110#64) 32 ∗
           (((ptsToU64 (fTop.nodePtr + 0x160#64) .full gp.nodePtr ∗
              ptsToU16 (fTop.nodePtr + 0x270#64) .full (BitVec.ofNat 16 gp.holeIdx)) ∗
             invRest) ∗ □ emp)))) ?_
        refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
            (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))))))))
        exact Entails.trans (sepConj_elim_left _ _) hInvPut
      · have hHoleZero : gp.holeIdx = 0 := by omega
        have hTrue : (BitVec.zeroExtend 32 (BitVec.ofNat 16 gp.holeIdx) == 0#32) = true := by
          rw [hHoleCmp]; simp [hHoleZero]
        prog_branch_true
        conv => arg 2; rw [hCurLenZext, hCurHAdd]
        conv => arg 1; rw [hCurHAdd, ptsTo_w64_v64]
        refine Entails.trans ?_
          (rlk_up_right_b24 deallocOps keyHeap valHeap targets atom cfg ab
            handlePtr flagPtr sretPtr rootPtr leafPtr newLeafPtr leafEntries z idx flagByte b0
            remK remV remKbs remVbs leafL leafR lowerInit fTop gp upperZ' bCur
            hidx hget hLenZ hzLt hk hv hal hbd hCurLe hHoleZero
            (fun lowerInit' fTop' bNext S_ctxL' S_ctxR' hLe' hL' hR' =>
              ih leafL leafR lowerInit' fTop' upperZ' bNext S_ctxL' S_ctxR' hn hLe' hL' hR'))
        refine Entails.trans (Entails.of_eq (by
          sep_perm : _ =
          (rlkUpEpiFrame keyHeap valHeap ab handlePtr sretPtr leafPtr newLeafPtr idx leafL.length
             remK remV remKbs remVbs ∗
           ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
           ptsToU8 flagPtr .full flagByte ∗
           ptsToUninit (ab 0 + 0x30#64) 8 ∗
           ptsToUninit (ab 0 + 0x38#64) 8 ∗
           ptsToU64 (ab 0 + 0x40#64) .full (BitVec.ofNat 64 (lowerInit.length + 2)) ∗
           ptsToUninit (ab 0 + 0xa0#64) 56 ∗
           ptsToUninit (ab 0 + 0xd8#64) 56 ∗
           ptsToUninit (ab 0 + 0x110#64) 32 ∗
           (((ptsToU64 (fTop.nodePtr + 0x160#64) .full gp.nodePtr ∗
              ptsToU16 (fTop.nodePtr + 0x270#64) .full (BitVec.ofNat 16 gp.holeIdx)) ∗
             invRest) ∗ □ emp)))) ?_
        refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
            (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))))))))
        exact Entails.trans (sepConj_elim_left _ _) hInvPut

/-! ## 7. Leaf Removal Entry (`B0..B16`) & Top-Level `wpProgCall` -/

private theorem ptsToUninit_320_split_b0 (ab0 : BitVec 64) :
    ptsToUninit ab0 320 =
      (ptsToUninit ab0 8 ∗
       ptsToUninit (ab0 + 8#64) 8 ∗
       ptsToUninit (ab0 + 0x10#64) 32 ∗
       ptsToUninit (ab0 + 0x30#64) 24 ∗
       ptsToUninit (ab0 + 0x48#64) 24 ∗
       ptsToUninit (ab0 + 0x60#64) 16 ∗
       ptsToUninit (ab0 + 0x70#64) 8 ∗
       ptsToUninit (ab0 + 0x78#64) 16 ∗
       ptsToUninit (ab0 + 0x88#64) 16 ∗
       ptsToUninit (ab0 + 0x98#64) 8 ∗
       ptsToUninit (ab0 + 0xa0#64) 56 ∗
       ptsToUninit (ab0 + 0xd8#64) 56 ∗
       ptsToUninit (ab0 + 0x110#64) 32 ∗
       ptsToUninit (ab0 + 0x130#64) 16) := by
  have h1 := ptsToUninit_split ab0 8 312 (by decide)
  have h2 := ptsToUninit_split (ab0 + 8#64) 8 304 (by decide)
  have h3 := ptsToUninit_split (ab0 + 0x10#64) 32 272 (by decide)
  have h4 := ptsToUninit_split (ab0 + 0x30#64) 24 248 (by decide)
  have h5 := ptsToUninit_split (ab0 + 0x48#64) 24 224 (by decide)
  have h6 := ptsToUninit_split (ab0 + 0x60#64) 16 208 (by decide)
  have h7 := ptsToUninit_split (ab0 + 0x70#64) 8 200 (by decide)
  have h8 := ptsToUninit_split (ab0 + 0x78#64) 16 184 (by decide)
  have h9 := ptsToUninit_split (ab0 + 0x88#64) 16 168 (by decide)
  have h10 := ptsToUninit_split (ab0 + 0x98#64) 8 160 (by decide)
  have h11 := ptsToUninit_split (ab0 + 0xa0#64) 56 104 (by decide)
  have h12 := ptsToUninit_split (ab0 + 0xd8#64) 56 48 (by decide)
  have h13 := ptsToUninit_split (ab0 + 0x110#64) 32 16 (by decide)
  have a2 : ab0 + 8#64 + 8#64 = ab0 + 0x10#64 := by rw [BitVec.add_assoc]; rfl
  have a3 : ab0 + 0x10#64 + 32#64 = ab0 + 0x30#64 := by rw [BitVec.add_assoc]; rfl
  have a4 : ab0 + 0x30#64 + 24#64 = ab0 + 0x48#64 := by rw [BitVec.add_assoc]; rfl
  have a5 : ab0 + 0x48#64 + 24#64 = ab0 + 0x60#64 := by rw [BitVec.add_assoc]; rfl
  have a6 : ab0 + 0x60#64 + 16#64 = ab0 + 0x70#64 := by rw [BitVec.add_assoc]; rfl
  have a7 : ab0 + 0x70#64 + 8#64 = ab0 + 0x78#64 := by rw [BitVec.add_assoc]; rfl
  have a8 : ab0 + 0x78#64 + 16#64 = ab0 + 0x88#64 := by rw [BitVec.add_assoc]; rfl
  have a9 : ab0 + 0x88#64 + 16#64 = ab0 + 0x98#64 := by rw [BitVec.add_assoc]; rfl
  have a10 : ab0 + 0x98#64 + 8#64 = ab0 + 0xa0#64 := by rw [BitVec.add_assoc]; rfl
  have a11 : ab0 + 0xa0#64 + 56#64 = ab0 + 0xd8#64 := by rw [BitVec.add_assoc]; rfl
  have a12 : ab0 + 0xd8#64 + 56#64 = ab0 + 0x110#64 := by rw [BitVec.add_assoc]; rfl
  have a13 : ab0 + 0x110#64 + 32#64 = ab0 + 0x130#64 := by rw [BitVec.add_assoc]; rfl
  rw [h1, h2, a2, h3, a3, h4, a4, h5, a5, h6, a6, h7, a7, h8, a8, h9, a9, h10, a10,
      h11, a11, h12, a12, h13, a13]

private theorem ptsTo_24_split_16_8 (p : BitVec 64) {bs : List (BitVec 8)} (hbs : bs.length = 24) :
    ptsTo p .full bs =
      (ptsToU128 p .full (AsmCore.word128OfBytesLE bs 0) ∗
       ptsToU64 (p + 16#64) .full (AsmCore.word64OfBytesLE bs 16)) := by
  have hsp := ptsTo_split_at_eq (base := p) (dq := .full) (bs := bs) (k := 16) (by omega) (by omega)
  have hw0 : ptsTo p .full (bs.take 16) = ptsToU128 p .full (AsmCore.word128OfBytesLE bs 0) := by
    rw [ptsToU128]; congr 1
    simpa using (AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := 0) (by omega)).symm
  have hw1 : ptsTo (p + 16#64) .full (bs.drop 16) =
      ptsToU64 (p + 16#64) .full (AsmCore.word64OfBytesLE bs 16) := by
    rw [ptsToU64]; congr 1
    have hle := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 16) (by omega)
    have htake : (bs.drop 16).take 8 = bs.drop 16 := List.take_of_length_le (by simp [hbs])
    simpa [htake] using hle.symm
  rw [hsp, hw0, hw1]

private theorem rlk_ab0_mod16 {ab : AllocaId → BitVec 64}
    (hLay : FrameChunksAbLayout btreeMap24x32RemoveLeafKv_hints.frameSize
      btreeMap24x32RemoveLeafKv_hints.chunks ab) :
    (ab 0).toNat % 16 = 0 := by
  have hOff : frameChunkAllocaOff btreeMap24x32RemoveLeafKv_hints.frameSize
      btreeMap24x32RemoveLeafKv_hints.chunks 0 = -(416 : Int) := by decide
  have hEq := hLay.ab_eq_callerSp_of_off hOff
  rcases hLay with ⟨sp0, hsp0, rfl⟩
  rw [frameChunksCallerSp_frameChunksAb] at hEq
  rw [hEq]
  change (sp0 - 416#64).toNat % 16 = 0
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

private theorem bv64_b0_key_off (p : BitVec 64) {i : Nat} (hi : i ≤ 11) :
    p + BitVec.ofNat 64 i * 24#64 + 0x168#64 = p + BitVec.ofNat 64 (0x168 + 24 * i) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => bv_omega
  | _ + 12 => omega

private theorem bv64_b0_key_off16 (p : BitVec 64) {i : Nat} (hi : i ≤ 11) :
    p + BitVec.ofNat 64 i * 24#64 + 0x178#64 = p + BitVec.ofNat 64 (0x168 + 24 * i) + 16#64 := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => bv_omega
  | _ + 12 => omega

private theorem bv64_b0_key_off24 (p : BitVec 64) {i : Nat} (hi : i ≤ 11) :
    p + BitVec.ofNat 64 i * 24#64 + 0x180#64 = p + BitVec.ofNat 64 (0x168 + 24 * i) + 24#64 := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => bv_omega
  | _ + 12 => omega

private theorem bv64_b0_val_off (p : BitVec 64) {i : Nat} (hi : i ≤ 11) :
    p + (BitVec.ofNat 64 i <<< 5) = p + BitVec.ofNat 64 (32 * i) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => bv_omega
  | _ + 12 => omega

private theorem bv64_b0_tail_count {idx len : Nat} (hidx : idx < len) (hlen : len ≤ 11) :
    ~~~(BitVec.ofNat 64 idx) + BitVec.zeroExtend 64 (BitVec.ofNat 16 len) =
      BitVec.ofNat 64 (len - 1 - idx) := by
  match len with
  | 0 => omega
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
    match idx with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => first | decide | omega
    | _ + 11 => omega
  | _ + 12 => omega

private theorem bv64_b0_key_bytes {k : Nat} (hk : k ≤ 11) :
    (BitVec.ofNat 64 k + (BitVec.ofNat 64 k <<< 1)) <<< 3 = BitVec.ofNat 64 (24 * k) := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => decide
  | _ + 12 => omega

private theorem bv64_b0_val_bytes {k : Nat} (hk : k ≤ 11) :
    BitVec.ofNat 64 k <<< 5 = BitVec.ofNat 64 (32 * k) := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => decide
  | _ + 12 => omega

private theorem bv32_b0_gt4 {n : Nat} (hn0 : 0 < n) (hn11 : n ≤ 11) :
    (4#32).ult (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 n)) - 1#32 &&& 65535#32) =
      decide (4 < n - 1) := by
  match n with
  | 0 => omega
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => decide
  | _ + 12 => omega

private theorem bv16_b0_sub1 {n : Nat} (hn0 : 0 < n) (hn11 : n ≤ 11) :
    BitVec.truncate 16 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 n)) - 1#32) =
      BitVec.ofNat 16 (n - 1) := by
  match n with
  | 0 => omega
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => decide
  | _ + 12 => omega

private theorem bv64_b0_sub1 {n : Nat} (hn0 : 0 < n) (hn11 : n ≤ 11) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 n)) - 1#32) =
      BitVec.ofNat 64 (n - 1) := by
  match n with
  | 0 => omega
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => decide
  | _ + 12 => omega

private theorem ptsTo_w16_v16 (a : BitVec 64) (v : BitVec 16) :
    ptsTo a .full (Val.encodeLE MemW.w16 (Val.int W.w16 v)) = ptsToU16 a .full v := rfl

private theorem ptsToUninit_32_split_4u64 (p : BitVec 64) :
    ptsToUninit p 32 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗
       ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 8) := by
  have h1 := ptsToUninit_split p 8 24 (by decide)
  have h2 := ptsToUninit_split (p + 8#64) 8 16 (by decide)
  have h3 := ptsToUninit_split (p + 16#64) 8 8 (by decide)
  have a2 : p + 8#64 + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  have a3 : p + 16#64 + 8#64 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
  rw [h1, h2, a2, h3, a3]

private theorem rlk_reclaim_48_3u64 (ab0 v48 v50 v58 : BitVec 64) :
    (ptsToU64 (ab0 + 0x48#64) .full v48 ∗
     ptsToU64 (ab0 + 0x50#64) .full v50 ∗
     ptsToU64 (ab0 + 0x58#64) .full v58) ⊢
      |==> ptsToUninit (ab0 + 0x48#64) 24 := by
  rw [ptsToUninit_24_split_3u64 (ab0 + 0x48#64)]
  have a1 : ab0 + 0x48#64 + 8#64 = ab0 + 0x50#64 := by rw [BitVec.add_assoc]; rfl
  have a2 : ab0 + 0x48#64 + 16#64 = ab0 + 0x58#64 := by rw [BitVec.add_assoc]; rfl
  rw [a1, a2]
  ipm enter as [h1, h2, h3]
  ipm update h1' consuming h1 by ptsToU64_to_uninit (ab0 + 0x48#64) _
  ipm update h2' consuming h2 by ptsToU64_to_uninit (ab0 + 0x50#64) _
  ipm update h3' consuming h3 by ptsToU64_to_uninit (ab0 + 0x58#64) _
  ipm update intro; ipm frame!

private theorem rlk_after_leaf_rebalance_b12 {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (targets : BTreeRemoveLeafKvTargets) (atom : CodeAtom)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (handlePtr flagPtr sretPtr rootPtr leafPtr newLeafPtr : BitVec 64)
    (leafEntries : List (K × V)) (z : List (BTreeZipPtrFrame K V))
    (idx : Nat) (flagByte : BitVec 8) (b0 b1 : B)
    (remK : K) (remV : V) (remKbs remVbs : List (BitVec 8))
    (leafL leafR : List (K × V))
    (fTop : BTreeZipPtrFrame K V) (upperZ : List (BTreeZipPtrFrame K V))
    (S_ctxR : SepProp)
    (hCtxR : S_ctxR ⊢ |==> ptsToUninit (ab 0 + 0xd8#64) 56)
    (hidx : idx < leafEntries.length)
    (hget : leafEntries[idx]? = some (remK, remV))
    (hLenZ : BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure))
    (hzLt : z.length + 1 < 2 ^ 64)
    (hk : remKbs.length = 24) (hv : remVbs.length = 32)
    (hal : (ab 0).toNat % 16 = 0) (hbd : (ab 0).toNat + 320 ≤ 2 ^ 64) :
    (ptsToUninit (ab 0) 8 ∗
     ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
     ptsToUninit (ab 0 + 0x10#64) 32 ∗
     ptsToUninit (ab 0 + 0x30#64) 24 ∗
     ptsToU64 (ab 0 + 0x48#64) .full newLeafPtr ∗
     ptsToU64 (ab 0 + 0x50#64) .full 0#64 ∗
     ptsToU64 (ab 0 + 0x58#64) .full (BitVec.ofNat 64 leafL.length) ∗
     ptsTo (ab 0 + 0x60#64) .full remKbs ∗
     ptsTo (ab 0 + 0x78#64) .full remVbs ∗
     ptsToUninit (ab 0 + 0x98#64) 8 ∗
     ptsToUninit (ab 0 + 0xa0#64) 56 ∗
     S_ctxR ∗
     ptsToUninit (ab 0 + 0x110#64) 32 ∗
     ptsToUninit (ab 0 + 0x130#64) 16 ∗
     ptsToUninit sretPtr 80 ∗
     keyHeap remKbs remK ∗ valHeap remVbs remV ∗
     RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
     ptsToU8 flagPtr .full flagByte ∗
     BTreeMap24x32UpLoopInv deallocOps keyHeap valHeap rootPtr leafEntries z idx b0
       newLeafPtr leafL leafR [] fTop upperZ b1) ⊢
      rlkWpBlk deallocOps targets atom cfg ab
        (fun rets => ⌜rets = []⌝ ∗ BTreeMap24x32RemovePostKV deallocOps keyHeap valHeap
            handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z idx flagByte b0 ∗
          |==> allocaRes btreeMap24x32RemoveLeafKv_l2.allocas ab)
        12 [v64 sretPtr, v64 (ab 0 + 0x140#64)] := by
  -- Extract fTop.nodePtr ≠ 0 and fTop.toPure.totalEntries ≤ 11 via curLen_focus, then put back
  ipm enter as [h0, h8, h10, h30, h48, h50, h58, h60, h78, h98, ha0, hd8, h110, h130,
    hSr, hKH, hVH, hHnd, hFlg, hInv]
  ipm have [exists lenRest, [pure hLenFoc, hCurLen, hLenRest]] consuming hInv by
    btreeMap24x32UpLoopInv_curLen_focus deallocOps keyHeap valHeap rootPtr leafEntries z idx b0
      newLeafPtr leafL leafR [] fTop upperZ b1
  rcases hLenFoc with ⟨hFTopNe, hFTopCap, hLenPut⟩
  ipm have hInv' consuming [hCurLen, hLenRest] by hLenPut
  -- Unfold BTreeMap24x32UpLoopInv to focus newLeafPtr + 0x160 = fTop.nodePtr
  unfold BTreeMap24x32UpLoopInv at *
  ipm have [[pure hInvP], hEdgeZip, hUpZip, hPool] from hyp hInv'
  simp only [List.nil_append] at *
  ipm have [exists eRest, [pure hEPut, hLeafPar, hERest]] consuming hEdgeZip by
    btreeEdgeZipOwnKV_singleton_leaf_parent_focus deallocOps.block keyHeap valHeap
      newLeafPtr leafL leafR (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ) fTop
  ipm exit
  -- Step B12: ldp x25, x20, [sp, #0x48]; ldr x24, [sp, #0x58]; ldr x21, [x25, #0x160]; cbz x21
  prog_steps_block
  have hFTopNe0 : (fTop.nodePtr == 0#64) = false := beq_false_of_ne hFTopNe
  prog_branch_false
  -- Reassemble BTreeMap24x32UpLoopInv and focus fTop.nodePtr + 0x272 for B13
  have hReInv :
      ((ptsToU64 (newLeafPtr + 0x160#64) .full fTop.nodePtr ∗ eRest) ∗
       BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap fTop.nodePtr
         (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ) rootPtr 0#64 none upperZ ∗
       deallocOps.pool b1) ⊢
        BTreeMap24x32UpLoopInv deallocOps keyHeap valHeap rootPtr leafEntries z idx b0
          newLeafPtr leafL leafR [] fTop upperZ b1 := by
    unfold BTreeMap24x32UpLoopInv
    simp only [List.nil_append]
    refine pure_sepConj_intro_left hInvP ?_
    exact sepConj_mono hEPut Entails.rfl
  refine Entails.trans (Entails.of_eq (by
    sep_perm : _ =
    ((((ptsToU64 (newLeafPtr + 0x160#64) .full fTop.nodePtr ∗ eRest) ∗
       BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap fTop.nodePtr
         (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ) rootPtr 0#64 none upperZ ∗
       deallocOps.pool b1) ∗
      (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
       ptsToUninit (ab 0 + 0x10#64) 32 ∗ ptsToUninit (ab 0 + 0x30#64) 24 ∗
       ptsToU64 (ab 0 + 0x48#64) .full newLeafPtr ∗ ptsToU64 (ab 0 + 0x50#64) .full 0#64 ∗
       ptsToU64 (ab 0 + 0x58#64) .full (BitVec.ofNat 64 leafL.length) ∗
       ptsTo (ab 0 + 0x60#64) .full remKbs ∗ ptsTo (ab 0 + 0x78#64) .full remVbs ∗
       ptsToUninit (ab 0 + 0x98#64) 8 ∗ ptsToUninit (ab 0 + 0xa0#64) 56 ∗ S_ctxR ∗
       ptsToUninit (ab 0 + 0x110#64) 32 ∗ ptsToUninit (ab 0 + 0x130#64) 16 ∗
       ptsToUninit sretPtr 80 ∗ keyHeap remKbs remK ∗ valHeap remVbs remV ∗
       RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗ ptsToU8 flagPtr .full flagByte)) ∗ □ emp))) ?_
  refine Entails.trans (sepConj_elim_left _ _) ?_
  refine Entails.trans (sepConj_mono hReInv Entails.rfl) ?_
  ipm enter as [hInv2, hRest]
  ipm have [exists curRest, [pure hCurFoc, hCurLen2, hCurRest]] consuming hInv2 by
    btreeMap24x32UpLoopInv_curLen_focus deallocOps keyHeap valHeap rootPtr leafEntries z idx b0
      newLeafPtr leafL leafR [] fTop upperZ b1
  rcases hCurFoc with ⟨_, _, hCurPut⟩
  ipm exit
  -- Split [ab 0 + 0x10..0x30) into 4 u64s for B13 spills
  conv => arg 1; rw [ptsToUninit_32_split_4u64 (ab 0 + 0x10#64)]
  have h10_8 : ab 0 + 0x10#64 + 8#64 = ab 0 + 0x18#64 := by rw [BitVec.add_assoc]; rfl
  have h10_16 : ab 0 + 0x10#64 + 16#64 = ab 0 + 0x20#64 := by rw [BitVec.add_assoc]; rfl
  have h10_24 : ab 0 + 0x10#64 + 24#64 = ab 0 + 0x28#64 := by rw [BitVec.add_assoc]; rfl
  conv => arg 1; rw [h10_8, h10_16, h10_24]
  -- Step B13: ldrh w8, [fTop.nodePtr + 0x272]; stp sretPtr, 0, [sp, #0x20]; stp newLeafPtr, newEdgeIdx, [sp, #0x10]; cmp w8, #4; b.ls B16
  prog_steps_block
  conv => arg 1; simp only [ptsTo_w64_v64]
  have hFTopCap11 : fTop.toPure.totalEntries ≤ 11 := by
    change fTop.toPure.totalEntries ≤ 11 at hFTopCap; omega
  have hCmp13 :
      (!BitVec.ult 4#32 (BitVec.zeroExtend 32 (BitVec.ofNat 16 fTop.toPure.totalEntries))) =
        decide (fTop.toPure.totalEntries ≤ 4) := by
    match h : fTop.toPure.totalEntries with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => decide
    | _ + 12 => omega
  by_cases hLe4 : fTop.toPure.totalEntries ≤ 4
  · -- Branch B16 -> B19 (upward rebalance loop!)
    have hTrue13 :
        (!BitVec.ult 4#32 (BitVec.zeroExtend 32 (BitVec.ofNat 16 fTop.toPure.totalEntries))) = true := by
      rw [hCmp13]; simp [hLe4]
    prog_branch_true
    -- Reclaim [ab 0 + 0x48..0x60) at B16's head .load (ldr x9, [sp, #0x28])!
    prog_steps 1
    refine Entails.trans (Entails.of_eq (by
      sep_perm : _ =
      ((ptsToU64 (ab 0 + 0x48#64) .full newLeafPtr ∗
        ptsToU64 (ab 0 + 0x50#64) .full 0#64 ∗
        ptsToU64 (ab 0 + 0x58#64) .full (BitVec.ofNat 64 leafL.length)) ∗
       (((ptsToU16 (fTop.nodePtr + 0x272#64) .full (BitVec.ofNat 16 fTop.toPure.totalEntries) ∗ curRest) ∗
         ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
         ptsToU64 (ab 0 + 0x10#64) .full newLeafPtr ∗
         ptsToU64 (ab 0 + 0x18#64) .full (BitVec.ofNat 64 leafL.length) ∗
         ptsToU64 (ab 0 + 0x20#64) .full sretPtr ∗
         ptsToU64 (ab 0 + 0x28#64) .full 0#64 ∗
         ptsToUninit (ab 0 + 0x30#64) 24 ∗
         ptsTo (ab 0 + 0x60#64) .full remKbs ∗ ptsTo (ab 0 + 0x78#64) .full remVbs ∗
         ptsToUninit (ab 0 + 0x98#64) 8 ∗ ptsToUninit (ab 0 + 0xa0#64) 56 ∗ S_ctxR ∗
         ptsToUninit (ab 0 + 0x110#64) 32 ∗ ptsToUninit (ab 0 + 0x130#64) 16 ∗
         ptsToUninit sretPtr 80 ∗ keyHeap remKbs remK ∗ valHeap remVbs remV ∗
         RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗ ptsToU8 flagPtr .full flagByte) ∗ □ emp)))) ?_
    refine rlk_wpOps_load_bupd_head (rlk_reclaim_48_3u64 (ab 0) newLeafPtr 0#64 (BitVec.ofNat 64 leafL.length)) ?_
    prog_steps_block
    have hZextCur : BitVec.zeroExtend 64 (BitVec.ofNat 16 fTop.toPure.totalEntries) =
        BitVec.ofNat 64 fTop.toPure.totalEntries := bv64_zext16 (by omega)
    conv => arg 2; rw [hZextCur]
    refine Entails.trans ?_
      (rlk_up_loop_b19 deallocOps keyHeap valHeap targets atom cfg ab
        handlePtr flagPtr sretPtr rootPtr leafPtr newLeafPtr leafEntries z idx flagByte b0
        remK remV remKbs remVbs hidx hget hLenZ hzLt hk hv hal hbd
        upperZ.length leafL leafR [] fTop upperZ b1
        (ptsToUninit (ab 0 + 0xa0#64) 56) S_ctxR rfl hLe4 (bupd_intro _) hCtxR)
    refine Entails.trans (Entails.of_eq (by
      sep_perm : _ =
      ((ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 0x10#64) .full newLeafPtr ∗
        ptsToU64 (ab 0 + 0x18#64) .full (BitVec.ofNat 64 leafL.length) ∗
        ptsToU64 (ab 0 + 0x20#64) .full sretPtr ∗ ptsToU64 (ab 0 + 0x28#64) .full 0#64 ∗
        ptsToUninit (ab 0 + 0x48#64) 24 ∗
        ptsTo (ab 0 + 0x60#64) .full remKbs ∗ ptsTo (ab 0 + 0x78#64) .full remVbs ∗
        ptsToUninit (ab 0 + 0x98#64) 8 ∗ ptsToUninit (ab 0 + 0x130#64) 16 ∗
        ptsToUninit sretPtr 80 ∗ keyHeap remKbs remK ∗ valHeap remVbs remV ∗
        RustBTreeLeafHandleAt handlePtr leafPtr 0 idx) ∗
       ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
       ptsToU8 flagPtr .full flagByte ∗
       ptsToUninit (ab 0 + 0x30#64) 24 ∗
       ptsToUninit (ab 0 + 0xa0#64) 56 ∗ S_ctxR ∗ ptsToUninit (ab 0 + 0x110#64) 32 ∗
       ((ptsToU16 (fTop.nodePtr + 0x272#64) .full (BitVec.ofNat 16 fTop.toPure.totalEntries) ∗ curRest) ∗
        □ emp)))) ?_
    refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (sepConj_mono Entails.rfl ?_))))))
    exact Entails.trans (sepConj_elim_left _ _) hCurPut
  · -- Branch B14 (parent has ≥ 5 entries -> done!)
    have hFalse13 :
        (!BitVec.ult 4#32 (BitVec.zeroExtend 32 (BitVec.ofNat 16 fTop.toPure.totalEntries))) = false := by
      rw [hCmp13]; simp [hLe4]
    prog_branch_false
    have hS30 :
        (ptsToUninit (ab 0 + 0x30#64) 24 ∗
         ptsToU64 (ab 0 + 0x48#64) .full newLeafPtr ∗
         ptsToU64 (ab 0 + 0x50#64) .full 0#64 ∗
         ptsToU64 (ab 0 + 0x58#64) .full (BitVec.ofNat 64 leafL.length)) ⊢
          |==> ptsToUninit (ab 0 + 0x30#64) 0x30 := by
      rw [ptsToUninit_48_split_24 (ab 0)]
      exact Entails.trans (sepConj_mono Entails.rfl
        (rlk_reclaim_48_3u64 (ab 0) newLeafPtr 0#64 (BitVec.ofNat 64 leafL.length))) (bupd_frame_l _ _)
    have hS98 := rlk_reclaim_s98 (bupd_intro (ptsToUninit (ab 0 + 0xa0#64) 56)) hCtxR
    refine Entails.trans ?_
      (rlk_epilogue_b14 deallocOps keyHeap valHeap targets atom cfg ab
        handlePtr flagPtr sretPtr rootPtr leafPtr newLeafPtr leafEntries z idx leafL.length
        flagByte b0 remK remV remKbs remVbs _ _ hS30 hS98 hget hk hv hal hbd)
    refine Entails.trans (Entails.of_eq (by
      sep_perm : _ =
      (ptsToUninit (ab 0) 8 ∗
       ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
       ptsToU64 (ab 0 + 0x10#64) .full newLeafPtr ∗
       ptsToU64 (ab 0 + 0x18#64) .full (BitVec.ofNat 64 leafL.length) ∗
       ptsToU64 (ab 0 + 0x20#64) .full sretPtr ∗
       ptsToU64 (ab 0 + 0x28#64) .full 0#64 ∗
       (ptsToUninit (ab 0 + 0x30#64) 24 ∗
        ptsToU64 (ab 0 + 0x48#64) .full newLeafPtr ∗
        ptsToU64 (ab 0 + 0x50#64) .full 0#64 ∗
        ptsToU64 (ab 0 + 0x58#64) .full (BitVec.ofNat 64 leafL.length)) ∗
       ptsTo (ab 0 + 0x60#64) .full remKbs ∗
       ptsTo (ab 0 + 0x78#64) .full remVbs ∗
       (ptsToUninit (ab 0 + 0x98#64) 8 ∗ ptsToUninit (ab 0 + 0xa0#64) 56 ∗ S_ctxR ∗
        ptsToUninit (ab 0 + 0x110#64) 32 ∗ ptsToUninit (ab 0 + 0x130#64) 16) ∗
       ptsToUninit sretPtr 80 ∗
       keyHeap remKbs remK ∗ valHeap remVbs remV ∗
       RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
       ((((ptsToU16 (fTop.nodePtr + 0x272#64) .full (BitVec.ofNat 16 fTop.toPure.totalEntries) ∗ curRest) ∗
          ptsToU8 flagPtr .full flagByte) ∗ □ emp))))) ?_
    refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
            (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)))))))))))))
    refine Entails.trans (sepConj_elim_left _ _) ?_
    refine Entails.trans (sepConj_mono hCurPut Entails.rfl) ?_
    exact btreeMap24x32UpLoopInv_exit_ge_min deallocOps keyHeap valHeap flagPtr rootPtr
      leafEntries z idx flagByte b0 newLeafPtr leafL leafR [] fTop upperZ b1 hidx hLenZ
      (by change 5 ≤ fTop.toPure.totalEntries; omega)

private theorem bv64_uxth_add_4 {n : Nat} (hn : n ≤ 11) :
    (!BitVec.ult (BitVec.zeroExtend 64 (BitVec.ofNat 16 n) +
        BitVec.zeroExtend 64 (BitVec.truncate 16 4#64) + 1#64) 12#64) =
      decide (12 ≤ n + 4 + 1) := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => decide
  | _ + 12 => omega

private theorem bv64_5_add_zext16 {n : Nat} (hn : n ≤ 11) :
    (!BitVec.ult (5#64 + BitVec.zeroExtend 64 (BitVec.ofNat 16 n)) 12#64) =
      decide (12 ≤ 4 + n + 1) := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => decide
  | _ + 12 => omega

private theorem rlk_leaf_underflow_left_b3 {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (targets : BTreeRemoveLeafKvTargets) (atom : CodeAtom)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (handlePtr flagPtr sretPtr rootPtr leafPtr : BitVec 64)
    (leafEntries : List (K × V))
    (pFrame : BTreeZipPtrFrame K V) (upperZ : List (BTreeZipPtrFrame K V))
    (idx : Nat) (flagByte : BitVec 8) (b0 : B)
    (remK : K) (remV : V) (remKbs remVbs : List (BitVec 8))
    (hidx : idx < leafEntries.length)
    (hget : leafEntries[idx]? = some (remK, remV))
    (hLenZ : BTreeZipper.LenWf ((pFrame :: upperZ).map BTreeZipPtrFrame.toPure))
    (hHeightZ : BTreeZipper.HeightWf 0 ((pFrame :: upperZ).map BTreeZipPtrFrame.toPure))
    (hzLt : (pFrame :: upperZ).length + 1 < 2 ^ 64)
    (hLeafLen5 : leafEntries.length = 5)
    (hHolePos : 0 < pFrame.holeIdx)
    (hk : remKbs.length = 24) (hv : remVbs.length = 32)
    (hal : (ab 0).toNat % 16 = 0) (hbd : (ab 0).toNat + 320 ≤ 2 ^ 64) :
    (ptsToUninit (ab 0) 8 ∗
     ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
     ptsToUninit (ab 0 + 0x10#64) 32 ∗
     ptsToUninit (ab 0 + 0x30#64) 24 ∗
     ptsToUninit (ab 0 + 0x48#64) 24 ∗
     ptsTo (ab 0 + 0x60#64) .full remKbs ∗
     ptsTo (ab 0 + 0x78#64) .full remVbs ∗
     ptsToUninit (ab 0 + 0x98#64) 8 ∗
     ptsToUninit (ab 0 + 0xa0#64) 56 ∗
     ptsToUninit (ab 0 + 0xd8#64) 56 ∗
     ptsToUninit (ab 0 + 0x110#64) 32 ∗
     ptsToUninit (ab 0 + 0x130#64) 16 ∗
     ptsToUninit sretPtr 80 ∗
     keyHeap remKbs remK ∗ valHeap remVbs remV ∗
     RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
     ptsToU8 flagPtr .full flagByte ∗
     BTreeNodeOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
       leafPtr pFrame.nodePtr (some pFrame.holeIdx)
       (.leaf (leafEntries.take idx ++ leafEntries.drop (idx + 1))) ∗
     BTreeFrameOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
       (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ) leafPtr pFrame ∗
     BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
       pFrame.nodePtr (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ)
       rootPtr 0#64 none upperZ ∗
     deallocOps.pool b0) ⊢
      rlkWpBlk deallocOps targets atom cfg ab
        (fun rets => ⌜rets = []⌝ ∗ BTreeMap24x32RemovePostKV deallocOps keyHeap valHeap
            handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries (pFrame :: upperZ) idx flagByte b0 ∗
          |==> allocaRes btreeMap24x32RemoveLeafKv_l2.allocas ab)
        3 [v64 4#64, v64 0#64, v64 sretPtr, v64 (BitVec.ofNat 64 idx), v64 leafPtr,
           v64 (ab 0 + 0x140#64), v64 pFrame.nodePtr, v64 1#64,
           v64 (BitVec.ofNat 64 pFrame.holeIdx)] := by
  let leafL := leafEntries.take idx
  let leafR := leafEntries.drop (idx + 1)
  have hLeafLLen : leafL.length = idx := by dsimp only [leafL]; simp; omega
  have hLeafUnder4 : (leafL ++ leafR).length = 4 := by
    dsimp only [leafL, leafR]; simp; omega
  have hPfH0 : pFrame.toPure.HeightWf 0 := by simpa [BTreeZipper.HeightWf] using hHeightZ |>.1
  ipm enter as [h0, h8, h10, h30, h48, h60, h78, h98, ha0, hd8, h110, h130,
    hSr, hKH, hVH, hHnd, hFlg, hLeaf, hPFrame, hUpZip, hPool]
  ipm have [exists pLks, exists sep, exists pLps, exists leftSibPtr, exists pLcs, exists leftEs,
            exists pVals, exists pKeys, exists lVals, exists lKeys, exists rVals, exists rKeys,
            [pure hOpen, hPHdr, hPBlk, hPRaw, hPEdges, hPKH, hPVH,
             hPLCh, hPRHdrs, hPRBody,
             hLHdr, hLBlk, hLRaw, hLKH, hLVH,
             hRHdr, hRBlk, hRRaw, hRKH, hRVH]] consuming [hLeaf, hPFrame] by
    btreeMap24x32_leaf_underflow_left_open deallocOps.block keyHeap valHeap
      (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ) leafPtr leafL leafR pFrame hHolePos hPfH0
  rcases hOpen with ⟨hpLks, hpLps, hpLcs, hpLpsLen, hpLcsLen, hpRpsLen, hpRcsLen,
    hPfHoleEq, hpEdgesLen, hpEdgeLeft, hpEdgeLeaf, hLeftSibNe, hLeafNe⟩
  -- Focus pEdges[pLks.length] = leftSibPtr and leftSibPtr's len
  have hpEdgeIdxLt : pLks.length < (pLps ++ leftSibPtr :: leafPtr :: pFrame.rightChildPtrs).length := by
    simp [hpLpsLen]
  have hpEdgeGet : (pLps ++ leftSibPtr :: leafPtr :: pFrame.rightChildPtrs)[pLks.length]'hpEdgeIdxLt = leftSibPtr := by
    rw [List.getElem_append_right (by omega)]; simp [hpLpsLen]
  ipm have [exists pERest, [pure hPEFoc, hPESlot, hPERest]] consuming hPEdges by
    btreeRawEdgesSlotsAt_24x32_focus_edge pFrame.nodePtr
      (pLps ++ leftSibPtr :: leafPtr :: pFrame.rightChildPtrs) pLks.length hpEdgeIdxLt
  rcases hPEFoc with ⟨_, hPECap, hPEPut⟩
  ipm have [exists lRest, [pure hLFoc, hLLen, hLRest]] consuming hLRaw by
    btreeRawNodeSlotsAt_24x32_focus_len leftSibPtr lVals lKeys leftEs.length
  rcases hLFoc with ⟨_, _, _, hLCap, hlKLen, hlKAll, hlVLen, hlVAll, hLPut⟩
  ipm exit
  rw [hpEdgeGet] at hPEPut
  conv => arg 1; rw [hpEdgeGet]
  have hLIdx12 : pLks.length ≤ 12 := by
    simp only [BTREE_MAX_EDGES, BTREE_B] at hPECap; omega
  have hHoleSub : BitVec.ofNat 64 pFrame.holeIdx - 1#64 = BitVec.ofNat 64 pLks.length := by
    rw [hPfHoleEq]; exact bv64_sub_one (by omega)
  have hEdgeAddr : btreeLayout24x32.edgePtr pFrame.nodePtr pLks.length =
      pFrame.nodePtr + ((BitVec.ofNat 64 pFrame.holeIdx - 1#64) <<< 3) + 0x278#64 := by
    rw [hHoleSub]; exact (bv64_edge_addr pFrame.nodePtr hLIdx12).symm
  rw [hEdgeAddr] at hPEPut
  conv => arg 1; rw [hEdgeAddr]
  have hD8_8 : ab 0 + 0xd8#64 + 8#64 = ab 0 + 0xe0#64 := by rw [BitVec.add_assoc]; rfl
  have hD8_16 : ab 0 + 0xd8#64 + 16#64 = ab 0 + 0xe8#64 := by rw [BitVec.add_assoc]; rfl
  have hD8_24 : ab 0 + 0xd8#64 + 24#64 = ab 0 + 0xf0#64 := by rw [BitVec.add_assoc]; rfl
  have hD8_32 : ab 0 + 0xd8#64 + 32#64 = ab 0 + 0xf8#64 := by rw [BitVec.add_assoc]; rfl
  have hD8_40 : ab 0 + 0xd8#64 + 40#64 = ab 0 + 0x100#64 := by rw [BitVec.add_assoc]; rfl
  have hD8_48 : ab 0 + 0xd8#64 + 48#64 = ab 0 + 0x108#64 := by rw [BitVec.add_assoc]; rfl
  let F_b3Stay : SepProp :=
    ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
    ptsToUninit (ab 0 + 0x10#64) 32 ∗ ptsToUninit (ab 0 + 0x30#64) 24 ∗
    ptsToUninit (ab 0 + 0x48#64) 24 ∗
    ptsTo (ab 0 + 0x60#64) .full remKbs ∗ ptsTo (ab 0 + 0x78#64) .full remVbs ∗
    ptsToUninit (ab 0 + 0x98#64) 8 ∗ ptsToUninit (ab 0 + 0xa0#64) 56 ∗
    ptsToUninit (ab 0 + 0x110#64) 32 ∗ ptsToUninit (ab 0 + 0x130#64) 16 ∗
    ptsToUninit sretPtr 80 ∗ keyHeap remKbs remK ∗ valHeap remVbs remV ∗
    RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗ ptsToU8 flagPtr .full flagByte ∗
    BTreeParentHdrAt btreeLayout24x32 pFrame.nodePtr
      (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ) ∗
    deallocOps.block pFrame.nodePtr 728 ∗
    BTreeRawNodeSlotsAt btreeLayout24x32 pFrame.nodePtr pVals pKeys
      (pLks ++ sep :: pFrame.rightEntries).length ∗
    HeapElemsOwn keyHeap pKeys ((pLks ++ sep :: pFrame.rightEntries).map Prod.fst) ∗
    HeapElemsOwn valHeap pVals ((pLks ++ sep :: pFrame.rightEntries).map Prod.snd) ∗
    BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap pFrame.nodePtr 0 pLps pLcs ∗
    BTreeParentHdrsAt btreeLayout24x32 pFrame.nodePtr (pLks.length + 2) pFrame.rightChildPtrs ∗
    BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap
      pFrame.rightChildPtrs pFrame.rightChildren ∗
    BTreeParentHdrAt btreeLayout24x32 leftSibPtr pFrame.nodePtr (some pLks.length) ∗
    deallocOps.block leftSibPtr 632 ∗
    HeapElemsOwn keyHeap lKeys (leftEs.map Prod.fst) ∗
    HeapElemsOwn valHeap lVals (leftEs.map Prod.snd) ∗
    BTreeParentHdrAt btreeLayout24x32 leafPtr pFrame.nodePtr (some (pLks.length + 1)) ∗
    deallocOps.block leafPtr 632 ∗
    BTreeRawNodeSlotsAt btreeLayout24x32 leafPtr rVals rKeys (leafL ++ leafR).length ∗
    HeapElemsOwn keyHeap rKeys ((leafL ++ leafR).map Prod.fst) ∗
    HeapElemsOwn valHeap rVals ((leafL ++ leafR).map Prod.snd) ∗
    BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
      pFrame.nodePtr (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ)
      rootPtr 0#64 none upperZ ∗
    deallocOps.pool b0 ∗ pERest ∗ lRest ∗ □ emp
  refine Entails.trans (Entails.of_eq (by
    dsimp only [F_b3Stay]
    rw [ptsToUninit_56_split_7u64 (ab 0 + 0xd8#64), hD8_8, hD8_16, hD8_24, hD8_32, hD8_40, hD8_48]
    sep_perm : _ =
    (ptsToU64 (pFrame.nodePtr + ((BitVec.ofNat 64 pFrame.holeIdx - 1#64) <<< 3) + 0x278#64) .full leftSibPtr ∗
     ptsToU16 (leftSibPtr + 0x272#64) .full (BitVec.ofNat 16 leftEs.length) ∗
     ptsToUninit (ab 0 + 0xd8#64) 8 ∗ ptsToUninit (ab 0 + 0xe0#64) 8 ∗
     ptsToUninit (ab 0 + 0xe8#64) 8 ∗ ptsToUninit (ab 0 + 0xf0#64) 8 ∗
     ptsToUninit (ab 0 + 0xf8#64) 8 ∗ ptsToUninit (ab 0 + 0x100#64) 8 ∗
     ptsToUninit (ab 0 + 0x108#64) 8 ∗ F_b3Stay))) ?_
  -- Step B3: store 56B BTreeBalancingCtxHdrAt at [ab 0 + 0xd8], load leftSibPtr & leftLen, cmp 12
  prog_steps_block
  have hCtxPack :
      (ptsTo (ab 0 + 0xd8#64) .full (Val.encodeLE MemW.w64 (v64 pFrame.nodePtr)) ∗
       ptsTo (ab 0 + 0xe0#64) .full (Val.encodeLE MemW.w64 (v64 1#64)) ∗
       ptsTo (ab 0 + 0xe8#64) .full (Val.encodeLE MemW.w64 (v64 (BitVec.ofNat 64 pFrame.holeIdx - 1#64))) ∗
       ptsTo (ab 0 + 0xf0#64) .full (Val.encodeLE MemW.w64 (v64 leftSibPtr)) ∗
       ptsTo (ab 0 + 0xf8#64) .full (Val.encodeLE MemW.w64 (v64 0#64)) ∗
       ptsTo (ab 0 + 0x100#64) .full (Val.encodeLE MemW.w64 (v64 leafPtr)) ∗
       ptsTo (ab 0 + 0x108#64) .full (Val.encodeLE MemW.w64 (v64 0#64))) =
        BTreeBalancingCtxHdrAt (ab 0 + 0xd8#64) pFrame.nodePtr 1 pLks.length leftSibPtr 0 leafPtr 0 := by
    have hP := btreeBalancingCtxHdrAt_pack (ab 0 + 0xd8#64) pFrame.nodePtr 1 pLks.length leftSibPtr 0 leafPtr 0
    rw [hD8_8, hD8_16, hD8_24, hD8_32, hD8_40, hD8_48, ← hHoleSub] at hP
    exact hP
  refine Entails.trans (Entails.of_eq (by
    sep_perm : _ =
    ((ptsTo (ab 0 + 0xd8#64) .full (Val.encodeLE MemW.w64 (v64 pFrame.nodePtr)) ∗
      ptsTo (ab 0 + 0xe0#64) .full (Val.encodeLE MemW.w64 (v64 1#64)) ∗
      ptsTo (ab 0 + 0xe8#64) .full (Val.encodeLE MemW.w64 (v64 (BitVec.ofNat 64 pFrame.holeIdx - 1#64))) ∗
      ptsTo (ab 0 + 0xf0#64) .full (Val.encodeLE MemW.w64 (v64 leftSibPtr)) ∗
      ptsTo (ab 0 + 0xf8#64) .full (Val.encodeLE MemW.w64 (v64 0#64)) ∗
      ptsTo (ab 0 + 0x100#64) .full (Val.encodeLE MemW.w64 (v64 leafPtr)) ∗
      ptsTo (ab 0 + 0x108#64) .full (Val.encodeLE MemW.w64 (v64 0#64))) ∗
     ptsToU64 (pFrame.nodePtr + ((BitVec.ofNat 64 pFrame.holeIdx - 1#64) <<< 3) + 0x278#64) .full leftSibPtr ∗
     ptsToU16 (leftSibPtr + 0x272#64) .full (BitVec.ofNat 16 leftEs.length) ∗
     F_b3Stay))) ?_
  conv => arg 1; rw [hCtxPack]
  have hLCap11 : leftEs.length ≤ 11 := by change leftEs.length ≤ 11 at hLCap; omega
  have hCmpB3 := bv64_uxth_add_4 hLCap11
  have hPutBack :
      (ptsToU64 (pFrame.nodePtr + ((BitVec.ofNat 64 pFrame.holeIdx - 1#64) <<< 3) + 0x278#64) .full leftSibPtr ∗
       pERest ∗ ptsToU16 (leftSibPtr + 0x272#64) .full (BitVec.ofNat 16 leftEs.length) ∗ lRest) ⊢
        (BTreeRawEdgesSlotsAt btreeLayout24x32 pFrame.nodePtr
           (pLps ++ leftSibPtr :: leafPtr :: pFrame.rightChildPtrs) ∗
         BTreeRawNodeSlotsAt btreeLayout24x32 leftSibPtr lVals lKeys leftEs.length) := by
    ipm enter as [h1, h2, h3, h4]
    ipm have hPE consuming [h1, h2] by hPEPut
    ipm have hLR consuming [h3, h4] by hLPut
    ipm frame!
  by_cases hGe12 : 12 ≤ leftEs.length + 4 + 1
  · -- Branch B9: bulk_steal_left(ab 0 + 0xd8, 1) -> stp/str [sp, #0x48..0x60) -> B12
    have hTrueB3 : (!BitVec.ult (BitVec.zeroExtend 64 (BitVec.ofNat 16 leftEs.length) +
        BitVec.zeroExtend 64 (BitVec.truncate 16 4#64) + 1#64) 12#64) = true := by
      rw [hCmpB3]; simp [hGe12]
    prog_branch_true
    prog_steps_block
    -- Put pEdges and leftSib raw back, focus pFrame slot pLks.length & leaf len
    let F_b9Rest : SepProp :=
      ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
      ptsToUninit (ab 0 + 0x10#64) 32 ∗ ptsToUninit (ab 0 + 0x30#64) 24 ∗
      ptsToUninit (ab 0 + 0x48#64) 24 ∗
      ptsTo (ab 0 + 0x60#64) .full remKbs ∗ ptsTo (ab 0 + 0x78#64) .full remVbs ∗
      ptsToUninit (ab 0 + 0x98#64) 8 ∗ ptsToUninit (ab 0 + 0xa0#64) 56 ∗
      ptsToUninit (ab 0 + 0x110#64) 32 ∗ ptsToUninit (ab 0 + 0x130#64) 16 ∗
      ptsToUninit sretPtr 80 ∗ keyHeap remKbs remK ∗ valHeap remVbs remV ∗
      RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗ ptsToU8 flagPtr .full flagByte ∗
      BTreeParentHdrAt btreeLayout24x32 pFrame.nodePtr
        (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ) ∗
      deallocOps.block pFrame.nodePtr 728 ∗
      HeapElemsOwn keyHeap pKeys ((pLks ++ sep :: pFrame.rightEntries).map Prod.fst) ∗
      HeapElemsOwn valHeap pVals ((pLks ++ sep :: pFrame.rightEntries).map Prod.snd) ∗
      BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap pFrame.nodePtr 0 pLps pLcs ∗
      BTreeParentHdrsAt btreeLayout24x32 pFrame.nodePtr (pLks.length + 2) pFrame.rightChildPtrs ∗
      BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap
        pFrame.rightChildPtrs pFrame.rightChildren ∗
      BTreeParentHdrAt btreeLayout24x32 leftSibPtr pFrame.nodePtr (some pLks.length) ∗
      deallocOps.block leftSibPtr 632 ∗
      HeapElemsOwn keyHeap lKeys (leftEs.map Prod.fst) ∗
      HeapElemsOwn valHeap lVals (leftEs.map Prod.snd) ∗
      BTreeParentHdrAt btreeLayout24x32 leafPtr pFrame.nodePtr (some (pLks.length + 1)) ∗
      deallocOps.block leafPtr 632 ∗
      HeapElemsOwn keyHeap rKeys ((leafL ++ leafR).map Prod.fst) ∗
      HeapElemsOwn valHeap rVals ((leafL ++ leafR).map Prod.snd) ∗
      BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
        pFrame.nodePtr (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ)
        rootPtr 0#64 none upperZ ∗
      deallocOps.pool b0
    refine Entails.trans (Entails.of_eq (by
      dsimp only [F_b3Stay, F_b9Rest]; sep_perm : _ =
      ((ptsToU64 (pFrame.nodePtr + ((BitVec.ofNat 64 pFrame.holeIdx - 1#64) <<< 3) + 0x278#64) .full leftSibPtr ∗
        pERest ∗ ptsToU16 (leftSibPtr + 0x272#64) .full (BitVec.ofNat 16 leftEs.length) ∗ lRest) ∗
       BTreeBalancingCtxHdrAt (ab 0 + 0xd8#64) pFrame.nodePtr 1 pLks.length leftSibPtr 0 leafPtr 0 ∗
       BTreeRawNodeSlotsAt btreeLayout24x32 pFrame.nodePtr pVals pKeys
         (pLks ++ sep :: pFrame.rightEntries).length ∗
       BTreeRawNodeSlotsAt btreeLayout24x32 leafPtr rVals rKeys (leafL ++ leafR).length ∗
       F_b9Rest ∗ □ emp))) ?_
    refine Entails.trans (sepConj_mono hPutBack Entails.rfl) ?_
    ipm enter as [[hPE, hLRaw], hCtx, hPRaw, hRRaw, hRest, hEmp]
    have hpIdxLt : pLks.length < (pLks ++ sep :: pFrame.rightEntries).length := by simp
    ipm have [exists pSlotRest, [pure hPSF, hSepK, hSepV, hPSRest]] consuming hPRaw by
      btreeRawNodeSlotsAt_24x32_focus_slot pFrame.nodePtr pVals pKeys
        (pLks ++ sep :: pFrame.rightEntries).length pLks.length hpIdxLt
    rcases hPSF with ⟨_, _, _, hPCap, hpKLen, _, hpVLen, _, hSepKLen, hSepVLen, hPSPut⟩
    ipm have [exists rLenRest, [pure hRF, hRLen, hRRest]] consuming hRRaw by
      btreeRawNodeSlotsAt_24x32_focus_len leafPtr rVals rKeys (leafL ++ leafR).length
    rcases hRF with ⟨_, _, _, _, hrKLen, _, hrVLen, _, hRPut⟩
    ipm have hRRaw' consuming [hRLen, hRRest] by hRPut
    ipm exit
    let pSt : RlkBulkStealParam :=
      { ctxPtr := ab 0 + 0xd8#64
        parentPtr := pFrame.nodePtr
        leftEdgeIdx := pLks.length
        childH := 0
        leftPtr := leftSibPtr
        rightPtr := leafPtr
        sepK := pKeys.getD pLks.length []
        sepV := pVals.getD pLks.length []
        lVals := lVals, lKeys := lKeys, rVals := rVals, rKeys := rKeys
        lEdges := [], rEdges := []
        count := 1 }
    apply rlk_call_bulkStealLeft pSt (F :=
      BTreeRawEdgesSlotsAt btreeLayout24x32 pFrame.nodePtr
        (pLps ++ leftSibPtr :: leafPtr :: pFrame.rightChildPtrs) ∗
      pSlotRest ∗ F_b9Rest ∗ □ emp)
    · rfl
    · dsimp only [rlkBulkStealLeftPre, pSt]
      simp only [↓reduceIte, sepConj_emp]
      have hPrePure :
          True ∧ True ∧
          1 ≤ 1 ∧ 1 ≤ lKeys.length ∧
          rKeys.length + 1 ≤ BTREE_CAPACITY ∧ lKeys.length ≤ BTREE_CAPACITY ∧
          pLks.length < BTREE_CAPACITY ∧ 0 + 1 < 2 ^ 64 ∧
          (pKeys.getD pLks.length []).length = 24 ∧ (pVals.getD pLks.length []).length = 32 := by
        refine ⟨trivial, trivial, Nat.le_refl _, by omega, ?_, by omega, ?_, by decide, hSepKLen, hSepVLen⟩
        · change rKeys.length + 1 ≤ 11; omega
        · change pLks.length < 11; change (pLks ++ sep :: pFrame.rightEntries).length ≤ 11 at hPCap
          simp at hPCap; omega
      rw [← hlKLen, ← hrKLen]
      refine Entails.trans (Entails.of_eq (by
        sep_perm : _ =
        ((BTreeBalancingCtxHdrAt (ab 0 + 0xd8#64) pFrame.nodePtr 1 pLks.length leftSibPtr 0 leafPtr 0 ∗
          ptsTo (btreeLayout24x32.keyPtr pFrame.nodePtr pLks.length) .full (pKeys.getD pLks.length []) ∗
          ptsTo (btreeLayout24x32.valPtr pFrame.nodePtr pLks.length) .full (pVals.getD pLks.length []) ∗
          BTreeRawNodeSlotsAt btreeLayout24x32 leftSibPtr lVals lKeys lKeys.length ∗
          BTreeRawNodeSlotsAt btreeLayout24x32 leafPtr rVals rKeys rKeys.length) ∗
         (BTreeRawEdgesSlotsAt btreeLayout24x32 pFrame.nodePtr
            (pLps ++ leftSibPtr :: leafPtr :: pFrame.rightChildPtrs) ∗
          pSlotRest ∗ F_b9Rest ∗ □ emp)))) ?_
      exact sepConj_mono (pure_sepConj_intro_left hPrePure Entails.rfl) Entails.rfl
    -- Post bulk_steal_left: store (leafPtr, 0, idx + 1) at [ab 0 + 0x48..0x60) -> B12
    dsimp only [rlkBulkStealLeftPost, pSt]
    simp only [↓reduceIte, sepConj_emp]
    conv => arg 1; dsimp only [F_b9Rest]; rw [ptsToUninit_24_split_3u64 (ab 0 + 0x48#64)]
    have h48_8 : ab 0 + 0x48#64 + 8#64 = ab 0 + 0x50#64 := by rw [BitVec.add_assoc]; rfl
    have h48_16 : ab 0 + 0x48#64 + 16#64 = ab 0 + 0x58#64 := by rw [BitVec.add_assoc]; rfl
    conv => arg 1; rw [h48_8, h48_16]
    prog_steps_block
    have hIdxAdd : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (sep :: leafL).length := by
      have hl : (sep :: leafL).length = idx + 1 := by simp [hLeafLLen]
      rw [hl]; exact bv64_add_one (by omega)
    conv => arg 1; rw [hIdxAdd]; simp only [ptsTo_w64_v64]
    have hNewKLen : (lKeys.getD (lKeys.length - 1) []).length = 24 := by
      have hi : lKeys.length - 1 < lKeys.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact hlKAll _ (List.getElem_mem hi)
    have hNewVLen : (lVals.getD (lKeys.length - 1) []).length = 32 := by
      have hi : lKeys.length - 1 < lVals.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact hlVAll _ (List.getElem_mem hi)
    have hPRawNew := hPSPut (lKeys.getD (lKeys.length - 1) []) (lVals.getD (lKeys.length - 1) [])
      hNewKLen hNewVLen
    have hUpInv := btreeMap24x32_leaf_stealLeft_to_upLoop deallocOps keyHeap valHeap
      rootPtr leafPtr leftSibPtr leafEntries leafL leafR pLks leftEs sep pLps pLcs pFrame upperZ idx b0
      pVals pKeys lVals lKeys rVals rKeys hLeafNe rfl rfl hLenZ hHeightZ hLeafUnder4
      hpLks hpLps hpLcs hpLpsLen hpLcsLen hpRpsLen hpRcsLen (by omega)
      hpKLen hpVLen hlKLen hlVLen hrKLen
    dsimp only at hUpInv
    let pFrame' : BTreeZipPtrFrame K V :=
      { nodePtr := pFrame.nodePtr
        leftEntries := pLks ++ [leftEs[leftEs.length - 1]'(by omega)]
        rightEntries := pFrame.rightEntries
        leftChildPtrs := pLps ++ [leftSibPtr]
        rightChildPtrs := pFrame.rightChildPtrs
        leftChildren := pLcs ++ [.leaf (bslNewLeft leftEs 1)]
        rightChildren := pFrame.rightChildren }
    refine Entails.trans ?_
      (rlk_after_leaf_rebalance_b12 deallocOps keyHeap valHeap targets atom cfg ab
        handlePtr flagPtr sretPtr rootPtr leafPtr leafPtr leafEntries (pFrame :: upperZ) idx
        flagByte b0 b0 remK remV remKbs remVbs (sep :: leafL) leafR pFrame' upperZ
        (BTreeBalancingCtxHdrAt (ab 0 + 0xd8#64) pFrame.nodePtr 1 pLks.length leftSibPtr 0 leafPtr 0)
        (btreeBalancingCtxHdrAt_to_uninit _ _ _ _ _ _ _ _)
        hidx hget hLenZ hzLt hk hv hal hbd)
    refine Entails.trans (Entails.of_eq (by
      sep_perm : _ =
      (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
       ptsToUninit (ab 0 + 0x10#64) 32 ∗ ptsToUninit (ab 0 + 0x30#64) 24 ∗
       ptsToU64 (ab 0 + 0x48#64) .full leafPtr ∗ ptsToU64 (ab 0 + 0x50#64) .full 0#64 ∗
       ptsToU64 (ab 0 + 0x58#64) .full (BitVec.ofNat 64 (sep :: leafL).length) ∗
       ptsTo (ab 0 + 0x60#64) .full remKbs ∗ ptsTo (ab 0 + 0x78#64) .full remVbs ∗
       ptsToUninit (ab 0 + 0x98#64) 8 ∗ ptsToUninit (ab 0 + 0xa0#64) 56 ∗
       BTreeBalancingCtxHdrAt (ab 0 + 0xd8#64) pFrame.nodePtr 1 pLks.length leftSibPtr 0 leafPtr 0 ∗
       ptsToUninit (ab 0 + 0x110#64) 32 ∗ ptsToUninit (ab 0 + 0x130#64) 16 ∗
       ptsToUninit sretPtr 80 ∗ keyHeap remKbs remK ∗ valHeap remVbs remV ∗
       RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗ ptsToU8 flagPtr .full flagByte ∗
       (((ptsTo (btreeLayout24x32.keyPtr pFrame.nodePtr pLks.length) .full (lKeys.getD (lKeys.length - 1) []) ∗
          ptsTo (btreeLayout24x32.valPtr pFrame.nodePtr pLks.length) .full (lVals.getD (lKeys.length - 1) []) ∗
          pSlotRest) ∗
         (BTreeParentHdrAt btreeLayout24x32 pFrame.nodePtr
            (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ) ∗
          deallocOps.block pFrame.nodePtr 728 ∗
          BTreeRawEdgesSlotsAt btreeLayout24x32 pFrame.nodePtr
            (pLps ++ leftSibPtr :: leafPtr :: pFrame.rightChildPtrs) ∗
          HeapElemsOwn keyHeap pKeys ((pLks ++ sep :: pFrame.rightEntries).map Prod.fst) ∗
          HeapElemsOwn valHeap pVals ((pLks ++ sep :: pFrame.rightEntries).map Prod.snd) ∗
          BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap pFrame.nodePtr 0 pLps pLcs ∗
          BTreeParentHdrsAt btreeLayout24x32 pFrame.nodePtr (pLks.length + 2) pFrame.rightChildPtrs ∗
          BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap
            pFrame.rightChildPtrs pFrame.rightChildren ∗
          BTreeParentHdrAt btreeLayout24x32 leftSibPtr pFrame.nodePtr (some pLks.length) ∗
          deallocOps.block leftSibPtr 632 ∗
          BTreeRawNodeSlotsAt btreeLayout24x32 leftSibPtr
            (bslNewLeft lVals 1) (bslNewLeft lKeys 1) (lKeys.length - 1) ∗
          HeapElemsOwn keyHeap lKeys (leftEs.map Prod.fst) ∗
          HeapElemsOwn valHeap lVals (leftEs.map Prod.snd) ∗
          BTreeParentHdrAt btreeLayout24x32 leafPtr pFrame.nodePtr (some (pLks.length + 1)) ∗
          deallocOps.block leafPtr 632 ∗
          BTreeRawNodeSlotsAt btreeLayout24x32 leafPtr
            (bslNewRight lVals (pVals.getD pLks.length []) rVals 1)
            (bslNewRight lKeys (pKeys.getD pLks.length []) rKeys 1) (rKeys.length + 1) ∗
          HeapElemsOwn keyHeap rKeys ((leafL ++ leafR).map Prod.fst) ∗
          HeapElemsOwn valHeap rVals ((leafL ++ leafR).map Prod.snd) ∗
          BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
            pFrame.nodePtr (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ)
            rootPtr 0#64 none upperZ ∗
          deallocOps.pool b0)) ∗ □ emp)))) ?_
    refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
            (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
              (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
                (sepConj_mono Entails.rfl ?_))))))))))))))))))
    refine Entails.trans (sepConj_elim_left _ _) ?_
    refine Entails.trans (sepConj_mono hPRawNew Entails.rfl) ?_
    exact Entails.trans (Entails.of_eq (by sep_perm)) hUpInv
  · -- Branch B4 -> B8: merge_tracking(sret = ab 0 + 0x48, ctx = ab 0 + 0xd8, isRight = 1, trackedIdx = idx) -> B12
    have hLt12 : leftEs.length + (leafL ++ leafR).length + 1 < 12 := by omega
    have hFalseB3 : (!BitVec.ult (BitVec.zeroExtend 64 (BitVec.ofNat 16 leftEs.length) +
        BitVec.zeroExtend 64 (BitVec.truncate 16 4#64) + 1#64) 12#64) = false := by
      rw [hCmpB3]; simp; omega
    prog_branch_false
    -- Step B4 -> B8 up to bl merge_tracking
    prog_steps_block
    prog_steps_block
    let pEdges := pLps ++ leftSibPtr :: leafPtr :: pFrame.rightChildPtrs
    have hpDrop : pEdges.drop (pLks.length + 2) = pFrame.rightChildPtrs := by
      dsimp only [pEdges]; rw [List.drop_append, hpLpsLen]; simp; omega
    let F_b8 : SepProp :=
      ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
      ptsToUninit (ab 0 + 0x10#64) 32 ∗ ptsToUninit (ab 0 + 0x30#64) 24 ∗
      ptsTo (ab 0 + 0x60#64) .full remKbs ∗ ptsTo (ab 0 + 0x78#64) .full remVbs ∗
      ptsToUninit (ab 0 + 0x98#64) 8 ∗ ptsToUninit (ab 0 + 0xa0#64) 56 ∗
      ptsToUninit (ab 0 + 0x110#64) 32 ∗ ptsToUninit (ab 0 + 0x130#64) 16 ∗
      ptsToUninit sretPtr 80 ∗ keyHeap remKbs remK ∗ valHeap remVbs remV ∗
      RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗ ptsToU8 flagPtr .full flagByte ∗
      BTreeParentHdrAt btreeLayout24x32 pFrame.nodePtr
        (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ) ∗
      deallocOps.block pFrame.nodePtr 728 ∗
      HeapElemsOwn keyHeap pKeys ((pLks ++ sep :: pFrame.rightEntries).map Prod.fst) ∗
      HeapElemsOwn valHeap pVals ((pLks ++ sep :: pFrame.rightEntries).map Prod.snd) ∗
      BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap pFrame.nodePtr 0 pLps pLcs ∗
      BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap
        pFrame.rightChildPtrs pFrame.rightChildren ∗
      BTreeParentHdrAt btreeLayout24x32 leftSibPtr pFrame.nodePtr (some pLks.length) ∗
      deallocOps.block leftSibPtr 632 ∗
      HeapElemsOwn keyHeap lKeys (leftEs.map Prod.fst) ∗
      HeapElemsOwn valHeap lVals (leftEs.map Prod.snd) ∗
      HeapElemsOwn keyHeap rKeys ((leafL ++ leafR).map Prod.fst) ∗
      HeapElemsOwn valHeap rVals ((leafL ++ leafR).map Prod.snd) ∗
      BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
        pFrame.nodePtr (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ)
        rootPtr 0#64 none upperZ ∗
      □ emp
    -- Extract pKeys/pVals/rKeys lengths
    refine Entails.trans (Entails.of_eq (by
      dsimp only [F_b3Stay, F_b8]; sep_perm : _ =
      ((ptsToU64 (pFrame.nodePtr + ((BitVec.ofNat 64 pFrame.holeIdx - 1#64) <<< 3) + 0x278#64) .full leftSibPtr ∗
        pERest ∗ ptsToU16 (leftSibPtr + 0x272#64) .full (BitVec.ofNat 16 leftEs.length) ∗ lRest) ∗
       BTreeRawNodeSlotsAt btreeLayout24x32 pFrame.nodePtr pVals pKeys
         (pLks ++ sep :: pFrame.rightEntries).length ∗
       BTreeRawNodeSlotsAt btreeLayout24x32 leafPtr rVals rKeys (leafL ++ leafR).length ∗
       BTreeBalancingCtxHdrAt (ab 0 + 0xd8#64) pFrame.nodePtr 1 pLks.length leftSibPtr 0 leafPtr 0 ∗
       ptsToUninit (ab 0 + 0x48#64) 24 ∗
       deallocOps.pool b0 ∗
       BTreeParentHdrsAt btreeLayout24x32 pFrame.nodePtr (pLks.length + 2) pFrame.rightChildPtrs ∗
       BTreeParentHdrAt btreeLayout24x32 leafPtr pFrame.nodePtr (some (pLks.length + 1)) ∗
       deallocOps.block leafPtr 632 ∗
       F_b8))) ?_
    refine Entails.trans (sepConj_mono hPutBack Entails.rfl) ?_
    ipm enter as [[hPE, hLRaw], hPRaw, hRRaw, hCtx, h48, hPool, hPRHdrs, hRHdr, hRBlk, hRest]
    ipm have [exists pLenRest, [pure hPF, hPLen, hPRest]] consuming hPRaw by
      btreeRawNodeSlotsAt_24x32_focus_len pFrame.nodePtr pVals pKeys (pLks ++ sep :: pFrame.rightEntries).length
    rcases hPF with ⟨_, _, _, hPCap, hpKLen, _, hpVLen, _, hPPut⟩
    ipm have hPRaw' consuming [hPLen, hPRest] by hPPut
    ipm have [exists rLenRest, [pure hRF, hRLen, hRRest]] consuming hRRaw by
      btreeRawNodeSlotsAt_24x32_focus_len leafPtr rVals rKeys (leafL ++ leafR).length
    rcases hRF with ⟨_, _, _, _, hrKLen, _, hrVLen, _, hRPut⟩
    ipm have hRRaw' consuming [hRLen, hRRest] by hRPut
    ipm exit
    let pM : RlkMergeParam B :=
      { ctxPtr := ab 0 + 0xd8#64
        sretPtr := ab 0 + 0x48#64
        parentPtr := pFrame.nodePtr
        leftEdgeIdx := pLks.length
        childH := 0
        leftPtr := leftSibPtr
        rightPtr := leafPtr
        isRight := true
        trackedIdx := idx
        pVals := pVals, pKeys := pKeys, lVals := lVals, lKeys := lKeys, rVals := rVals, rKeys := rKeys
        pEdges := pEdges, lEdges := [], rEdges := []
        b0 := b0 }
    apply rlk_call_merge pM (F := F_b8 ∗ □ emp)
    · rfl
    · refine Entails.trans ?_ (bupd_intro _)
      dsimp only [rlkMergePre, pM, nodeAllocBytes24x32]
      simp only [↓reduceIte, sepConj_emp]
      have hSret48 := alloca_ab0_sret48_ok hal hbd
      have hPrePure :
          True ∧ True ∧ True ∧ True ∧
          pLks.length < pKeys.length ∧ pKeys.length ≤ BTREE_CAPACITY ∧
          lKeys.length + 1 + rKeys.length ≤ BTREE_CAPACITY ∧
          idx ≤ rKeys.length ∧ 0 + 1 < 2 ^ 64 ∧
          pEdges.length = pKeys.length + 1 ∧
          pEdges[pLks.length]? = some leftSibPtr ∧
          pEdges[pLks.length + 1]? = some leafPtr ∧
          ab 0 + 0x48#64 ≠ 0#64 ∧ (ab 0 + 0x48#64).toNat % 8 = 0 ∧
          (ab 0 + 0x48#64).toNat + 24 ≤ 2 ^ 64 := by
        refine ⟨trivial, trivial, trivial, trivial, ?_, by omega, ?_, by omega, by decide,
          ?_, hpEdgeLeft, hpEdgeLeaf, hSret48.1, hSret48.2.1, hSret48.2.2⟩
        · rw [hpKLen]; simp
        · change lKeys.length + 1 + rKeys.length ≤ 11; omega
        · rw [hpKLen]; exact hpEdgesLen
      rw [hpDrop, ← hpKLen, ← hlKLen, ← hrKLen]
      refine Entails.trans (Entails.of_eq (by
        dsimp only [pEdges]; sep_perm : _ =
        ((BTreeBalancingCtxHdrAt (ab 0 + 0xd8#64) pFrame.nodePtr 1 pLks.length leftSibPtr 0 leafPtr 0 ∗
          ptsToUninit (ab 0 + 0x48#64) 24 ∗
          deallocOps.pool b0 ∗
          BTreeRawNodeSlotsAt btreeLayout24x32 pFrame.nodePtr pVals pKeys pKeys.length ∗
          BTreeRawEdgesSlotsAt btreeLayout24x32 pFrame.nodePtr pEdges ∗
          BTreeParentHdrsAt btreeLayout24x32 pFrame.nodePtr (pLks.length + 2) pFrame.rightChildPtrs ∗
          BTreeRawNodeSlotsAt btreeLayout24x32 leftSibPtr lVals lKeys lKeys.length ∗
          BTreeRawNodeSlotsAt btreeLayout24x32 leafPtr rVals rKeys rKeys.length ∗
          BTreeParentHdrAt btreeLayout24x32 leafPtr pFrame.nodePtr (some (pLks.length + 1)) ∗
          deallocOps.block leafPtr 632) ∗
         (F_b8 ∗ □ emp)))) ?_
      exact sepConj_mono (pure_sepConj_intro_left hPrePure Entails.rfl) Entails.rfl
    -- Post merge_tracking -> br B12
    prog_steps 2
    dsimp only [rlkMergePost, pM, nodeAllocBytes24x32]
    simp only [↓reduceIte, sepConj_emp, Nat.zero_add]
    ipm enter as [[exists b1, [pure hStep, hPool1, hCtx1, hOut48, hPRaw1, hPEdges1, hPRHdrs1, hLRaw1]], [hRest8, hEmp2]]
    ipm exit
    have hOutUnfold :
        BTreeMergeTrackingSretAt (ab 0 + 0x48#64) leftSibPtr 0 (lKeys.length + 1 + idx) =
          (ptsToU64 (ab 0 + 0x48#64) .full leftSibPtr ∗
           ptsToU64 (ab 0 + 0x50#64) .full 0#64 ∗
           ptsToU64 (ab 0 + 0x58#64) .full (BitVec.ofNat 64 (leftEs ++ sep :: leafL).length)) := by
      have hlen : (leftEs ++ sep :: leafL).length = lKeys.length + 1 + idx := by
        simp [hlKLen, hLeafLLen]; omega
      rw [hlen]
      have a1 : ab 0 + 0x48#64 + 8#64 = ab 0 + 0x50#64 := by rw [BitVec.add_assoc]; rfl
      have a2 : ab 0 + 0x48#64 + 16#64 = ab 0 + 0x58#64 := by rw [BitVec.add_assoc]; rfl
      unfold BTreeMergeTrackingSretAt; rw [a1, a2]
    have hUpInv := btreeMap24x32_leaf_mergeLeft_to_upLoop deallocOps keyHeap valHeap
      rootPtr leafPtr leftSibPtr leafEntries leafL leafR pLks leftEs sep pLps pLcs pFrame upperZ
      idx b0 b1 pVals pKeys lVals lKeys rVals rKeys hLeftSibNe rfl rfl hLenZ hHeightZ hLeafUnder4
      hpLks hpLps hpLcs hpLpsLen hpLcsLen hpRpsLen hpRcsLen hLt12 hpKLen hpVLen hlKLen hlVLen hrKLen hStep
    dsimp only at hUpInv
    let pFrame' : BTreeZipPtrFrame K V :=
      { nodePtr := pFrame.nodePtr
        leftEntries := pLks, rightEntries := pFrame.rightEntries
        leftChildPtrs := pLps, rightChildPtrs := pFrame.rightChildPtrs
        leftChildren := pLcs, rightChildren := pFrame.rightChildren }
    refine Entails.trans ?_
      (rlk_after_leaf_rebalance_b12 deallocOps keyHeap valHeap targets atom cfg ab
        handlePtr flagPtr sretPtr rootPtr leafPtr leftSibPtr leafEntries (pFrame :: upperZ) idx
        flagByte b0 b1 remK remV remKbs remVbs (leftEs ++ sep :: leafL) leafR pFrame' upperZ
        (BTreeBalancingCtxHdrAt (ab 0 + 0xd8#64) pFrame.nodePtr 1 pLks.length leftSibPtr 0 leafPtr 0)
        (btreeBalancingCtxHdrAt_to_uninit _ _ _ _ _ _ _ _)
        hidx hget hLenZ hzLt hk hv hal hbd)
    refine Entails.trans (Entails.of_eq (by
      rw [hOutUnfold]; dsimp only [F_b8, pEdges]; sep_perm : _ =
      (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
       ptsToUninit (ab 0 + 0x10#64) 32 ∗ ptsToUninit (ab 0 + 0x30#64) 24 ∗
       ptsToU64 (ab 0 + 0x48#64) .full leftSibPtr ∗ ptsToU64 (ab 0 + 0x50#64) .full 0#64 ∗
       ptsToU64 (ab 0 + 0x58#64) .full (BitVec.ofNat 64 (leftEs ++ sep :: leafL).length) ∗
       ptsTo (ab 0 + 0x60#64) .full remKbs ∗ ptsTo (ab 0 + 0x78#64) .full remVbs ∗
       ptsToUninit (ab 0 + 0x98#64) 8 ∗ ptsToUninit (ab 0 + 0xa0#64) 56 ∗
       BTreeBalancingCtxHdrAt (ab 0 + 0xd8#64) pFrame.nodePtr 1 pLks.length leftSibPtr 0 leafPtr 0 ∗
       ptsToUninit (ab 0 + 0x110#64) 32 ∗ ptsToUninit (ab 0 + 0x130#64) 16 ∗
       ptsToUninit sretPtr 80 ∗ keyHeap remKbs remK ∗ valHeap remVbs remV ∗
       RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗ ptsToU8 flagPtr .full flagByte ∗
       ((((BTreeParentHdrAt btreeLayout24x32 pFrame.nodePtr
            (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ) ∗
          deallocOps.block pFrame.nodePtr 728 ∗
          BTreeRawNodeSlotsAt btreeLayout24x32 pFrame.nodePtr
            (mtNewParent pVals pLks.length) (mtNewParent pKeys pLks.length) (pKeys.length - 1) ∗
          BTreeRawEdgesSlotsAt btreeLayout24x32 pFrame.nodePtr (mtNewParentEdges pEdges pLks.length) ∗
          HeapElemsOwn keyHeap pKeys ((pLks ++ sep :: pFrame.rightEntries).map Prod.fst) ∗
          HeapElemsOwn valHeap pVals ((pLks ++ sep :: pFrame.rightEntries).map Prod.snd) ∗
          BTreeChildrenOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap pFrame.nodePtr 0 pLps pLcs ∗
          BTreeParentHdrsAt btreeLayout24x32 pFrame.nodePtr (pLks.length + 1) (pEdges.drop (pLks.length + 2)) ∗
          BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap
            pFrame.rightChildPtrs pFrame.rightChildren ∗
          BTreeParentHdrAt btreeLayout24x32 leftSibPtr pFrame.nodePtr (some pLks.length) ∗
          deallocOps.block leftSibPtr 632 ∗
          BTreeRawNodeSlotsAt btreeLayout24x32 leftSibPtr
            (mtNewLeft lVals (pVals.getD pLks.length []) rVals)
            (mtNewLeft lKeys (pKeys.getD pLks.length []) rKeys) (lKeys.length + 1 + rKeys.length) ∗
          HeapElemsOwn keyHeap lKeys (leftEs.map Prod.fst) ∗
          HeapElemsOwn valHeap lVals (leftEs.map Prod.snd) ∗
          HeapElemsOwn keyHeap rKeys ((leafL ++ leafR).map Prod.fst) ∗
          HeapElemsOwn valHeap rVals ((leafL ++ leafR).map Prod.snd) ∗
          BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
            pFrame.nodePtr (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ)
            rootPtr 0#64 none upperZ ∗
          deallocOps.pool b1) ∗ □ emp) ∗ □ emp) ∗ □ emp)))) ?_
    refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
            (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
              (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
                (sepConj_mono Entails.rfl ?_))))))))))))))))))
    exact Entails.trans (sepConj_elim_left _ _)
      (Entails.trans (sepConj_elim_left _ _) (Entails.trans (sepConj_elim_left _ _) hUpInv))

private theorem rlk_leaf_underflow_right_b5 {K V B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (targets : BTreeRemoveLeafKvTargets) (atom : CodeAtom)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (handlePtr flagPtr sretPtr rootPtr leafPtr : BitVec 64)
    (leafEntries : List (K × V))
    (pFrame : BTreeZipPtrFrame K V) (upperZ : List (BTreeZipPtrFrame K V))
    (idx : Nat) (flagByte : BitVec 8) (b0 : B)
    (remK : K) (remV : V) (remKbs remVbs : List (BitVec 8))
    (hidx : idx < leafEntries.length)
    (hget : leafEntries[idx]? = some (remK, remV))
    (hLenZ : BTreeZipper.LenWf ((pFrame :: upperZ).map BTreeZipPtrFrame.toPure))
    (hHeightZ : BTreeZipper.HeightWf 0 ((pFrame :: upperZ).map BTreeZipPtrFrame.toPure))
    (hzLt : (pFrame :: upperZ).length + 1 < 2 ^ 64)
    (hLeafLen5 : leafEntries.length = 5)
    (hHoleZero : pFrame.holeIdx = 0)
    (hk : remKbs.length = 24) (hv : remVbs.length = 32)
    (hal : (ab 0).toNat % 16 = 0) (hbd : (ab 0).toNat + 320 ≤ 2 ^ 64) :
    (ptsToUninit (ab 0) 8 ∗
     ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
     ptsToUninit (ab 0 + 0x10#64) 32 ∗
     ptsToUninit (ab 0 + 0x30#64) 24 ∗
     ptsToUninit (ab 0 + 0x48#64) 24 ∗
     ptsTo (ab 0 + 0x60#64) .full remKbs ∗
     ptsTo (ab 0 + 0x78#64) .full remVbs ∗
     ptsToUninit (ab 0 + 0x98#64) 8 ∗
     ptsToUninit (ab 0 + 0xa0#64) 56 ∗
     ptsToUninit (ab 0 + 0xd8#64) 56 ∗
     ptsToUninit (ab 0 + 0x110#64) 32 ∗
     ptsToUninit (ab 0 + 0x130#64) 16 ∗
     ptsToUninit sretPtr 80 ∗
     keyHeap remKbs remK ∗ valHeap remVbs remV ∗
     RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
     ptsToU8 flagPtr .full flagByte ∗
     BTreeNodeOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
       leafPtr pFrame.nodePtr (some 0)
       (.leaf (leafEntries.take idx ++ leafEntries.drop (idx + 1))) ∗
     BTreeFrameOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
       (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ) leafPtr pFrame ∗
     BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
       pFrame.nodePtr (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ)
       rootPtr 0#64 none upperZ ∗
     deallocOps.pool b0) ⊢
      rlkWpBlk deallocOps targets atom cfg ab
        (fun rets => ⌜rets = []⌝ ∗ BTreeMap24x32RemovePostKV deallocOps keyHeap valHeap
            handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries (pFrame :: upperZ) idx flagByte b0 ∗
          |==> allocaRes btreeMap24x32RemoveLeafKv_l2.allocas ab)
        5 [v64 0#64, v64 sretPtr, v64 (BitVec.ofNat 64 idx), v64 leafPtr, v64 5#64,
           v64 (ab 0 + 0x140#64), v64 pFrame.nodePtr, v64 1#64] := by
  let leafL := leafEntries.take idx
  let leafR := leafEntries.drop (idx + 1)
  have hLeafLLen : leafL.length = idx := by dsimp only [leafL]; simp; omega
  have hLeafUnder4 : (leafL ++ leafR).length = 4 := by
    dsimp only [leafL, leafR]; simp; omega
  have hPfH0 : pFrame.toPure.HeightWf 0 := by simpa [BTreeZipper.HeightWf] using hHeightZ |>.1
  have hPosTot : 1 ≤ pFrame.toPure.totalEntries := by
    have hfw := ((btreeZipper_lenWf_cons_iff pFrame.toPure (upperZ.map BTreeZipPtrFrame.toPure)).mp
      (by simpa using hLenZ)).1.1
    cases upperZ <;> simp [BTREE_MIN_LEN, BTREE_B] at hfw <;> omega
  ipm enter as [h0, h8, h10, h30, h48, h60, h78, h98, ha0, hd8, h110, h130,
    hSr, hKH, hVH, hHnd, hFlg, hLeaf, hPFrame, hUpZip, hPool]
  ipm have [exists sep, exists pRks, exists rightSibPtr, exists pRps, exists rightEs, exists pRcs,
            exists pVals, exists pKeys, exists lVals, exists lKeys, exists rVals, exists rKeys,
            [pure hOpen, hPHdr, hPBlk, hPRaw, hPEdges, hPKH, hPVH,
             hPRHdrs, hPRBody,
             hLHdr, hLBlk, hLRaw, hLKH, hLVH,
             hRHdr, hRBlk, hRRaw, hRKH, hRVH]] consuming [hLeaf, hPFrame] by
    btreeMap24x32_leaf_underflow_right_open deallocOps.block keyHeap valHeap
      (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ) leafPtr leafL leafR pFrame
      hHoleZero hPosTot hPfH0
  rcases hOpen with ⟨hleNil, hlpNil, hlcNil, hre, hrp, hrc, hpRpsLen, hpRcsLen,
    hpEdgesLen, hpEdgeLeaf, hpEdgeRight, hLeafNe, hRightSibNe⟩
  -- Focus pFrame's len for B5, edge 1 for B6, and rightSibPtr's len for B6
  ipm have [exists pLRest, [pure hPLFoc, hPLen, hPLRest]] consuming hPRaw by
    btreeRawNodeSlotsAt_24x32_focus_len pFrame.nodePtr pVals pKeys (sep :: pRks).length
  rcases hPLFoc with ⟨_, _, _, hPCap, hpKLen, _, hpVLen, _, hPLPut⟩
  ipm have [exists pERest, [pure hPEFoc, hPESlot, hPERest]] consuming hPEdges by
    btreeRawEdgesSlotsAt_24x32_focus_edge pFrame.nodePtr (leafPtr :: rightSibPtr :: pRps) 1 (by simp)
  rcases hPEFoc with ⟨_, _, hPEPut⟩
  ipm have [exists rRest, [pure hRFoc, hRLen, hRRest]] consuming hRRaw by
    btreeRawNodeSlotsAt_24x32_focus_len rightSibPtr rVals rKeys rightEs.length
  rcases hRFoc with ⟨_, _, _, hRCap, hrKLen, hrKAll, hrVLen, hrVAll, hRPut⟩
  ipm exit
  have hEdge1Addr : btreeLayout24x32.edgePtr pFrame.nodePtr 1 = pFrame.nodePtr + 0x280#64 := rfl
  have hEdge1Get : (leafPtr :: rightSibPtr :: pRps)[1]'(by simp) = rightSibPtr := rfl
  rw [hEdge1Addr, hEdge1Get] at hPEPut
  conv => arg 1; rw [hEdge1Addr, hEdge1Get]
  -- Step B5: ldrh w8, [pFrame.nodePtr + 0x272]; cbz w8
  prog_steps_block
  have hPLenNe0 : (BitVec.zeroExtend 32 (BitVec.ofNat 16 (sep :: pRks).length) == 0#32) = false := by
    match h : (sep :: pRks).length with
    | 0 => simp at h
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => decide
    | _ + 12 => change (sep :: pRks).length ≤ 11 at hPCap; omega
  prog_branch_false
  have hD8_8 : ab 0 + 0xd8#64 + 8#64 = ab 0 + 0xe0#64 := by rw [BitVec.add_assoc]; rfl
  have hD8_16 : ab 0 + 0xd8#64 + 16#64 = ab 0 + 0xe8#64 := by rw [BitVec.add_assoc]; rfl
  have hD8_24 : ab 0 + 0xd8#64 + 24#64 = ab 0 + 0xf0#64 := by rw [BitVec.add_assoc]; rfl
  have hD8_32 : ab 0 + 0xd8#64 + 32#64 = ab 0 + 0xf8#64 := by rw [BitVec.add_assoc]; rfl
  have hD8_40 : ab 0 + 0xd8#64 + 40#64 = ab 0 + 0x100#64 := by rw [BitVec.add_assoc]; rfl
  have hD8_48 : ab 0 + 0xd8#64 + 48#64 = ab 0 + 0x108#64 := by rw [BitVec.add_assoc]; rfl
  let F_b6Stay : SepProp :=
    ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
    ptsToUninit (ab 0 + 0x10#64) 32 ∗ ptsToUninit (ab 0 + 0x30#64) 24 ∗
    ptsToUninit (ab 0 + 0x48#64) 24 ∗
    ptsTo (ab 0 + 0x60#64) .full remKbs ∗ ptsTo (ab 0 + 0x78#64) .full remVbs ∗
    ptsToUninit (ab 0 + 0x98#64) 8 ∗ ptsToUninit (ab 0 + 0xa0#64) 56 ∗
    ptsToUninit (ab 0 + 0x110#64) 32 ∗ ptsToUninit (ab 0 + 0x130#64) 16 ∗
    ptsToUninit sretPtr 80 ∗ keyHeap remKbs remK ∗ valHeap remVbs remV ∗
    RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗ ptsToU8 flagPtr .full flagByte ∗
    BTreeParentHdrAt btreeLayout24x32 pFrame.nodePtr
      (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ) ∗
    deallocOps.block pFrame.nodePtr 728 ∗
    ptsToU16 (pFrame.nodePtr + 0x272#64) .full (BitVec.ofNat 16 (sep :: pRks).length) ∗
    pLRest ∗
    HeapElemsOwn keyHeap pKeys ((sep :: pRks).map Prod.fst) ∗
    HeapElemsOwn valHeap pVals ((sep :: pRks).map Prod.snd) ∗
    BTreeParentHdrsAt btreeLayout24x32 pFrame.nodePtr 2 pRps ∗
    BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap pRps pRcs ∗
    BTreeParentHdrAt btreeLayout24x32 leafPtr pFrame.nodePtr (some 0) ∗
    deallocOps.block leafPtr 632 ∗
    BTreeRawNodeSlotsAt btreeLayout24x32 leafPtr lVals lKeys (leafL ++ leafR).length ∗
    HeapElemsOwn keyHeap lKeys ((leafL ++ leafR).map Prod.fst) ∗
    HeapElemsOwn valHeap lVals ((leafL ++ leafR).map Prod.snd) ∗
    BTreeParentHdrAt btreeLayout24x32 rightSibPtr pFrame.nodePtr (some 1) ∗
    deallocOps.block rightSibPtr 632 ∗
    HeapElemsOwn keyHeap rKeys (rightEs.map Prod.fst) ∗
    HeapElemsOwn valHeap rVals (rightEs.map Prod.snd) ∗
    BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
      pFrame.nodePtr (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ)
      rootPtr 0#64 none upperZ ∗
    deallocOps.pool b0 ∗ pERest ∗ rRest ∗ □ emp
  refine Entails.trans (Entails.of_eq (by
    dsimp only [F_b6Stay]
    rw [ptsToUninit_56_split_7u64 (ab 0 + 0xd8#64), hD8_8, hD8_16, hD8_24, hD8_32, hD8_40, hD8_48]
    sep_perm : _ =
    (ptsToU64 (pFrame.nodePtr + 0x280#64) .full rightSibPtr ∗
     ptsToU16 (rightSibPtr + 0x272#64) .full (BitVec.ofNat 16 rightEs.length) ∗
     ptsToUninit (ab 0 + 0xd8#64) 8 ∗ ptsToUninit (ab 0 + 0xe0#64) 8 ∗
     ptsToUninit (ab 0 + 0xe8#64) 8 ∗ ptsToUninit (ab 0 + 0xf0#64) 8 ∗
     ptsToUninit (ab 0 + 0xf8#64) 8 ∗ ptsToUninit (ab 0 + 0x100#64) 8 ∗
     ptsToUninit (ab 0 + 0x108#64) 8 ∗ F_b6Stay))) ?_
  -- Step B6: load rightSibPtr, store 56B BTreeBalancingCtxHdrAt at [ab 0 + 0xd8], load rightLen, cmp 12
  prog_steps_block
  have hCtxPack :
      (ptsTo (ab 0 + 0xd8#64) .full (Val.encodeLE MemW.w64 (v64 pFrame.nodePtr)) ∗
       ptsTo (ab 0 + 0xe0#64) .full (Val.encodeLE MemW.w64 (v64 1#64)) ∗
       ptsTo (ab 0 + 0xe8#64) .full (Val.encodeLE MemW.w64 (v64 0#64)) ∗
       ptsTo (ab 0 + 0xf0#64) .full (Val.encodeLE MemW.w64 (v64 leafPtr)) ∗
       ptsTo (ab 0 + 0xf8#64) .full (Val.encodeLE MemW.w64 (v64 0#64)) ∗
       ptsTo (ab 0 + 0x100#64) .full (Val.encodeLE MemW.w64 (v64 rightSibPtr)) ∗
       ptsTo (ab 0 + 0x108#64) .full (Val.encodeLE MemW.w64 (v64 0#64))) =
        BTreeBalancingCtxHdrAt (ab 0 + 0xd8#64) pFrame.nodePtr 1 0 leafPtr 0 rightSibPtr 0 := by
    have hP := btreeBalancingCtxHdrAt_pack (ab 0 + 0xd8#64) pFrame.nodePtr 1 0 leafPtr 0 rightSibPtr 0
    rw [hD8_8, hD8_16, hD8_24, hD8_32, hD8_40, hD8_48] at hP
    exact hP
  refine Entails.trans (Entails.of_eq (by
    sep_perm : _ =
    ((ptsTo (ab 0 + 0xd8#64) .full (Val.encodeLE MemW.w64 (v64 pFrame.nodePtr)) ∗
      ptsTo (ab 0 + 0xe0#64) .full (Val.encodeLE MemW.w64 (v64 1#64)) ∗
      ptsTo (ab 0 + 0xe8#64) .full (Val.encodeLE MemW.w64 (v64 0#64)) ∗
      ptsTo (ab 0 + 0xf0#64) .full (Val.encodeLE MemW.w64 (v64 leafPtr)) ∗
      ptsTo (ab 0 + 0xf8#64) .full (Val.encodeLE MemW.w64 (v64 0#64)) ∗
      ptsTo (ab 0 + 0x100#64) .full (Val.encodeLE MemW.w64 (v64 rightSibPtr)) ∗
      ptsTo (ab 0 + 0x108#64) .full (Val.encodeLE MemW.w64 (v64 0#64))) ∗
     ptsToU64 (pFrame.nodePtr + 0x280#64) .full rightSibPtr ∗
     ptsToU16 (rightSibPtr + 0x272#64) .full (BitVec.ofNat 16 rightEs.length) ∗
     F_b6Stay))) ?_
  conv => arg 1; rw [hCtxPack]
  have hRCap11 : rightEs.length ≤ 11 := by change rightEs.length ≤ 11 at hRCap; omega
  have hCmpB6 := bv64_5_add_zext16 hRCap11
  have hPutBack :
      (ptsToU16 (pFrame.nodePtr + 0x272#64) .full (BitVec.ofNat 16 (sep :: pRks).length) ∗ pLRest ∗
       ptsToU64 (pFrame.nodePtr + 0x280#64) .full rightSibPtr ∗ pERest ∗
       ptsToU16 (rightSibPtr + 0x272#64) .full (BitVec.ofNat 16 rightEs.length) ∗ rRest) ⊢
        (BTreeRawNodeSlotsAt btreeLayout24x32 pFrame.nodePtr pVals pKeys (sep :: pRks).length ∗
         BTreeRawEdgesSlotsAt btreeLayout24x32 pFrame.nodePtr (leafPtr :: rightSibPtr :: pRps) ∗
         BTreeRawNodeSlotsAt btreeLayout24x32 rightSibPtr rVals rKeys rightEs.length) := by
    ipm enter as [h1, h2, h3, h4, h5, h6]
    ipm have hPR consuming [h1, h2] by hPLPut
    ipm have hPE consuming [h3, h4] by hPEPut
    ipm have hRR consuming [h5, h6] by hRPut
    ipm frame!
  by_cases hGe12 : 12 ≤ 4 + rightEs.length + 1
  · -- Branch B10 -> B11 -> B12: bulk_steal_right(ab 0 + 0xd8, 1)
    have hTrueB6 : (!BitVec.ult (5#64 + BitVec.zeroExtend 64 (BitVec.ofNat 16 rightEs.length)) 12#64) = true := by
      rw [hCmpB6]; simp [hGe12]
    prog_branch_true
    prog_steps_block
    let F_b10Rest : SepProp :=
      ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
      ptsToUninit (ab 0 + 0x10#64) 32 ∗ ptsToUninit (ab 0 + 0x30#64) 24 ∗
      ptsToUninit (ab 0 + 0x48#64) 24 ∗
      ptsTo (ab 0 + 0x60#64) .full remKbs ∗ ptsTo (ab 0 + 0x78#64) .full remVbs ∗
      ptsToUninit (ab 0 + 0x98#64) 8 ∗ ptsToUninit (ab 0 + 0xa0#64) 56 ∗
      ptsToUninit (ab 0 + 0x110#64) 32 ∗ ptsToUninit (ab 0 + 0x130#64) 16 ∗
      ptsToUninit sretPtr 80 ∗ keyHeap remKbs remK ∗ valHeap remVbs remV ∗
      RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗ ptsToU8 flagPtr .full flagByte ∗
      BTreeParentHdrAt btreeLayout24x32 pFrame.nodePtr
        (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ) ∗
      deallocOps.block pFrame.nodePtr 728 ∗
      HeapElemsOwn keyHeap pKeys ((sep :: pRks).map Prod.fst) ∗
      HeapElemsOwn valHeap pVals ((sep :: pRks).map Prod.snd) ∗
      BTreeParentHdrsAt btreeLayout24x32 pFrame.nodePtr 2 pRps ∗
      BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap pRps pRcs ∗
      BTreeParentHdrAt btreeLayout24x32 leafPtr pFrame.nodePtr (some 0) ∗
      deallocOps.block leafPtr 632 ∗
      HeapElemsOwn keyHeap lKeys ((leafL ++ leafR).map Prod.fst) ∗
      HeapElemsOwn valHeap lVals ((leafL ++ leafR).map Prod.snd) ∗
      BTreeParentHdrAt btreeLayout24x32 rightSibPtr pFrame.nodePtr (some 1) ∗
      deallocOps.block rightSibPtr 632 ∗
      HeapElemsOwn keyHeap rKeys (rightEs.map Prod.fst) ∗
      HeapElemsOwn valHeap rVals (rightEs.map Prod.snd) ∗
      BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
        pFrame.nodePtr (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ)
        rootPtr 0#64 none upperZ ∗
      deallocOps.pool b0
    refine Entails.trans (Entails.of_eq (by
      dsimp only [F_b6Stay, F_b10Rest]; sep_perm : _ =
      ((ptsToU16 (pFrame.nodePtr + 0x272#64) .full (BitVec.ofNat 16 (sep :: pRks).length) ∗ pLRest ∗
        ptsToU64 (pFrame.nodePtr + 0x280#64) .full rightSibPtr ∗ pERest ∗
        ptsToU16 (rightSibPtr + 0x272#64) .full (BitVec.ofNat 16 rightEs.length) ∗ rRest) ∗
       BTreeBalancingCtxHdrAt (ab 0 + 0xd8#64) pFrame.nodePtr 1 0 leafPtr 0 rightSibPtr 0 ∗
       BTreeRawNodeSlotsAt btreeLayout24x32 leafPtr lVals lKeys (leafL ++ leafR).length ∗
       F_b10Rest ∗ □ emp))) ?_
    refine Entails.trans (sepConj_mono hPutBack Entails.rfl) ?_
    ipm enter as [[hPRaw, hPE, hRRaw], hCtx, hLRaw, hRest, hEmp]
    ipm have [exists pSlotRest, [pure hPSF, hSepK, hSepV, hPSRest]] consuming hPRaw by
      btreeRawNodeSlotsAt_24x32_focus_slot pFrame.nodePtr pVals pKeys (sep :: pRks).length 0 (by simp)
    rcases hPSF with ⟨_, _, _, _, _, _, _, _, hSepKLen, hSepVLen, hPSPut⟩
    ipm have [exists lLenRest, [pure hLF, hLLen, hLRest]] consuming hLRaw by
      btreeRawNodeSlotsAt_24x32_focus_len leafPtr lVals lKeys (leafL ++ leafR).length
    rcases hLF with ⟨_, _, _, _, hlKLen, _, hlVLen, _, hLPut⟩
    ipm have hLRaw' consuming [hLLen, hLRest] by hLPut
    ipm exit
    let pSt : RlkBulkStealParam :=
      { ctxPtr := ab 0 + 0xd8#64
        parentPtr := pFrame.nodePtr
        leftEdgeIdx := 0
        childH := 0
        leftPtr := leafPtr
        rightPtr := rightSibPtr
        sepK := pKeys.getD 0 []
        sepV := pVals.getD 0 []
        lVals := lVals, lKeys := lKeys, rVals := rVals, rKeys := rKeys
        lEdges := [], rEdges := []
        count := 1 }
    apply rlk_call_bulkStealRight pSt (F :=
      BTreeRawEdgesSlotsAt btreeLayout24x32 pFrame.nodePtr (leafPtr :: rightSibPtr :: pRps) ∗
      pSlotRest ∗ F_b10Rest ∗ □ emp)
    · rfl
    · dsimp only [rlkBulkStealRightPre, pSt]
      simp only [↓reduceIte, sepConj_emp]
      have hPrePure :
          True ∧ True ∧
          1 ≤ 1 ∧ 1 ≤ rKeys.length ∧
          lKeys.length + 1 ≤ BTREE_CAPACITY ∧ rKeys.length ≤ BTREE_CAPACITY ∧
          (True ∨ 1 ≤ 5) ∧
          0 < BTREE_CAPACITY ∧ 0 + 1 < 2 ^ 64 ∧
          (pKeys.getD 0 []).length = 24 ∧ (pVals.getD 0 []).length = 32 := by
        refine ⟨trivial, trivial, Nat.le_refl _, by omega, ?_, by omega, Or.inl trivial,
          by decide, by decide, hSepKLen, hSepVLen⟩
        change lKeys.length + 1 ≤ 11; omega
      rw [← hlKLen, ← hrKLen]
      refine Entails.trans (Entails.of_eq (by
        sep_perm : _ =
        ((BTreeBalancingCtxHdrAt (ab 0 + 0xd8#64) pFrame.nodePtr 1 0 leafPtr 0 rightSibPtr 0 ∗
          ptsTo (btreeLayout24x32.keyPtr pFrame.nodePtr 0) .full (pKeys.getD 0 []) ∗
          ptsTo (btreeLayout24x32.valPtr pFrame.nodePtr 0) .full (pVals.getD 0 []) ∗
          BTreeRawNodeSlotsAt btreeLayout24x32 leafPtr lVals lKeys lKeys.length ∗
          BTreeRawNodeSlotsAt btreeLayout24x32 rightSibPtr rVals rKeys rKeys.length) ∗
         (BTreeRawEdgesSlotsAt btreeLayout24x32 pFrame.nodePtr (leafPtr :: rightSibPtr :: pRps) ∗
          pSlotRest ∗ F_b10Rest ∗ □ emp)))) ?_
      exact sepConj_mono (pure_sepConj_intro_left hPrePure Entails.rfl) Entails.rfl
    -- Post bulk_steal_right -> br B11 -> store (leafPtr, 0, idx) -> B12
    prog_steps 1
    dsimp only [rlkBulkStealRightPost, pSt]
    simp only [↓reduceIte, sepConj_emp]
    conv => arg 1; dsimp only [F_b10Rest]; rw [ptsToUninit_24_split_3u64 (ab 0 + 0x48#64)]
    have h48_8 : ab 0 + 0x48#64 + 8#64 = ab 0 + 0x50#64 := by rw [BitVec.add_assoc]; rfl
    have h48_16 : ab 0 + 0x48#64 + 16#64 = ab 0 + 0x58#64 := by rw [BitVec.add_assoc]; rfl
    conv => arg 1; rw [h48_8, h48_16]
    prog_steps_block
    conv => arg 1; simp only [ptsTo_w64_v64, Nat.zero_add, Nat.sub_self]
    have hNewKLen : (rKeys.getD 0 []).length = 24 := by
      have hi : 0 < rKeys.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact hrKAll _ (List.getElem_mem hi)
    have hNewVLen : (rVals.getD 0 []).length = 32 := by
      have hi : 0 < rVals.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact hrVAll _ (List.getElem_mem hi)
    have hPRawNew := hPSPut (rKeys.getD 0 []) (rVals.getD 0 []) hNewKLen hNewVLen
    have hUpInv := btreeMap24x32_leaf_stealRight_to_upLoop deallocOps keyHeap valHeap
      rootPtr leafPtr rightSibPtr leafEntries leafL leafR pRks rightEs sep pRps pRcs pFrame upperZ
      idx b0 pVals pKeys lVals lKeys rVals rKeys hLeafNe rfl rfl hLenZ hHeightZ hLeafUnder4
      hleNil hlpNil hlcNil hre hrp hrc hpRpsLen hpRcsLen (by omega)
      hpKLen hpVLen hlKLen hlVLen hrKLen hrVLen
    dsimp only at hUpInv
    let pFrame' : BTreeZipPtrFrame K V :=
      { nodePtr := pFrame.nodePtr
        leftEntries := []
        rightEntries := rightEs[0]'(by omega) :: pRks
        leftChildPtrs := []
        rightChildPtrs := rightSibPtr :: pRps
        leftChildren := []
        rightChildren := .leaf (bsrNewRight rightEs 1) :: pRcs }
    refine Entails.trans ?_
      (rlk_after_leaf_rebalance_b12 deallocOps keyHeap valHeap targets atom cfg ab
        handlePtr flagPtr sretPtr rootPtr leafPtr leafPtr leafEntries (pFrame :: upperZ) idx
        flagByte b0 b0 remK remV remKbs remVbs leafL (leafR ++ [sep]) pFrame' upperZ
        (BTreeBalancingCtxHdrAt (ab 0 + 0xd8#64) pFrame.nodePtr 1 0 leafPtr 0 rightSibPtr 0)
        (btreeBalancingCtxHdrAt_to_uninit _ _ _ _ _ _ _ _)
        hidx hget hLenZ hzLt hk hv hal hbd)
    refine Entails.trans (Entails.of_eq (by
      rw [hLeafLLen]; sep_perm : _ =
      (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
       ptsToUninit (ab 0 + 0x10#64) 32 ∗ ptsToUninit (ab 0 + 0x30#64) 24 ∗
       ptsToU64 (ab 0 + 0x48#64) .full leafPtr ∗ ptsToU64 (ab 0 + 0x50#64) .full 0#64 ∗
       ptsToU64 (ab 0 + 0x58#64) .full (BitVec.ofNat 64 leafL.length) ∗
       ptsTo (ab 0 + 0x60#64) .full remKbs ∗ ptsTo (ab 0 + 0x78#64) .full remVbs ∗
       ptsToUninit (ab 0 + 0x98#64) 8 ∗ ptsToUninit (ab 0 + 0xa0#64) 56 ∗
       BTreeBalancingCtxHdrAt (ab 0 + 0xd8#64) pFrame.nodePtr 1 0 leafPtr 0 rightSibPtr 0 ∗
       ptsToUninit (ab 0 + 0x110#64) 32 ∗ ptsToUninit (ab 0 + 0x130#64) 16 ∗
       ptsToUninit sretPtr 80 ∗ keyHeap remKbs remK ∗ valHeap remVbs remV ∗
       RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗ ptsToU8 flagPtr .full flagByte ∗
       (((ptsTo (btreeLayout24x32.keyPtr pFrame.nodePtr 0) .full (rKeys.getD 0 []) ∗
          ptsTo (btreeLayout24x32.valPtr pFrame.nodePtr 0) .full (rVals.getD 0 []) ∗
          pSlotRest) ∗
         (BTreeParentHdrAt btreeLayout24x32 pFrame.nodePtr
            (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ) ∗
          deallocOps.block pFrame.nodePtr 728 ∗
          BTreeRawEdgesSlotsAt btreeLayout24x32 pFrame.nodePtr (leafPtr :: rightSibPtr :: pRps) ∗
          HeapElemsOwn keyHeap pKeys ((sep :: pRks).map Prod.fst) ∗
          HeapElemsOwn valHeap pVals ((sep :: pRks).map Prod.snd) ∗
          BTreeParentHdrsAt btreeLayout24x32 pFrame.nodePtr 2 pRps ∗
          BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap pRps pRcs ∗
          BTreeParentHdrAt btreeLayout24x32 leafPtr pFrame.nodePtr (some 0) ∗
          deallocOps.block leafPtr 632 ∗
          BTreeRawNodeSlotsAt btreeLayout24x32 leafPtr
            (bsrNewLeft lVals (pVals.getD 0 []) rVals 1)
            (bsrNewLeft lKeys (pKeys.getD 0 []) rKeys 1) (lKeys.length + 1) ∗
          HeapElemsOwn keyHeap lKeys ((leafL ++ leafR).map Prod.fst) ∗
          HeapElemsOwn valHeap lVals ((leafL ++ leafR).map Prod.snd) ∗
          BTreeParentHdrAt btreeLayout24x32 rightSibPtr pFrame.nodePtr (some 1) ∗
          deallocOps.block rightSibPtr 632 ∗
          BTreeRawNodeSlotsAt btreeLayout24x32 rightSibPtr
            (bsrNewRight rVals 1) (bsrNewRight rKeys 1) (rKeys.length - 1) ∗
          HeapElemsOwn keyHeap rKeys (rightEs.map Prod.fst) ∗
          HeapElemsOwn valHeap rVals (rightEs.map Prod.snd) ∗
          BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
            pFrame.nodePtr (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ)
            rootPtr 0#64 none upperZ ∗
          deallocOps.pool b0)) ∗ □ emp)))) ?_
    refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
            (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
              (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
                (sepConj_mono Entails.rfl ?_))))))))))))))))))
    refine Entails.trans (sepConj_elim_left _ _) ?_
    refine Entails.trans (sepConj_mono hPRawNew Entails.rfl) ?_
    exact Entails.trans (Entails.of_eq (by sep_perm)) hUpInv
  · -- Branch B7 -> B8: merge_tracking(sret = ab 0 + 0x48, ctx = ab 0 + 0xd8, isRight = 0, trackedIdx = idx) -> B12
    have hLt12 : (leafL ++ leafR).length + rightEs.length + 1 < 12 := by omega
    have hFalseB6 : (!BitVec.ult (5#64 + BitVec.zeroExtend 64 (BitVec.ofNat 16 rightEs.length)) 12#64) = false := by
      rw [hCmpB6]; simp; omega
    prog_branch_false
    prog_steps_block
    prog_steps_block
    let pEdges := leafPtr :: rightSibPtr :: pRps
    let F_b8 : SepProp :=
      ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
      ptsToUninit (ab 0 + 0x10#64) 32 ∗ ptsToUninit (ab 0 + 0x30#64) 24 ∗
      ptsTo (ab 0 + 0x60#64) .full remKbs ∗ ptsTo (ab 0 + 0x78#64) .full remVbs ∗
      ptsToUninit (ab 0 + 0x98#64) 8 ∗ ptsToUninit (ab 0 + 0xa0#64) 56 ∗
      ptsToUninit (ab 0 + 0x110#64) 32 ∗ ptsToUninit (ab 0 + 0x130#64) 16 ∗
      ptsToUninit sretPtr 80 ∗ keyHeap remKbs remK ∗ valHeap remVbs remV ∗
      RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗ ptsToU8 flagPtr .full flagByte ∗
      BTreeParentHdrAt btreeLayout24x32 pFrame.nodePtr
        (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ) ∗
      deallocOps.block pFrame.nodePtr 728 ∗
      HeapElemsOwn keyHeap pKeys ((sep :: pRks).map Prod.fst) ∗
      HeapElemsOwn valHeap pVals ((sep :: pRks).map Prod.snd) ∗
      BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap pRps pRcs ∗
      BTreeParentHdrAt btreeLayout24x32 leafPtr pFrame.nodePtr (some 0) ∗
      deallocOps.block leafPtr 632 ∗
      HeapElemsOwn keyHeap lKeys ((leafL ++ leafR).map Prod.fst) ∗
      HeapElemsOwn valHeap lVals ((leafL ++ leafR).map Prod.snd) ∗
      HeapElemsOwn keyHeap rKeys (rightEs.map Prod.fst) ∗
      HeapElemsOwn valHeap rVals (rightEs.map Prod.snd) ∗
      BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
        pFrame.nodePtr (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ)
        rootPtr 0#64 none upperZ ∗
      □ emp
    refine Entails.trans (Entails.of_eq (by
      dsimp only [F_b6Stay, F_b8]; sep_perm : _ =
      ((ptsToU16 (pFrame.nodePtr + 0x272#64) .full (BitVec.ofNat 16 (sep :: pRks).length) ∗ pLRest ∗
        ptsToU64 (pFrame.nodePtr + 0x280#64) .full rightSibPtr ∗ pERest ∗
        ptsToU16 (rightSibPtr + 0x272#64) .full (BitVec.ofNat 16 rightEs.length) ∗ rRest) ∗
       BTreeRawNodeSlotsAt btreeLayout24x32 leafPtr lVals lKeys (leafL ++ leafR).length ∗
       BTreeBalancingCtxHdrAt (ab 0 + 0xd8#64) pFrame.nodePtr 1 0 leafPtr 0 rightSibPtr 0 ∗
       ptsToUninit (ab 0 + 0x48#64) 24 ∗
       deallocOps.pool b0 ∗
       BTreeParentHdrsAt btreeLayout24x32 pFrame.nodePtr 2 pRps ∗
       BTreeParentHdrAt btreeLayout24x32 rightSibPtr pFrame.nodePtr (some 1) ∗
       deallocOps.block rightSibPtr 632 ∗
       F_b8))) ?_
    refine Entails.trans (sepConj_mono hPutBack Entails.rfl) ?_
    ipm enter as [[hPRaw, hPE, hRRaw], hLRaw, hCtx, h48, hPool, hPRHdrs, hRHdr, hRBlk, hRest]
    ipm have [exists lLenRest, [pure hLF, hLLen, hLRest]] consuming hLRaw by
      btreeRawNodeSlotsAt_24x32_focus_len leafPtr lVals lKeys (leafL ++ leafR).length
    rcases hLF with ⟨_, _, _, _, hlKLen, _, hlVLen, _, hLPut⟩
    ipm have hLRaw' consuming [hLLen, hLRest] by hLPut
    ipm exit
    let pM : RlkMergeParam B :=
      { ctxPtr := ab 0 + 0xd8#64
        sretPtr := ab 0 + 0x48#64
        parentPtr := pFrame.nodePtr
        leftEdgeIdx := 0
        childH := 0
        leftPtr := leafPtr
        rightPtr := rightSibPtr
        isRight := false
        trackedIdx := idx
        pVals := pVals, pKeys := pKeys, lVals := lVals, lKeys := lKeys, rVals := rVals, rKeys := rKeys
        pEdges := pEdges, lEdges := [], rEdges := []
        b0 := b0 }
    apply rlk_call_merge pM (F := F_b8 ∗ □ emp)
    · rfl
    · refine Entails.trans ?_ (bupd_intro _)
      dsimp only [rlkMergePre, pM, nodeAllocBytes24x32]
      simp only [Bool.false_eq_true, ↓reduceIte, sepConj_emp]
      have hSret48 := alloca_ab0_sret48_ok hal hbd
      have hPrePure :
          True ∧ True ∧ True ∧ True ∧
          0 < pKeys.length ∧ pKeys.length ≤ BTREE_CAPACITY ∧
          lKeys.length + 1 + rKeys.length ≤ BTREE_CAPACITY ∧
          idx ≤ lKeys.length ∧ 0 + 1 < 2 ^ 64 ∧
          pEdges.length = pKeys.length + 1 ∧
          pEdges[0]? = some leafPtr ∧
          pEdges[1]? = some rightSibPtr ∧
          ab 0 + 0x48#64 ≠ 0#64 ∧ (ab 0 + 0x48#64).toNat % 8 = 0 ∧
          (ab 0 + 0x48#64).toNat + 24 ≤ 2 ^ 64 := by
        refine ⟨trivial, trivial, trivial, trivial, ?_, by omega, ?_, by omega, by decide,
          ?_, hpEdgeLeaf, hpEdgeRight, hSret48.1, hSret48.2.1, hSret48.2.2⟩
        · rw [hpKLen]; simp
        · change lKeys.length + 1 + rKeys.length ≤ 11; omega
        · rw [hpKLen]; exact hpEdgesLen
      rw [← hpKLen, ← hlKLen, ← hrKLen]
      refine Entails.trans (Entails.of_eq (by
        dsimp only [pEdges]; sep_perm : _ =
        ((BTreeBalancingCtxHdrAt (ab 0 + 0xd8#64) pFrame.nodePtr 1 0 leafPtr 0 rightSibPtr 0 ∗
          ptsToUninit (ab 0 + 0x48#64) 24 ∗
          deallocOps.pool b0 ∗
          BTreeRawNodeSlotsAt btreeLayout24x32 pFrame.nodePtr pVals pKeys pKeys.length ∗
          BTreeRawEdgesSlotsAt btreeLayout24x32 pFrame.nodePtr pEdges ∗
          BTreeParentHdrsAt btreeLayout24x32 pFrame.nodePtr 2 pRps ∗
          BTreeRawNodeSlotsAt btreeLayout24x32 leafPtr lVals lKeys lKeys.length ∗
          BTreeRawNodeSlotsAt btreeLayout24x32 rightSibPtr rVals rKeys rKeys.length ∗
          BTreeParentHdrAt btreeLayout24x32 rightSibPtr pFrame.nodePtr (some 1) ∗
          deallocOps.block rightSibPtr 632) ∗
         (F_b8 ∗ □ emp)))) ?_
      exact sepConj_mono (pure_sepConj_intro_left hPrePure Entails.rfl) Entails.rfl
    -- Post merge_tracking -> br B12
    prog_steps 2
    dsimp only [rlkMergePost, pM, nodeAllocBytes24x32]
    simp only [Bool.false_eq_true, ↓reduceIte, sepConj_emp, Nat.zero_add]
    ipm enter as [[exists b1, [pure hStep, hPool1, hCtx1, hOut48, hPRaw1, hPEdges1, hPRHdrs1, hLRaw1]], [hRest8, hEmp2]]
    ipm exit
    have hOutUnfold :
        BTreeMergeTrackingSretAt (ab 0 + 0x48#64) leafPtr 0 idx =
          (ptsToU64 (ab 0 + 0x48#64) .full leafPtr ∗
           ptsToU64 (ab 0 + 0x50#64) .full 0#64 ∗
           ptsToU64 (ab 0 + 0x58#64) .full (BitVec.ofNat 64 leafL.length)) := by
      rw [hLeafLLen]
      have a1 : ab 0 + 0x48#64 + 8#64 = ab 0 + 0x50#64 := by rw [BitVec.add_assoc]; rfl
      have a2 : ab 0 + 0x48#64 + 16#64 = ab 0 + 0x58#64 := by rw [BitVec.add_assoc]; rfl
      unfold BTreeMergeTrackingSretAt; rw [a1, a2]
    have hUpInv := btreeMap24x32_leaf_mergeRight_to_upLoop deallocOps keyHeap valHeap
      rootPtr leafPtr rightSibPtr leafEntries leafL leafR pRks rightEs sep pRps pRcs pFrame upperZ
      idx b0 b1 pVals pKeys lVals lKeys rVals rKeys hLeafNe rfl rfl hLenZ hHeightZ hLeafUnder4
      hleNil hlpNil hlcNil hre hrp hrc hpRpsLen hpRcsLen hLt12 hpKLen hpVLen hlKLen hlVLen hrKLen hStep
    dsimp only at hUpInv
    let pFrame' : BTreeZipPtrFrame K V :=
      { nodePtr := pFrame.nodePtr
        leftEntries := [], rightEntries := pRks
        leftChildPtrs := [], rightChildPtrs := pRps
        leftChildren := [], rightChildren := pRcs }
    refine Entails.trans ?_
      (rlk_after_leaf_rebalance_b12 deallocOps keyHeap valHeap targets atom cfg ab
        handlePtr flagPtr sretPtr rootPtr leafPtr leafPtr leafEntries (pFrame :: upperZ) idx
        flagByte b0 b1 remK remV remKbs remVbs leafL (leafR ++ sep :: rightEs) pFrame' upperZ
        (BTreeBalancingCtxHdrAt (ab 0 + 0xd8#64) pFrame.nodePtr 1 0 leafPtr 0 rightSibPtr 0)
        (btreeBalancingCtxHdrAt_to_uninit _ _ _ _ _ _ _ _)
        hidx hget hLenZ hzLt hk hv hal hbd)
    refine Entails.trans (Entails.of_eq (by
      rw [hOutUnfold]; dsimp only [F_b8, pEdges]; sep_perm : _ =
      (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
       ptsToUninit (ab 0 + 0x10#64) 32 ∗ ptsToUninit (ab 0 + 0x30#64) 24 ∗
       ptsToU64 (ab 0 + 0x48#64) .full leafPtr ∗ ptsToU64 (ab 0 + 0x50#64) .full 0#64 ∗
       ptsToU64 (ab 0 + 0x58#64) .full (BitVec.ofNat 64 leafL.length) ∗
       ptsTo (ab 0 + 0x60#64) .full remKbs ∗ ptsTo (ab 0 + 0x78#64) .full remVbs ∗
       ptsToUninit (ab 0 + 0x98#64) 8 ∗ ptsToUninit (ab 0 + 0xa0#64) 56 ∗
       BTreeBalancingCtxHdrAt (ab 0 + 0xd8#64) pFrame.nodePtr 1 0 leafPtr 0 rightSibPtr 0 ∗
       ptsToUninit (ab 0 + 0x110#64) 32 ∗ ptsToUninit (ab 0 + 0x130#64) 16 ∗
       ptsToUninit sretPtr 80 ∗ keyHeap remKbs remK ∗ valHeap remVbs remV ∗
       RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗ ptsToU8 flagPtr .full flagByte ∗
       ((((BTreeParentHdrAt btreeLayout24x32 pFrame.nodePtr
            (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ) ∗
          deallocOps.block pFrame.nodePtr 728 ∗
          BTreeRawNodeSlotsAt btreeLayout24x32 pFrame.nodePtr
            (mtNewParent pVals 0) (mtNewParent pKeys 0) (pKeys.length - 1) ∗
          BTreeRawEdgesSlotsAt btreeLayout24x32 pFrame.nodePtr (mtNewParentEdges pEdges 0) ∗
          HeapElemsOwn keyHeap pKeys ((sep :: pRks).map Prod.fst) ∗
          HeapElemsOwn valHeap pVals ((sep :: pRks).map Prod.snd) ∗
          BTreeParentHdrsAt btreeLayout24x32 pFrame.nodePtr 1 (pEdges.drop 2) ∗
          BTreeChildrenBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap pRps pRcs ∗
          BTreeParentHdrAt btreeLayout24x32 leafPtr pFrame.nodePtr (some 0) ∗
          deallocOps.block leafPtr 632 ∗
          BTreeRawNodeSlotsAt btreeLayout24x32 leafPtr
            (mtNewLeft lVals (pVals.getD 0 []) rVals)
            (mtNewLeft lKeys (pKeys.getD 0 []) rKeys) (lKeys.length + 1 + rKeys.length) ∗
          HeapElemsOwn keyHeap lKeys ((leafL ++ leafR).map Prod.fst) ∗
          HeapElemsOwn valHeap lVals ((leafL ++ leafR).map Prod.snd) ∗
          HeapElemsOwn keyHeap rKeys (rightEs.map Prod.fst) ∗
          HeapElemsOwn valHeap rVals (rightEs.map Prod.snd) ∗
          BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
            pFrame.nodePtr (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ)
            rootPtr 0#64 none upperZ ∗
          deallocOps.pool b1) ∗ □ emp) ∗ □ emp) ∗ □ emp)))) ?_
    refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
            (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
              (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
                (sepConj_mono Entails.rfl ?_))))))))))))))))))
    exact Entails.trans (sepConj_elim_left _ _)
      (Entails.trans (sepConj_elim_left _ _) (Entails.trans (sepConj_elim_left _ _) hUpInv))

private theorem rlk_frameOwnKV_ne_zero {K V : Type} (block : BitVec 64 → Nat → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp) (valHeap : List (BitVec 8) → V → SepProp)
    (gpPtr : BitVec 64) (gpIdx? : Option Nat) (childPtr : BitVec 64) (f : BTreeZipPtrFrame K V) :
    BTreeFrameOwnKV block btreeLayout24x32 keyHeap valHeap gpPtr gpIdx? childPtr f ⊢
      ⌜f.nodePtr ≠ 0#64⌝ ∗ BTreeFrameOwnKV block btreeLayout24x32 keyHeap valHeap gpPtr gpIdx? childPtr f := by
  rw [btreeFrameOwnKV_eq_hdr_body]
  unfold BTreeFrameBodyKV
  ipm enter as [hHdr, exists pVals, exists pKeys, [pure hLens, hBlk, hRaw, hEdg, hKH, hVH, hL, hR]]
  ipm have [exists rest, [pure hFoc, hLen, hRest]] consuming hRaw by
    btreeRawNodeSlotsAt_24x32_focus_len f.nodePtr pVals pKeys (f.leftEntries ++ f.rightEntries).length
  rcases hFoc with ⟨hne, _, _, _, _, _, _, _, hPut⟩
  ipm have hRaw' consuming [hLen, hRest] by hPut
  ipm goal split; · exact hne
  ipm goal split left [hHdr]; · ipm frame!
  ipm goal exists pVals, pKeys
  ipm goal split; · exact hLens
  ipm frame!

private theorem rlk_wpProgCall {K V B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (targets : BTreeRemoveLeafKvTargets) (atom : CodeAtom)
    (cfg : Arm64CallCfg)
    (handlePtr flagPtr sretPtr rootPtr leafPtr : BitVec 64)
    (leafEntries : List (K × V)) (z : List (BTreeZipPtrFrame K V))
    (idx : Nat) (flagByte : BitVec 8) (b0 : B) :
    (⌜BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure) ∧
      BTreeZipper.HeightWf 0 (z.map BTreeZipPtrFrame.toPure) ∧
      (if z.isEmpty then BTreeLenWf true (.leaf leafEntries)
       else BTreeLenWf false (.leaf leafEntries))⌝ ∗
     BTreeMap24x32RemoveCtxAt deallocOps.block keyHeap valHeap
       handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z idx flagByte ∗
     deallocOps.pool b0) ⊢
      wpProgCall arm64V4Arch .erased rlkProg (rlkExt deallocOps targets atom) cfg
        (fun oc _ => onExit oc) 6 0
        [v64 handlePtr, v64 flagPtr, v64 sretPtr]
        (fun rets => matchGprList 0 rets fun _ =>
          BTreeMap24x32RemovePostKV deallocOps keyHeap valHeap
            handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z idx flagByte b0) := by
  prog_inline
  intro ab hLay
  have hal : (ab 0).toNat % 16 = 0 := rlk_ab0_mod16 hLay
  have hAl : btreeMap24x32RemoveLeafKv_l2.allocas = [{ size := 320, align := 16 }] := by decide
  dsimp only [rlkMidFn]
  refine Entails.trans ?_
    (ProofLib.V4.wpFnTerm_mono
      (progArch arm64V4Arch .erased rlkProg (rlkExt deallocOps targets atom) cfg (fun oc _ => onExit oc))
      .erased (rlkExt deallocOps targets atom) cfg btreeMap24x32RemoveLeafKv_l2 ab
      (post1 := fun rets => ⌜rets = []⌝ ∗
        BTreeMap24x32RemovePostKV deallocOps keyHeap valHeap
          handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z idx flagByte b0 ∗
        |==> allocaRes btreeMap24x32RemoveLeafKv_l2.allocas ab)
      (tailPost1 := fun _ => ⌜False⌝)
      (fun rets => by
        refine pure_sepConj_elim_left fun hRets => ?_
        subst hRets
        change _ ⊢ |==> (allocaRes btreeMap24x32RemoveLeafKv_l2.allocas ab ∗
          BTreeMap24x32RemovePostKV deallocOps keyHeap valHeap
            handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z idx flagByte b0)
        exact Entails.trans (bupd_frame_l _ _) (bupd_mono (Entails.of_eq (by sep_perm))))
      (fun _ => by ipm enter as [[pure hF]]; exact False.elim hF)
      (fun _ _ h => h) _)
  conv => arg 1; simp only [midAllocaRes, midAllocaResAux, hAl, allocaRes, allocaResAux, sepConj_emp]
  unfold BTreeMap24x32RemoveCtxAt
  ipm enter as [[[pure hWf], [[pure hCtxP], hHandle, hFlag, hSret, hLeaf, hZip], hPool],
                [[pure hbd], hAlloca]]
  rcases hWf with ⟨hLenZ, hHeightZ, hLenL⟩
  rcases hCtxP with ⟨hidx, hzLt, hsretNe, hsretAl, hsret80⟩
  ipm have [exists valsBs, exists keysBs,
            [pure hOpen, hLeafHdr, hLeafBlk, hkPre, hkDrop, hkUn, hvPre, hvDrop, hvUn,
             hLeafLen, hLeafPad, hRemKH, hRemVH, hRestKH, hRestVH]] consuming hLeaf by
    btreeMap24x32_leaf_remove_open deallocOps.block keyHeap valHeap
      leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) leafEntries hidx
  rcases hOpen with ⟨hLeafNe, hLeafAl, hLeaf632, hLeafCap, hkLen, hkAll, hvLen, hvAll,
    hget, hRemKLen, hRemVLen⟩
  ipm exit
  have hLeafCap11 : leafEntries.length ≤ 11 := by change leafEntries.length ≤ 11 at hLeafCap; omega
  let remK := (leafEntries[idx]'hidx).1
  let remV := (leafEntries[idx]'hidx).2
  let remKbs := keysBs.getD idx []
  let remVbs := valsBs.getD idx []
  have hkDropSplit : (keysBs.drop idx).flatten = remKbs ++ (keysBs.drop (idx + 1)).flatten := by
    have hik : idx < keysBs.length := by omega
    have hcons : keysBs.drop idx = keysBs[idx]'hik :: keysBs.drop (idx + 1) := List.drop_eq_getElem_cons hik
    have hgetK : remKbs = keysBs[idx]'hik := by
      dsimp only [remKbs]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hik]; rfl
    rw [hcons, hgetK]; rfl
  have hvDropSplit : (valsBs.drop idx).flatten = remVbs ++ (valsBs.drop (idx + 1)).flatten := by
    have hiv : idx < valsBs.length := by omega
    have hcons : valsBs.drop idx = valsBs[idx]'hiv :: valsBs.drop (idx + 1) := List.drop_eq_getElem_cons hiv
    have hgetV : remVbs = valsBs[idx]'hiv := by
      dsimp only [remVbs]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiv]; rfl
    rw [hcons, hgetV]; rfl
  have hkDrop1Len : (keysBs.drop (idx + 1)).flatten.length = 24 * (leafEntries.length - (idx + 1)) := by
    rw [allLen_flatten_length (allLen_drop hkAll (idx + 1)), List.length_drop, hkLen, Nat.mul_comm]
  have hvDrop1Len : (valsBs.drop (idx + 1)).flatten.length = 32 * (leafEntries.length - (idx + 1)) := by
    rw [allLen_flatten_length (allLen_drop hvAll (idx + 1)), List.length_drop, hvLen, Nat.mul_comm]
  have hkDropPts :
      ptsTo (leafPtr + BitVec.ofNat 64 (0x168 + 24 * idx)) .full (keysBs.drop idx).flatten =
        (ptsToU128 (leafPtr + BitVec.ofNat 64 (0x168 + 24 * idx)) .full
            (AsmCore.word128OfBytesLE remKbs 0) ∗
         ptsToU64 (leafPtr + BitVec.ofNat 64 (0x168 + 24 * idx) + 16#64) .full
            (AsmCore.word64OfBytesLE remKbs 16) ∗
         ptsTo (leafPtr + BitVec.ofNat 64 (0x168 + 24 * idx) + 24#64) .full
            (keysBs.drop (idx + 1)).flatten) := by
    have hkl : remKbs.length = 24 := hRemKLen
    rw [hkDropSplit, ptsTo_append (by omega), hkl, ptsTo_24_split_16_8 _ hkl, sepConj_assoc]
  have hvDropPts :
      ptsTo (leafPtr + BitVec.ofNat 64 (32 * idx)) .full (valsBs.drop idx).flatten =
        (ptsToU128 (leafPtr + BitVec.ofNat 64 (32 * idx)) .full
            (AsmCore.word128OfBytesLE remVbs 0) ∗
         ptsToU128 (leafPtr + BitVec.ofNat 64 (32 * idx) + 16#64) .full
            (AsmCore.word128OfBytesLE remVbs 16) ∗
         ptsTo (leafPtr + BitVec.ofNat 64 (32 * idx) + 32#64) .full
            (valsBs.drop (idx + 1)).flatten) := by
    have hvl : remVbs.length = 32 := hRemVLen
    rw [hvDropSplit, ptsTo_append (by omega), hvl, ptsTo_32_split_2v128 hvl, sepConj_assoc]
  have hHandleUnfold :
      RustBTreeLeafHandleAt handlePtr leafPtr 0 idx =
        (ptsToU64 handlePtr .full leafPtr ∗
         ptsToU64 (handlePtr + 8#64) .full 0#64 ∗
         ptsToU64 (handlePtr + 16#64) .full (BitVec.ofNat 64 idx)) := rfl
  conv => arg 1; rw [ptsToUninit_320_split_b0 (ab 0), hkDropPts, hvDropPts, hHandleUnfold]
  -- Step B0 up to first memmove (keys)
  prog_steps_block
  -- Rejoin remKbs into [ab 0 + 0x60] and keysBs.drop idx for memmove #1
  have hAb60Join :
      (ptsTo (ab 0 + 0x60#64) .full (Val.encodeLE MemW.w128 (Val.v128 (AsmCore.word128OfBytesLE remKbs 0))) ∗
       ptsTo (ab 0 + 0x70#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 (AsmCore.word64OfBytesLE remKbs 16)))) =
        ptsTo (ab 0 + 0x60#64) .full remKbs := by
    have h := (ptsTo_24_split_16_8 (ab 0 + 0x60#64) hRemKLen).symm
    have ha : ab 0 + 0x60#64 + 16#64 = ab 0 + 0x70#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha] at h; exact h
  have hKeyOff : leafPtr + BitVec.ofNat 64 idx * 24#64 + 0x168#64 =
      leafPtr + BitVec.ofNat 64 (0x168 + 24 * idx) := bv64_b0_key_off leafPtr (by omega)
  have hKeyOff24 : leafPtr + BitVec.ofNat 64 idx * 24#64 + 0x180#64 =
      leafPtr + BitVec.ofNat 64 (0x168 + 24 * idx) + 24#64 := bv64_b0_key_off24 leafPtr (by omega)
  have hTailCnt : ~~~(BitVec.ofNat 64 idx) + BitVec.zeroExtend 64 (BitVec.ofNat 16 leafEntries.length) =
      BitVec.ofNat 64 (leafEntries.length - 1 - idx) := bv64_b0_tail_count hidx hLeafCap11
  have hKeyBytes :
      ((~~~(BitVec.ofNat 64 idx) + BitVec.zeroExtend 64 (BitVec.ofNat 16 leafEntries.length)) +
       ((~~~(BitVec.ofNat 64 idx) + BitVec.zeroExtend 64 (BitVec.ofNat 16 leafEntries.length)) <<< 1)) <<< 3 =
      BitVec.ofNat 64 (24 * (leafEntries.length - 1 - idx)) := by
    rw [hTailCnt]; exact bv64_b0_key_bytes (by omega)
  have hKeySubLen : leafEntries.length - (idx + 1) = leafEntries.length - 1 - idx := by omega
  have hkSrcLen : (keysBs.drop (idx + 1)).flatten.length = 24 * (leafEntries.length - 1 - idx) := by
    rw [hkDrop1Len, hKeySubLen]
  have hkOldLen : (keysBs.drop idx).flatten.length = 24 + 24 * (leafEntries.length - 1 - idx) := by
    rw [hkDropSplit, List.length_append, show remKbs.length = 24 from hRemKLen, hkSrcLen]
  have hKeyBaseToNat : (leafPtr + BitVec.ofNat 64 (0x168 + 24 * idx)).toNat =
      leafPtr.toNat + (0x168 + 24 * idx) := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega
  let F_mm1 : SepProp :=
    ptsTo (ab 0 + 0x60#64) .full remKbs ∗
    ptsToU64 handlePtr .full leafPtr ∗
    ptsToU64 (handlePtr + 8#64) .full 0#64 ∗
    ptsToU64 (handlePtr + 16#64) .full (BitVec.ofNat 64 idx) ∗
    ptsToU8 flagPtr .full flagByte ∗
    ptsToUninit sretPtr 80 ∗
    BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
      leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) rootPtr 0#64 none z ∗
    deallocOps.pool b0 ∗
    ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
    ptsToUninit (ab 0 + 0x10#64) 32 ∗ ptsToUninit (ab 0 + 0x30#64) 24 ∗
    ptsToUninit (ab 0 + 0x48#64) 24 ∗
    ptsToUninit (ab 0 + 0x78#64) 16 ∗ ptsToUninit (ab 0 + 0x88#64) 16 ∗
    ptsToUninit (ab 0 + 0x98#64) 8 ∗ ptsToUninit (ab 0 + 0xa0#64) 56 ∗
    ptsToUninit (ab 0 + 0xd8#64) 56 ∗ ptsToUninit (ab 0 + 0x110#64) 32 ∗
    ptsToUninit (ab 0 + 0x130#64) 16 ∗
    BTreeParentHdrAt btreeLayout24x32 leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) ∗
    deallocOps.block leafPtr 632 ∗
    ptsTo (leafPtr + 0x168#64) .full (keysBs.take idx).flatten ∗
    ptsToUninit (leafPtr + BitVec.ofNat 64 (0x168 + 24 * leafEntries.length))
      (24 * (BTREE_CAPACITY - leafEntries.length)) ∗
    ptsTo leafPtr .full (valsBs.take idx).flatten ∗
    ptsToU128 (leafPtr + BitVec.ofNat 64 (32 * idx)) .full (AsmCore.word128OfBytesLE remVbs 0) ∗
    ptsToU128 (leafPtr + BitVec.ofNat 64 (32 * idx) + 16#64) .full (AsmCore.word128OfBytesLE remVbs 16) ∗
    ptsTo (leafPtr + BitVec.ofNat 64 (32 * idx) + 32#64) .full (valsBs.drop (idx + 1)).flatten ∗
    ptsToUninit (leafPtr + BitVec.ofNat 64 (32 * leafEntries.length))
      (32 * (BTREE_CAPACITY - leafEntries.length)) ∗
    ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 leafEntries.length) ∗
    ptsToUninit (leafPtr + 0x274#64) 4 ∗
    keyHeap remKbs remK ∗ valHeap remVbs remV ∗
    HeapElemsOwn keyHeap (mtNewParent keysBs idx) ((leafEntries.eraseIdx idx).map Prod.fst) ∗
    HeapElemsOwn valHeap (mtNewParent valsBs idx) ((leafEntries.eraseIdx idx).map Prod.snd) ∗
    □ emp
  have hMm1X2 :
      (((~~~(BitVec.ofNat 64 idx) + BitVec.zeroExtend 64 (BitVec.ofNat 16 leafEntries.length)) +
        ((~~~(BitVec.ofNat 64 idx) + BitVec.zeroExtend 64 (BitVec.ofNat 16 leafEntries.length)) <<< 1)) <<< 3).toNat =
      24 * (leafEntries.length - 1 - idx) := by
    rw [hKeyBytes]; simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega
  apply rlk_call_memmove
    (base := leafPtr + BitVec.ofNat 64 (0x168 + 24 * idx))
    (bufBs := remKbs ++ (keysBs.drop (idx + 1)).flatten)
    (dstOff := 0) (srcOff := 24) (F := F_mm1)
  · rfl
  · rw [hKeyOff]; simp
  · rw [hKeyOff24]
  · rw [hMm1X2, List.length_append, show remKbs.length = 24 from hRemKLen, hkSrcLen]; omega
  · rw [hMm1X2, List.length_append, show remKbs.length = 24 from hRemKLen, hkSrcLen]; omega
  · rw [hMm1X2]; omega
  · rw [hKeyBaseToNat, List.length_append, show remKbs.length = 24 from hRemKLen, hkSrcLen]; omega
  · exact Entails.of_eq (by
      dsimp only [F_mm1]; rw [← hAb60Join, ← hkDropSplit, hkDropPts]
      dsimp only [remK, remV, remKbs, remVbs]; sep_perm)
  -- Step B0 between memmove #1 and memmove #2 (vals)
  obtain ⟨staleK, hStaleKLen, hMm1Eq⟩ := memmove_shiftLeft_eq
    (hd := remKbs) (tl := (keysBs.drop (idx + 1)).flatten) hRemKLen
  have hMm1Res :
      AtomSep.Pure.writeSlice (remKbs ++ (keysBs.drop (idx + 1)).flatten) 0
        (AtomSep.Pure.readSlice (remKbs ++ (keysBs.drop (idx + 1)).flatten) 24
          (((~~~(BitVec.ofNat 64 idx) + BitVec.zeroExtend 64 (BitVec.ofNat 16 leafEntries.length)) +
            ((~~~(BitVec.ofNat 64 idx) + BitVec.zeroExtend 64 (BitVec.ofNat 16 leafEntries.length)) <<< 1)) <<< 3).toNat) =
      (keysBs.drop (idx + 1)).flatten ++ staleK := by
    rw [hMm1X2, ← hkSrcLen]; exact hMm1Eq
  conv => arg 1; rw [hMm1Res]; dsimp only [F_mm1]
  prog_steps_block
  -- Rejoin remVbs into [ab 0 + 0x78] and valsBs.drop idx for memmove #2
  have hAb78Join :
      (ptsTo (ab 0 + 0x78#64) .full (Val.encodeLE MemW.w128 (Val.v128 (AsmCore.word128OfBytesLE remVbs 0))) ∗
       ptsTo (ab 0 + 0x88#64) .full (Val.encodeLE MemW.w128 (Val.v128 (AsmCore.word128OfBytesLE remVbs 16)))) =
        ptsTo (ab 0 + 0x78#64) .full remVbs := by
    have h := (ptsTo_32_split_2v128 (p := ab 0 + 0x78#64) hRemVLen).symm
    have ha : ab 0 + 0x78#64 + 16#64 = ab 0 + 0x88#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha] at h; exact h
  have hValOff : leafPtr + (BitVec.ofNat 64 idx <<< 5) =
      leafPtr + BitVec.ofNat 64 (32 * idx) := bv64_b0_val_off leafPtr (by omega)
  have hValBytes :
      (~~~(BitVec.ofNat 64 idx) + BitVec.zeroExtend 64 (BitVec.ofNat 16 leafEntries.length)) <<< 5 =
      BitVec.ofNat 64 (32 * (leafEntries.length - 1 - idx)) := by
    rw [hTailCnt]; exact bv64_b0_val_bytes (by omega)
  have hvSrcLen : (valsBs.drop (idx + 1)).flatten.length = 32 * (leafEntries.length - 1 - idx) := by
    rw [hvDrop1Len, hKeySubLen]
  have hValBaseToNat : (leafPtr + BitVec.ofNat 64 (32 * idx)).toNat =
      leafPtr.toNat + 32 * idx := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega
  let F_mm2 : SepProp :=
    ptsTo (ab 0 + 0x60#64) .full remKbs ∗
    ptsTo (ab 0 + 0x78#64) .full remVbs ∗
    ptsToU64 handlePtr .full leafPtr ∗
    ptsToU64 (handlePtr + 8#64) .full 0#64 ∗
    ptsToU64 (handlePtr + 16#64) .full (BitVec.ofNat 64 idx) ∗
    ptsToU8 flagPtr .full flagByte ∗
    ptsToUninit sretPtr 80 ∗
    BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
      leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) rootPtr 0#64 none z ∗
    deallocOps.pool b0 ∗
    ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
    ptsToUninit (ab 0 + 0x10#64) 32 ∗ ptsToUninit (ab 0 + 0x30#64) 24 ∗
    ptsToUninit (ab 0 + 0x48#64) 24 ∗
    ptsToUninit (ab 0 + 0x98#64) 8 ∗ ptsToUninit (ab 0 + 0xa0#64) 56 ∗
    ptsToUninit (ab 0 + 0xd8#64) 56 ∗ ptsToUninit (ab 0 + 0x110#64) 32 ∗
    ptsToUninit (ab 0 + 0x130#64) 16 ∗
    BTreeParentHdrAt btreeLayout24x32 leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) ∗
    deallocOps.block leafPtr 632 ∗
    ptsTo (leafPtr + 0x168#64) .full (keysBs.take idx).flatten ∗
    ptsTo (leafPtr + BitVec.ofNat 64 (0x168 + 24 * idx)) .full
      ((keysBs.drop (idx + 1)).flatten ++ staleK) ∗
    ptsToUninit (leafPtr + BitVec.ofNat 64 (0x168 + 24 * leafEntries.length))
      (24 * (BTREE_CAPACITY - leafEntries.length)) ∗
    ptsTo leafPtr .full (valsBs.take idx).flatten ∗
    ptsToUninit (leafPtr + BitVec.ofNat 64 (32 * leafEntries.length))
      (32 * (BTREE_CAPACITY - leafEntries.length)) ∗
    ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 leafEntries.length) ∗
    ptsToUninit (leafPtr + 0x274#64) 4 ∗
    keyHeap remKbs remK ∗ valHeap remVbs remV ∗
    HeapElemsOwn keyHeap (mtNewParent keysBs idx) ((leafEntries.eraseIdx idx).map Prod.fst) ∗
    HeapElemsOwn valHeap (mtNewParent valsBs idx) ((leafEntries.eraseIdx idx).map Prod.snd) ∗
    □ emp
  have hMm2X2 :
      ((~~~(BitVec.ofNat 64 idx) + BitVec.zeroExtend 64 (BitVec.ofNat 16 leafEntries.length)) <<< 5).toNat =
      32 * (leafEntries.length - 1 - idx) := by
    rw [hValBytes]; simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega
  apply rlk_call_memmove
    (base := leafPtr + BitVec.ofNat 64 (32 * idx))
    (bufBs := remVbs ++ (valsBs.drop (idx + 1)).flatten)
    (dstOff := 0) (srcOff := 32) (F := F_mm2)
  · rfl
  · rw [hValOff]; simp
  · rw [hValOff]
  · rw [hMm2X2, List.length_append, show remVbs.length = 32 from hRemVLen, hvSrcLen]; omega
  · rw [hMm2X2, List.length_append, show remVbs.length = 32 from hRemVLen, hvSrcLen]; omega
  · rw [hMm2X2]; omega
  · rw [hValBaseToNat, List.length_append, show remVbs.length = 32 from hRemVLen, hvSrcLen]; omega
  · exact Entails.of_eq (by
      dsimp only [F_mm2]; rw [← hAb78Join, ← hvDropSplit, hvDropPts]
      dsimp only [remK, remV, remKbs, remVbs]; sep_perm)
  -- Step B0 after memmove #2: store newLen = leafEntries.length - 1, cmp #4, b.hi B15
  obtain ⟨staleV, hStaleVLen, hMm2Eq⟩ := memmove_shiftLeft_eq
    (hd := remVbs) (tl := (valsBs.drop (idx + 1)).flatten) hRemVLen
  have hMm2Res :
      AtomSep.Pure.writeSlice (remVbs ++ (valsBs.drop (idx + 1)).flatten) 0
        (AtomSep.Pure.readSlice (remVbs ++ (valsBs.drop (idx + 1)).flatten) 32
          ((~~~(BitVec.ofNat 64 idx) + BitVec.zeroExtend 64 (BitVec.ofNat 16 leafEntries.length)) <<< 5).toNat) =
      (valsBs.drop (idx + 1)).flatten ++ staleV := by
    rw [hMm2X2, ← hvSrcLen]; exact hMm2Eq
  conv => arg 1; rw [hMm2Res]; dsimp only [F_mm2]
  prog_steps_block
  -- Repack leaf raw slots into |==> BTreeNodeOwnKV ... (.leaf (leafEntries.eraseIdx idx))
  have hRepackRaw :
      (ptsTo (leafPtr + 0x168#64) .full (keysBs.take idx).flatten ∗
       ptsTo (leafPtr + BitVec.ofNat 64 (0x168 + 24 * idx)) .full ((keysBs.drop (idx + 1)).flatten ++ staleK) ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (0x168 + 24 * leafEntries.length))
         (24 * (BTREE_CAPACITY - leafEntries.length)) ∗
       ptsTo leafPtr .full (valsBs.take idx).flatten ∗
       ptsTo (leafPtr + BitVec.ofNat 64 (32 * idx)) .full ((valsBs.drop (idx + 1)).flatten ++ staleV) ∗
       ptsToUninit (leafPtr + BitVec.ofNat 64 (32 * leafEntries.length))
         (32 * (BTREE_CAPACITY - leafEntries.length)) ∗
       ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 (leafEntries.length - 1)) ∗
       ptsToUninit (leafPtr + 0x274#64) 4) ⊢
        |==> BTreeRawNodeSlotsAt btreeLayout24x32 leafPtr
          (mtNewParent valsBs idx) (mtNewParent keysBs idx) (leafEntries.length - 1) := by
    have h := btreeRawNodeSlotsAt_24x32_erase_repack leafPtr valsBs keysBs leafEntries.length idx
      staleK staleV hLeafNe hLeafAl hLeaf632 hLeafCap hidx hkLen hkAll hvLen hvAll hStaleKLen hStaleVLen
    simpa only [BitVec.add_zero] using h
  have hRepackNode :
      (BTreeParentHdrAt btreeLayout24x32 leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) ∗
       deallocOps.block leafPtr 632 ∗
       (ptsTo (leafPtr + 0x168#64) .full (keysBs.take idx).flatten ∗
        ptsTo (leafPtr + BitVec.ofNat 64 (0x168 + 24 * idx)) .full ((keysBs.drop (idx + 1)).flatten ++ staleK) ∗
        ptsToUninit (leafPtr + BitVec.ofNat 64 (0x168 + 24 * leafEntries.length))
          (24 * (BTREE_CAPACITY - leafEntries.length)) ∗
        ptsTo leafPtr .full (valsBs.take idx).flatten ∗
        ptsTo (leafPtr + BitVec.ofNat 64 (32 * idx)) .full ((valsBs.drop (idx + 1)).flatten ++ staleV) ∗
        ptsToUninit (leafPtr + BitVec.ofNat 64 (32 * leafEntries.length))
          (32 * (BTREE_CAPACITY - leafEntries.length)) ∗
        ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 (leafEntries.length - 1)) ∗
        ptsToUninit (leafPtr + 0x274#64) 4) ∗
       HeapElemsOwn keyHeap (mtNewParent keysBs idx) ((leafEntries.eraseIdx idx).map Prod.fst) ∗
       HeapElemsOwn valHeap (mtNewParent valsBs idx) ((leafEntries.eraseIdx idx).map Prod.snd)) ⊢
        |==> BTreeNodeOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap leafPtr
          (zipHoleParent 0#64 z) (zipHoleParentIdx none z) (.leaf (leafEntries.eraseIdx idx)) := by
    ipm enter as [hHdr, hBlk, hRaw, hKH, hVH]
    ipm update hRaw' consuming hRaw by hRepackRaw
    ipm update intro
    ipm exit
    refine Entails.trans (Entails.of_eq (by sep_perm : _ =
      ((BTreeParentHdrAt btreeLayout24x32 leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) ∗
        deallocOps.block leafPtr 632 ∗
        BTreeRawNodeSlotsAt btreeLayout24x32 leafPtr
          (mtNewParent valsBs idx) (mtNewParent keysBs idx) (leafEntries.length - 1) ∗
        HeapElemsOwn keyHeap (mtNewParent keysBs idx) ((leafEntries.eraseIdx idx).map Prod.fst) ∗
        HeapElemsOwn valHeap (mtNewParent valsBs idx) ((leafEntries.eraseIdx idx).map Prod.snd)) ∗ □ emp))) ?_
    exact Entails.trans (sepConj_elim_left _ _)
      (btreeMap24x32_leaf_remove_close deallocOps.block keyHeap valHeap leafPtr
        (zipHoleParent 0#64 z) (zipHoleParentIdx none z) leafEntries valsBs keysBs hidx)
  have hS98Uninit :
      (ptsToUninit (ab 0 + 0x98#64) 8 ∗ ptsToUninit (ab 0 + 0xa0#64) 56 ∗
       ptsToUninit (ab 0 + 0xd8#64) 56 ∗ ptsToUninit (ab 0 + 0x110#64) 32 ∗
       ptsToUninit (ab 0 + 0x130#64) 16) ⊢ |==> ptsToUninit (ab 0 + 0x98#64) 0xa8 :=
    rlk_reclaim_s98 (bupd_intro _) (bupd_intro _)
  have hS00Uninit :
      (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
       ptsToUninit (ab 0 + 0x10#64) 32 ∗ ptsToUninit (ab 0 + 0x30#64) 24 ∗
       ptsToUninit (ab 0 + 0x48#64) 24) ⊢ |==> ptsToUninit (ab 0) 0x60 := by
    have h1 := ptsToUninit_split (ab 0) 8 88 (by decide)
    have h2 := ptsToUninit_split (ab 0 + 8#64) 8 80 (by decide)
    have h3 := ptsToUninit_split (ab 0 + 0x10#64) 32 48 (by decide)
    have h4 := ptsToUninit_split (ab 0 + 0x30#64) 24 24 (by decide)
    have a2 : ab 0 + 8#64 + 8#64 = ab 0 + 0x10#64 := by rw [BitVec.add_assoc]; rfl
    have a3 : ab 0 + 0x10#64 + 32#64 = ab 0 + 0x30#64 := by rw [BitVec.add_assoc]; rfl
    have a4 : ab 0 + 0x30#64 + 24#64 = ab 0 + 0x48#64 := by rw [BitVec.add_assoc]; rfl
    rw [h1, h2, a2, h3, a3, h4, a4]; exact bupd_intro _
  have hCmpB0 := bv32_b0_gt4 (by omega) hLeafCap11
  have hNewLen16 := bv16_b0_sub1 (by omega) hLeafCap11
  conv => arg 1; rw [hNewLen16, ptsTo_w16_v16]
  by_cases hGt4 : 4 < leafEntries.length - 1
  · -- Fast path: no rebalance needed -> B15
    have hTrueB0 : (4#32).ult (BitVec.truncate 32 (BitVec.zeroExtend 64
        (BitVec.ofNat 16 leafEntries.length)) - 1#32 &&& 65535#32) = true := by
      rw [hCmpB0]; simp [hGt4]
    prog_branch_true
    have hPostBupd :
        (ptsToU8 flagPtr .full flagByte ∗
         (BTreeParentHdrAt btreeLayout24x32 leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) ∗
          deallocOps.block leafPtr 632 ∗
          (ptsTo (leafPtr + 0x168#64) .full (keysBs.take idx).flatten ∗
           ptsTo (leafPtr + BitVec.ofNat 64 (0x168 + 24 * idx)) .full ((keysBs.drop (idx + 1)).flatten ++ staleK) ∗
           ptsToUninit (leafPtr + BitVec.ofNat 64 (0x168 + 24 * leafEntries.length))
             (24 * (BTREE_CAPACITY - leafEntries.length)) ∗
           ptsTo leafPtr .full (valsBs.take idx).flatten ∗
           ptsTo (leafPtr + BitVec.ofNat 64 (32 * idx)) .full ((valsBs.drop (idx + 1)).flatten ++ staleV) ∗
           ptsToUninit (leafPtr + BitVec.ofNat 64 (32 * leafEntries.length))
             (32 * (BTREE_CAPACITY - leafEntries.length)) ∗
           ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 (leafEntries.length - 1)) ∗
           ptsToUninit (leafPtr + 0x274#64) 4) ∗
          HeapElemsOwn keyHeap (mtNewParent keysBs idx) ((leafEntries.eraseIdx idx).map Prod.fst) ∗
          HeapElemsOwn valHeap (mtNewParent valsBs idx) ((leafEntries.eraseIdx idx).map Prod.snd)) ∗
         BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
           leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) rootPtr 0#64 none z ∗
         deallocOps.pool b0) ⊢
          |==> BTreeMap24x32PostTreeKV deallocOps keyHeap valHeap flagPtr rootPtr leafEntries z idx
            flagByte b0 leafPtr idx := by
      ipm enter as [hF, hN, hZ, hP]
      ipm update hN' consuming hN by hRepackNode
      ipm update intro
      ipm exit
      refine Entails.trans (Entails.of_eq (by sep_perm : _ =
        ((ptsToU8 flagPtr .full flagByte ∗
          BTreeNodeOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap leafPtr
            (zipHoleParent 0#64 z) (zipHoleParentIdx none z) (.leaf (leafEntries.eraseIdx idx)) ∗
          BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
            leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) rootPtr 0#64 none z ∗
          deallocOps.pool b0) ∗ □ emp))) ?_
      exact Entails.trans (sepConj_elim_left _ _)
        (btreeMap24x32_leaf_no_rebalance_post deallocOps keyHeap valHeap flagPtr rootPtr leafPtr
          leafEntries z idx flagByte b0 hidx hLeafNe hLenZ hHeightZ hLenL (Or.inl (by change 5 ≤ leafEntries.length - 1; omega)))
    refine Entails.trans ?_
      (rlk_epilogue_b15 deallocOps keyHeap valHeap targets atom cfg ab
        handlePtr flagPtr sretPtr rootPtr leafPtr leafPtr leafEntries z idx idx
        flagByte b0 remK remV remKbs remVbs _ _ _ hS00Uninit hS98Uninit hPostBupd
        hget hRemKLen hRemVLen hal hbd)
    refine Entails.trans (Entails.of_eq (by
      sep_perm : _ =
      (((ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
         ptsToUninit (ab 0 + 0x10#64) 32 ∗ ptsToUninit (ab 0 + 0x30#64) 24 ∗
         ptsToUninit (ab 0 + 0x48#64) 24) ∗
        ptsTo (ab 0 + 0x60#64) .full remKbs ∗
        ptsTo (ab 0 + 0x78#64) .full remVbs ∗
        (ptsToUninit (ab 0 + 0x98#64) 8 ∗ ptsToUninit (ab 0 + 0xa0#64) 56 ∗
         ptsToUninit (ab 0 + 0xd8#64) 56 ∗ ptsToUninit (ab 0 + 0x110#64) 32 ∗
         ptsToUninit (ab 0 + 0x130#64) 16) ∗
        ptsToUninit sretPtr 80 ∗
        keyHeap remKbs remK ∗ valHeap remVbs remV ∗
        (ptsToU64 handlePtr .full leafPtr ∗ ptsToU64 (handlePtr + 8#64) .full 0#64 ∗
         ptsToU64 (handlePtr + 16#64) .full (BitVec.ofNat 64 idx)) ∗
        (ptsToU8 flagPtr .full flagByte ∗
         (BTreeParentHdrAt btreeLayout24x32 leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) ∗
          deallocOps.block leafPtr 632 ∗
          (ptsTo (leafPtr + 0x168#64) .full (keysBs.take idx).flatten ∗
           ptsTo (leafPtr + BitVec.ofNat 64 (0x168 + 24 * idx)) .full ((keysBs.drop (idx + 1)).flatten ++ staleK) ∗
           ptsToUninit (leafPtr + BitVec.ofNat 64 (0x168 + 24 * leafEntries.length))
             (24 * (BTREE_CAPACITY - leafEntries.length)) ∗
           ptsTo leafPtr .full (valsBs.take idx).flatten ∗
           ptsTo (leafPtr + BitVec.ofNat 64 (32 * idx)) .full ((valsBs.drop (idx + 1)).flatten ++ staleV) ∗
           ptsToUninit (leafPtr + BitVec.ofNat 64 (32 * leafEntries.length))
             (32 * (BTREE_CAPACITY - leafEntries.length)) ∗
           ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 (leafEntries.length - 1)) ∗
           ptsToUninit (leafPtr + 0x274#64) 4) ∗
          HeapElemsOwn keyHeap (mtNewParent keysBs idx) ((leafEntries.eraseIdx idx).map Prod.fst) ∗
          HeapElemsOwn valHeap (mtNewParent valsBs idx) ((leafEntries.eraseIdx idx).map Prod.snd)) ∗
         BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
           leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) rootPtr 0#64 none z ∗
         deallocOps.pool b0)) ∗ □ emp))) ?_
    exact sepConj_elim_left _ _
  · -- Leaf underflow: leafEntries.length - 1 ≤ 4 -> B1
    have hLe4 : leafEntries.length - 1 ≤ 4 := by omega
    have hFalseB0 : (4#32).ult (BitVec.truncate 32 (BitVec.zeroExtend 64
        (BitVec.ofNat 16 leafEntries.length)) - 1#32 &&& 65535#32) = false := by
      rw [hCmpB0]; simp [hGt4]
    prog_branch_false
    -- Absorb |==> BTreeNodeOwnKV at B1's head .load (ldr x9, [leafPtr + 0x160])!
    prog_steps 1
    refine Entails.trans (Entails.of_eq (by
      rw [hHandleUnfold]; sep_perm : _ =
      ((BTreeParentHdrAt btreeLayout24x32 leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) ∗
        deallocOps.block leafPtr 632 ∗
        (ptsTo (leafPtr + 0x168#64) .full (keysBs.take idx).flatten ∗
         ptsTo (leafPtr + BitVec.ofNat 64 (0x168 + 24 * idx)) .full ((keysBs.drop (idx + 1)).flatten ++ staleK) ∗
         ptsToUninit (leafPtr + BitVec.ofNat 64 (0x168 + 24 * leafEntries.length))
           (24 * (BTREE_CAPACITY - leafEntries.length)) ∗
         ptsTo leafPtr .full (valsBs.take idx).flatten ∗
         ptsTo (leafPtr + BitVec.ofNat 64 (32 * idx)) .full ((valsBs.drop (idx + 1)).flatten ++ staleV) ∗
         ptsToUninit (leafPtr + BitVec.ofNat 64 (32 * leafEntries.length))
           (32 * (BTREE_CAPACITY - leafEntries.length)) ∗
         ptsToU16 (leafPtr + 0x272#64) .full (BitVec.ofNat 16 (leafEntries.length - 1)) ∗
         ptsToUninit (leafPtr + 0x274#64) 4) ∗
        HeapElemsOwn keyHeap (mtNewParent keysBs idx) ((leafEntries.eraseIdx idx).map Prod.fst) ∗
        HeapElemsOwn valHeap (mtNewParent valsBs idx) ((leafEntries.eraseIdx idx).map Prod.snd)) ∗
       (ptsTo (ab 0 + 0x60#64) .full remKbs ∗
        ptsTo (ab 0 + 0x78#64) .full remVbs ∗
        RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
        ptsToU8 flagPtr .full flagByte ∗
        ptsToUninit sretPtr 80 ∗
        BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
          leafPtr (zipHoleParent 0#64 z) (zipHoleParentIdx none z) rootPtr 0#64 none z ∗
        deallocOps.pool b0 ∗
        ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
        ptsToUninit (ab 0 + 0x10#64) 32 ∗ ptsToUninit (ab 0 + 0x30#64) 24 ∗
        ptsToUninit (ab 0 + 0x48#64) 24 ∗
        ptsToUninit (ab 0 + 0x98#64) 8 ∗ ptsToUninit (ab 0 + 0xa0#64) 56 ∗
        ptsToUninit (ab 0 + 0xd8#64) 56 ∗ ptsToUninit (ab 0 + 0x110#64) 32 ∗
        ptsToUninit (ab 0 + 0x130#64) 16 ∗
        keyHeap remKbs remK ∗ valHeap remVbs remV ∗ □ emp)))) ?_
    refine rlk_wpOps_load_bupd_head hRepackNode ?_
    -- Case split on z: root leaf (z = []) vs non-root leaf (z = pFrame :: upperZ)
    cases z with
    | nil =>
      -- Root leaf: parentPtr = 0 -> B1 -> B11 -> B12 -> B15!
      conv => arg 1; rw [btreeNodeOwnKV_eq_hdr_body]
      simp only [zipHoleParent, zipHoleParentIdx, BTreeParentHdrAt, BTreeParentIdxAt,
        btreeLayout24x32_parentPtr, btreeLayout24x32_parentIdxPtr]
      conv => arg 1; rw [ptsToUninit_24_split_3u64 (ab 0 + 0x48#64)]
      have h48_8 : ab 0 + 0x48#64 + 8#64 = ab 0 + 0x50#64 := by rw [BitVec.add_assoc]; rfl
      have h48_16 : ab 0 + 0x48#64 + 16#64 = ab 0 + 0x58#64 := by rw [BitVec.add_assoc]; rfl
      conv => arg 1; rw [h48_8, h48_16]
      -- Step B1 -> B11 -> B12 -> B15
      prog_steps_block
      prog_steps_block
      prog_steps_block
      have hS00Root :
          (ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
           ptsToUninit (ab 0 + 0x10#64) 32 ∗ ptsToUninit (ab 0 + 0x30#64) 24 ∗
           ptsToU64 (ab 0 + 0x48#64) .full leafPtr ∗ ptsToU64 (ab 0 + 0x50#64) .full 0#64 ∗
           ptsToU64 (ab 0 + 0x58#64) .full (BitVec.ofNat 64 idx)) ⊢ |==> ptsToUninit (ab 0) 0x60 := by
        ipm enter as [h0, h8, h10, h30, h48, h50, h58]
        ipm update h8' consuming h8 by ptsToU64_to_uninit (ab 0 + 8#64) _
        ipm update h48' consuming h48 by ptsToU64_to_uninit (ab 0 + 0x48#64) _
        ipm update h50' consuming h50 by ptsToU64_to_uninit (ab 0 + 0x50#64) _
        ipm update h58' consuming h58 by ptsToU64_to_uninit (ab 0 + 0x58#64) _
        ipm update intro
        have h48j : (ptsToUninit (ab 0 + 0x48#64) 8 ∗ ptsToUninit (ab 0 + 0x50#64) 8 ∗
            ptsToUninit (ab 0 + 0x58#64) 8) = ptsToUninit (ab 0 + 0x48#64) 24 := by
          rw [ptsToUninit_24_split_3u64 (ab 0 + 0x48#64), h48_8, h48_16]
        have h1 := ptsToUninit_split (ab 0) 8 88 (by decide)
        have h2 := ptsToUninit_split (ab 0 + 8#64) 8 80 (by decide)
        have h3 := ptsToUninit_split (ab 0 + 0x10#64) 32 48 (by decide)
        have h4 := ptsToUninit_split (ab 0 + 0x30#64) 24 24 (by decide)
        have a2 : ab 0 + 8#64 + 8#64 = ab 0 + 0x10#64 := by rw [BitVec.add_assoc]; rfl
        have a3 : ab 0 + 0x10#64 + 32#64 = ab 0 + 0x30#64 := by rw [BitVec.add_assoc]; rfl
        have a4 : ab 0 + 0x30#64 + 24#64 = ab 0 + 0x48#64 := by rw [BitVec.add_assoc]; rfl
        rw [h1, h2, a2, h3, a3, h4, a4, ← h48j]; ipm frame!
      have hPostRoot :
          (ptsToU8 flagPtr .full flagByte ∗
           ((ptsToU64 (leafPtr + 0x160#64) .full 0#64 ∗ ptsToUninit (leafPtr + 0x270#64) 2) ∗
            BTreeNodeBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap leafPtr
              (.leaf (leafEntries.eraseIdx idx))) ∗
           BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
             leafPtr 0#64 none rootPtr 0#64 none [] ∗
           deallocOps.pool b0) ⊢
            |==> BTreeMap24x32PostTreeKV deallocOps keyHeap valHeap flagPtr rootPtr leafEntries [] idx
              flagByte b0 leafPtr idx := by
        refine Entails.trans ?_ (bupd_intro _)
        have hClose := btreeMap24x32_leaf_no_rebalance_post deallocOps keyHeap valHeap flagPtr
          rootPtr leafPtr leafEntries [] idx flagByte b0 hidx hLeafNe hLenZ hHeightZ hLenL (Or.inr rfl)
        rw [btreeNodeOwnKV_eq_hdr_body] at hClose
        simpa only [zipHoleParent, zipHoleParentIdx, BTreeParentHdrAt, BTreeParentIdxAt,
          btreeLayout24x32_parentPtr, btreeLayout24x32_parentIdxPtr] using hClose
      conv => arg 1; simp only [ptsTo_w64_v64]
      refine Entails.trans ?_
        (rlk_epilogue_b15 deallocOps keyHeap valHeap targets atom cfg ab
          handlePtr flagPtr sretPtr rootPtr leafPtr leafPtr leafEntries [] idx idx
          flagByte b0 remK remV remKbs remVbs _ _ _ hS00Root hS98Uninit hPostRoot
          hget hRemKLen hRemVLen hal hbd)
      refine Entails.trans (Entails.of_eq (by
        sep_perm : _ =
        (((ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
           ptsToUninit (ab 0 + 0x10#64) 32 ∗ ptsToUninit (ab 0 + 0x30#64) 24 ∗
           ptsToU64 (ab 0 + 0x48#64) .full leafPtr ∗ ptsToU64 (ab 0 + 0x50#64) .full 0#64 ∗
           ptsToU64 (ab 0 + 0x58#64) .full (BitVec.ofNat 64 idx)) ∗
          ptsTo (ab 0 + 0x60#64) .full remKbs ∗
          ptsTo (ab 0 + 0x78#64) .full remVbs ∗
          (ptsToUninit (ab 0 + 0x98#64) 8 ∗ ptsToUninit (ab 0 + 0xa0#64) 56 ∗
           ptsToUninit (ab 0 + 0xd8#64) 56 ∗ ptsToUninit (ab 0 + 0x110#64) 32 ∗
           ptsToUninit (ab 0 + 0x130#64) 16) ∗
          ptsToUninit sretPtr 80 ∗
          keyHeap remKbs remK ∗ valHeap remVbs remV ∗
          RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗
          (ptsToU8 flagPtr .full flagByte ∗
           ((ptsToU64 (leafPtr + 0x160#64) .full 0#64 ∗ ptsToUninit (leafPtr + 0x270#64) 2) ∗
            BTreeNodeBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap leafPtr
              (.leaf (leafEntries.eraseIdx idx))) ∗
           BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
             leafPtr 0#64 none rootPtr 0#64 none [] ∗
           deallocOps.pool b0)) ∗ □ emp))) ?_
      exact sepConj_elim_left _ _
    | cons pFrame upperZ =>
      -- Non-root leaf underflow: leafEntries.length - 1 = 4, parentPtr = pFrame.nodePtr ≠ 0 -> B2
      have hLeafMin : BTREE_MIN_LEN ≤ leafEntries.length := by
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, btreeLenWf_leaf_iff] at hLenL
        exact hLenL.1
      have hLeafUnder4 : leafEntries.length - 1 = 4 := btree24x32_leaf_underflow_len hLeafMin hLe4
      have hLeafLen5 : leafEntries.length = 5 := by omega
      have hPfWf := ((btreeZipper_lenWf_cons_iff pFrame.toPure
        (upperZ.map BTreeZipPtrFrame.toPure)).mp (by simpa using hLenZ)).1
      have hPfHoleCap : pFrame.holeIdx ≤ BTREE_CAPACITY := by
        have hcap := hPfWf.2.1
        simp only [BTreeZipPtrFrame.holeIdx, BTreeZipPtrFrame.toPure, BTreeZipFrame.totalEntries] at hcap ⊢
        omega
      -- Unpack BTreeZipSegOwnKV cons to get pFrame.nodePtr ≠ 0
      conv => arg 1; rw [btreeNodeOwnKV_eq_hdr_body, btreeZipSegOwnKV_cons]
      simp only [zipHoleParent, zipHoleParentIdx, BTreeParentHdrAt, BTreeParentIdxAt,
        btreeLayout24x32_parentPtr, btreeLayout24x32_parentIdxPtr]
      ipm enter as [[hLHdr, hLBody], hK60, hV78, hHnd, hFlg, hSr,
        exists fP, exists fI, [[pure hZCons], hPFrame, hUpZip], hRest]
      ipm have [pure hUpPar, hUpZip'] consuming hUpZip by
        btreeZipSegOwnKV_hole_parent deallocOps.block btreeLayout24x32 keyHeap valHeap
          pFrame.nodePtr fP fI rootPtr 0#64 none upperZ
      rcases hUpPar with ⟨hfP, hfI⟩
      subst hfP; subst hfI
      ipm have [pure hPfNe, hPFrame'] consuming hPFrame by
        rlk_frameOwnKV_ne_zero deallocOps.block keyHeap valHeap
          (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ) leafPtr pFrame
      ipm exit
      -- Step B1: ldr x9, [leafPtr + 0x160]; str flagPtr, [sp, #8]; cbz x9
      prog_steps_block
      have hPfNe0 : (pFrame.nodePtr == 0#64) = false := beq_false_of_ne hPfNe
      prog_branch_false
      -- Step B2: ldrh w11, [leafPtr + 0x270]; add x10, x20, #1; cbz w11
      prog_steps_block
      have hEraseEq : leafEntries.eraseIdx idx = leafEntries.take idx ++ leafEntries.drop (idx + 1) := by
        rw [List.eraseIdx_eq_take_drop_succ]
      have hLeafRe :
          ((ptsToU64 (leafPtr + 0x160#64) .full pFrame.nodePtr ∗
            ptsToU16 (leafPtr + 0x270#64) .full (BitVec.ofNat 16 pFrame.holeIdx)) ∗
           BTreeNodeBodyKV deallocOps.block btreeLayout24x32 keyHeap valHeap leafPtr
             (.leaf (leafEntries.eraseIdx idx))) =
          BTreeNodeOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap leafPtr
            pFrame.nodePtr (some pFrame.holeIdx)
            (.leaf (leafEntries.take idx ++ leafEntries.drop (idx + 1))) := by
        rw [← hEraseEq, btreeNodeOwnKV_eq_hdr_body]
        rfl
      have hHoleCmp : (BitVec.zeroExtend 32 (BitVec.ofNat 16 pFrame.holeIdx) == 0#32) =
          decide (pFrame.holeIdx = 0) := by
        match h : pFrame.holeIdx with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => decide
        | _ + 12 => change pFrame.holeIdx ≤ 11 at hPfHoleCap; omega
      have hZext5 : BitVec.zeroExtend 64 (BitVec.ofNat 16 leafEntries.length) = 5#64 := by
        rw [hLeafLen5]; decide
      have hSub4 : BitVec.zeroExtend 64 (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.ofNat 16 leafEntries.length)) - 1#32) = 4#64 := by
        rw [hLeafLen5]; decide
      have hHoleZext16 : BitVec.zeroExtend 64 (BitVec.ofNat 16 pFrame.holeIdx) =
          BitVec.ofNat 64 pFrame.holeIdx :=
        bv64_zext16 (by change pFrame.holeIdx ≤ 11 at hPfHoleCap; omega)
      conv => arg 1; simp only [ptsTo_w64_v64]
      by_cases hHolePos : 0 < pFrame.holeIdx
      · have hFalseB2 : (BitVec.zeroExtend 32 (BitVec.ofNat 16 pFrame.holeIdx) == 0#32) = false := by
          rw [hHoleCmp]; simp; omega
        prog_branch_false
        conv => arg 2; rw [hSub4, hHoleZext16]
        refine Entails.trans ?_
          (rlk_leaf_underflow_left_b3 deallocOps keyHeap valHeap targets atom cfg ab
            handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries pFrame upperZ idx flagByte b0
            remK remV remKbs remVbs hidx hget hLenZ hHeightZ hzLt hLeafLen5 hHolePos
            hRemKLen hRemVLen hal hbd)
        refine Entails.trans (Entails.of_eq (by
          rw [← hLeafRe]; sep_perm : _ =
          ((ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
            ptsToUninit (ab 0 + 0x10#64) 32 ∗ ptsToUninit (ab 0 + 0x30#64) 24 ∗
            ptsToUninit (ab 0 + 0x48#64) 24 ∗
            ptsTo (ab 0 + 0x60#64) .full remKbs ∗ ptsTo (ab 0 + 0x78#64) .full remVbs ∗
            ptsToUninit (ab 0 + 0x98#64) 8 ∗ ptsToUninit (ab 0 + 0xa0#64) 56 ∗
            ptsToUninit (ab 0 + 0xd8#64) 56 ∗ ptsToUninit (ab 0 + 0x110#64) 32 ∗
            ptsToUninit (ab 0 + 0x130#64) 16 ∗
            ptsToUninit sretPtr 80 ∗ keyHeap remKbs remK ∗ valHeap remVbs remV ∗
            RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗ ptsToU8 flagPtr .full flagByte ∗
            BTreeNodeOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap leafPtr
              pFrame.nodePtr (some pFrame.holeIdx)
              (.leaf (leafEntries.take idx ++ leafEntries.drop (idx + 1))) ∗
            BTreeFrameOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
              (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ) leafPtr pFrame ∗
            BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
              pFrame.nodePtr (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ)
              rootPtr 0#64 none upperZ ∗
            deallocOps.pool b0) ∗ □ emp) ∗ □ emp)) ?_
        exact Entails.trans (sepConj_elim_left _ _) (sepConj_elim_left _ _)
      · have hHoleZero : pFrame.holeIdx = 0 := by omega
        have hTrueB2 : (BitVec.zeroExtend 32 (BitVec.ofNat 16 pFrame.holeIdx) == 0#32) = true := by
          rw [hHoleCmp]; simp [hHoleZero]
        prog_branch_true
        conv => arg 2; rw [hZext5]
        refine Entails.trans ?_
          (rlk_leaf_underflow_right_b5 deallocOps keyHeap valHeap targets atom cfg ab
            handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries pFrame upperZ idx flagByte b0
            remK remV remKbs remVbs hidx hget hLenZ hHeightZ hzLt hLeafLen5 hHoleZero
            hRemKLen hRemVLen hal hbd)
        rw [hHoleZero] at hLeafRe
        refine Entails.trans (Entails.of_eq (by
          rw [← hLeafRe, hHoleZero]; sep_perm : _ =
          ((ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full flagPtr ∗
            ptsToUninit (ab 0 + 0x10#64) 32 ∗ ptsToUninit (ab 0 + 0x30#64) 24 ∗
            ptsToUninit (ab 0 + 0x48#64) 24 ∗
            ptsTo (ab 0 + 0x60#64) .full remKbs ∗ ptsTo (ab 0 + 0x78#64) .full remVbs ∗
            ptsToUninit (ab 0 + 0x98#64) 8 ∗ ptsToUninit (ab 0 + 0xa0#64) 56 ∗
            ptsToUninit (ab 0 + 0xd8#64) 56 ∗ ptsToUninit (ab 0 + 0x110#64) 32 ∗
            ptsToUninit (ab 0 + 0x130#64) 16 ∗
            ptsToUninit sretPtr 80 ∗ keyHeap remKbs remK ∗ valHeap remVbs remV ∗
            RustBTreeLeafHandleAt handlePtr leafPtr 0 idx ∗ ptsToU8 flagPtr .full flagByte ∗
            BTreeNodeOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap leafPtr
              pFrame.nodePtr (some 0)
              (.leaf (leafEntries.take idx ++ leafEntries.drop (idx + 1))) ∗
            BTreeFrameOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
              (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ) leafPtr pFrame ∗
            BTreeZipSegOwnKV deallocOps.block btreeLayout24x32 keyHeap valHeap
              pFrame.nodePtr (zipHoleParent 0#64 upperZ) (zipHoleParentIdx none upperZ)
              rootPtr 0#64 none upperZ ∗
            deallocOps.pool b0) ∗ □ emp) ∗ □ emp)) ?_
        exact Entails.trans (sepConj_elim_left _ _) (sepConj_elim_left _ _)

/-! ## 8. Public Modular Export Theorems -/

public section

/-- Modular machine-code proof of `BTreeMap<K, V>::remove_leaf_kv` (`24`-byte key, `32`-byte val),
    parameterized over `BTreeMemOps`, `BTreeDeallocOps`, and modular callee contracts for
    `bulk_steal_left`, `bulk_steal_right`, and `merge_tracking_child_edge`. -/
public theorem btreeMap24x32_remove_leaf_kv_atom_ok {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl)
    (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (targets : BTreeRemoveLeafKvTargets) (atom : CodeAtom)
    (handlePtr flagPtr sretPtr rootPtr leafPtr : BitVec 64)
    (leafEntries : List (K × V)) (z : List (BTreeZipPtrFrame K V))
    (kvIdx : Nat) (flagByte : BitVec 8) (b0 : B)
    (hmatch : isBTreeMap24x32RemoveLeafKvAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hdealloc_ctx : ctx ⊢ deallocOps.Ctx)
    (hmm_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmc_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hde_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr deallocOps.deallocSym)
    (hstealL : ∀ ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sepK sepV
        lVals lKeys rVals rKeys lEdges rEdges count,
      AbiCallOk onExit (pl.resolveTarget targets.bulkStealLeft 0) ctx
        (btreeMap24x32BulkStealLeftRawSpec ctxPtr parentPtr leftEdgeIdx childH
          leftPtr rightPtr sepK sepV lVals lKeys rVals rKeys lEdges rEdges count))
    (hstealR : ∀ ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sepK sepV
        lVals lKeys rVals rKeys lEdges rEdges count,
      AbiCallOk onExit (pl.resolveTarget targets.bulkStealRight 0) ctx
        (btreeMap24x32BulkStealRightRawSpec ctxPtr parentPtr leftEdgeIdx childH
          leftPtr rightPtr sepK sepV lVals lKeys rVals rKeys lEdges rEdges count))
    (hmerge : ∀ ctxPtr sretPtr parentPtr leftEdgeIdx childH leftPtr rightPtr
        isRight trackedIdx pVals pKeys lVals lKeys rVals rKeys pEdges lEdges rEdges b0',
      AbiCallOk onExit (pl.resolveTarget targets.mergeTracking 0) ctx
        (btreeMap24x32MergeTrackingRawSpec deallocOps ctxPtr sretPtr parentPtr
          leftEdgeIdx childH leftPtr rightPtr isRight trackedIdx
          pVals pKeys lVals lKeys rVals rKeys pEdges lEdges rEdges b0')) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeMap24x32RemoveLeafKvSpec deallocOps keyHeap valHeap
        handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z kvIdx flagByte b0) := by
  have hExt := rlkExtSound memOps deallocOps targets atom hmem_ctx hdealloc_ctx
    hmm_tgt hmc_tgt hde_tgt hstealL hstealR hmerge
  have hVen' : ctx ⊢ AtomVeneersLoaded btreeMap24x32RemoveLeafKvCanonAtom
      (pullPlacementBTree pl btreeMap24x32RemoveLeafKvCanonAtom atom targets.symMap) :=
    Entails.trans hven (atomVeneersLoaded_of_isBTreeMap24x32RemoveLeafKvAtom hmatch)
  have hLinked := rlkProgLinked deallocOps targets atom hmatch hcode hVen' hExt
  have hStack : rlkStackOf deallocOps.deallocStackNeed 6 ≤
      (btreeMap24x32RemoveLeafKvSpec deallocOps keyHeap valHeap
        handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z kvIdx flagByte b0).stackNeed := by
    dsimp only [rlkStackOf, rlkMaxCalleeStack, btreeMap24x32RemoveLeafKvSpec]
    simp only [Nat.max_def]; split <;> split <;> omega
  have hEntry : (rlkExt deallocOps targets atom).symAddr 6 = pl.atomAddr atom.id := rfl
  rw [← hEntry]
  exact ProofLib.Arm64.V5.abiCallOk_of_wpProgCall_sret (tp := 0#64) (sym := 6) (ccId := 0) (nArgs := 2)
    hLinked rlk_cc0_eq hStack
    (fun sp xs =>
      match xs with
      | [x0, x1] =>
        ⌜x0 = handlePtr ∧ x1 = flagPtr ∧ sp = sretPtr ∧
          BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure) ∧
          BTreeZipper.HeightWf 0 (z.map BTreeZipPtrFrame.toPure) ∧
          (if z.isEmpty then BTreeLenWf true (.leaf leafEntries)
           else BTreeLenWf false (.leaf leafEntries))⌝ ∗
        BTreeMap24x32RemoveCtxAt deallocOps.block keyHeap valHeap
          handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z kvIdx flagByte ∗
        deallocOps.pool b0
      | _ => ⌜False⌝)
    (fun _ _ =>
      BTreeMap24x32RemovePostKV deallocOps keyHeap valHeap
        handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z kvIdx flagByte b0)
    (fun rb => Entails.rfl)
    (fun _ _ => Entails.rfl)
    (fun sp xs hLen => by
      match xs, hLen with
      | [x0, x1], _ =>
        refine Entails.trans (sepConj_elim_right _ _) ?_
        refine pure_sepConj_elim_left fun hP => ?_
        rcases hP with ⟨rfl, rfl, rfl, h1, h2, h3⟩
        refine Entails.trans ?_
          (rlk_wpProgCall deallocOps keyHeap valHeap targets atom { tlsBase := 0#64 }
            x0 x1 sp rootPtr leafPtr leafEntries z kvIdx flagByte b0)
        exact pure_sepConj_intro_left ⟨h1, h2, h3⟩ Entails.rfl)

/-- Veneer-free convenience corollary of `btreeMap24x32_remove_leaf_kv_atom_ok`. -/
public theorem btreeMap24x32_remove_leaf_kv_atom_ok_no_veneers {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl)
    (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (targets : BTreeRemoveLeafKvTargets) (atom : CodeAtom)
    (handlePtr flagPtr sretPtr rootPtr leafPtr : BitVec 64)
    (leafEntries : List (K × V)) (z : List (BTreeZipPtrFrame K V))
    (kvIdx : Nat) (flagByte : BitVec 8) (b0 : B)
    (hmatch : isBTreeMap24x32RemoveLeafKvAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hdealloc_ctx : ctx ⊢ deallocOps.Ctx)
    (hmm_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmc_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hde_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr deallocOps.deallocSym)
    (hstealL : ∀ ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sepK sepV
        lVals lKeys rVals rKeys lEdges rEdges count,
      AbiCallOk onExit (pl.resolveTarget targets.bulkStealLeft 0) ctx
        (btreeMap24x32BulkStealLeftRawSpec ctxPtr parentPtr leftEdgeIdx childH
          leftPtr rightPtr sepK sepV lVals lKeys rVals rKeys lEdges rEdges count))
    (hstealR : ∀ ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sepK sepV
        lVals lKeys rVals rKeys lEdges rEdges count,
      AbiCallOk onExit (pl.resolveTarget targets.bulkStealRight 0) ctx
        (btreeMap24x32BulkStealRightRawSpec ctxPtr parentPtr leftEdgeIdx childH
          leftPtr rightPtr sepK sepV lVals lKeys rVals rKeys lEdges rEdges count))
    (hmerge : ∀ ctxPtr sretPtr parentPtr leftEdgeIdx childH leftPtr rightPtr
        isRight trackedIdx pVals pKeys lVals lKeys rVals rKeys pEdges lEdges rEdges b0',
      AbiCallOk onExit (pl.resolveTarget targets.mergeTracking 0) ctx
        (btreeMap24x32MergeTrackingRawSpec deallocOps ctxPtr sretPtr parentPtr
          leftEdgeIdx childH leftPtr rightPtr isRight trackedIdx
          pVals pKeys lVals lKeys rVals rKeys pEdges lEdges rEdges b0')) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeMap24x32RemoveLeafKvSpec deallocOps keyHeap valHeap
        handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z kvIdx flagByte b0) := by
  have hExt := rlkExtSound memOps deallocOps targets atom hmem_ctx hdealloc_ctx
    hmm_tgt hmc_tgt hde_tgt hstealL hstealR hmerge
  have hVen' : ctx ⊢ AtomVeneersLoaded btreeMap24x32RemoveLeafKvCanonAtom
      (pullPlacementBTree pl btreeMap24x32RemoveLeafKvCanonAtom atom targets.symMap) :=
    atomVeneersLoaded_of_isBTreeMap24x32RemoveLeafKv_no_veneers ctx hven
  have hLinked := rlkProgLinked deallocOps targets atom hmatch hcode hVen' hExt
  have hStack : rlkStackOf deallocOps.deallocStackNeed 6 ≤
      (btreeMap24x32RemoveLeafKvSpec deallocOps keyHeap valHeap
        handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z kvIdx flagByte b0).stackNeed := by
    dsimp only [rlkStackOf, rlkMaxCalleeStack, btreeMap24x32RemoveLeafKvSpec]
    simp only [Nat.max_def]; split <;> split <;> omega
  have hEntry : (rlkExt deallocOps targets atom).symAddr 6 = pl.atomAddr atom.id := rfl
  rw [← hEntry]
  exact ProofLib.Arm64.V5.abiCallOk_of_wpProgCall_sret (tp := 0#64) (sym := 6) (ccId := 0) (nArgs := 2)
    hLinked rlk_cc0_eq hStack
    (fun sp xs =>
      match xs with
      | [x0, x1] =>
        ⌜x0 = handlePtr ∧ x1 = flagPtr ∧ sp = sretPtr ∧
          BTreeZipper.LenWf (z.map BTreeZipPtrFrame.toPure) ∧
          BTreeZipper.HeightWf 0 (z.map BTreeZipPtrFrame.toPure) ∧
          (if z.isEmpty then BTreeLenWf true (.leaf leafEntries)
           else BTreeLenWf false (.leaf leafEntries))⌝ ∗
        BTreeMap24x32RemoveCtxAt deallocOps.block keyHeap valHeap
          handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z kvIdx flagByte ∗
        deallocOps.pool b0
      | _ => ⌜False⌝)
    (fun _ _ =>
      BTreeMap24x32RemovePostKV deallocOps keyHeap valHeap
        handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z kvIdx flagByte b0)
    (fun rb => Entails.rfl)
    (fun _ _ => Entails.rfl)
    (fun sp xs hLen => by
      match xs, hLen with
      | [x0, x1], _ =>
        refine Entails.trans (sepConj_elim_right _ _) ?_
        refine pure_sepConj_elim_left fun hP => ?_
        rcases hP with ⟨rfl, rfl, rfl, h1, h2, h3⟩
        refine Entails.trans ?_
          (rlk_wpProgCall deallocOps keyHeap valHeap targets atom { tlsBase := 0#64 }
            x0 x1 sp rootPtr leafPtr leafEntries z kvIdx flagByte b0)
        exact pure_sepConj_intro_left ⟨h1, h2, h3⟩ Entails.rfl)

/-- Modular V2 `FnSpecAt` export for `BTreeMap<K, V>::remove_leaf_kv` (`24`-byte key, `32`-byte val). -/
public theorem btreeMap24x32_remove_leaf_kv_fnSpecAt {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl)
    (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (targets : BTreeRemoveLeafKvTargets) (atom : CodeAtom)
    (handlePtr flagPtr sretPtr rootPtr leafPtr : BitVec 64)
    (leafEntries : List (K × V)) (z : List (BTreeZipPtrFrame K V))
    (kvIdx : Nat) (flagByte : BitVec 8) (b0 : B)
    (hmatch : isBTreeMap24x32RemoveLeafKvAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hdealloc_ctx : ctx ⊢ deallocOps.Ctx)
    (hmm_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmc_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hde_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr deallocOps.deallocSym)
    (hstealL : ∀ ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sepK sepV
        lVals lKeys rVals rKeys lEdges rEdges count,
      AbiCallOk onExit (pl.resolveTarget targets.bulkStealLeft 0) ctx
        (btreeMap24x32BulkStealLeftRawSpec ctxPtr parentPtr leftEdgeIdx childH
          leftPtr rightPtr sepK sepV lVals lKeys rVals rKeys lEdges rEdges count))
    (hstealR : ∀ ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sepK sepV
        lVals lKeys rVals rKeys lEdges rEdges count,
      AbiCallOk onExit (pl.resolveTarget targets.bulkStealRight 0) ctx
        (btreeMap24x32BulkStealRightRawSpec ctxPtr parentPtr leftEdgeIdx childH
          leftPtr rightPtr sepK sepV lVals lKeys rVals rKeys lEdges rEdges count))
    (hmerge : ∀ ctxPtr sretPtr parentPtr leftEdgeIdx childH leftPtr rightPtr
        isRight trackedIdx pVals pKeys lVals lKeys rVals rKeys pEdges lEdges rEdges b0',
      AbiCallOk onExit (pl.resolveTarget targets.mergeTracking 0) ctx
        (btreeMap24x32MergeTrackingRawSpec deallocOps ctxPtr sretPtr parentPtr
          leftEdgeIdx childH leftPtr rightPtr isRight trackedIdx
          pVals pKeys lVals lKeys rVals rKeys pEdges lEdges rEdges b0')) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (btreeMap24x32RemoveLeafKvCallSpec deallocOps keyHeap valHeap
        handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z kvIdx flagByte b0) :=
  AtomSep.ABI.V2.fnSpecAt_of_abiCallOk_sret 2
    (btreeMap24x32_remove_leaf_kv_atom_ok memOps deallocOps keyHeap valHeap targets atom
      handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z kvIdx flagByte b0
      hmatch hcode hven hmem_ctx hdealloc_ctx hmm_tgt hmc_tgt hde_tgt hstealL hstealR hmerge)

/-- One-shot bundled `AbiCallOk` for `BTreeMap<K, V>::remove_leaf_kv` (`24`-byte key, `32`-byte val),
    internally wiring the canonical `bulk_steal_left`, `bulk_steal_right`, and
    `merge_tracking_child_edge` atom templates. -/
public theorem btreeMap24x32_remove_leaf_kv_bundled_ok {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl)
    (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (targets : BTreeRemoveLeafKvTargets) (atom : CodeAtom)
    (stealLTargets : BTreeMemTargets) (stealLAtom : CodeAtom)
    (stealRTargets : BTreeMemTargets) (stealRAtom : CodeAtom)
    (mergeTargets : BTreeMergeTargets) (mergeAtom : CodeAtom)
    (handlePtr flagPtr sretPtr rootPtr leafPtr : BitVec 64)
    (leafEntries : List (K × V)) (z : List (BTreeZipPtrFrame K V))
    (kvIdx : Nat) (flagByte : BitVec 8) (b0 : B)
    (hmatch : isBTreeMap24x32RemoveLeafKvAtom atom targets = true)
    (hmatchSL : isBTreeMap24x32BulkStealLeftAtom stealLAtom stealLTargets = true)
    (hmatchSR : isBTreeMap24x32BulkStealRightAtom stealRAtom stealRTargets = true)
    (hmatchMT : isBTreeMap24x32MergeTrackingAtom mergeAtom mergeTargets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hcodeSL : ctx ⊢ CodeAtomLoaded stealLAtom pl)
    (hvenSL : ctx ⊢ AtomVeneersLoaded stealLAtom pl)
    (hcodeSR : ctx ⊢ CodeAtomLoaded stealRAtom pl)
    (hvenSR : ctx ⊢ AtomVeneersLoaded stealRAtom pl)
    (hcodeMT : ctx ⊢ CodeAtomLoaded mergeAtom pl)
    (hvenMT : ctx ⊢ AtomVeneersLoaded mergeAtom pl)
    (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hdealloc_ctx : ctx ⊢ deallocOps.Ctx)
    (hmm_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmc_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hde_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr deallocOps.deallocSym)
    (hsl_tgt : pl.resolveTarget targets.bulkStealLeft 0 = pl.atomAddr stealLAtom.id)
    (hsr_tgt : pl.resolveTarget targets.bulkStealRight 0 = pl.atomAddr stealRAtom.id)
    (hmt_tgt : pl.resolveTarget targets.mergeTracking 0 = pl.atomAddr mergeAtom.id)
    (hsl_mm : pl.resolveTarget stealLTargets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hsl_mc : pl.resolveTarget stealLTargets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hsr_mm : pl.resolveTarget stealRTargets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hsr_mc : pl.resolveTarget stealRTargets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hmt_mm : pl.resolveTarget mergeTargets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmt_mc : pl.resolveTarget mergeTargets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hmt_de : pl.resolveTarget mergeTargets.dealloc 0 = pl.symAddr deallocOps.deallocSym) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeMap24x32RemoveLeafKvSpec deallocOps keyHeap valHeap
        handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z kvIdx flagByte b0) :=
  btreeMap24x32_remove_leaf_kv_atom_ok memOps deallocOps keyHeap valHeap targets atom
    handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z kvIdx flagByte b0
    hmatch hcode hven hmem_ctx hdealloc_ctx hmm_tgt hmc_tgt hde_tgt
    (fun ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sepK sepV
        lVals lKeys rVals rKeys lEdges rEdges count => by
      rw [hsl_tgt]
      exact btreeMap24x32_bulk_steal_left_raw_atom_ok memOps stealLTargets stealLAtom
        hmatchSL hcodeSL hvenSL hmem_ctx hsl_mm hsl_mc
        ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sepK sepV
        lVals lKeys rVals rKeys lEdges rEdges count)
    (fun ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sepK sepV
        lVals lKeys rVals rKeys lEdges rEdges count => by
      rw [hsr_tgt]
      exact btreeMap24x32_bulk_steal_right_raw_atom_ok memOps stealRTargets stealRAtom
        hmatchSR hcodeSR hvenSR hmem_ctx hsr_mm hsr_mc
        ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sepK sepV
        lVals lKeys rVals rKeys lEdges rEdges count)
    (fun ctxPtr sretPtr parentPtr leftEdgeIdx childH leftPtr rightPtr
        isRight trackedIdx pVals pKeys lVals lKeys rVals rKeys pEdges lEdges rEdges b0' => by
      rw [hmt_tgt]
      exact btreeMap24x32_merge_tracking_raw_atom_ok memOps deallocOps mergeTargets mergeAtom
        hmatchMT hcodeMT hvenMT hmem_ctx hdealloc_ctx hmt_mm hmt_mc hmt_de
        ctxPtr sretPtr parentPtr leftEdgeIdx childH leftPtr rightPtr
        isRight trackedIdx pVals pKeys lVals lKeys rVals rKeys pEdges lEdges rEdges b0')

/-- Veneer-free bundled `AbiCallOk` for `BTreeMap<K, V>::remove_leaf_kv` (`24`-byte key, `32`-byte val). -/
public theorem btreeMap24x32_remove_leaf_kv_bundled_ok_no_veneers {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl)
    (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (targets : BTreeRemoveLeafKvTargets) (atom : CodeAtom)
    (stealLTargets : BTreeMemTargets) (stealLAtom : CodeAtom)
    (stealRTargets : BTreeMemTargets) (stealRAtom : CodeAtom)
    (mergeTargets : BTreeMergeTargets) (mergeAtom : CodeAtom)
    (handlePtr flagPtr sretPtr rootPtr leafPtr : BitVec 64)
    (leafEntries : List (K × V)) (z : List (BTreeZipPtrFrame K V))
    (kvIdx : Nat) (flagByte : BitVec 8) (b0 : B)
    (hmatch : isBTreeMap24x32RemoveLeafKvAtom atom targets = true)
    (hmatchSL : isBTreeMap24x32BulkStealLeftAtom stealLAtom stealLTargets = true)
    (hmatchSR : isBTreeMap24x32BulkStealRightAtom stealRAtom stealRTargets = true)
    (hmatchMT : isBTreeMap24x32MergeTrackingAtom mergeAtom mergeTargets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hcodeSL : ctx ⊢ CodeAtomLoaded stealLAtom pl)
    (hvenSL : ∀ off, pl.veneerAt stealLAtom.id off = none)
    (hcodeSR : ctx ⊢ CodeAtomLoaded stealRAtom pl)
    (hvenSR : ∀ off, pl.veneerAt stealRAtom.id off = none)
    (hcodeMT : ctx ⊢ CodeAtomLoaded mergeAtom pl)
    (hvenMT : ∀ off, pl.veneerAt mergeAtom.id off = none)
    (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hdealloc_ctx : ctx ⊢ deallocOps.Ctx)
    (hmm_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmc_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hde_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr deallocOps.deallocSym)
    (hsl_tgt : pl.resolveTarget targets.bulkStealLeft 0 = pl.atomAddr stealLAtom.id)
    (hsr_tgt : pl.resolveTarget targets.bulkStealRight 0 = pl.atomAddr stealRAtom.id)
    (hmt_tgt : pl.resolveTarget targets.mergeTracking 0 = pl.atomAddr mergeAtom.id)
    (hsl_mm : pl.resolveTarget stealLTargets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hsl_mc : pl.resolveTarget stealLTargets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hsr_mm : pl.resolveTarget stealRTargets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hsr_mc : pl.resolveTarget stealRTargets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hmt_mm : pl.resolveTarget mergeTargets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmt_mc : pl.resolveTarget mergeTargets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hmt_de : pl.resolveTarget mergeTargets.dealloc 0 = pl.symAddr deallocOps.deallocSym) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeMap24x32RemoveLeafKvSpec deallocOps keyHeap valHeap
        handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z kvIdx flagByte b0) :=
  btreeMap24x32_remove_leaf_kv_atom_ok_no_veneers memOps deallocOps keyHeap valHeap targets atom
    handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z kvIdx flagByte b0
    hmatch hcode hven hmem_ctx hdealloc_ctx hmm_tgt hmc_tgt hde_tgt
    (fun ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sepK sepV
        lVals lKeys rVals rKeys lEdges rEdges count => by
      rw [hsl_tgt]
      exact btreeMap24x32_bulk_steal_left_raw_atom_ok_no_veneers memOps stealLTargets stealLAtom
        hmatchSL hcodeSL hvenSL hmem_ctx hsl_mm hsl_mc
        ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sepK sepV
        lVals lKeys rVals rKeys lEdges rEdges count)
    (fun ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sepK sepV
        lVals lKeys rVals rKeys lEdges rEdges count => by
      rw [hsr_tgt]
      exact btreeMap24x32_bulk_steal_right_raw_atom_ok_no_veneers memOps stealRTargets stealRAtom
        hmatchSR hcodeSR hvenSR hmem_ctx hsr_mm hsr_mc
        ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sepK sepV
        lVals lKeys rVals rKeys lEdges rEdges count)
    (fun ctxPtr sretPtr parentPtr leftEdgeIdx childH leftPtr rightPtr
        isRight trackedIdx pVals pKeys lVals lKeys rVals rKeys pEdges lEdges rEdges b0' => by
      rw [hmt_tgt]
      exact btreeMap24x32_merge_tracking_raw_atom_ok_no_veneers memOps deallocOps mergeTargets mergeAtom
        hmatchMT hcodeMT hvenMT hmem_ctx hdealloc_ctx hmt_mm hmt_mc hmt_de
        ctxPtr sretPtr parentPtr leftEdgeIdx childH leftPtr rightPtr
        isRight trackedIdx pVals pKeys lVals lKeys rVals rKeys pEdges lEdges rEdges b0')

/-- Bundled V2 `FnSpecAt` export for `BTreeMap<K, V>::remove_leaf_kv` (`24`-byte key, `32`-byte val). -/
public theorem btreeMap24x32_remove_leaf_kv_bundled_fnSpecAt {K V B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl)
    (deallocOps : BTreeDeallocOps B onExit pl)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (targets : BTreeRemoveLeafKvTargets) (atom : CodeAtom)
    (stealLTargets : BTreeMemTargets) (stealLAtom : CodeAtom)
    (stealRTargets : BTreeMemTargets) (stealRAtom : CodeAtom)
    (mergeTargets : BTreeMergeTargets) (mergeAtom : CodeAtom)
    (handlePtr flagPtr sretPtr rootPtr leafPtr : BitVec 64)
    (leafEntries : List (K × V)) (z : List (BTreeZipPtrFrame K V))
    (kvIdx : Nat) (flagByte : BitVec 8) (b0 : B)
    (hmatch : isBTreeMap24x32RemoveLeafKvAtom atom targets = true)
    (hmatchSL : isBTreeMap24x32BulkStealLeftAtom stealLAtom stealLTargets = true)
    (hmatchSR : isBTreeMap24x32BulkStealRightAtom stealRAtom stealRTargets = true)
    (hmatchMT : isBTreeMap24x32MergeTrackingAtom mergeAtom mergeTargets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hcodeSL : ctx ⊢ CodeAtomLoaded stealLAtom pl)
    (hvenSL : ctx ⊢ AtomVeneersLoaded stealLAtom pl)
    (hcodeSR : ctx ⊢ CodeAtomLoaded stealRAtom pl)
    (hvenSR : ctx ⊢ AtomVeneersLoaded stealRAtom pl)
    (hcodeMT : ctx ⊢ CodeAtomLoaded mergeAtom pl)
    (hvenMT : ctx ⊢ AtomVeneersLoaded mergeAtom pl)
    (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hdealloc_ctx : ctx ⊢ deallocOps.Ctx)
    (hmm_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmc_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hde_tgt : pl.resolveTarget targets.dealloc 0 = pl.symAddr deallocOps.deallocSym)
    (hsl_tgt : pl.resolveTarget targets.bulkStealLeft 0 = pl.atomAddr stealLAtom.id)
    (hsr_tgt : pl.resolveTarget targets.bulkStealRight 0 = pl.atomAddr stealRAtom.id)
    (hmt_tgt : pl.resolveTarget targets.mergeTracking 0 = pl.atomAddr mergeAtom.id)
    (hsl_mm : pl.resolveTarget stealLTargets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hsl_mc : pl.resolveTarget stealLTargets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hsr_mm : pl.resolveTarget stealRTargets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hsr_mc : pl.resolveTarget stealRTargets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hmt_mm : pl.resolveTarget mergeTargets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmt_mc : pl.resolveTarget mergeTargets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (hmt_de : pl.resolveTarget mergeTargets.dealloc 0 = pl.symAddr deallocOps.deallocSym) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (btreeMap24x32RemoveLeafKvCallSpec deallocOps keyHeap valHeap
        handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z kvIdx flagByte b0) :=
  AtomSep.ABI.V2.fnSpecAt_of_abiCallOk_sret 2
    (btreeMap24x32_remove_leaf_kv_bundled_ok memOps deallocOps keyHeap valHeap targets atom
      stealLTargets stealLAtom stealRTargets stealRAtom mergeTargets mergeAtom
      handlePtr flagPtr sretPtr rootPtr leafPtr leafEntries z kvIdx flagByte b0
      hmatch hmatchSL hmatchSR hmatchMT hcode hven hcodeSL hvenSL hcodeSR hvenSR hcodeMT hvenMT
      hmem_ctx hdealloc_ctx hmm_tgt hmc_tgt hde_tgt hsl_tgt hsr_tgt hmt_tgt
      hsl_mm hsl_mc hsr_mm hsr_mc hmt_mm hmt_mc hmt_de)

end

end VerifiedLibraries.RustStd.BTreeMap
