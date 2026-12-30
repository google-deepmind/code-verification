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

import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd.Proofs.V5Helpers
import VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32BulkStealLeftDecomp
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Sep.Focus

/-!
# Rust 1.98.1 `BTreeMap<K, V>::bulk_steal_left` (`kSize = 24, vSize = 32, align = 8`)

ProofLib V5 Tier-0 `MidProg` verification of `BalancingContext<K, V>::bulk_steal_left`
(`btreeMap24x32BulkStealLeftCanonAtom`, `148` insns, `288` B stack frame) for both:
1. Layout-only raw-slot contracts (`btreeMap24x32BulkStealLeftRawSpec` / `CallSpec`).
2. High-level KV-node contracts (`btreeMap24x32BulkStealLeftSpec` / `CallSpec`) derived via
   `btreeMap24x32BulkStealLeft_kv_of_raw`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.BTreeMap

open _root_.Arm64 _root_.Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Pure.BTree VerifiedLibraries.RustStd.Collections
open VerifiedLibraries.RustStd.Generated.Collections.BTreeMap24x32BulkStealLeftDecomp

/-! ## 1. External Environment (`memmove` & `memcpy`) and `MidProg` Setup -/

private abbrev bslMemmovePre (p : BitVec 64 × List (BitVec 8) × Nat) : List (BitVec 64) → SepProp
  | [dst, src, n] =>
      ⌜dst = p.1 + BitVec.ofNat 64 p.2.2 ∧
        src = p.1 ∧
        n.toNat = p.2.1.length ∧
        p.2.1.length < 2 ^ 63 ∧
        p.1.toNat + (p.2.1.length + p.2.2) ≤ 2 ^ 64⌝ ∗
      ptsTo p.1 .full p.2.1 ∗
      ptsToUninit (p.1 + BitVec.ofNat 64 p.2.1.length) p.2.2
  | _ => ⌜False⌝

private abbrev bslMemmovePost (p : BitVec 64 × List (BitVec 8) × Nat) :
    List (BitVec 64) → List (BitVec 64) → SepProp :=
  fun _ _ =>
    ∃ₛ stale : List (BitVec 8),
      ⌜stale.length = p.2.2⌝ ∗
      ptsTo p.1 .full stale ∗
      ptsTo (p.1 + BitVec.ofNat 64 p.2.2) .full p.2.1

private abbrev bslMemcpyPre (p : List (BitVec 8) × List (BitVec 8)) : List (BitVec 64) → SepProp
  | [dst, src, n] =>
      ⌜p.1.length = n.toNat ∧
        p.2.length = n.toNat ∧
        dst.toNat + n.toNat ≤ 2 ^ 64 ∧
        src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
      ptsTo dst .full p.1 ∗
      ptsTo src .full p.2
  | _ => ⌜False⌝

private abbrev bslMemcpyPost (p : List (BitVec 8) × List (BitVec 8)) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | [dst, src, _], _ => ptsTo dst .full p.2 ∗ ptsTo src .full p.2
  | _, _ => ⌜False⌝

private def bslSymAddr (entryAddr memmoveAddr memcpyAddr : BitVec 64) : SymId → BitVec 64
  | 0 => memmoveAddr
  | 1 => memcpyAddr
  | _ => entryAddr

private def bslStackOf : SymId → Nat
  | 0 => 0
  | 1 => 0
  | _ => 288

private def bslExt (entryAddr memmoveAddr memcpyAddr : BitVec 64) : Arm64EnvCtx :=
  ((Arm64EnvCtx.empty (bslSymAddr entryAddr memmoveAddr memcpyAddr) btreeMap24x32BulkStealLeft_ccTable)
    |>.withCallFam 0 1 (fun p => mkV4GprSpec 1 3 0 (bslMemmovePre p) (bslMemmovePost p)))
    |>.withCallFam 1 1 (fun p => mkV4GprSpec 1 3 0 (bslMemcpyPre p) (bslMemcpyPost p))

private def bslProg : MidProg :=
  MidProg.add MidProg.empty 2
    { fn := btreeMap24x32BulkStealLeft_l2
      cc := 0
      abPred := FrameChunksAbLayout btreeMap24x32BulkStealLeft_hints.frameSize
        btreeMap24x32BulkStealLeft_hints.chunks }

private def bslRawPre
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sepK sepV : List (BitVec 8))
    (lVals lKeys rVals rKeys : List (List (BitVec 8)))
    (lEdges rEdges : List (BitVec 64)) (count : Nat) : List (BitVec 64) → SepProp
  | [x0, x1] =>
      ⌜x0 = ctxPtr ∧ x1 = BitVec.ofNat 64 count ∧
        1 ≤ count ∧ count ≤ lKeys.length ∧
        rKeys.length + count ≤ BTREE_CAPACITY ∧ lKeys.length ≤ BTREE_CAPACITY ∧
        leftEdgeIdx < BTREE_CAPACITY ∧ childH + 1 < 2 ^ 64 ∧
        sepK.length = 24 ∧ sepV.length = 32⌝ ∗
      BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
      ptsTo (btreeLayout24x32.keyPtr parentPtr leftEdgeIdx) .full sepK ∗
      ptsTo (btreeLayout24x32.valPtr parentPtr leftEdgeIdx) .full sepV ∗
      BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr lVals lKeys lKeys.length ∗
      BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr rVals rKeys rKeys.length ∗
      (if childH = 0 then emp else
        ⌜lEdges.length = lKeys.length + 1 ∧ rEdges.length = rKeys.length + 1⌝ ∗
        BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr lEdges ∗
        BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr rEdges ∗
        BTreeParentHdrsAt btreeLayout24x32 leftPtr (lKeys.length - count + 1)
          (lEdges.drop (lKeys.length - count + 1)) ∗
        BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 rEdges)
  | _ => ⌜False⌝

private def bslRawPost
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sepK sepV : List (BitVec 8))
    (lVals lKeys rVals rKeys : List (List (BitVec 8)))
    (lEdges rEdges : List (BitVec 64)) (count : Nat) : List (BitVec 64) → List (BitVec 64) → SepProp :=
  fun _ _ =>
    BTreeBalancingCtxHdrAt ctxPtr parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
    ptsTo (btreeLayout24x32.keyPtr parentPtr leftEdgeIdx) .full
      (lKeys.getD (lKeys.length - count) []) ∗
    ptsTo (btreeLayout24x32.valPtr parentPtr leftEdgeIdx) .full
      (lVals.getD (lKeys.length - count) []) ∗
    BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr
      (bslNewLeft lVals count) (bslNewLeft lKeys count) (lKeys.length - count) ∗
    BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr
      (bslNewRight lVals sepV rVals count) (bslNewRight lKeys sepK rKeys count)
      (rKeys.length + count) ∗
    (if childH = 0 then emp else
      BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr (bslNewLeftEdges lEdges count) ∗
      BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr (bslNewRightEdges lEdges rEdges count) ∗
      BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 (bslNewRightEdges lEdges rEdges count))

private def bslRawV4Spec
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sepK sepV : List (BitVec 8))
    (lVals lKeys rVals rKeys : List (List (BitVec 8)))
    (lEdges rEdges : List (BitVec 64)) (count : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 0 2 0
    (bslRawPre ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sepK sepV
      lVals lKeys rVals rKeys lEdges rEdges count)
    (bslRawPost ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sepK sepV
      lVals lKeys rVals rKeys lEdges rEdges count)

private theorem bsl_extSound
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (entryAddr : BitVec 64)
    (hmem_ctx : ctx ⊢ memOps.Ctx) :
    Arm64ExtSound onExit ctx
      (bslExt entryAddr (pl.symAddr memOps.memmoveSym) (pl.symAddr memOps.memcpySym))
      bslStackOf .sysv := by
  unfold bslExt
  have h0 : Arm64ExtSound onExit ctx
      (Arm64EnvCtx.empty (bslSymAddr entryAddr (pl.symAddr memOps.memmoveSym) (pl.symAddr memOps.memcpySym))
        btreeMap24x32BulkStealLeft_ccTable) bslStackOf .sysv :=
    arm64ExtSound_empty _ _ _
  have h1 := arm64ExtSound_withCallFam_abiCallOk_gpr
    (α := BitVec 64 × List (BitVec 8) × Nat) (sym := 0) (ccId := 1) (nArgs := 3) (nRets := 0)
    (abiSpec := fun p => btreeMemmoveShiftRightSpec p.1 p.2.1 p.2.2)
    (preFn := bslMemmovePre) (postFn := bslMemmovePost) h0
    (by rfl)
    (fun _ => Nat.le_refl 0)
    (fun p rb => Entails.rfl)
    (fun p rb rb' => sepConj_elim_right _ _)
    (fun p => (memOps.memmove_shift_right_ok p.1 p.2.1 p.2.2).mono_ctx hmem_ctx)
  exact arm64ExtSound_withCallFam_abiCallOk_gpr
    (α := List (BitVec 8) × List (BitVec 8)) (sym := 1) (ccId := 1) (nArgs := 3) (nRets := 0)
    (abiSpec := fun p => VerifiedLibraries.MuslRust.memcpySpec .full p.1 p.2)
    (preFn := bslMemcpyPre) (postFn := bslMemcpyPost) h1
    (by rfl)
    (fun _ => Nat.le_refl 0)
    (fun p rb => Entails.rfl)
    (fun p rb rb' => by
      change (ptsTo rb.x0 .full p.2 ∗ ptsTo rb.x1 .full p.2 ∗ ⌜rb'.x0 = rb.x0⌝) ⊢
        (ptsTo rb.x0 .full p.2 ∗ ptsTo rb.x1 .full p.2)
      exact sepConj_mono_right _ (sepConj_elim_left _ _))
    (fun p => (memOps.memcpy_ok .full p.1 p.2).mono_ctx hmem_ctx)

private theorem bsl_linked
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (targets : BTreeMemTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32BulkStealLeftAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded btreeMap24x32BulkStealLeftCanonAtom
      (pullPlacementBTree pl btreeMap24x32BulkStealLeftCanonAtom atom targets.symMap))
    (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym) :
    Arm64ProgLinked onExit ctx bslProg
      (bslExt (pl.atomAddr atom.id) (pl.symAddr memOps.memmoveSym) (pl.symAddr memOps.memcpySym))
      bslStackOf .sysv := by
  let pl' := pullPlacementBTree pl btreeMap24x32BulkStealLeftCanonAtom atom targets.symMap
  have hCode' : ctx ⊢ CodeAtomLoaded btreeMap24x32BulkStealLeftCanonAtom pl' :=
    Entails.trans hcode (codeAtomLoaded_of_isBTreeMap24x32BulkStealLeftAtom hmatch)
  have hExtSound := bsl_extSound memOps (pl.atomAddr atom.id) hmem_ctx
  refine arm64ProgLinked_add (cc := btreeMap24x32BulkStealLeft_cc) (arm64ProgLinked_empty hExtSound)
    rfl fun envCtx hSym hInd hCc hCalls => ?_
  have hLow := btreeMap24x32BulkStealLeft_lowerSoundWith onExit pl' ctx envCtx 0
    (fun d => bslStackOf d.sym) hCode' hven
    (by
      intro d hd
      simp only [btreeMap24x32BulkStealLeft_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> decide)
    (by
      intro desc calleeCc sig spec hMem hLk hSig hCall
      have hFn := hCalls desc.sym desc.ccId calleeCc sig spec hLk
        (by
          simp only [btreeMap24x32BulkStealLeft_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with rfl | rfl <;> exact hSig)
        hCall
      simp only [btreeMap24x32BulkStealLeft_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl
      · refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
        have htgt : pl'.resolveTarget (.sym "__ruststd_btree_memmove" false) 0 = pl.symAddr memOps.memmoveSym := by
          rw [show "__ruststd_btree_memmove" = btreeSymMemmove from rfl,
              pullPlacementBTree_resolveTarget_memmove]; exact hmemmove_tgt
        change ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym "__ruststd_btree_memmove" false) 0) _
        rw [htgt]; exact hFn
      · refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
        have htgt : pl'.resolveTarget (.sym "__ruststd_btree_memcpy" false) 0 = pl.symAddr memOps.memcpySym := by
          rw [show "__ruststd_btree_memcpy" = btreeSymMemcpy from rfl,
              pullPlacementBTree_resolveTarget_memcpy]; exact hmemcpy_tgt
        change ctx ⊢ FnSpecAt onExit (pl'.resolveTarget (.sym "__ruststd_btree_memcpy" false) 0) _
        rw [htgt]; exact hFn)
  have hAtom : pl'.atomAddr btreeMap24x32BulkStealLeftCanonAtom.id = pl.atomAddr atom.id :=
    pullPlacementBTree_atomAddr_self pl btreeMap24x32BulkStealLeftCanonAtom atom targets.symMap
  change Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr atom.id) ctx envCtx
    btreeMap24x32BulkStealLeft_cc 288 .sysv
    (FrameChunksAbLayout btreeMap24x32BulkStealLeft_hints.frameSize btreeMap24x32BulkStealLeft_hints.chunks)
    btreeMap24x32BulkStealLeft_l2
  rw [← hAtom]
  exact hLow

/-! ## 2. Buffer-Split & Reparenting-Loop Helpers -/

private def BTreeParentSlotsAny : List (BitVec 64) → SepProp
  | [] => emp
  | cp :: cps =>
      (∃ₛ (p : BitVec 64) (idx : BitVec 16),
        ptsToU64 (cp + 0x160#64) .full p ∗ ptsToU16 (cp + 0x270#64) .full idx) ∗
      BTreeParentSlotsAny cps

private theorem btreeParentHdrsAt_to_any (parentPtr : BitVec 64) :
    ∀ (startIdx : Nat) (cps : List (BitVec 64)),
      BTreeParentHdrsAt btreeLayout24x32 parentPtr startIdx cps ⊢ BTreeParentSlotsAny cps
  | _, [] => Entails.rfl
  | startIdx, cp :: cps => by
      simp only [BTreeParentHdrsAt_cons, BTreeParentSlotsAny, BTreeParentHdrAt, BTreeParentIdxAt,
        btreeLayout24x32_parentPtr, btreeLayout24x32_parentIdxPtr]
      refine sepConj_mono ?_ (btreeParentHdrsAt_to_any parentPtr (startIdx + 1) cps)
      refine Entails.trans ?_ (sepExists_intro _ parentPtr)
      exact sepExists_intro (fun idx => ptsToU64 (cp + 0x160#64) .full parentPtr ∗
        ptsToU16 (cp + 0x270#64) .full idx) (BitVec.ofNat 16 startIdx)

private theorem btreeParentSlotsAny_append :
    ∀ (xs ys : List (BitVec 64)),
      BTreeParentSlotsAny (xs ++ ys) = (BTreeParentSlotsAny xs ∗ BTreeParentSlotsAny ys)
  | [], ys => by simp [BTreeParentSlotsAny, emp_sepConj]
  | x :: xs, ys => by
      simp only [List.cons_append, BTreeParentSlotsAny, btreeParentSlotsAny_append xs ys]
      sep_perm

private theorem allLen_flatten_len {s : Nat} {xs : List (List (BitVec 8))}
    (h : AllLen s xs) : xs.flatten.length = s * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      obtain ⟨hx, hxs⟩ := allLen_cons.mp h
      simp [hx, ih hxs, Nat.mul_succ]; omega

private theorem allLen_getD_len {s : Nat} {xs : List (List (BitVec 8))}
    (h : AllLen s xs) {k : Nat} (hk : k < xs.length) : (xs.getD k []).length = s := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
      obtain ⟨hx, hxs⟩ := allLen_cons.mp h
      cases k with
      | zero => simpa using hx
      | succ k => exact ih hxs (by simpa using hk)

private theorem allLen_ptsTo_split3 {s : Nat} {base : BitVec 64} {xs : List (List (BitVec 8))}
    (hall : AllLen s xs) {k : Nat} (hk : k < xs.length) (h64 : s * xs.length ≤ 2 ^ 64) :
    ptsTo base .full xs.flatten =
      (ptsTo base .full (xs.take k).flatten ∗
        ptsTo (base + BitVec.ofNat 64 (s * k)) .full (xs.getD k []) ∗
        ptsTo (base + BitVec.ofNat 64 (s * (k + 1))) .full (xs.drop (k + 1)).flatten) := by
  have hxs : xs = xs.take k ++ [xs.getD k []] ++ xs.drop (k + 1) := by
    have h1 := List.take_append_drop k xs
    have hdrop : xs.drop k = xs.getD k [] :: xs.drop (k + 1) := by
      rw [List.drop_eq_getElem_cons hk]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    rw [hdrop] at h1
    simpa [List.append_assoc] using h1.symm
  have hlen1 : (xs.take k).flatten.length = s * k := by
    rw [allLen_flatten_len (allLen_take hall k), List.length_take_of_le (by omega)]
  have hlen2 : (xs.getD k []).length = s := allLen_getD_len hall hk
  have hlen3 : (xs.drop (k + 1)).flatten.length = s * (xs.length - (k + 1)) := by
    rw [allLen_flatten_len (allLen_drop hall (k + 1)), List.length_drop]
  conv => lhs; rw [hxs]
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
  have hlen12 : ((xs.take k).flatten ++ xs.getD k []).length = s * (k + 1) := by
    rw [List.length_append, hlen1, hlen2, Nat.mul_succ]
  have hle12 : s * (k + 1) ≤ s * xs.length := Nat.mul_le_mul_left s (by omega)
  have hsum : s * (k + 1) + s * (xs.length - (k + 1)) = s * xs.length := by
    rw [← Nat.mul_add]; congr 1; omega
  rw [ptsTo_append (by rw [hlen12, hlen3, hsum]; exact h64),
      ptsTo_append (by rw [hlen1, hlen2, ← Nat.mul_succ]; exact Nat.le_trans hle12 h64)]
  have ha1 : base + BitVec.ofNat 64 (xs.take k).flatten.length = base + BitVec.ofNat 64 (s * k) := by
    rw [hlen1]
  have ha2 : base + BitVec.ofNat 64 ((xs.take k).flatten ++ xs.getD k []).length =
      base + BitVec.ofNat 64 (s * (k + 1)) := by
    rw [hlen12]
  rw [ha1, ha2]; sep_perm

private theorem edges_ptsTo_split_at (base : BitVec 64) (edges : List (BitVec 64))
    {i : Nat} (hi : i < edges.length) (h64 : 8 * edges.length ≤ 2 ^ 64) :
    ptsTo base .full (edges.map AsmCore.leBytes64).flatten =
      (ptsTo base .full ((edges.take i).map AsmCore.leBytes64).flatten ∗
        ptsToU64 (base + BitVec.ofNat 64 (8 * i)) .full edges[i] ∗
        ptsTo (base + BitVec.ofNat 64 (8 * (i + 1))) .full
          ((edges.drop (i + 1)).map AsmCore.leBytes64).flatten) := by
  have hall : AllLen 8 (edges.map AsmCore.leBytes64) := allLen_map_leBytes64 edges
  have hsp := allLen_ptsTo_split3 (base := base) hall (k := i) (by simpa using hi) (by simpa using h64)
  rw [hsp, ← List.map_take, ← List.map_drop]
  have hgd : (edges.map AsmCore.leBytes64).getD i [] = AsmCore.leBytes64 edges[i] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rw [hgd]; rfl

private theorem btreeRawNodeSlotsAt_elim {nodePtr : BitVec 64}
    {valsBs keysBs : List (List (BitVec 8))} {len : Nat} {R Q : SepProp}
    (h : nodePtr ≠ 0#64 → nodePtr.toNat % 8 = 0 → nodePtr.toNat + 0x278 ≤ 2 ^ 64 →
      len ≤ BTREE_CAPACITY → keysBs.length = len → AllLen 24 keysBs →
      valsBs.length = len → AllLen 32 valsBs →
      (ptsTo (nodePtr + 0x168#64) .full keysBs.flatten ∗
       ptsToUninit (nodePtr + BitVec.ofNat 64 (0x168 + 24 * len)) (24 * (BTREE_CAPACITY - len)) ∗
       ptsTo nodePtr .full valsBs.flatten ∗
       ptsToUninit (nodePtr + BitVec.ofNat 64 (32 * len)) (32 * (BTREE_CAPACITY - len)) ∗
       ptsToU16 (nodePtr + 0x272#64) .full (BitVec.ofNat 16 len) ∗
       ptsToUninit (nodePtr + 0x274#64) 4 ∗ R) ⊢ Q) :
    (BTreeRawNodeSlotsAt btreeLayout24x32 nodePtr valsBs keysBs len ∗ R) ⊢ Q := by
  unfold BTreeRawNodeSlotsAt
  simp only [btreeLayout24x32_lenPtr, btreeLayout24x32_leafPadOwn]
  simp only [btreeLayout24x32, BitVec.add_zero, Nat.zero_add, sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ?_
  exact h h1 h2 h3 h4 h5 h6 h7 h8

private theorem btreeRawNodeSlotsAt_intro {nodePtr : BitVec 64}
    {valsBs keysBs : List (List (BitVec 8))} {len : Nat}
    (h1 : nodePtr ≠ 0#64) (h2 : nodePtr.toNat % 8 = 0) (h3 : nodePtr.toNat + 0x278 ≤ 2 ^ 64)
    (h4 : len ≤ BTREE_CAPACITY) (h5 : keysBs.length = len) (h6 : AllLen 24 keysBs)
    (h7 : valsBs.length = len) (h8 : AllLen 32 valsBs) :
    (ptsTo (nodePtr + 0x168#64) .full keysBs.flatten ∗
     ptsToUninit (nodePtr + BitVec.ofNat 64 (0x168 + 24 * len)) (24 * (BTREE_CAPACITY - len)) ∗
     ptsTo nodePtr .full valsBs.flatten ∗
     ptsToUninit (nodePtr + BitVec.ofNat 64 (32 * len)) (32 * (BTREE_CAPACITY - len)) ∗
     ptsToU16 (nodePtr + 0x272#64) .full (BitVec.ofNat 16 len) ∗
     ptsToUninit (nodePtr + 0x274#64) 4) ⊢
      BTreeRawNodeSlotsAt btreeLayout24x32 nodePtr valsBs keysBs len := by
  unfold BTreeRawNodeSlotsAt
  simp only [btreeLayout24x32_lenPtr, btreeLayout24x32_leafPadOwn]
  simp only [btreeLayout24x32, BitVec.add_zero, Nat.zero_add]
  exact pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ Entails.rfl

private theorem entails_ite_true {c : Bool} {P A B : SepProp} (hc : c = true) (h : P ⊢ A) :
    P ⊢ (if c = true then A else B) := by rw [hc]; exact h

private theorem entails_ite_false {c : Bool} {P A B : SepProp} (hc : c = false) (h : P ⊢ B) :
    P ⊢ (if c = true then A else B) := by rw [hc]; exact h

private theorem btreeRawEdgesSlotsAt_elim {nodePtr : BitVec 64} {edgePtrs : List (BitVec 64)}
    {R Q : SepProp}
    (h : nodePtr.toNat + 0x2d8 ≤ 2 ^ 64 → edgePtrs.length ≤ BTREE_MAX_EDGES →
      (ptsTo (nodePtr + 0x278#64) .full (edgePtrs.map AsmCore.leBytes64).flatten ∗
       ptsToUninit (nodePtr + BitVec.ofNat 64 (0x278 + 8 * edgePtrs.length))
        (8 * (BTREE_MAX_EDGES - edgePtrs.length)) ∗ R) ⊢ Q) :
    (BTreeRawEdgesSlotsAt btreeLayout24x32 nodePtr edgePtrs ∗ R) ⊢ Q := by
  unfold BTreeRawEdgesSlotsAt
  simp only [btreeLayout24x32_internalPadOwn, emp_sepConj]
  simp only [btreeLayout24x32, sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨h1, h2⟩ => h h1 h2

private theorem btreeRawEdgesSlotsAt_intro {nodePtr : BitVec 64} {edgePtrs : List (BitVec 64)}
    (h1 : nodePtr.toNat + 0x2d8 ≤ 2 ^ 64) (h2 : edgePtrs.length ≤ BTREE_MAX_EDGES) :
    (ptsTo (nodePtr + 0x278#64) .full (edgePtrs.map AsmCore.leBytes64).flatten ∗
     ptsToUninit (nodePtr + BitVec.ofNat 64 (0x278 + 8 * edgePtrs.length))
      (8 * (BTREE_MAX_EDGES - edgePtrs.length))) ⊢
      BTreeRawEdgesSlotsAt btreeLayout24x32 nodePtr edgePtrs := by
  unfold BTreeRawEdgesSlotsAt
  simp only [btreeLayout24x32_internalPadOwn, emp_sepConj]
  simp only [btreeLayout24x32]
  exact pure_sepConj_intro_left ⟨h1, h2⟩ Entails.rfl

private theorem bsl_blk6_loop
    {onExit : ProcessOutcome → Prop} (entryAddr memmoveAddr memcpyAddr : BitVec 64)
    (ab : AllocaId → BitVec 64) (rightPtr : BitVec 64)
    (edges : List (BitVec 64)) (hlen : 1 ≤ edges.length) (hcap : edges.length ≤ 12) :
    (ptsTo (rightPtr + 0x278#64) .full (edges.map AsmCore.leBytes64).flatten ∗
     BTreeParentSlotsAny edges) ⊢
      wpBlockTerm
        (progArch arm64V4Arch .erased bslProg (bslExt entryAddr memmoveAddr memcpyAddr)
          { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (bslExt entryAddr memmoveAddr memcpyAddr) { tlsBase := 0#64 }
        btreeMap24x32BulkStealLeft_l2 ab
        (fun rets => ⌜rets = []⌝ ∗
          ptsTo (rightPtr + 0x278#64) .full (edges.map AsmCore.leBytes64).flatten ∗
          BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 edges)
        (fun rets => ⌜rets = []⌝ ∗
          ptsTo (rightPtr + 0x278#64) .full (edges.map AsmCore.leBytes64).flatten ∗
          BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 edges)
        (fun o _ => onExit o) 6
        [Val.int .w64 (BitVec.ofNat 64 edges.length), Val.int .w64 rightPtr, Val.int .w64 0#64] := by
  let inv : Nat → List Val → SepProp := fun rem args =>
    let i := edges.length - rem
    ⌜1 ≤ rem ∧ rem ≤ edges.length ∧
      args = [Val.int .w64 (BitVec.ofNat 64 edges.length),
              Val.int .w64 rightPtr,
              Val.int .w64 (BitVec.ofNat 64 i)]⌝ ∗
    ptsTo (rightPtr + 0x278#64) .full (edges.map AsmCore.leBytes64).flatten ∗
    BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 (edges.take i) ∗
    BTreeParentSlotsAny (edges.drop i)
  have hLoop := wpBlockTerm_loop_gen
    (A := progArch arm64V4Arch .erased bslProg (bslExt entryAddr memmoveAddr memcpyAddr)
      { tlsBase := 0#64 } (fun o _ => onExit o))
    (lm := .erased) (envCtx := bslExt entryAddr memmoveAddr memcpyAddr) (cfg := { tlsBase := 0#64 })
    (fn := btreeMap24x32BulkStealLeft_l2) (ab := ab)
    (post := fun rets => ⌜rets = []⌝ ∗
      ptsTo (rightPtr + 0x278#64) .full (edges.map AsmCore.leBytes64).flatten ∗
      BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 edges)
    (tailPost := fun rets => ⌜rets = []⌝ ∗
      ptsTo (rightPtr + 0x278#64) .full (edges.map AsmCore.leBytes64).flatten ∗
      BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 edges)
    (onExit := fun o _ => onExit o)
    6 inv fun rem args ih => by
      dsimp only [inv]
      refine pure_sepConj_elim_left fun ⟨hrem1, hremLe, hArgs⟩ => ?_
      subst hArgs
      let i := edges.length - rem
      have hiLt : i < edges.length := by omega
      have hDropCons : edges.drop i = edges[i] :: edges.drop (i + 1) :=
        List.drop_eq_getElem_cons hiLt
      have hEdgeSp := edges_ptsTo_split_at (rightPtr + 0x278#64) edges hiLt (by omega)
      have hShl3 : BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 i <<< (3 : Nat) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
      have hEdgeAddr : rightPtr + 0x278#64 + BitVec.ofNat 64 (8 * i) =
          rightPtr + BitVec.ofNat 64 i <<< (3 : Nat) + 0x278#64 := by
        rw [hShl3, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm 0x278#64]
      conv => lhs; rw [hEdgeSp, hEdgeAddr, hDropCons]; dsimp only [BTreeParentSlotsAny]
      refine Entails.trans (Q := (∃ₛ (p : BitVec 64) (idx : BitVec 16),
          ptsToU64 (edges[i] + 0x160#64) .full p ∗ ptsToU16 (edges[i] + 0x270#64) .full idx) ∗ _)
        (by sep_perm) ?_
      refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun oldP => ?_)
      refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun oldIdx => ?_)
      -- Step loop body (block 6): load edge[i], store parent_idx := i, store parent := rightPtr
      prog_steps_block
      have hTakeSucc : edges.take (i + 1) = edges.take i ++ [edges[i]] :=
        List.take_succ_eq_append_getElem hiLt
      have hHdrAppend : (BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 (edges.take i) ∗
          ptsTo (edges[i] + 0x160#64) .full (Val.encodeLE .w64 (.int .w64 rightPtr)) ∗
          ptsTo (edges[i] + 0x270#64) .full
            (Val.encodeLE .w16 (.int .w16 (BitVec.truncate 16 (BitVec.ofNat 64 i))))) ⊢
          BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 (edges.take (i + 1)) := by
        rw [hTakeSucc, BTreeParentHdrsAt_append, List.length_take_of_le (by omega), Nat.zero_add]
        simp only [BTreeParentHdrsAt_cons, BTreeParentHdrsAt_nil, sepConj_emp,
          BTreeParentHdrAt, BTreeParentIdxAt, btreeLayout24x32_parentPtr,
          btreeLayout24x32_parentIdxPtr]
        have htr : BitVec.truncate 16 (BitVec.ofNat 64 i) = BitVec.ofNat 16 i := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
        rw [htr]
        change (BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 (edges.take i) ∗
          ptsToU64 (edges[i] + 0x160#64) .full rightPtr ∗
          ptsToU16 (edges[i] + 0x270#64) .full (BitVec.ofNat 16 i)) ⊢ _
        sep_perm
      have hAdd1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
      by_cases hDone : rem = 1
      · have hEq : BitVec.ofNat 64 edges.length == BitVec.ofNat 64 i + 1#64 := by
          rw [hAdd1]; simp [show i + 1 = edges.length by omega]
        have hCond : (BitVec.ofNat 64 edges.length != BitVec.ofNat 64 i + 1#64) = false := by
          simp [bne, hEq]
        refine entails_ite_false hCond ?_
        -- Block 7 -> Block 9 -> ret []
        prog_steps_block
        prog_steps_block
        have hAll : edges.take (i + 1) = edges := List.take_of_length_le (by omega)
        have hDropEmp : BTreeParentSlotsAny (edges.drop (i + 1)) = emp := by
          rw [List.drop_of_length_le (by omega)]; rfl
        conv => lhs; rw [hDropEmp]
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo (rightPtr + 0x278#64) .full ((edges.take i).map AsmCore.leBytes64).flatten ∗
           ptsToU64 (rightPtr + BitVec.ofNat 64 i <<< (3 : Nat) + 0x278#64) .full edges[i] ∗
           ptsTo (rightPtr + 0x278#64 + BitVec.ofNat 64 (8 * (i + 1))) .full
            ((edges.drop (i + 1)).map AsmCore.leBytes64).flatten) ∗
          (BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 (edges.take i) ∗
           ptsTo (edges[i] + 0x160#64) .full (Val.encodeLE .w64 (.int .w64 rightPtr)) ∗
           ptsTo (edges[i] + 0x270#64) .full
            (Val.encodeLE .w16 (.int .w16 (BitVec.truncate 16 (BitVec.ofNat 64 i)))))) ?_
        rw [← hEdgeAddr, ← hEdgeSp]
        refine pure_sepConj_intro_left rfl ?_
        refine sepConj_mono_right _ ?_
        simpa [hAll] using hHdrAppend
      · have hNe : (BitVec.ofNat 64 edges.length != BitVec.ofNat 64 i + 1#64) = true := by
          rw [hAdd1]; simp only [bne_iff_ne, ne_eq]
          intro h; have := congrArg BitVec.toNat h; simp at this; omega
        refine entails_ite_true hNe ?_
        have hNext : edges.length - (rem - 1) = i + 1 := by omega
        refine Entails.trans ?_ (ih (rem - 1)
          [Val.int .w64 (BitVec.ofNat 64 edges.length),
           Val.int .w64 rightPtr,
           Val.int .w64 (BitVec.ofNat 64 i + 1#64)] (by omega))
        dsimp only [inv]
        simp only [hNext]
        refine pure_sepConj_intro_left ⟨by omega, by omega, by rw [hAdd1]⟩ ?_
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo (rightPtr + 0x278#64) .full ((edges.take i).map AsmCore.leBytes64).flatten ∗
           ptsToU64 (rightPtr + BitVec.ofNat 64 i <<< (3 : Nat) + 0x278#64) .full edges[i] ∗
           ptsTo (rightPtr + 0x278#64 + BitVec.ofNat 64 (8 * (i + 1))) .full
            ((edges.drop (i + 1)).map AsmCore.leBytes64).flatten) ∗
          (BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 (edges.take i) ∗
           ptsTo (edges[i] + 0x160#64) .full (Val.encodeLE .w64 (.int .w64 rightPtr)) ∗
           ptsTo (edges[i] + 0x270#64) .full
            (Val.encodeLE .w16 (.int .w16 (BitVec.truncate 16 (BitVec.ofNat 64 i))))) ∗
          BTreeParentSlotsAny (edges.drop (i + 1))) ?_
        rw [← hEdgeAddr, ← hEdgeSp]
        exact sepConj_mono_right _ (sepConj_mono_left _ hHdrAppend)
  refine Entails.trans ?_ (hLoop edges.length
    [Val.int .w64 (BitVec.ofNat 64 edges.length), Val.int .w64 rightPtr, Val.int .w64 0#64])
  dsimp only [inv]
  simp only [Nat.sub_self, List.take_zero, List.drop_zero, BTreeParentHdrsAt_nil, emp_sepConj]
  exact pure_sepConj_intro_left ⟨hlen, Nat.le_refl _, by simp⟩ Entails.rfl

private theorem bsl_edges_wp
    {onExit : ProcessOutcome → Prop} (entryAddr memmoveAddr memcpyAddr : BitVec 64)
    (ab : AllocaId → BitVec 64) (childH lLen rLen count : Nat)
    (leftPtr rightPtr : BitVec 64) (lEdges rEdges : List (BitVec 64))
    (hch0 : childH ≠ 0) (hch : childH + 1 < 2 ^ 64)
    (hc1 : 1 ≤ count) (hcle : count ≤ lLen) (hlcap : lLen ≤ 11) (hrcap : rLen + count ≤ 11)
    (hleLen : lEdges.length = lLen + 1) (hreLen : rEdges.length = rLen + 1) :
    (ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 rLen)) ∗
     BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr lEdges ∗
     BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr rEdges ∗
     BTreeParentHdrsAt btreeLayout24x32 leftPtr (lLen - count + 1) (lEdges.drop (lLen - count + 1)) ∗
     BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 rEdges) ⊢
      wpBlockTerm
        (progArch arm64V4Arch .erased bslProg (bslExt entryAddr memmoveAddr memcpyAddr)
          { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (bslExt entryAddr memmoveAddr memcpyAddr) { tlsBase := 0#64 }
        btreeMap24x32BulkStealLeft_l2 ab
        (fun rets => |==> (⌜rets = []⌝ ∗
          ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 rLen)) ∗
          BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr (bslNewLeftEdges lEdges count) ∗
          BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr (bslNewRightEdges lEdges rEdges count) ∗
          BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 (bslNewRightEdges lEdges rEdges count)))
        (fun rets => |==> (⌜rets = []⌝ ∗
          ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 rLen)) ∗
          BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr (bslNewLeftEdges lEdges count) ∗
          BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr (bslNewRightEdges lEdges rEdges count) ∗
          BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 (bslNewRightEdges lEdges rEdges count)))
        (fun o _ => onExit o) 4
        [Val.int .w64 (BitVec.ofNat 64 childH), Val.int .w64 rightPtr,
         Val.int .w64 (BitVec.ofNat 64 count), Val.int .w64 leftPtr,
         Val.int .w64 (BitVec.ofNat 64 (lLen - count + 1))] := by
  have hCallMemmove : ∀ p, (bslExt entryAddr memmoveAddr memcpyAddr).calls 0 1
      (mkV4GprSpec 1 3 0 (bslMemmovePre p) (bslMemmovePost p)) :=
    fun p => Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ 0 1 _ p)
  have hCallMemcpy : ∀ p, (bslExt entryAddr memmoveAddr memcpyAddr).calls 1 1
      (mkV4GprSpec 1 3 0 (bslMemcpyPre p) (bslMemcpyPost p)) :=
    fun p => Arm64EnvCtx.withCallFam_self _ 1 1 _ p
  refine Entails.trans (Q := BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr lEdges ∗ _) (by sep_perm) ?_
  refine btreeRawEdgesSlotsAt_elim fun hlNw _ => ?_
  refine Entails.trans (Q := BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr rEdges ∗ _) (by sep_perm) ?_
  refine btreeRawEdgesSlotsAt_elim fun hrNw _ => ?_
  have hreFlLen : (rEdges.map AsmCore.leBytes64).flatten.length = 8 * (rLen + 1) := by
    rw [allLen_flatten_len (allLen_map_leBytes64 rEdges), List.length_map, hreLen]
  have hreUninit : ptsToUninit (rightPtr + BitVec.ofNat 64 (0x278 + 8 * rEdges.length))
      (8 * (BTREE_MAX_EDGES - rEdges.length)) =
      (ptsToUninit (rightPtr + 0x278#64 + BitVec.ofNat 64 (rEdges.map AsmCore.leBytes64).flatten.length)
        (8 * count) ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (0x278 + 8 * (rLen + 1 + count)))
        (8 * (BTREE_MAX_EDGES - (rLen + 1 + count)))) := by
    have h1 := ptsToUninit_split (rightPtr + BitVec.ofNat 64 (0x278 + 8 * rEdges.length))
      (8 * count) (8 * (BTREE_MAX_EDGES - (rLen + 1 + count)))
      (by change 8 * count + 8 * (12 - (rLen + 1 + count)) ≤ 2 ^ 64; omega)
    have hsum : 8 * count + 8 * (BTREE_MAX_EDGES - (rLen + 1 + count)) =
        8 * (BTREE_MAX_EDGES - rEdges.length) := by
      change 8 * count + 8 * (12 - (rLen + 1 + count)) = 8 * (12 - rEdges.length); omega
    rw [hsum] at h1; rw [h1]
    have ha1 : rightPtr + BitVec.ofNat 64 (0x278 + 8 * rEdges.length) =
        rightPtr + 0x278#64 + BitVec.ofNat 64 (rEdges.map AsmCore.leBytes64).flatten.length := by
      rw [hreFlLen, hreLen, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
    have ha2 : rightPtr + BitVec.ofNat 64 (0x278 + 8 * rEdges.length) + BitVec.ofNat 64 (8 * count) =
        rightPtr + BitVec.ofNat 64 (0x278 + 8 * (rLen + 1 + count)) := by
      rw [hreLen, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
    rw [ha2, ha1]
  have hleFlSp : ptsTo (leftPtr + 0x278#64) .full (lEdges.map AsmCore.leBytes64).flatten =
      (ptsTo (leftPtr + 0x278#64) .full ((lEdges.take (lLen - count + 1)).map AsmCore.leBytes64).flatten ∗
       ptsTo (leftPtr + 0x278#64 + BitVec.ofNat 64 (8 * (lLen - count + 1))) .full
        ((lEdges.drop (lLen - count + 1)).map AsmCore.leBytes64).flatten) := by
    have hall := allLen_map_leBytes64 lEdges
    have hfl := allLen_flatten_len hall
    rw [List.length_map, hleLen] at hfl
    have hsp := AtomSep.ptsTo_split_at (addr := leftPtr + 0x278#64) (dq := .full)
      (bs := (lEdges.map AsmCore.leBytes64).flatten) (n := 8 * (lLen - count + 1))
      (by rw [hfl]; omega) (by rw [hfl]; omega)
    rw [hsp, ← allLen_flatten_take hall (lLen - count + 1),
        ← allLen_flatten_drop hall (lLen - count + 1), ← List.map_take, ← List.map_drop]
  conv => lhs; rw [hreUninit, hleFlSp]
  -- Block 4: check rightH != 0 -> jump to Block 5
  prog_steps_block
  have hChNe : (BitVec.ofNat 64 childH == 0#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro h; have := congrArg BitVec.toNat h; simp at this; omega
  refine entails_ite_false hChNe ?_
  -- Block 5: Call 5 (memmove right edges)
  prog_steps_block
  prog_ext_call! (hCallMemmove (rightPtr + 0x278#64, (rEdges.map AsmCore.leBytes64).flatten, 8 * count)) => _
  · refine ⟨?_, rfl, ?_, ?_, ?_⟩
    · congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
    · rw [hreFlLen]; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft]; omega
    · rw [hreFlLen]; omega
    · rw [hreFlLen]
      have h1 : (rightPtr + 0x278#64).toNat = rightPtr.toNat + 0x278 := by
        rw [BitVec.toNat_add]; simp; omega
      change (rightPtr + 0x278#64).toNat + (8 * (rLen + 1) + 8 * count) ≤ 2 ^ 64; omega
  refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun staleE => ?_)
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hStaleE => ?_
  dsimp only at hStaleE ⊢
  -- Call 6: memcpy left edges into right edges
  prog_steps_block
  have hShl3Drop : leftPtr + 0x278#64 + BitVec.ofNat 64 (8 * (lLen - count + 1)) =
      leftPtr + BitVec.ofNat 64 (lLen - count + 1) <<< (3 : Nat) + 0x278#64 := by
    have hShl3eq : BitVec.ofNat 64 (8 * (lLen - count + 1)) =
        BitVec.ofNat 64 (lLen - count + 1) <<< (3 : Nat) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
    rw [hShl3eq, BitVec.add_assoc, BitVec.add_assoc]
    rw [BitVec.add_comm 0x278#64]
  conv => lhs; rw [hShl3Drop]
  prog_ext_call! (hCallMemcpy (staleE, ((lEdges.drop (lLen - count + 1)).map AsmCore.leBytes64).flatten)) => _
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hStaleE]; simp [BitVec.toNat_shiftLeft]; omega
    · rw [allLen_flatten_len (allLen_map_leBytes64 _), List.length_map, List.length_drop, hleLen]
      simp [BitVec.toNat_shiftLeft]; omega
    · have h1 : (rightPtr + 0x278#64).toNat = rightPtr.toNat + 0x278 := by
        rw [BitVec.toNat_add]; simp; omega
      rw [h1]; simp [BitVec.toNat_shiftLeft]; omega
    · have h1 : (leftPtr + BitVec.ofNat 64 (lLen - count + 1) <<< (3 : Nat) + 0x278#64).toNat =
          leftPtr.toNat + 0x278 + 8 * (lLen - count + 1) := by
        rw [← hShl3Drop, BitVec.toNat_add, BitVec.toNat_add]; simp; omega
      rw [h1]; simp [BitVec.toNat_shiftLeft]; omega
  -- Step to Block 6 loop
  prog_steps_block
  dsimp only
  have hNewRE : bslNewRightEdges lEdges rEdges count = lEdges.drop (lLen - count + 1) ++ rEdges := by
    simp only [bslNewRightEdges, hleLen, show lLen + 1 - count = lLen - count + 1 by omega]
  have hNewRELen : (bslNewRightEdges lEdges rEdges count).length = count + rLen + 1 := by
    rw [bslNewRightEdges_length _ _ (by omega), hreLen]; omega
  have hMergeRE :
      (ptsTo (rightPtr + 0x278#64) .full ((lEdges.drop (lLen - count + 1)).map AsmCore.leBytes64).flatten ∗
       ptsTo (rightPtr + 0x278#64 + BitVec.ofNat 64 (8 * count)) .full
        (rEdges.map AsmCore.leBytes64).flatten) =
      ptsTo (rightPtr + 0x278#64) .full ((bslNewRightEdges lEdges rEdges count).map AsmCore.leBytes64).flatten := by
    rw [hNewRE, List.map_append, List.flatten_append]
    have hfl1 : ((lEdges.drop (lLen - count + 1)).map AsmCore.leBytes64).flatten.length = 8 * count := by
      rw [allLen_flatten_len (allLen_map_leBytes64 _), List.length_map, List.length_drop, hleLen]; omega
    have hfl2 : (rEdges.map AsmCore.leBytes64).flatten.length = 8 * (rLen + 1) := hreFlLen
    rw [ptsTo_append (by rw [hfl1, hfl2]; omega), hfl1]
  have hLoopArg : BitVec.ofNat 64 count + BitVec.ofNat 64 rLen + 1#64 =
      BitVec.ofNat 64 (bslNewRightEdges lEdges rEdges count).length := by
    rw [hNewRELen]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  let F_rest :=
    ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 rLen)) ∗
    ptsTo (leftPtr + 0x278#64) .full ((lEdges.take (lLen - count + 1)).map AsmCore.leBytes64).flatten ∗
    ptsTo (leftPtr + BitVec.ofNat 64 (lLen - count + 1) <<< (3 : Nat) + 0x278#64) .full
      ((lEdges.drop (lLen - count + 1)).map AsmCore.leBytes64).flatten ∗
    ptsToUninit (leftPtr + BitVec.ofNat 64 (0x278 + 8 * lEdges.length))
      (8 * (BTREE_MAX_EDGES - lEdges.length)) ∗
    ptsToUninit (rightPtr + BitVec.ofNat 64 (0x278 + 8 * (rLen + 1 + count)))
      (8 * (BTREE_MAX_EDGES - (rLen + 1 + count)))
  refine Entails.trans (Q := F_rest ∗
      (ptsTo (rightPtr + 0x278#64) .full ((bslNewRightEdges lEdges rEdges count).map AsmCore.leBytes64).flatten ∗
       BTreeParentSlotsAny (bslNewRightEdges lEdges rEdges count))) (by
    dsimp only [F_rest]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 rLen)) ∗
       ptsTo (leftPtr + 0x278#64) .full ((lEdges.take (lLen - count + 1)).map AsmCore.leBytes64).flatten ∗
       ptsTo (leftPtr + BitVec.ofNat 64 (lLen - count + 1) <<< (3 : Nat) + 0x278#64) .full
         ((lEdges.drop (lLen - count + 1)).map AsmCore.leBytes64).flatten ∗
       ptsToUninit (leftPtr + BitVec.ofNat 64 (0x278 + 8 * lEdges.length))
         (8 * (BTREE_MAX_EDGES - lEdges.length)) ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (0x278 + 8 * (rLen + 1 + count)))
         (8 * (BTREE_MAX_EDGES - (rLen + 1 + count)))) ∗
      (ptsTo (rightPtr + 0x278#64) .full ((lEdges.drop (lLen - count + 1)).map AsmCore.leBytes64).flatten ∗
       ptsTo (rightPtr + 0x278#64 + BitVec.ofNat 64 (8 * count)) .full
        (rEdges.map AsmCore.leBytes64).flatten) ∗
      (BTreeParentHdrsAt btreeLayout24x32 leftPtr (lLen - count + 1) (lEdges.drop (lLen - count + 1)) ∗
       BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 rEdges)) ?_
    rw [hMergeRE]
    refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
    rw [hNewRE, btreeParentSlotsAny_append]
    exact sepConj_mono (btreeParentHdrsAt_to_any _ _ _) (btreeParentHdrsAt_to_any _ _ _)) ?_
  have hLoop := bsl_blk6_loop (onExit := onExit) entryAddr memmoveAddr memcpyAddr ab rightPtr
    (bslNewRightEdges lEdges rEdges count) (by omega) (by omega)
  have hPostPack : ∀ rets : List Val,
      (F_rest ∗ (⌜rets = []⌝ ∗
        ptsTo (rightPtr + 0x278#64) .full ((bslNewRightEdges lEdges rEdges count).map AsmCore.leBytes64).flatten ∗
        BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 (bslNewRightEdges lEdges rEdges count))) ⊢
      |==> (⌜rets = []⌝ ∗
        ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 rLen)) ∗
        BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr (bslNewLeftEdges lEdges count) ∗
        BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr (bslNewRightEdges lEdges rEdges count) ∗
        BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 (bslNewRightEdges lEdges rEdges count)) := by
    intro rets
    dsimp only [F_rest]
    rw [← hShl3Drop]
    have hDropUninit : ptsTo (leftPtr + 0x278#64 + BitVec.ofNat 64 (8 * (lLen - count + 1))) .full
        ((lEdges.drop (lLen - count + 1)).map AsmCore.leBytes64).flatten ⊢
        |==> ptsToUninit (leftPtr + BitVec.ofNat 64 (0x278 + 8 * (lLen - count + 1))) (8 * count) := by
      have hlenDrop : ((lEdges.drop (lLen - count + 1)).map AsmCore.leBytes64).flatten.length = 8 * count := by
        rw [allLen_flatten_len (allLen_map_leBytes64 _), List.length_map, List.length_drop, hleLen]; omega
      have haddr : leftPtr + 0x278#64 + BitVec.ofNat 64 (8 * (lLen - count + 1)) =
          leftPtr + BitVec.ofNat 64 (0x278 + 8 * (lLen - count + 1)) := by
        rw [BitVec.add_assoc]; exact congrArg (leftPtr + ·) (BitVec.eq_of_toNat_eq (by simp))
      rw [haddr]
      exact spatial_ptsTo_bupd_uninit_0 Entails.rfl hlenDrop rfl
    have hMergeLU : (ptsToUninit (leftPtr + BitVec.ofNat 64 (0x278 + 8 * (lLen - count + 1))) (8 * count) ∗
        ptsToUninit (leftPtr + BitVec.ofNat 64 (0x278 + 8 * lEdges.length))
          (8 * (BTREE_MAX_EDGES - lEdges.length))) =
        ptsToUninit (leftPtr + BitVec.ofNat 64 (0x278 + 8 * (bslNewLeftEdges lEdges count).length))
          (8 * (BTREE_MAX_EDGES - (bslNewLeftEdges lEdges count).length)) := by
      have hlenL : (bslNewLeftEdges lEdges count).length = lLen - count + 1 := by
        rw [bslNewLeftEdges_length, hleLen]; omega
      rw [hlenL]
      exact ptsToUninit_remerge_eq (by change 8 * (12 - (lLen - count + 1)) ≤ 2 ^ 64; omega)
        (by rw [BitVec.add_assoc]; exact congrArg (leftPtr + ·) (BitVec.eq_of_toNat_eq (by simp; omega)))
        (by change 8 * count + 8 * (12 - lEdges.length) = 8 * (12 - (lLen - count + 1)); omega)
    have hNewLE : bslNewLeftEdges lEdges count = lEdges.take (lLen - count + 1) := by
      simp only [bslNewLeftEdges, hleLen, show lLen + 1 - count = lLen - count + 1 by omega]
    have hNewREU : ptsToUninit (rightPtr + BitVec.ofNat 64 (0x278 + 8 * (rLen + 1 + count)))
        (8 * (BTREE_MAX_EDGES - (rLen + 1 + count))) =
        ptsToUninit (rightPtr + BitVec.ofNat 64 (0x278 + 8 * (bslNewRightEdges lEdges rEdges count).length))
          (8 * (BTREE_MAX_EDGES - (bslNewRightEdges lEdges rEdges count).length)) := by
      rw [show (bslNewRightEdges lEdges rEdges count).length = rLen + 1 + count by omega]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (leftPtr + 0x278#64 + BitVec.ofNat 64 (8 * (lLen - count + 1))) .full
        ((lEdges.drop (lLen - count + 1)).map AsmCore.leBytes64).flatten ∗ _) ?_
    refine Entails.trans (bupd_pair hDropUninit (bupd_intro _)) (bupd_mono ?_)
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜rets = []⌝ ∗
      ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 rLen)) ∗
      (ptsTo (leftPtr + 0x278#64) .full ((lEdges.take (lLen - count + 1)).map AsmCore.leBytes64).flatten ∗
       (ptsToUninit (leftPtr + BitVec.ofNat 64 (0x278 + 8 * (lLen - count + 1))) (8 * count) ∗
        ptsToUninit (leftPtr + BitVec.ofNat 64 (0x278 + 8 * lEdges.length))
          (8 * (BTREE_MAX_EDGES - lEdges.length)))) ∗
      (ptsTo (rightPtr + 0x278#64) .full ((bslNewRightEdges lEdges rEdges count).map AsmCore.leBytes64).flatten ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (0x278 + 8 * (rLen + 1 + count)))
        (8 * (BTREE_MAX_EDGES - (rLen + 1 + count)))) ∗
      BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 (bslNewRightEdges lEdges rEdges count)) ?_
    rw [hMergeLU, ← hNewLE, hNewREU]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono ?_ (sepConj_mono ?_ Entails.rfl)))
    · exact btreeRawEdgesSlotsAt_intro hlNw (by rw [bslNewLeftEdges_length]; change lEdges.length - count ≤ 12; omega)
    · exact btreeRawEdgesSlotsAt_intro hrNw (by change (bslNewRightEdges lEdges rEdges count).length ≤ 12; omega)
  have hLoop' : (ptsTo (rightPtr + 0x278#64) .full ((bslNewRightEdges lEdges rEdges count).map AsmCore.leBytes64).flatten ∗
      BTreeParentSlotsAny (bslNewRightEdges lEdges rEdges count)) ⊢
      wpBlockTerm
        (progArch arm64V4Arch .erased bslProg (bslExt entryAddr memmoveAddr memcpyAddr)
          { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (bslExt entryAddr memmoveAddr memcpyAddr) { tlsBase := 0#64 }
        btreeMap24x32BulkStealLeft_l2 ab
        (fun rets => ⌜rets = []⌝ ∗
          ptsTo (rightPtr + 0x278#64) .full ((bslNewRightEdges lEdges rEdges count).map AsmCore.leBytes64).flatten ∗
          BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 (bslNewRightEdges lEdges rEdges count))
        (fun rets => ⌜rets = []⌝ ∗
          ptsTo (rightPtr + 0x278#64) .full ((bslNewRightEdges lEdges rEdges count).map AsmCore.leBytes64).flatten ∗
          BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 (bslNewRightEdges lEdges rEdges count))
        (fun o _ => onExit o) 6
        [Val.int .w64 (BitVec.ofNat 64 count + BitVec.ofNat 64 rLen + 1#64),
         Val.int .w64 rightPtr, Val.int .w64 0#64] := by
    rw [hLoopArg]; exact hLoop
  refine Entails.trans (sepConj_mono_right F_rest hLoop') ?_
  refine Entails.trans (wpBlockTerm_frame F_rest) ?_
  exact wpBlockTerm_mono_sep hPostPack hPostPack

private theorem bsl_reclaim_alloca (ab : AllocaId → BitVec 64)
    (b08 b16_1 b16_2 b16_3 b40 b48 b58 b70 b80 b90 ba0 : List (BitVec 8))
    (h08 : b08.length = 8) (h16_1 : b16_1.length = 16) (h16_2 : b16_2.length = 16)
    (h16_3 : b16_3.length = 16) (h40 : b40.length = 8) (h48 : b48.length = 16)
    (h58 : b58.length = 16) (h70 : b70.length = 16) (h80 : b80.length = 8)
    (h90 : b90.length = 16) (ha0 : ba0.length = 16) :
    (⌜(ab 0).toNat + 192 ≤ 2 ^ 64⌝ ∗
     ptsToUninit (ab 0) 8 ∗
     ptsTo (ab 0 + 8#64) .full b08 ∗
     ptsTo (ab 0 + 16#64) .full b16_1 ∗
     ptsTo (ab 0 + 32#64) .full b16_2 ∗
     ptsTo (ab 0 + 48#64) .full b16_3 ∗
     ptsTo (ab 0 + 64#64) .full b40 ∗
     ptsTo (ab 0 + 72#64) .full b48 ∗
     ptsTo (ab 0 + 88#64) .full b58 ∗
     ptsToUninit (ab 0 + 104#64) 8 ∗
     ptsTo (ab 0 + 112#64) .full b70 ∗
     ptsTo (ab 0 + 128#64) .full b80 ∗
     ptsToUninit (ab 0 + 136#64) 8 ∗
     ptsTo (ab 0 + 144#64) .full b90 ∗
     ptsTo (ab 0 + 160#64) .full ba0 ∗
     ptsToUninit (ab 0 + 176#64) 16) ⊢
      |==> midAllocaRes arm64V4Arch.logic btreeMap24x32BulkStealLeft_l2.allocas ab := by
  refine pure_sepConj_elim_left fun hnw => ?_
  have hr : ∀ {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat},
      bs.length = n → ptsTo p .full bs ⊢ |==> ptsToUninit p n :=
    fun h => spatial_ptsTo_bupd_uninit_0 Entails.rfl h rfl
  refine Entails.trans
    (bupd_pair (bupd_intro (ptsToUninit (ab 0) 8))
      (bupd_pair (hr h08)
        (bupd_pair (hr h16_1)
          (bupd_pair (hr h16_2)
            (bupd_pair (hr h16_3)
              (bupd_pair (hr h40)
                (bupd_pair (hr h48)
                  (bupd_pair (hr h58)
                    (bupd_pair (bupd_intro (ptsToUninit (ab 0 + 104#64) 8))
                      (bupd_pair (hr h70)
                        (bupd_pair (hr h80)
                          (bupd_pair (bupd_intro (ptsToUninit (ab 0 + 136#64) 8))
                            (bupd_pair (hr h90)
                              (bupd_pair (hr ha0)
                                (bupd_intro (ptsToUninit (ab 0 + 176#64) 16))))))))))))))))
    (bupd_mono ?_)
  change _ ⊢ ⌜(ab 0).toNat + 192 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 192 ∗ emp
  refine pure_sepConj_intro_left hnw ?_
  rw [sepConj_emp]
  have hm : ptsToUninit (ab 0) 192 =
      (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗
       ptsToUninit (ab 0 + 32#64) 16 ∗ ptsToUninit (ab 0 + 48#64) 16 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
       ptsToUninit (ab 0 + 72#64) 16 ∗ ptsToUninit (ab 0 + 88#64) 16 ∗ ptsToUninit (ab 0 + 104#64) 8 ∗
       ptsToUninit (ab 0 + 112#64) 16 ∗ ptsToUninit (ab 0 + 128#64) 8 ∗ ptsToUninit (ab 0 + 136#64) 8 ∗
       ptsToUninit (ab 0 + 144#64) 16 ∗ ptsToUninit (ab 0 + 160#64) 16 ∗ ptsToUninit (ab 0 + 176#64) 16) := by
    have s1 := ptsToUninit_split (ab 0) 176 16 (by decide)
    have s2 := ptsToUninit_split (ab 0) 160 16 (by decide)
    have s3 := ptsToUninit_split (ab 0) 144 16 (by decide)
    have s4 := ptsToUninit_split (ab 0) 136 8 (by decide)
    have s5 := ptsToUninit_split (ab 0) 128 8 (by decide)
    have s6 := ptsToUninit_split (ab 0) 112 16 (by decide)
    have s7 := ptsToUninit_split (ab 0) 104 8 (by decide)
    have s8 := ptsToUninit_split (ab 0) 88 16 (by decide)
    have s9 := ptsToUninit_split (ab 0) 72 16 (by decide)
    have s10 := ptsToUninit_split (ab 0) 64 8 (by decide)
    have s11 := ptsToUninit_split (ab 0) 48 16 (by decide)
    have s12 := ptsToUninit_split (ab 0) 32 16 (by decide)
    have s13 := ptsToUninit_split (ab 0) 16 16 (by decide)
    have s14 := ptsToUninit_split (ab 0) 8 8 (by decide)
    change ptsToUninit (ab 0) (176 + 16) = _
    rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14]; sep_perm
  rw [hm]; sep_perm

private theorem bsl_reclaim_left_tail {s : Nat} {base : BitVec 64}
    {xs : List (List (BitVec 8))} {count : Nat}
    (hall : AllLen s xs) (hs : s = 24 ∨ s = 32)
    (hc1 : 1 ≤ count) (hcle : count ≤ xs.length) (hcap : xs.length ≤ 11) :
    (ptsTo (base + BitVec.ofNat 64 (s * (xs.length - count))) .full (xs.getD (xs.length - count) []) ∗
     ptsTo (base + BitVec.ofNat 64 (s * (xs.length - count + 1))) .full (xs.drop (xs.length - count + 1)).flatten ∗
     ptsToUninit (base + BitVec.ofNat 64 (s * xs.length)) (s * (BTREE_CAPACITY - xs.length))) ⊢
      |==> ptsToUninit (base + BitVec.ofNat 64 (s * (xs.length - count)))
        (s * (BTREE_CAPACITY - (xs.length - count))) := by
  have h1 : ptsTo (base + BitVec.ofNat 64 (s * (xs.length - count))) .full
      (xs.getD (xs.length - count) []) ⊢
      |==> ptsToUninit (base + BitVec.ofNat 64 (s * (xs.length - count))) s :=
    spatial_ptsTo_bupd_uninit_0 Entails.rfl (allLen_getD_len hall (by omega)) rfl
  have h2 : ptsTo (base + BitVec.ofNat 64 (s * (xs.length - count + 1))) .full
      (xs.drop (xs.length - count + 1)).flatten ⊢
      |==> ptsToUninit (base + BitVec.ofNat 64 (s * (xs.length - count + 1))) (s * (count - 1)) := by
    have hlen : (xs.drop (xs.length - count + 1)).flatten.length = s * (count - 1) := by
      rw [allLen_flatten_len (allLen_drop hall _), List.length_drop]; congr 1; omega
    exact spatial_ptsTo_bupd_uninit_0 Entails.rfl hlen rfl
  refine Entails.trans (bupd_pair h1 (bupd_pair h2 (bupd_intro _))) (bupd_mono ?_)
  have hm1 : (ptsToUninit (base + BitVec.ofNat 64 (s * (xs.length - count))) s ∗
      ptsToUninit (base + BitVec.ofNat 64 (s * (xs.length - count + 1))) (s * (count - 1))) =
      ptsToUninit (base + BitVec.ofNat 64 (s * (xs.length - count))) (s * count) :=
    ptsToUninit_remerge_eq (by rcases hs with rfl | rfl <;> omega)
      (by rw [BitVec.add_assoc]; exact congrArg (base + ·) (BitVec.eq_of_toNat_eq (by simp; rcases hs with rfl | rfl <;> omega)))
      (by rcases hs with rfl | rfl <;> omega)
  have hm2 : (ptsToUninit (base + BitVec.ofNat 64 (s * (xs.length - count))) (s * count) ∗
      ptsToUninit (base + BitVec.ofNat 64 (s * xs.length)) (s * (BTREE_CAPACITY - xs.length))) =
      ptsToUninit (base + BitVec.ofNat 64 (s * (xs.length - count)))
        (s * (BTREE_CAPACITY - (xs.length - count))) :=
    ptsToUninit_remerge_eq (by change s * (11 - (xs.length - count)) ≤ 2 ^ 64; rcases hs with rfl | rfl <;> omega)
      (by rw [BitVec.add_assoc]; exact congrArg (base + ·) (BitVec.eq_of_toNat_eq (by simp; rcases hs with rfl | rfl <;> omega)))
      (by change s * count + s * (11 - xs.length) = s * (11 - (xs.length - count)); rcases hs with rfl | rfl <;> omega)
  rw [← hm2, ← hm1]; sep_perm

private theorem bsl_merge_right_slots {s : Nat} {base : BitVec 64}
    {lXs rXs : List (List (BitVec 8))} {sep : List (BitVec 8)} {count : Nat}
    (hlAll : AllLen s lXs) (hrAll : AllLen s rXs) (hsep : sep.length = s) (hs : s = 24 ∨ s = 32)
    (hc1 : 1 ≤ count) (hcle : count ≤ lXs.length) (hrcap : rXs.length + count ≤ 11) :
    (ptsTo base .full (lXs.drop (lXs.length - count + 1)).flatten ∗
     ptsTo (base + BitVec.ofNat 64 (s * (count - 1))) .full sep ∗
     ptsTo (base + BitVec.ofNat 64 (s * count)) .full rXs.flatten) =
      ptsTo base .full (bslNewRight lXs sep rXs count).flatten := by
  rw [flatten_bslNewRight hlAll, ← allLen_flatten_drop hlAll]
  have h1 : (lXs.drop (lXs.length - count + 1)).flatten.length = s * (count - 1) := by
    rw [allLen_flatten_len (allLen_drop hlAll _), List.length_drop]; congr 1; omega
  have h2 : rXs.flatten.length = s * rXs.length := allLen_flatten_len hrAll
  have h12 : ((lXs.drop (lXs.length - count + 1)).flatten ++ sep).length = s * count := by
    rw [List.length_append, h1, hsep]; rcases hs with rfl | rfl <;> omega
  rw [ptsTo_append (by rw [h12, h2]; rcases hs with rfl | rfl <;> omega),
      ptsTo_append (by rw [h1, hsep]; rcases hs with rfl | rfl <;> omega), h1, h12]
  sep_perm

private theorem bsl_raw_wp
    {onExit : ProcessOutcome → Prop} (entryAddr memmoveAddr memcpyAddr : BitVec 64)
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sepK sepV : List (BitVec 8))
    (lVals lKeys rVals rKeys : List (List (BitVec 8)))
    (lEdges rEdges : List (BitVec 64)) (count : Nat)
    (args : List Val) :
    (bslRawV4Spec ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sepK sepV
      lVals lKeys rVals rKeys lEdges rEdges count).pre args ⊢
      wpProgCall arm64V4Arch .erased bslProg (bslExt entryAddr memmoveAddr memcpyAddr)
        { tlsBase := 0#64 } (fun o _ => onExit o) 2 0 args
        ((bslRawV4Spec ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sepK sepV
          lVals lKeys rVals rKeys lEdges rEdges count).post args) := by
  dsimp only [bslRawV4Spec, mkV4GprSpec]
  refine matchGprList_elim2 (Q := fun a =>
    wpProgCall arm64V4Arch .erased bslProg (bslExt entryAddr memmoveAddr memcpyAddr)
      { tlsBase := 0#64 } (fun o _ => onExit o) 2 0 a fun rets =>
      matchGprList 2 a fun xs =>
        matchGprList 0 rets
          (bslRawPost ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sepK sepV
            lVals lKeys rVals rKeys lEdges rEdges count xs)) fun x0 x1 => ?_
  dsimp only [matchGprList, bslRawPre, bslRawPost]
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hc1, hcle, hrcap, hlcap, hidx, hch, hsepK, hsepV⟩ => ?_
  subst hx0; subst hx1
  refine Entails.trans (Q := BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr lVals lKeys lKeys.length ∗ _)
    (by sep_perm) ?_
  refine btreeRawNodeSlotsAt_elim fun hlNz hlAl hlNw _ _ hlkAll hlvLen hlvAll => ?_
  refine Entails.trans (Q := BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr rVals rKeys rKeys.length ∗ _)
    (by sep_perm) ?_
  refine btreeRawNodeSlotsAt_elim fun hrNz hrAl hrNw _ _ hrkAll hrvLen hrvAll => ?_
  unfold BTreeBalancingCtxHdrAt
  simp only [btreeLayout24x32_keyPtr, btreeLayout24x32_valPtr]
  generalize hEdgesPre : (if childH = 0 then emp else
      ⌜lEdges.length = lKeys.length + 1 ∧ rEdges.length = rKeys.length + 1⌝ ∗
      BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr lEdges ∗
      BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr rEdges ∗
      BTreeParentHdrsAt btreeLayout24x32 leftPtr (lKeys.length - count + 1)
        (lEdges.drop (lKeys.length - count + 1)) ∗
      BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 rEdges) = edgesPre
  have hrcap' : rKeys.length + count ≤ 11 := hrcap
  have hlcap' : lKeys.length ≤ 11 := hlcap
  have hidx' : leftEdgeIdx < 11 := hidx
  have hrkUninit : ptsToUninit (rightPtr + BitVec.ofNat 64 (0x168 + 24 * rKeys.length))
      (24 * (BTREE_CAPACITY - rKeys.length)) =
      (ptsToUninit (rightPtr + 0x168#64 + BitVec.ofNat 64 rKeys.flatten.length) (24 * count) ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (0x168 + 24 * (rKeys.length + count)))
        (24 * (BTREE_CAPACITY - (rKeys.length + count)))) := by
    have hfl : rKeys.flatten.length = 24 * rKeys.length := allLen_flatten_len hrkAll
    have h1 := ptsToUninit_split (rightPtr + BitVec.ofNat 64 (0x168 + 24 * rKeys.length))
      (24 * count) (24 * (BTREE_CAPACITY - (rKeys.length + count)))
      (by change 24 * count + 24 * (11 - (rKeys.length + count)) ≤ 2 ^ 64; omega)
    have hsum : 24 * count + 24 * (BTREE_CAPACITY - (rKeys.length + count)) =
        24 * (BTREE_CAPACITY - rKeys.length) := by
      change 24 * count + 24 * (11 - (rKeys.length + count)) = 24 * (11 - rKeys.length); omega
    rw [hsum] at h1; rw [h1]
    congr 1
    · congr 1; rw [hfl, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
    · congr 1; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  have hrvUninit : ptsToUninit (rightPtr + BitVec.ofNat 64 (32 * rKeys.length))
      (32 * (BTREE_CAPACITY - rKeys.length)) =
      (ptsToUninit (rightPtr + BitVec.ofNat 64 rVals.flatten.length) (32 * count) ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (32 * (rKeys.length + count)))
        (32 * (BTREE_CAPACITY - (rKeys.length + count)))) := by
    have hfl : rVals.flatten.length = 32 * rKeys.length := by rw [allLen_flatten_len hrvAll, hrvLen]
    have h1 := ptsToUninit_split (rightPtr + BitVec.ofNat 64 (32 * rKeys.length))
      (32 * count) (32 * (BTREE_CAPACITY - (rKeys.length + count)))
      (by change 32 * count + 32 * (11 - (rKeys.length + count)) ≤ 2 ^ 64; omega)
    have hsum : 32 * count + 32 * (BTREE_CAPACITY - (rKeys.length + count)) =
        32 * (BTREE_CAPACITY - rKeys.length) := by
      change 32 * count + 32 * (11 - (rKeys.length + count)) = 32 * (11 - rKeys.length); omega
    rw [hsum] at h1; rw [h1]
    congr 1
    · rw [hfl]
    · congr 1; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  rw [hrkUninit, hrvUninit]
  prog_inline
  intro ab hAb
  prog_alloca_split (ab 0) into [8, 8, 16, 16, 16, 8, 16, 16, 8, 16, 8, 8, 16, 16, 16]
  have hzextR : BitVec.zeroExtend 64 (BitVec.ofNat 16 rKeys.length) = BitVec.ofNat 64 rKeys.length := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hzextL : BitVec.zeroExtend 64 (BitVec.ofNat 16 lKeys.length) = BitVec.ofNat 64 lKeys.length := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  -- Block 0: load rightPtr, right.len, check count + rLen < 12
  prog_steps_block
  have hbr0 : ((12#64).ule (BitVec.ofNat 64 count + BitVec.ofNat 64 rKeys.length)) = false := by
    simp only [BitVec.ule, BitVec.toNat_add, BitVec.toNat_ofNat]; simp; omega
  rw [hzextR, hbr0]; simp only [Bool.false_eq_true, ↓reduceIte]
  -- Block 1: load leftPtr, left.len, check count <= lLen
  prog_steps_block
  have hbr1 : ((BitVec.ofNat 64 lKeys.length).ult (BitVec.ofNat 64 count)) = false := by
    simp only [BitVec.ult, BitVec.toNat_ofNat]; simp; omega
  rw [hzextL, hbr1]; simp only [Bool.false_eq_true, ↓reduceIte]
  -- Helper proofs for calling memmove / memcpy in bslExt
  have hCallMemmove : ∀ p, (bslExt entryAddr memmoveAddr memcpyAddr).calls 0 1
      (mkV4GprSpec 1 3 0 (bslMemmovePre p) (bslMemmovePost p)) :=
    fun p => Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ 0 1 _ p)
  have hCallMemcpy : ∀ p, (bslExt entryAddr memmoveAddr memcpyAddr).calls 1 1
      (mkV4GprSpec 1 3 0 (bslMemcpyPre p) (bslMemcpyPost p)) :=
    fun p => Arm64EnvCtx.withCallFam_self _ 1 1 _ p
  -- Block 2: store new lens, memmove right keys & vals
  prog_steps_block
  -- Call 1: memmove(rightPtr + 0x168 + 24 * count, rightPtr + 0x168, 24 * rLen)
  prog_ext_call! (hCallMemmove (rightPtr + 0x168#64, rKeys.flatten, Nat.mul 24 count)) => _
  · refine ⟨?_, rfl, ?_, ?_, ?_⟩
    · congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
    · rw [allLen_flatten_len hrkAll]
      simp [BitVec.toNat_shiftLeft, BitVec.toNat_add]; omega
    · rw [allLen_flatten_len hrkAll]; omega
    · rw [allLen_flatten_len hrkAll]
      have h1 : (rightPtr + 0x168#64).toNat = rightPtr.toNat + 0x168 := by
        rw [BitVec.toNat_add]; simp; omega
      change (rightPtr + 0x168#64).toNat + (24 * rKeys.length + 24 * count) ≤ 2 ^ 64
      omega
  refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun staleK => ?_)
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hStaleK => ?_
  -- Call 2: memmove(rightPtr + 32 * count, rightPtr, 32 * rLen)
  prog_steps_block
  prog_ext_call! (hCallMemmove (rightPtr, rVals.flatten, Nat.mul 32 count)) => _
  · refine ⟨?_, rfl, ?_, ?_, ?_⟩
    · congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
    · rw [allLen_flatten_len hrvAll, hrvLen]
      simp [BitVec.toNat_shiftLeft]; omega
    · rw [allLen_flatten_len hrvAll, hrvLen]; omega
    · rw [allLen_flatten_len hrvAll, hrvLen]
      change rightPtr.toNat + (32 * rKeys.length + 32 * count) ≤ 2 ^ 64; omega
  refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun staleV => ?_)
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hStaleV => ?_
  prog_steps_block
  -- Normalize Block 2 exit condition and Block 3 args
  dsimp only at hStaleK hStaleV ⊢
  have hSubLC : BitVec.ofNat 64 lKeys.length - BitVec.ofNat 64 count =
      BitVec.ofNat 64 (lKeys.length - count) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  have hSubLC1 : BitVec.ofNat 64 (lKeys.length - count) + 1#64 =
      BitVec.ofNat 64 (lKeys.length - count + 1) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hSubC1 : BitVec.ofNat 64 lKeys.length - BitVec.ofNat 64 (lKeys.length - count + 1) =
      BitVec.ofNat 64 (count - 1) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  have hC1 : BitVec.ofNat 64 count - 1#64 = BitVec.ofNat 64 (count - 1) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  simp only [hSubLC, hSubLC1, hSubC1, hC1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  -- Split staleK, staleV, lKeys, lVals before Block 3
  have hStaleKSp : ptsTo (rightPtr + 0x168#64) .full staleK =
      (ptsTo (rightPtr + 0x168#64) .full (staleK.take (24 * (count - 1))) ∗
       ptsTo (rightPtr + 0x168#64 + BitVec.ofNat 64 (24 * (count - 1))) .full
        (staleK.drop (24 * (count - 1)))) :=
    AtomSep.ptsTo_split_at (by rw [hStaleK]; change 24 * (count - 1) ≤ 24 * count; omega)
      (by rw [hStaleK]; change 24 * count ≤ 2 ^ 64; omega)
  have hStaleVSp : ptsTo rightPtr .full staleV =
      (ptsTo rightPtr .full (staleV.take (32 * (count - 1))) ∗
       ptsTo (rightPtr + BitVec.ofNat 64 (32 * (count - 1))) .full
        (staleV.drop (32 * (count - 1)))) :=
    AtomSep.ptsTo_split_at (by rw [hStaleV]; change 32 * (count - 1) ≤ 32 * count; omega)
      (by rw [hStaleV]; change 32 * count ≤ 2 ^ 64; omega)
  have hlKeysSp := allLen_ptsTo_split3 (base := leftPtr + 0x168#64) hlkAll
    (k := lKeys.length - count) (by omega) (by omega)
  have hlValsSp := allLen_ptsTo_split3 (base := leftPtr) hlvAll
    (k := lKeys.length - count) (by omega) (by omega)
  simp only [hStaleKSp, hStaleVSp, hlKeysSp, hlValsSp]
  -- Block 3: Call 3 (memcpy keys)
  prog_steps_block
  have hUmaddl : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (lKeys.length - count + 1))) * 24#64 =
      BitVec.ofNat 64 (24 * (lKeys.length - count + 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hMul24 : (BitVec.ofNat 64 (count - 1) + BitVec.ofNat 64 (count - 1) <<< (1 : Nat)) <<< (3 : Nat) =
      BitVec.ofNat 64 (24 * (count - 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, BitVec.toNat_add]; omega
  conv => lhs; rw [← hUmaddl]
  prog_ext_call! (hCallMemcpy (staleK.take (24 * (count - 1)),
      (lKeys.drop (lKeys.length - count + 1)).flatten)) => _
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hMul24, List.length_take_of_le (by rw [hStaleK]; change 24 * (count - 1) ≤ 24 * count; omega)]
      simp; omega
    · rw [hMul24, allLen_flatten_len (allLen_drop hlkAll _), List.length_drop]; simp; omega
    · rw [hMul24]
      have h1 : (rightPtr + 0x168#64).toNat = rightPtr.toNat + 0x168 := by
        rw [BitVec.toNat_add]; simp; omega
      rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [hUmaddl, hMul24]
      have h1 : (leftPtr + 0x168#64 + BitVec.ofNat 64 (24 * (lKeys.length - count + 1))).toNat =
          leftPtr.toNat + 0x168 + 24 * (lKeys.length - count + 1) := by
        rw [BitVec.toNat_add, BitVec.toNat_add]; simp; omega
      rw [h1]; simp; omega
  -- Call 4: memcpy vals
  prog_steps_block
  have hShl5Drop : BitVec.ofNat 64 (lKeys.length - count + 1) <<< (5 : Nat) =
      BitVec.ofNat 64 (32 * (lKeys.length - count + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
  have hShl5C1 : BitVec.ofNat 64 (count - 1) <<< (5 : Nat) =
      BitVec.ofNat 64 (32 * (count - 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
  conv => lhs; rw [← hShl5Drop]
  prog_ext_call! (hCallMemcpy (staleV.take (32 * (count - 1)),
      (lVals.drop (lKeys.length - count + 1)).flatten)) => _
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hShl5C1, List.length_take_of_le (by rw [hStaleV]; change 32 * (count - 1) ≤ 32 * count; omega)]
      simp; omega
    · rw [hShl5C1, allLen_flatten_len (allLen_drop hlvAll _), List.length_drop]; simp; omega
    · rw [hShl5C1]; simp; omega
    · rw [hShl5Drop, hShl5C1]
      have h1 : (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length - count + 1))).toNat =
          leftPtr.toNat + 32 * (lKeys.length - count + 1) := by
        rw [BitVec.toNat_add]; simp; omega
      rw [h1]; simp; omega
  -- Prepare the 6 separator-swap 24B/32B slots on LHS (matching exact machine addresses)
  have hLKSepLen : (lKeys.getD (lKeys.length - count) []).length = 24 :=
    allLen_getD_len hlkAll (by omega)
  have hLVSepLen : (lVals.getD (lKeys.length - count) []).length = 32 :=
    allLen_getD_len hlvAll (by omega)
  have hStaleKDropLen : (staleK.drop (24 * (count - 1))).length = 24 := by
    rw [List.length_drop, hStaleK]; change 24 * count - 24 * (count - 1) = 24; omega
  have hStaleVDropLen : (staleV.drop (32 * (count - 1))).length = 32 := by
    rw [List.length_drop, hStaleV]; change 32 * count - 32 * (count - 1) = 32; omega
  have hUmaddlSep : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (lKeys.length - count))) * 24#64 =
      BitVec.ofNat 64 (24 * (lKeys.length - count)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hShl5Sep : BitVec.ofNat 64 (lKeys.length - count) <<< (5 : Nat) =
      BitVec.ofNat 64 (32 * (lKeys.length - count)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
  have hShl5Idx : BitVec.ofNat 64 leftEdgeIdx <<< (5 : Nat) =
      BitVec.ofNat 64 (32 * leftEdgeIdx) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
  have hParKAddr : parentPtr + BitVec.ofNat 64 (0x168 + 24 * leftEdgeIdx) =
      parentPtr + BitVec.ofNat 64 leftEdgeIdx * 24#64 + 0x168#64 := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_mul]; omega
  have hParK16Addr : parentPtr + BitVec.ofNat 64 leftEdgeIdx * 24#64 + 0x168#64 + 16#64 =
      parentPtr + BitVec.ofNat 64 leftEdgeIdx * 24#64 + 0x178#64 := by
    rw [BitVec.add_assoc]; congr 1
  conv =>
    lhs
    rw [ptsTo_24_split_v128_u64 hLKSepLen,
        ptsTo_32_split_v128_v128 hLVSepLen,
        ptsTo_24_split_v128_u64 hsepK,
        ptsTo_32_split_v128_v128 hsepV,
        ptsTo_24_split_v128_u64 hStaleKDropLen,
        ptsTo_32_split_v128_v128 hStaleVDropLen,
        hParKAddr, hParK16Addr,
        ← hUmaddlSep, ← hShl5Sep, ← hShl5Idx, ← hMul24, ← hShl5C1]
  -- Step inline separator swap cleanly in bounded chunks
  prog_steps 30
  prog_steps 30
  prog_steps 30
  -- Reassemble completed non-edge postcondition + stack reclaim witness!
  have hLKSepJoin :
      (ptsToU128 (leftPtr + 0x168#64 + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (lKeys.length - count))) * 24#64)
        .full (AsmCore.word128OfBytesLE (lKeys.getD (lKeys.length - count) []) 0) ∗
       ptsToU64 (leftPtr + 0x168#64 + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (lKeys.length - count))) * 24#64 + 16#64)
        .full (AsmCore.word64OfBytesLE (lKeys.getD (lKeys.length - count) []) 16)) =
      ptsTo (leftPtr + 0x168#64 + BitVec.ofNat 64 (24 * (lKeys.length - count))) .full
        (lKeys.getD (lKeys.length - count) []) := by
    rw [hUmaddlSep, ptsTo_24_join_v128_u64, leBytes128_append_leBytes64_of_len24 hLKSepLen]
  have hLVSepJoin :
      (ptsToU128 (leftPtr + BitVec.ofNat 64 (lKeys.length - count) <<< (5 : Nat))
        .full (AsmCore.word128OfBytesLE (lVals.getD (lKeys.length - count) []) 0) ∗
       ptsToU128 (leftPtr + BitVec.ofNat 64 (lKeys.length - count) <<< (5 : Nat) + 16#64)
        .full (AsmCore.word128OfBytesLE (lVals.getD (lKeys.length - count) []) 16)) =
      ptsTo (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length - count))) .full
        (lVals.getD (lKeys.length - count) []) := by
    rw [hShl5Sep, ptsTo_32_join_v128_v128, leBytes128_append_leBytes128_of_len32 hLVSepLen]
  have hParKJoin :
      (ptsTo (parentPtr + BitVec.ofNat 64 leftEdgeIdx * 24#64 + 0x168#64) .full
        (AsmCore.leBytes128 (AsmCore.word128OfBytesLE (lKeys.getD (lKeys.length - count) []) 0)) ∗
       ptsTo (parentPtr + BitVec.ofNat 64 leftEdgeIdx * 24#64 + 0x178#64) .full
        (AsmCore.leBytes64 (AsmCore.word64OfBytesLE (lKeys.getD (lKeys.length - count) []) 16))) =
      ptsTo (parentPtr + BitVec.ofNat 64 (0x168 + 24 * leftEdgeIdx)) .full
        (lKeys.getD (lKeys.length - count) []) := by
    rw [← hParK16Addr, ← hParKAddr]
    change (ptsToU128 _ .full _ ∗ ptsToU64 _ .full _) = _
    rw [ptsTo_24_join_v128_u64, leBytes128_append_leBytes64_of_len24 hLKSepLen]
  have hParVJoin :
      (ptsTo (parentPtr + BitVec.ofNat 64 leftEdgeIdx <<< (5 : Nat)) .full
        (AsmCore.leBytes128 (AsmCore.word128OfBytesLE (lVals.getD (lKeys.length - count) []) 0)) ∗
       ptsTo (parentPtr + BitVec.ofNat 64 leftEdgeIdx <<< (5 : Nat) + 16#64) .full
        (AsmCore.leBytes128 (AsmCore.word128OfBytesLE (lVals.getD (lKeys.length - count) []) 16))) =
      ptsTo (parentPtr + BitVec.ofNat 64 (32 * leftEdgeIdx)) .full
        (lVals.getD (lKeys.length - count) []) := by
    rw [hShl5Idx]
    change (ptsToU128 _ .full _ ∗ ptsToU128 _ .full _) = _
    rw [ptsTo_32_join_v128_v128, leBytes128_append_leBytes128_of_len32 hLVSepLen]
  have hRKSepJoin :
      (ptsTo (rightPtr + 0x168#64 + (BitVec.ofNat 64 (count - 1) + BitVec.ofNat 64 (count - 1) <<< (1 : Nat)) <<< (3 : Nat)) .full
        (AsmCore.leBytes128 (AsmCore.word128OfBytesLE sepK 0)) ∗
       ptsTo (rightPtr + 0x168#64 + (BitVec.ofNat 64 (count - 1) + BitVec.ofNat 64 (count - 1) <<< (1 : Nat)) <<< (3 : Nat) + 16#64) .full
        (AsmCore.leBytes64 (AsmCore.word64OfBytesLE sepK 16))) =
      ptsTo (rightPtr + 0x168#64 + BitVec.ofNat 64 (24 * (count - 1))) .full sepK := by
    rw [hMul24]
    change (ptsToU128 _ .full _ ∗ ptsToU64 _ .full _) = _
    rw [ptsTo_24_join_v128_u64, leBytes128_append_leBytes64_of_len24 hsepK]
  have hRVSepJoin :
      (ptsTo (rightPtr + BitVec.ofNat 64 (count - 1) <<< (5 : Nat)) .full
        (AsmCore.leBytes128 (AsmCore.word128OfBytesLE sepV 0)) ∗
       ptsTo (rightPtr + BitVec.ofNat 64 (count - 1) <<< (5 : Nat) + 16#64) .full
        (AsmCore.leBytes128 (AsmCore.word128OfBytesLE sepV 16))) =
      ptsTo (rightPtr + BitVec.ofNat 64 (32 * (count - 1))) .full sepV := by
    rw [hShl5C1]
    change (ptsToU128 _ .full _ ∗ ptsToU128 _ .full _) = _
    rw [ptsTo_32_join_v128_v128, leBytes128_append_leBytes128_of_len32 hsepV]
  have hLLenEq :
      ptsTo (leftPtr + 0x272#64) .full
        (AsmCore.leBytes16 (BitVec.truncate 16 (BitVec.ofNat 64 (lKeys.length - count)))) =
      ptsToU16 (leftPtr + 0x272#64) .full (BitVec.ofNat 16 (lKeys.length - count)) := by
    have htr : BitVec.truncate 16 (BitVec.ofNat 64 (lKeys.length - count)) =
        BitVec.ofNat 16 (lKeys.length - count) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
    rw [htr]; rfl
  have hRLenEq :
      ptsTo (rightPtr + 0x272#64) .full
        (AsmCore.leBytes16 (BitVec.truncate 16 (BitVec.ofNat 64 count + BitVec.ofNat 64 rKeys.length))) =
      ptsToU16 (rightPtr + 0x272#64) .full (BitVec.ofNat 16 (rKeys.length + count)) := by
    have htr : BitVec.truncate 16 (BitVec.ofNat 64 count + BitVec.ofNat 64 rKeys.length) =
        BitVec.ofNat 16 (rKeys.length + count) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.toNat_add]; omega
    rw [htr]; rfl
  let F_body :=
    (⌜(ab 0).toNat + 192 ≤ 2 ^ 64⌝ ∗
     ptsToUninit (ab 0) 8 ∗
     ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes128 (AsmCore.word128OfBytesLE (lVals.getD (lKeys.length - count) []) 0)) ∗
     ptsTo (ab 0 + 32#64) .full (AsmCore.leBytes128 (AsmCore.word128OfBytesLE (lVals.getD (lKeys.length - count) []) 16)) ∗
     ptsTo (ab 0 + 48#64) .full (AsmCore.leBytes128 (AsmCore.word128OfBytesLE sepK 0)) ∗
     ptsTo (ab 0 + 64#64) .full (AsmCore.leBytes64 (AsmCore.word64OfBytesLE sepK 16)) ∗
     ptsTo (ab 0 + 72#64) .full (AsmCore.leBytes128 (AsmCore.word128OfBytesLE sepV 0)) ∗
     ptsTo (ab 0 + 88#64) .full (AsmCore.leBytes128 (AsmCore.word128OfBytesLE sepV 16)) ∗
     ptsToUninit (ab 0 + 104#64) 8 ∗
     ptsTo (ab 0 + 112#64) .full (AsmCore.leBytes128 (AsmCore.word128OfBytesLE sepK 0)) ∗
     ptsTo (ab 0 + 128#64) .full (AsmCore.leBytes64 (AsmCore.word64OfBytesLE sepK 16)) ∗
     ptsToUninit (ab 0 + 136#64) 8 ∗
     ptsTo (ab 0 + 144#64) .full (AsmCore.leBytes128 (AsmCore.word128OfBytesLE sepV 0)) ∗
     ptsTo (ab 0 + 160#64) .full (AsmCore.leBytes128 (AsmCore.word128OfBytesLE sepV 16)) ∗
     ptsToUninit (ab 0 + 176#64) 16) ∗
    (ptsTo (leftPtr + 0x168#64 + BitVec.ofNat 64 (24 * (lKeys.length - count))) .full
      (lKeys.getD (lKeys.length - count) []) ∗
     ptsTo (leftPtr + 0x168#64 + BitVec.ofNat 64 (24 * (lKeys.length - count + 1))) .full
      (lKeys.drop (lKeys.length - count + 1)).flatten ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length))
      (24 * (BTREE_CAPACITY - lKeys.length))) ∗
    (ptsTo (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length - count))) .full
      (lVals.getD (lKeys.length - count) []) ∗
     ptsTo (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length - count + 1))) .full
      (lVals.drop (lKeys.length - count + 1)).flatten ∗
     ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length))
      (32 * (BTREE_CAPACITY - lKeys.length))) ∗
    (BTreeBalancingCtxHdrAt x0 parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
     ptsTo (btreeLayout24x32.keyPtr parentPtr leftEdgeIdx) .full
      (lKeys.getD (lKeys.length - count) []) ∗
     ptsTo (btreeLayout24x32.valPtr parentPtr leftEdgeIdx) .full
      (lVals.getD (lKeys.length - count) []) ∗
     ptsTo (leftPtr + 0x168#64) .full (bslNewLeft lKeys count).flatten ∗
     ptsTo leftPtr .full (bslNewLeft lVals count).flatten ∗
     ptsToU16 (leftPtr + 0x272#64) .full (BitVec.ofNat 16 (lKeys.length - count)) ∗
     ptsToUninit (leftPtr + 0x274#64) 4 ∗
     BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr
      (bslNewRight lVals sepV rVals count) (bslNewRight lKeys sepK rKeys count)
      (rKeys.length + count))
  have hPackCommon :
      (F_body ∗ ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 rKeys.length))) ⊢
      |==> (midAllocaRes arm64V4Arch.logic btreeMap24x32BulkStealLeft_l2.allocas ab ∗
        BTreeBalancingCtxHdrAt x0 parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
        ptsTo (btreeLayout24x32.keyPtr parentPtr leftEdgeIdx) .full
          (lKeys.getD (lKeys.length - count) []) ∗
        ptsTo (btreeLayout24x32.valPtr parentPtr leftEdgeIdx) .full
          (lVals.getD (lKeys.length - count) []) ∗
        BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr
          (bslNewLeft lVals count) (bslNewLeft lKeys count) (lKeys.length - count) ∗
        BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr
          (bslNewRight lVals sepV rVals count) (bslNewRight lKeys sepK rKeys count)
          (rKeys.length + count)) := by
    dsimp only [F_body]
    have hAlloc := bsl_reclaim_alloca ab
      (AsmCore.leBytes64 (BitVec.ofNat 64 rKeys.length))
      (AsmCore.leBytes128 (AsmCore.word128OfBytesLE (lVals.getD (lKeys.length - count) []) 0))
      (AsmCore.leBytes128 (AsmCore.word128OfBytesLE (lVals.getD (lKeys.length - count) []) 16))
      (AsmCore.leBytes128 (AsmCore.word128OfBytesLE sepK 0))
      (AsmCore.leBytes64 (AsmCore.word64OfBytesLE sepK 16))
      (AsmCore.leBytes128 (AsmCore.word128OfBytesLE sepV 0))
      (AsmCore.leBytes128 (AsmCore.word128OfBytesLE sepV 16))
      (AsmCore.leBytes128 (AsmCore.word128OfBytesLE sepK 0))
      (AsmCore.leBytes64 (AsmCore.word64OfBytesLE sepK 16))
      (AsmCore.leBytes128 (AsmCore.word128OfBytesLE sepV 0))
      (AsmCore.leBytes128 (AsmCore.word128OfBytesLE sepV 16))
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp)
    have hLKRec : (ptsTo (leftPtr + 0x168#64 + BitVec.ofNat 64 (24 * (lKeys.length - count))) .full
        (lKeys.getD (lKeys.length - count) []) ∗
       ptsTo (leftPtr + 0x168#64 + BitVec.ofNat 64 (24 * (lKeys.length - count + 1))) .full
        (lKeys.drop (lKeys.length - count + 1)).flatten ∗
       ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length))
        (24 * (BTREE_CAPACITY - lKeys.length))) ⊢
      |==> ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length - count)))
        (24 * (BTREE_CAPACITY - (lKeys.length - count))) := by
      have ha1 : leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length) =
          leftPtr + 0x168#64 + BitVec.ofNat 64 (24 * lKeys.length) := by
        rw [BitVec.add_assoc]; exact congrArg (leftPtr + ·) (BitVec.eq_of_toNat_eq (by simp))
      have ha2 : leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length - count)) =
          leftPtr + 0x168#64 + BitVec.ofNat 64 (24 * (lKeys.length - count)) := by
        rw [BitVec.add_assoc]; exact congrArg (leftPtr + ·) (BitVec.eq_of_toNat_eq (by simp))
      rw [ha1, ha2]
      exact bsl_reclaim_left_tail (base := leftPtr + 0x168#64) hlkAll (Or.inl rfl) hc1 hcle hlcap'
    have hLVRec : (ptsTo (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length - count))) .full
        (lVals.getD (lKeys.length - count) []) ∗
       ptsTo (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length - count + 1))) .full
        (lVals.drop (lKeys.length - count + 1)).flatten ∗
       ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length))
        (32 * (BTREE_CAPACITY - lKeys.length))) ⊢
      |==> ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length - count)))
        (32 * (BTREE_CAPACITY - (lKeys.length - count))) := by
      simpa [hlvLen] using bsl_reclaim_left_tail (base := leftPtr) hlvAll (Or.inr rfl)
        hc1 (by omega) (by omega)
    refine Entails.trans (by sep_perm : _ ⊢
      (⌜(ab 0).toNat + 192 ≤ 2 ^ 64⌝ ∗
       ptsToUninit (ab 0) 8 ∗
       ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 rKeys.length)) ∗
       ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes128 (AsmCore.word128OfBytesLE (lVals.getD (lKeys.length - count) []) 0)) ∗
       ptsTo (ab 0 + 32#64) .full (AsmCore.leBytes128 (AsmCore.word128OfBytesLE (lVals.getD (lKeys.length - count) []) 16)) ∗
       ptsTo (ab 0 + 48#64) .full (AsmCore.leBytes128 (AsmCore.word128OfBytesLE sepK 0)) ∗
       ptsTo (ab 0 + 64#64) .full (AsmCore.leBytes64 (AsmCore.word64OfBytesLE sepK 16)) ∗
       ptsTo (ab 0 + 72#64) .full (AsmCore.leBytes128 (AsmCore.word128OfBytesLE sepV 0)) ∗
       ptsTo (ab 0 + 88#64) .full (AsmCore.leBytes128 (AsmCore.word128OfBytesLE sepV 16)) ∗
       ptsToUninit (ab 0 + 104#64) 8 ∗
       ptsTo (ab 0 + 112#64) .full (AsmCore.leBytes128 (AsmCore.word128OfBytesLE sepK 0)) ∗
       ptsTo (ab 0 + 128#64) .full (AsmCore.leBytes64 (AsmCore.word64OfBytesLE sepK 16)) ∗
       ptsToUninit (ab 0 + 136#64) 8 ∗
       ptsTo (ab 0 + 144#64) .full (AsmCore.leBytes128 (AsmCore.word128OfBytesLE sepV 0)) ∗
       ptsTo (ab 0 + 160#64) .full (AsmCore.leBytes128 (AsmCore.word128OfBytesLE sepV 16)) ∗
       ptsToUninit (ab 0 + 176#64) 16) ∗
      (ptsTo (leftPtr + 0x168#64 + BitVec.ofNat 64 (24 * (lKeys.length - count))) .full
        (lKeys.getD (lKeys.length - count) []) ∗
       ptsTo (leftPtr + 0x168#64 + BitVec.ofNat 64 (24 * (lKeys.length - count + 1))) .full
        (lKeys.drop (lKeys.length - count + 1)).flatten ∗
       ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length))
        (24 * (BTREE_CAPACITY - lKeys.length))) ∗
      (ptsTo (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length - count))) .full
        (lVals.getD (lKeys.length - count) []) ∗
       ptsTo (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length - count + 1))) .full
        (lVals.drop (lKeys.length - count + 1)).flatten ∗
       ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length))
        (32 * (BTREE_CAPACITY - lKeys.length))) ∗
      _) ?_
    refine Entails.trans (bupd_pair hAlloc (bupd_pair hLKRec (bupd_pair hLVRec (bupd_intro _)))) (bupd_mono ?_)
    have hLeftSlots :
        (ptsTo (leftPtr + 0x168#64) .full (bslNewLeft lKeys count).flatten ∗
         ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length - count)))
          (24 * (BTREE_CAPACITY - (lKeys.length - count))) ∗
         ptsTo leftPtr .full (bslNewLeft lVals count).flatten ∗
         ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length - count)))
          (32 * (BTREE_CAPACITY - (lKeys.length - count))) ∗
         ptsToU16 (leftPtr + 0x272#64) .full (BitVec.ofNat 16 (lKeys.length - count)) ∗
         ptsToUninit (leftPtr + 0x274#64) 4) ⊢
        BTreeRawNodeSlotsAt btreeLayout24x32 leftPtr
          (bslNewLeft lVals count) (bslNewLeft lKeys count) (lKeys.length - count) :=
      btreeRawNodeSlotsAt_intro hlNz hlAl hlNw (by change lKeys.length - count ≤ 11; omega)
        (bslNewLeft_length lKeys count) (allLen_bslNewLeft hlkAll count)
        (by rw [bslNewLeft_length, hlvLen]) (allLen_bslNewLeft hlvAll count)
    refine Entails.trans (by sep_perm : _ ⊢
      midAllocaRes arm64V4Arch.logic btreeMap24x32BulkStealLeft_l2.allocas ab ∗
      BTreeBalancingCtxHdrAt x0 parentPtr (childH + 1) leftEdgeIdx leftPtr childH rightPtr childH ∗
      ptsTo (btreeLayout24x32.keyPtr parentPtr leftEdgeIdx) .full
        (lKeys.getD (lKeys.length - count) []) ∗
      ptsTo (btreeLayout24x32.valPtr parentPtr leftEdgeIdx) .full
        (lVals.getD (lKeys.length - count) []) ∗
      (ptsTo (leftPtr + 0x168#64) .full (bslNewLeft lKeys count).flatten ∗
       ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * (lKeys.length - count)))
        (24 * (BTREE_CAPACITY - (lKeys.length - count))) ∗
       ptsTo leftPtr .full (bslNewLeft lVals count).flatten ∗
       ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length - count)))
        (32 * (BTREE_CAPACITY - (lKeys.length - count))) ∗
       ptsToU16 (leftPtr + 0x272#64) .full (BitVec.ofNat 16 (lKeys.length - count)) ∗
       ptsToUninit (leftPtr + 0x274#64) 4) ∗
      BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr
        (bslNewRight lVals sepV rVals count) (bslNewRight lKeys sepK rKeys count)
        (rKeys.length + count)) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_left _ hLeftSlots))))
  -- Assemble LHS into `F_body ∗ ptsTo (ab 0 + 8#64) .full (leBytes64 rLen) ∗ edgesPre`
  refine Entails.trans (Q := F_body ∗
      (ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 rKeys.length)) ∗ edgesPre)) (by
    dsimp only [F_body]
    unfold BTreeBalancingCtxHdrAt
    simp only [btreeLayout24x32_keyPtr, btreeLayout24x32_valPtr]
    have hRKMerge := bsl_merge_right_slots (base := rightPtr + 0x168#64)
      hlkAll hrkAll hsepK (Or.inl rfl) hc1 hcle hrcap'
    have hRVMerge : (ptsTo rightPtr .full (lVals.drop (lKeys.length - count + 1)).flatten ∗
        ptsTo (rightPtr + BitVec.ofNat 64 (32 * (count - 1))) .full sepV ∗
        ptsTo (rightPtr + BitVec.ofNat 64 (32 * count)) .full rVals.flatten) =
        ptsTo rightPtr .full (bslNewRight lVals sepV rVals count).flatten := by
      simpa [hlvLen] using bsl_merge_right_slots (base := rightPtr)
        hlvAll hrvAll hsepV (Or.inr rfl) hc1 (by omega) (by omega)
    have hRightSlots :
        (ptsTo (rightPtr + 0x168#64) .full (bslNewRight lKeys sepK rKeys count).flatten ∗
         ptsToUninit (rightPtr + BitVec.ofNat 64 (0x168 + 24 * (rKeys.length + count)))
          (24 * (BTREE_CAPACITY - (rKeys.length + count))) ∗
         ptsTo rightPtr .full (bslNewRight lVals sepV rVals count).flatten ∗
         ptsToUninit (rightPtr + BitVec.ofNat 64 (32 * (rKeys.length + count)))
          (32 * (BTREE_CAPACITY - (rKeys.length + count))) ∗
         ptsToU16 (rightPtr + 0x272#64) .full (BitVec.ofNat 16 (rKeys.length + count)) ∗
         ptsToUninit (rightPtr + 0x274#64) 4) ⊢
        BTreeRawNodeSlotsAt btreeLayout24x32 rightPtr
          (bslNewRight lVals sepV rVals count) (bslNewRight lKeys sepK rKeys count)
          (rKeys.length + count) :=
      btreeRawNodeSlotsAt_intro hrNz hrAl hrNw hrcap
        (bslNewRight_length lKeys sepK rKeys hc1 hcle)
        (allLen_bslNewRight hlkAll hsepK hrkAll count)
        (by rw [bslNewRight_length lVals sepV rVals hc1 (by omega), hrvLen])
        (allLen_bslNewRight hlvAll hsepV hrvAll count)
    have hLTakeK : (lKeys.take (lKeys.length - count)).flatten = (bslNewLeft lKeys count).flatten := rfl
    have hLTakeV : (lVals.take (lKeys.length - count)).flatten = (bslNewLeft lVals count).flatten := by
      simp [bslNewLeft, hlvLen]
    simp only [Val.encodeLE, show ∀ a b : Nat, Nat.mul a b = a * b from fun _ _ => rfl]
    rw [hUmaddl, hShl5Drop]
    refine Entails.trans (by sep_perm : _ ⊢
      (⌜(ab 0).toNat + 192 ≤ 2 ^ 64⌝ ∗
       ptsToUninit (ab 0) 8 ∗
       ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes128 (AsmCore.word128OfBytesLE (lVals.getD (lKeys.length - count) []) 0)) ∗
       ptsTo (ab 0 + 32#64) .full (AsmCore.leBytes128 (AsmCore.word128OfBytesLE (lVals.getD (lKeys.length - count) []) 16)) ∗
       ptsTo (ab 0 + 48#64) .full (AsmCore.leBytes128 (AsmCore.word128OfBytesLE sepK 0)) ∗
       ptsTo (ab 0 + 64#64) .full (AsmCore.leBytes64 (AsmCore.word64OfBytesLE sepK 16)) ∗
       ptsTo (ab 0 + 72#64) .full (AsmCore.leBytes128 (AsmCore.word128OfBytesLE sepV 0)) ∗
       ptsTo (ab 0 + 88#64) .full (AsmCore.leBytes128 (AsmCore.word128OfBytesLE sepV 16)) ∗
       ptsToUninit (ab 0 + 104#64) 8 ∗
       ptsTo (ab 0 + 112#64) .full (AsmCore.leBytes128 (AsmCore.word128OfBytesLE sepK 0)) ∗
       ptsTo (ab 0 + 128#64) .full (AsmCore.leBytes64 (AsmCore.word64OfBytesLE sepK 16)) ∗
       ptsToUninit (ab 0 + 136#64) 8 ∗
       ptsTo (ab 0 + 144#64) .full (AsmCore.leBytes128 (AsmCore.word128OfBytesLE sepV 0)) ∗
       ptsTo (ab 0 + 160#64) .full (AsmCore.leBytes128 (AsmCore.word128OfBytesLE sepV 16)) ∗
       ptsToUninit (ab 0 + 176#64) 16) ∗
      ((ptsToU128 (leftPtr + 0x168#64 + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (lKeys.length - count))) * 24#64)
          .full (AsmCore.word128OfBytesLE (lKeys.getD (lKeys.length - count) []) 0) ∗
        ptsToU64 (leftPtr + 0x168#64 + BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (lKeys.length - count))) * 24#64 + 16#64)
          .full (AsmCore.word64OfBytesLE (lKeys.getD (lKeys.length - count) []) 16)) ∗
       ptsTo (leftPtr + 0x168#64 + BitVec.ofNat 64 (24 * (lKeys.length - count + 1))) .full
        (lKeys.drop (lKeys.length - count + 1)).flatten ∗
       ptsToUninit (leftPtr + BitVec.ofNat 64 (0x168 + 24 * lKeys.length))
        (24 * (BTREE_CAPACITY - lKeys.length))) ∗
      ((ptsToU128 (leftPtr + BitVec.ofNat 64 (lKeys.length - count) <<< (5 : Nat))
          .full (AsmCore.word128OfBytesLE (lVals.getD (lKeys.length - count) []) 0) ∗
        ptsToU128 (leftPtr + BitVec.ofNat 64 (lKeys.length - count) <<< (5 : Nat) + 16#64)
          .full (AsmCore.word128OfBytesLE (lVals.getD (lKeys.length - count) []) 16)) ∗
       ptsTo (leftPtr + BitVec.ofNat 64 (32 * (lKeys.length - count + 1))) .full
        (lVals.drop (lKeys.length - count + 1)).flatten ∗
       ptsToUninit (leftPtr + BitVec.ofNat 64 (32 * lKeys.length))
        (32 * (BTREE_CAPACITY - lKeys.length))) ∗
      ((ptsToU64 x0 .full parentPtr ∗
        ptsToU64 (x0 + 8#64) .full (BitVec.ofNat 64 (childH + 1)) ∗
        ptsToU64 (x0 + 16#64) .full (BitVec.ofNat 64 leftEdgeIdx) ∗
        ptsToU64 (x0 + 24#64) .full leftPtr ∗
        ptsToU64 (x0 + 32#64) .full (BitVec.ofNat 64 childH) ∗
        ptsToU64 (x0 + 40#64) .full rightPtr ∗
        ptsToU64 (x0 + 48#64) .full (BitVec.ofNat 64 childH)) ∗
       (ptsTo (parentPtr + BitVec.ofNat 64 leftEdgeIdx * 24#64 + 0x168#64) .full
          (AsmCore.leBytes128 (AsmCore.word128OfBytesLE (lKeys.getD (lKeys.length - count) []) 0)) ∗
        ptsTo (parentPtr + BitVec.ofNat 64 leftEdgeIdx * 24#64 + 0x178#64) .full
          (AsmCore.leBytes64 (AsmCore.word64OfBytesLE (lKeys.getD (lKeys.length - count) []) 16))) ∗
       (ptsTo (parentPtr + BitVec.ofNat 64 leftEdgeIdx <<< (5 : Nat)) .full
          (AsmCore.leBytes128 (AsmCore.word128OfBytesLE (lVals.getD (lKeys.length - count) []) 0)) ∗
        ptsTo (parentPtr + BitVec.ofNat 64 leftEdgeIdx <<< (5 : Nat) + 16#64) .full
          (AsmCore.leBytes128 (AsmCore.word128OfBytesLE (lVals.getD (lKeys.length - count) []) 16))) ∗
       ptsTo (leftPtr + 0x168#64) .full (lKeys.take (lKeys.length - count)).flatten ∗
       ptsTo leftPtr .full (lVals.take (lKeys.length - count)).flatten ∗
       ptsTo (leftPtr + 0x272#64) .full
        (AsmCore.leBytes16 (BitVec.truncate 16 (BitVec.ofNat 64 (lKeys.length - count)))) ∗
       ptsToUninit (leftPtr + 0x274#64) 4 ∗
       ((ptsTo (rightPtr + 0x168#64) .full (lKeys.drop (lKeys.length - count + 1)).flatten ∗
         (ptsTo (rightPtr + 0x168#64 + (BitVec.ofNat 64 (count - 1) + BitVec.ofNat 64 (count - 1) <<< (1 : Nat)) <<< (3 : Nat)) .full
            (AsmCore.leBytes128 (AsmCore.word128OfBytesLE sepK 0)) ∗
          ptsTo (rightPtr + 0x168#64 + (BitVec.ofNat 64 (count - 1) + BitVec.ofNat 64 (count - 1) <<< (1 : Nat)) <<< (3 : Nat) + 16#64) .full
            (AsmCore.leBytes64 (AsmCore.word64OfBytesLE sepK 16))) ∗
         ptsTo (rightPtr + 0x168#64 + BitVec.ofNat 64 (24 * count)) .full rKeys.flatten) ∗
        ptsToUninit (rightPtr + BitVec.ofNat 64 (0x168 + 24 * (rKeys.length + count)))
          (24 * (BTREE_CAPACITY - (rKeys.length + count))) ∗
        (ptsTo rightPtr .full (lVals.drop (lKeys.length - count + 1)).flatten ∗
         (ptsTo (rightPtr + BitVec.ofNat 64 (count - 1) <<< (5 : Nat)) .full
            (AsmCore.leBytes128 (AsmCore.word128OfBytesLE sepV 0)) ∗
          ptsTo (rightPtr + BitVec.ofNat 64 (count - 1) <<< (5 : Nat) + 16#64) .full
            (AsmCore.leBytes128 (AsmCore.word128OfBytesLE sepV 16))) ∗
         ptsTo (rightPtr + BitVec.ofNat 64 (32 * count)) .full rVals.flatten) ∗
        ptsToUninit (rightPtr + BitVec.ofNat 64 (32 * (rKeys.length + count)))
          (32 * (BTREE_CAPACITY - (rKeys.length + count))) ∗
        ptsTo (rightPtr + 0x272#64) .full
          (AsmCore.leBytes16 (BitVec.truncate 16 (BitVec.ofNat 64 count + BitVec.ofNat 64 rKeys.length))) ∗
        ptsToUninit (rightPtr + 0x274#64) 4)) ∗
      (ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 rKeys.length)) ∗ edgesPre)) ?_
    rw [hLKSepJoin, hLVSepJoin, hParKJoin, hParVJoin, hRKSepJoin, hRVSepJoin,
        hLLenEq, hRLenEq, hLTakeK, hLTakeV, hRKMerge, hRVMerge]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo (rightPtr + 0x168#64) .full (bslNewRight lKeys sepK rKeys count).flatten ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (0x168 + 24 * (rKeys.length + count)))
        (24 * (BTREE_CAPACITY - (rKeys.length + count))) ∗
       ptsTo rightPtr .full (bslNewRight lVals sepV rVals count).flatten ∗
       ptsToUninit (rightPtr + BitVec.ofNat 64 (32 * (rKeys.length + count)))
        (32 * (BTREE_CAPACITY - (rKeys.length + count))) ∗
       ptsToU16 (rightPtr + 0x272#64) .full (BitVec.ofNat 16 (rKeys.length + count)) ∗
       ptsToUninit (rightPtr + 0x274#64) 4) ∗ _) ?_
    exact Entails.trans (sepConj_mono_left _ hRightSlots) (by sep_perm)) ?_
  -- Branch on childH = 0 vs childH ≠ 0
  by_cases hCh0 : childH = 0
  · subst hCh0
    have hEq0 : (BitVec.ofNat 64 0 == 0#64) = true := rfl
    refine entails_ite_true hEq0 ?_
    -- Block 8 -> Block 9 -> ret []
    prog_steps_block
    prog_steps
    have hEmp : edgesPre = emp := by rw [← hEdgesPre]; rfl
    rw [hEmp, sepConj_emp]
    refine Entails.trans hPackCommon (bupd_mono ?_)
    dsimp only [matchGprList, bslRawPost]
    simp only [↓reduceIte, sepConj_emp]
    exact Entails.rfl
  · have hEq0 : (BitVec.ofNat 64 childH == 0#64) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
    refine entails_ite_false hEq0 ?_
    have hEdgesVal : edgesPre =
        (⌜lEdges.length = lKeys.length + 1 ∧ rEdges.length = rKeys.length + 1⌝ ∗
         BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr lEdges ∗
         BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr rEdges ∗
         BTreeParentHdrsAt btreeLayout24x32 leftPtr (lKeys.length - count + 1)
           (lEdges.drop (lKeys.length - count + 1)) ∗
         BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 rEdges) := by
      rw [← hEdgesPre]; simp only [hCh0, ↓reduceIte]
    conv => lhs; rw [hEdgesVal]
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜lEdges.length = lKeys.length + 1 ∧ rEdges.length = rKeys.length + 1⌝ ∗
      (F_body ∗
        (ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 rKeys.length)) ∗
         BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr lEdges ∗
         BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr rEdges ∗
         BTreeParentHdrsAt btreeLayout24x32 leftPtr (lKeys.length - count + 1)
           (lEdges.drop (lKeys.length - count + 1)) ∗
         BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 rEdges))) ?_
    refine pure_sepConj_elim_left fun ⟨hleLen, hreLen⟩ => ?_
    have hEdges := bsl_edges_wp (onExit := onExit) entryAddr memmoveAddr memcpyAddr ab
      childH lKeys.length rKeys.length count leftPtr rightPtr lEdges rEdges
      hCh0 hch hc1 hcle hlcap' hrcap' hleLen hreLen
    refine Entails.trans (sepConj_mono_right F_body hEdges) ?_
    refine Entails.trans (wpBlockTerm_frame F_body) ?_
    have hFinish : ∀ rets : List Val,
        (F_body ∗ |==> (⌜rets = []⌝ ∗
          ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 rKeys.length)) ∗
          BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr (bslNewLeftEdges lEdges count) ∗
          BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr (bslNewRightEdges lEdges rEdges count) ∗
          BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 (bslNewRightEdges lEdges rEdges count))) ⊢
        |==> (midAllocaRes arm64V4Arch.logic btreeMap24x32BulkStealLeft_l2.allocas ab ∗
          matchGprList 0 rets
            (bslRawPost x0 parentPtr leftEdgeIdx childH leftPtr rightPtr sepK sepV
              lVals lKeys rVals rKeys lEdges rEdges count [x0, BitVec.ofNat 64 count])) := by
      intro rets
      refine Entails.trans (AtomSep.bupd_frame_l F_body _)
        (Entails.trans (bupd_mono ?_) (Entails.of_eq (AtomSep.bupd_trans _)))
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜rets = []⌝ ∗
        ((F_body ∗ ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 (BitVec.ofNat 64 rKeys.length))) ∗
         (BTreeRawEdgesSlotsAt btreeLayout24x32 leftPtr (bslNewLeftEdges lEdges count) ∗
          BTreeRawEdgesSlotsAt btreeLayout24x32 rightPtr (bslNewRightEdges lEdges rEdges count) ∗
          BTreeParentHdrsAt btreeLayout24x32 rightPtr 0 (bslNewRightEdges lEdges rEdges count)))) ?_
      refine pure_sepConj_elim_left fun hRets => ?_
      subst hRets
      dsimp only [matchGprList, bslRawPost]
      simp only [hCh0, ↓reduceIte]
      refine Entails.trans (bupd_pair hPackCommon (bupd_intro _)) (bupd_mono ?_)
      sep_perm
    exact wpBlockTerm_mono_sep hFinish hFinish

private theorem bsl_raw_atom_ok_core
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (targets : BTreeMemTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32BulkStealLeftAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded btreeMap24x32BulkStealLeftCanonAtom
      (pullPlacementBTree pl btreeMap24x32BulkStealLeftCanonAtom atom targets.symMap))
    (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sepK sepV : List (BitVec 8))
    (lVals lKeys rVals rKeys : List (List (BitVec 8)))
    (lEdges rEdges : List (BitVec 64)) (count : Nat) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeMap24x32BulkStealLeftRawSpec ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr
        sepK sepV lVals lKeys rVals rKeys lEdges rEdges count) := by
  have hLinked := bsl_linked memOps targets atom hmatch hcode hven hmem_ctx hmemmove_tgt hmemcpy_tgt
  have hOk := abiCallOk_of_wpProgCall_noTpidr (sym := 2) (ccId := 0)
    (cc := btreeMap24x32BulkStealLeft_cc) (sig := .c 2 0 288) (tp := 0#64)
    (spec := bslRawV4Spec ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sepK sepV
      lVals lKeys rVals rKeys lEdges rEdges count)
    hLinked rfl rfl
    (bsl_raw_wp (pl.atomAddr atom.id) (pl.symAddr memOps.memmoveSym) (pl.symAddr memOps.memcpySym)
      ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sepK sepV
      lVals lKeys rVals rKeys lEdges rEdges count)
  refine AbiCallOk.conseq (Nat.le_refl 288) (fun rb => ?_) (fun rb rb' => ?_) hOk
  · exact Entails.rfl
  · exact Entails.rfl

public section

/-- Raw-slot `AbiCallOk` for `BalancingContext<K, V>::bulk_steal_left` (`24x32`). -/
public theorem btreeMap24x32_bulk_steal_left_raw_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (targets : BTreeMemTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32BulkStealLeftAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sepK sepV : List (BitVec 8))
    (lVals lKeys rVals rKeys : List (List (BitVec 8)))
    (lEdges rEdges : List (BitVec 64)) (count : Nat) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeMap24x32BulkStealLeftRawSpec ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr
        sepK sepV lVals lKeys rVals rKeys lEdges rEdges count) :=
  bsl_raw_atom_ok_core memOps targets atom hmatch hcode
    (Entails.trans hven (atomVeneersLoaded_of_isBTreeMap24x32BulkStealLeftAtom hmatch))
    hmem_ctx hmemmove_tgt hmemcpy_tgt
    ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sepK sepV
    lVals lKeys rVals rKeys lEdges rEdges count

/-- Raw-slot `AbiCallOk` for `BalancingContext<K, V>::bulk_steal_left` (`24x32`) without veneers. -/
public theorem btreeMap24x32_bulk_steal_left_raw_atom_ok_no_veneers
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (targets : BTreeMemTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32BulkStealLeftAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sepK sepV : List (BitVec 8))
    (lVals lKeys rVals rKeys : List (List (BitVec 8)))
    (lEdges rEdges : List (BitVec 64)) (count : Nat) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeMap24x32BulkStealLeftRawSpec ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr
        sepK sepV lVals lKeys rVals rKeys lEdges rEdges count) :=
  bsl_raw_atom_ok_core memOps targets atom hmatch hcode
    (atomVeneersLoaded_of_isBTreeMap24x32BulkStealLeft_no_veneers ctx hven)
    hmem_ctx hmemmove_tgt hmemcpy_tgt
    ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sepK sepV
    lVals lKeys rVals rKeys lEdges rEdges count

/-- Raw-slot V2 `FnSpecAt` for `BalancingContext<K, V>::bulk_steal_left` (`24x32`). -/
public theorem btreeMap24x32_bulk_steal_left_raw_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (targets : BTreeMemTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32BulkStealLeftAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sepK sepV : List (BitVec 8))
    (lVals lKeys rVals rKeys : List (List (BitVec 8)))
    (lEdges rEdges : List (BitVec 64)) (count : Nat) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (btreeMap24x32BulkStealLeftRawCallSpec ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr
        sepK sepV lVals lKeys rVals rKeys lEdges rEdges count) :=
  fnSpecAt_of_abiCallOk_ofAbiSpec (.c 2 0 288)
    (btreeMap24x32_bulk_steal_left_raw_atom_ok memOps targets atom hmatch hcode hven hmem_ctx
      hmemmove_tgt hmemcpy_tgt ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sepK sepV
      lVals lKeys rVals rKeys lEdges rEdges count)

/-- High-level KV-node `AbiCallOk` for `BalancingContext<K, V>::bulk_steal_left` (`24x32`). -/
public theorem btreeMap24x32_bulk_steal_left_atom_ok
    {K V : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (targets : BTreeMemTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32BulkStealLeftAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (block : BitVec 64 → Nat → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sep : K × V)
    (left right : BTreeNode K V) (count : Nat) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeMap24x32BulkStealLeftSpec block keyHeap valHeap
        ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sep left right count) :=
  btreeMap24x32BulkStealLeft_kv_of_raw block keyHeap valHeap
    ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sep left right count
    fun sepK sepV lVals lKeys rVals rKeys lEdges rEdges =>
      btreeMap24x32_bulk_steal_left_raw_atom_ok memOps targets atom hmatch hcode hven hmem_ctx
        hmemmove_tgt hmemcpy_tgt ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr
        sepK sepV lVals lKeys rVals rKeys lEdges rEdges count

/-- High-level KV-node `AbiCallOk` for `BalancingContext<K, V>::bulk_steal_left` (`24x32`) without veneers. -/
public theorem btreeMap24x32_bulk_steal_left_atom_ok_no_veneers
    {K V : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (targets : BTreeMemTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32BulkStealLeftAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (block : BitVec 64 → Nat → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sep : K × V)
    (left right : BTreeNode K V) (count : Nat) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (btreeMap24x32BulkStealLeftSpec block keyHeap valHeap
        ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sep left right count) :=
  btreeMap24x32BulkStealLeft_kv_of_raw block keyHeap valHeap
    ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sep left right count
    fun sepK sepV lVals lKeys rVals rKeys lEdges rEdges =>
      btreeMap24x32_bulk_steal_left_raw_atom_ok_no_veneers memOps targets atom hmatch hcode hven
        hmem_ctx hmemmove_tgt hmemcpy_tgt ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr
        sepK sepV lVals lKeys rVals rKeys lEdges rEdges count

/-- High-level KV-node V2 `FnSpecAt` for `BalancingContext<K, V>::bulk_steal_left` (`24x32`). -/
public theorem btreeMap24x32_bulk_steal_left_fnSpecAt
    {K V : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx]
    (memOps : BTreeMemOps onExit pl) (targets : BTreeMemTargets) (atom : CodeAtom)
    (hmatch : isBTreeMap24x32BulkStealLeftAtom atom targets = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hmem_ctx : ctx ⊢ memOps.Ctx)
    (hmemmove_tgt : pl.resolveTarget targets.memmove 0 = pl.symAddr memOps.memmoveSym)
    (hmemcpy_tgt : pl.resolveTarget targets.memcpy 0 = pl.symAddr memOps.memcpySym)
    (block : BitVec 64 → Nat → SepProp)
    (keyHeap : List (BitVec 8) → K → SepProp)
    (valHeap : List (BitVec 8) → V → SepProp)
    (ctxPtr parentPtr : BitVec 64) (leftEdgeIdx childH : Nat)
    (leftPtr rightPtr : BitVec 64) (sep : K × V)
    (left right : BTreeNode K V) (count : Nat) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (btreeMap24x32BulkStealLeftCallSpec block keyHeap valHeap
        ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sep left right count) :=
  fnSpecAt_of_abiCallOk_ofAbiSpec (.c 2 0 288)
    (btreeMap24x32_bulk_steal_left_atom_ok memOps targets atom hmatch hcode hven hmem_ctx
      hmemmove_tgt hmemcpy_tgt block keyHeap valHeap
      ctxPtr parentPtr leftEdgeIdx childH leftPtr rightPtr sep left right count)

end

end VerifiedLibraries.RustStd.BTreeMap
