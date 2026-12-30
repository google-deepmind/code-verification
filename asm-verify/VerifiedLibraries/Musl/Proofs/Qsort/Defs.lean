/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.V4.Arm64AtomBridge
public import VerifiedLibraries.Musl.Proofs.Pure.Qsort
public import VerifiedLibraries.Musl.Proofs.Qsort.Atoms
public import VerifiedLibraries.Musl.Proofs.Qsort.CcTable
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Core.BV.Solve

/-!
# Specifications & Shared V5 Helpers for Zig 0.17.1 / Musl `qsort` (`VerifiedLibraries.Musl.Proofs.Qsort.Defs`)

Public ABI contracts, higher-order comparator specifications, placement predicates, and shared
ProofLib V5 `V4CallSpec` / frame / byte-swap SL helpers for the 4-atom Zig 0.17.1 `qsort`
(`std.sort.pdq`) bundle:
- `qsortCmpSpec` & `qsortCmp2SlotSpec` / `QsortCmpCtx` / `QsortCmpCtx.ofTwoSlot`
- `qsortWrapSpec`, `breakPatternsSpec`, `partialInsertionSortSpec`, `qsortSpec`
- `QsortCanonPlacement`, `QsortPlacementOf`, `QsortBundlePlacement`
- `QsortCtxStructOwn`, `QsortFrameSlot` helpers, and `V4CallSpec` adapters for V5 `MidProg`
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4
open VerifiedLibraries.Musl.Pure

/-! ## 1. Higher-Order Comparator & Subroutine ABI Specifications -/

public section

/-- Higher-order whole-array comparator ABI specification for `cmp(esPtr + s*i, esPtr + s*j)`
    over arbitrary element size `E.elemSize`, arbitrary fraction `dqEs`, caller-owned `cmpRes`,
    and caller-chosen `cmpStack`. Only the sign bit (`slt 0#32`) of the returned `int` is observed. -/
@[expose] def qsortCmpSpec {α : Type} (E : QsortElem α)
    (esPtr : BitVec 64) (dqEs : Dfrac) (cmpRes : SepProp)
    (cur : List α) (i j cmpStack : Nat) : AbiSpec where
  stackNeed := cmpStack
  pre := fun rb =>
    ⌜rb.x0 = esPtr + BitVec.ofNat 64 (E.elemSize * i) ∧
      rb.x1 = esPtr + BitVec.ofNat 64 (E.elemSize * j) ∧
      i < cur.length ∧ j < cur.length ∧
      esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64⌝ ∗
    ptsTo esPtr dqEs (E.rowsBytes cur) ∗ cmpRes
  post := fun _ rb' =>
    ⌜∀ (hi : i < cur.length) (hj : j < cur.length),
      (rb'.x0.truncate 32).slt 0#32 = E.lt cur[i] cur[j]⌝ ∗
    ptsTo esPtr dqEs (E.rowsBytes cur) ∗ cmpRes

#derive_abi_frames qsortCmpSpec

/-- Two-slot focused comparator ABI specification for callers whose comparator only accesses the
    two compared elements (`p1`, `p2`) plus an invariant `cmpRes` (supports both distinct `p1 ≠ p2`
    and self-comparison `p1 = p2`). -/
@[expose] def qsortCmp2SlotSpec {α : Type} (E : QsortElem α)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (cmpRes : SepProp)
    (a b : α) (cmpStack : Nat) : AbiSpec where
  stackNeed := cmpStack
  pre := fun rb =>
    ⌜rb.x0 = p1 ∧ rb.x1 = p2⌝ ∗
    (if p1 = p2 then ⌜a = b⌝ ∗ ptsTo p1 dq1 (E.toBytes a)
     else ptsTo p1 dq1 (E.toBytes a) ∗ ptsTo p2 dq2 (E.toBytes b)) ∗ cmpRes
  post := fun _ rb' =>
    ⌜(rb'.x0.truncate 32).slt 0#32 = E.lt a b⌝ ∗
    (if p1 = p2 then ⌜a = b⌝ ∗ ptsTo p1 dq1 (E.toBytes a)
     else ptsTo p1 dq1 (E.toBytes a) ∗ ptsTo p2 dq2 (E.toBytes b)) ∗ cmpRes

#derive_abi_frames qsortCmp2SlotSpec

/-- Bundled comparator soundness context for `qsort` over any permutation of `rows`. -/
structure QsortCmpCtx {α : Type} (E : QsortElem α)
    (onExit : ProcessOutcome → Prop) (ctx : SepProp)
    (esPtr : BitVec 64) (rows : List α) where
  cmpAddr : BitVec 64
  cmpStack : Nat
  cmpRes : SepProp
  cmp_ok : ∀ (dqEs : Dfrac) (cur : List α) (i j : Nat),
    cur.Perm rows →
    AbiCallOk onExit cmpAddr ctx (qsortCmpSpec E esPtr dqEs cmpRes cur i j cmpStack) .sysv

/-- ABI specification for `qsort_wrap(ptr_a, ptr_b, cmpAddr)` (4 insns, tail-calls `br x2`). -/
@[expose] def qsortWrapSpec {α : Type} (E : QsortElem α)
    (esPtr cmpAddr : BitVec 64) (dqEs : Dfrac) (cmpRes : SepProp)
    (cur : List α) (i j cmpStack : Nat) : AbiSpec where
  stackNeed := max 16 cmpStack
  pre := fun rb =>
    ⌜rb.x0 = esPtr + BitVec.ofNat 64 (E.elemSize * i) ∧
      rb.x1 = esPtr + BitVec.ofNat 64 (E.elemSize * j) ∧
      rb.x2 = cmpAddr ∧
      i < cur.length ∧ j < cur.length ∧
      esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64⌝ ∗
    ptsTo esPtr dqEs (E.rowsBytes cur) ∗ cmpRes
  post := fun _ rb' =>
    ⌜∀ (hi : i < cur.length) (hj : j < cur.length),
      (rb'.x0.truncate 32).slt 0#32 = E.lt cur[i] cur[j]⌝ ∗
    ptsTo esPtr dqEs (E.rowsBytes cur) ∗ cmpRes

#derive_abi_frames qsortWrapSpec

/-- Ownership of the 32-byte `ctx` struct passed in `x2` to `breakPatterns` and
    `partialInsertionSort`: `{ base, elemSize, qsortWrap, cmpAddr }`. -/
@[expose] def QsortCtxStructOwn (ctxPtr esPtr wrapAddr cmpAddr : BitVec 64)
    (elemSize : Nat) (dq : Dfrac := .full) : SepProp :=
  ptsToU64 ctxPtr dq esPtr ∗
  ptsToU64 (ctxPtr + 8#64) dq (BitVec.ofNat 64 elemSize) ∗
  ptsToU64 (ctxPtr + 16#64) dq wrapAddr ∗
  ptsToU64 (ctxPtr + 24#64) dq cmpAddr

theorem QsortCtxStructOwn_nonvacuous (ctxPtr esPtr wrapAddr cmpAddr : BitVec 64)
    (elemSize : Nat) (dq : Dfrac) :
    (ptsToU64 ctxPtr dq esPtr ∗
     ptsToU64 (ctxPtr + 8#64) dq (BitVec.ofNat 64 elemSize) ∗
     ptsToU64 (ctxPtr + 16#64) dq wrapAddr ∗
     ptsToU64 (ctxPtr + 24#64) dq cmpAddr) ⊢
      QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr elemSize dq :=
  Entails.refl _

/-- ABI specification for `pdq.breakPatterns(a, b, ctxPtr)` (49 insns, `stackNeed := 16`). -/
@[expose] def breakPatternsSpec {α : Type} (E : QsortElem α)
    (esPtr ctxPtr wrapAddr cmpAddr : BitVec 64) (dqCtx : Dfrac)
    (cur : List α) (a b : Nat) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = BitVec.ofNat 64 a ∧ rb.x1 = BitVec.ofNat 64 b ∧ rb.x2 = ctxPtr ∧
      a ≤ b ∧ b ≤ cur.length ∧ cur.length < 2 ^ 64 ∧
      esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64⌝ ∗
    ptsTo esPtr .full (E.rowsBytes cur) ∗
    QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx
  post := fun _ _ =>
    ∃ₛ cur' : List α,
      ⌜SlicePerm cur cur' a b⌝ ∗
      ptsTo esPtr .full (E.rowsBytes cur') ∗
      QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx

#derive_abi_frames breakPatternsSpec

/-- ABI specification for `pdq.partialInsertionSort(a, b, ctxPtr)` (165 insns,
    `stackNeed := 128 + max 16 cmpStack`). Returns `w0 = 1` only when `[a, b)` is sorted. -/
@[expose] def partialInsertionSortSpec {α : Type} (E : QsortElem α)
    (esPtr ctxPtr wrapAddr cmpAddr : BitVec 64) (dqCtx : Dfrac) (cmpRes : SepProp)
    (cur : List α) (a b cmpStack : Nat) : AbiSpec where
  stackNeed := 128 + max 16 cmpStack
  pre := fun rb =>
    ⌜rb.x0 = BitVec.ofNat 64 a ∧ rb.x1 = BitVec.ofNat 64 b ∧ rb.x2 = ctxPtr ∧
      a ≤ b ∧ b ≤ cur.length ∧ cur.length < 2 ^ 64 ∧
      esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64⌝ ∗
    ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
    QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx
  post := fun _ rb' =>
    ∃ₛ cur' : List α,
      ⌜SlicePerm cur cur' a b ∧
        ((rb'.x0.truncate 32 = 1#32 ∧ SortedRange E cur' a b) ∨
          rb'.x0.truncate 32 = 0#32)⌝ ∗
      ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
      QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx

#derive_abi_frames partialInsertionSortSpec

/-- Top-level ABI specification for stock Zig 0.17.1 / musl
    `qsort(base, nmemb, size, compar)` (`stackNeed := 2944 + max 16 cmpStack`).
    Works for arbitrary element type `QsortElem α`, any strict weak order (duplicates allowed),
    `rows.length < 2 ^ 31`, and arbitrary caller-chosen `cmpStack`. -/
@[expose] def qsortSpec {α : Type} (E : QsortElem α)
    (esPtr cmpAddr : BitVec 64) (cmpRes : SepProp)
    (cmpStack : Nat) (rows : List α) : AbiSpec where
  stackNeed := 2944 + max 16 cmpStack
  pre := fun rb =>
    ⌜rb.x0 = esPtr ∧
      rb.x1 = BitVec.ofNat 64 rows.length ∧
      rb.x2 = BitVec.ofNat 64 E.elemSize ∧
      rb.x3 = cmpAddr ∧
      rows.length < 2 ^ 31 ∧
      esPtr.toNat + E.elemSize * rows.length ≤ 2 ^ 64⌝ ∗
    ptsTo esPtr .full (E.rowsBytes rows) ∗ cmpRes
  post := fun _ _ =>
    ∃ₛ sorted : List α,
      ⌜sorted.Perm rows ∧ sorted.Pairwise (fun a b => E.le a b)⌝ ∗
      ptsTo esPtr .full (E.rowsBytes sorted) ∗ cmpRes

#derive_abi_frames qsortSpec

/-! ## 2. Placement Predicates -/

/-- No-veneer placement condition for the canonical 4-atom `qsort` template bundle. -/
structure QsortCanonPlacement (pl : LinkPlacement) : Prop where
  ven_break : pl.veneerAt qsortCanonId 0x598 = none
  ven_pis : pl.veneerAt qsortCanonId 0xc94 = none

/-- Placement conditions for `qsortAtomOf ids` and its 3 internal helpers. -/
structure QsortPlacementOf (ids : QsortIds) (pl : LinkPlacement) : Prop where
  sym_qsort : pl.symAddr "qsort" = pl.atomAddr ids.qsort
  ven_break : pl.veneerAt ids.qsort 0x598 = none
  ven_pis : pl.veneerAt ids.qsort 0xc94 = none

/-- Placement conditions for a caller-provided `QsortAtomBundle`. -/
structure QsortBundlePlacement (b : QsortAtomBundle) (pl : LinkPlacement) : Prop where
  sym_qsort : pl.symAddr "qsort" = pl.atomAddr b.qsort.id
  ven_break : pl.veneerAt b.qsort.id 0x598 = none
  ven_pis : pl.veneerAt b.qsort.id 0xc94 = none

/-! ## 3. Constructing `QsortCmpCtx` From a 2-Slot Focused Comparator -/

private theorem rowsBytes_split_one {α : Type} (E : QsortElem α)
    (esPtr : BitVec 64) (dq : Dfrac) (cur : List α) {i : Nat} (hi : i < cur.length)
    (hlen64 : E.elemSize * cur.length ≤ 2 ^ 64) :
    ptsTo esPtr dq (E.rowsBytes cur) ⊢
      ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * i)) dq (E.toBytes cur[i]) ∗
      (ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * i)) dq (E.toBytes cur[i]) -∗
        ptsTo esPtr dq (E.rowsBytes cur)) := by
  have hTake : cur = cur.take i ++ cur[i] :: cur.drop (i + 1) := by
    have h1 := List.take_append_drop i cur
    have h2 : cur.drop i = cur[i] :: cur.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [← h2]; exact h1.symm
  have hBytes : E.rowsBytes cur =
      E.rowsBytes (cur.take i) ++ (E.toBytes cur[i] ++ E.rowsBytes (cur.drop (i + 1))) := by
    conv => lhs; rw [hTake]
    rw [E.rowsBytes_append, E.rowsBytes_cons]
  have hLenTake : (E.rowsBytes (cur.take i)).length = E.elemSize * i := by
    rw [E.rowsBytes_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  have hTotLen : (E.rowsBytes (cur.take i)).length +
      ((E.toBytes cur[i]).length + (E.rowsBytes (cur.drop (i + 1))).length) ≤ 2 ^ 64 := by
    have hEq := congrArg List.length hBytes
    rw [E.rowsBytes_length, List.length_append, List.length_append] at hEq
    omega
  have hSubLen : (E.toBytes cur[i]).length + (E.rowsBytes (cur.drop (i + 1))).length ≤ 2 ^ 64 := by omega
  have hSplit1 : ptsTo esPtr dq (E.rowsBytes cur) =
      (ptsTo esPtr dq (E.rowsBytes (cur.take i)) ∗
       ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * i)) dq (E.toBytes cur[i]) ∗
       ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * i) + BitVec.ofNat 64 (E.toBytes cur[i]).length)
         dq (E.rowsBytes (cur.drop (i + 1)))) := by
    rw [hBytes, ptsTo_append (by rw [List.length_append]; exact hTotLen), hLenTake, ptsTo_append hSubLen]
  rw [hSplit1]
  have hJoin : (ptsTo esPtr dq (E.rowsBytes (cur.take i)) ∗
      ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * i) + BitVec.ofNat 64 (E.toBytes cur[i]).length)
        dq (E.rowsBytes (cur.drop (i + 1)))) ⊢
      (ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * i)) dq (E.toBytes cur[i]) -∗
        (ptsTo esPtr dq (E.rowsBytes (cur.take i)) ∗
         ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * i)) dq (E.toBytes cur[i]) ∗
         ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * i) + BitVec.ofNat 64 (E.toBytes cur[i]).length)
           dq (E.rowsBytes (cur.drop (i + 1))))) := by
    refine sepImp_intro ?_; sep_perm
  exact Entails.trans
    (Q := ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * i)) dq (E.toBytes cur[i]) ∗
      (ptsTo esPtr dq (E.rowsBytes (cur.take i)) ∗
       ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * i) + BitVec.ofNat 64 (E.toBytes cur[i]).length)
         dq (E.rowsBytes (cur.drop (i + 1)))))
    (by sep_perm) (sepConj_mono_right _ hJoin)

private theorem rowsBytes_split_two_lt {α : Type} (E : QsortElem α)
    (esPtr : BitVec 64) (dq : Dfrac) (cur : List α) {i j : Nat}
    (hij : i < j) (hj : j < cur.length)
    (hlen64 : E.elemSize * cur.length ≤ 2 ^ 64) :
    ptsTo esPtr dq (E.rowsBytes cur) ⊢
      ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * i)) dq (E.toBytes (cur[i]'(Nat.lt_trans hij hj))) ∗
      ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * j)) dq (E.toBytes cur[j]) ∗
      (ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * i)) dq (E.toBytes (cur[i]'(Nat.lt_trans hij hj))) ∗
       ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * j)) dq (E.toBytes cur[j]) -∗
        ptsTo esPtr dq (E.rowsBytes cur)) := by
  have hi : i < cur.length := Nat.lt_trans hij hj
  let p0 := cur.take i
  let mid := (cur.drop (i + 1)).take (j - (i + 1))
  let p2 := cur.drop (j + 1)
  have hCur : cur = p0 ++ cur[i] :: (mid ++ cur[j] :: p2) := by
    have h1 := (List.take_append_drop i cur).symm
    have h2 : cur.drop i = cur[i] :: cur.drop (i + 1) := List.drop_eq_getElem_cons hi
    have h3 : cur.drop (i + 1) = mid ++ (cur.drop (i + 1)).drop (j - (i + 1)) :=
      (List.take_append_drop (j - (i + 1)) (cur.drop (i + 1))).symm
    have h4 : (cur.drop (i + 1)).drop (j - (i + 1)) = cur.drop j := by
      rw [List.drop_drop]; congr 1; omega
    have h5 : cur.drop j = cur[j] :: p2 := List.drop_eq_getElem_cons hj
    calc cur = p0 ++ cur.drop i := h1
      _ = p0 ++ cur[i] :: cur.drop (i + 1) := by rw [h2]
      _ = p0 ++ cur[i] :: (mid ++ cur[j] :: p2) := by
          congr 2
          calc cur.drop (i + 1) = mid ++ (cur.drop (i + 1)).drop (j - (i + 1)) := h3
            _ = mid ++ cur.drop j := by rw [h4]
            _ = mid ++ cur[j] :: p2 := by rw [h5]
  have hBytes : E.rowsBytes cur =
      E.rowsBytes p0 ++ (E.toBytes cur[i] ++ (E.rowsBytes mid ++ (E.toBytes cur[j] ++ E.rowsBytes p2))) := by
    conv => lhs; rw [hCur]
    simp only [E.rowsBytes_append, E.rowsBytes_cons]
  have hLen0 : (E.rowsBytes p0).length = E.elemSize * i := by
    rw [E.rowsBytes_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  have hLenMid : (E.rowsBytes mid).length = E.elemSize * (j - (i + 1)) := by
    rw [E.rowsBytes_length, List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  have hTotLen : (E.rowsBytes p0).length + ((E.toBytes cur[i]).length +
      ((E.rowsBytes mid).length + ((E.toBytes cur[j]).length + (E.rowsBytes p2).length))) ≤ 2 ^ 64 := by
    have hEq := congrArg List.length hBytes
    rw [E.rowsBytes_length] at hEq
    simp only [List.length_append] at hEq
    omega
  have hAddrJ : esPtr + BitVec.ofNat 64 (E.elemSize * i) + BitVec.ofNat 64 (E.toBytes cur[i]).length +
      BitVec.ofNat 64 (E.elemSize * (j - (i + 1))) = esPtr + BitVec.ofNat 64 (E.elemSize * j) := by
    rw [E.toBytes_len, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 2
    have hEq : E.elemSize * i + E.elemSize + E.elemSize * (j - (i + 1)) = E.elemSize * j := by
      calc E.elemSize * i + E.elemSize + E.elemSize * (j - (i + 1))
          = E.elemSize * (i + 1) + E.elemSize * (j - (i + 1)) := by rw [Nat.mul_add, Nat.mul_one]
        _ = E.elemSize * ((i + 1) + (j - (i + 1))) := by rw [← Nat.mul_add]
        _ = E.elemSize * j := by congr 1; omega
    omega
  have hSplit : ptsTo esPtr dq (E.rowsBytes cur) =
      (ptsTo esPtr dq (E.rowsBytes p0) ∗
       ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * i)) dq (E.toBytes cur[i]) ∗
       ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * i) + BitVec.ofNat 64 (E.toBytes cur[i]).length)
         dq (E.rowsBytes mid) ∗
       ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * j)) dq (E.toBytes cur[j]) ∗
       ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * j) + BitVec.ofNat 64 (E.toBytes cur[j]).length)
         dq (E.rowsBytes p2)) := by
    rw [hBytes]
    rw [ptsTo_append (by simp only [List.length_append]; omega), hLen0]
    rw [ptsTo_append (by simp only [List.length_append]; omega)]
    rw [ptsTo_append (by simp only [List.length_append]; omega), hLenMid, hAddrJ]
    rw [ptsTo_append (by omega)]
  rw [hSplit]
  let rest := ptsTo esPtr dq (E.rowsBytes p0) ∗
    ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * i) + BitVec.ofNat 64 (E.toBytes cur[i]).length) dq (E.rowsBytes mid) ∗
    ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * j) + BitVec.ofNat 64 (E.toBytes cur[j]).length) dq (E.rowsBytes p2)
  have hJoin : rest ⊢
      (ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * i)) dq (E.toBytes cur[i]) ∗
       ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * j)) dq (E.toBytes cur[j]) -∗
        (ptsTo esPtr dq (E.rowsBytes p0) ∗
         ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * i)) dq (E.toBytes cur[i]) ∗
         ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * i) + BitVec.ofNat 64 (E.toBytes cur[i]).length)
           dq (E.rowsBytes mid) ∗
         ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * j)) dq (E.toBytes cur[j]) ∗
         ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * j) + BitVec.ofNat 64 (E.toBytes cur[j]).length)
           dq (E.rowsBytes p2))) := by
    refine sepImp_intro ?_; dsimp only [rest]; sep_perm
  refine Entails.trans (Q := ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * i)) dq (E.toBytes cur[i]) ∗
      ptsTo (esPtr + BitVec.ofNat 64 (E.elemSize * j)) dq (E.toBytes cur[j]) ∗ rest)
    (by dsimp only [rest]; sep_perm) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ hJoin)

/-- Derive a whole-array `QsortCmpCtx` from a 2-slot focused comparator `qsortCmp2SlotSpec`. -/
def QsortCmpCtx.ofTwoSlot {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop} {ctx : SepProp}
    {esPtr cmpAddr : BitVec 64} {cmpStack : Nat} {cmpRes : SepProp} {rows : List α}
    (hTwo : ∀ (p1 p2 : BitVec 64) (dq : Dfrac) (a b : α),
      a ∈ rows → b ∈ rows →
      AbiCallOk onExit cmpAddr ctx (qsortCmp2SlotSpec E p1 p2 dq dq cmpRes a b cmpStack) .sysv) :
    QsortCmpCtx E onExit ctx esPtr rows where
  cmpAddr := cmpAddr
  cmpStack := cmpStack
  cmpRes := cmpRes
  cmp_ok := fun dqEs cur i j hPerm => by
    intro rb cap hsp hcap
    refine Reaches.mono_pre (P' :=
      ⌜rb.x0 = esPtr + BitVec.ofNat 64 (E.elemSize * i) ∧
        rb.x1 = esPtr + BitVec.ofNat 64 (E.elemSize * j) ∧
        i < cur.length ∧ j < cur.length ∧
        esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsTo esPtr dqEs (E.rowsBytes cur) ∗ cmpRes))
      (by simp only [qsortCmpSpec]; sep_perm) ?_
    refine Reaches.pure_left fun ⟨hx0, hx1, hi, hj, hbnd⟩ => ?_
    have hlen64 : E.elemSize * cur.length ≤ 2 ^ 64 := by omega
    have haMem : cur[i] ∈ rows := hPerm.subset (List.getElem_mem hi)
    have hbMem : cur[j] ∈ rows := hPerm.subset (List.getElem_mem hj)
    let p1 := esPtr + BitVec.ofNat 64 (E.elemSize * i)
    let p2 := esPtr + BitVec.ofNat 64 (E.elemSize * j)
    by_cases hij : i = j
    · subst hij
      have hCall := hTwo p1 p1 dqEs cur[i] cur[i] haMem haMem rb cap hsp hcap
      have hFr := Reaches.frame
        (R := ptsTo p1 dqEs (E.toBytes cur[i]) -∗ ptsTo esPtr dqEs (E.rowsBytes cur)) hCall
      refine Reaches.conseq ?_ (fun pc' => ?_) hFr
      · have hSplit := rowsBytes_split_one E esPtr dqEs cur hi hlen64
        refine Entails.trans (Q := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
            (ptsTo p1 dqEs (E.toBytes cur[i]) ∗
             (ptsTo p1 dqEs (E.toBytes cur[i]) -∗ ptsTo esPtr dqEs (E.rowsBytes cur))) ∗ cmpRes)
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_left _ hSplit)))) ?_
        simp only [qsortCmp2SlotSpec, ↓reduceIte]
        refine Entails.trans (Q := ⌜rb.x0 = p1 ∧ rb.x1 = p1⌝ ∗ ⌜True⌝ ∗ _)
          (pure_sepConj_intro_left ⟨hx0, hx1⟩ (pure_sepConj_intro_left trivial (Entails.refl _))) ?_
        sep_perm
      · simp only [qsortCmp2SlotSpec, qsortCmpSpec, ↓reduceIte]
        refine Entails.trans (Q := ⌜pc' = rb.x30⌝ ∗
          ((∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
              ⌜(rb'.x0.truncate 32).slt 0#32 = E.lt cur[i] cur[i]⌝ ∗
              (⌜True⌝ ∗ ptsTo p1 dqEs (E.toBytes cur[i])) ∗ cmpRes) ∗
            (ptsTo p1 dqEs (E.toBytes cur[i]) -∗ ptsTo esPtr dqEs (E.rowsBytes cur))))
          (by sep_perm) ?_
        refine sepConj_mono_right _ (Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_mono fun rb' => ?_))
        refine Entails.trans (Q := ⌜(rb'.x0.truncate 32).slt 0#32 = E.lt cur[i] cur[i]⌝ ∗
            (⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
             ((ptsTo p1 dqEs (E.toBytes cur[i]) -∗ ptsTo esPtr dqEs (E.rowsBytes cur)) ∗
              ptsTo p1 dqEs (E.toBytes cur[i])) ∗ cmpRes))
          (by sep_perm) ?_
        refine pure_sepConj_elim_left fun hSlt => ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_left _ (sepImp_mp _ _))))) ?_
        refine Entails.trans (Q := ⌜∀ (hi' : i < cur.length) (hj' : i < cur.length),
            (rb'.x0.truncate 32).slt 0#32 = E.lt cur[i] cur[i]⌝ ∗ _)
          (pure_sepConj_intro_left (fun _ _ => hSlt) (Entails.refl _)) ?_
        sep_perm
    · have hpNe : p1 ≠ p2 := by
        intro heq
        have h1 : (E.elemSize * i) < 2 ^ 64 := elem_mul_lt_of_bnd hi hlen64
        have h2 : (E.elemSize * j) < 2 ^ 64 := elem_mul_lt_of_bnd hj hlen64
        have hSub : BitVec.ofNat 64 (E.elemSize * i) = BitVec.ofNat 64 (E.elemSize * j) := by
          have := congrArg (fun x => x - esPtr) heq
          simpa [p1, p2] using this
        have hNat := congrArg BitVec.toNat hSub
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hNat
        have hPos := E.elemSize_pos
        exact hij (Nat.eq_of_mul_eq_mul_left (by omega) hNat)
      have hSplit : ptsTo esPtr dqEs (E.rowsBytes cur) ⊢
          ptsTo p1 dqEs (E.toBytes cur[i]) ∗ ptsTo p2 dqEs (E.toBytes cur[j]) ∗
          (ptsTo p1 dqEs (E.toBytes cur[i]) ∗ ptsTo p2 dqEs (E.toBytes cur[j]) -∗
            ptsTo esPtr dqEs (E.rowsBytes cur)) := by
        rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
        · exact rowsBytes_split_two_lt E esPtr dqEs cur hlt hj hlen64
        · have h2 := rowsBytes_split_two_lt E esPtr dqEs cur hgt hi hlen64
          refine Entails.trans h2 ?_
          refine Entails.trans (Q := ptsTo p1 dqEs (E.toBytes cur[i]) ∗ ptsTo p2 dqEs (E.toBytes cur[j]) ∗
              (ptsTo p2 dqEs (E.toBytes cur[j]) ∗ ptsTo p1 dqEs (E.toBytes cur[i]) -∗
                ptsTo esPtr dqEs (E.rowsBytes cur))) (by sep_perm) ?_
          refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
          exact Entails.trans (Q := (ptsTo p2 dqEs (E.toBytes cur[j]) ∗ ptsTo p1 dqEs (E.toBytes cur[i]) -∗
                ptsTo esPtr dqEs (E.rowsBytes cur)) ∗
              (ptsTo p2 dqEs (E.toBytes cur[j]) ∗ ptsTo p1 dqEs (E.toBytes cur[i])))
            (by sep_perm) (sepImp_mp _ _)
      have hCall := hTwo p1 p2 dqEs cur[i] cur[j] haMem hbMem rb cap hsp hcap
      have hFr := Reaches.frame
        (R := ptsTo p1 dqEs (E.toBytes cur[i]) ∗ ptsTo p2 dqEs (E.toBytes cur[j]) -∗
          ptsTo esPtr dqEs (E.rowsBytes cur)) hCall
      refine Reaches.conseq ?_ (fun pc' => ?_) hFr
      · refine Entails.trans (Q := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
            (ptsTo p1 dqEs (E.toBytes cur[i]) ∗ ptsTo p2 dqEs (E.toBytes cur[j]) ∗
             (ptsTo p1 dqEs (E.toBytes cur[i]) ∗ ptsTo p2 dqEs (E.toBytes cur[j]) -∗
               ptsTo esPtr dqEs (E.rowsBytes cur))) ∗ cmpRes)
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_left _ hSplit)))) ?_
        simp only [qsortCmp2SlotSpec, hpNe, ↓reduceIte]
        refine Entails.trans (Q := ⌜rb.x0 = p1 ∧ rb.x1 = p2⌝ ∗ _)
          (pure_sepConj_intro_left ⟨hx0, hx1⟩ (Entails.refl _)) ?_
        sep_perm
      · simp only [qsortCmp2SlotSpec, qsortCmpSpec, hpNe, ↓reduceIte]
        refine Entails.trans (Q := ⌜pc' = rb.x30⌝ ∗
          ((∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
              ⌜(rb'.x0.truncate 32).slt 0#32 = E.lt cur[i] cur[j]⌝ ∗
              (ptsTo p1 dqEs (E.toBytes cur[i]) ∗ ptsTo p2 dqEs (E.toBytes cur[j])) ∗ cmpRes) ∗
            (ptsTo p1 dqEs (E.toBytes cur[i]) ∗ ptsTo p2 dqEs (E.toBytes cur[j]) -∗
              ptsTo esPtr dqEs (E.rowsBytes cur))))
          (by sep_perm) ?_
        refine sepConj_mono_right _ (Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_mono fun rb' => ?_))
        refine Entails.trans (Q := ⌜(rb'.x0.truncate 32).slt 0#32 = E.lt cur[i] cur[j]⌝ ∗
            (⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
             ((ptsTo p1 dqEs (E.toBytes cur[i]) ∗ ptsTo p2 dqEs (E.toBytes cur[j]) -∗
                ptsTo esPtr dqEs (E.rowsBytes cur)) ∗
              (ptsTo p1 dqEs (E.toBytes cur[i]) ∗ ptsTo p2 dqEs (E.toBytes cur[j]))) ∗ cmpRes))
          (by sep_perm) ?_
        refine pure_sepConj_elim_left fun hSlt => ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_left _ (sepImp_mp _ _))))) ?_
        refine Entails.trans (Q := ⌜∀ (hi' : i < cur.length) (hj' : j < cur.length),
            (rb'.x0.truncate 32).slt 0#32 = E.lt cur[i] cur[j]⌝ ∗ _)
          (pure_sepConj_intro_left (fun _ _ => hSlt) (Entails.refl _)) ?_
        sep_perm

/-! ## 4. V4/V5 `V4CallSpec` Adapters for Indirect `cmp`, `qsort_wrap`, `breakPatterns`, `partialInsertionSort` -/

/-- `V4CallSpec` for `qsortCmpSpec` (ccId = 1, 2 GPR args `x0, x1`, 1 GPR ret `x0`). -/
@[expose] def qsortCmpV4Spec {α : Type} (E : QsortElem α)
    (esPtr : BitVec 64) (dqEs : Dfrac) (cmpRes : SepProp)
    (cur : List α) (i j : Nat) : V4CallSpec SepProp where
  cc := 1
  pre := fun args =>
    ⌜args = [.int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i)),
             .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j))] ∧
      i < cur.length ∧ j < cur.length ∧
      esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64⌝ ∗
    ptsTo esPtr dqEs (E.rowsBytes cur) ∗ cmpRes
  post := fun _ rets =>
    ∃ₛ ret : BitVec 64,
      ⌜rets = [.int .w64 ret] ∧
        ∀ (hi : i < cur.length) (hj : j < cur.length),
          (ret.truncate 32).slt 0#32 = E.lt cur[i] cur[j]⌝ ∗
      ptsTo esPtr dqEs (E.rowsBytes cur) ∗ cmpRes

/-- `V4CallSpec` for `qsortWrapSpec` (ccId = 1 in `partialInsertionSort`, 3 GPR args `x0, x1, x2`,
    1 GPR ret `x0`). -/
@[expose] def qsortWrapV4Spec {α : Type} (E : QsortElem α)
    (esPtr cmpAddr : BitVec 64) (dqEs : Dfrac) (cmpRes : SepProp)
    (cur : List α) (i j : Nat) : V4CallSpec SepProp where
  cc := 1
  pre := fun args =>
    ⌜args = [.int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i)),
             .int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j)),
             .int .w64 cmpAddr] ∧
      i < cur.length ∧ j < cur.length ∧
      esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64⌝ ∗
    ptsTo esPtr dqEs (E.rowsBytes cur) ∗ cmpRes
  post := fun _ rets =>
    ∃ₛ ret : BitVec 64,
      ⌜rets = [.int .w64 ret] ∧
        ∀ (hi : i < cur.length) (hj : j < cur.length),
          (ret.truncate 32).slt 0#32 = E.lt cur[i] cur[j]⌝ ∗
      ptsTo esPtr dqEs (E.rowsBytes cur) ∗ cmpRes

/-- `V4CallSpec` for `breakPatternsSpec` (ccId = 2 in `qsortBody`, 3 GPR args, 0 rets). -/
@[expose] def breakPatternsV4Spec {α : Type} (E : QsortElem α)
    (esPtr ctxPtr wrapAddr cmpAddr : BitVec 64) (dqCtx : Dfrac)
    (cur : List α) (a b : Nat) : V4CallSpec SepProp where
  cc := 2
  pre := fun args =>
    ⌜args = [.int .w64 (BitVec.ofNat 64 a), .int .w64 (BitVec.ofNat 64 b), .int .w64 ctxPtr] ∧
      a ≤ b ∧ b ≤ cur.length ∧ cur.length < 2 ^ 64 ∧
      esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64⌝ ∗
    ptsTo esPtr .full (E.rowsBytes cur) ∗
    QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx
  post := fun _ rets =>
    ∃ₛ cur' : List α,
      ⌜rets = [] ∧ SlicePerm cur cur' a b⌝ ∗
      ptsTo esPtr .full (E.rowsBytes cur') ∗
      QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx

/-- `V4CallSpec` for `partialInsertionSortSpec` (ccId = 3 in `qsortBody`, 3 GPR args, 1 ret). -/
@[expose] def partialInsertionSortV4Spec {α : Type} (E : QsortElem α)
    (esPtr ctxPtr wrapAddr cmpAddr : BitVec 64) (dqCtx : Dfrac) (cmpRes : SepProp)
    (cur : List α) (a b : Nat) : V4CallSpec SepProp where
  cc := 3
  pre := fun args =>
    ⌜args = [.int .w64 (BitVec.ofNat 64 a), .int .w64 (BitVec.ofNat 64 b), .int .w64 ctxPtr] ∧
      a ≤ b ∧ b ≤ cur.length ∧ cur.length < 2 ^ 64 ∧
      esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64⌝ ∗
    ptsTo esPtr .full (E.rowsBytes cur) ∗ cmpRes ∗
    QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx
  post := fun _ rets =>
    ∃ₛ (ret : BitVec 64) (cur' : List α),
      ⌜rets = [.int .w64 ret] ∧ SlicePerm cur cur' a b ∧
        ((ret.truncate 32 = 1#32 ∧ SortedRange E cur' a b) ∨
          ret.truncate 32 = 0#32)⌝ ∗
      ptsTo esPtr .full (E.rowsBytes cur') ∗ cmpRes ∗
      QsortCtxStructOwn ctxPtr esPtr wrapAddr cmpAddr E.elemSize dqCtx

/-- Bridge `AbiCallOk` of `qsortCmpSpec` to `FnSpecAt` of `qsortCmpV4Spec`. -/
theorem fnSpecAt_qsortCmpV4Spec {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop} {cmpAddr : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {esPtr : BitVec 64} {dqEs : Dfrac} {cmpRes : SepProp} {cur : List α} {i j cmpStack : Nat}
    {sig : CallSig}
    (hSig : callConvToCallSig? qsortCmpCc cmpStack .sysv = some sig)
    (hAbi : AbiCallOk onExit cmpAddr ctx (qsortCmpSpec E esPtr dqEs cmpRes cur i j cmpStack) .sysv) :
    ctx ⊢ FnSpecAt onExit cmpAddr
      (V4CallSpec.toCallSpec sig (qsortCmpV4Spec E esPtr dqEs cmpRes cur i j)) := by
  have hEq : sig = { argLocs := [.x 0, .x 1], retLocs := [.x 0], stackNeed := cmpStack, flavor := .sysv } := by
    have hEval : callConvToCallSig? qsortCmpCc cmpStack .sysv =
        some { argLocs := [.x 0, .x 1], retLocs := [.x 0], stackNeed := cmpStack, flavor := .sysv } := rfl
    rw [hEval] at hSig; exact Option.some.inj hSig.symm
  subst hEq
  apply fnSpecAt_of_abiCallOk
  intro rb cap hsp hcap
  refine Reaches.conseq ?_ (fun pc' => ?_) (hAbi rb cap hsp hcap)
  · simp only [V4CallSpec.toCallSpec, CallSpec.toAbiSpec, qsortCmpV4Spec, qsortCmpSpec,
      CallSig.readArgs, RegLoc.read, readGpr8, abiValToValExact, List.map]
    refine Entails.trans (Q := ⌜[Val.int .w64 rb.x0, Val.int .w64 rb.x1] =
        [Val.int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i)),
         Val.int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j))] ∧
        i < cur.length ∧ j < cur.length ∧ esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64⌝ ∗ _)
      (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hArgs, hi, hj, hbnd⟩ => ?_
    simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and] at hArgs
    refine Entails.trans (Q := ⌜rb.x0 = esPtr + BitVec.ofNat 64 (E.elemSize * i) ∧
        rb.x1 = esPtr + BitVec.ofNat 64 (E.elemSize * j) ∧
        i < cur.length ∧ j < cur.length ∧ esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64⌝ ∗ _)
      (pure_sepConj_intro_left ⟨hArgs.1, hArgs.2.1, hi, hj, hbnd⟩ (Entails.refl _)) ?_
    sep_perm
  · simp only [V4CallSpec.toCallSpec, CallSpec.toAbiSpec, qsortCmpV4Spec, qsortCmpSpec,
      CallSig.readRets, RegLoc.read, readGpr8, abiValToValExact, List.map]
    refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
    refine Entails.trans (Q := ⌜∀ (hi : i < cur.length) (hj : j < cur.length),
        (rb'.x0.truncate 32).slt 0#32 = E.lt cur[i] cur[j]⌝ ∗ _) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hSlt => ?_
    refine Entails.trans (Q := ⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
        (⌜[Val.int .w64 rb'.x0] = [Val.int .w64 rb'.x0] ∧
          ∀ (hi : i < cur.length) (hj : j < cur.length),
            (rb'.x0.truncate 32).slt 0#32 = E.lt cur[i] cur[j]⌝ ∗
         ptsTo esPtr dqEs (E.rowsBytes cur) ∗ cmpRes))
      (by
        refine Entails.trans (Q := ⌜[Val.int .w64 rb'.x0] = [Val.int .w64 rb'.x0] ∧
          ∀ (hi : i < cur.length) (hj : j < cur.length),
            (rb'.x0.truncate 32).slt 0#32 = E.lt cur[i] cur[j]⌝ ∗ _)
          (pure_sepConj_intro_left ⟨rfl, hSlt⟩ (Entails.refl _)) ?_
        sep_perm) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepExists_intro (fun ret : BitVec 64 =>
        ⌜[Val.int .w64 rb'.x0] = [Val.int .w64 ret] ∧
          ∀ (hi : i < cur.length) (hj : j < cur.length),
            (ret.truncate 32).slt 0#32 = E.lt cur[i] cur[j]⌝ ∗
        ptsTo esPtr dqEs (E.rowsBytes cur) ∗ cmpRes) rb'.x0)))

/-- Bridge `AbiCallOk` of `qsortWrapSpec` to `FnSpecAt` of `qsortWrapV4Spec`. -/
theorem fnSpecAt_qsortWrapV4Spec {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop} {wrapAddr cmpAddr : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {esPtr : BitVec 64} {dqEs : Dfrac} {cmpRes : SepProp} {cur : List α} {i j cmpStack : Nat}
    {sig : CallSig}
    (hSig : callConvToCallSig? (aapcs64CallConv 3 1 0 0 false) (max 16 cmpStack) .sysv = some sig)
    (hAbi : AbiCallOk onExit wrapAddr ctx (qsortWrapSpec E esPtr cmpAddr dqEs cmpRes cur i j cmpStack) .sysv) :
    ctx ⊢ FnSpecAt onExit wrapAddr
      (V4CallSpec.toCallSpec sig (qsortWrapV4Spec E esPtr cmpAddr dqEs cmpRes cur i j)) := by
  have hEq : sig = { argLocs := [.x 0, .x 1, .x 2], retLocs := [.x 0], stackNeed := max 16 cmpStack, flavor := .sysv } := by
    have hEval : callConvToCallSig? (aapcs64CallConv 3 1 0 0 false) (max 16 cmpStack) .sysv =
        some { argLocs := [.x 0, .x 1, .x 2], retLocs := [.x 0], stackNeed := max 16 cmpStack, flavor := .sysv } := rfl
    rw [hEval] at hSig; exact Option.some.inj hSig.symm
  subst hEq
  apply fnSpecAt_of_abiCallOk
  intro rb cap hsp hcap
  refine Reaches.conseq ?_ (fun pc' => ?_) (hAbi rb cap hsp hcap)
  · simp only [V4CallSpec.toCallSpec, CallSpec.toAbiSpec, qsortWrapV4Spec, qsortWrapSpec,
      CallSig.readArgs, RegLoc.read, readGpr8, abiValToValExact, List.map]
    refine Entails.trans (Q := ⌜[Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2] =
        [Val.int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * i)),
         Val.int .w64 (esPtr + BitVec.ofNat 64 (E.elemSize * j)),
         Val.int .w64 cmpAddr] ∧
        i < cur.length ∧ j < cur.length ∧ esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64⌝ ∗ _)
      (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hArgs, hi, hj, hbnd⟩ => ?_
    simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and] at hArgs
    refine Entails.trans (Q := ⌜rb.x0 = esPtr + BitVec.ofNat 64 (E.elemSize * i) ∧
        rb.x1 = esPtr + BitVec.ofNat 64 (E.elemSize * j) ∧
        rb.x2 = cmpAddr ∧
        i < cur.length ∧ j < cur.length ∧ esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64⌝ ∗ _)
      (pure_sepConj_intro_left ⟨hArgs.1, hArgs.2.1, hArgs.2.2.1, hi, hj, hbnd⟩ (Entails.refl _)) ?_
    sep_perm
  · simp only [V4CallSpec.toCallSpec, CallSpec.toAbiSpec, qsortWrapV4Spec, qsortWrapSpec,
      CallSig.readRets, RegLoc.read, readGpr8, abiValToValExact, List.map]
    refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
    refine Entails.trans (Q := ⌜∀ (hi : i < cur.length) (hj : j < cur.length),
        (rb'.x0.truncate 32).slt 0#32 = E.lt cur[i] cur[j]⌝ ∗ _) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hSlt => ?_
    refine Entails.trans (Q := ⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
        (⌜[Val.int .w64 rb'.x0] = [Val.int .w64 rb'.x0] ∧
          ∀ (hi : i < cur.length) (hj : j < cur.length),
            (rb'.x0.truncate 32).slt 0#32 = E.lt cur[i] cur[j]⌝ ∗
         ptsTo esPtr dqEs (E.rowsBytes cur) ∗ cmpRes))
      (by
        refine Entails.trans (Q := ⌜[Val.int .w64 rb'.x0] = [Val.int .w64 rb'.x0] ∧
          ∀ (hi : i < cur.length) (hj : j < cur.length),
            (rb'.x0.truncate 32).slt 0#32 = E.lt cur[i] cur[j]⌝ ∗ _)
          (pure_sepConj_intro_left ⟨rfl, hSlt⟩ (Entails.refl _)) ?_
        sep_perm) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepExists_intro (fun ret : BitVec 64 =>
        ⌜[Val.int .w64 rb'.x0] = [Val.int .w64 ret] ∧
          ∀ (hi : i < cur.length) (hj : j < cur.length),
            (ret.truncate 32).slt 0#32 = E.lt cur[i] cur[j]⌝ ∗
        ptsTo esPtr dqEs (E.rowsBytes cur) ∗ cmpRes) rb'.x0)))

/-- Bridge `AbiCallOk` of `breakPatternsSpec` to `FnSpecAt` of `breakPatternsV4Spec`. -/
theorem fnSpecAt_breakPatternsV4Spec {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop} {bpAddr : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {esPtr ctxPtr wrapAddr cmpAddr : BitVec 64} {dqCtx : Dfrac} {cur : List α} {a b : Nat}
    {sig : CallSig}
    (hSig : callConvToCallSig? qsortBreakCc 16 .sysv = some sig)
    (hAbi : AbiCallOk onExit bpAddr ctx (breakPatternsSpec E esPtr ctxPtr wrapAddr cmpAddr dqCtx cur a b) .sysv) :
    ctx ⊢ FnSpecAt onExit bpAddr
      (V4CallSpec.toCallSpec sig (breakPatternsV4Spec E esPtr ctxPtr wrapAddr cmpAddr dqCtx cur a b)) := by
  have hEq : sig = { argLocs := [.x 0, .x 1, .x 2], retLocs := [], stackNeed := 16, flavor := .sysv } := by
    have hEval : callConvToCallSig? qsortBreakCc 16 .sysv =
        some { argLocs := [.x 0, .x 1, .x 2], retLocs := [], stackNeed := 16, flavor := .sysv } := rfl
    rw [hEval] at hSig; exact Option.some.inj hSig.symm
  subst hEq
  apply fnSpecAt_of_abiCallOk
  intro rb cap hsp hcap
  refine Reaches.conseq ?_ (fun pc' => ?_) (hAbi rb cap hsp hcap)
  · simp only [V4CallSpec.toCallSpec, CallSpec.toAbiSpec, breakPatternsV4Spec, breakPatternsSpec,
      CallSig.readArgs, RegLoc.read, readGpr8, abiValToValExact, List.map]
    refine Entails.trans (Q := ⌜[Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2] =
        [Val.int .w64 (BitVec.ofNat 64 a), Val.int .w64 (BitVec.ofNat 64 b), Val.int .w64 ctxPtr] ∧
        a ≤ b ∧ b ≤ cur.length ∧ cur.length < 2 ^ 64 ∧ esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64⌝ ∗ _)
      (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hArgs, hab, hb, hlen, hbnd⟩ => ?_
    simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and] at hArgs
    refine Entails.trans (Q := ⌜rb.x0 = BitVec.ofNat 64 a ∧ rb.x1 = BitVec.ofNat 64 b ∧ rb.x2 = ctxPtr ∧
        a ≤ b ∧ b ≤ cur.length ∧ cur.length < 2 ^ 64 ∧ esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64⌝ ∗ _)
      (pure_sepConj_intro_left ⟨hArgs.1, hArgs.2.1, hArgs.2.2.1, hab, hb, hlen, hbnd⟩ (Entails.refl _)) ?_
    sep_perm
  · simp only [V4CallSpec.toCallSpec, CallSpec.toAbiSpec, breakPatternsV4Spec, breakPatternsSpec,
      CallSig.readRets, List.map]
    refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_mono fun cur' => ?_)))
    refine Entails.trans (Q := ⌜SlicePerm cur cur' a b⌝ ∗ _) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hSp => ?_
    refine Entails.trans (Q := ⌜True ∧ SlicePerm cur cur' a b⌝ ∗ _)
      (pure_sepConj_intro_left ⟨trivial, hSp⟩ (Entails.refl _)) ?_
    sep_perm

/-- Bridge `AbiCallOk` of `partialInsertionSortSpec` to `FnSpecAt` of `partialInsertionSortV4Spec`. -/
theorem fnSpecAt_partialInsertionSortV4Spec {α : Type} (E : QsortElem α)
    {onExit : ProcessOutcome → Prop} {pisAddr : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {esPtr ctxPtr wrapAddr cmpAddr : BitVec 64} {dqCtx : Dfrac} {cmpRes : SepProp}
    {cur : List α} {a b cmpStack : Nat} {sig : CallSig}
    (hSig : callConvToCallSig? qsortPisCc (128 + max 16 cmpStack) .sysv = some sig)
    (hAbi : AbiCallOk onExit pisAddr ctx
      (partialInsertionSortSpec E esPtr ctxPtr wrapAddr cmpAddr dqCtx cmpRes cur a b cmpStack) .sysv) :
    ctx ⊢ FnSpecAt onExit pisAddr
      (V4CallSpec.toCallSpec sig (partialInsertionSortV4Spec E esPtr ctxPtr wrapAddr cmpAddr dqCtx cmpRes cur a b)) := by
  have hEq : sig = { argLocs := [.x 0, .x 1, .x 2], retLocs := [.x 0], stackNeed := 128 + max 16 cmpStack, flavor := .sysv } := by
    have hEval : callConvToCallSig? qsortPisCc (128 + max 16 cmpStack) .sysv =
        some { argLocs := [.x 0, .x 1, .x 2], retLocs := [.x 0], stackNeed := 128 + max 16 cmpStack, flavor := .sysv } := rfl
    rw [hEval] at hSig; exact Option.some.inj hSig.symm
  subst hEq
  apply fnSpecAt_of_abiCallOk
  intro rb cap hsp hcap
  refine Reaches.conseq ?_ (fun pc' => ?_) (hAbi rb cap hsp hcap)
  · simp only [V4CallSpec.toCallSpec, CallSpec.toAbiSpec, partialInsertionSortV4Spec,
      partialInsertionSortSpec, CallSig.readArgs, RegLoc.read, readGpr8, abiValToValExact, List.map]
    refine Entails.trans (Q := ⌜[Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2] =
        [Val.int .w64 (BitVec.ofNat 64 a), Val.int .w64 (BitVec.ofNat 64 b), Val.int .w64 ctxPtr] ∧
        a ≤ b ∧ b ≤ cur.length ∧ cur.length < 2 ^ 64 ∧ esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64⌝ ∗ _)
      (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hArgs, hab, hb, hlen, hbnd⟩ => ?_
    simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and] at hArgs
    refine Entails.trans (Q := ⌜rb.x0 = BitVec.ofNat 64 a ∧ rb.x1 = BitVec.ofNat 64 b ∧ rb.x2 = ctxPtr ∧
        a ≤ b ∧ b ≤ cur.length ∧ cur.length < 2 ^ 64 ∧ esPtr.toNat + E.elemSize * cur.length ≤ 2 ^ 64⌝ ∗ _)
      (pure_sepConj_intro_left ⟨hArgs.1, hArgs.2.1, hArgs.2.2.1, hab, hb, hlen, hbnd⟩ (Entails.refl _)) ?_
    sep_perm
  · simp only [V4CallSpec.toCallSpec, CallSpec.toAbiSpec, partialInsertionSortV4Spec,
      partialInsertionSortSpec, CallSig.readRets, RegLoc.read, readGpr8, abiValToValExact, List.map]
    refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine sepExists_elim fun cur' => ?_
    refine Entails.trans (Q := ⌜SlicePerm cur cur' a b ∧
        ((rb'.x0.truncate 32 = 1#32 ∧ SortedRange E cur' a b) ∨ rb'.x0.truncate 32 = 0#32)⌝ ∗ _)
      (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hSp, hRet⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ rb'.x0)
    refine Entails.trans ?_ (sepExists_intro _ cur')
    refine Entails.trans (Q := ⌜[Val.int .w64 rb'.x0] = [Val.int .w64 rb'.x0] ∧ SlicePerm cur cur' a b ∧
        ((rb'.x0.truncate 32 = 1#32 ∧ SortedRange E cur' a b) ∨ rb'.x0.truncate 32 = 0#32)⌝ ∗ _)
      (pure_sepConj_intro_left ⟨rfl, hSp, hRet⟩ (Entails.refl _)) ?_
    sep_perm

/-! ## 5. `qsort` Body Stack-Frame Ownership Predicates -/

/-- Constant fields of `qsort`'s aligned stack frame (`sp1 + 0x88, 0x98, 0xd0, 0xe0..0xff`). -/
@[expose] def QsortConstOwn (sp1 esPtr wrapAddr cmpAddr : BitVec 64) (elemSize : Nat) : SepProp :=
  ptsToU64 (sp1 + 0x88#64) .full (BitVec.ofNat 64 elemSize) ∗
  ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
  ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
  QsortCtxStructOwn (sp1 + 0xe0#64) esPtr wrapAddr cmpAddr elemSize .full

/-- Active PDQ outer-loop state slots (`leftmost` at `0x6c`, `stkLen` at `0x70`,
    `limit` at `0x80`, `wasBalanced` at `0xb8` + 4B pad `0xbc`). -/
@[expose] def QsortActiveOwn (sp1 : BitVec 64) (limit stkLen : Nat) (leftmost wasBal : Bool) : SepProp :=
  ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
  ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stkLen) ∗
  ptsToU64 (sp1 + 0x80#64) .full (BitVec.ofNat 64 limit) ∗
  ptsToU32 (sp1 + 0xb8#64) .full (if wasBal then 1#32 else 0#32) ∗
  ptsToUninit (sp1 + 0xbc#64) 4

/-- Scratch slots of `qsort`'s aligned stack frame (`0x60..0x6b`, `0x78..0x7f`, `0x90..0x97`,
    `0xa0..0xb7`, `0xc0..0xcf`, `0xd8..0xdf`, `0x900..0x9ff`). -/
@[expose] def QsortScratchOwn (sp1 : BitVec 64) : SepProp :=
  ptsToUninit (sp1 + 0x60#64) 12 ∗
  ptsToUninit (sp1 + 0x78#64) 8 ∗
  ptsToUninit (sp1 + 0x90#64) 8 ∗
  ptsToUninit (sp1 + 0xa0#64) 24 ∗
  ptsToUninit (sp1 + 0xc0#64) 16 ∗
  ptsToUninit (sp1 + 0xd8#64) 8 ∗
  ptsToUninit (sp1 + 0x900#64) 256

/-- Single 32-byte `PdqFrame` slot at `addr` (27 live bytes + 5 trailing pad bytes). -/
@[expose] def PdqFrameSlotOwn (addr : BitVec 64) (f : PdqFrame) : SepProp :=
  ptsTo addr .full f.headBytes ∗ ptsToUninit (addr + 27#64) 5

/-- Recursive ownership of `stk` frames stored sequentially at `base`. -/
@[expose] def PdqFramesOwn (base : BitVec 64) : List PdqFrame → SepProp
  | [] => emp
  | f :: rest => PdqFrameSlotOwn base f ∗ PdqFramesOwn (base + 32#64) rest

/-- Full 2048-byte PDQ workstack `[sp1 + 0x100 .. sp1 + 0x8ff]` storing `stk` (`stk.length ≤ 64`). -/
@[expose] def QsortWorkstackOwn (sp1 : BitVec 64) (stk : List PdqFrame) : SepProp :=
  PdqFramesOwn (sp1 + 0x100#64) stk ∗
  ptsToUninit (sp1 + 0x100#64 + BitVec.ofNat 64 (32 * stk.length)) (32 * (64 - stk.length))

theorem QsortConstOwn_nonvacuous (sp1 esPtr wrapAddr cmpAddr : BitVec 64) (elemSize : Nat) :
    (ptsToU64 (sp1 + 0x88#64) .full (BitVec.ofNat 64 elemSize) ∗
     ptsToU64 (sp1 + 0x98#64) .full cmpAddr ∗
     ptsToU64 (sp1 + 0xd0#64) .full esPtr ∗
     QsortCtxStructOwn (sp1 + 0xe0#64) esPtr wrapAddr cmpAddr elemSize .full) ⊢
      QsortConstOwn sp1 esPtr wrapAddr cmpAddr elemSize :=
  Entails.refl _

theorem QsortActiveOwn_nonvacuous (sp1 : BitVec 64) (limit stkLen : Nat) (leftmost wasBal : Bool) :
    (ptsToU32 (sp1 + 0x6c#64) .full (if leftmost then 1#32 else 0#32) ∗
     ptsToU64 (sp1 + 0x70#64) .full (BitVec.ofNat 64 stkLen) ∗
     ptsToU64 (sp1 + 0x80#64) .full (BitVec.ofNat 64 limit) ∗
     ptsToU32 (sp1 + 0xb8#64) .full (if wasBal then 1#32 else 0#32) ∗
     ptsToUninit (sp1 + 0xbc#64) 4) ⊢
      QsortActiveOwn sp1 limit stkLen leftmost wasBal :=
  Entails.refl _

theorem QsortScratchOwn_nonvacuous (sp1 : BitVec 64) :
    (ptsToUninit (sp1 + 0x60#64) 12 ∗
     ptsToUninit (sp1 + 0x78#64) 8 ∗
     ptsToUninit (sp1 + 0x90#64) 8 ∗
     ptsToUninit (sp1 + 0xa0#64) 24 ∗
     ptsToUninit (sp1 + 0xc0#64) 16 ∗
     ptsToUninit (sp1 + 0xd8#64) 8 ∗
     ptsToUninit (sp1 + 0x900#64) 256) ⊢
      QsortScratchOwn sp1 :=
  Entails.refl _

theorem PdqFrameSlotOwn_nonvacuous (addr : BitVec 64) (f : PdqFrame) :
    (ptsTo addr .full f.headBytes ∗ ptsToUninit (addr + 27#64) 5) ⊢ PdqFrameSlotOwn addr f :=
  Entails.refl _

theorem PdqFramesOwn_nonvacuous (base : BitVec 64) : emp ⊢ PdqFramesOwn base [] :=
  Entails.refl _

theorem QsortWorkstackOwn_nonvacuous (sp1 : BitVec 64) :
    ptsToUninit (sp1 + 0x100#64) 2048 ⊢ QsortWorkstackOwn sp1 [] := by
  unfold QsortWorkstackOwn PdqFramesOwn
  simp [emp_sepConj]
  exact Entails.refl _

/-! ## 6. Shared `ptsTo` / `rowsBytes` Byte-Level Swap & Stack-Reclamation Helpers -/

/-- Focus a single byte at offset `off < bs.length` in `ptsTo base .full bs` for mutation. -/
theorem ptsTo_focus_byte_full (base : BitVec 64) (bs : List (BitVec 8))
    {off : Nat} (hoff : off < bs.length) (hlen64 : bs.length ≤ 2 ^ 64) :
    ptsTo base .full bs ⊢
      ptsTo (base + BitVec.ofNat 64 off) .full [bs[off]] ∗
      (∀ₛ b' : BitVec 8,
        ptsTo (base + BitVec.ofNat 64 off) .full [b'] -∗
          ptsTo base .full (bs.set off b')) := by
  have hSplitEq : bs = bs.take off ++ ([bs[off]] ++ bs.drop (off + 1)) := by
    have h1 := (List.take_append_drop off bs).symm
    have h2 : bs.drop off = bs[off] :: bs.drop (off + 1) := List.drop_eq_getElem_cons hoff
    calc bs = bs.take off ++ bs.drop off := h1
      _ = bs.take off ++ ([bs[off]] ++ bs.drop (off + 1)) := by rw [h2]; rfl
  have hLenTake : (bs.take off).length = off := by
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hoff)]
  have hLenDrop : (bs.drop (off + 1)).length = bs.length - (off + 1) := List.length_drop
  have hSplit : ptsTo base .full bs =
      (ptsTo base .full (bs.take off) ∗
       ptsTo (base + BitVec.ofNat 64 off) .full [bs[off]] ∗
       ptsTo (base + BitVec.ofNat 64 off + 1#64) .full (bs.drop (off + 1))) := by
    conv => lhs; rw [hSplitEq]
    rw [ptsTo_append (by simp only [List.length_append, List.length_singleton, hLenTake, hLenDrop]; omega), hLenTake]
    rw [ptsTo_append (by simp only [List.length_singleton, hLenDrop]; omega)]
    rfl
  rw [hSplit]
  refine Entails.trans (Q := ptsTo (base + BitVec.ofNat 64 off) .full [bs[off]] ∗
      (ptsTo base .full (bs.take off) ∗
       ptsTo (base + BitVec.ofNat 64 off + 1#64) .full (bs.drop (off + 1))))
    (by sep_perm) ?_
  refine sepConj_mono_right _ (sepForall_intro fun b' => sepImp_intro ?_)
  have hSetEq : bs.set off b' = bs.take off ++ ([b'] ++ bs.drop (off + 1)) := by
    apply List.ext_getElem
    · simp [List.length_take, List.length_drop]; omega
    · intro k hk1 hk2
      rw [List.getElem_set]
      by_cases hlt : k < off
      · have hne : off ≠ k := by omega
        simp only [hne, ↓reduceIte]
        rw [List.getElem_append_left (by rw [hLenTake]; exact hlt), List.getElem_take]
      · by_cases heq : k = off
        · subst heq
          simp only [↓reduceIte]
          rw [List.getElem_append_right (by rw [hLenTake]; omega)]
          simp [hLenTake]
        · have hne : off ≠ k := by omega
          simp only [hne, ↓reduceIte]
          rw [List.getElem_append_right (by rw [hLenTake]; omega)]
          rw [List.getElem_append_right (by simp [hLenTake]; omega)]
          simp only [hLenTake, List.length_singleton, List.getElem_drop]
          congr 1; omega
  have hJoin : ptsTo base .full (bs.set off b') =
      (ptsTo base .full (bs.take off) ∗
       ptsTo (base + BitVec.ofNat 64 off) .full [b'] ∗
       ptsTo (base + BitVec.ofNat 64 off + 1#64) .full (bs.drop (off + 1))) := by
    rw [hSetEq]
    rw [ptsTo_append (by simp only [List.length_append, List.length_singleton, hLenTake, hLenDrop]; omega), hLenTake]
    rw [ptsTo_append (by simp only [List.length_singleton, hLenDrop]; omega)]
    rfl
  rw [hJoin]; sep_perm

/-- Reclaim a `ptsToU64` slot back into `ptsToUninit` via `bupd`. -/
theorem ptsToU64_bupd_uninit (a v : BitVec 64) :
    ptsToU64 a .full v ⊢ |==> ptsToUninit a 8 := by
  have h := ptsTo_uninit_of_full a (leBytes64 v)
  rw [leBytes64_length] at h
  exact h

/-- Reclaim a `ptsToU32` slot back into `ptsToUninit` via `bupd`. -/
theorem ptsToU32_bupd_uninit (a : BitVec 64) (v : BitVec 32) :
    ptsToU32 a .full v ⊢ |==> ptsToUninit a 4 := by
  have h := ptsTo_uninit_of_full a (leBytes32 v)
  rw [leBytes32_length] at h
  exact h

/-- Reclaim a `PdqFrameSlotOwn` back into `ptsToUninit addr 32`. -/
theorem pdqFrameSlot_bupd_uninit (addr : BitVec 64) (f : PdqFrame) :
    PdqFrameSlotOwn addr f ⊢ |==> ptsToUninit addr 32 := by
  unfold PdqFrameSlotOwn
  have h1 : ptsTo addr .full f.headBytes ⊢ |==> ptsToUninit addr 27 := by
    have h := ptsTo_uninit_of_full addr f.headBytes
    rwa [f.headBytes_length] at h
  refine Entails.trans (sepConj_mono_left _ h1) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  exact Entails.of_eq (ptsToUninit_split addr 27 5 (by omega)).symm

/-- Reclaim `PdqFramesOwn base stk` back into `ptsToUninit base (32 * stk.length)`. -/
theorem pdqFramesOwn_bupd_uninit (base : BitVec 64) (stk : List PdqFrame)
    (hlen : 32 * stk.length ≤ 2 ^ 64) :
    PdqFramesOwn base stk ⊢ |==> ptsToUninit base (32 * stk.length) := by
  induction stk generalizing base with
  | nil =>
      simp only [PdqFramesOwn, List.length_nil, Nat.mul_zero, ptsToUninit_zero]
      exact bupd_intro _
  | cons f rest ih =>
      simp only [PdqFramesOwn, List.length_cons] at hlen ⊢
      refine Entails.trans (sepConj_mono (pdqFrameSlot_bupd_uninit base f)
        (ih (base + 32#64) (by omega))) ?_
      refine Entails.trans (bupd_frame_r _ _) ?_
      refine Entails.trans (bupd_mono (bupd_frame_l _ _)) ?_
      refine Entails.trans (Entails.of_eq (bupd_trans _)) (bupd_mono ?_)
      have hMul : 32 * (rest.length + 1) = 32 + 32 * rest.length := by omega
      rw [hMul]
      exact Entails.of_eq (ptsToUninit_split base 32 (32 * rest.length) (by omega)).symm

/-- Split `ptsToUninit (sp1 + 0x60) 0x9a0` into the initial `qsort` frame regions before
    `qsort`'s entry block initializes constant & active slots. -/
theorem qsort_frame_split_init (sp1 : BitVec 64) :
    ptsToUninit (sp1 + 0x60#64) 0x9a0 ⊢
      ptsToUninit (sp1 + 0x60#64) 12 ∗
      ptsToUninit (sp1 + 0x6c#64) 4 ∗
      ptsToUninit (sp1 + 0x70#64) 8 ∗
      ptsToUninit (sp1 + 0x78#64) 8 ∗
      ptsToUninit (sp1 + 0x80#64) 8 ∗
      ptsToUninit (sp1 + 0x88#64) 8 ∗
      ptsToUninit (sp1 + 0x90#64) 8 ∗
      ptsToUninit (sp1 + 0x98#64) 8 ∗
      ptsToUninit (sp1 + 0xa0#64) 24 ∗
      ptsToUninit (sp1 + 0xb8#64) 4 ∗
      ptsToUninit (sp1 + 0xbc#64) 4 ∗
      ptsToUninit (sp1 + 0xc0#64) 16 ∗
      ptsToUninit (sp1 + 0xd0#64) 8 ∗
      ptsToUninit (sp1 + 0xd8#64) 8 ∗
      ptsToUninit (sp1 + 0xe0#64) 8 ∗
      ptsToUninit (sp1 + 0xe8#64) 8 ∗
      ptsToUninit (sp1 + 0xf0#64) 8 ∗
      ptsToUninit (sp1 + 0xf8#64) 8 ∗
      ptsToUninit (sp1 + 0x100#64) 2048 ∗
      ptsToUninit (sp1 + 0x900#64) 256 := by
  have step : ∀ (a : BitVec 64) (m n : Nat), m + n ≤ 2 ^ 64 →
      ptsToUninit a (m + n) ⊢ ptsToUninit a m ∗ ptsToUninit (a + BitVec.ofNat 64 m) n :=
    fun a m n h => Entails.of_eq (ptsToUninit_split a m n h)
  refine Entails.trans (step _ 12 0x994 (by omega)) (sepConj_mono_right _ ?_)
  rw [BitVec.add_assoc]; refine Entails.trans (step _ 4 0x990 (by omega)) (sepConj_mono_right _ ?_)
  rw [BitVec.add_assoc]; refine Entails.trans (step _ 8 0x988 (by omega)) (sepConj_mono_right _ ?_)
  rw [BitVec.add_assoc]; refine Entails.trans (step _ 8 0x980 (by omega)) (sepConj_mono_right _ ?_)
  rw [BitVec.add_assoc]; refine Entails.trans (step _ 8 0x978 (by omega)) (sepConj_mono_right _ ?_)
  rw [BitVec.add_assoc]; refine Entails.trans (step _ 8 0x970 (by omega)) (sepConj_mono_right _ ?_)
  rw [BitVec.add_assoc]; refine Entails.trans (step _ 8 0x968 (by omega)) (sepConj_mono_right _ ?_)
  rw [BitVec.add_assoc]; refine Entails.trans (step _ 8 0x960 (by omega)) (sepConj_mono_right _ ?_)
  rw [BitVec.add_assoc]; refine Entails.trans (step _ 24 0x948 (by omega)) (sepConj_mono_right _ ?_)
  rw [BitVec.add_assoc]; refine Entails.trans (step _ 4 0x944 (by omega)) (sepConj_mono_right _ ?_)
  rw [BitVec.add_assoc]; refine Entails.trans (step _ 4 0x940 (by omega)) (sepConj_mono_right _ ?_)
  rw [BitVec.add_assoc]; refine Entails.trans (step _ 16 0x930 (by omega)) (sepConj_mono_right _ ?_)
  rw [BitVec.add_assoc]; refine Entails.trans (step _ 8 0x928 (by omega)) (sepConj_mono_right _ ?_)
  rw [BitVec.add_assoc]; refine Entails.trans (step _ 8 0x920 (by omega)) (sepConj_mono_right _ ?_)
  rw [BitVec.add_assoc]; refine Entails.trans (step _ 8 0x918 (by omega)) (sepConj_mono_right _ ?_)
  rw [BitVec.add_assoc]; refine Entails.trans (step _ 8 0x910 (by omega)) (sepConj_mono_right _ ?_)
  rw [BitVec.add_assoc]; refine Entails.trans (step _ 8 0x908 (by omega)) (sepConj_mono_right _ ?_)
  rw [BitVec.add_assoc]; refine Entails.trans (step _ 8 0x900 (by omega)) (sepConj_mono_right _ ?_)
  rw [BitVec.add_assoc]; refine Entails.trans (step _ 2048 256 (by omega)) (sepConj_mono_right _ ?_)
  rw [BitVec.add_assoc]; exact Entails.refl _

/-- Reclaim all `qsort` frame regions back into `|==> ptsToUninit (sp1 + 0x60) 0x9a0` at exit. -/
theorem qsort_frame_reclaim (sp1 esPtr wrapAddr cmpAddr : BitVec 64)
    (elemSize limit stkLen : Nat) (leftmost wasBal : Bool) (stk : List PdqFrame)
    (hStkLen : stk.length ≤ 64) :
    (QsortConstOwn sp1 esPtr wrapAddr cmpAddr elemSize ∗
     QsortActiveOwn sp1 limit stkLen leftmost wasBal ∗
     QsortScratchOwn sp1 ∗
     QsortWorkstackOwn sp1 stk) ⊢ |==> ptsToUninit (sp1 + 0x60#64) 0x9a0 := by
  have bupd_both : ∀ {P1 Q1 P2 Q2 : SepProp},
      (P1 ⊢ |==> Q1) → (P2 ⊢ |==> Q2) → (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) := fun h1 h2 =>
    Entails.trans (sepConj_mono h1 h2)
      (Entails.trans (bupd_frame_r _ _)
        (Entails.trans (bupd_mono (bupd_frame_l _ _)) (Entails.of_eq (bupd_trans _))))
  have hUninitJoin : ∀ (a : BitVec 64) (m n : Nat), m + n ≤ 2 ^ 64 →
      (ptsToUninit a m ∗ ptsToUninit (a + BitVec.ofNat 64 m) n) ⊢ ptsToUninit a (m + n) :=
    fun a m n h => Entails.of_eq (ptsToUninit_split a m n h).symm
  have hConst : QsortConstOwn sp1 esPtr wrapAddr cmpAddr elemSize ⊢
      |==> (ptsToUninit (sp1 + 0x88#64) 8 ∗ ptsToUninit (sp1 + 0x98#64) 8 ∗
        ptsToUninit (sp1 + 0xd0#64) 8 ∗ ptsToUninit (sp1 + 0xe0#64) 32) := by
    unfold QsortConstOwn QsortCtxStructOwn
    refine Entails.trans (bupd_both (ptsToU64_bupd_uninit _ _)
      (bupd_both (ptsToU64_bupd_uninit _ _)
        (bupd_both (ptsToU64_bupd_uninit _ _)
          (bupd_both (ptsToU64_bupd_uninit _ _)
            (bupd_both (ptsToU64_bupd_uninit _ _)
              (bupd_both (ptsToU64_bupd_uninit _ _) (ptsToU64_bupd_uninit _ _))))))) (bupd_mono ?_)
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
      (by simpa [BitVec.add_assoc] using hUninitJoin (sp1 + 0xf0#64) 8 8 (by omega)))) ?_
    refine Entails.trans (sepConj_mono_right _
      (by simpa [BitVec.add_assoc] using hUninitJoin (sp1 + 0xe8#64) 8 16 (by omega))) ?_
    simpa [BitVec.add_assoc] using hUninitJoin (sp1 + 0xe0#64) 8 24 (by omega)
  have hAct : QsortActiveOwn sp1 limit stkLen leftmost wasBal ⊢
      |==> (ptsToUninit (sp1 + 0x6c#64) 4 ∗ ptsToUninit (sp1 + 0x70#64) 8 ∗
        ptsToUninit (sp1 + 0x80#64) 8 ∗ ptsToUninit (sp1 + 0xb8#64) 8) := by
    unfold QsortActiveOwn
    refine Entails.trans (bupd_both (ptsToU32_bupd_uninit _ _)
      (bupd_both (ptsToU64_bupd_uninit _ _)
        (bupd_both (ptsToU64_bupd_uninit _ _)
          (bupd_both (ptsToU32_bupd_uninit _ _) (bupd_intro _))))) (bupd_mono ?_)
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    have hJoin := hUninitJoin (sp1 + 0xb8#64) 4 4 (by omega)
    simpa [BitVec.add_assoc] using hJoin
  have hStk : QsortWorkstackOwn sp1 stk ⊢ |==> ptsToUninit (sp1 + 0x100#64) 2048 := by
    unfold QsortWorkstackOwn
    refine Entails.trans (bupd_both (pdqFramesOwn_bupd_uninit (sp1 + 0x100#64) stk (by omega))
      (bupd_intro _)) (bupd_mono ?_)
    have hSum : 32 * stk.length + 32 * (64 - stk.length) = 2048 := by omega
    rw [← hSum]
    exact hUninitJoin (sp1 + 0x100#64) (32 * stk.length) (32 * (64 - stk.length)) (by omega)
  refine Entails.trans (bupd_both hConst (bupd_both hAct (bupd_both (bupd_intro _) hStk))) (bupd_mono ?_)
  unfold QsortScratchOwn
  have join2 : ∀ (off1 : BitVec 64) (m n : Nat), m + n ≤ 2 ^ 64 →
      (ptsToUninit (sp1 + off1) m ∗ ptsToUninit (sp1 + (off1 + BitVec.ofNat 64 m)) n) ⊢
        ptsToUninit (sp1 + off1) (m + n) := fun off1 m n h => by
    rw [← BitVec.add_assoc]; exact hUninitJoin (sp1 + off1) m n h
  refine Entails.trans (Q :=
      ptsToUninit (sp1 + 0x60#64) 12 ∗
      ptsToUninit (sp1 + 0x6c#64) 4 ∗
      ptsToUninit (sp1 + 0x70#64) 8 ∗
      ptsToUninit (sp1 + 0x78#64) 8 ∗
      ptsToUninit (sp1 + 0x80#64) 8 ∗
      ptsToUninit (sp1 + 0x88#64) 8 ∗
      ptsToUninit (sp1 + 0x90#64) 8 ∗
      ptsToUninit (sp1 + 0x98#64) 8 ∗
      ptsToUninit (sp1 + 0xa0#64) 24 ∗
      ptsToUninit (sp1 + 0xb8#64) 8 ∗
      ptsToUninit (sp1 + 0xc0#64) 16 ∗
      ptsToUninit (sp1 + 0xd0#64) 8 ∗
      ptsToUninit (sp1 + 0xd8#64) 8 ∗
      ptsToUninit (sp1 + 0xe0#64) 32 ∗
      ptsToUninit (sp1 + 0x100#64) 2048 ∗
      ptsToUninit (sp1 + 0x900#64) 256) (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (join2 0x100#64 2048 256 (by omega)))))))))))))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (join2 0xe0#64 32 2304 (by omega))))))))))))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (join2 0xd8#64 8 2336 (by omega)))))))))))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (join2 0xd0#64 8 2344 (by omega))))))))))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (join2 0xc0#64 16 2352 (by omega)))))))))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (join2 0xb8#64 8 2368 (by omega))))))))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (join2 0xa0#64 24 2376 (by omega)))))))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (join2 0x98#64 8 2400 (by omega))))))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (join2 0x90#64 8 2408 (by omega)))))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (join2 0x88#64 8 2416 (by omega))))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (join2 0x80#64 8 2424 (by omega)))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (join2 0x78#64 8 2432 (by omega))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (join2 0x70#64 8 2440 (by omega)))) ?_
  refine Entails.trans (sepConj_mono_right _ (join2 0x6c#64 4 2448 (by omega))) ?_
  exact join2 0x60#64 12 2452 (by omega)

end

end VerifiedLibraries.Musl
