/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.V4.Arm64AtomBridge
public import ProofLib.Core.V4.L2.Raise
public import VerifiedLibraries.Musl.Proofs.Qsort.BodyAtom
public import VerifiedLibraries.Musl.Proofs.Qsort.CcTable

import ProofLib.Arm64.V4.Arm64Rules
import ProofLib.Arm64.V4.Arm64RulesMem
import ProofLib.Arm64.V4.Arm64RulesMemExt
import ProofLib.Arm64.V4.Arm64RulesCtrl
import ProofLib.Arm64.V5.Arm64Bridge
import ProofLib.Arm64.BV.Decode
import ProofLib.Core.V4.WP.Algebra
import ProofLib.Arm64.Effects.Hoare
import ProofLib.Arm64.IPM
import ProofLib.Arm64.Logic.ABI
import ProofLib.Arm64.Sep.Tactics

/-!
# Placement-Generic Body Bridge Core for `qsort` (`VerifiedLibraries.Musl.Proofs.Qsort.BodyBridgeCore`)

Core block-level simulation bridge transferring `qsortBodySynthAtom` Cert 1 + Cert 2 certificates
(blocks `1..259` at `[0x04, 0x10ac)`, dead exit block `260` at `0x10ac`) onto the shifted body
slice `[0x24, 0x10cc)` of `qsortCanonAtom` under `arm64L0MachineOpt false` (zero `tpidrOwn`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.Effects AtomSep.IPM
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.Arm64.V4

public section

/-! ## 1. Patched Exit Block & Decidable Layout Predicate -/

/-- Replace the dead epilogue-entry block (`260`) with `Term.ret []`. -/
@[expose] def patchExitRet (fn : V4Fn) : V4Fn :=
  { fn with blocks := fn.blocks.mapIdx fun i b =>
      if i == 260 then { b with ops := [], term := .ret [] } else b }

/-- True iff `term` stays inside body blocks `1..260` (no `ret`, tail call, switch, or block `0`). -/
@[expose] def qsortBodyTermOk (term : Term) : Bool :=
  match term with
  | .br tgt _ => decide (1 ≤ tgt ∧ tgt ≤ 260)
  | .condBr _ t _ e _ => decide (1 ≤ t ∧ t ≤ 260 ∧ 1 ≤ e ∧ e ≤ 260)
  | .unreachable => true
  | _ => false

/-- Check structural invariants on body blocks `1..259`. -/
@[expose] def qsortBodyBlocksOkAux : Nat → List Arm64AtomBlockHint → List V4Block → Bool
  | _, [], [] => true
  | idx, bh :: bhs, blk :: blks =>
      let ok :=
        if idx == 0 || idx == 260 then true
        else
          !bh.dead &&
          decide (4 ≤ bh.off ∧ bh.off ≠ 8 ∧ bh.off % 4 = 0 ∧ bh.off + 4 * bh.insnsLen ≤ 4268) &&
          decide (bh.spOff = -16) &&
          bh.freeSlots.isEmpty &&
          bh.d64Spills.isEmpty &&
          bh.undefLocs.isEmpty &&
          qsortBodyTermOk blk.term
      ok && qsortBodyBlocksOkAux (idx + 1) bhs blks
  | _, _, _ => false

/-- Decidable layout check on `(hints, fn1, fn2)` for `qsort` body soundness. -/
@[expose] def qsortBodyLayoutOk (hints : Arm64AtomHints) (fn1 fn2 : V4Fn) : Bool :=
  (fn1.cc == 0) &&
  (fn2.cc == 0) &&
  (hints.frameSize == 16) &&
  (hints.chunks == [.localAlloca 0 0, .saved, .pad 8]) &&
  hints.spills.isEmpty &&
  hints.gotRefs.isEmpty &&
  hints.gotPairs.isEmpty &&
  hints.tlsDescRefs.isEmpty &&
  hints.syms.isEmpty &&
  hints.indCalls.isEmpty &&
  hints.indCallees.isEmpty &&
  hints.jumpTables.isEmpty &&
  hints.tailAllocCallees.isEmpty &&
  hints.tailAllocIndCallees.isEmpty &&
  hints.jumpTablesExt.isEmpty &&
  (hints.callees.all fun c => c.preserveDRegs.isEmpty && (c.target != .atom qsortBodySynthId 0)) &&
  (hints.dataRefs.all fun d => d.target != .atom qsortBodySynthId 0) &&
  (hints.blocks.length == 261) &&
  (fn1.blocks.length == 261) &&
  (fn2.blocks.length == 261) &&
  (match hints.blocks[1]? with
   | some bh1 =>
       (bh1.off == 4) &&
       !bh1.dead &&
       decide (bh1.spOff = -16) &&
       arm64LocMapEq bh1.entryLocs (@LocMap.ofParams Arm64Loc arm64LocDecEq qsortBodyCc.argLocs) &&
       arm64SavedMapEq bh1.saved (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp qsortBodyCc) &&
       SavedLocState.beq bh1.retState (.spilled (-16) .w64) &&
       bh1.freeSlots.isEmpty &&
       bh1.d64Spills.isEmpty
   | none => false) &&
  (match hints.blocks[260]?, fn1.blocks[260]?, fn2.blocks[260]? with
   | some bh260, some b1, some b2 =>
       (bh260.off == 4268) &&
       bh260.dead &&
       decide (bh260.spOff = -16) &&
       arm64SavedMapEq bh260.saved (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp qsortBodyCc) &&
       SavedLocState.beq bh260.retState (.spilled (-16) .w64) &&
       bh260.freeSlots.isEmpty &&
       bh260.d64Spills.isEmpty &&
       b1.params.isEmpty && b1.ops.isEmpty && (b1.term == .unreachable) &&
       b2.params.isEmpty && b2.ops.isEmpty && (b2.term == .unreachable)
   | _, _, _ => false) &&
  qsortBodyBlocksOkAux 0 hints.blocks fn1.blocks

/-- Frame-state compatibility invariant threaded across `qsort` body execution and calls. -/
@[expose] def BodyFsCompat (rbBody : MachineRegs) (sp1 fakeRet : BitVec 64)
    (fs : FrameState Arm64Loc) : Prop :=
  fs.entrySp = sp1 + 0x10#64 ∧
  fs.spOffset = 0 ∧
  fs.ab = (fun _ => sp1) ∧
  fs.retAddr = fakeRet ∧
  (∀ l : Arm64Loc, (fs.savedPreserved l).ty = l.ty) ∧
  fs.savedPreserved .x29 = .int .w64 rbBody.x29 ∧
  (∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 →
    (fs.savedPreserved (.v n)).as128.truncate 64 =
      (rbBody.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64)

end

/-! ## 2. `patchExitRet` L2 Refinement Preservation -/

private theorem beqList_mapIdx_replace {α : Type} (eq : α → α → Bool)
    (xs ys : List α) (f g : Nat → α → α) (k : Nat)
    (hBeq : beqList eq xs ys = true)
    (hSame : ∀ i x y, eq x y = true → eq (f i x) (g i y) = true) :
    beqList eq (xs.mapIdx fun i x => f (k + i) x) (ys.mapIdx fun i y => g (k + i) y) = true := by
  induction xs generalizing ys k with
  | nil =>
      cases ys with
      | nil => rfl
      | cons _ _ => simp [beqList] at hBeq
  | cons x xs ih =>
      cases ys with
      | nil => simp [beqList] at hBeq
      | cons y ys =>
          simp only [beqList, Bool.and_eq_true] at hBeq
          simp only [List.mapIdx_cons, beqList, Bool.and_eq_true]
          refine ⟨hSame k x y hBeq.1, ?_⟩
          have hStep := ih ys (k + 1) hBeq.2
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hStep

private theorem raiseBlock_empty_ret :
    raiseBlock .erased (L2Hints.canonical .erased) { params := [], ops := [], term := .ret [] } =
      { params := [], ops := [], term := .ret [] } := by
  decide

private theorem beqV4Block_empty_ret :
    beqV4Block { params := [], ops := [], term := .ret [] }
      { params := [], ops := [], term := .ret [] } = true := by
  decide

private theorem mapIdx_map_comm {α β : Type} (xs : List α) (f : α → β) (g : Nat → α → α)
    (h : Nat → β → β) (k : Nat)
    (hComm : ∀ i x, f (g i x) = h i (f x)) :
    (xs.mapIdx fun i x => g (k + i) x).map f = (xs.map f).mapIdx fun i y => h (k + i) y := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.mapIdx_cons, List.map_cons, Nat.add_zero, hComm k x]
      congr 1
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (k + 1)

public theorem patchExitRet_refines_term
    {ctx : SepProp} [SepPersistent ctx]
    (fn1 fn2 : V4Fn)
    (hCert2 : L2.checkRaise .erased fn1 (L2.L2Hints.canonical .erased) fn2 = true)
    (hB1 : fn1.blocks[260]? = some { params := [], ops := [], term := .unreachable })
    (hB2 : fn2.blocks[260]? = some { params := [], ops := [], term := .unreachable }) :
    FnRefinesTerm arm64V4Arch .erased ctx ‹SepPersistent ctx›
      (patchExitRet fn2) (patchExitRet fn1) := by
  have hCheck : L2.checkRaise .erased (patchExitRet fn1) (L2.L2Hints.canonical .erased) (patchExitRet fn2) = true := by
    unfold L2.checkRaise at hCert2
    have hRo : (L2Hints.canonical .erased).rodata = [] ∨ fnHasSyscall fn1 = false := Or.inl rfl
    have hRo' : (L2Hints.canonical .erased).rodata = [] ∨ fnHasSyscall (patchExitRet fn1) = false := Or.inl rfl
    have hMeta := raiseFn_meta .erased fn1 (L2Hints.canonical .erased)
    have hBlksEq := raiseFn_blocks_eq_map .erased fn1 (L2Hints.canonical .erased) hRo
    unfold beqV4Fn at hCert2
    rw [hMeta.1, hMeta.2.1, hMeta.2.2, hBlksEq] at hCert2
    simp only [Bool.and_eq_true] at hCert2
    rcases hCert2 with ⟨⟨⟨hCc, hEnt⟩, hAll⟩, hBlks⟩
    apply checkRaise_of_block_eq .erased (patchExitRet fn1) (L2Hints.canonical .erased) (patchExitRet fn2) hRo'
    · simp only [patchExitRet, Bool.and_eq_true]
      exact ⟨⟨hCc, hEnt⟩, hAll⟩
    · dsimp only [patchExitRet]
      have hPat1 : (fn1.blocks.mapIdx fun i b =>
            if i == 260 then { b with ops := [], term := .ret [] } else b) =
          (fn1.blocks.mapIdx fun i b =>
            if i == 260 then { params := [], ops := [], term := .ret [] } else b) := by
        apply List.ext_getElem?
        intro i
        simp only [List.getElem?_mapIdx]
        by_cases hi : i = 260
        · subst hi; simp [hB1]
        · simp [hi]
      have hPat2 : (fn2.blocks.mapIdx fun i b =>
            if i == 260 then { b with ops := [], term := .ret [] } else b) =
          (fn2.blocks.mapIdx fun i b =>
            if i == 260 then { params := [], ops := [], term := .ret [] } else b) := by
        apply List.ext_getElem?
        intro i
        simp only [List.getElem?_mapIdx]
        by_cases hi : i = 260
        · subst hi; simp [hB2]
        · simp [hi]
      rw [hPat1, hPat2]
      have hComm :
          (fn1.blocks.mapIdx fun i b =>
              if i == 260 then { params := [], ops := [], term := .ret [] } else b).map
            (raiseBlock .erased (L2Hints.canonical .erased)) =
          (fn1.blocks.map (raiseBlock .erased (L2Hints.canonical .erased))).mapIdx fun i b =>
            if i == 260 then { params := [], ops := [], term := .ret [] } else b := by
        have hc := mapIdx_map_comm fn1.blocks (raiseBlock .erased (L2Hints.canonical .erased))
          (fun i b => if i == 260 then { params := [], ops := [], term := .ret [] } else b)
          (fun i b => if i == 260 then { params := [], ops := [], term := .ret [] } else b)
          0 (fun i x => by
            by_cases hi : i = 260
            · subst hi; simp [raiseBlock_empty_ret]
            · simp [hi])
        simpa using hc
      rw [hComm]
      have hRep := beqList_mapIdx_replace beqV4Block
        (fn1.blocks.map (raiseBlock .erased (L2Hints.canonical .erased))) fn2.blocks
        (fun i b => if i == 260 then { params := [], ops := [], term := .ret [] } else b)
        (fun i b => if i == 260 then { params := [], ops := [], term := .ret [] } else b)
        0 hBlks (fun i x y hxy => by
          by_cases hi : i = 260
          · subst hi; simp [beqV4Block_empty_ret]
          · simp [hi, hxy])
      simpa using hRep
  exact checkRaise_sound_term arm64V4Arch .erased ctx ‹SepPersistent ctx›
    (patchExitRet fn1) (patchExitRet fn2) (L2Hints.canonical .erased)
    (fun _ _ h => by cases h)
    (by intro _ _ h; simp [rawTableLookup, L2Hints.canonical] at h) hCheck

/-! ## 3. Layout Extraction & `qsortBodySynthAtom` ↔ `qsortCanonAtom` Correspondence -/

public theorem qsortBodyBlocksOkAux_getElem? :
    ∀ (idx : Nat) (bhs : List Arm64AtomBlockHint) (blks : List V4Block)
      (k : Nat) (bh : Arm64AtomBlockHint) (blk : V4Block),
      qsortBodyBlocksOkAux idx bhs blks = true →
      bhs[k]? = some bh → blks[k]? = some blk →
      idx + k ≠ 0 → idx + k ≠ 260 →
      bh.dead = false ∧
      4 ≤ bh.off ∧ bh.off ≠ 8 ∧ bh.off % 4 = 0 ∧ bh.off + 4 * bh.insnsLen ≤ 4268 ∧
      bh.spOff = -16 ∧ bh.freeSlots = [] ∧ bh.d64Spills = [] ∧ bh.undefLocs = [] ∧
      qsortBodyTermOk blk.term = true
  | _, [], [], _, _, _, _, h1, _, _, _ => by simp at h1
  | idx, bh0 :: bhs, blk0 :: blks, 0, bh, blk, hOk, h1, h2, hNe0, hNe260 => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
      subst h1; subst h2
      simp only [qsortBodyBlocksOkAux, Bool.and_eq_true] at hOk
      have hCond : (idx == 0 || idx == 260) = false := by
        simp [Nat.add_zero] at hNe0 hNe260
        simp [hNe0, hNe260]
      have hHead := hOk.1
      rw [hCond] at hHead
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, List.isEmpty_iff] at hHead
      rcases hHead with ⟨⟨⟨⟨⟨⟨hDead, ⟨hGe4, hNe8, hMod4, hEnd⟩⟩, hSp⟩, hFree⟩, hD64⟩, hUndef⟩, hTerm⟩
      exact ⟨hDead, hGe4, hNe8, hMod4, hEnd, hSp, hFree, hD64, hUndef, hTerm⟩
  | idx, _ :: bhs, _ :: blks, k + 1, bh, blk, hOk, h1, h2, hNe0, hNe260 => by
      simp only [qsortBodyBlocksOkAux, Bool.and_eq_true] at hOk
      simp only [List.getElem?_cons_succ] at h1 h2
      exact qsortBodyBlocksOkAux_getElem? (idx + 1) bhs blks k bh blk hOk.2 h1 h2
        (by omega) (by omega)
  | _, [], _ :: _, _, _, _, hOk, _, _, _, _ => by simp [qsortBodyBlocksOkAux] at hOk
  | _, _ :: _, [], _, _, _, hOk, _, _, _, _ => by simp [qsortBodyBlocksOkAux] at hOk

public theorem checkArm64AtomBlocksAux_getElem?
    (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (mcfg0 : MachCFG Instr) (initFreeSlots : List Int) :
    ∀ (bhs : List Arm64AtomBlockHint) (blks : List V4Block)
      (k : Nat) (bh : Arm64AtomBlockHint) (blk : V4Block),
      checkArm64AtomBlocksAux atom ccTable cc hints mcfg0 initFreeSlots bhs blks = true →
      bhs[k]? = some bh → blks[k]? = some blk →
      checkArm64AtomBlock atom ccTable cc hints mcfg0 initFreeSlots bh blk = true
  | [], [], _, _, _, _, h1, _ => by simp at h1
  | bh0 :: bhs, blk0 :: blks, 0, bh, blk, hOk, h1, h2 => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
      subst h1; subst h2
      simp only [checkArm64AtomBlocksAux, Bool.and_eq_true] at hOk
      exact hOk.1
  | _ :: bhs, _ :: blks, k + 1, bh, blk, hOk, h1, h2 => by
      simp only [checkArm64AtomBlocksAux, Bool.and_eq_true] at hOk
      simp only [List.getElem?_cons_succ] at h1 h2
      exact checkArm64AtomBlocksAux_getElem? atom ccTable cc hints mcfg0 initFreeSlots
        bhs blks k bh blk hOk.2 h1 h2
  | [], _ :: _, _, _, _, hOk, _, _ => by simp [checkArm64AtomBlocksAux] at hOk
  | _ :: _, [], _, _, _, hOk, _, _ => by simp [checkArm64AtomBlocksAux] at hOk

private theorem qsortCanonAtom_bytes_length : qsortCanonAtom.bytes.length = 4332 := by
  decide +kernel

private theorem qsortBody_word32_eq {off : Nat} (hGe4 : 4 ≤ off) :
    word32OfBytesLE qsortBodySynthAtom.bytes off =
      word32OfBytesLE qsortCanonAtom.bytes (off + 0x20) := by
  have hGet : ∀ k, qsortBodySynthAtom.bytes.getD (off + k) 0#8 =
      qsortCanonAtom.bytes.getD (off + 0x20 + k) 0#8 := by
    intro k
    have hDrop := congrArg (fun l => l.getD (off - 4 + k) 0#8) qsortBodySynthAtom_bytes_drop4
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop] at hDrop
    have h1 : 4 + (off - 4 + k) = off + k := by omega
    have h2 : 0x24 + (off - 4 + k) = off + 0x20 + k := by omega
    rw [h1, h2] at hDrop
    simpa only [List.getD_eq_getElem?_getD] using hDrop
  unfold word32OfBytesLE
  have h0 := hGet 0; have h1 := hGet 1; have h2 := hGet 2; have h3 := hGet 3
  simp only [Nat.add_zero] at h0
  rw [h0, h1, h2, h3]

private theorem qsortBodySynthAtom_relocs :
    qsortBodySynthAtom.relocs = [
      { offset := 0x4, kind := .adrpHi21, target := .atom qsortWrapCanonId 0, addend := 0 },
      { offset := 0x8, kind := .addLo12, target := .atom qsortWrapCanonId 0, addend := 0 },
      { offset := 0x578, kind := .call26, target := .atom breakPatternsCanonId 0, addend := 0 },
      { offset := 0xc74, kind := .call26, target := .atom partialInsertionSortCanonId 0, addend := 0 }
    ] := rfl

private theorem qsortCanonAtom_relocs :
    qsortCanonAtom.relocs = [
      { offset := 0x24, kind := .adrpHi21, target := .atom qsortWrapCanonId 0, addend := 0 },
      { offset := 0x28, kind := .addLo12, target := .atom qsortWrapCanonId 0, addend := 0 },
      { offset := 0x598, kind := .call26, target := .atom breakPatternsCanonId 0, addend := 0 },
      { offset := 0xc94, kind := .call26, target := .atom partialInsertionSortCanonId 0, addend := 0 }
    ] := rfl

private theorem qsortBody_reloc_none {off : Nat}
    (hNone : relocSiteAt qsortBodySynthAtom.relocs off = none) :
    relocSiteAt qsortCanonAtom.relocs (off + 0x20) = none := by
  unfold relocSiteAt at hNone ⊢
  rw [qsortBodySynthAtom_relocs] at hNone
  rw [qsortCanonAtom_relocs]
  have hne1 : off ≠ 0x4 := fun h => by subst h; simp at hNone
  have hne2 : off ≠ 0x8 := fun h => by subst h; simp at hNone
  have hne3 : off ≠ 0x578 := fun h => by subst h; simp at hNone
  have hne4 : off ≠ 0xc74 := fun h => by subst h; simp at hNone
  have hb1 : (0x24 == off + 0x20) = false := beq_false_of_ne (by omega)
  have hb2 : (0x28 == off + 0x20) = false := beq_false_of_ne (by omega)
  have hb3 : (0x598 == off + 0x20) = false := beq_false_of_ne (by omega)
  have hb4 : (0xc94 == off + 0x20) = false := beq_false_of_ne (by omega)
  simp [List.find?_nil, hb1, hb2, hb3, hb4]

private theorem qsortBody_reloc_some {off : Nat} {r : RelocSite}
    (hSome : relocSiteAt qsortBodySynthAtom.relocs off = some r) :
    (off = 0x4 ∧ r = { offset := 0x4, kind := .adrpHi21, target := .atom qsortWrapCanonId 0, addend := 0 }) ∨
    (off = 0x8 ∧ r = { offset := 0x8, kind := .addLo12, target := .atom qsortWrapCanonId 0, addend := 0 }) ∨
    (off = 0x578 ∧ r = { offset := 0x578, kind := .call26, target := .atom breakPatternsCanonId 0, addend := 0 }) ∨
    (off = 0xc74 ∧ r = { offset := 0xc74, kind := .call26, target := .atom partialInsertionSortCanonId 0, addend := 0 }) := by
  unfold relocSiteAt at hSome
  rw [qsortBodySynthAtom_relocs] at hSome
  simp only [List.find?_cons, List.find?_nil] at hSome
  by_cases h1 : off = 0x4
  · subst h1; simp only [beq_self_eq_true, Option.some.injEq] at hSome
    exact Or.inl ⟨rfl, hSome.symm⟩
  · have hb1 : (0x4 == off) = false := beq_false_of_ne (Ne.symm h1)
    rw [hb1] at hSome; dsimp only at hSome
    by_cases h2 : off = 0x8
    · subst h2; simp only [beq_self_eq_true, Option.some.injEq] at hSome
      exact Or.inr (Or.inl ⟨rfl, hSome.symm⟩)
    · have hb2 : (0x8 == off) = false := beq_false_of_ne (Ne.symm h2)
      rw [hb2] at hSome; dsimp only at hSome
      by_cases h3 : off = 0x578
      · subst h3; simp only [beq_self_eq_true, Option.some.injEq] at hSome
        exact Or.inr (Or.inr (Or.inl ⟨rfl, hSome.symm⟩))
      · have hb3 : (0x578 == off) = false := beq_false_of_ne (Ne.symm h3)
        rw [hb3] at hSome; dsimp only at hSome
        by_cases h4 : off = 0xc74
        · subst h4; simp only [beq_self_eq_true, Option.some.injEq] at hSome
          exact Or.inr (Or.inr (Or.inr ⟨rfl, hSome.symm⟩))
        · have hb4 : (0xc74 == off) = false := beq_false_of_ne (Ne.symm h4)
          rw [hb4] at hSome; cases hSome

/-- True iff `insn` is not a SIMD load/store instruction (`D64` spill/reload), stack-probe loop header,
    SP-based flag-setting ALU op, or Go multi-insn / frame-pointer setup instruction. -/
private def qsortBodyNoSimdInsn (insn : Instr) : Bool :=
  match insn with
  | .stpSimd _ _ _ _ | .ldpSimd _ _ _ _ | .strSimd _ _ _ | .ldrSimd _ _ _ => false
  | .addSubImm .W64 .SUB (.gpr _) .sp _ true => false
  | .addSubImm .W64 .SUB (.gpr 29#5) .sp _ _ => false
  | .addSubImm .W64 .SUB (.gpr 20#5) .sp _ _ => false
  | .moveWide .W64 .MOVZ (.gpr 27#5) _ _ => false
  | .addSubImm .W64 op _ .sp _ _ => !op.setsFlags
  | .addSubExt .W64 op _ .sp _ _ _ => !op.setsFlags
  | _ => true

private def checkQsortBodyNoSimdAux : Nat → Nat → List (BitVec 8) → Bool
  | 0, _, _ => true
  | n + 1, curOff, b0 :: b1 :: b2 :: b3 :: rest =>
      let ok :=
        if (relocSiteAt qsortBodySynthAtom.relocs curOff).isSome then true
        else
          match _root_.Arm64.decode (b3 ++ b2 ++ b1 ++ b0) with
          | some insn => qsortBodyNoSimdInsn insn
          | none => false
      ok && checkQsortBodyNoSimdAux n (curOff + 4) rest
  | _ + 1, _, _ => false

private theorem qsortBody_noSimd_check :
    checkQsortBodyNoSimdAux 1066 4 (qsortBodySynthAtom.bytes.drop 4) = true := by
  decide +kernel

private theorem checkQsortBodyNoSimdAux_getElem :
    ∀ (count curOff : Nat) (rem : List (BitVec 8)) (k : Nat),
      rem = qsortBodySynthAtom.bytes.drop curOff →
      checkQsortBodyNoSimdAux count curOff rem = true →
      k < count →
      relocSiteAt qsortBodySynthAtom.relocs (curOff + 4 * k) = none →
      ∀ insn, _root_.Arm64.decode (word32OfBytesLE qsortBodySynthAtom.bytes (curOff + 4 * k)) = some insn →
        qsortBodyNoSimdInsn insn = true
  | 0, _, _, _, _, _, hk, _, _, _ => by omega
  | n + 1, curOff, rem, 0, hRem, hOk, _, hRel, insn, hDec => by
      cases rem with
      | nil => simp [checkQsortBodyNoSimdAux] at hOk
      | cons b0 r1 => cases r1 with
        | nil => simp [checkQsortBodyNoSimdAux] at hOk
        | cons b1 r2 => cases r2 with
          | nil => simp [checkQsortBodyNoSimdAux] at hOk
          | cons b2 r3 => cases r3 with
            | nil => simp [checkQsortBodyNoSimdAux] at hOk
            | cons b3 rest =>
                simp only [checkQsortBodyNoSimdAux, Bool.and_eq_true] at hOk
                simp only [Nat.mul_zero, Nat.add_zero] at hRel hDec
                have hw : word32OfBytesLE qsortBodySynthAtom.bytes curOff = b3 ++ b2 ++ b1 ++ b0 := by
                  have hget : ∀ j, qsortBodySynthAtom.bytes.getD (curOff + j) 0#8 =
                      (qsortBodySynthAtom.bytes.drop curOff).getD j 0#8 := by
                    intro j; simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
                  unfold word32OfBytesLE
                  have h0 := hget 0; have h1 := hget 1; have h2 := hget 2; have h3 := hget 3
                  simp only [Nat.add_zero] at h0
                  rw [← hRem] at h0 h1 h2 h3
                  simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2 h3
                  rw [h0, h1, h2, h3]
                rw [hw] at hDec
                have hHead := hOk.1
                simp only [hRel, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hDec] at hHead
                exact hHead
  | n + 1, curOff, rem, k + 1, hRem, hOk, hk, hRel, insn, hDec => by
      cases rem with
      | nil => simp [checkQsortBodyNoSimdAux] at hOk
      | cons b0 r1 => cases r1 with
        | nil => simp [checkQsortBodyNoSimdAux] at hOk
        | cons b1 r2 => cases r2 with
          | nil => simp [checkQsortBodyNoSimdAux] at hOk
          | cons b2 r3 => cases r3 with
            | nil => simp [checkQsortBodyNoSimdAux] at hOk
            | cons b3 rest =>
                simp only [checkQsortBodyNoSimdAux, Bool.and_eq_true] at hOk
                have hRem' : rest = qsortBodySynthAtom.bytes.drop (curOff + 4) := by
                  have h1 := congrArg (List.drop 4) hRem
                  simpa [List.drop_drop, Nat.add_comm] using h1
                have hOff : curOff + 4 + 4 * k = curOff + 4 * (k + 1) := by omega
                rw [← hOff] at hRel hDec
                exact checkQsortBodyNoSimdAux_getElem n (curOff + 4) rest k hRem' hOk.2
                  (by omega) hRel insn hDec

private theorem qsortBody_noSimd_at {off : Nat} {insn : Instr}
    (hGe4 : 4 ≤ off) (hLt : off < 4268) (hMod : off % 4 = 0)
    (hRel : relocSiteAt qsortBodySynthAtom.relocs off = none)
    (hDec : _root_.Arm64.decode (word32OfBytesLE qsortBodySynthAtom.bytes off) = some insn) :
    qsortBodyNoSimdInsn insn = true := by
  have hk : (off - 4) / 4 < 1066 := by omega
  have hEq : 4 + 4 * ((off - 4) / 4) = off := by omega
  rw [← hEq] at hRel hDec
  exact checkQsortBodyNoSimdAux_getElem 1066 4 (qsortBodySynthAtom.bytes.drop 4)
    ((off - 4) / 4) rfl qsortBody_noSimd_check hk hRel insn hDec

/-! ## 4. Shared Micro-Helpers (`mcfgOfBase`, `CodeAtomLoaded`, `FsCompat`) -/

private theorem mcfgOfBase_getElem? (base : BitVec 64) (entry : BlockId)
    (blocks : List Arm64AtomBlockHint) (tgt : BlockId) :
    (mcfgOfBase base entry blocks).blocks[tgt]? =
      (blocks[tgt]?).map (fun h => { addr := base + BitVec.ofNat 64 h.off, insns := [], staticPcs := [] }) := by
  simp [mcfgOfBase]

private theorem checkBranchTarget_shiftBase (base : BitVec 64) (entry : BlockId)
    (blocks : List Arm64AtomBlockHint)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (locMap : LocMap Arm64Loc) (st : Arm64StepState) (expectedOff : BitVec 64)
    (tgt : BlockId) (argVars : List VarId)
    (h : checkBranchTarget (mcfgOfBase 0#64 entry blocks) entryLocs blkSpOff blkSaved blkRetState
      locMap st expectedOff tgt argVars = true) :
    checkBranchTarget (mcfgOfBase base entry blocks) entryLocs blkSpOff blkSaved blkRetState
      locMap st (base + expectedOff) tgt argVars = true := by
  simp only [checkBranchTarget, mcfgOfBase_getElem?] at h ⊢
  cases hGet : blocks[tgt]? with
  | none => rw [hGet] at h; simp at h
  | some bh =>
      rw [hGet] at h
      simp only [Option.map_some, BitVec.zero_add, Bool.and_eq_true, beq_iff_eq] at h ⊢
      refine ⟨⟨⟨⟨?_, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
      rw [h.1.1.1.1]

private theorem checkArm64Fallthrough_shiftBase (base : BitVec 64) (entry : BlockId)
    (blocks : List Arm64AtomBlockHint)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (nextOff : BitVec 64) (st : Arm64StepState) (ops : List Op) (term : Term)
    (h : checkArm64Fallthrough (mcfgOfBase 0#64 entry blocks) entryLocs blkSpOff blkSaved blkRetState
      nextOff st ops term = true) :
    checkArm64Fallthrough (mcfgOfBase base entry blocks) entryLocs blkSpOff blkSaved blkRetState
      (base + nextOff) st ops term = true := by
  cases term with
  | br tgt args =>
      simp only [checkArm64Fallthrough] at h ⊢
      cases hU : checkFallthroughUndefLocMap (entryLocs tgt) args.reverse st.locMap ops with
      | none => simp only [hU] at h; cases h
      | some locMap' =>
          simp only [hU] at h ⊢
          exact checkBranchTarget_shiftBase base entry blocks entryLocs blkSpOff blkSaved blkRetState
            locMap' st nextOff tgt args h
  | unreachable => exact h
  | _ => simp [checkArm64Fallthrough] at h

private theorem checkArm64Term_shiftBase (base : BitVec 64) (entry : BlockId)
    (blocks : List Arm64AtomBlockHint) (cc : CallConv Arm64Loc)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (offBv : BitVec 64) (insn : Instr) (st : Arm64StepState) (ops : List Op) (term : Term)
    (hTermOk : qsortBodyTermOk term = true)
    (h : checkArm64Term cc (mcfgOfBase 0#64 entry blocks) entryLocs blkSpOff blkSaved blkRetState
      offBv insn st ops term = true) :
    checkArm64Term cc (mcfgOfBase base entry blocks) entryLocs blkSpOff blkSaved blkRetState
      (base + offBv) insn st ops term = true := by
  cases term with
  | unreachable =>
      cases insn with
      | system isHalt imm =>
          cases isHalt with
          | true => cases ops <;> exact h
          | false =>
              by_cases himm : imm = 0#16
              · subst himm; cases ops <;> exact h
              · cases ops with
                | nil => exact h
                | cons _ _ => simp [checkArm64Term, himm] at h
      | _ => cases ops <;> exact h
  | ret _ | tailCall _ _ _ | tailCallInd _ _ _ | switch _ _ _ =>
      simp [qsortBodyTermOk] at hTermOk
  | br tgt argVars =>
      cases ops with
      | cons _ _ =>
          cases insn with
          | system isHalt _ => cases isHalt <;> simp [checkArm64Term] at h ⊢
          | _ => exact h
      | nil =>
          cases insn with
          | b offset =>
              simp only [checkArm64Term] at h ⊢
              rw [BitVec.add_assoc]
              exact checkBranchTarget_shiftBase base entry blocks entryLocs blkSpOff blkSaved blkRetState
                st.locMap st (offBv + offset) tgt argVars h
          | system isHalt _ => cases isHalt <;> simp [checkArm64Term] at h ⊢
          | _ => simp [checkArm64Term] at h
  | condBr cVar tBlk tArgs fBlk fArgs =>
      cases insn with
      | bCond cond offset =>
          simp only [checkArm64Term] at h ⊢
          cases hOps : arm64CondOps cond st.locMap with
          | none => rw [hOps] at h; cases h
          | some res =>
              rw [hOps] at h
              simp only [Bool.and_eq_true] at h ⊢
              refine ⟨⟨⟨h.1.1.1, h.1.1.2⟩, ?_⟩, ?_⟩
              · rw [BitVec.add_assoc]
                exact checkBranchTarget_shiftBase base entry blocks entryLocs blkSpOff blkSaved blkRetState
                  _ st _ tBlk tArgs h.1.2
              · rw [BitVec.add_assoc]
                exact checkBranchTarget_shiftBase base entry blocks entryLocs blkSpOff blkSaved blkRetState
                  _ st _ fBlk fArgs h.2
      | cbz w isNonZero rt offset =>
          simp only [checkArm64Term] at h ⊢
          cases hOps : arm64CbzOps w isNonZero rt st.locMap with
          | none => rw [hOps] at h; cases h
          | some res =>
              rw [hOps] at h
              simp only [Bool.and_eq_true] at h ⊢
              refine ⟨⟨⟨h.1.1.1, h.1.1.2⟩, ?_⟩, ?_⟩
              · rw [BitVec.add_assoc]
                exact checkBranchTarget_shiftBase base entry blocks entryLocs blkSpOff blkSaved blkRetState
                  _ st _ tBlk tArgs h.1.2
              · rw [BitVec.add_assoc]
                exact checkBranchTarget_shiftBase base entry blocks entryLocs blkSpOff blkSaved blkRetState
                  _ st _ fBlk fArgs h.2
      | tbz _w isNonZero rt bitPos offset =>
          simp only [checkArm64Term] at h ⊢
          cases hOps : arm64TbzOps isNonZero rt bitPos st.locMap with
          | none => rw [hOps] at h; cases h
          | some res =>
              rw [hOps] at h
              simp only [Bool.and_eq_true] at h ⊢
              refine ⟨⟨⟨h.1.1.1, h.1.1.2⟩, ?_⟩, ?_⟩
              · rw [BitVec.add_assoc]
                exact checkBranchTarget_shiftBase base entry blocks entryLocs blkSpOff blkSaved blkRetState
                  _ st _ tBlk tArgs h.1.2
              · rw [BitVec.add_assoc]
                exact checkBranchTarget_shiftBase base entry blocks entryLocs blkSpOff blkSaved blkRetState
                  _ st _ fBlk fArgs h.2
      | system isHalt _ => cases isHalt <;> simp [checkArm64Term] at h ⊢
      | _ => simp [checkArm64Term] at h

private theorem bodyBase_add_off (base : BitVec 64) (off : Nat) :
    (base + 0x20#64) + BitVec.ofNat 64 off = base + BitVec.ofNat 64 (off + 0x20) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [Nat.add_comm]

private theorem body_decodedAt_noReloc {pl : LinkPlacement} {ctx : SepProp}
    {off : Nat} {insn : Instr}
    (hCode : ctx ⊢ CodeAtomLoaded qsortCanonAtom pl)
    (hGe4 : 4 ≤ off) (hBound : off + 4 ≤ 4268) (hMod : off % 4 = 0)
    (hNone : relocSiteAt qsortBodySynthAtom.relocs off = none)
    (hDec : _root_.Arm64.decode (word32OfBytesLE qsortBodySynthAtom.bytes off) = some insn)
    (hNotSvc : insn = .system false 0#16 → False) :
    ctx ⊢ arm64DecodedAt ((pl.atomAddr qsortCanonId + 0x20#64) + BitVec.ofNat 64 off) insn := by
  rw [bodyBase_add_off]
  have hNoneC : relocSiteAt qsortCanonAtom.relocs (off + 0x20) = none := qsortBody_reloc_none hNone
  have hDecC : _root_.Arm64.decode (word32OfBytesLE qsortCanonAtom.bytes (off + 0x20)) = some insn := by
    rw [← qsortBody_word32_eq hGe4]; exact hDec
  have hWord := codeAtomLoaded_word_noReloc (atom := qsortCanonAtom) (pl := pl) (off := off + 0x20)
    (by omega) (by rw [qsortCanonAtom_bytes_length]; omega) hNoneC (by decide)
  refine Entails.trans hCode (Entails.trans hWord ?_)
  refine pure_sepConj_elim_left fun hPcAl => ?_
  unfold arm64DecodedAt
  refine Entails.trans ?_ (sepExists_intro _ (word32OfBytesLE qsortCanonAtom.bytes (off + 0x20)))
  exact pure_sepConj_intro_left ⟨hPcAl, hDecC, fun h => False.elim (hNotSvc h)⟩ Entails.rfl

private theorem findArm64MemExtInsnSplit_sound (cc : CallConv Arm64Loc)
    (localBaseOff? : Option Int) (insn : Instr) (st st' : Arm64StepState)
    (ops ops1 ops2 : List Op)
    (h : findArm64MemExtInsnSplit cc localBaseOff? insn st ops = some (st', ops1, ops2)) :
    checkArm64MemExtInsn cc localBaseOff? insn st ops1 = some st' ∧ ops1 ++ ops2 = ops := by
  have hAux : ∀ (revPref rest : List Op),
      findArm64MemExtInsnSplitAux cc localBaseOff? insn st revPref rest = some (st', ops1, ops2) →
      checkArm64MemExtInsn cc localBaseOff? insn st ops1 = some st' ∧
        ops1 ++ ops2 = revPref.reverse ++ rest := by
    intro revPref rest
    induction rest generalizing revPref with
    | nil =>
        intro h1; unfold findArm64MemExtInsnSplitAux at h1; dsimp only at h1
        cases hc : checkArm64MemExtInsn cc localBaseOff? insn st revPref.reverse with
        | none => rw [hc] at h1; cases h1
        | some st0 =>
            rw [hc] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1
            rcases h1 with ⟨rfl, rfl, rfl⟩; exact ⟨hc, by simp⟩
    | cons o rs ih =>
        intro h1; unfold findArm64MemExtInsnSplitAux at h1; dsimp only at h1
        cases hc : checkArm64MemExtInsn cc localBaseOff? insn st revPref.reverse with
        | some st0 =>
            rw [hc] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1
            rcases h1 with ⟨rfl, rfl, rfl⟩; exact ⟨hc, rfl⟩
        | none =>
            rw [hc] at h1
            have ⟨hC, hEq⟩ := ih (o :: revPref) h1
            exact ⟨hC, by simpa [List.append_assoc] using hEq⟩
  unfold findArm64MemExtInsnSplit at h
  simpa using hAux [] ops h

private theorem findArm64StxrInsnSplit_sound (cc : CallConv Arm64Loc)
    (insn : Instr) (st st' : Arm64StepState) (ops ops1 ops2 : List Op)
    (h : findArm64StxrInsnSplit cc insn st ops = some (st', ops1, ops2)) :
    checkArm64StxrInsn .erased cc insn st ops1 = some st' ∧ ops1 ++ ops2 = ops := by
  have hAux : ∀ (revPref rest : List Op),
      findArm64StxrInsnSplitAux cc insn st revPref rest = some (st', ops1, ops2) →
      checkArm64StxrInsn .erased cc insn st ops1 = some st' ∧
        ops1 ++ ops2 = revPref.reverse ++ rest := by
    intro revPref rest
    induction rest generalizing revPref with
    | nil =>
        intro h1; unfold findArm64StxrInsnSplitAux at h1; dsimp only at h1
        cases hc : checkArm64StxrInsn .erased cc insn st revPref.reverse with
        | none => rw [hc] at h1; cases h1
        | some st0 =>
            rw [hc] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1
            rcases h1 with ⟨rfl, rfl, rfl⟩; exact ⟨hc, by simp⟩
    | cons o rs ih =>
        intro h1; unfold findArm64StxrInsnSplitAux at h1; dsimp only at h1
        cases hc : checkArm64StxrInsn .erased cc insn st revPref.reverse with
        | some st0 =>
            rw [hc] at h1; simp only [Option.some.injEq, Prod.mk.injEq] at h1
            rcases h1 with ⟨rfl, rfl, rfl⟩; exact ⟨hc, rfl⟩
        | none =>
            rw [hc] at h1
            have ⟨hC, hEq⟩ := ih (o :: revPref) h1
            exact ⟨hC, by simpa [List.append_assoc] using hEq⟩
  cases insn with
  | stxr _ _ _ _ _ =>
      unfold findArm64StxrInsnSplit at h
      simpa using hAux [] ops h
  | _ => simp [findArm64StxrInsnSplit] at h

private theorem v4_sepConj (P Q : SepProp) : arm64V4Arch.logic.sepConj P Q = (P ∗ Q) := rfl
private theorem v4_pure (φ : Prop) : arm64V4Arch.logic.pure φ = ⌜φ⌝ := rfl
private theorem v4_pers (P : SepProp) : arm64V4Arch.logic.pers P = □ P := rfl
private theorem v4_ptsTo (a : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    arm64V4Arch.logic.ptsTo a dq bs = ptsTo a dq bs := rfl
private theorem v4_sepExistsT {α : Type} (Φ : α → SepProp) :
    arm64V4Arch.logic.sepExistsT Φ = (∃ₛ x, Φ x) := rfl
private theorem v4_sepForallT {α : Type} (Φ : α → SepProp) :
    arm64V4Arch.logic.sepForallT Φ = (∀ₛ x, Φ x) := rfl
private theorem v4_sepImp (P Q : SepProp) : arm64V4Arch.logic.sepImp P Q = (P -∗ Q) := rfl
private theorem v4_bupd (P : SepProp) : arm64V4Arch.logic.bupd P = (|==> P) := rfl
private theorem v4_hasCall (envCtx : Arm64EnvCtx) (sym : SymId) (cc : CallConvId) (spec : V4CallSpec SepProp) :
    arm64V4Arch.hasCall envCtx sym cc spec = envCtx.calls sym cc spec := rfl
private theorem v4_hasCallInd (envCtx : Arm64EnvCtx) (fnPtr : BitVec 64) (cc : CallConvId) (spec : V4CallSpec SepProp) :
    arm64V4Arch.hasCallInd envCtx fnPtr cc spec = envCtx.callsInd fnPtr cc spec := rfl
private theorem v4_tlsBase (cfg : Arm64CallCfg) : arm64V4Arch.tlsBase cfg = cfg.tlsBase := rfl
private theorem l0_readLoc (useTpidr : Bool) (s : _root_.Arm64.State) (l : Arm64Loc) :
    (arm64L0MachineOpt useTpidr).readLoc s l = Arm64Loc.readLoc s l := rfl
private theorem l0_readSp (useTpidr : Bool) (s : _root_.Arm64.State) :
    (arm64L0MachineOpt useTpidr).readSp s = s.sp := rfl
private theorem l0_readTls (useTpidr : Bool) (s : _root_.Arm64.State) :
    (arm64L0MachineOpt useTpidr).readTls s = s.tpidrEl0 := rfl
private theorem l0_stateOwn (useTpidr : Bool) (s : _root_.Arm64.State) :
    (arm64L0MachineOpt useTpidr).stateOwn s = arm64StateOwnOpt useTpidr s := rfl

private theorem l1Ctx_extract_eff_ctx {ctx : SepProp} [SepPersistent ctx] :
    l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ⊢
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
       effErased ∗ arm64ModeCtx .erased ∗ ctx) := by
  haveI : SepPersistent (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx)) :=
    l1Ctx_pers (arm64L0MachineOpt false) .erased (effErased ∗ ctx)
  have hEff : l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ⊢ effErased := by
    simp only [l1Ctx, v4_sepConj, v4_pers]
    exact Entails.trans (sepConj_elim_left _ _) (Entails.trans (pers_elim _) (sepConj_elim_left _ _))
  have hCtx' : l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ⊢ ctx := by
    simp only [l1Ctx, v4_sepConj, v4_pers]
    exact Entails.trans (sepConj_elim_left _ _) (Entails.trans (pers_elim _) (sepConj_elim_right _ _))
  have hMode : effErased ⊢ arm64ModeCtx .erased := effErased_to_channels
  ipm enter as [hL]
  ipm have [hL, hE1] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ hEff)
  ipm have [hL, hE2] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ (Entails.trans hEff hMode))
  ipm have [hL, hC1] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ hCtx')
  ipm frame!

private theorem arm64WpSyscall_frame_erased (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop) :
    ∀ (R : SepProp) (nr : BitVec 64) (args : List Val) (k : Val → SepProp),
      (R ∗ arm64V4Arch.wpSyscall .erased cfg onExit nr args k) ⊢
        arm64V4Arch.wpSyscall .erased cfg onExit nr args (fun r => R ∗ k r) :=
  ProofLib.Arm64.V5.arm64WpSyscall_frame_l .erased cfg onExit

private theorem removeSlot?_sound (entrySp : BitVec 64) :
    ∀ (off : Int) (slots rest : List Int),
      removeSlot? off slots = some rest →
      freeSlotsRes entrySp slots = (ptsToUninit (entrySp + intToBv64 off) 8 ∗ freeSlotsRes entrySp rest)
  | _, [], _, h => by simp [removeSlot?] at h
  | off, x :: xs, rest, h => by
      unfold removeSlot? at h
      by_cases hEq : (x == off) = true
      · rw [hEq] at h; simp only [↓reduceIte, Option.some.injEq] at h
        subst h
        have hx : x = off := eq_of_beq hEq
        subst hx; rfl
      · have hb : (x == off) = false := Bool.eq_false_iff.mpr hEq
        rw [hb] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases hr : removeSlot? off xs with
        | none => rw [hr] at h; cases h
        | some rest' =>
            rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
            have ih := removeSlot?_sound entrySp off xs rest' hr
            simp only [freeSlotsRes, ih]
            exact Entails.antisymm (by sep_perm) (by sep_perm)

private theorem permSlots_sound (entrySp : BitVec 64) :
    ∀ {s1 s2 : List Int}, permSlots s1 s2 = true →
      freeSlotsRes entrySp s1 = freeSlotsRes entrySp s2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [permSlots] at h
  | x :: xs, s2, h => by
      unfold permSlots at h
      cases hr : removeSlot? x s2 with
      | none => rw [hr] at h; cases h
      | some rest =>
          rw [hr] at h
          have h1 := removeSlot?_sound entrySp x s2 rest hr
          have h2 := permSlots_sound entrySp h
          simp only [freeSlotsRes, h1, h2]

/-! ## 5. Call-Step Core (`BL`, `BLR`, `ADRP+ADD` over `arm64L0MachineOpt false`) -/

private def bodyFsUpdateV8To15 (pm : PreservedMap Arm64Loc) (fs : FrameState Arm64Loc)
    (rb2 : MachineRegs) : FrameState Arm64Loc :=
  { fs with
    savedPreserved := fun l =>
      match l with
      | .v n =>
          if 8 ≤ n.val ∧ n.val ≤ 15 ∧
              @PreservedMap.hasInReg Arm64Loc arm64LocDecEq pm (.v n) = true then
            .v128 (rb2.readVReg128 (BitVec.ofNat 5 n.val))
          else fs.savedPreserved l
      | _ => fs.savedPreserved l }

private theorem body_hasInReg_iff_mem (pm : PreservedMap Arm64Loc) (l : Arm64Loc) :
    @PreservedMap.hasInReg Arm64Loc arm64LocDecEq pm l = true ↔ (l, .inReg) ∈ pm := by
  induction pm with
  | nil => simp [PreservedMap.hasInReg]
  | cons p rest ih =>
      rcases p with ⟨l', sl⟩
      simp only [PreservedMap.hasInReg, List.any_cons, Bool.or_eq_true, List.mem_cons, Prod.mk.injEq]
      constructor
      · intro h
        rcases h with hHead | hTail
        · cases sl with
          | inReg => simp only [decide_eq_true_eq] at hHead; exact Or.inl ⟨hHead.symm, rfl⟩
          | spilled _ _ => simp at hHead
        · exact Or.inr (ih.mp hTail)
      · intro h
        rcases h with ⟨rfl, rfl⟩ | hTail
        · exact Or.inl (by simp)
        · exact Or.inr (ih.mpr hTail)

private theorem body_preservedMap_eq_of_other_x30 {fs : FrameState Arm64Loc}
    {s s1 : _root_.Arm64.State}
    (hOther : ∀ l : Arm64Loc, l ≠ .x30 → Arm64Loc.readLoc s1 l = Arm64Loc.readLoc s l) :
    ∀ (pm : PreservedMap Arm64Loc),
      (∀ p ∈ pm, p.2 = .inReg → p.1 ≠ .x30) →
      PreservedMap.interp (arm64L0MachineOpt false) fs pm s =
        PreservedMap.interp (arm64L0MachineOpt false) fs pm s1
  | [], _ => rfl
  | (l, st) :: rest, hNo30 => by
      have hRest := body_preservedMap_eq_of_other_x30 (fs := fs) hOther rest
        (fun p hp => hNo30 p (List.mem_cons_of_mem _ hp))
      cases st with
      | spilled _ _ => simp only [PreservedMap.interp, PreservedMap.entryRes, hRest]
      | inReg =>
          have hNe : l ≠ .x30 := hNo30 (l, .inReg) (List.mem_cons_self ..) rfl
          simp only [PreservedMap.interp, PreservedMap.entryRes, l0_readLoc, hOther l hNe, hRest]

private theorem body_arm64SavedOkFor_no_x30 {flavor : AbiFlavor} {pm : PreservedMap Arm64Loc}
    (hOk : arm64SavedOkAcrossFnSpecCallD64For flavor pm = true) :
    ∀ p ∈ pm, p.2 = .inReg → p.1 ≠ .x30 := by
  intro ⟨l, st⟩ hMem hInReg h30
  subst hInReg; subst h30
  cases flavor with
  | goInternal =>
      have h1 := List.all_eq_true.mp hOk (.x30, .inReg) hMem
      simp at h1
  | sysv | fixedX18 =>
      have h1 := List.all_eq_true.mp hOk (.x30, .inReg) hMem
      simp at h1

private theorem body_calleeSaved_of_for {flavor : AbiFlavor} {rb1 rb2 : MachineRegs}
    (hNe : flavor ≠ .goInternal)
    (h : CalleeSavedPreservedFor flavor rb1 rb2) : CalleeSavedPreserved rb1 rb2 :=
  h.toSysv hNe

private theorem body_gpr_eq_of_calleeSaved {rb1 rb2 : MachineRegs}
    (hCs : CalleeSavedPreserved rb1 rb2) {l : Arm64Loc} (hl : l ∈ arm64GprCalleeSaved) :
    Arm64Loc.readMachineRegs rb2 l = Arm64Loc.readMachineRegs rb1 l := by
  simp only [arm64GprCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Arm64Loc.readMachineRegs]
  · exact congrArg (Val.int .w64) hCs.x19_eq
  · exact congrArg (Val.int .w64) hCs.x20_eq
  · exact congrArg (Val.int .w64) hCs.x21_eq
  · exact congrArg (Val.int .w64) hCs.x22_eq
  · exact congrArg (Val.int .w64) hCs.x23_eq
  · exact congrArg (Val.int .w64) hCs.x24_eq
  · exact congrArg (Val.int .w64) hCs.x25_eq
  · exact congrArg (Val.int .w64) hCs.x26_eq
  · exact congrArg (Val.int .w64) hCs.x27_eq
  · exact congrArg (Val.int .w64) hCs.x28_eq
  · exact congrArg (Val.int .w64) hCs.x29_eq

private theorem body_d815_eq_of_calleeSaved {rb1 rb2 : MachineRegs}
    (hCs : CalleeSavedPreserved rb1 rb2) (n : Fin 32) (h8 : 8 ≤ n.val) (h15 : n.val ≤ 15) :
    (rb2.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 =
      (rb1.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 := by
  rcases n with ⟨k, hk⟩
  dsimp only at h8 h15
  have hkCases : k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
  rcases hkCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hCs.d8_eq
  · exact hCs.d9_eq
  · exact hCs.d10_eq
  · exact hCs.d11_eq
  · exact hCs.d12_eq
  · exact hCs.d13_eq
  · exact hCs.d14_eq
  · exact hCs.d15_eq

private theorem body_preservedMap_v815_sync_aux {fs : FrameState Arm64Loc}
    {fullPm pm : PreservedMap Arm64Loc} {s1 s2 : _root_.Arm64.State}
    (hSub : ∀ p ∈ pm, p ∈ fullPm)
    (hOk : arm64SavedOkAcrossFnSpecCallD64 fullPm = true)
    (hS2Gpr : ∀ l ∈ arm64GprCalleeSaved, Arm64Loc.readLoc s2 l = Arm64Loc.readLoc s1 l) :
    PreservedMap.interp (arm64L0MachineOpt false) fs pm s1 ⊢
      ⌜∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 → (Arm64Loc.v n, .inReg) ∈ pm →
        Arm64Loc.readLoc s1 (.v n) = fs.savedPreserved (.v n)⌝ ∗
      PreservedMap.interp (arm64L0MachineOpt false)
        (bodyFsUpdateV8To15 fullPm fs (MachineRegs.ofState s2)) pm s2 := by
  induction pm with
  | nil => exact pure_sepConj_intro_left (fun _ _ _ hm => by cases hm) Entails.rfl
  | cons p rest ih =>
      rcases p with ⟨l, st⟩
      have hMemFull : (l, st) ∈ fullPm := hSub (l, st) List.mem_cons_self
      have hSubRest : ∀ q ∈ rest, q ∈ fullPm := fun q hq => hSub q (List.mem_cons_of_mem _ hq)
      have hp := List.all_eq_true.mp hOk (l, st) hMemFull
      have hRec := ih hSubRest
      cases st with
      | spilled off w =>
          have hSavedEq : (bodyFsUpdateV8To15 fullPm fs (MachineRegs.ofState s2)).savedPreserved l =
              fs.savedPreserved l := by
            cases l with
            | v n =>
                dsimp only [bodyFsUpdateV8To15]
                split
                · rename_i hCond
                  rcases hCond with ⟨h8, h15, hIn⟩
                  have hDec : decide (8 ≤ n.val ∧ n.val ≤ 15) = true := decide_eq_true ⟨h8, h15⟩
                  simp only [hDec, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hp
                  rw [hIn] at hp; exact absurd hp.2 (by decide)
                · rfl
            | _ => rfl
          simp only [PreservedMap.interp, PreservedMap.entryRes, v4_sepConj, v4_ptsTo, hSavedEq]
          refine Entails.trans (sepConj_mono_right _ hRec) ?_
          refine Entails.trans
            (Q := ⌜∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 → (Arm64Loc.v n, .inReg) ∈ rest →
                Arm64Loc.readLoc s1 (.v n) = fs.savedPreserved (.v n)⌝ ∗
              (ptsTo (fs.entrySp + intToBv64 off) .full (Val.encodeLE w (fs.savedPreserved l)) ∗
                PreservedMap.interp (arm64L0MachineOpt false)
                  (bodyFsUpdateV8To15 fullPm fs (MachineRegs.ofState s2)) rest s2))
            (by sep_perm) (pure_sepConj_elim_left fun hAll => ?_)
          refine pure_sepConj_intro_left ?_ Entails.rfl
          intro n h8 h15 hm
          cases hm with
          | tail _ hm' => exact hAll n h8 h15 hm'
      | inReg =>
          simp only [PreservedMap.interp, PreservedMap.entryRes, v4_sepConj, v4_pure, l0_readLoc]
          refine pure_sepConj_elim_left fun hRead1 => ?_
          refine Entails.trans hRec (pure_sepConj_elim_left fun hAll => ?_)
          cases l with
          | v n =>
              simp only [
                decide_eq_true_eq] at hp
              have hInReg : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq fullPm (.v n) = true :=
                (body_hasInReg_iff_mem fullPm (.v n)).mpr hMemFull
              have hRead2 : Arm64Loc.readLoc s2 (.v n) =
                  (bodyFsUpdateV8To15 fullPm fs (MachineRegs.ofState s2)).savedPreserved (.v n) := by
                simp only [bodyFsUpdateV8To15, hp.1, hp.2, hInReg, and_self, ↓reduceIte,
                  Arm64Loc.readLoc, MachineRegs.readVReg128_ofState]
                rfl
              refine pure_sepConj_intro_left ?_ (pure_sepConj_intro_left hRead2 Entails.rfl)
              intro m h8 h15 hm
              cases hm with
              | head => exact hRead1
              | tail _ hm' => exact hAll m h8 h15 hm'
          | x n =>
              have hMemGpr : Arm64Loc.x n ∈ arm64GprCalleeSaved := by
                rcases n with ⟨v, hv⟩
                have hRange : 19 ≤ v ∧ v ≤ 29 := by simpa using hp
                have hCases : v = 19 ∨ v = 20 ∨ v = 21 ∨ v = 22 ∨ v = 23 ∨ v = 24 ∨
                    v = 25 ∨ v = 26 ∨ v = 27 ∨ v = 28 ∨ v = 29 := by omega
                rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  simp [arm64GprCalleeSaved]
              have hSavedEq : (bodyFsUpdateV8To15 fullPm fs (MachineRegs.ofState s2)).savedPreserved (.x n) =
                  fs.savedPreserved (.x n) := rfl
              have hRead2 : Arm64Loc.readLoc s2 (.x n) =
                  (bodyFsUpdateV8To15 fullPm fs (MachineRegs.ofState s2)).savedPreserved (.x n) := by
                rw [hSavedEq, hS2Gpr (.x n) hMemGpr, hRead1]
              refine pure_sepConj_intro_left ?_ (pure_sepConj_intro_left hRead2 Entails.rfl)
              intro m h8 h15 hm
              cases hm with
              | tail _ hm' => exact hAll m h8 h15 hm'
          | sp | flagN | flagZ | flagC | flagV =>
              simp at hp

private theorem bodyFsCompat_updateV8To15 {rbBody : MachineRegs} {sp1 fakeRet : BitVec 64}
    {fs : FrameState Arm64Loc} {pm : PreservedMap Arm64Loc} {s1 s2 : _root_.Arm64.State}
    (hCompat : BodyFsCompat rbBody sp1 fakeRet fs)
    (hCs : CalleeSavedPreserved (MachineRegs.ofState s1) (MachineRegs.ofState s2))
    (hSync : ∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 → (Arm64Loc.v n, .inReg) ∈ pm →
      Arm64Loc.readLoc s1 (.v n) = fs.savedPreserved (.v n)) :
    BodyFsCompat rbBody sp1 fakeRet (bodyFsUpdateV8To15 pm fs (MachineRegs.ofState s2)) := by
  rcases hCompat with ⟨hEnt, hOff, hAb, hRet, hTy, hX29, hV815⟩
  refine ⟨hEnt, hOff, hAb, hRet, ?_, hX29, ?_⟩
  · intro l
    cases l with
    | v n =>
        dsimp only [bodyFsUpdateV8To15]
        split
        · rfl
        · exact hTy (.v n)
    | _ => exact hTy _
  · intro n h8 h15
    dsimp only [bodyFsUpdateV8To15]
    split
    · rename_i hCond
      rcases hCond with ⟨_, _, hIn⟩
      have hMem := (body_hasInReg_iff_mem pm (.v n)).mp hIn
      have h1 := hSync n h8 h15 hMem
      have h2 := body_d815_eq_of_calleeSaved hCs n h8 h15
      have h3 : (fs.savedPreserved (.v n)).as128 = (MachineRegs.ofState s1).readVReg128 (BitVec.ofNat 5 n.val) := by
        have := congrArg Val.as128 h1.symm
        simpa only [Arm64Loc.readLoc, MachineRegs.readVReg128_ofState, CpuState.readVReg128, Val.as128] using this
      have hV := hV815 n h8 h15
      have hRes : ((MachineRegs.ofState s2).readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 =
          (rbBody.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 := by
        rw [h2, ← h3]; exact hV
      exact hRes
    · exact hV815 n h8 h15

private theorem locMap_lookup_filter_key (m : LocMap Arm64Loc) (p : Arm64Loc → Bool) (l : Arm64Loc) :
    @LocMap.lookup Arm64Loc arm64LocDecEq (m.filter fun kv => p kv.1) l =
      if p l then @LocMap.lookup Arm64Loc arm64LocDecEq m l else none := by
  induction m with
  | nil => simp [LocMap.lookup]
  | cons kv rest ih =>
      rcases kv with ⟨k, v⟩
      by_cases hpk : p k = true
      · simp only [List.filter_cons, hpk, ↓reduceIte, LocMap.lookup]
        by_cases hkl : k = l
        · subst hkl; simp [hpk]
        · simp [hkl, ih]
      · have hpkf : p k = false := Bool.eq_false_iff.mpr hpk
        simp only [List.filter_cons, hpkf, Bool.false_eq_true, ↓reduceIte, LocMap.lookup]
        by_cases hkl : k = l
        · subst hkl; simp [hpkf, ih]
        · simp [hkl, ih]

private theorem envMatches_pushLocsAux_live {locs : List Arm64Loc} {env : List Val}
    {s : _root_.Arm64.State} {m : LocMap Arm64Loc}
    (hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc m env s) :
    @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      (@LocMap.pushLocsAux Arm64Loc arm64LocDecEq locs m)
      ((locs.map (Arm64Loc.readLoc s)).reverse ++ env) s := by
  induction locs generalizing m env with
  | nil => simpa [LocMap.pushLocsAux] using hMatch
  | cons l ls ih =>
      simp only [LocMap.pushLocsAux, List.map_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      have hStep : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
          (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift m 1) l 0)
          (Arm64Loc.readLoc s l :: env) s :=
        @LocMap.envMatches_bind_live _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc m env s hMatch l
      exact ih hStep

private theorem body_args_match_callConv {calleeCc : CallConv Arm64Loc}
    {locMap : LocMap Arm64Loc} {argVars : List VarId} {env : List Val} {s : _root_.Arm64.State}
    (hArgsChk : checkLocsVars locMap calleeCc.argLocs argVars = true)
    (hNoX30 : calleeCc.argLocs.any (fun l => arm64LocEq l Arm64Loc.x30) = false)
    (hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc locMap env s)
    {s1 : _root_.Arm64.State}
    (hOther : ∀ l : Arm64Loc, l ≠ .x30 → Arm64Loc.readLoc s1 l = Arm64Loc.readLoc s l) :
    readCallConvArgs calleeCc (MachineRegs.ofState s1) = envGetList env argVars := by
  have hArgsVal : envGetList env argVars = calleeCc.argLocs.map (Arm64Loc.readLoc s1) := by
    have hAux : ∀ (locs : List Arm64Loc) (vs : List VarId),
        checkLocsVars locMap locs vs = true →
        locs.any (fun l => arm64LocEq l Arm64Loc.x30) = false →
        envGetList env vs = locs.map (Arm64Loc.readLoc s1) := by
      intro locs
      induction locs with
      | nil =>
          intro vs hC _
          cases vs with
          | nil => rfl
          | cons _ _ => simp [checkLocsVars] at hC
      | cons l ls ih =>
          intro vs hC hNo
          cases vs with
          | nil => simp [checkLocsVars] at hC
          | cons v vs' =>
              simp only [checkLocsVars, Bool.and_eq_true, beq_iff_eq] at hC
              simp only [List.any_cons, Bool.or_eq_false_iff] at hNo
              have hNe30 : l ≠ .x30 := by
                intro hEq; subst hEq; simp [arm64LocEq] at hNo
              have hLu : @LocMap.lookup Arm64Loc arm64LocDecEq locMap l = some v := by
                simpa [arm64Lookup] using hC.1
              have hHead : envGet env v = Arm64Loc.readLoc s1 l := by
                rw [hOther l hNe30, ← hMatch l v hLu]
              simp only [envGetList, List.map_cons, hHead, ih vs' hC.2 hNo.2]
    exact hAux calleeCc.argLocs argVars hArgsChk hNoX30
  rw [hArgsVal]
  unfold readCallConvArgs
  apply List.map_congr_left
  intro l _
  exact Arm64Loc.readMachineRegs_ofState s1 l

private theorem body_rets_match_callSig {calleeCc : CallConv Arm64Loc} {need : Nat}
    {flavor : AbiFlavor} {sig : CallSig} (rb2 : MachineRegs)
    (hSig : callConvToCallSig? calleeCc need flavor = some sig) :
    sig.readRets rb2 = (readCallConvRets calleeCc rb2).map valToAbiVal :=
  (readCallConvRets_map_valToAbiVal_eq hSig rb2).symm

private theorem callConvToCallSig?_withStack {cc : CallConv Arm64Loc} {need0 need1 : Nat}
    {flavor : AbiFlavor} {sig0 : CallSig}
    (h : callConvToCallSig? cc need0 flavor = some sig0) :
    callConvToCallSig? cc need1 flavor = some { sig0 with stackNeed := need1 } := by
  unfold callConvToCallSig? at h ⊢
  cases hA : cc.argLocs.mapM arm64LocToRegLoc? <;> cases hR : cc.retLocs.mapM arm64LocToRegLoc? <;>
    simp [callConvToCallSigAux, hA, hR] at h ⊢
  subst h; exact ⟨rfl, rfl, rfl⟩

private theorem callConvToCallSig?_stackNeed {cc : CallConv Arm64Loc} {need : Nat}
    {flavor : AbiFlavor} {sig : CallSig}
    (h : callConvToCallSig? cc need flavor = some sig) :
    sig.stackNeed = need := by
  unfold callConvToCallSig? at h
  cases hA : cc.argLocs.mapM arm64LocToRegLoc? <;> cases hR : cc.retLocs.mapM arm64LocToRegLoc? <;>
    simp [callConvToCallSigAux, hA, hR] at h
  subst h; rfl

private theorem callConvToCallSig?_flavor {cc : CallConv Arm64Loc} {need : Nat}
    {flavor : AbiFlavor} {sig : CallSig}
    (h : callConvToCallSig? cc need flavor = some sig) :
    sig.flavor = flavor := by
  unfold callConvToCallSig? at h
  cases hA : cc.argLocs.mapM arm64LocToRegLoc? <;> cases hR : cc.retLocs.mapM arm64LocToRegLoc? <;>
    simp [callConvToCallSigAux, hA, hR] at h
  subst h; rfl

private theorem effErased_wpAt_to_wpAtEff {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Q : BitVec 64 → SepProp} :
    (effErased ∗ WpAt onExit pc Q) ⊢ WpAtEff (fun out _ => onExit out) pc Q :=
  wpAtEff_of_reachesEff (reaches_iff_reachesEff_erased.mp (reaches_of_wpAt Entails.rfl))

private theorem fnSpecAt_elim_wpAtEff {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {spec : CallSpec} (rb : MachineRegs) (cap : Nat)
    (hSp : rb.sp.toNat % 16 = 0) (hCap : spec.sig.stackNeed ≤ cap) :
    (FnSpecAt onExit entry spec ∗ effErased ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      spec.toAbiSpec.pre rb) ⊢
    WpAtEff (fun out _ => onExit out) entry (fun pc' =>
      ⌜pc' = rb.x30⌝ ∗ effErased ∗
      ∃ₛ rb', ⌜CalleeSavedPreservedFor spec.sig.flavor rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.toAbiSpec.post rb rb') := by
  have h1 : FnSpecAt onExit entry spec ⊢
      (regsOwn rb -∗ StackBelow rb.sp cap -∗ spec.pre (spec.sig.readArgs rb) -∗
        WpAt onExit entry (fun pc' =>
          ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreservedFor spec.sig.flavor rb rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp cap ∗
            spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb'))) := by
    unfold FnSpecAt
    refine Entails.trans (pers_elim _) ?_
    refine Entails.trans (sepForall_elim _ rb) ?_
    refine Entails.trans (sepForall_elim _ cap) ?_
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    refine Entails.trans (sepConj_mono_right _
      (pure_sepConj_intro_left (φ := rb.sp.toNat % 16 = 0 ∧ spec.sig.stackNeed ≤ cap) ⟨hSp, hCap⟩ Entails.rfl)) ?_
    refine Entails.trans (sepConj_mono_right _ (Entails.of_eq (sepConj_emp _))) (sepImp_elim Entails.rfl)
  have h2 : (FnSpecAt onExit entry spec ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      spec.toAbiSpec.pre rb) ⊢
      WpAt onExit entry (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreservedFor spec.sig.flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.toAbiSpec.post rb rb') := by
    dsimp only [CallSpec.toAbiSpec]
    have hStep := sepImp_elim (sepImp_elim (sepImp_elim h1))
    simpa only [sepConj_assoc] using hStep
  have hPers : effErased ⊢ (effErased ∗ effErased) := Entails.of_eq (pers_dup effErased)
  refine Entails.trans
    (Q := (effErased ∗ (FnSpecAt onExit entry spec ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        spec.toAbiSpec.pre rb)) ∗ effErased)
    (by
      refine Entails.trans (Q := effErased ∗ (FnSpecAt onExit entry spec ∗ regsOwn rb ∗
          StackBelow rb.sp cap ∗ spec.toAbiSpec.pre rb)) (by sep_perm) ?_
      refine Entails.trans (sepConj_mono_left _ hPers) (by sep_perm)) ?_
  refine Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono_right _ h2)
    effErased_wpAt_to_wpAtEff)) ?_
  exact Entails.trans (wpAtEff_frame effErased) (wpAtEff_mono fun _ => by sep_perm)

private theorem bodyFnSpecCall_core
    {ctx : SepProp} [SepPersistent ctx]
    {cc calleeCc : CallConv Arm64Loc}
    {pc dest : BitVec 64} {insn : Instr}
    {st st' : Arm64StepState} {argVars : List VarId}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {rbBody : MachineRegs} {sp1 fakeRet : BitVec 64}
    {remCap calleeNeed : Nat}
    {fs : FrameState Arm64Loc} {env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State}
    {sig : CallSig} {spec : V4CallSpec SepProp} {flavor : AbiFlavor}
    {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hSp1Al : sp1.toNat % 16 = 0)
    (hNeedLe : calleeNeed ≤ remCap)
    (hCompat : BodyFsCompat rbBody sp1 fakeRet fs)
    (hSpOff : st.spOffset = -16)
    (hSig : callConvToCallSig? calleeCc calleeNeed flavor = some sig)
    (hNoX30 : calleeCc.argLocs.any (fun l => arm64LocEq l Arm64Loc.x30) = false)
    (hArgsChk : checkLocsVars st.locMap calleeCc.argLocs argVars = true)
    (hRetDisj : @retAddrDisjoint Arm64Loc arm64LocDecEq (some Arm64Loc.x30) cc
      st.retState [Arm64Loc.x30] = true)
    (hSavedOk : arm64SavedOkAcrossFnSpecCallD64For flavor st.savedMap = true)
    (hSt'Eq : { st with locMap := arm64AtomCallNextLocMapFor flavor st.locMap calleeCc } = st')
    (hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s)
    (hSpEq : s.sp = (fs.withSpOffset st.spOffset).currentSp)
    (hTlsEq : s.tpidrEl0 = 0#64)
    (hEval : evalPureInstr? pc insn (MachineRegs.ofState s) =
      some (dest, (MachineRegs.ofState s).writeReg64 Reg.lr (pc + 4#64)))
    (hZero : AtomSep.Effects.isZeroMemNoSvc insn = true)
    (hDitPres : ∀ st : _root_.Arm64.State, (execInstPure insn st).dit = st.dit)
    (hCont : ∀ (fs' : FrameState Arm64Loc) (s' : _root_.Arm64.State)
        (env' : List Val) (tr' : List (AsmCore.Effect RegWidth)),
      BodyFsCompat rbBody sp1 fakeRet fs' →
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } cc (fs'.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        StackBelow sp1 remCap ∗
        k env') ⊢
      WpAtEff (fun out _ => onExit out) (pc + 4#64) cont) :
    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      effErased ∗ arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗
      FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec) ∗
      arm64StateOwnOpt false s ∗
      PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s ∗
      retAddrRes (arm64L0MachineOpt false) cc (fs.withSpOffset st.spOffset) st.retState s ∗
      StackBelow sp1 remCap ∗
      spec.pre (envGetList env argVars) ∗
      (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ k (retVals.reverse ++ env))) ⊢
    WpAtEff (fun out _ => onExit out) pc cont := by
  let rb1 : MachineRegs := (MachineRegs.ofState s).writeReg64 Reg.lr (pc + 4#64)
  let s1 : _root_.Arm64.State := arm64ApplyRegs rb1 s
  have hRb1Eq : MachineRegs.ofState s1 = rb1 := arm64ApplyRegs_ofState rb1 s
  have hS1Other : ∀ l : Arm64Loc, l ≠ .x30 → Arm64Loc.readLoc s1 l = Arm64Loc.readLoc s l := by
    intro l hne
    rw [← Arm64Loc.readMachineRegs_ofState s1, hRb1Eq]
    cases l with
    | x n =>
        have hne30 : BitVec.ofNat 5 n.val ≠ 30#5 := by
          intro h; apply hne
          have hv : n.val = 30 := by
            have := congrArg BitVec.toNat h
            simpa [Nat.mod_eq_of_lt (by omega : n.val < 32)] using this
          exact congrArg Arm64Loc.x (Fin.ext hv)
        have hne31 : (BitVec.ofNat 5 n.val == 31#5) = false :=
          beq_false_of_ne (fun h => by
            have := congrArg BitVec.toNat h
            simp [Nat.mod_eq_of_lt (by omega : n.val < 32)] at this
            omega)
        simp only [rb1, Arm64Loc.readMachineRegs, Arm64Loc.readLoc,
          MachineRegs.writeReg64, MachineRegs.readGpr_writeGpr, MachineRegs.readGpr_ofState,
          hne31, Bool.false_eq_true, ↓reduceIte, hne30]
        rfl
    | v n =>
        simp [rb1, Arm64Loc.readMachineRegs, Arm64Loc.readLoc,
          MachineRegs.writeReg64, MachineRegs.writeGpr,
          MachineRegs.readVReg128, MachineRegs.ofState]
    | sp => simp [rb1, Arm64Loc.readMachineRegs, Arm64Loc.readLoc, MachineRegs.writeReg64, MachineRegs.writeGpr, MachineRegs.ofState]
    | flagN => simp [rb1, Arm64Loc.readMachineRegs, Arm64Loc.readLoc, MachineRegs.writeReg64, MachineRegs.writeGpr, MachineRegs.ofState]
    | flagZ => simp [rb1, Arm64Loc.readMachineRegs, Arm64Loc.readLoc, MachineRegs.writeReg64, MachineRegs.writeGpr, MachineRegs.ofState]
    | flagC => simp [rb1, Arm64Loc.readMachineRegs, Arm64Loc.readLoc, MachineRegs.writeReg64, MachineRegs.writeGpr, MachineRegs.ofState]
    | flagV => simp [rb1, Arm64Loc.readMachineRegs, Arm64Loc.readLoc, MachineRegs.writeReg64, MachineRegs.writeGpr, MachineRegs.ofState]
  have hSpS : s.sp = sp1 := by
    rw [hSpEq, FrameState.withSpOffset, FrameState.currentSp, hCompat.1, hSpOff]
    dsimp only [intToBv64]; bv_omega
  have hRb1Sp : rb1.sp = sp1 := by
    show (MachineRegs.ofState s).sp = sp1; exact hSpS
  have hRb1X30 : rb1.x30 = pc + 4#64 := by
    have h30 := MachineRegs.readGpr_writeGpr (MachineRegs.ofState s) (30#5) (30#5) (pc + 4#64)
    have h30ne31 : ((30#5 : BitVec 5) == 31#5) = false := rfl
    rw [h30ne31] at h30; simp only [Bool.false_eq_true, ↓reduceIte] at h30
    simpa [rb1, MachineRegs.writeReg64, Reg.lr, MachineRegs.readGpr, MachineRegs.x30] using h30
  have hArgsEqVal : readCallConvArgs calleeCc rb1 = envGetList env argVars := by
    have h1 := body_args_match_callConv hArgsChk hNoX30 hMatch hS1Other
    rwa [hRb1Eq] at h1
  have hSigStack : sig.stackNeed = calleeNeed := callConvToCallSig?_stackNeed hSig
  have hStepCall :
      (arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗ arm64StateOwnOpt false s) ⊢
      WpAtEff (fun out _ => onExit out) pc (fun pc' => ⌜pc' = dest⌝ ∗ regsOwn rb1) := by
    have hStep := arm64_step_pure_erased_wp_opt false (onExit := fun out _ => onExit out)
      (pc := pc) (nextPc := dest) (insn := insn) (s := s) (rb' := rb1) (tr := tr)
      hEval hZero hDitPres
    simp only [L0Machine.wpAtEffAt, arm64L0MachineOpt_wpAtEff_eq, arm64L0MachineOpt_ditCtx_erased,
      arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure] at hStep
    refine Entails.trans (by sep_perm) (Entails.trans hStep (wpAtEff_mono fun pc' => ?_))
    have hSt1 : arm64StateOwnOpt false s1 = regsOwn rb1 ∗ emp := by
      simp [arm64StateOwnOpt, arm64TpidrOwnOpt, hRb1Eq]
    change (⌜pc' = dest⌝ ∗ arm64StateOwnOpt false s1 ∗ emp) ⊢ _
    rw [hSt1]; sep_perm
  let FrameCall :=
    l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
    PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s ∗
    retAddrRes (arm64L0MachineOpt false) cc (fs.withSpOffset st.spOffset) st.retState s ∗
    (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ k (retVals.reverse ++ env))
  have hAbiEq := V4CallSpec.toCallSpec_toAbiSpec_eq hSig spec
  have hPreEq : (V4CallSpec.toCallSpec sig spec).toAbiSpec.pre rb1 = spec.pre (envGetList env argVars) := by
    rw [hAbiEq]; dsimp only [V4CallSpec.toAbiSpec]; rw [hArgsEqVal]
  have hCallWp :
      (effErased ∗ FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec) ∗
        regsOwn rb1 ∗ StackBelow sp1 remCap ∗ spec.pre (envGetList env argVars)) ⊢
      WpAtEff (fun out _ => onExit out) dest
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ effErased ∗
          ∃ₛ rb2, ⌜CalleeSavedPreservedFor sig.flavor rb1 rb2⌝ ∗
            regsOwn rb2 ∗ StackBelow sp1 remCap ∗
            spec.post (envGetList env argVars) (readCallConvRets calleeCc rb2)) := by
    rw [← hRb1Sp, ← hPreEq]
    have hCapSig : (V4CallSpec.toCallSpec sig spec).sig.stackNeed ≤ remCap := by
      simpa [V4CallSpec.toCallSpec, hSigStack] using hNeedLe
    have hSpAl1 : rb1.sp.toNat % 16 = 0 := by rw [hRb1Sp]; exact hSp1Al
    have hUnf := fnSpecAt_elim_wpAtEff (onExit := onExit) (entry := dest)
      (spec := V4CallSpec.toCallSpec sig spec) rb1 remCap hSpAl1 hCapSig
    refine Entails.trans (Q := FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec) ∗
        effErased ∗ regsOwn rb1 ∗ StackBelow rb1.sp remCap ∗
        (V4CallSpec.toCallSpec sig spec).toAbiSpec.pre rb1) (by sep_perm) ?_
    refine Entails.trans hUnf (wpAtEff_mono fun pc' => ?_)
    refine pure_sepConj_elim_left fun hPc' => ?_
    rw [hRb1X30] at hPc'
    refine pure_sepConj_intro_left hPc' ?_
    refine Entails.trans (Q := effErased ∗ ∃ₛ rb2, ⌜CalleeSavedPreservedFor sig.flavor rb1 rb2⌝ ∗
        regsOwn rb2 ∗ StackBelow rb1.sp remCap ∗
        (V4CallSpec.toCallSpec sig spec).toAbiSpec.post rb1 rb2) (by sep_perm) ?_
    refine sepConj_mono_right _ (sepExists_elim fun rb2 => ?_)
    refine Entails.trans ?_ (sepExists_intro _ rb2)
    refine pure_sepConj_elim_left fun hCsFor => pure_sepConj_intro_left hCsFor ?_
    rw [hRb1Sp]
    have hPostEq : (V4CallSpec.toCallSpec sig spec).toAbiSpec.post rb1 rb2 =
        spec.post (envGetList env argVars) (readCallConvRets calleeCc rb2) := by
      rw [hAbiEq]; dsimp only [V4CallSpec.toAbiSpec]; rw [hArgsEqVal]
    rw [hPostEq]; exact Entails.rfl
  have hFirst :
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        effErased ∗ arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗
        FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec) ∗
        arm64StateOwnOpt false s ∗
        PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s ∗
        retAddrRes (arm64L0MachineOpt false) cc (fs.withSpOffset st.spOffset) st.retState s ∗
        StackBelow sp1 remCap ∗
        spec.pre (envGetList env argVars) ∗
        (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ k (retVals.reverse ++ env))) ⊢
      WpAtEff (fun out _ => onExit out) pc
        (fun pc' => ⌜pc' = dest⌝ ∗ effErased ∗ regsOwn rb1 ∗
          FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec) ∗
          StackBelow sp1 remCap ∗ spec.pre (envGetList env argVars) ∗ FrameCall) := by
    refine Entails.trans
      (Q := (arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗ arm64StateOwnOpt false s) ∗
        (effErased ∗ FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec) ∗
         StackBelow sp1 remCap ∗ spec.pre (envGetList env argVars) ∗ FrameCall))
      (by dsimp only [FrameCall]; sep_perm) ?_
    refine Entails.trans (sepConj_mono_left _ hStepCall) ?_
    exact Entails.trans (wpAtEff_frame _) (wpAtEff_mono fun _ => by sep_perm)
  refine Entails.trans hFirst ?_
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
  refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc1 => sepImp_intro ?_)) wpAtEff_bind
  refine Entails.trans (sepConj_elim_right _ _) ?_
  refine pure_sepConj_elim_left fun hPc1 => ?_
  subst pc1
  have hCallFramed :
      (effErased ∗ regsOwn rb1 ∗ FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec) ∗
        StackBelow sp1 remCap ∗ spec.pre (envGetList env argVars) ∗ FrameCall) ⊢
      WpAtEff (fun out _ => onExit out) dest
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ effErased ∗
          (∃ₛ rb2, ⌜CalleeSavedPreservedFor sig.flavor rb1 rb2⌝ ∗
            regsOwn rb2 ∗ StackBelow sp1 remCap ∗
            spec.post (envGetList env argVars) (readCallConvRets calleeCc rb2)) ∗
          FrameCall) := by
    refine Entails.trans
      (Q := (effErased ∗ FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec) ∗
          regsOwn rb1 ∗ StackBelow sp1 remCap ∗ spec.pre (envGetList env argVars)) ∗ FrameCall)
      (by sep_perm) ?_
    exact Entails.trans (sepConj_mono_left _ hCallWp)
      (Entails.trans (wpAtEff_frame _) (wpAtEff_mono fun _ => by sep_perm))
  refine Entails.trans hCallFramed ?_
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
  refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc2 => sepImp_intro ?_)) wpAtEff_bind
  refine Entails.trans (sepConj_elim_right _ _) ?_
  refine pure_sepConj_elim_left fun hPc2 => ?_
  subst hPc2
  refine Entails.trans (Q := (∃ₛ rb2, ⌜CalleeSavedPreservedFor sig.flavor rb1 rb2⌝ ∗
      regsOwn rb2 ∗ StackBelow sp1 remCap ∗
      spec.post (envGetList env argVars) (readCallConvRets calleeCc rb2)) ∗ FrameCall)
    (by sep_perm) ?_
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro rb2
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hCsFor => ?_
  have hSigFl : sig.flavor = flavor := callConvToCallSig?_flavor hSig
  rw [hSigFl] at hCsFor
  let s2 : _root_.Arm64.State := arm64ApplyRegs rb2 s1
  have hRb2Eq : MachineRegs.ofState s2 = rb2 := arm64ApplyRegs_ofState rb2 s1
  have hS2Sp : s2.sp = s.sp := by
    have h1 : s2.sp = rb2.sp := by
      have := congrArg MachineRegs.sp hRb2Eq; simpa [MachineRegs.ofState] using this
    rw [h1, hCsFor.sp_eq, hRb1Sp, hSpS]
  have hS2Tls : s2.tpidrEl0 = 0#64 := by
    rw [arm64ApplyRegs_tpidr, arm64ApplyRegs_tpidr, hTlsEq]
  have hState2 : regsOwn rb2 ⊢ arm64StateOwnOpt false s2 := by
    simp only [arm64StateOwnOpt, arm64TpidrOwnOpt, hRb2Eq]
    exact Entails.of_eq (sepConj_emp _).symm
  have hPresS1 : PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s =
      PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s1 :=
    body_preservedMap_eq_of_other_x30 hS1Other st.savedMap (body_arm64SavedOkFor_no_x30 hSavedOk)
  let retVals := readCallConvRets calleeCc rb2
  have hRetsS2 : calleeCc.retLocs.map (Arm64Loc.readLoc s2) = retVals := by
    dsimp only [retVals, readCallConvRets]
    apply List.map_congr_left; intro l _
    rw [← Arm64Loc.readMachineRegs_ofState s2, hRb2Eq]
  have hWandK : ((∀ₛ rv : List Val, spec.post (envGetList env argVars) rv -∗ k (rv.reverse ++ env)) ∗
      spec.post (envGetList env argVars) retVals) ⊢ k (retVals.reverse ++ env) :=
    Entails.trans (sepConj_mono_left _ (sepForall_elim _ retVals)) (sepImp_mp _ _)
  by_cases hGoFl : flavor = .goInternal
  · subst hGoFl
    have hS2GoGpr : ∀ l, l = .x 28 ∨ l = .x 29 → Arm64Loc.readLoc s2 l = Arm64Loc.readLoc s1 l := by
      intro l hl
      rw [← Arm64Loc.readMachineRegs_ofState s2, ← Arm64Loc.readMachineRegs_ofState s1, hRb2Eq, hRb1Eq]
      rcases hl with rfl | rfl
      · exact congrArg (Val.int .w64) hCsFor.x28_eq
      · exact congrArg (Val.int .w64) hCsFor.x29_eq
    have hPresS2 : PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s1 =
        PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s2 := by
      have hAux : ∀ pm : PreservedMap Arm64Loc,
          (∀ p ∈ pm, p ∈ st.savedMap) →
          PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) pm s1 =
            PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) pm s2 := by
        intro pm
        induction pm with
        | nil => intro _; rfl
        | cons p rest ih =>
            intro hSub
            rcases p with ⟨l, sl⟩
            have hRest := ih (fun q hq => hSub q (List.mem_cons_of_mem _ hq))
            cases sl with
            | spilled _ _ => simp only [PreservedMap.interp, PreservedMap.entryRes, hRest]
            | inReg =>
                have hp := List.all_eq_true.mp hSavedOk (l, .inReg) (hSub _ List.mem_cons_self)
                cases l with
                | x n =>
                    rcases n with ⟨v, hv⟩
                    have hOr : v = 28 ∨ v = 29 := by simpa using hp
                    have hEqL : Arm64Loc.x ⟨v, hv⟩ = .x 28 ∨ Arm64Loc.x ⟨v, hv⟩ = .x 29 := by
                      rcases hOr with rfl | rfl
                      · exact Or.inl rfl
                      · exact Or.inr rfl
                    simp only [PreservedMap.interp, PreservedMap.entryRes, l0_readLoc,
                      hS2GoGpr _ hEqL, hRest]
                | v _ | sp | flagN | flagZ | flagC | flagV => simp at hp
      exact hAux st.savedMap (fun _ hp => hp)
    have hRetEq : retAddrRes (arm64L0MachineOpt false) cc (fs.withSpOffset st.spOffset) st.retState s =
        retAddrRes (arm64L0MachineOpt false) cc (fs.withSpOffset st.spOffset) st.retState s2 := by
      simp only [retAddrRes, arm64L0MachineOpt]
      split
      · rfl
      · rename_i hNoCallerSlot
        cases hst : st.retState with
        | spilled _ _ => rfl
        | inReg =>
            simp only [retAddrDisjoint, hNoCallerSlot, hst, Bool.false_eq_true, ite_false,
              List.all_cons, List.all_nil, Bool.and_true] at hRetDisj
            exact absurd rfl (@of_decide_eq_true _ (@instDecidableNot _ (arm64LocDecEq _ _)) hRetDisj)
    have hKeptMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
        (st.locMap.filter fun p => arm64AtomCallSurvivingLocFor .goInternal p.1) env s2 := by
      intro l v hl
      rw [locMap_lookup_filter_key] at hl
      cases hsurv : arm64AtomCallSurvivingLocFor .goInternal l with
      | false => rw [hsurv] at hl; cases hl
      | true =>
          rw [hsurv] at hl
          have hOrig := hMatch l v hl
          simp only [arm64AtomCallSurvivingLocFor, arm64GprCalleeSavedFor, Bool.or_eq_true,
            List.any_eq_true] at hsurv
          rcases hsurv with hsp | ⟨pl', hplMem, hplEq⟩
          · have hlSp : l = .sp := arm64LocIdx_inj (eq_of_beq hsp)
            subst hlSp; simp [Arm64Loc.readLoc, hS2Sp] at hOrig ⊢; exact hOrig
          · have hEq : pl' = l := arm64LocIdx_inj (eq_of_beq hplEq)
            subst hEq
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hplMem
            have hne30 : pl' ≠ .x30 := by
              rcases hplMem with rfl | rfl <;> decide
            rw [hS2GoGpr pl' hplMem, hS1Other pl' hne30, hOrig]
    have hNextMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
        (arm64AtomCallNextLocMapFor .goInternal st.locMap calleeCc) (retVals.reverse ++ env) s2 := by
      dsimp only [arm64AtomCallNextLocMapFor, LocMap.pushLocs]
      rw [← hRetsS2]
      exact envMatches_pushLocsAux_live hKeptMatch
    have hStepRel2 :
        (arm64StateOwnOpt false s2 ∗
         PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s2 ∗
         retAddrRes (arm64L0MachineOpt false) cc (fs.withSpOffset st.spOffset) st.retState s2) ⊢
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState (retVals.reverse ++ env) tr s2 := by
      rw [← hSt'Eq]
      simp only [L1StepRel, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
        arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure]
      refine pure_sepConj_intro_left ⟨hNextMatch, ?_, hS2Tls⟩ ?_
      · rw [hS2Sp, hSpEq]; rfl
      · sep_perm
    refine Entails.trans ?_ (hCont fs s2 (retVals.reverse ++ env) tr hCompat)
    dsimp only [FrameCall, retVals]
    rw [hPresS1, hPresS2, hRetEq]
    refine Entails.trans
      (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        (regsOwn rb2 ∗
         PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s2 ∗
         retAddrRes (arm64L0MachineOpt false) cc (fs.withSpOffset st.spOffset) st.retState s2) ∗
        StackBelow sp1 remCap ∗
        ((∀ₛ rv : List Val, spec.post (envGetList env argVars) rv -∗ k (rv.reverse ++ env)) ∗
         spec.post (envGetList env argVars) retVals))
      (by sep_perm) ?_
    refine sepConj_mono_right _ (sepConj_mono ?_ (sepConj_mono_right _ hWandK))
    exact Entails.trans (sepConj_mono_left _ hState2) hStepRel2
  · have hSavedOk' : arm64SavedOkAcrossFnSpecCallD64 st.savedMap = true := by
      cases flavor <;> simp [arm64SavedOkAcrossFnSpecCallD64For] at hGoFl hSavedOk ⊢ <;> exact hSavedOk
    have hNextEq : arm64AtomCallNextLocMapFor flavor st.locMap calleeCc =
        arm64AtomCallNextLocMap st.locMap calleeCc := by
      cases flavor <;> simp [arm64AtomCallNextLocMapFor, arm64AtomCallNextLocMap,
        arm64AtomCallSurvivingLocFor, arm64AtomCallSurvivingLoc, arm64GprCalleeSavedFor] at hGoFl ⊢
    rw [hNextEq] at hSt'Eq
    have hCs : CalleeSavedPreserved rb1 rb2 := body_calleeSaved_of_for hGoFl hCsFor
    have hCsS : CalleeSavedPreserved (MachineRegs.ofState s1) (MachineRegs.ofState s2) := by
      rw [hRb1Eq, hRb2Eq]; exact hCs
    have hS2Gpr : ∀ l ∈ arm64GprCalleeSaved, Arm64Loc.readLoc s2 l = Arm64Loc.readLoc s1 l := by
      intro l hl
      rw [← Arm64Loc.readMachineRegs_ofState s2, ← Arm64Loc.readMachineRegs_ofState s1, hRb2Eq, hRb1Eq]
      exact body_gpr_eq_of_calleeSaved hCs hl
    let fs' : FrameState Arm64Loc := bodyFsUpdateV8To15 st.savedMap fs rb2
    have hFs'Eq : bodyFsUpdateV8To15 st.savedMap (fs.withSpOffset st.spOffset) (MachineRegs.ofState s2) =
        fs'.withSpOffset st.spOffset := by
      rw [hRb2Eq]; rfl
    have hPresSync :
        PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s ⊢
        ⌜∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 → (Arm64Loc.v n, .inReg) ∈ st.savedMap →
          Arm64Loc.readLoc s1 (.v n) = fs.savedPreserved (.v n)⌝ ∗
        PreservedMap.interp (arm64L0MachineOpt false) (fs'.withSpOffset st.spOffset) st.savedMap s2 := by
      rw [hPresS1, ← hFs'Eq]
      exact body_preservedMap_v815_sync_aux (fun _ hp => hp) hSavedOk' hS2Gpr
    have hRetEq : retAddrRes (arm64L0MachineOpt false) cc (fs.withSpOffset st.spOffset) st.retState s =
        retAddrRes (arm64L0MachineOpt false) cc (fs'.withSpOffset st.spOffset) st.retState s2 := by
      simp only [retAddrRes, arm64L0MachineOpt]
      split
      · rfl
      · rename_i hNoCallerSlot
        cases hst : st.retState with
        | spilled _ _ => rfl
        | inReg =>
            simp only [retAddrDisjoint, hNoCallerSlot, hst, Bool.false_eq_true, ite_false,
              List.all_cons, List.all_nil, Bool.and_true] at hRetDisj
            exact absurd rfl (@of_decide_eq_true _ (@instDecidableNot _ (arm64LocDecEq _ _)) hRetDisj)
    have hKeptMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
        (st.locMap.filter fun p => arm64AtomCallSurvivingLoc p.1) env s2 := by
      intro l v hl
      rw [locMap_lookup_filter_key] at hl
      cases hsurv : arm64AtomCallSurvivingLoc l with
      | false => rw [hsurv] at hl; cases hl
      | true =>
          rw [hsurv] at hl
          have hOrig := hMatch l v hl
          simp only [arm64AtomCallSurvivingLoc, Bool.or_eq_true, List.any_eq_true] at hsurv
          rcases hsurv with hsp | ⟨pl', hplMem, hplEq⟩
          · have hlSp : l = .sp := arm64LocIdx_inj (eq_of_beq hsp)
            subst hlSp; simp [Arm64Loc.readLoc, hS2Sp] at hOrig ⊢; exact hOrig
          · have hEq : pl' = l := arm64LocIdx_inj (eq_of_beq hplEq)
            subst hEq
            have hne30 : pl' ≠ .x30 := by
              intro h30; subst h30; simp [arm64GprCalleeSaved] at hplMem
            rw [hS2Gpr pl' hplMem, hS1Other pl' hne30, hOrig]
    have hNextMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
        (arm64AtomCallNextLocMap st.locMap calleeCc) (retVals.reverse ++ env) s2 := by
      dsimp only [arm64AtomCallNextLocMap, LocMap.pushLocs]
      rw [← hRetsS2]
      exact envMatches_pushLocsAux_live hKeptMatch
    have hStepRel2 :
        (arm64StateOwnOpt false s2 ∗
         PreservedMap.interp (arm64L0MachineOpt false) (fs'.withSpOffset st.spOffset) st.savedMap s2 ∗
         retAddrRes (arm64L0MachineOpt false) cc (fs'.withSpOffset st.spOffset) st.retState s2) ⊢
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } cc (fs'.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState (retVals.reverse ++ env) tr s2 := by
      rw [← hSt'Eq]
      simp only [L1StepRel, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
        arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure]
      refine pure_sepConj_intro_left ⟨hNextMatch, ?_, hS2Tls⟩ ?_
      · rw [hS2Sp, hSpEq]; rfl
      · sep_perm
    refine Entails.trans
      (Q := PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s ∗
        (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
         regsOwn rb2 ∗
         retAddrRes (arm64L0MachineOpt false) cc (fs.withSpOffset st.spOffset) st.retState s ∗
         StackBelow sp1 remCap ∗
         ((∀ₛ rv : List Val, spec.post (envGetList env argVars) rv -∗ k (rv.reverse ++ env)) ∗
          spec.post (envGetList env argVars) retVals)))
      (by dsimp only [FrameCall, retVals]; sep_perm) ?_
    refine Entails.trans (sepConj_mono_left _ hPresSync) ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hSync => ?_
    have hCompat' : BodyFsCompat rbBody sp1 fakeRet fs' := by
      have hEqFs' : fs' = bodyFsUpdateV8To15 st.savedMap fs (MachineRegs.ofState s2) := by rw [hRb2Eq]
      rw [hEqFs']
      exact bodyFsCompat_updateV8To15 hCompat hCsS hSync
    refine Entails.trans ?_ (hCont fs' s2 (retVals.reverse ++ env) tr hCompat')
    rw [hRetEq]
    refine Entails.trans
      (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        (regsOwn rb2 ∗
         PreservedMap.interp (arm64L0MachineOpt false) (fs'.withSpOffset st.spOffset) st.savedMap s2 ∗
         retAddrRes (arm64L0MachineOpt false) cc (fs'.withSpOffset st.spOffset) st.retState s2) ∗
        StackBelow sp1 remCap ∗
        ((∀ₛ rv : List Val, spec.post (envGetList env argVars) rv -∗ k (rv.reverse ++ env)) ∗
         spec.post (envGetList env argVars) retVals))
      (by sep_perm) ?_
    refine sepConj_mono_right _ (sepConj_mono ?_ (sepConj_mono_right _ hWandK))
    exact Entails.trans (sepConj_mono_left _ hState2) hStepRel2

private theorem qsortBody_step_adrpAdd
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {hints : Arm64AtomHints} {r1 : RelocSite} {st st' : Arm64StepState} {op : Op}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {fs : FrameState Arm64Loc}
    {env : List Val} {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hCode : ctx ⊢ CodeAtomLoaded qsortCanonAtom pl)
    (hSymsNil : hints.syms = [])
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend)
    (hR1 : r1 = { offset := 0x4, kind := .adrpHi21, target := .atom qsortWrapCanonId 0, addend := 0 })
    (hChk : checkArm64AtomAdrpAdd qsortBodySynthAtom qsortBodyCc hints 4 r1 st op = some st')
    (hCont : ∀ (s' : _root_.Arm64.State) (env' : List Val),
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
          (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env' tr s' ∗
        k env') ⊢
      WpAtEff (fun out _ => onExit out) (((pl.atomAddr qsortCanonId + 0x20#64) + 4#64) + 8#64) cont) :
    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
        (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
      wpOp arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab (fun out _ => onExit out)
        op env k) ⊢
    WpAtEff (fun out _ => onExit out) ((pl.atomAddr qsortCanonId + 0x20#64) + 4#64) cont := by
  subst hR1
  have hChk' := hChk
  unfold checkArm64AtomAdrpAdd at hChk'
  have hRel2 : relocSiteAt qsortBodySynthAtom.relocs 8 =
      some { offset := 0x8, kind := .addLo12, target := .atom qsortWrapCanonId 0, addend := 0 } := by
    decide
  have hw0 : word32OfBytesLE qsortBodySynthAtom.bytes 4 = 0x90000008#32 := by decide
  have hw1 : word32OfBytesLE qsortBodySynthAtom.bytes 8 = 0x91000108#32 := by decide
  have hLen : 4 % 4 = 0 ∧ 4 + 8 ≤ qsortBodySynthAtom.bytes.length := by
    rw [qsortBodySynthAtom_bytes_length]; omega
  simp only [hLen, and_self, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hRel2, hw0, hw1, hSymsNil, List.any_nil, Bool.or_false] at hChk'
  have hHdrTrue : ((Arm64.Obj.RelocKind.adrpHi21 == Arm64.Obj.RelocKind.adrpHi21) &&
      (Arm64.Obj.RelocKind.addLo12 == Arm64.Obj.RelocKind.addLo12) &&
      (TargetRef.atom qsortWrapCanonId 0 == TargetRef.atom qsortWrapCanonId 0) &&
      ((0 : Int) == 0) &&
      isAdrpWord 0x90000008#32 &&
      isAddImm64Word 0x91000108#32) = true := by decide
  simp only [hHdrTrue, ↓reduceIte] at hChk'
  have hRd1 : Reg.fromZRBits ((0x90000008#32).extractLsb' 0 5) = .gpr 8#5 := by decide
  have hRd2 : Reg.fromSPBits ((0x91000108#32).extractLsb' 0 5) = .gpr 8#5 := by decide
  have hRn2 : Reg.fromSPBits ((0x91000108#32).extractLsb' 5 5) = .gpr 8#5 := by decide
  rw [hRd1, hRd2, hRn2] at hChk'
  cases hPairChk : checkArm64AdrpAddPairReloc qsortBodyCc
      (.adr true (.gpr 8#5) 0#64) (.addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 0#12 false) st [op] with
  | none => rw [hPairChk] at hChk'; cases hChk'
  | some res =>
      rcases res with ⟨sym, opAddend, st1⟩
      rw [hPairChk] at hChk'; dsimp only at hChk'
      split at hChk'
      · rename_i hDataAny
        injection hChk' with hStEq; subst hStEq
        rcases List.any_eq_true.mp hDataAny with ⟨desc, hDescMem, hDescCond⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hDescCond
        rcases hDescCond with ⟨⟨⟨hSymEq, hSymAddEq⟩, hTgtEq⟩, hAddEq⟩
        let t := pl.resolveTarget (.atom qsortWrapCanonId 0) 0
        have hTargetEq : envCtx.symAddr sym + intToBv64 opAddend = t := by
          dsimp only [t, intToBv64]
          rw [← hSymEq, ← hSymAddEq, ← hTgtEq, ← hAddEq]
          exact hDataRefs desc hDescMem
        unfold checkArm64AdrpAddPairReloc at hPairChk
        have hEq8 : ((Reg.gpr 8#5 : Reg) == Reg.gpr 8#5) = true := rfl
        have hLoc8 : arm64GprLoc? (.gpr 8#5) = some (.x 8) := rfl
        simp only [hEq8, ↓reduceIte, hLoc8] at hPairChk
        cases hClob : canClobberLoc qsortBodyCc st (.x 8) with
        | false => rw [hClob] at hPairChk; cases hPairChk
        | true =>
            rw [hClob] at hPairChk
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hPairChk
            cases op with
            | pure pop pargs =>
                cases pop with
                | symAddr sym' add' =>
                    cases pargs with
                    | cons _ _ => simp at hPairChk
                    | nil =>
                        dsimp only at hPairChk
                        have hGprUpd : checkGprWriteUpdate qsortBodyCc st (.gpr 8#5)
                            (@LocMap.kill Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) (.x 8)) 0 =
                            some (@LocMap.set Arm64Loc arm64LocDecEq
                              (@LocMap.kill Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) (.x 8)) (.x 8) 0) := by
                          simp [checkGprWriteUpdate, hLoc8, hClob]
                        rw [hGprUpd] at hPairChk
                        simp only [Option.some.injEq, Prod.mk.injEq] at hPairChk
                        rcases hPairChk with ⟨rfl, rfl, rfl⟩
                        have hCanClob : canClobberLoc qsortBodyCc st (.x 8) = true := hClob
                        have hNotSaved : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap (.x 8) = false := by
                          unfold canClobberLoc at hCanClob
                          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCanClob
                          exact hCanClob.1
                        have hRetDisj8 : @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) qsortBodyCc st.retState [.x 8] = true := by
                          unfold canClobberLoc at hCanClob
                          simp only [Bool.and_eq_true] at hCanClob
                          exact hCanClob.2
                        let rb' := (MachineRegs.ofState s).writeReg64 (.gpr 8#5) t
                        let s' := arm64ApplyRegs rb' s
                        have hRb'Eq : MachineRegs.ofState s' = rb' := arm64ApplyRegs_ofState rb' s
                        have hS'Other : ∀ l : Arm64Loc, l ≠ .x 8 → Arm64Loc.readLoc s' l = Arm64Loc.readLoc s l := by
                          intro l hne
                          rw [← Arm64Loc.readMachineRegs_ofState s', hRb'Eq]
                          cases l with
                          | x n =>
                              have hne8 : BitVec.ofNat 5 n.val ≠ 8#5 := by
                                intro h; apply hne
                                have hv : n.val = 8 := by
                                  have := congrArg BitVec.toNat h
                                  simpa [Nat.mod_eq_of_lt (by omega : n.val < 32)] using this
                                exact congrArg Arm64Loc.x (Fin.ext hv)
                              have hne31 : (BitVec.ofNat 5 n.val == 31#5) = false :=
                                beq_false_of_ne (fun h => by
                                  have := congrArg BitVec.toNat h
                                  simp [Nat.mod_eq_of_lt (by omega : n.val < 32)] at this
                                  omega)
                              simp only [rb', Arm64Loc.readMachineRegs, Arm64Loc.readLoc,
                                MachineRegs.writeReg64, MachineRegs.readGpr_writeGpr, MachineRegs.readGpr_ofState,
                                hne31, Bool.false_eq_true, ↓reduceIte, hne8]
                              rfl
                          | v n =>
                              simp [rb', Arm64Loc.readMachineRegs, Arm64Loc.readLoc,
                                MachineRegs.writeReg64, MachineRegs.writeGpr,
                                MachineRegs.readVReg128, MachineRegs.ofState]
                          | sp => simp [rb', Arm64Loc.readMachineRegs, Arm64Loc.readLoc, MachineRegs.writeReg64, MachineRegs.writeGpr, MachineRegs.ofState]
                          | flagN => simp [rb', Arm64Loc.readMachineRegs, Arm64Loc.readLoc, MachineRegs.writeReg64, MachineRegs.writeGpr, MachineRegs.ofState]
                          | flagZ => simp [rb', Arm64Loc.readMachineRegs, Arm64Loc.readLoc, MachineRegs.writeReg64, MachineRegs.writeGpr, MachineRegs.ofState]
                          | flagC => simp [rb', Arm64Loc.readMachineRegs, Arm64Loc.readLoc, MachineRegs.writeReg64, MachineRegs.writeGpr, MachineRegs.ofState]
                          | flagV => simp [rb', Arm64Loc.readMachineRegs, Arm64Loc.readLoc, MachineRegs.writeReg64, MachineRegs.writeGpr, MachineRegs.ofState]
                        have hS'X8 : Arm64Loc.readLoc s' (.x 8) = .int .w64 t := by
                          rw [← Arm64Loc.readMachineRegs_ofState s', hRb'Eq]
                          have h8 := MachineRegs.readGpr_writeGpr (MachineRegs.ofState s) (8#5) (8#5) t
                          have h8ne31 : ((8#5 : BitVec 5) == 31#5) = false := rfl
                          rw [h8ne31] at h8; simp only [Bool.false_eq_true, ↓reduceIte] at h8
                          change Val.int .w64 (((MachineRegs.ofState s).writeGpr (8#5) t).readGpr 8#5) = Val.int .w64 t
                          exact congrArg (Val.int .w64) h8
                        have hPresEq : ∀ pm : PreservedMap Arm64Loc,
                            @PreservedMap.hasInReg Arm64Loc arm64LocDecEq pm (.x 8) = false →
                            PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) pm s =
                            PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) pm s' := by
                          intro pm hNo
                          induction pm with
                          | nil => rfl
                          | cons p rest ih =>
                              rcases p with ⟨l, sl⟩
                              simp only [PreservedMap.hasInReg, List.any_cons, Bool.or_eq_false_iff] at hNo
                              have hRest := ih hNo.2
                              cases sl with
                              | spilled _ _ => simp only [PreservedMap.interp, PreservedMap.entryRes, hRest]
                              | inReg =>
                                  have hNe : l ≠ .x 8 := by
                                    intro hEq; subst hEq; simp at hNo
                                  simp only [PreservedMap.interp, PreservedMap.entryRes, l0_readLoc,
                                    hS'Other l hNe, hRest]
                        have hRetEq : retAddrRes (arm64L0MachineOpt false) qsortBodyCc
                            (fs.withSpOffset st.spOffset) st.retState s =
                            retAddrRes (arm64L0MachineOpt false) qsortBodyCc
                              (fs.withSpOffset st.spOffset) st.retState s' := by
                          simp only [retAddrRes, arm64L0MachineOpt]
                          split
                          · rfl
                          · cases st.retState with
                            | spilled _ _ => rfl
                            | inReg => rw [hS'Other .x30 (by decide)]
                        have hPairCanon : relaxableAdrpAddAt qsortCanonAtom 0x24 =
                            some (8#32, { offset := 0x24, kind := .adrpHi21, target := .atom qsortWrapCanonId 0, addend := 0 }) := by
                          decide
                        have hPcEq : (pl.atomAddr qsortCanonId + 0x20#64) + 4#64 =
                            pl.atomAddr qsortCanonId + BitVec.ofNat 64 0x24 := by
                          simpa using bodyBase_add_off (pl.atomAddr qsortCanonId) 4
                        rw [hPcEq]
                        simp only [L1StepRel, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
                          arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure,
                          wpOp, evalCorePureOp, emp_sepConj]
                        refine Entails.trans (sepConj_mono_left _ l1Ctx_extract_eff_ctx) ?_
                        refine Entails.trans
                          (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                              s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = 0#64⌝ ∗
                            (effErased ∗ ctx ∗ regsOwn (MachineRegs.ofState s) ∗
                              (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                               PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                               retAddrRes (arm64L0MachineOpt false) qsortBodyCc (fs.withSpOffset st.spOffset) st.retState s ∗
                               k (.int .w64 (envCtx.symAddr sym' + intToBv64 add') :: env))))
                          (by simp only [arm64StateOwnOpt, arm64TpidrOwnOpt]; sep_perm)
                          (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ => ?_)
                        have hStep2 :
                            Reaches onExit (pl.atomAddr qsortCanonId + BitVec.ofNat 64 0x24)
                              (ctx ∗ regsOwn (MachineRegs.ofState s) ∗
                                (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                                 PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                 retAddrRes (arm64L0MachineOpt false) qsortBodyCc (fs.withSpOffset st.spOffset) st.retState s ∗
                                 k (.int .w64 t :: env)))
                              cont := by
                          apply step_atom_adrpAdd (atom := qsortCanonAtom) (pl := pl) (off := 0x24)
                            hCode hPairCanon (by decide)
                          have hIdx : Reg.fromZRBits ((8#32).setWidth 5) = .gpr 8#5 := by decide
                          rw [hIdx]
                          have hCont' := hCont s' (.int .w64 t :: env)
                          rw [hPcEq] at hCont'
                          rw [reaches_iff_reachesEff_erased]
                          apply reachesEff_of_wpAtEff
                          refine Entails.trans ?_ hCont'
                          have hStepRel' :
                              (regsOwn rb' ∗
                               PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                               retAddrRes (arm64L0MachineOpt false) qsortBodyCc (fs.withSpOffset st.spOffset) st.retState s) ⊢
                              L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
                                (fs.withSpOffset st.spOffset)
                                (@LocMap.set Arm64Loc arm64LocDecEq
                                  (@LocMap.kill Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) (.x 8)) (.x 8) 0)
                                st.savedMap st.retState (.int .w64 t :: env) tr s' := by
                            simp only [L1StepRel, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
                              arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure,
                              arm64StateOwnOpt, arm64TpidrOwnOpt, Bool.false_eq_true, ↓reduceIte,
                              sepConj_emp, emp_sepConj]
                            rw [hPresEq st.savedMap hNotSaved, hRetEq, hRb'Eq]
                            refine pure_sepConj_intro_left ⟨?_, ?_, ?_⟩ (by sep_perm)
                            · intro (l : Arm64Loc) v hlu
                              change @LocMap.lookup Arm64Loc arm64LocDecEq _ l = some v at hlu
                              by_cases hl8 : l = .x 8
                              · subst hl8
                                rw [@LocMap.lookup_set_self Arm64Loc arm64LocDecEq] at hlu
                                have hv : v = 0 := (Option.some.inj hlu).symm
                                rw [hv]; exact hS'X8
                              · rw [@LocMap.lookup_set_ne Arm64Loc arm64LocDecEq _ (.x 8) l 0 hl8] at hlu
                                rw [@LocMap.lookup_kill_ne Arm64Loc arm64LocDecEq _ (.x 8) l hl8] at hlu
                                rw [@LocMap.lookup_shift Arm64Loc arm64LocDecEq] at hlu
                                rcases Option.map_eq_some_iff.mp hlu with ⟨v0, hlu0, rfl⟩
                                change Arm64Loc.readLoc s' l = envGet env v0
                                rw [hS'Other l hl8]
                                exact hMatch l v0 hlu0
                            · have hSp' : s'.sp = s.sp := by
                                have := congrArg Val.as64 (hS'Other .sp (by decide))
                                simpa [Arm64Loc.readLoc] using this
                              rw [hSp', hSpEq]; rfl
                            · rw [arm64ApplyRegs_tpidr, hTlsEq]
                          refine Entails.trans
                            (Q := (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                              (regsOwn rb' ∗
                               PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                               retAddrRes (arm64L0MachineOpt false) qsortBodyCc (fs.withSpOffset st.spOffset) st.retState s) ∗
                              k (.int .w64 t :: env)) ∗ (effErased ∗ ctx))
                            (by sep_perm)
                            (Entails.trans (sepConj_elim_left _ _)
                              (sepConj_mono_right _ (sepConj_mono_left _ hStepRel')))
                        rw [hTargetEq]
                        rw [reaches_iff_reachesEff_erased] at hStep2
                        exact wpAtEff_of_reachesEff hStep2
                | _ => simp at hPairChk
            | _ => simp at hPairChk
      · cases hChk'

private theorem qsortBody_step_call26
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {hints : Arm64AtomHints} {off : Nat} {r : RelocSite} {st st' : Arm64StepState}
    {sym : SymId} {ccId : CallConvId} {argVars : List VarId}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {rbBody : MachineRegs} {sp1 fakeRet : BitVec 64}
    {remCap maxCalleeStack : Nat} {calleeStack : Arm64AtomCalleeDesc → Nat}
    {fs : FrameState Arm64Loc} {env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hSp1Al : sp1.toNat % 16 = 0)
    (hRemCap : maxCalleeStack ≤ remCap)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCompat : BodyFsCompat rbBody sp1 fakeRet fs)
    (hCode : ctx ⊢ CodeAtomLoaded qsortCanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded qsortCanonAtom pl)
    (hNoGoFp : hints.goFpRedZone = false)
    (hFrame16 : hints.frameSize = 16)
    (hSite : (off = 0x578 ∧ r = { offset := 0x578, kind := .call26, target := .atom breakPatternsCanonId 0, addend := 0 }) ∨
             (off = 0xc74 ∧ r = { offset := 0xc74, kind := .call26, target := .atom partialInsertionSortCanonId 0, addend := 0 }))
    (hChk : checkArm64AtomCall26D64 qsortBodySynthAtom qsortBodyCcTable qsortBodyCc hints off st
      (.call sym ccId argVars) = some st')
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      qsortBodyCcTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hCont : ∀ (fs' : FrameState Arm64Loc) (s' : _root_.Arm64.State)
        (env' : List Val) (tr' : List (AsmCore.Effect RegWidth)),
      BodyFsCompat rbBody sp1 fakeRet fs' →
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
          (fs'.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        StackBelow sp1 remCap ∗
        k env') ⊢
      WpAtEff (fun out _ => onExit out) (((pl.atomAddr qsortCanonId + 0x20#64) + BitVec.ofNat 64 off) + 4#64) cont) :
    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
        (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
      StackBelow sp1 remCap ∗
      wpOp arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab (fun out _ => onExit out)
        (.call sym ccId argVars) env k) ⊢
    WpAtEff (fun out _ => onExit out) ((pl.atomAddr qsortCanonId + 0x20#64) + BitVec.ofNat 64 off) cont := by
  have hRelBody : relocSiteAt qsortBodySynthAtom.relocs off = some r := by
    rcases hSite with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hRelCanon : relocSiteAt qsortCanonAtom.relocs (off + 0x20) = some { r with offset := off + 0x20 } := by
    rcases hSite with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hNotPairCanon : isInRelaxablePair qsortCanonAtom (off + 0x20) = false := by
    rcases hSite with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hCanonMem : ({ r with offset := off + 0x20 } : RelocSite) ∈ qsortCanonAtom.relocs := by
    rcases hSite with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hKind : r.kind = .call26 := by rcases hSite with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  have hGe4 : 4 ≤ off := by rcases hSite with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  simp only [checkArm64AtomCall26D64, hRelBody, hNoGoFp, Bool.false_eq_true, ↓reduceIte] at hChk
  cases hFind : hints.callees.find? (fun c =>
      (c.sym == sym) && (c.ccId == ccId) && (c.target == r.target) && (c.addend == r.addend)) with
  | none => rw [hFind] at hChk; cases hChk
  | some desc =>
      rw [hFind] at hChk
      cases hCc : qsortBodyCcTable.lookup ccId with
      | none => rw [hCc] at hChk; cases hChk
      | some calleeCc =>
          rw [hCc] at hChk; dsimp only at hChk
          split at hChk
          · rename_i hCond
            injection hChk with hSt'Eq
            have hDescMem : desc ∈ hints.callees := List.mem_of_find?_eq_some hFind
            have hFindPred := List.find?_some hFind
            simp only [Bool.and_eq_true, beq_iff_eq] at hFindPred
            rcases hFindPred with ⟨⟨⟨hSymEq, hCcIdEq⟩, hTgtEq⟩, hAddEq⟩
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
              Option.isSome_iff_exists] at hCond
            rcases hCond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hw0⟩, _⟩, _⟩, hSpOff⟩,
              _⟩, ⟨⟨sig0, hSig0⟩, hNoX30⟩⟩, _⟩, hArgsChk⟩, hRetDisj⟩, hSavedOk⟩
            have hSpOff16 : st.spOffset = -16 := by omega
            let sig := { sig0 with stackNeed := calleeStack desc }
            have hSig : callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig :=
              callConvToCallSig?_withStack hSig0
            have hNeedLe : calleeStack desc ≤ remCap := Nat.le_trans (hStackLe desc hDescMem) hRemCap
            simp only [wpOp, v4_hasCall, v4_sepExistsT,
              v4_sepConj, v4_pure, v4_sepForallT, v4_sepImp]
            simp only [sepExists_sepConj_right]; apply sepExists_elim; intro spec
            refine Entails.trans (Q := ⌜envCtx.calls sym ccId spec⌝ ∗ _) (by sep_perm)
              (pure_sepConj_elim_left fun hEnvCall => ?_)
            obtain ⟨hNotUndef, hFnSpecBase⟩ := hCalls desc calleeCc sig spec hDescMem
              (by rw [hCcIdEq]; exact hCc) hSig (by rw [hSymEq, hCcIdEq]; exact hEnvCall)
            let dest := pl.callTargetAddend qsortCanonId (off + 0x20) r.target r.addend
            have hFnSpecDest : ctx ⊢ FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec) := by
              have h1 : ctx ⊢ (AtomVeneersLoaded qsortCanonAtom pl ∗
                  FnSpecAt onExit (pl.resolveTarget r.target r.addend) (V4CallSpec.toCallSpec sig spec)) := by
                rw [← hTgtEq, ← hAddEq]
                exact Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hVen hFnSpecBase)
              have h2 := atomVeneersLoaded_callTargetAddend (onExit := onExit)
                (atom := qsortCanonAtom) (pl := pl) (r := { r with offset := off + 0x20 })
                (spec := V4CallSpec.toCallSpec sig spec) hCanonMem (Or.inl hKind)
              exact Entails.trans h1 h2
            let pc := (pl.atomAddr qsortCanonId + 0x20#64) + BitVec.ofNat 64 off
            have hPcEq : pc = pl.atomAddr qsortCanonId + BitVec.ofNat 64 (off + 0x20) :=
              bodyBase_add_off (pl.atomAddr qsortCanonId) off
            have hWordCanon := codeAtomLoaded_word_singleReloc_of_notInPair
              (atom := qsortCanonAtom) (pl := pl) (off := off + 0x20) (r := { r with offset := off + 0x20 })
              hRelCanon hNotPairCanon (by decide)
            have hW0Canon : word32OfBytesLE qsortCanonAtom.bytes (off + 0x20) &&& 0xfc000000#32 = 0x94000000#32 := by
              rw [← qsortBody_word32_eq hGe4]; exact hw0
            refine Entails.trans (sepConj_mono_left _ l1Ctx_extract_eff_ctx) ?_
            have hCtxSplit : ctx ⊢ (CodeAtomLoaded qsortCanonAtom pl ∗
                FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec)) :=
              Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hCode hFnSpecDest)
            refine Entails.trans
              (Q := CodeAtomLoaded qsortCanonAtom pl ∗
                (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                 effErased ∗ arm64ModeCtx .erased ∗
                 FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec) ∗
                 L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
                   (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
                 StackBelow sp1 remCap ∗
                 spec.pre (envGetList env argVars) ∗
                 (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ k (retVals.reverse ++ env))))
              (by
                refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
                  (sepConj_mono_right _ hCtxSplit)))) (by sep_perm)) ?_
            refine Entails.trans (sepConj_mono_left _ hWordCanon) ?_
            rw [sepExists_sepConj_left]; apply sepExists_elim; intro wElf
            rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hSingle, hPcAl⟩ => ?_
            have hSingleComp := (singleRelocRealizesWord_iff _ _ _ _ _ _ _).mpr hSingle
            have hNotUndefR : pl.isUndefWeakTarget r.target = false := by rw [← hTgtEq]; exact hNotUndef
            simp only [singleRelocRealizesWord, hKind, hNotUndefR,
              Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, branchInRangeBV_iff, beq_iff_eq] at hSingleComp
            rcases hSingleComp with ⟨hRange, hWElfEq⟩
            have hDecBl : _root_.Arm64.decode wElf = some (.bl (dest - pc)) := by
              rw [hWElfEq, hPcEq]
              exact decode_branchWord_bl hW0Canon hRange
            have hDecodedBl : codeAt pc (leBytes32 wElf) ⊢ arm64DecodedAt pc (.bl (dest - pc)) := by
              unfold arm64DecodedAt
              refine Entails.trans ?_ (sepExists_intro _ wElf)
              exact pure_sepConj_intro_left ⟨by rw [hPcEq]; exact hPcAl, hDecBl, fun h => by cases h⟩ Entails.rfl
            simp only [L1StepRel, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
              arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure]
            refine Entails.trans
              (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                  s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = 0#64⌝ ∗
                (codeAt pc (leBytes32 wElf) ∗
                 l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                 effErased ∗ arm64ModeCtx .erased ∗
                 FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec) ∗
                 arm64StateOwnOpt false s ∗
                 PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                 retAddrRes (arm64L0MachineOpt false) qsortBodyCc (fs.withSpOffset st.spOffset) st.retState s ∗
                 StackBelow sp1 remCap ∗
                 spec.pre (envGetList env argVars) ∗
                 (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ k (retVals.reverse ++ env))))
              (by
                have hId : qsortCanonAtom.id = qsortCanonId := rfl
                rw [hId, ← hPcEq]; sep_perm)
              (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ => ?_)
            have hEvalBl : evalPureInstr? pc (.bl (dest - pc)) (MachineRegs.ofState s) =
                some (dest, (MachineRegs.ofState s).writeReg64 Reg.lr (pc + 4#64)) := by
              have hPcAdd : pc + (dest - pc) = dest := by bv_omega
              change some (pc + (dest - pc), _) = some (dest, _)
              rw [hPcAdd]
            refine Entails.trans (sepConj_mono_left _ hDecodedBl) ?_
            exact Entails.trans (by sep_perm)
              (bodyFnSpecCall_core (ctx := ctx) (cc := qsortBodyCc) (calleeCc := calleeCc)
                (pc := pc) (dest := dest) (insn := .bl (dest - pc)) (st := st) (st' := st')
                (argVars := argVars) (onExit := onExit) (rbBody := rbBody) (sp1 := sp1)
                (fakeRet := fakeRet) (remCap := remCap) (calleeNeed := calleeStack desc)
                (fs := fs) (env := env) (tr := tr) (s := s) (sig := sig) (spec := spec)
                (flavor := desc.flavor) (k := k) (cont := cont)
                hSp1Al hNeedLe hCompat hSpOff16 hSig hNoX30 hArgsChk hRetDisj
                hSavedOk hSt'Eq hMatch hSpEq hTlsEq hEvalBl rfl (fun _ => rfl) hCont)
          · cases hChk

private theorem qsortBody_step_blr
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {hints : Arm64AtomHints} {off : Nat} {rn : Reg} {st st' : Arm64StepState}
    {fnPtrVar : VarId} {ccId : CallConvId} {argVars : List VarId}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {rbBody : MachineRegs} {sp1 fakeRet : BitVec 64}
    {remCap maxCalleeStack : Nat} {indCalleeExtStack : Arm64IndCalleeDesc → Nat}
    {fs : FrameState Arm64Loc} {env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hSp1Al : sp1.toNat % 16 = 0)
    (hRemCap : maxCalleeStack ≤ remCap)
    (hIndExtStackLe : ∀ d ∈ hints.indCalleesExt, indCalleeExtStack d ≤ maxCalleeStack)
    (hCompat : BodyFsCompat rbBody sp1 fakeRet fs)
    (hNoGoFp : hints.goFpRedZone = false)
    (hFrame16 : hints.frameSize = 16)
    (hIndCallsNil : hints.indCalls = [])
    (hIndCalleesNil : hints.indCallees = [])
    (hCodeAt : ctx ⊢ arm64DecodedAt ((pl.atomAddr qsortCanonId + 0x20#64) + BitVec.ofNat 64 off) (.blr rn))
    (hChk : checkArm64AtomBlr qsortBodyCcTable qsortBodyCc hints off (.blr rn) st
      (.callInd fnPtrVar ccId argVars) = some st')
    (hCallsIndExt : ∀ (desc : Arm64IndCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalleesExt →
      qsortBodyCcTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeExtStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec))
    (hCont : ∀ (fs' : FrameState Arm64Loc) (s' : _root_.Arm64.State)
        (env' : List Val) (tr' : List (AsmCore.Effect RegWidth)),
      BodyFsCompat rbBody sp1 fakeRet fs' →
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
          (fs'.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        StackBelow sp1 remCap ∗
        k env') ⊢
      WpAtEff (fun out _ => onExit out) (((pl.atomAddr qsortCanonId + 0x20#64) + BitVec.ofNat 64 off) + 4#64) cont) :
    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
        (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
      StackBelow sp1 remCap ∗
      wpOp arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab (fun out _ => onExit out)
        (.callInd fnPtrVar ccId argVars) env k) ⊢
    WpAtEff (fun out _ => onExit out) ((pl.atomAddr qsortCanonId + 0x20#64) + BitVec.ofNat 64 off) cont := by
  let pc := (pl.atomAddr qsortCanonId + 0x20#64) + BitVec.ofNat 64 off
  simp only [checkArm64AtomBlr, hIndCallsNil, hIndCalleesNil, List.find?_nil,
    hNoGoFp, Bool.false_eq_true, ↓reduceIte] at hChk
  cases hLoc : arm64GprLoc? rn with
  | none => rw [hLoc] at hChk; cases hChk
  | some fnLoc =>
      rw [hLoc] at hChk
      cases hFind : hints.indCalleesExt.find? (fun c => (c.off == off) && (c.ccId == ccId)) with
      | none => rw [hFind] at hChk; cases hChk
      | some desc =>
          rw [hFind] at hChk
          cases hCc : qsortBodyCcTable.lookup ccId with
          | none => rw [hCc] at hChk; cases hChk
          | some calleeCc =>
              rw [hCc] at hChk; dsimp only at hChk
              split at hChk
              · rename_i hCond
                injection hChk with hSt'Eq
                have hDescMem : desc ∈ hints.indCalleesExt := List.mem_of_find?_eq_some hFind
                have hFindPred := List.find?_some hFind
                simp only [Bool.and_eq_true, beq_iff_eq] at hFindPred
                rcases hFindPred with ⟨_, hCcIdEq⟩
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
                  Option.isSome_iff_exists] at hCond
                rcases hCond with ⟨⟨⟨⟨⟨⟨⟨⟨hFnLu, _⟩, _⟩, hSpOff⟩, ⟨sig0, hSig0⟩⟩,
                  hNoX30⟩, hArgsChk⟩, hRetDisj⟩, hSavedOk⟩
                have hSpOff16 : st.spOffset = -16 := by omega
                let sig := { sig0 with stackNeed := indCalleeExtStack desc }
                have hSig : callConvToCallSig? calleeCc (indCalleeExtStack desc) desc.flavor = some sig :=
                  callConvToCallSig?_withStack hSig0
                have hNeedLe : indCalleeExtStack desc ≤ remCap :=
                  Nat.le_trans (hIndExtStackLe desc hDescMem) hRemCap
                let dest := (envGet env fnPtrVar).as64
                simp only [wpOp, arm64V4Arch_emitLeak_erased, v4_hasCallInd, v4_sepExistsT,
                  v4_sepConj, v4_pure, v4_sepForallT, v4_sepImp, v4_bupd, emp_sepConj]
                refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_l _ _)))
                  (Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _))
                    (Entails.trans (bupd_frame_l _ _)
                      (Entails.trans (bupd_mono ?_)
                        (AtomSep.Effects.instElimBupdWpAtEff (fun out _ => onExit out) pc _).1)))
                simp only [sepExists_sepConj_right]; apply sepExists_elim; intro spec
                refine Entails.trans (Q := ⌜envCtx.callsInd dest ccId spec⌝ ∗ _) (by sep_perm)
                  (pure_sepConj_elim_left fun hEnvCall => ?_)
                have hFnSpecDest : ctx ⊢ FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec) :=
                  hCallsIndExt desc calleeCc sig dest spec hDescMem (by rw [hCcIdEq]; exact hCc) hSig
                    (by rw [hCcIdEq]; exact hEnvCall)
                have hCtxSplit : ctx ⊢ (arm64DecodedAt pc (.blr rn) ∗
                    FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec)) :=
                  Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hCodeAt hFnSpecDest)
                refine Entails.trans (sepConj_mono_left _ l1Ctx_extract_eff_ctx) ?_
                simp only [L1StepRel, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
                  arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure]
                refine Entails.trans
                  (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                      s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = 0#64⌝ ∗
                    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                     effErased ∗ arm64ModeCtx .erased ∗ arm64DecodedAt pc (.blr rn) ∗
                     FnSpecAt onExit dest (V4CallSpec.toCallSpec sig spec) ∗
                     arm64StateOwnOpt false s ∗
                     PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                     retAddrRes (arm64L0MachineOpt false) qsortBodyCc (fs.withSpOffset st.spOffset) st.retState s ∗
                     StackBelow sp1 remCap ∗
                     spec.pre (envGetList env argVars) ∗
                     (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ k (retVals.reverse ++ env))))
                  (by
                    refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
                      (sepConj_mono_right _ hCtxSplit)))) (by sep_perm))
                  (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ => ?_)
                have hTgtEq : (MachineRegs.ofState s).readReg64 rn = dest := by
                  have h1 := hMatch fnLoc fnPtrVar (by simpa [arm64Lookup] using hFnLu)
                  cases rn with
                  | gpr idx =>
                      simp only [arm64GprLoc?] at hLoc
                      split at hLoc
                      · rename_i hLt
                        injection hLoc with hFnEq; subst hFnEq
                        have h2 : (MachineRegs.ofState s).readReg64 (.gpr idx) =
                            (Arm64Loc.readLoc s (.x ⟨idx.toNat, hLt⟩)).as64 := by
                          have hNe31 : (idx == 31#5) = false :=
                            beq_false_of_ne (fun h => by
                              have := congrArg BitVec.toNat h; simp at this; omega)
                          simp [Arm64Loc.readLoc, MachineRegs.readReg64, MachineRegs.readGpr_ofState,
                            hNe31]
                        rw [h2, h1]
                      · cases hLoc
                  | xzr => simp [arm64GprLoc?] at hLoc
                  | sp => simp [arm64GprLoc?] at hLoc
                have hEvalBlr : evalPureInstr? pc (.blr rn) (MachineRegs.ofState s) =
                    some (dest, (MachineRegs.ofState s).writeReg64 Reg.lr (pc + 4#64)) := by
                  rw [← hTgtEq]; rfl
                exact bodyFnSpecCall_core (ctx := ctx) (cc := qsortBodyCc) (calleeCc := calleeCc)
                  (pc := pc) (dest := dest) (insn := .blr rn) (st := st) (st' := st')
                  (argVars := argVars) (onExit := onExit) (rbBody := rbBody) (sp1 := sp1)
                  (fakeRet := fakeRet) (remCap := remCap) (calleeNeed := indCalleeExtStack desc)
                  (fs := fs) (env := env) (tr := tr) (s := s) (sig := sig) (spec := spec)
                  (flavor := desc.flavor) (k := k) (cont := cont)
                  hSp1Al hNeedLe hCompat hSpOff16 hSig hNoX30 hArgsChk hRetDisj
                  hSavedOk hSt'Eq hMatch hSpEq hTlsEq hEvalBlr rfl (fun _ => rfl) hCont
              · cases hChk

/-! ## 6. Non-Reloc Instruction Step & Block-Level Induction -/

private theorem sp_aligned_of_offset {sp : BitVec 64} {off : Int}
    (hSp : sp.toNat % 16 = 0) (hOff : off % 16 = 0) :
    ((sp + intToBv64 off) &&& 0xf#64) == 0#64 := by
  have h16 : (sp + intToBv64 off).toNat % 16 = 0 := by
    have hBvToNat : (intToBv64 off).toNat % 16 = 0 := by
      have hEq : (intToBv64 off).toNat = (off % ((2 ^ 64 : Nat) : Int)).toNat := by
        simp [intToBv64, BitVec.toNat_ofInt]
      rw [hEq]; omega
    rw [BitVec.toNat_add]; omega
  rw [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have hMask : (0xf#64 : BitVec 64).toNat = 15 := rfl
  rw [hMask, Nat.and_two_pow_sub_one_eq_mod _ 4]
  simpa using h16

private theorem checkArm64Insn_pcIrrel (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st : Arm64StepState) (ops : List Op)
    (hIrrel : insnPcIrrel insn = true) :
    checkArm64Insn lm cc pc insn st ops = checkArm64Insn lm cc 0#64 insn st ops := by
  unfold checkArm64Insn
  have hMem : checkArm64MemInsn lm cc pc insn st ops = checkArm64MemInsn lm cc 0#64 insn st ops := by
    cases insn with
    | adr _ _ _ => simp [insnPcIrrel] at hIrrel
    | stp w _ _ _ => cases w <;> rfl
    | addSubImm w _ rd rn _ _ => cases w <;> cases rd <;> cases rn <;> rfl
    | ldarStlr _ isLoad _ _ => cases isLoad <;> rfl
    | _ => rfl
  rw [hMem]

private theorem qsortBody_step_noReloc
    {ctx : SepProp} [SepPersistent ctx]
    {pc : BitVec 64} {insn : Instr}
    {st st' : Arm64StepState} {freeSlots freeSlots' : List Int} {remOps opsRest : List Op}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {rbBody : MachineRegs} {sp1 fakeRet : BitVec 64}
    {fs : FrameState Arm64Loc} {env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} {F : SepProp} {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hSp1Al : sp1.toNat % 16 = 0)
    (hCompat : BodyFsCompat rbBody sp1 fakeRet fs)
    (hNoTp : insnUsesTpidr insn = false)
    (hNoSimd : qsortBodyNoSimdInsn insn = true)
    (hCodeAt : ctx ⊢ arm64DecodedAt pc insn)
    (hStep :
      checkArm64AtomNoRelocStep qsortBodyCc (some (-16 : Int)) insn st freeSlots remOps = some (st', freeSlots', opsRest) ∨
      checkArm64AtomMixedStep qsortBodyCc (some (-16 : Int)) insn st freeSlots remOps = some (st', freeSlots', opsRest) ∨
      (checkArm64FramePtrSetup qsortBodyCc insn st [] = some st' ∧ freeSlots' = freeSlots ∧ opsRest = remOps))
    (hCont : ∀ (s' : _root_.Arm64.State) (env' : List Val) (tr' : List (AsmCore.Effect RegWidth)),
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
          (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        F ∗ freeSlotsRes (sp1 + 0x10#64) freeSlots' ∗
        wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab (fun out _ => onExit out)
          opsRest env' k) ⊢
      WpAtEff (fun out _ => onExit out) (pc + 4#64) cont) :
    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
        (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
      F ∗ freeSlotsRes (sp1 + 0x10#64) freeSlots ∗
      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab (fun out _ => onExit out)
        remOps env k) ⊢
    WpAtEff (fun out _ => onExit out) pc cont := by
  have hEntrySpAl : (sp1 + 0x10#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_add]; change (sp1.toNat + 16) % 2 ^ 64 % 16 = 0; omega
  have hEntrySpAlFs : fs.entrySp.toNat % 16 = 0 := by rw [hCompat.1]; exact hEntrySpAl
  have hAb0 : fs.ab 0 = fs.entrySp + intToBv64 (-16 : Int) := by
    rw [hCompat.2.2.1, hCompat.1]; dsimp only [intToBv64]; bv_omega
  have hSavedTy : ∀ l : Arm64Loc, (fs.savedPreserved l).ty = l.ty := hCompat.2.2.2.2.1
  haveI : SepPersistent (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx)) :=
    l1Ctx_pers (arm64L0MachineOpt false) .erased (effErased ∗ ctx)
  have hL1CtxAll : l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ⊢
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
       arm64ModeCtx .erased ∗ arm64DecodedAt pc insn) := by
    refine Entails.trans l1Ctx_extract_eff_ctx ?_
    refine sepConj_mono_right _ ?_
    refine Entails.trans (Q := arm64ModeCtx .erased ∗ ctx) (by sep_perm) (sepConj_mono_right _ hCodeAt)
  -- Helper 1: discharge any single-instruction step simulation consuming prefix `ops1`
  have finishInsnSim : ∀ (ops1 : List Op),
      ops1 ++ opsRest = remOps → freeSlots' = freeSlots →
      ((l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
          arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗
          L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
            (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
          wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab (fun out _ => onExit out) ops1 env
            (fun env' => (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
              F ∗ freeSlotsRes (sp1 + 0x10#64) freeSlots) ∗
              wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab
                (fun out _ => onExit out) opsRest env' k)) ⊢
        (arm64L0MachineOpt false).wpAtEffAt (fun out _ => onExit out) pc (pc + 4#64)
          (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
            L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
              (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env' tr' s' ∗
            (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
              F ∗ freeSlotsRes (sp1 + 0x10#64) freeSlots) ∗
            wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab
              (fun out _ => onExit out) opsRest env' k)) →
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
          (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
        F ∗ freeSlotsRes (sp1 + 0x10#64) freeSlots ∗
        wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab (fun out _ => onExit out)
          remOps env k) ⊢
      WpAtEff (fun out _ => onExit out) pc cont := by
    intro ops1 hApp hFsEq hStepSim
    subst freeSlots'; rw [← hApp]
    let Frame := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗ F ∗ freeSlotsRes (sp1 + 0x10#64) freeSlots
    have hWpSplit := wpOps_append arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab
      (fun out _ => onExit out) ops1 opsRest env k
    have hWpFrame := wpOps_frame_l arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab
      (fun out _ => onExit out) (arm64WpSyscall_frame_erased { tlsBase := 0#64 } (fun out _ => onExit out))
      Frame ops1 env (fun env' => wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab
        (fun out _ => onExit out) opsRest env' k)
    refine Entails.trans (sepConj_mono_left _ (Entails.trans (Entails.of_eq (pers_dup _))
      (sepConj_mono_left _ hL1CtxAll))) ?_
    refine Entails.trans
      (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
          arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗
          L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
            (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
          wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab (fun out _ => onExit out) ops1 env
            (fun env' => Frame ∗ wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab
              (fun out _ => onExit out) opsRest env' k))
      (by
        rw [hWpSplit]
        refine Entails.trans
          (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
            arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗
            L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
              (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
            (Frame ∗ wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab (fun out _ => onExit out) ops1 env
              (fun env' => wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab
                (fun out _ => onExit out) opsRest env' k)))
          (by dsimp only [Frame]; sep_perm)
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hWpFrame))))) ?_
    refine Entails.trans hStepSim ?_
    simp only [L0Machine.wpAtEffAt, v4_sepConj, v4_pure]
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_)) wpAtEff_bind
    refine Entails.trans (sepConj_elim_right _ _) (pure_sepConj_elim_left fun hPc' => ?_)
    subst pc'
    apply sepExists_elim; intro s'
    apply sepExists_elim; intro env'
    apply sepExists_elim; intro tr'
    exact Entails.trans (by sep_perm) (hCont s' env' tr')
  -- Helper 2: extract `s.sp = (fs.withSpOffset st.spOffset).currentSp` from `L1StepRel`
  have extractSpEq : ∀ (P : SepProp) (Q : SepProp),
      (s.sp = (fs.withSpOffset st.spOffset).currentSp →
        (L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
          (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗ P) ⊢ Q) →
      (L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
        (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗ P) ⊢ Q := by
    intro P Q hF
    have hPeek : L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
        (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ⊢
        ⌜s.sp = (fs.withSpOffset st.spOffset).currentSp⌝ ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
          (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s := by
      simp only [L1StepRel, l0_readSp, v4_sepConj, v4_pure]
      refine pure_sepConj_elim_left fun hAll =>
        pure_sepConj_intro_left hAll.2.1 (pure_sepConj_intro_left hAll Entails.rfl)
    refine Entails.trans (sepConj_mono_left _ hPeek) ?_
    rw [sepConj_assoc]; exact pure_sepConj_elim_left hF
  rcases hStep with hNoRel | hMixed | ⟨hFp, rfl, rfl⟩
  · -- Case 1: `checkArm64AtomNoRelocStep`
    unfold checkArm64AtomNoRelocStep at hNoRel
    cases hStp : checkArm64PrologueStpSpill qsortBodyCc insn st with
    | some p =>
        rcases p with ⟨eaOff, st1⟩
        rw [hStp] at hNoRel; dsimp only at hNoRel
        split at hNoRel
        · rename_i hMod16
          have hMod16' : st.spOffset % 16 = 0 := of_decide_eq_true hMod16
          cases hr1 : removeSlot? eaOff freeSlots with
          | none => rw [hr1] at hNoRel; cases hNoRel
          | some fs1 =>
              rw [hr1] at hNoRel; dsimp only at hNoRel
              cases hr2 : removeSlot? (eaOff + 8) fs1 with
              | none => rw [hr2] at hNoRel; cases hNoRel
              | some fs2 =>
                  rw [hr2] at hNoRel
                  simp only [Option.some.injEq, Prod.mk.injEq] at hNoRel
                  rcases hNoRel with ⟨rfl, rfl, rfl⟩
                  refine Entails.trans (by sep_perm) (extractSpEq _ _ fun hSpEq => ?_)
                  have hSpAl : (s.sp &&& 0xf#64) == 0#64 := by
                    rw [hSpEq, FrameState.withSpOffset, FrameState.currentSp, hCompat.1]
                    exact sp_aligned_of_offset hEntrySpAl hMod16'
                  have hSound := checkArm64PrologueStpSpill_soundOpt false .erased (effErased ∗ ctx)
                    { tlsBase := 0#64 } qsortBodyCc (fun out _ => onExit out) pc insn st st1 eaOff
                    fs env tr s hStp hSpAl
                  have hFreeEq : freeSlotsRes (sp1 + 0x10#64) freeSlots =
                      (ptsToUninit (fs.entrySp + intToBv64 eaOff) 8 ∗
                       ptsToUninit (fs.entrySp + intToBv64 (eaOff + 8)) 8 ∗
                       freeSlotsRes (sp1 + 0x10#64) fs2) := by
                    rw [removeSlot?_sound (sp1 + 0x10#64) eaOff freeSlots fs1 hr1,
                        removeSlot?_sound (sp1 + 0x10#64) (eaOff + 8) fs1 fs2 hr2, hCompat.1]
                  have hW1 : ptsToUninit (fs.entrySp + intToBv64 eaOff) 8 ⊢
                      wpWritable AtomSep.IPM.instIpmLogicAtomSep (fs.entrySp + intToBv64 eaOff) 8 :=
                    sepOr_intro_left _ _
                  have hW2 : ptsToUninit (fs.entrySp + intToBv64 (eaOff + 8)) 8 ⊢
                      wpWritable AtomSep.IPM.instIpmLogicAtomSep (fs.entrySp + intToBv64 (eaOff + 8)) 8 :=
                    sepOr_intro_left _ _
                  rw [hFreeEq]
                  let Rem := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                    F ∗ freeSlotsRes (sp1 + 0x10#64) fs2 ∗
                    wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab (fun out _ => onExit out)
                      remOps env k
                  refine Entails.trans
                    (Q := (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                        arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗ emp ∗
                        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
                          (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
                        wpWritable AtomSep.IPM.instIpmLogicAtomSep (fs.entrySp + intToBv64 eaOff) 8 ∗
                        wpWritable AtomSep.IPM.instIpmLogicAtomSep (fs.entrySp + intToBv64 (eaOff + 8)) 8) ∗ Rem)
                    (by
                      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _
                        (Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_left _ hL1CtxAll)))) ?_
                      dsimp only [Rem]
                      refine Entails.trans (Q := (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                          arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗ emp ∗
                          L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
                            (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
                          ptsToUninit (fs.entrySp + intToBv64 eaOff) 8 ∗
                          ptsToUninit (fs.entrySp + intToBv64 (eaOff + 8)) 8) ∗
                          (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                           F ∗ freeSlotsRes (sp1 + 0x10#64) fs2 ∗
                           wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab (fun out _ => onExit out)
                             remOps env k))
                        (by sep_perm)
                        (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono hW1 hW2)))))))) ?_
                  refine Entails.trans (sepConj_mono_left _ hSound) ?_
                  simp only [L0Machine.wpAtEffAt, arm64L0MachineOpt_wpAtEff_eq, v4_sepConj, v4_pure]
                  refine Entails.trans (wpAtEff_frame _) ?_
                  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
                  refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_)) wpAtEff_bind
                  refine Entails.trans (sepConj_elim_right _ _) ?_
                  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hPc' => ?_
                  subst pc'
                  rw [sepExists_sepConj_left]; apply sepExists_elim; intro s'
                  rw [sepExists_sepConj_left]; apply sepExists_elim; intro tr'
                  exact Entails.trans (by dsimp only [Rem]; sep_perm) (hCont s' env tr')
        · cases hNoRel
    | none =>
      rw [hStp] at hNoRel; dsimp only at hNoRel
      cases hStr : checkArm64PrologueStrSpill qsortBodyCc insn st with
      | some p =>
          rcases p with ⟨eaOff, st1⟩
          rw [hStr] at hNoRel; dsimp only at hNoRel
          split at hNoRel
          · rename_i hMod16
            have hMod16' : st.spOffset % 16 = 0 := of_decide_eq_true hMod16
            cases hr1 : removeSlot? eaOff freeSlots with
            | none => rw [hr1] at hNoRel; cases hNoRel
            | some fs1 =>
                rw [hr1] at hNoRel
                simp only [Option.some.injEq, Prod.mk.injEq] at hNoRel
                rcases hNoRel with ⟨rfl, rfl, rfl⟩
                refine Entails.trans (by sep_perm) (extractSpEq _ _ fun hSpEq => ?_)
                have hSpAl : (s.sp &&& 0xf#64) == 0#64 := by
                  rw [hSpEq, FrameState.withSpOffset, FrameState.currentSp, hCompat.1]
                  exact sp_aligned_of_offset hEntrySpAl hMod16'
                have hSound := checkArm64PrologueStrSpill_soundOpt false .erased (effErased ∗ ctx)
                  { tlsBase := 0#64 } qsortBodyCc (fun out _ => onExit out) pc insn st st1 eaOff
                  fs env tr s hStr hSpAl
                have hFreeEq : freeSlotsRes (sp1 + 0x10#64) freeSlots =
                    (ptsToUninit (fs.entrySp + intToBv64 eaOff) 8 ∗ freeSlotsRes (sp1 + 0x10#64) fs1) := by
                  rw [removeSlot?_sound (sp1 + 0x10#64) eaOff freeSlots fs1 hr1, hCompat.1]
                rw [hFreeEq]
                let Rem := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                  F ∗ freeSlotsRes (sp1 + 0x10#64) fs1 ∗
                  wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab (fun out _ => onExit out)
                    remOps env k
                have hW1 : ptsToUninit (fs.entrySp + intToBv64 eaOff) 8 ⊢
                    wpWritable AtomSep.IPM.instIpmLogicAtomSep (fs.entrySp + intToBv64 eaOff) 8 :=
                  sepOr_intro_left _ _
                refine Entails.trans
                  (Q := (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                      arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗ emp ∗
                      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
                        (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
                      wpWritable AtomSep.IPM.instIpmLogicAtomSep (fs.entrySp + intToBv64 eaOff) 8) ∗ Rem)
                  (by
                    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _
                      (Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_left _ hL1CtxAll)))) ?_
                    dsimp only [Rem]
                    refine Entails.trans (Q := (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                        arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗ emp ∗
                        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
                          (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
                        ptsToUninit (fs.entrySp + intToBv64 eaOff) 8) ∗
                        (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                         F ∗ freeSlotsRes (sp1 + 0x10#64) fs1 ∗
                         wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab (fun out _ => onExit out)
                           remOps env k))
                      (by sep_perm)
                      (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                        (sepConj_mono_right _ (sepConj_mono_right _ hW1))))))) ?_
                refine Entails.trans (sepConj_mono_left _ hSound) ?_
                simp only [L0Machine.wpAtEffAt, arm64L0MachineOpt_wpAtEff_eq, v4_sepConj, v4_pure]
                refine Entails.trans (wpAtEff_frame _) ?_
                refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
                refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_)) wpAtEff_bind
                refine Entails.trans (sepConj_elim_right _ _) ?_
                rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hPc' => ?_
                subst pc'
                rw [sepExists_sepConj_left]; apply sepExists_elim; intro s'
                rw [sepExists_sepConj_left]; apply sepExists_elim; intro tr'
                exact Entails.trans (by dsimp only [Rem]; sep_perm) (hCont s' env tr')
          · cases hNoRel
      | none =>
        rw [hStr] at hNoRel; dsimp only at hNoRel
        cases hLdp : checkArm64EpilogueLdpReload qsortBodyCc insn st with
        | some p =>
            rcases p with ⟨eaOff, st1⟩
            rw [hLdp] at hNoRel; dsimp only at hNoRel
            split at hNoRel
            · rename_i hMod16
              have hMod16' : st.spOffset % 16 = 0 := of_decide_eq_true hMod16
              simp only [Option.some.injEq, Prod.mk.injEq] at hNoRel
              rcases hNoRel with ⟨rfl, rfl, rfl⟩
              refine Entails.trans (by sep_perm) (extractSpEq _ _ fun hSpEq => ?_)
              have hSpAl : (s.sp &&& 0xf#64) == 0#64 := by
                rw [hSpEq, FrameState.withSpOffset, FrameState.currentSp, hCompat.1]
                exact sp_aligned_of_offset hEntrySpAl hMod16'
              have hSound := checkArm64EpilogueLdpReload_soundOpt false .erased (effErased ∗ ctx)
                { tlsBase := 0#64 } qsortBodyCc (fun out _ => onExit out) pc insn st st1 eaOff
                fs env tr s hLdp hSpAl hSavedTy
              let Rem := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                F ∗ freeSlotsRes (sp1 + 0x10#64) freeSlots ∗
                wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab (fun out _ => onExit out)
                  remOps env k
              refine Entails.trans
                (Q := (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                    arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗ emp ∗
                    L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
                      (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s) ∗ Rem)
                (by
                  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _
                    (Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_left _ hL1CtxAll)))) ?_
                  dsimp only [Rem]; sep_perm) ?_
              refine Entails.trans (sepConj_mono_left _ hSound) ?_
              simp only [L0Machine.wpAtEffAt, arm64L0MachineOpt_wpAtEff_eq, v4_sepConj, v4_pure]
              refine Entails.trans (wpAtEff_frame _) ?_
              refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
              refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_)) wpAtEff_bind
              refine Entails.trans (sepConj_elim_right _ _) ?_
              rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hPc' => ?_
              subst pc'
              rw [sepExists_sepConj_left]; apply sepExists_elim; intro s'
              rw [sepExists_sepConj_left]; apply sepExists_elim; intro tr'
              rw [sepExists_sepConj_left]; apply sepExists_elim; intro bs1
              rw [sepExists_sepConj_left]; apply sepExists_elim; intro bs2
              refine Entails.trans (Q := ⌜bs1.length = 8 ∧ bs2.length = 8⌝ ∗ _) (by sep_perm)
                (pure_sepConj_elim_left fun ⟨hbs1, hbs2⟩ => ?_)
              have hu1 : ptsTo (fs.entrySp + intToBv64 eaOff) .full bs1 ⊢ |==> ptsToUninit (fs.entrySp + intToBv64 eaOff) 8 := by
                rw [← hbs1]; exact ptsTo_uninit_of_full _ _
              have hu2 : ptsTo (fs.entrySp + intToBv64 (eaOff + 8)) .full bs2 ⊢ |==> ptsToUninit (fs.entrySp + intToBv64 (eaOff + 8)) 8 := by
                rw [← hbs2]; exact ptsTo_uninit_of_full _ _
              refine Entails.trans
                (Q := |==> (ptsToUninit (fs.entrySp + intToBv64 eaOff) 8 ∗
                  (|==> (ptsToUninit (fs.entrySp + intToBv64 (eaOff + 8)) 8 ∗
                    L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
                      (fs.withSpOffset st1.spOffset) st1.locMap st1.savedMap st1.retState env tr' s' ∗ Rem))))
                (by
                  refine Entails.trans (Q := ptsTo (fs.entrySp + intToBv64 eaOff) .full bs1 ∗
                      (ptsTo (fs.entrySp + intToBv64 (eaOff + 8)) .full bs2 ∗
                      (L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
                        (fs.withSpOffset st1.spOffset) st1.locMap st1.savedMap st1.retState env tr' s' ∗ Rem)))
                    (by sep_perm) ?_
                  refine Entails.trans (sepConj_mono hu1 (Entails.trans (sepConj_mono_left _ hu2) (bupd_frame_r _ _)))
                    (bupd_frame_r _ _)) ?_
              refine Entails.trans (bupd_mono ?_) (L0Machine.wpAtEff_bupd (arm64L0MachineOpt false))
              refine Entails.trans (bupd_frame_l _ _) ?_
              refine Entails.trans (bupd_mono ?_) (L0Machine.wpAtEff_bupd (arm64L0MachineOpt false))
              refine Entails.trans ?_ (hCont s' env tr')
              simp only [freeSlotsRes, hCompat.1]
              dsimp only [Rem]; sep_perm
            · cases hNoRel
        | none =>
          rw [hLdp] at hNoRel; dsimp only at hNoRel
          cases hLdr : checkArm64EpilogueLdrReload qsortBodyCc insn st with
          | some p =>
              rcases p with ⟨eaOff, st1⟩
              rw [hLdr] at hNoRel; dsimp only at hNoRel
              split at hNoRel
              · rename_i hMod16
                have hMod16' : st.spOffset % 16 = 0 := of_decide_eq_true hMod16
                simp only [Option.some.injEq, Prod.mk.injEq] at hNoRel
                rcases hNoRel with ⟨rfl, rfl, rfl⟩
                refine Entails.trans (by sep_perm) (extractSpEq _ _ fun hSpEq => ?_)
                have hSpAl : (s.sp &&& 0xf#64) == 0#64 := by
                  rw [hSpEq, FrameState.withSpOffset, FrameState.currentSp, hCompat.1]
                  exact sp_aligned_of_offset hEntrySpAl hMod16'
                have hSound := checkArm64EpilogueLdrReload_soundOpt false .erased (effErased ∗ ctx)
                  { tlsBase := 0#64 } qsortBodyCc (fun out _ => onExit out) pc insn st st1 eaOff
                  fs env tr s hLdr hSpAl hSavedTy
                let Rem := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                  F ∗ freeSlotsRes (sp1 + 0x10#64) freeSlots ∗
                  wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab (fun out _ => onExit out)
                    remOps env k
                refine Entails.trans
                  (Q := (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                      arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗ emp ∗
                      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
                        (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s) ∗ Rem)
                  (by
                    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _
                      (Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_left _ hL1CtxAll)))) ?_
                    dsimp only [Rem]; sep_perm) ?_
                refine Entails.trans (sepConj_mono_left _ hSound) ?_
                simp only [L0Machine.wpAtEffAt, arm64L0MachineOpt_wpAtEff_eq, v4_sepConj, v4_pure]
                refine Entails.trans (wpAtEff_frame _) ?_
                refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
                refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_)) wpAtEff_bind
                refine Entails.trans (sepConj_elim_right _ _) ?_
                rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hPc' => ?_
                subst pc'
                rw [sepExists_sepConj_left]; apply sepExists_elim; intro s'
                rw [sepExists_sepConj_left]; apply sepExists_elim; intro tr'
                rw [sepExists_sepConj_left]; apply sepExists_elim; intro bs
                refine Entails.trans (Q := ⌜bs.length = 8⌝ ∗ _) (by sep_perm)
                  (pure_sepConj_elim_left fun hbs => ?_)
                have hu : ptsTo (fs.entrySp + intToBv64 eaOff) .full bs ⊢ |==> ptsToUninit (fs.entrySp + intToBv64 eaOff) 8 := by
                  rw [← hbs]; exact ptsTo_uninit_of_full _ _
                refine Entails.trans
                  (Q := |==> (ptsToUninit (fs.entrySp + intToBv64 eaOff) 8 ∗
                    L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
                      (fs.withSpOffset st1.spOffset) st1.locMap st1.savedMap st1.retState env tr' s' ∗ Rem))
                  (by
                    refine Entails.trans (Q := ptsTo (fs.entrySp + intToBv64 eaOff) .full bs ∗
                        (L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
                          (fs.withSpOffset st1.spOffset) st1.locMap st1.savedMap st1.retState env tr' s' ∗ Rem))
                      (by sep_perm) (Entails.trans (sepConj_mono_left _ hu) (bupd_frame_r _ _))) ?_
                refine Entails.trans (bupd_mono ?_) (L0Machine.wpAtEff_bupd (arm64L0MachineOpt false))
                refine Entails.trans ?_ (hCont s' env tr')
                simp only [freeSlotsRes, hCompat.1]
                dsimp only [Rem]; sep_perm
              · cases hNoRel
          | none =>
            rw [hLdr] at hNoRel; dsimp only at hNoRel
            cases hSvc : checkArm64AtomSvc qsortBodyCc insn st remOps with
            | some _ =>
                cases insn with
                | system isHalt imm =>
                    cases isHalt with
                    | true => simp [checkArm64AtomSvc] at hSvc
                    | false =>
                        by_cases hi : imm = 0#16
                        · subst hi; simp [insnUsesTpidr] at hNoTp
                        · simp [checkArm64AtomSvc, hi] at hSvc
                | _ => simp [checkArm64AtomSvc] at hSvc
            | none =>
              rw [hSvc] at hNoRel; dsimp only at hNoRel
              split at hNoRel
              · rename_i hIrrel
                cases hInsn : findArm64InsnSplit .erased qsortBodyCc 0#64 insn st remOps with
                | some res =>
                    rcases res with ⟨st1, ops1, ops2⟩
                    rw [hInsn] at hNoRel; simp only [Option.some.injEq, Prod.mk.injEq] at hNoRel
                    rcases hNoRel with ⟨rfl, rfl, rfl⟩
                    obtain ⟨hChk0, hApp⟩ := findArm64InsnSplit_sound .erased qsortBodyCc 0#64 insn st st1 remOps ops1 ops2 hInsn
                    have hChkPc : checkArm64Insn .erased qsortBodyCc pc insn st ops1 = some st1 := by
                      rw [checkArm64Insn_pcIrrel .erased qsortBodyCc pc insn st ops1 hIrrel]; exact hChk0
                    exact finishInsnSim ops1 hApp rfl
                      (checkArm64Insn_soundOpt false .erased (effErased ∗ ctx) qsortBodyCc pc insn st st1 ops1 hChkPc (fun _ => hNoTp)
                        envCtx { tlsBase := 0#64 } fs (fun out _ => onExit out) env tr s _)
                | none =>
                  rw [hInsn] at hNoRel; dsimp only at hNoRel
                  cases hExt : findArm64MemExtInsnSplit qsortBodyCc (some (-16 : Int)) insn st remOps with
                  | some res =>
                      rcases res with ⟨st1, ops1, ops2⟩
                      rw [hExt] at hNoRel; simp only [Option.some.injEq, Prod.mk.injEq] at hNoRel
                      rcases hNoRel with ⟨rfl, rfl, rfl⟩
                      obtain ⟨hChkExt, hApp⟩ := findArm64MemExtInsnSplit_sound qsortBodyCc (some (-16 : Int)) insn st st1 remOps ops1 ops2 hExt
                      exact finishInsnSim ops1 hApp rfl
                        (checkArm64MemExtInsn_soundOpt false .erased (effErased ∗ ctx) qsortBodyCc (some (-16 : Int)) pc insn st st1 ops1 hChkExt
                          envCtx { tlsBase := 0#64 } fs (fun out _ => onExit out) env tr s _
                          (fun baseOff hEq => by injection hEq with hB; subst hB; exact ⟨hAb0, hEntrySpAlFs⟩))
                  | none =>
                    rw [hExt] at hNoRel; dsimp only at hNoRel
                    cases hStxr : findArm64StxrInsnSplit qsortBodyCc insn st remOps with
                    | some res =>
                        rcases res with ⟨st1, ops1, ops2⟩
                        rw [hStxr] at hNoRel; simp only [Option.some.injEq, Prod.mk.injEq] at hNoRel
                        rcases hNoRel with ⟨rfl, rfl, rfl⟩
                        obtain ⟨hChkStxr, hApp⟩ := findArm64StxrInsnSplit_sound qsortBodyCc insn st st1 remOps ops1 ops2 hStxr
                        exact finishInsnSim ops1 hApp rfl
                          (checkArm64StxrInsn_eff_soundOpt false .erased (effErased ∗ ctx) qsortBodyCc pc insn st st1 ops1 hChkStxr
                            envCtx { tlsBase := 0#64 } fs (fun out _ => onExit out) env tr s _)
                    | none =>
                      rw [hStxr] at hNoRel; dsimp only at hNoRel
                      cases hMovk : checkArm64AtomMovkUndef qsortBodyCc insn st remOps with
                      | some res =>
                          rcases res with ⟨st1, ops2⟩
                          rw [hMovk] at hNoRel; simp only [Option.some.injEq, Prod.mk.injEq] at hNoRel
                          rcases hNoRel with ⟨rfl, rfl, rfl⟩
                          have hSound := checkArm64AtomMovkUndef_soundOpt false (effErased ∗ ctx) qsortBodyCc pc insn st st1 remOps ops2 hMovk
                            envCtx { tlsBase := 0#64 } fs (fun out _ => onExit out) env tr s k
                          let Rem := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                            F ∗ freeSlotsRes (sp1 + 0x10#64) freeSlots
                          refine Entails.trans
                            (Q := (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                                arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗
                                L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
                                  (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
                                wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab (fun out _ => onExit out)
                                  remOps env k) ∗ Rem)
                            (by
                              refine Entails.trans (sepConj_mono_left _ (Entails.trans (Entails.of_eq (pers_dup _))
                                (sepConj_mono_left _ hL1CtxAll))) ?_
                              dsimp only [Rem]; sep_perm) ?_
                          refine Entails.trans (sepConj_mono_left _ hSound) ?_
                          simp only [L0Machine.wpAtEffAt, arm64L0MachineOpt_wpAtEff_eq, v4_sepConj, v4_pure]
                          refine Entails.trans (wpAtEff_frame _) ?_
                          refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
                          refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_)) wpAtEff_bind
                          refine Entails.trans (sepConj_elim_right _ _) ?_
                          rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hPc' => ?_
                          subst pc'
                          rw [sepExists_sepConj_left]; apply sepExists_elim; intro s'
                          rw [sepExists_sepConj_left]; apply sepExists_elim; intro env'
                          rw [sepExists_sepConj_left]; apply sepExists_elim; intro tr'
                          exact Entails.trans (by dsimp only [Rem]; sep_perm) (hCont s' env' tr')
                      | none =>
                          rw [hMovk] at hNoRel; simp only [Option.bind_some] at hNoRel
                          have hNoSpF : checkArm64AtomSpFlagsStep qsortBodyCc (-16) insn st remOps = none := by
                            cases insn with
                            | addSubImm w op rd rn imm12 shift12 =>
                                cases w <;> cases op <;> cases rd <;> cases rn <;> cases shift12 <;>
                                  simp [qsortBodyNoSimdInsn, checkArm64AtomSpFlagsStep, AddSubOp.setsFlags] at hNoSimd ⊢
                            | addSubExt w op rd rn rm ext amt =>
                                cases w <;> cases op <;> cases rn <;>
                                  simp [qsortBodyNoSimdInsn, checkArm64AtomSpFlagsStep, AddSubOp.setsFlags] at hNoSimd ⊢
                            | _ => rfl
                          rw [hNoSpF] at hNoRel; cases hNoRel
              · cases hNoRel
  · -- Case 2: `checkArm64AtomMixedStep`
    unfold checkArm64AtomMixedStep at hMixed
    simp only [Option.bind_some] at hMixed
    cases hMStp : checkArm64MixedStpSpill qsortBodyCc (-16) insn st remOps with
    | some res =>
        rcases res with ⟨savedEaOff, st1, ops2⟩
        rw [hMStp] at hMixed; dsimp only at hMixed
        cases hr1 : removeSlot? savedEaOff freeSlots with
        | none => rw [hr1] at hMixed; cases hMixed
        | some fs1 =>
            rw [hr1] at hMixed; simp only [Option.some.injEq, Prod.mk.injEq] at hMixed
            rcases hMixed with ⟨rfl, rfl, rfl⟩
            have hFreeEq : freeSlotsRes (sp1 + 0x10#64) freeSlots =
                (ptsToUninit (fs.entrySp + intToBv64 savedEaOff) 8 ∗ freeSlotsRes (sp1 + 0x10#64) fs1) := by
              rw [removeSlot?_sound (sp1 + 0x10#64) savedEaOff freeSlots fs1 hr1, hCompat.1]
            rw [hFreeEq]
            have hSound := checkArm64MixedStpSpill_soundOpt false .erased (effErased ∗ ctx)
              { tlsBase := 0#64 } qsortBodyCc envCtx (-16) (fun out _ => onExit out) pc insn st st1
              savedEaOff remOps ops2 fs env tr s k hMStp hAb0 hEntrySpAlFs
            let Rem := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
              F ∗ freeSlotsRes (sp1 + 0x10#64) fs1
            have hW1 : ptsToUninit (fs.entrySp + intToBv64 savedEaOff) 8 ⊢
                wpWritable AtomSep.IPM.instIpmLogicAtomSep (fs.entrySp + intToBv64 savedEaOff) 8 :=
              sepOr_intro_left _ _
            refine Entails.trans
              (Q := (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                  arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗ emp ∗
                  L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
                    (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
                  wpWritable AtomSep.IPM.instIpmLogicAtomSep (fs.entrySp + intToBv64 savedEaOff) 8 ∗
                  wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab (fun out _ => onExit out)
                    remOps env k) ∗ Rem)
              (by
                refine Entails.trans (sepConj_mono_left _ (Entails.trans (Entails.of_eq (pers_dup _))
                  (sepConj_mono_left _ hL1CtxAll))) ?_
                dsimp only [Rem]
                refine Entails.trans (Q := (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                    arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗ emp ∗
                    L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
                      (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
                    ptsToUninit (fs.entrySp + intToBv64 savedEaOff) 8 ∗
                    wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab (fun out _ => onExit out)
                      remOps env k) ∗
                    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                     F ∗ freeSlotsRes (sp1 + 0x10#64) fs1))
                  (by sep_perm)
                  (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hW1)))))))) ?_
            refine Entails.trans (sepConj_mono_left _ hSound) ?_
            simp only [L0Machine.wpAtEffAt, arm64L0MachineOpt_wpAtEff_eq, v4_sepConj, v4_pure]
            refine Entails.trans (wpAtEff_frame _) ?_
            refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
            refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_)) wpAtEff_bind
            refine Entails.trans (sepConj_elim_right _ _) ?_
            rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hPc' => ?_
            subst pc'
            rw [sepExists_sepConj_left]; apply sepExists_elim; intro s'
            rw [sepExists_sepConj_left]; apply sepExists_elim; intro env'
            rw [sepExists_sepConj_left]; apply sepExists_elim; intro tr'
            exact Entails.trans (by dsimp only [Rem]; sep_perm) (hCont s' env' tr')
    | none =>
      rw [hMStp] at hMixed; dsimp only at hMixed
      cases hMLdp : checkArm64MixedLdpReload qsortBodyCc (-16) insn st remOps with
      | none => rw [hMLdp] at hMixed; cases hMixed
      | some res =>
          rcases res with ⟨savedEaOff, st1, ops2⟩
          rw [hMLdp] at hMixed; simp only [Option.some.injEq, Prod.mk.injEq] at hMixed
          rcases hMixed with ⟨rfl, rfl, rfl⟩
          have hSound := checkArm64MixedLdpReload_soundOpt false .erased (effErased ∗ ctx)
            { tlsBase := 0#64 } qsortBodyCc envCtx (-16) (fun out _ => onExit out) pc insn st st1
            savedEaOff remOps ops2 fs env tr s k hMLdp hAb0 hEntrySpAlFs hSavedTy
          let Rem := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
            F ∗ freeSlotsRes (sp1 + 0x10#64) freeSlots
          refine Entails.trans
            (Q := (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗ emp ∗
                L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
                  (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
                wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab (fun out _ => onExit out)
                  remOps env k) ∗ Rem)
            (by
              refine Entails.trans (sepConj_mono_left _ (Entails.trans (Entails.of_eq (pers_dup _))
                (sepConj_mono_left _ hL1CtxAll))) ?_
              dsimp only [Rem]; sep_perm) ?_
          refine Entails.trans (sepConj_mono_left _ hSound) ?_
          simp only [L0Machine.wpAtEffAt, arm64L0MachineOpt_wpAtEff_eq, v4_sepConj, v4_pure]
          refine Entails.trans (wpAtEff_frame _) ?_
          refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
          refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_)) wpAtEff_bind
          refine Entails.trans (sepConj_elim_right _ _) ?_
          rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hPc' => ?_
          subst pc'
          rw [sepExists_sepConj_left]; apply sepExists_elim; intro s'
          rw [sepExists_sepConj_left]; apply sepExists_elim; intro env'
          rw [sepExists_sepConj_left]; apply sepExists_elim; intro tr'
          rw [sepExists_sepConj_left]; apply sepExists_elim; intro bsSaved
          refine Entails.trans (Q := ⌜bsSaved.length = 8⌝ ∗ _) (by sep_perm)
            (pure_sepConj_elim_left fun hbs => ?_)
          have hu : ptsTo (fs.entrySp + intToBv64 savedEaOff) .full bsSaved ⊢
              |==> ptsToUninit (fs.entrySp + intToBv64 savedEaOff) 8 := by
            rw [← hbs]; exact ptsTo_uninit_of_full _ _
          refine Entails.trans
            (Q := |==> (ptsToUninit (fs.entrySp + intToBv64 savedEaOff) 8 ∗
              L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
                (fs.withSpOffset st1.spOffset) st1.locMap st1.savedMap st1.retState env' tr' s' ∗
              wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab (fun out _ => onExit out) ops2 env' k ∗
              Rem))
            (by
              refine Entails.trans (Q := ptsTo (fs.entrySp + intToBv64 savedEaOff) .full bsSaved ∗
                  (L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
                    (fs.withSpOffset st1.spOffset) st1.locMap st1.savedMap st1.retState env' tr' s' ∗
                   wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab (fun out _ => onExit out) ops2 env' k ∗
                   Rem))
                (by sep_perm) (Entails.trans (sepConj_mono_left _ hu) (bupd_frame_r _ _))) ?_
          refine Entails.trans (bupd_mono ?_) (L0Machine.wpAtEff_bupd (arm64L0MachineOpt false))
          refine Entails.trans ?_ (hCont s' env' tr')
          simp only [freeSlotsRes, hCompat.1]
          dsimp only [Rem]; sep_perm
  · -- Case 3: `checkArm64FramePtrSetup`
    exact finishInsnSim [] rfl rfl
      (checkArm64FramePtrSetup_soundOpt false .erased (effErased ∗ ctx) qsortBodyCc pc insn st st' [] hFp
        envCtx { tlsBase := 0#64 } fs (fun out _ => onExit out) env tr s _)

/-! ## 7. Block-Level Instruction-Stream Induction (`qsortBody_blockInsns_sound`) -/

private theorem checkTermFreeSlots_jump {blocks : List Arm64AtomBlockHint}
    {initFreeSlots freeSlots : List Int} {term : Term} {tgt : BlockId}
    {bhT : Arm64AtomBlockHint}
    (hTermFs : checkTermFreeSlots blocks initFreeSlots freeSlots term = true)
    (hMem : tgt ∈ termTargets term)
    (hBhT : blocks[tgt]? = some bhT) :
    permSlots freeSlots bhT.freeSlots = true := by
  cases term with
  | br t _ =>
      simp only [termTargets, List.mem_singleton] at hMem; subst hMem
      simp only [checkTermFreeSlots, hBhT] at hTermFs; exact hTermFs
  | condBr _ t _ e _ =>
      simp only [termTargets, List.mem_cons, List.not_mem_nil, or_false] at hMem
      simp only [checkTermFreeSlots] at hTermFs
      cases ht : blocks[t]? with
      | none => rw [ht] at hTermFs; cases hTermFs
      | some bt =>
          cases he : blocks[e]? with
          | none => rw [ht, he] at hTermFs; cases hTermFs
          | some be =>
              rw [ht, he] at hTermFs; simp only [Bool.and_eq_true] at hTermFs
              rcases hMem with rfl | rfl
              · rw [ht] at hBhT; cases hBhT; exact hTermFs.1
              · rw [he] at hBhT; cases hBhT; exact hTermFs.2
  | switch _ arms defTgt =>
      simp only [termTargets, List.mem_append, List.mem_map] at hMem
      simp only [checkTermFreeSlots, Bool.and_eq_true, List.all_eq_true] at hTermFs
      rcases hMem with ⟨⟨a1, a2⟩, haMem, rfl⟩ | hDef
      · have h1 := hTermFs.1 (a1, a2) haMem
        simpa [hBhT] using h1
      · cases defTgt with
        | none => simp at hDef
        | some d =>
            simp only [List.mem_singleton] at hDef; subst hDef
            simpa [hBhT] using hTermFs.2
  | ret _ | tailCall _ _ _ | tailCallInd _ _ _ | unreachable =>
      simp [termTargets] at hMem

public theorem qsortBody_blockInsns_sound
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {hints : Arm64AtomHints} {fn1 : V4Fn}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {rbBody : MachineRegs} {sp1 fakeRet : BitVec 64}
    {remCap maxCalleeStack : Nat}
    {calleeStack : Arm64AtomCalleeDesc → Nat}
    {indCalleeExtStack : Arm64IndCalleeDesc → Nat}
    {blkId : BlockId} {term : Term}
    {post tailPost : List Val → SepProp}
    {jump : BlockId → List Val → SepProp}
    {cont : BitVec 64 → SepProp}
    (hSp1Al : sp1.toNat % 16 = 0)
    (hRemCap : maxCalleeStack ≤ remCap)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hIndExtStackLe : ∀ d ∈ hints.indCalleesExt, indCalleeExtStack d ≤ maxCalleeStack)
    (hCode : ctx ⊢ CodeAtomLoaded qsortCanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded qsortCanonAtom pl)
    (hNoGoFp : hints.goFpRedZone = false)
    (hFrame16 : hints.frameSize = 16)
    (hChunks : hints.chunks = [.localAlloca 0 0, .saved, .pad 8])
    (hSymsNil : hints.syms = [])
    (hIndCallsNil : hints.indCalls = [])
    (hIndCalleesNil : hints.indCallees = [])
    (hJtExtNil : hints.jumpTablesExt = [])
    (hNoPresD : ∀ c ∈ hints.callees, c.preserveDRegs = [] ∧ c.target ≠ .atom qsortBodySynthId 0)
    (hNoSelfData : ∀ d ∈ hints.dataRefs, d.target ≠ .atom qsortBodySynthId 0)
    (hNoD64All : hints.blocks.all (fun b => b.d64Spills.isEmpty) = true)
    (hTermOk : qsortBodyTermOk term = true)
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      qsortBodyCcTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hCallsIndExt : ∀ (desc : Arm64IndCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalleesExt →
      qsortBodyCcTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeExtStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec))
    (hJump : ∀ (tgt : BlockId) (bhT : Arm64AtomBlockHint) (tgtArgs : List Val)
        (fs' : FrameState Arm64Loc) (tr' : List (AsmCore.Effect RegWidth)) (s' : _root_.Arm64.State),
      tgt ∈ termTargets term →
      hints.blocks[tgt]? = some bhT →
      BodyFsCompat rbBody sp1 fakeRet fs' →
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
          (fs'.withSpOffset bhT.spOff) bhT.entryLocs bhT.saved bhT.retState tgtArgs.reverse tr' s' ∗
        StackBelow sp1 remCap ∗
        freeSlotsRes (sp1 + 0x10#64) bhT.freeSlots ∗
        jump tgt tgtArgs) ⊢
      WpAtEff (fun out _ => onExit out) ((pl.atomAddr qsortCanonId + 0x20#64) + BitVec.ofNat 64 bhT.off) cont) :
    ∀ (count curOff : Nat) (st : Arm64StepState) (freeSlots : List Int) (remOps : List Op)
      (fs : FrameState Arm64Loc) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
      (s : _root_.Arm64.State),
      BodyFsCompat rbBody sp1 fakeRet fs →
      4 ≤ curOff → curOff ≠ 8 → curOff % 4 = 0 → curOff + 4 * count ≤ 4268 →
      checkAtomNoTpidrBlockInsnsSlow qsortBodySynthAtom count curOff = true →
      checkArm64AtomBlockInsnsSlow qsortBodySynthAtom qsortBodyCcTable qsortBodyCc hints
        (mcfgOfBase 0#64 fn1.entry hints.blocks)
        (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks) term
        count curOff st freeSlots [] remOps = true →
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
          (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
        StackBelow sp1 remCap ∗
        freeSlotsRes (sp1 + 0x10#64) freeSlots ∗
        wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab (fun out _ => onExit out) remOps env
          (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env')) ⊢
      WpAtEff (fun out _ => onExit out) ((pl.atomAddr qsortCanonId + 0x20#64) + BitVec.ofNat 64 curOff) cont := by
  let bodyBase := pl.atomAddr qsortCanonId + 0x20#64
  let entryLocs : BlockId → LocMap Arm64Loc := fun b =>
    (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD []
  let blkSpOff : BlockId → Int := fun b =>
    (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0
  let blkSaved : BlockId → PreservedMap Arm64Loc := fun b =>
    (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD []
  let blkRetState : BlockId → SavedLocState := fun b =>
    (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg
  let mcfg := mcfgOfBase bodyBase fn1.entry hints.blocks
  haveI : SepPersistent (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx)) :=
    l1Ctx_pers (arm64L0MachineOpt false) .erased (effErased ∗ ctx)
  have hNoAnyD64 : (hints.blocks.any fun b => !b.d64Spills.isEmpty) = false := by
    rw [Bool.eq_false_iff]; intro hAny
    rcases List.any_eq_true.mp hAny with ⟨b, hbMem, hbNon⟩
    have hEmp := List.all_eq_true.mp hNoD64All b hbMem
    rw [hEmp] at hbNon; cases hbNon
  have hLocalBase : frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks = -16 := by
    simp only [Arm64AtomHints.frameBaseOff, hNoGoFp, Bool.false_eq_true, ↓reduceIte, hFrame16, hChunks]
    decide
  intro count
  induction count using Nat.strongRecOn with
  | ind count ih =>
    intro curOff st freeSlots remOps fs env tr s hCompat hGe4 hNe8 hMod4 hEnd hNoTp hChk
    cases count with
    | zero =>
        unfold checkArm64AtomBlockInsnsSlow at hChk
        dsimp only at hChk
        rw [Bool.and_eq_true, Bool.and_eq_true] at hChk
        rcases hChk with ⟨⟨hFall0, hTermFs⟩, _⟩
        have hFall := checkArm64Fallthrough_shiftBase bodyBase fn1.entry hints.blocks
          entryLocs blkSpOff blkSaved blkRetState (BitVec.ofNat 64 curOff) st remOps term hFall0
        have hSim := checkArm64Fallthrough_soundOpt false .erased (effErased ∗ ctx) qsortBodyCc
          mcfg entryLocs blkSpOff blkSaved blkRetState blkId (bodyBase + BitVec.ofNat 64 curOff)
          st remOps term hFall
        let FrameTerm := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
          StackBelow sp1 remCap ∗ freeSlotsRes (sp1 + 0x10#64) freeSlots
        have hFrameOps := wpOps_frame_l arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab
          (fun out _ => onExit out) (arm64WpSyscall_frame_erased { tlsBase := 0#64 } (fun out _ => onExit out))
          FrameTerm remOps env (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env')
        have hMonoOps :
            wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab (fun out _ => onExit out) remOps env
              (fun env' => FrameTerm ∗ wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env') ⊢
            wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab (fun out _ => onExit out) remOps env
              (fun env' => wpTerm arm64V4Arch .erased envCtx blkId
                (fun b vs => FrameTerm ∗ jump b vs) (fun vs => FrameTerm ∗ post vs)
                (fun vs => FrameTerm ∗ tailPost vs) term env') :=
          wpOps_mono arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab (fun _ _ h => h) remOps env
            (fun env' => wpTerm_frame_l arm64V4Arch .erased envCtx blkId jump post tailPost FrameTerm term env')
        have hRun := hSim envCtx { tlsBase := 0#64 } fs (fun vs => FrameTerm ∗ post vs)
          (fun vs => FrameTerm ∗ tailPost vs) (fun out _ => onExit out)
          (fun b vs => FrameTerm ∗ jump b vs) cont env tr s
          (fun tgt tgtArgs mb tr' s' hMem hMb => by
            rw [mcfgOfBase_getElem?, Option.map_eq_some_iff] at hMb
            rcases hMb with ⟨bhT, hBhT, rfl⟩
            have hPerm := permSlots_sound (sp1 + 0x10#64) (checkTermFreeSlots_jump hTermFs hMem hBhT)
            have hLocsEq : entryLocs tgt = bhT.entryLocs := by simp [entryLocs, hBhT]
            have hSpEq : blkSpOff tgt = bhT.spOff := by simp [blkSpOff, hBhT]
            have hSavEq : blkSaved tgt = bhT.saved := by simp [blkSaved, hBhT]
            have hRetEq : blkRetState tgt = bhT.retState := by simp [blkRetState, hBhT]
            rw [hLocsEq, hSpEq, hSavEq, hRetEq]
            refine Entails.trans ?_ (hJump tgt bhT tgtArgs fs tr' s' hMem hBhT hCompat)
            dsimp only [FrameTerm]; rw [hPerm]; sep_perm)
        refine Entails.trans (sepConj_mono_left _ (Entails.trans (Entails.of_eq (pers_dup _))
          (sepConj_mono_left _ l1Ctx_extract_eff_ctx))) ?_
        refine Entails.trans
          (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
            L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
              (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
            wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab (fun out _ => onExit out) remOps env
              (fun env' => wpTerm arm64V4Arch .erased envCtx blkId
                (fun b vs => FrameTerm ∗ jump b vs) (fun vs => FrameTerm ∗ post vs)
                (fun vs => FrameTerm ∗ tailPost vs) term env'))
          (by
            refine Entails.trans
              (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
                  (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
                (FrameTerm ∗ wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab (fun out _ => onExit out) remOps env
                  (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env')))
              (by dsimp only [FrameTerm]; sep_perm)
              (sepConj_mono_right _ (sepConj_mono_right _
                (Entails.trans hFrameOps hMonoOps)))) hRun
    | succ n =>
        unfold checkArm64AtomBlockInsnsSlow at hChk
        dsimp only at hChk
        cases hRel : relocSiteAt qsortBodySynthAtom.relocs curOff with
        | some r =>
            rw [hRel] at hChk; dsimp only at hChk
            rcases qsortBody_reloc_some hRel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hCallSite
            · -- `off = 0x4`: relaxable `ADRP+ADD` to `qsortWrapCanonId`
              have hNoJt : ((n == 5) && remOps.isEmpty &&
                  checkArm64AtomJumpTable qsortBodySynthAtom qsortBodyCc hints
                    (mcfgOfBase 0#64 fn1.entry hints.blocks) 4 st term) = false := by
                cases term with
                | switch _ _ defOpt => cases defOpt <;> simp [checkArm64AtomJumpTable, hJtExtNil]
                | _ => simp [checkArm64AtomJumpTable]
              have hNoSingle : checkArm64AtomSingleAdrp qsortBodySynthAtom qsortBodyCc hints 4 st remOps = none := by
                unfold checkArm64AtomSingleAdrp
                have hPair : relaxableAdrpAddAt qsortBodySynthAtom 4 =
                    some (8#32, { offset := 0x4, kind := .adrpHi21, target := .atom qsortWrapCanonId 0, addend := 0 }) := by
                  decide
                simp [hRel, isStandaloneRelocOffset, hPair]
              simp only [beq_self_eq_true, ↓reduceIte, hNoJt, Bool.false_eq_true, hNoSingle] at hChk
              cases n with
              | zero => simp at hChk
              | succ n' =>
                  cases remOps with
                  | nil => simp at hChk
                  | cons op opsRest =>
                      dsimp only at hChk
                      cases hAdrp : checkArm64AtomAdrpAdd qsortBodySynthAtom qsortBodyCc hints 4
                          { offset := 0x4, kind := .adrpHi21, target := .atom qsortWrapCanonId 0, addend := 0 } st op with
                      | none => rw [hAdrp] at hChk; cases hChk
                      | some st' =>
                          rw [hAdrp] at hChk; dsimp only at hChk
                          have hNoTpRest : checkAtomNoTpidrBlockInsnsSlow qsortBodySynthAtom n' 12 = true := by
                            unfold checkAtomNoTpidrBlockInsnsSlow at hNoTp
                            have hPair : relaxableAdrpAddAt qsortBodySynthAtom 4 =
                                some (8#32, { offset := 0x4, kind := .adrpHi21, target := .atom qsortWrapCanonId 0, addend := 0 }) := by
                              decide
                            simpa [hRel, hPair] using hNoTp
                          let FrameAdrp := StackBelow sp1 remCap ∗ freeSlotsRes (sp1 + 0x10#64) freeSlots
                          have hFrameOp := wpOp_frame_l arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab
                            (fun out _ => onExit out) (arm64WpSyscall_frame_erased { tlsBase := 0#64 } (fun out _ => onExit out))
                            FrameAdrp op env (fun env' => wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab
                              (fun out _ => onExit out) opsRest env'
                              (fun env'' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env''))
                          have hStep := qsortBody_step_adrpAdd (pl := pl) (ctx := ctx) (hints := hints)
                            (r1 := { offset := 0x4, kind := .adrpHi21, target := .atom qsortWrapCanonId 0, addend := 0 })
                            (st := st) (st' := st') (op := op) (onExit := onExit) (envCtx := envCtx)
                            (fs := fs) (env := env) (tr := tr) (s := s)
                            (k := fun env' => FrameAdrp ∗ wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab
                              (fun out _ => onExit out) opsRest env'
                              (fun env'' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env''))
                            (cont := cont)
                            hCode hSymsNil hDataRefs rfl hAdrp
                            (fun s' env' => by
                              have hPc12 : ((pl.atomAddr qsortCanonId + 0x20#64) + 4#64) + 8#64 =
                                  (pl.atomAddr qsortCanonId + 0x20#64) + BitVec.ofNat 64 12 := by
                                rw [BitVec.add_assoc]; rfl
                              rw [hPc12]
                              exact Entails.trans (by dsimp only [FrameAdrp]; sep_perm)
                                (ih n' (by omega) 12 st' freeSlots opsRest fs env' tr s'
                                  hCompat (by omega) (by omega) (by omega) (by omega) hNoTpRest hChk))
                          simp only [wpOps]
                          refine Entails.trans
                            (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                              L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
                                (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
                              (FrameAdrp ∗ wpOp arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab
                                (fun out _ => onExit out) op env (fun env' =>
                                  wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab (fun out _ => onExit out) opsRest env'
                                    (fun env'' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env''))))
                            (by dsimp only [FrameAdrp]; sep_perm)
                            (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hFrameOp)) hStep)
            · -- `off = 0x8`: unreachable by `curOff ≠ 8`
              exact absurd rfl hNe8
            · -- `off = 0x578` or `0xc74`: `.call26`
              have hKindCall : r.kind = .call26 := by rcases hCallSite with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
              simp only [hKindCall, lo12RelocScale?, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hChk
              cases hCallOps : checkArm64AtomCall26Ops qsortBodySynthAtom qsortBodyCcTable qsortBodyCc hints curOff st remOps with
              | none => rw [hCallOps] at hChk; cases hChk
              | some callRes =>
                  rcases callRes with ⟨st', opsAfter⟩
                  rw [hCallOps] at hChk
                  cases remOps with
                  | nil => simp [checkArm64AtomCall26Ops] at hCallOps
                  | cons op opsRest =>
                      cases op with
                      | call sym ccId argVars =>
                          simp only [checkArm64AtomCall26Ops] at hCallOps
                          cases hCallChk : checkArm64AtomCall26D64 qsortBodySynthAtom qsortBodyCcTable qsortBodyCc hints curOff st
                              (.call sym ccId argVars) with
                          | none => rw [hCallChk] at hCallOps; cases hCallOps
                          | some stMid =>
                              rw [hCallChk, hRel] at hCallOps; dsimp only at hCallOps
                              cases hFind : hints.callees.find? (fun c =>
                                  (c.sym == sym) && (c.ccId == ccId) &&
                                  (c.target == r.target) && (c.addend == r.addend)) with
                              | none => rw [hFind] at hCallOps; cases hCallOps
                              | some desc =>
                                  rw [hFind] at hCallOps; dsimp only at hCallOps
                                  have hPresNil : desc.preserveDRegs = [] :=
                                    (hNoPresD desc (List.mem_of_find?_eq_some hFind)).1
                                  cases hCc : qsortBodyCcTable.lookup ccId with
                                  | none => rw [hCc] at hCallOps; cases hCallOps
                                  | some calleeCc =>
                                      rw [hCc, hPresNil] at hCallOps
                                      simp only [checkPreserveLow64Ops, Option.some.injEq, Prod.mk.injEq] at hCallOps
                                      rcases hCallOps with ⟨rfl, rfl⟩
                                      have hNoTpRest : checkAtomNoTpidrBlockInsnsSlow qsortBodySynthAtom n (curOff + 4) = true := by
                                        unfold checkAtomNoTpidrBlockInsnsSlow at hNoTp
                                        simpa [hRel, hKindCall] using hNoTp
                                      have hNe8' : curOff + 4 ≠ 8 := by rcases hCallSite with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
                                      let FrameCall := freeSlotsRes (sp1 + 0x10#64) freeSlots
                                      have hFrameOp := wpOp_frame_l arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab
                                        (fun out _ => onExit out) (arm64WpSyscall_frame_erased { tlsBase := 0#64 } (fun out _ => onExit out))
                                        FrameCall (.call sym ccId argVars) env (fun env' =>
                                          wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab (fun out _ => onExit out) opsRest env'
                                            (fun env'' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env''))
                                      have hStep := qsortBody_step_call26 (pl := pl) (ctx := ctx) (hints := hints)
                                        (off := curOff) (r := r) (st := st) (st' := stMid)
                                        (sym := sym) (ccId := ccId) (argVars := argVars)
                                        (onExit := onExit) (envCtx := envCtx) (rbBody := rbBody)
                                        (sp1 := sp1) (fakeRet := fakeRet) (remCap := remCap)
                                        (maxCalleeStack := maxCalleeStack) (calleeStack := calleeStack)
                                        (fs := fs) (env := env) (tr := tr) (s := s)
                                        (k := fun env' => FrameCall ∗ wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab
                                          (fun out _ => onExit out) opsRest env'
                                          (fun env'' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env''))
                                        (cont := cont)
                                        hSp1Al hRemCap hStackLe hCompat hCode hVen hNoGoFp hFrame16 hCallSite
                                        hCallChk hCalls
                                        (fun fs' s' env' tr' hCompat' => by
                                          have hPc4 : ((pl.atomAddr qsortCanonId + 0x20#64) + BitVec.ofNat 64 curOff) + 4#64 =
                                              (pl.atomAddr qsortCanonId + 0x20#64) + BitVec.ofNat 64 (curOff + 4) := by
                                            rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
                                          have hAbEq : fs'.ab = fs.ab := hCompat'.2.2.1.trans hCompat.2.2.1.symm
                                          rw [hPc4, ← hAbEq]
                                          exact Entails.trans (by dsimp only [FrameCall]; sep_perm)
                                            (ih n (Nat.lt_succ_self n) (curOff + 4) stMid freeSlots opsRest fs' env' tr' s'
                                              hCompat' (by omega) hNe8' (by omega) (by omega) hNoTpRest hChk))
                                      simp only [wpOps]
                                      refine Entails.trans
                                        (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                                          L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
                                            (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
                                          StackBelow sp1 remCap ∗
                                          (FrameCall ∗ wpOp arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab
                                            (fun out _ => onExit out) (.call sym ccId argVars) env (fun env' =>
                                              wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab (fun out _ => onExit out) opsRest env'
                                                (fun env'' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env''))))
                                        (by dsimp only [FrameCall]; sep_perm)
                                        (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hFrameOp))) hStep)
                      | _ => simp [checkArm64AtomCall26Ops] at hCallOps
        | none =>
            rw [hRel] at hChk; dsimp only at hChk
            have hOffOk : curOff % 4 = 0 ∧ curOff + 4 ≤ qsortBodySynthAtom.bytes.length := by
              rw [qsortBodySynthAtom_bytes_length]; omega
            simp only [hOffOk, and_self, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hChk
            cases hDec : _root_.Arm64.decode (word32OfBytesLE qsortBodySynthAtom.bytes curOff) with
            | none => rw [hDec] at hChk; cases hChk
            | some insn =>
                rw [hDec] at hChk; dsimp only at hChk
                unfold checkAtomNoTpidrBlockInsnsSlow at hNoTp
                simp only [hRel, hOffOk, and_self, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  hDec, Bool.and_eq_true, Bool.not_eq_true'] at hNoTp
                rcases hNoTp with ⟨hNoTpInsn, hNoTpRest⟩
                have hNotSvc : insn = .system false 0#16 → False := by
                  intro hEq; subst hEq; simp [insnUsesTpidr] at hNoTpInsn
                have hSvcFalse : ((insn == .system false 0#16) && (word32OfBytesLE qsortBodySynthAtom.bytes curOff != svc0InstrWord)) = false := by
                  cases hS : (insn == .system false 0#16) with
                  | false => rfl
                  | true => exact False.elim (hNotSvc (eq_of_beq hS))
                have hTailBrFalse : (n == 0 && checkArm64AtomTailBr qsortBodyCcTable qsortBodyCc hints curOff insn st remOps term) = false := by
                  cases term <;> simp [qsortBodyTermOk, checkArm64AtomTailBr] at hTermOk ⊢
                have hSwFalse : (n == 0 && checkArm64AtomSwitch qsortBodySynthAtom hints (mcfgOfBase 0#64 fn1.entry hints.blocks)
                    (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD [])
                    (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0)
                    (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD [])
                    (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg)
                    curOff insn st remOps term) = false := by
                  cases term <;> simp [qsortBodyTermOk, checkArm64AtomSwitch] at hTermOk ⊢
                simp only [hSvcFalse, hTailBrFalse, hSwFalse, Bool.false_eq_true, ↓reduceIte] at hChk
                have hCodeAt : ctx ⊢ arm64DecodedAt (bodyBase + BitVec.ofNat 64 curOff) insn :=
                  body_decodedAt_noReloc hCode hGe4 (by omega) hMod4 hRel hDec hNotSvc
                by_cases hTermBr : (n == 0 && checkArm64Term qsortBodyCc (mcfgOfBase 0#64 fn1.entry hints.blocks)
                    (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD [])
                    (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0)
                    (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD [])
                    (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg)
                    (BitVec.ofNat 64 curOff) insn st remOps term) = true
                · -- Terminator at `n = 0`
                  rw [hTermBr] at hChk; simp only [↓reduceIte, Bool.and_eq_true] at hChk
                  rcases hChk with ⟨hTermFs, _⟩
                  simp only [Bool.and_eq_true, beq_iff_eq] at hTermBr
                  rcases hTermBr with ⟨rfl, hTerm0⟩
                  have hTermSh := checkArm64Term_shiftBase bodyBase fn1.entry hints.blocks qsortBodyCc
                    entryLocs blkSpOff blkSaved blkRetState (BitVec.ofNat 64 curOff) insn st remOps term hTermOk hTerm0
                  have hSim := checkArm64Term_soundOpt false .erased (effErased ∗ ctx) qsortBodyCc
                    mcfg entryLocs blkSpOff blkSaved blkRetState blkId (bodyBase + BitVec.ofNat 64 curOff)
                    insn st remOps term hTermSh (fun _ => hNoTpInsn)
                  let FrameTerm := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                    StackBelow sp1 remCap ∗ freeSlotsRes (sp1 + 0x10#64) freeSlots
                  have hFrameOps := wpOps_frame_l arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab
                    (fun out _ => onExit out) (arm64WpSyscall_frame_erased { tlsBase := 0#64 } (fun out _ => onExit out))
                    FrameTerm remOps env (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env')
                  have hMonoOps :
                      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab (fun out _ => onExit out) remOps env
                        (fun env' => FrameTerm ∗ wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env') ⊢
                      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab (fun out _ => onExit out) remOps env
                        (fun env' => wpTerm arm64V4Arch .erased envCtx blkId
                          (fun b vs => FrameTerm ∗ jump b vs) (fun vs => FrameTerm ∗ post vs)
                          (fun vs => FrameTerm ∗ tailPost vs) term env') :=
                    wpOps_mono arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab (fun _ _ h => h) remOps env
                      (fun env' => wpTerm_frame_l arm64V4Arch .erased envCtx blkId jump post tailPost FrameTerm term env')
                  have hWpTermNoExit : ∀ env',
                      wpTerm arm64V4Arch .erased envCtx blkId
                        (fun b vs => FrameTerm ∗ jump b vs) (fun vs => FrameTerm ∗ post vs)
                        (fun vs => FrameTerm ∗ tailPost vs) term env' =
                      wpTerm arm64V4Arch .erased envCtx blkId
                        (fun b vs => FrameTerm ∗ jump b vs) (fun _ => ⌜False⌝)
                        (fun _ => ⌜False⌝) term env' := by
                    intro env'; cases term <;> simp [qsortBodyTermOk, wpTerm] at hTermOk ⊢
                  have hRun := hSim envCtx { tlsBase := 0#64 } fs (fun _ => ⌜False⌝)
                    (fun _ => ⌜False⌝) (fun out _ => onExit out)
                    (fun b vs => FrameTerm ∗ jump b vs) cont env tr s
                    (fun tgt tgtArgs mb tr' s' hMem hMb => by
                      rw [mcfgOfBase_getElem?, Option.map_eq_some_iff] at hMb
                      rcases hMb with ⟨bhT, hBhT, rfl⟩
                      have hPerm := permSlots_sound (sp1 + 0x10#64) (checkTermFreeSlots_jump hTermFs hMem hBhT)
                      have hLocsEq : entryLocs tgt = bhT.entryLocs := by simp [entryLocs, hBhT]
                      have hSpEq : blkSpOff tgt = bhT.spOff := by simp [blkSpOff, hBhT]
                      have hSavEq : blkSaved tgt = bhT.saved := by simp [blkSaved, hBhT]
                      have hRetEq : blkRetState tgt = bhT.retState := by simp [blkRetState, hBhT]
                      rw [hLocsEq, hSpEq, hSavEq, hRetEq]
                      refine Entails.trans ?_ (hJump tgt bhT tgtArgs fs tr' s' hMem hBhT hCompat)
                      dsimp only [FrameTerm]; rw [hPerm]; sep_perm)
                    (fun pc' => by
                      have hRetFalse : L1RetRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 }
                          qsortBodyCc fs (fun _ => ⌜False⌝) pc' ⊢ cont pc' := by
                        simp only [L1RetRel, v4_sepExistsT, v4_sepConj, v4_pure]
                        apply sepExists_elim; intro _
                        apply sepExists_elim; intro _
                        apply sepExists_elim; intro _
                        exact Entails.trans (Q := ⌜False⌝ ∗ _) (by sep_perm) (pure_sepConj_elim_left False.elim)
                      exact sepOr_elim hRetFalse hRetFalse)
                  have hL1All : l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ⊢
                      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                       arm64ModeCtx .erased ∗ arm64DecodedAt (bodyBase + BitVec.ofNat 64 curOff) insn) := by
                    refine Entails.trans l1Ctx_extract_eff_ctx (sepConj_mono_right _ ?_)
                    exact Entails.trans (Q := arm64ModeCtx .erased ∗ ctx) (by sep_perm) (sepConj_mono_right _ hCodeAt)
                  refine Entails.trans (sepConj_mono_left _ (Entails.trans (Entails.of_eq (pers_dup _))
                    (sepConj_mono_left _ hL1All))) ?_
                  refine Entails.trans
                    (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                      arm64ModeCtx .erased ∗ arm64DecodedAt (bodyBase + BitVec.ofNat 64 curOff) insn ∗
                      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
                        (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
                      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab (fun out _ => onExit out) remOps env
                        (fun env' => wpTerm arm64V4Arch .erased envCtx blkId
                          (fun b vs => FrameTerm ∗ jump b vs) (fun _ => ⌜False⌝)
                          (fun _ => ⌜False⌝) term env'))
                    (by
                      refine Entails.trans
                        (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                          arm64ModeCtx .erased ∗ arm64DecodedAt (bodyBase + BitVec.ofNat 64 curOff) insn ∗
                          L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
                            (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
                          (FrameTerm ∗ wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab (fun out _ => onExit out) remOps env
                            (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env')))
                        (by dsimp only [FrameTerm]; sep_perm)
                        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                          (Entails.trans hFrameOps (Entails.trans hMonoOps (by
                            refine wpOps_mono arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab (fun _ _ h => h) remOps env fun env' => ?_
                            rw [hWpTermNoExit env']; exact Entails.rfl)))))))) hRun
                · -- Non-terminator instruction
                  have hTermF : (n == 0 && checkArm64Term qsortBodyCc (mcfgOfBase 0#64 fn1.entry hints.blocks)
                      (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD [])
                      (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0)
                      (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD [])
                      (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg)
                      (BitVec.ofNat 64 curOff) insn st remOps term) = false :=
                    Bool.eq_false_iff.mpr hTermBr
                  rw [hTermF] at hChk; simp only [Bool.false_eq_true, ↓reduceIte] at hChk
                  -- Rule out `checkArm64AtomSelfCallOpt`
                  have hNoSelfCall : checkArm64AtomSelfCallOpt qsortBodySynthAtom qsortBodyCcTable qsortBodyCc hints curOff insn st remOps = none := by
                    cases insn with
                    | bl disp =>
                        cases remOps with
                        | nil => rfl
                        | cons op opsRest =>
                            unfold checkArm64AtomSelfCallOpt
                            rw [Option.map_eq_none_iff]
                            cases op with
                            | call sym ccId argVars =>
                                unfold checkArm64AtomSelfCall
                                split
                                · rfl
                                · cases hF : hints.callees.find? (fun c =>
                                      (c.sym == sym) && (c.ccId == ccId) &&
                                      (c.target == .atom qsortBodySynthAtom.id 0) && (c.addend == 0)) with
                                  | none => rfl
                                  | some d =>
                                      have hPred := List.find?_some hF
                                      simp only [Bool.and_eq_true, beq_iff_eq] at hPred
                                      exact absurd hPred.1.2 (hNoPresD d (List.mem_of_find?_eq_some hF)).2
                            | _ => rfl
                    | _ => rfl
                  rw [hNoSelfCall] at hChk; dsimp only at hChk
                  -- Rule out `checkArm64AtomSelfAdr`
                  have hNoSelfAdr : ∀ op, checkArm64AtomSelfAdr qsortBodySynthAtom qsortBodyCc hints curOff insn st op = none := by
                    intro op
                    cases insn with
                    | adr isPage rd imm =>
                        cases isPage with
                        | true => rfl
                        | false =>
                            cases op with
                            | pure pop pargs =>
                                cases pop with
                                | symAddr sym symAddend =>
                                    cases pargs with
                                    | nil =>
                                        dsimp only [checkArm64AtomSelfAdr]
                                        split
                                        · split
                                          · rename_i hAny
                                            rcases List.any_eq_true.mp hAny with ⟨d, hdMem, hdPred⟩
                                            simp only [Bool.and_eq_true, beq_iff_eq] at hdPred
                                            exact absurd hdPred.1.2 (hNoSelfData d hdMem)
                                          · rfl
                                        · rfl
                                    | cons _ _ => rfl
                                | _ => rfl
                            | _ => rfl
                    | _ => rfl
                  -- Check `curOff + 4 ≠ 8`: `curOff ≥ 4` and `curOff % 4 = 0`, if `curOff = 4` then `relocSiteAt` would be `some`!
                  have hCurNe4 : curOff ≠ 4 := by
                    intro hEq; subst hEq
                    rw [qsortBodySynthAtom_relocs] at hRel
                    simp [relocSiteAt] at hRel
                  have hNe8' : curOff + 4 ≠ 8 := by omega
                  have hPc4 : (bodyBase + BitVec.ofNat 64 curOff) + 4#64 = bodyBase + BitVec.ofNat 64 (curOff + 4) := by
                    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
                  have hRunNoBlr : ∀ (remOps' : List Op),
                      (let useD64Track := !([] : List (Arm64Loc × Int)).isEmpty ||
                         hints.blocks.any fun b => !b.d64Spills.isEmpty
                       let d64Step? : Option (Arm64StepState × List Int × List (Arm64Loc × Int)) :=
                         if useD64Track then
                           match checkArm64AtomD64Prologue insn st freeSlots [] with
                           | some res => some res
                           | none => checkArm64AtomD64Epilogue qsortBodyCc insn st freeSlots []
                         else
                           match checkArm64AtomStpD64Spill insn st freeSlots with
                           | some (st', fs') => some (st', fs', [])
                           | none =>
                             match checkArm64AtomLdpD64Reload insn st freeSlots with
                             | some (st', fs') => some (st', fs', [])
                             | none =>
                               match checkArm64AtomD64Prologue insn st freeSlots [] with
                               | some res => some res
                               | none => checkArm64AtomD64Epilogue qsortBodyCc insn st freeSlots []
                       match d64Step? with
                       | some (st', fs', d64') =>
                           checkArm64AtomBlockInsnsSlow qsortBodySynthAtom qsortBodyCcTable qsortBodyCc hints
                             (mcfgOfBase 0#64 fn1.entry hints.blocks)
                             (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks) term
                             n (curOff + 4) st' fs' d64' remOps'
                       | none =>
                           match checkArm64AtomGoMultiInsn qsortBodySynthAtom qsortBodyCc curOff n insn st freeSlots with
                           | some (extra, st', fs') =>
                               match (generalizing := false) extra, n with
                               | 1, n' + 1 =>
                                   checkArm64AtomBlockInsnsSlow qsortBodySynthAtom qsortBodyCcTable qsortBodyCc hints
                                     (mcfgOfBase 0#64 fn1.entry hints.blocks)
                                     (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks) term
                                     n' (curOff + 8) st' fs' [] remOps'
                               | 2, n' + 2 =>
                                   checkArm64AtomBlockInsnsSlow qsortBodySynthAtom qsortBodyCcTable qsortBodyCc hints
                                     (mcfgOfBase 0#64 fn1.entry hints.blocks)
                                     (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks) term
                                     n' (curOff + 12) st' fs' [] remOps'
                               | 3, n' + 3 =>
                                   checkArm64AtomBlockInsnsSlow qsortBodySynthAtom qsortBodyCcTable qsortBodyCc hints
                                     (mcfgOfBase 0#64 fn1.entry hints.blocks)
                                     (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks) term
                                     n' (curOff + 16) st' fs' [] remOps'
                               | 4, n' + 4 =>
                                   checkArm64AtomBlockInsnsSlow qsortBodySynthAtom qsortBodyCcTable qsortBodyCc hints
                                     (mcfgOfBase 0#64 fn1.entry hints.blocks)
                                     (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks) term
                                     n' (curOff + 20) st' fs' [] remOps'
                               | _, _ => false
                           | none =>
                               match checkArm64AtomNoRelocStep qsortBodyCc
                                   (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
                                   insn st freeSlots remOps' with
                               | some (st', fs', opsRest) =>
                                   checkArm64AtomBlockInsnsSlow qsortBodySynthAtom qsortBodyCcTable qsortBodyCc hints
                                     (mcfgOfBase 0#64 fn1.entry hints.blocks)
                                     (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks) term
                                     n (curOff + 4) st' fs' [] opsRest
                               | none =>
                                   match checkArm64AtomMixedStep qsortBodyCc
                                       (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
                                       insn st freeSlots remOps' with
                                   | some (st', fs', opsRest) =>
                                       checkArm64AtomBlockInsnsSlow qsortBodySynthAtom qsortBodyCcTable qsortBodyCc hints
                                         (mcfgOfBase 0#64 fn1.entry hints.blocks)
                                         (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks) term
                                         n (curOff + 4) st' fs' [] opsRest
                                   | none =>
                                       match checkArm64FramePtrSetup qsortBodyCc insn st [] with
                                       | some st' =>
                                           checkArm64AtomBlockInsnsSlow qsortBodySynthAtom qsortBodyCcTable qsortBodyCc hints
                                             (mcfgOfBase 0#64 fn1.entry hints.blocks)
                                             (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks) term
                                             n (curOff + 4) st' freeSlots [] remOps'
                                       | none =>
                                           match checkArm64AtomGoFramePtrSetup qsortBodyCc insn st with
                                           | some st' =>
                                               checkArm64AtomBlockInsnsSlow qsortBodySynthAtom qsortBodyCcTable qsortBodyCc hints
                                                 (mcfgOfBase 0#64 fn1.entry hints.blocks)
                                                 (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks) term
                                                 n (curOff + 4) st' freeSlots [] remOps'
                                           | none => false) = true →
                      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
                          (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
                        StackBelow sp1 remCap ∗
                        freeSlotsRes (sp1 + 0x10#64) freeSlots ∗
                        wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab (fun out _ => onExit out) remOps' env
                          (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env')) ⊢
                      WpAtEff (fun out _ => onExit out) (bodyBase + BitVec.ofNat 64 curOff) cont := by
                    intro remOps' hChkNoBlr
                    have hNoSimd := qsortBody_noSimd_at hGe4 (by omega) hMod4 hRel hDec
                    have hD64None :
                        (match checkArm64AtomStpD64Spill insn st freeSlots with
                         | some (st', fs') => some (st', fs', ([] : List (Arm64Loc × Int)))
                         | none =>
                           match checkArm64AtomLdpD64Reload insn st freeSlots with
                           | some (st', fs') => some (st', fs', [])
                           | none =>
                             match checkArm64AtomD64Prologue insn st freeSlots [] with
                             | some res => some res
                             | none => checkArm64AtomD64Epilogue qsortBodyCc insn st freeSlots []) = none := by
                      cases insn <;> simp [qsortBodyNoSimdInsn, checkArm64AtomStpD64Spill,
                        checkArm64AtomLdpD64Reload, checkArm64AtomD64Prologue, checkArm64AtomD64Epilogue,
                        checkArm64PrologueStrSimdD64Spill, checkArm64PrologueStpSimdD64Spill,
                        checkArm64EpilogueLdrSimdD64Reload, checkArm64EpilogueLdpSimdD64Reload] at hNoSimd ⊢
                    have hGoMultiNone : checkArm64AtomGoMultiInsn qsortBodySynthAtom qsortBodyCc curOff n insn st freeSlots = none := by
                      cases insn with
                      | moveWide w op rd imm hw =>
                          cases w <;> cases op <;> cases rd <;> try rfl
                          rename_i r
                          by_cases hr : r = 27#5
                          · subst hr; simp [qsortBodyNoSimdInsn] at hNoSimd
                          · simp [checkArm64AtomGoMultiInsn, hr]
                      | addSubImm w op rd rn imm12 shift12 =>
                          cases w <;> cases op <;> try rfl
                          cases rd with
                          | gpr r =>
                              cases rn with
                              | sp =>
                                  by_cases hr : r = 20#5
                                  · subst hr; cases shift12 <;> simp [qsortBodyNoSimdInsn] at hNoSimd
                                  · simp [checkArm64AtomGoMultiInsn, hr]
                              | _ => simp [checkArm64AtomGoMultiInsn]
                          | _ => rfl
                      | _ => rfl
                    have hGoFpNone : checkArm64AtomGoFramePtrSetup qsortBodyCc insn st = none := by
                      cases insn with
                      | addSubImm w op rd rn imm12 shift12 =>
                          cases w <;> cases op <;> try rfl
                          cases rd with
                          | gpr r =>
                              cases rn with
                              | sp =>
                                  by_cases hr : r = 29#5
                                  · subst hr; cases shift12 <;> simp [qsortBodyNoSimdInsn] at hNoSimd
                                  · simp [checkArm64AtomGoFramePtrSetup, hr]
                              | _ => simp [checkArm64AtomGoFramePtrSetup]
                          | _ => rfl
                      | _ => rfl
                    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_or, hNoAnyD64,
                      Bool.false_eq_true, ↓reduceIte, hD64None, hGoMultiNone, hGoFpNone, hLocalBase] at hChkNoBlr
                    have runStep : ∀ (st' : Arm64StepState) (fs' : List Int) (opsRest : List Op),
                        (checkArm64AtomNoRelocStep qsortBodyCc (some (-16 : Int)) insn st freeSlots remOps' = some (st', fs', opsRest) ∨
                         checkArm64AtomMixedStep qsortBodyCc (some (-16 : Int)) insn st freeSlots remOps' = some (st', fs', opsRest) ∨
                         (checkArm64FramePtrSetup qsortBodyCc insn st [] = some st' ∧ fs' = freeSlots ∧ opsRest = remOps')) →
                        checkArm64AtomBlockInsnsSlow qsortBodySynthAtom qsortBodyCcTable qsortBodyCc hints
                          (mcfgOfBase 0#64 fn1.entry hints.blocks)
                          (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks) term
                          n (curOff + 4) st' fs' [] opsRest = true →
                        (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                          L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
                            (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
                          StackBelow sp1 remCap ∗
                          freeSlotsRes (sp1 + 0x10#64) freeSlots ∗
                          wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab (fun out _ => onExit out) remOps' env
                            (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env')) ⊢
                        WpAtEff (fun out _ => onExit out) (bodyBase + BitVec.ofNat 64 curOff) cont := by
                      intro st' fs' opsRest hStp hChkRest
                      exact qsortBody_step_noReloc (ctx := ctx) (pc := bodyBase + BitVec.ofNat 64 curOff)
                        (insn := insn) (st := st) (st' := st') (freeSlots := freeSlots) (freeSlots' := fs')
                        (remOps := remOps') (opsRest := opsRest) (onExit := onExit) (envCtx := envCtx)
                        (rbBody := rbBody) (sp1 := sp1) (fakeRet := fakeRet) (fs := fs)
                        (env := env) (tr := tr) (s := s) (F := StackBelow sp1 remCap)
                        (k := fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env')
                        (cont := cont)
                        hSp1Al hCompat hNoTpInsn hNoSimd hCodeAt hStp
                        (fun s' env' tr' => by
                          rw [hPc4]
                          exact ih n (Nat.lt_succ_self n) (curOff + 4) st' fs' opsRest fs env' tr' s'
                            hCompat (by omega) hNe8' (by omega) (by omega) hNoTpRest hChkRest)
                    cases hNR : checkArm64AtomNoRelocStep qsortBodyCc (some (-16 : Int)) insn st freeSlots remOps' with
                    | some res =>
                        rcases res with ⟨st', fs', opsRest⟩
                        rw [hNR] at hChkNoBlr
                        exact runStep st' fs' opsRest (Or.inl hNR) hChkNoBlr
                    | none =>
                        rw [hNR] at hChkNoBlr; dsimp only at hChkNoBlr
                        cases hMX : checkArm64AtomMixedStep qsortBodyCc (some (-16 : Int)) insn st freeSlots remOps' with
                        | some res =>
                            rcases res with ⟨st', fs', opsRest⟩
                            rw [hMX] at hChkNoBlr
                            exact runStep st' fs' opsRest (Or.inr (Or.inl hMX)) hChkNoBlr
                        | none =>
                            rw [hMX] at hChkNoBlr; dsimp only at hChkNoBlr
                            cases hFP : checkArm64FramePtrSetup qsortBodyCc insn st [] with
                            | some st' =>
                                rw [hFP] at hChkNoBlr
                                exact runStep st' freeSlots remOps' (Or.inr (Or.inr ⟨hFP, rfl, rfl⟩)) hChkNoBlr
                            | none => rw [hFP] at hChkNoBlr; cases hChkNoBlr
                  have hNoProbe : ∀ (ops : List Op),
                      checkArm64AtomStackProbeSlow qsortBodySynthAtom qsortBodyCc
                        (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
                        curOff insn st ops = none := by
                    intro ops
                    have hNoSimd := qsortBody_noSimd_at hGe4 (by omega) hMod4 hRel hDec
                    cases insn <;> try rfl
                    rename_i w0 op0 rd0 rn0 totalPages shift0
                    cases w0 <;> cases op0 <;> cases rd0 <;> cases rn0 <;> cases shift0 <;>
                      simp [qsortBodyNoSimdInsn, checkArm64AtomStackProbeSlow] at hNoSimd ⊢
                  cases remOps with
                  | nil =>
                      simp only [hNoProbe] at hChk
                      exact hRunNoBlr [] hChk
                  | cons op opsRest' =>
                      dsimp only [checkArm64AtomBlrOrSelfAdr] at hChk
                      cases hBlrChk : checkArm64AtomBlr qsortBodyCcTable qsortBodyCc hints curOff insn st op with
                      | none =>
                          rw [hBlrChk, hNoSelfAdr op] at hChk
                          simp only [Option.map_none, hNoProbe] at hChk
                          exact hRunNoBlr (op :: opsRest') hChk
                      | some st1 =>
                          rw [hBlrChk] at hChk; dsimp only at hChk
                          cases insn with
                          | blr rn =>
                              cases op with
                              | callInd fnPtrVar ccId argVars =>
                                  let FrameCall := freeSlotsRes (sp1 + 0x10#64) freeSlots
                                  have hFrameOp := wpOp_frame_l arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab
                                    (fun out _ => onExit out) (arm64WpSyscall_frame_erased { tlsBase := 0#64 } (fun out _ => onExit out))
                                    FrameCall (.callInd fnPtrVar ccId argVars) env (fun env' =>
                                      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab (fun out _ => onExit out) opsRest' env'
                                        (fun env'' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env''))
                                  have hStep := qsortBody_step_blr (pl := pl) (ctx := ctx) (hints := hints)
                                    (off := curOff) (rn := rn) (st := st) (st' := st1)
                                    (fnPtrVar := fnPtrVar) (ccId := ccId) (argVars := argVars)
                                    (onExit := onExit) (envCtx := envCtx) (rbBody := rbBody)
                                    (sp1 := sp1) (fakeRet := fakeRet) (remCap := remCap)
                                    (maxCalleeStack := maxCalleeStack) (indCalleeExtStack := indCalleeExtStack)
                                    (fs := fs) (env := env) (tr := tr) (s := s)
                                    (k := fun env' => FrameCall ∗ wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab
                                      (fun out _ => onExit out) opsRest' env'
                                      (fun env'' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env''))
                                    (cont := cont)
                                    hSp1Al hRemCap hIndExtStackLe hCompat hNoGoFp hFrame16 hIndCallsNil hIndCalleesNil
                                    hCodeAt hBlrChk hCallsIndExt
                                    (fun fs' s' env' tr' hCompat' => by
                                      have hAbEq : fs'.ab = fs.ab := hCompat'.2.2.1.trans hCompat.2.2.1.symm
                                      rw [hPc4, ← hAbEq]
                                      exact Entails.trans (by dsimp only [FrameCall]; sep_perm)
                                        (ih n (Nat.lt_succ_self n) (curOff + 4) st1 freeSlots opsRest' fs' env' tr' s'
                                          hCompat' (by omega) hNe8' (by omega) (by omega) hNoTpRest hChk))
                                  simp only [wpOps]
                                  refine Entails.trans
                                    (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                                      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := 0#64 } qsortBodyCc
                                        (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
                                      StackBelow sp1 remCap ∗
                                      (FrameCall ∗ wpOp arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab
                                        (fun out _ => onExit out) (.callInd fnPtrVar ccId argVars) env (fun env' =>
                                          wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } fs.ab (fun out _ => onExit out) opsRest' env'
                                            (fun env'' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env''))))
                                    (by dsimp only [FrameCall]; sep_perm)
                                    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hFrameOp))) hStep)
                              | _ => simp [checkArm64AtomBlr] at hBlrChk
                          | _ => simp [checkArm64AtomBlr] at hBlrChk

end VerifiedLibraries.Musl

