/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.V5
public import VerifiedLibraries.Libcxx.Proofs.Pure.Introsort
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16Defs
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16LexAtoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16LexDefs
public import VerifiedLibraries.Libcxx.Generated.StdIntrosortPod16LexDecomp
import ProofLib.Arm64.IPM
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.Pod16V5Helpers

/-!
# Shared ProofLib V5 Helpers & Tail-Alloca Bridge for `Pod16Lex` `std::__1::__introsort`

Internal support module imported privately by `Pod16LexIntrosortSmall`, `Pod16LexIntrosortPivot`,
and `Pod16LexIntrosort`:
- Structural Cert 1 tail-alloca partitioning (`introsortLexFnL1'`, `introsortLexHints'`,
  `introsortLexFnL2'`, `introsortLex_atom_ok'`) separating tail-call `B __sort3` (sym `9`) from
  non-tail `BL __sort3` (sym `0`) and moving `{__sort5 (5), __sort4 (6), __sort3_tail (9)}` into
  `tailAllocCallees` so `depth = 0` (`maxCalleeStack = 256`, `frameSize = 112`) covers tail-call
  `__sort5` (`304 ≤ 368`) without re-running full-atom `decide +kernel`.
- `wpLexIntroBlk` / `wpLexIntroOps` shorthands over `arm64V4Arch` and `introsortLexFnL2'`.
- 16-byte local stack swap scratch invariant `LexTemp16` with `allocaRes` conversion lemmas.
- Callee contract predicates `IntrosortLexBaseExt` (`depth ≥ 0`) and `IntrosortLexDeepExt` (`depth ≥ 1`).
- Reusable `Pod16` / `SliceBytesReader` stepping helpers and pure `BitVec` / `bytesLt` / `List` lemmas.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx.Sort.Pod16LexIntrosort

open VerifiedLibraries.Libcxx.Sort
open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Generated.StdIntrosortPod16LexDecomp

/-! ## 1. Structural Cert 1 Tail-Alloca Partitioning & L2 Function -/

public section

/-- Callee descriptor for tail-call `B __sort3` (`B30`, sym `9`), disjoint from non-tail `BL __sort3` (`0`). -/
@[expose] def sort3TailDesc : Arm64AtomCalleeDesc :=
  { sym := 9, ccId := 1, target := .sym stdSort3Pod16LexSym true, addend := 0, stackNeed := 0, flavor := .sysv }

/-- Tail-only callee symbols (`__sort5` = 5, `__sort4` = 6) moved from `callees` to `tailAllocCallees`. -/
@[expose] def introsortLexIsTailSym (s : SymId) : Bool :=
  (s == 5) || (s == 6)

/-- Replace block `idx`'s `.tailCall _ ccId args` terminator with `.tailCall newSym ccId args`. -/
@[expose] def renameBlockTailSym (idx : Nat) (newSym : SymId) (fn : V4Fn) : V4Fn :=
  { fn with
    blocks := fn.blocks.mapIdx fun i b =>
      if i == idx then
        match b.term with
        | .tailCall _ ccId args => { b with term := .tailCall newSym ccId args }
        | _ => b
      else b }

/-- Partition `hints.callees` by `isTailSym` and append an extra tail-call descriptor `extra`. -/
@[expose] def partitionAndAddTailAlloc (isTailSym : SymId → Bool)
    (extra : Arm64AtomCalleeDesc) (h : Arm64AtomHints) : Arm64AtomHints :=
  { h with
    callees := h.callees.filter (fun d => !isTailSym d.sym)
    tailAllocCallees := h.callees.filter (fun d => isTailSym d.sym) ++ [extra] }

/-- L1 function with `B30`'s tail call to `__sort3` assigned fresh `SymId = 9`. -/
@[expose] def introsortLexFnL1' : V4Fn :=
  renameBlockTailSym 30 9 stdIntrosortPod16Lex_l1

/-- Atom hints with `{5, 6, 9}` in `tailAllocCallees` and `{0, 1, 2, 3, 4, 7, 8}` in `callees`. -/
@[expose] def introsortLexHints' : Arm64AtomHints :=
  partitionAndAddTailAlloc introsortLexIsTailSym sort3TailDesc stdIntrosortPod16Lex_hints

/-- L2 function raised from `introsortLexFnL1'` (`95` blocks, identical to `stdIntrosortPod16Lex_l2`
    except `B30` has `.tailCall 9 1 [4, 6, 2, 0]`). -/
@[expose] def introsortLexFnL2' : V4Fn :=
  L2.raiseFn .erased introsortLexFnL1' L2.L2Hints.default

end

section Cert1Transform

private theorem relocSiteAt_mem {rs : List RelocSite} {off : Nat} {r : RelocSite}
    (h : relocSiteAt rs off = some r) : r ∈ rs := by
  unfold relocSiteAt at h
  exact List.mem_of_find?_eq_some h

private theorem find?_filter_eq_of_imp {α : Type _} (xs : List α) (p q : α → Bool)
    (hImp : ∀ x ∈ xs, p x = true → q x = true) :
    (xs.filter q).find? p = xs.find? p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hSub : ∀ y ∈ xs, p y = true → q y = true :=
        fun y hy hp => hImp y (List.mem_cons_of_mem x hy) hp
      cases hp : p x with
      | true =>
          have hq : q x = true := hImp x (List.mem_cons_self ..) hp
          simp only [List.filter_cons, hq, ↓reduceIte, List.find?_cons, hp]
      | false =>
          cases hq : q x <;>
            simp only [List.filter_cons, hq, ↓reduceIte, Bool.false_eq_true, List.find?_cons, hp, ih hSub]

private theorem nonTail_call26_find_eq
    {r : RelocSite} (hrMem : r ∈ stdIntrosortPod16LexCanonAtom.relocs) (hrNotJump : r.kind ≠ .jump26)
    (sym : SymId) (ccId : CallConvId) :
    introsortLexHints'.callees.find?
        (fun c => (c.sym == sym) && (c.ccId == ccId) && (c.target == r.target) && (c.addend == r.addend)) =
      stdIntrosortPod16Lex_hints.callees.find?
        (fun c => (c.sym == sym) && (c.ccId == ccId) && (c.target == r.target) && (c.addend == r.addend)) := by
  have hTgt : r.target ≠ .sym stdSort4Pod16LexSym true ∧ r.target ≠ .sym stdSort5Pod16LexSym true := by
    have hAll : stdIntrosortPod16LexCanonAtom.relocs.all (fun x =>
        (x.kind == .jump26) ||
        ((x.target != .sym stdSort4Pod16LexSym true) && (x.target != .sym stdSort5Pod16LexSym true))) = true := by
      decide
    have hX := List.all_eq_true.mp hAll r hrMem
    have hJ : (r.kind == .jump26) = false := beq_eq_false_iff_ne.mpr hrNotJump
    simp only [hJ, Bool.false_or, Bool.and_eq_true, bne_iff_ne] at hX
    exact hX
  dsimp only [introsortLexHints', partitionAndAddTailAlloc]
  refine find?_filter_eq_of_imp stdIntrosortPod16Lex_hints.callees _ _ fun d hd hp => ?_
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  have hTgtEq : d.target = r.target := hp.1.2
  simp only [stdIntrosortPod16Lex_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact absurd hTgtEq.symm hTgt.2
  · exact absurd hTgtEq.symm hTgt.1
  · decide
  · decide

private theorem selfCall_find_eq (sym : SymId) (ccId : CallConvId) :
    introsortLexHints'.callees.find?
        (fun c => (c.sym == sym) && (c.ccId == ccId) &&
          (c.target == .atom stdIntrosortPod16LexCanonAtom.id 0) && (c.addend == 0)) =
      stdIntrosortPod16Lex_hints.callees.find?
        (fun c => (c.sym == sym) && (c.ccId == ccId) &&
          (c.target == .atom stdIntrosortPod16LexCanonAtom.id 0) && (c.addend == 0)) := by
  dsimp only [introsortLexHints', partitionAndAddTailAlloc]
  refine find?_filter_eq_of_imp stdIntrosortPod16Lex_hints.callees _ _ fun d hd hp => ?_
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  simp only [stdIntrosortPod16Lex_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · cases hp.1.2
  · cases hp.1.2
  · decide
  · decide

private theorem relocs_jump_or_call
    {r : RelocSite} (hr : r ∈ stdIntrosortPod16LexCanonAtom.relocs) :
    r.kind = .jump26 ∨ r.kind = .call26 := by
  have hAll : stdIntrosortPod16LexCanonAtom.relocs.all
      (fun x => (x.kind == .jump26) || (x.kind == .call26)) = true := by
    decide
  have hX := List.all_eq_true.mp hAll r hr
  simpa only [Bool.or_eq_true, beq_iff_eq] using hX

private theorem nonTail_fastLoop_mono
    (mcfg0 : MachCFG Instr) (initFreeSlots : List Int)
    (entryLocs : BlockId → L1.LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → L1.PreservedMap Arm64Loc) (blkRetState : BlockId → L1.SavedLocState)
    (localBaseOff : Option Int) (anyBlkD64 : Bool) (term : Term)
    (hNoTail : match term with | .tailCall _ _ _ => False | _ => True) :
    ∀ (count curOff : Nat) (prevW? : Option (BitVec 32)) (remBytes : List (BitVec 8))
      (st : Arm64StepState) (freeSlots : List Int) (d64Spills : List (Arm64Loc × Int))
      (remOps : List Op),
      checkArm64AtomBlockInsnsFastLoop stdIntrosortPod16LexCanonAtom stdIntrosortPod16Lex_ccTable
        stdIntrosortPod16Lex_cc stdIntrosortPod16Lex_hints mcfg0 initFreeSlots
        entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 false term
        count curOff prevW? remBytes st freeSlots d64Spills remOps = true →
      checkArm64AtomBlockInsnsFastLoop stdIntrosortPod16LexCanonAtom stdIntrosortPod16Lex_ccTable
        stdIntrosortPod16Lex_cc introsortLexHints' mcfg0 initFreeSlots
        entryLocs blkSpOff blkSaved blkRetState localBaseOff anyBlkD64 false term
        count curOff prevW? remBytes st freeSlots d64Spills remOps = true := by
  intro count
  induction count using Nat.strongRecOn with
  | ind count ih =>
      intro curOff prevW? remBytes st freeSlots d64Spills remOps hOk
      cases count with
      | zero =>
          unfold checkArm64AtomBlockInsnsFastLoop at hOk ⊢
          exact hOk
      | succ n =>
          unfold checkArm64AtomBlockInsnsFastLoop at hOk ⊢
          cases hRel : relocSiteAt stdIntrosortPod16LexCanonAtom.relocs curOff with
          | some r =>
              simp only [hRel] at hOk ⊢
              have hRelMem : r ∈ stdIntrosortPod16LexCanonAtom.relocs := relocSiteAt_mem hRel
              rcases relocs_jump_or_call hRelMem with hJ | hCall
              · simp only [hJ, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hOk
                unfold checkArm64AtomTailJump26Rem checkArm64AtomTailJump26AllocRem at hOk
                cases term with
                | tailCall _ _ _ => exact hNoTail.elim
                | _ => cases remOps <;> simp at hOk
              · have hNotJ : r.kind ≠ .jump26 := by rw [hCall]; decide
                have hCall26Eq :
                    checkArm64AtomCall26OpsRem stdIntrosortPod16Lex_ccTable stdIntrosortPod16Lex_cc
                      introsortLexHints' curOff r (word32OfRem remBytes) st remOps =
                    checkArm64AtomCall26OpsRem stdIntrosortPod16Lex_ccTable stdIntrosortPod16Lex_cc
                      stdIntrosortPod16Lex_hints curOff r (word32OfRem remBytes) st remOps := by
                  cases remOps with
                  | nil => rfl
                  | cons op opsRest =>
                      cases op with
                      | call sym ccId argVars =>
                          unfold checkArm64AtomCall26OpsRem checkArm64AtomCall26D64Rem
                          dsimp only [introsortLexHints', partitionAndAddTailAlloc] at ⊢
                          have hF := nonTail_call26_find_eq hRelMem hNotJ sym ccId
                          dsimp only [introsortLexHints', partitionAndAddTailAlloc] at hF
                          rw [hF]
                          rfl
                      | _ => rfl
                simp only [hCall] at hOk ⊢
                dsimp only [lo12RelocScale?] at hOk ⊢
                simp only [reduceCtorEq, beq_iff_eq, ↓reduceIte, Option.isSome_none,
                  Bool.false_eq_true] at hOk ⊢
                rw [hCall26Eq]
                cases hC : checkArm64AtomCall26OpsRem stdIntrosortPod16Lex_ccTable stdIntrosortPod16Lex_cc
                    stdIntrosortPod16Lex_hints curOff r (word32OfRem remBytes) st remOps with
                | none => simp [hC] at hOk
                | some res =>
                    simp only [hC] at hOk ⊢
                    exact ih n (by omega) _ _ _ res.1 freeSlots d64Spills res.2 hOk
          | none =>
              simp only [hRel] at hOk ⊢
              cases remBytes with
              | nil => simp at hOk
              | cons b0 bs1 =>
                cases bs1 with
                | nil => simp at hOk
                | cons b1 bs2 =>
                  cases bs2 with
                  | nil => simp at hOk
                  | cons b2 bs3 =>
                    cases bs3 with
                    | nil => simp at hOk
                    | cons b3 remRest =>
                      simp only at hOk ⊢
                      cases hDec : _root_.Arm64.decode (b3 ++ b2 ++ b1 ++ b0) with
                      | none => simp [hDec] at hOk
                      | some insn =>
                          simp only [hDec] at hOk ⊢
                          have hTailBrEq :
                              checkArm64AtomTailBrFast stdIntrosortPod16Lex_ccTable stdIntrosortPod16Lex_cc
                                introsortLexHints' curOff insn st remOps term =
                              checkArm64AtomTailBrFast stdIntrosortPod16Lex_ccTable stdIntrosortPod16Lex_cc
                                stdIntrosortPod16Lex_hints curOff insn st remOps term := rfl
                          have hSwEq :
                              checkArm64AtomSwitchFast stdIntrosortPod16LexCanonAtom
                                introsortLexHints' mcfg0 entryLocs blkSpOff blkSaved blkRetState
                                curOff insn st remOps term =
                              checkArm64AtomSwitchFast stdIntrosortPod16LexCanonAtom
                                stdIntrosortPod16Lex_hints mcfg0 entryLocs blkSpOff blkSaved blkRetState
                                curOff insn st remOps term := rfl
                          have hBlEq : introsortLexHints'.blocks = stdIntrosortPod16Lex_hints.blocks := rfl
                          have hStepEq :
                              checkArm64AtomNonRelocStepFast stdIntrosortPod16LexCanonAtom
                                stdIntrosortPod16Lex_ccTable stdIntrosortPod16Lex_cc
                                introsortLexHints' localBaseOff anyBlkD64 false n curOff
                                (b3 ++ b2 ++ b1 ++ b0) remRest insn st freeSlots d64Spills remOps =
                              checkArm64AtomNonRelocStepFast stdIntrosortPod16LexCanonAtom
                                stdIntrosortPod16Lex_ccTable stdIntrosortPod16Lex_cc
                                stdIntrosortPod16Lex_hints localBaseOff anyBlkD64 false n curOff
                                (b3 ++ b2 ++ b1 ++ b0) remRest insn st freeSlots d64Spills remOps := by
                            cases insn with
                            | bl _ =>
                                cases remOps with
                                | nil => rfl
                                | cons op opsRest =>
                                    cases op with
                                    | call sym ccId argVars =>
                                        unfold checkArm64AtomNonRelocStepFast checkArm64AtomSelfCall
                                        have hF := selfCall_find_eq sym ccId
                                        dsimp only [introsortLexHints', partitionAndAddTailAlloc] at hF ⊢
                                        rw [hF]
                                        rfl
                                    | _ => rfl
                            | _ => rfl
                          cases n with
                          | zero =>
                              dsimp only at hOk ⊢
                              rw [hTailBrEq, hSwEq, hBlEq, hStepEq]
                              cases hBad : checkArm64AtomBadInsn false (b3 ++ b2 ++ b1 ++ b0) insn with
                              | true => simp [hBad] at hOk
                              | false =>
                                  simp only [hBad, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
                                  cases hTB : checkArm64AtomTailBrFast stdIntrosortPod16Lex_ccTable
                                      stdIntrosortPod16Lex_cc stdIntrosortPod16Lex_hints curOff insn st remOps term with
                                  | true => simp only [hTB, ↓reduceIte] at hOk ⊢; exact hOk
                                  | false =>
                                      simp only [hTB, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
                                      cases hSw : checkArm64AtomSwitchFast stdIntrosortPod16LexCanonAtom
                                          stdIntrosortPod16Lex_hints mcfg0 entryLocs blkSpOff blkSaved blkRetState
                                          curOff insn st remOps term with
                                      | true => simp only [hSw, ↓reduceIte] at hOk ⊢; exact hOk
                                      | false =>
                                          simp only [hSw, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
                                          cases hTm : checkArm64Term stdIntrosortPod16Lex_cc mcfg0
                                              entryLocs blkSpOff blkSaved blkRetState (BitVec.ofNat 64 curOff)
                                              insn st remOps term with
                                          | true => simp only [hTm, ↓reduceIte] at hOk ⊢; exact hOk
                                          | false =>
                                              simp only [hTm, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
                                              cases hSt : checkArm64AtomNonRelocStepFast stdIntrosortPod16LexCanonAtom
                                                  stdIntrosortPod16Lex_ccTable stdIntrosortPod16Lex_cc
                                                  stdIntrosortPod16Lex_hints localBaseOff anyBlkD64 false 0 curOff
                                                  (b3 ++ b2 ++ b1 ++ b0) remRest insn st freeSlots d64Spills remOps with
                                              | step1 st' fs' d64' opsRest =>
                                                  simp only [hSt] at hOk ⊢
                                                  exact ih 0 (by omega) _ _ _ st' fs' d64' opsRest hOk
                                              | probe5 _ _ _ => simp [hSt] at hOk
                                              | goMulti _ _ _ _ => simp [hSt] at hOk
                                              | fail => simp [hSt] at hOk
                          | succ m =>
                              dsimp only at hOk ⊢
                              rw [hStepEq]
                              cases hSt : checkArm64AtomNonRelocStepFast stdIntrosortPod16LexCanonAtom
                                  stdIntrosortPod16Lex_ccTable stdIntrosortPod16Lex_cc
                                  stdIntrosortPod16Lex_hints localBaseOff anyBlkD64 false (m + 1) curOff
                                  (b3 ++ b2 ++ b1 ++ b0) remRest insn st freeSlots d64Spills remOps with
                              | step1 st' fs' d64' opsRest =>
                                  simp only [hSt] at hOk ⊢
                                  exact ih (m + 1) (by omega) _ _ _ st' fs' d64' opsRest hOk
                              | probe5 remRest20 st' opsRest =>
                                  simp only [hSt] at hOk ⊢
                                  cases m with
                                  | zero => cases hOk
                                  | succ n1 =>
                                    cases n1 with
                                    | zero => cases hOk
                                    | succ n2 =>
                                      cases n2 with
                                      | zero => cases hOk
                                      | succ n' =>
                                        exact ih n' (by omega) _ _ _ st' freeSlots d64Spills opsRest hOk
                              | goMulti extra remAfter st' fs' =>
                                  simp only [hSt] at hOk ⊢
                                  rcases extra with _ | _ | _ | _ | _ | _
                                  · cases hOk
                                  · exact ih m (by omega) _ _ _ st' fs' d64Spills remOps hOk
                                  · rcases m with _ | n'
                                    · cases hOk
                                    · exact ih n' (by omega) _ _ _ st' fs' d64Spills remOps hOk
                                  · rcases m with _ | _ | n'
                                    · cases hOk
                                    · cases hOk
                                    · exact ih n' (by omega) _ _ _ st' fs' d64Spills remOps hOk
                                  · rcases m with _ | _ | _ | n'
                                    · cases hOk
                                    · cases hOk
                                    · cases hOk
                                    · exact ih n' (by omega) _ _ _ st' fs' d64Spills remOps hOk
                                  · cases hOk
                              | fail => simp [hSt] at hOk

private theorem nonTail_block_mono
    (mcfg0 : MachCFG Instr) (initFreeSlots : List Int)
    (bh : Arm64AtomBlockHint) (blk : V4Block)
    (hNoTail : match blk.term with | .tailCall _ _ _ => False | _ => True)
    (hOk : checkArm64AtomBlock stdIntrosortPod16LexCanonAtom stdIntrosortPod16Lex_ccTable
      stdIntrosortPod16Lex_cc stdIntrosortPod16Lex_hints mcfg0 initFreeSlots bh blk = true) :
    checkArm64AtomBlock stdIntrosortPod16LexCanonAtom stdIntrosortPod16Lex_ccTable
      stdIntrosortPod16Lex_cc introsortLexHints' mcfg0 initFreeSlots bh blk = true := by
  unfold checkArm64AtomBlock at hOk ⊢
  cases hD : bh.dead with
  | true =>
      simp only [hD, ↓reduceIte] at hOk ⊢
      exact hOk
  | false =>
      simp only [hD, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
      cases hS : bh.stop with
      | true => simp [hS] at hOk
      | false =>
          simp only [hS, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
          have hSp : introsortLexHints'.spills = stdIntrosortPod16Lex_hints.spills := rfl
          have hBl : introsortLexHints'.blocks = stdIntrosortPod16Lex_hints.blocks := rfl
          have hFb : introsortLexHints'.frameBaseOff = stdIntrosortPod16Lex_hints.frameBaseOff := rfl
          have hCh : introsortLexHints'.chunks = stdIntrosortPod16Lex_hints.chunks := rfl
          rw [hSp]
          cases hU : checkArm64AtomUndefLocs stdIntrosortPod16Lex_cc bh.undefLocs
              { locMap := bh.entryLocs, spOffset := bh.spOff, savedMap := bh.saved,
                retState := bh.retState, spills := stdIntrosortPod16Lex_hints.spills } blk.ops with
          | none => simp [hU] at hOk
          | some res =>
              simp only [hU] at hOk ⊢
              unfold checkArm64AtomBlockInsns at hOk ⊢
              simp only [hBl, hFb, hCh]
              cases hLen0 : (bh.insnsLen == 0) with
              | true =>
                simp only [hLen0, ↓reduceIte] at hOk ⊢
                exact nonTail_fastLoop_mono mcfg0 initFreeSlots _ _ _ _ _ _ blk.term hNoTail
                  _ _ _ _ _ _ _ _ hOk
              | false =>
                simp only [hLen0, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
                cases hMod : (!decide (bh.off % 4 = 0)) with
                | true => simp [hMod] at hOk
                | false =>
                  simp only [hMod, Bool.false_eq_true, ↓reduceIte] at hOk ⊢
                  by_cases hOff4 : 4 ≤ bh.off
                  · simp only [hOff4, ↓reduceIte] at hOk ⊢
                    exact nonTail_fastLoop_mono mcfg0 initFreeSlots _ _ _ _ _ _ blk.term hNoTail
                      _ _ _ _ _ _ _ _ hOk
                  · simp only [hOff4, ↓reduceIte] at hOk ⊢
                    exact nonTail_fastLoop_mono mcfg0 initFreeSlots _ _ _ _ _ _ blk.term hNoTail
                      _ _ _ _ _ _ _ _ hOk

private theorem nonTail_blocksAux_mono
    (mcfg0 : MachCFG Instr) (initFreeSlots : List Int) :
    ∀ (hs : List Arm64AtomBlockHint) (bs : List V4Block),
      bs.all (fun b => match b.term with | .tailCall _ _ _ => false | _ => true) = true →
      checkArm64AtomBlocksAux stdIntrosortPod16LexCanonAtom stdIntrosortPod16Lex_ccTable
        stdIntrosortPod16Lex_cc stdIntrosortPod16Lex_hints mcfg0 initFreeSlots hs bs = true →
      checkArm64AtomBlocksAux stdIntrosortPod16LexCanonAtom stdIntrosortPod16Lex_ccTable
        stdIntrosortPod16Lex_cc introsortLexHints' mcfg0 initFreeSlots hs bs = true
  | [], [], _, _ => rfl
  | h :: hs, b :: bs, hAll, hOk => by
      simp only [List.all_cons, Bool.and_eq_true] at hAll
      simp only [checkArm64AtomBlocksAux, Bool.and_eq_true] at hOk ⊢
      refine ⟨nonTail_block_mono mcfg0 initFreeSlots h b ?_ hOk.1,
        nonTail_blocksAux_mono mcfg0 initFreeSlots hs bs hAll.2 hOk.2⟩
      cases hT : b.term with
      | tailCall _ _ _ => simp [hT] at hAll
      | _ => trivial
  | [], _ :: _, _, hOk => by simp [checkArm64AtomBlocksAux] at hOk
  | _ :: _, [], _, hOk => by simp [checkArm64AtomBlocksAux] at hOk

private theorem checkArm64AtomBlocksAux_split_at
    (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (mcfg0 : MachCFG Instr) (initFreeSlots : List Int)
    (k : Nat) (hs : List Arm64AtomBlockHint) (bs : List V4Block)
    (hk : k < hs.length) (hLen : hs.length = bs.length)
    (hOk : checkArm64AtomBlocksAux atom ccTable cc hints mcfg0 initFreeSlots hs bs = true) :
    checkArm64AtomBlocksAux atom ccTable cc hints mcfg0 initFreeSlots (hs.take k) (bs.take k) = true ∧
    checkArm64AtomBlock atom ccTable cc hints mcfg0 initFreeSlots (hs[k]'hk) (bs[k]'(by omega)) = true ∧
    checkArm64AtomBlocksAux atom ccTable cc hints mcfg0 initFreeSlots (hs.drop (k + 1)) (bs.drop (k + 1)) = true := by
  have h1 : hs = hs.take k ++ hs[k]'hk :: hs.drop (k + 1) := by
    have := List.take_append_drop k hs
    rw [List.drop_eq_getElem_cons hk] at this
    exact this.symm
  have h2 : bs = bs.take k ++ bs[k]'(by omega) :: bs.drop (k + 1) := by
    have := List.take_append_drop k bs
    rw [List.drop_eq_getElem_cons (by omega)] at this
    exact this.symm
  rw [h1, h2, checkArm64AtomBlocksAux_append _ _ _ _ _ _ _ _ _ _ (by simp; omega)] at hOk
  simp only [checkArm64AtomBlocksAux, Bool.and_eq_true] at hOk
  exact ⟨hOk.1, hOk.2.1, hOk.2.2⟩

private theorem checkArm64AtomBlocksAux_join_at
    (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (mcfg0 : MachCFG Instr) (initFreeSlots : List Int)
    (k : Nat) (hs : List Arm64AtomBlockHint) (bs : List V4Block)
    (hk : k < hs.length) (hLen : hs.length = bs.length)
    (hPre : checkArm64AtomBlocksAux atom ccTable cc hints mcfg0 initFreeSlots (hs.take k) (bs.take k) = true)
    (hMid : checkArm64AtomBlock atom ccTable cc hints mcfg0 initFreeSlots (hs[k]'hk) (bs[k]'(by omega)) = true)
    (hPost : checkArm64AtomBlocksAux atom ccTable cc hints mcfg0 initFreeSlots (hs.drop (k + 1)) (bs.drop (k + 1)) = true) :
    checkArm64AtomBlocksAux atom ccTable cc hints mcfg0 initFreeSlots hs bs = true := by
  have h1 : hs = hs.take k ++ hs[k]'hk :: hs.drop (k + 1) := by
    have := List.take_append_drop k hs
    rw [List.drop_eq_getElem_cons hk] at this
    exact this.symm
  have h2 : bs = bs.take k ++ bs[k]'(by omega) :: bs.drop (k + 1) := by
    have := List.take_append_drop k bs
    rw [List.drop_eq_getElem_cons (by omega)] at this
    exact this.symm
  rw [h1, h2]
  exact checkArm64AtomBlocksAux_of_append _ _ _ _ _ _ _ _ _ _ hPre
    (by simp only [checkArm64AtomBlocksAux, hMid, hPost, Bool.and_self])

private theorem introsortLex_tailBlocks_ok :
    let mcfg0 := mcfgOfBase 0#64 introsortLexFnL1'.entry introsortLexHints'.blocks
    let initFs := frameChunksInitSlots (-(introsortLexHints'.frameSize : Int)) introsortLexHints'.chunks
    checkArm64AtomBlock stdIntrosortPod16LexCanonAtom stdIntrosortPod16Lex_ccTable
      stdIntrosortPod16Lex_cc introsortLexHints' mcfg0 initFs
      (introsortLexHints'.blocks[30]'(by decide)) (introsortLexFnL1'.blocks[30]'(by decide)) = true ∧
    checkArm64AtomBlock stdIntrosortPod16LexCanonAtom stdIntrosortPod16Lex_ccTable
      stdIntrosortPod16Lex_cc introsortLexHints' mcfg0 initFs
      (introsortLexHints'.blocks[31]'(by decide)) (introsortLexFnL1'.blocks[31]'(by decide)) = true ∧
    checkArm64AtomBlock stdIntrosortPod16LexCanonAtom stdIntrosortPod16Lex_ccTable
      stdIntrosortPod16Lex_cc introsortLexHints' mcfg0 initFs
      (introsortLexHints'.blocks[41]'(by decide)) (introsortLexFnL1'.blocks[41]'(by decide)) = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end Cert1Transform

public section

/-- Structural Cert 1 certificate for `introsortLexHints'` and `introsortLexFnL1'`, derived from
    `stdIntrosortPod16Lex_atom_ok` via structural monotonicity on the 92 non-tail blocks plus
    direct verification of the 3 tail-call blocks `B30` (`__sort3`), `B31` (`__sort5`), `B41` (`__sort4`). -/
theorem introsortLex_atom_ok' :
    checkArm64Atom stdIntrosortPod16LexCanonAtom stdIntrosortPod16Lex_ccTable
      introsortLexHints' introsortLexFnL1' = true := by
  have hCc : stdIntrosortPod16Lex_ccTable.lookup stdIntrosortPod16Lex_l1.cc = some stdIntrosortPod16Lex_cc := by
    decide
  let h0 := stdIntrosortPod16Lex_hints
  let f0 := stdIntrosortPod16Lex_l1
  let mcfg0 := mcfgOfBase 0#64 f0.entry h0.blocks
  let initFs := frameChunksInitSlots (-(h0.frameSize : Int)) h0.chunks
  have hChk0 := stdIntrosortPod16Lex_atom_ok
  unfold checkArm64Atom at hChk0
  rw [hCc, Bool.and_eq_true] at hChk0
  -- Split original checked blocks at indices 30, 31, and 41 (0..29, 30, 31, 32..40, 41, 42..94).
  have ⟨h0_29, _, h31_94⟩ := checkArm64AtomBlocksAux_split_at _ _ _ h0 mcfg0 initFs 30
    h0.blocks f0.blocks (by decide) (by decide) hChk0.2
  have ⟨_, _, h32_94⟩ := checkArm64AtomBlocksAux_split_at _ _ _ h0 mcfg0 initFs 0
    (h0.blocks.drop 31) (f0.blocks.drop 31) (by decide) (by decide) h31_94
  have hDrop32H : (h0.blocks.drop 31).drop 1 = h0.blocks.drop 32 := by simp [List.drop_drop]
  have hDrop32F : (f0.blocks.drop 31).drop 1 = f0.blocks.drop 32 := by simp [List.drop_drop]
  rw [hDrop32H, hDrop32F] at h32_94
  have ⟨h32_40, _, h42_94⟩ := checkArm64AtomBlocksAux_split_at _ _ _ h0 mcfg0 initFs 9
    (h0.blocks.drop 32) (f0.blocks.drop 32) (by decide) (by decide) h32_94
  have hDrop42H : (h0.blocks.drop 32).drop 10 = h0.blocks.drop 42 := by simp [List.drop_drop]
  have hDrop42F : (f0.blocks.drop 32).drop 10 = f0.blocks.drop 42 := by simp [List.drop_drop]
  rw [hDrop42H, hDrop42F] at h42_94
  -- Transport the 3 non-tail slices structurally to `introsortLexHints'`.
  have h0_29' := nonTail_blocksAux_mono mcfg0 initFs _ _ (by decide) h0_29
  have h32_40' := nonTail_blocksAux_mono mcfg0 initFs _ _ (by decide) h32_40
  have h42_94' := nonTail_blocksAux_mono mcfg0 initFs _ _ (by decide) h42_94
  obtain ⟨hB30, hB31, hB41⟩ := introsortLex_tailBlocks_ok
  -- Reassemble `[0..29] ++ [30] ++ [31] ++ [32..40] ++ [41] ++ [42..94]`.
  have hTake30F : introsortLexFnL1'.blocks.take 30 = f0.blocks.take 30 := by decide +kernel
  have hSlice32_40F : (introsortLexFnL1'.blocks.drop 32).take 9 = (f0.blocks.drop 32).take 9 := by
    decide +kernel
  have hDrop42F' : introsortLexFnL1'.blocks.drop 42 = f0.blocks.drop 42 := by decide +kernel
  have h32_94' : checkArm64AtomBlocksAux stdIntrosortPod16LexCanonAtom stdIntrosortPod16Lex_ccTable
      stdIntrosortPod16Lex_cc introsortLexHints' mcfg0 initFs
      (introsortLexHints'.blocks.drop 32) (introsortLexFnL1'.blocks.drop 32) = true := by
    refine checkArm64AtomBlocksAux_join_at _ _ _ introsortLexHints' mcfg0 initFs 9 _ _
      (by decide) (by decide) ?_ ?_ ?_
    · rw [hSlice32_40F]; exact h32_40'
    · simp only [List.getElem_drop]; exact hB41
    · rw [List.drop_drop, List.drop_drop, hDrop42F']; exact h42_94'
  have h31_94' : checkArm64AtomBlocksAux stdIntrosortPod16LexCanonAtom stdIntrosortPod16Lex_ccTable
      stdIntrosortPod16Lex_cc introsortLexHints' mcfg0 initFs
      (introsortLexHints'.blocks.drop 31) (introsortLexFnL1'.blocks.drop 31) = true := by
    refine checkArm64AtomBlocksAux_join_at _ _ _ introsortLexHints' mcfg0 initFs 0 _ _
      (by decide) (by decide) (by simp [checkArm64AtomBlocksAux]) ?_ ?_
    · simp only [List.getElem_drop]; exact hB31
    · rw [List.drop_drop, List.drop_drop]; exact h32_94'
  have hAll' : checkArm64AtomBlocksAux stdIntrosortPod16LexCanonAtom stdIntrosortPod16Lex_ccTable
      stdIntrosortPod16Lex_cc introsortLexHints' mcfg0 initFs
      introsortLexHints'.blocks introsortLexFnL1'.blocks = true := by
    refine checkArm64AtomBlocksAux_join_at _ _ _ introsortLexHints' mcfg0 initFs 30 _ _
      (by decide) (by decide) ?_ hB30 h31_94'
    rw [hTake30F]; exact h0_29'
  have hHdr' : checkArm64AtomHeaderFor stdIntrosortPod16LexCanonAtom stdIntrosortPod16Lex_cc
      introsortLexHints' introsortLexFnL1' = true := by
    decide +kernel
  exact checkArm64Atom_of_headerFor_and_blocksAux _ _ _ introsortLexHints' introsortLexFnL1'
    hCc hHdr' hAll'

theorem introsortLex_l1_noTls : fnUsesTlsBase introsortLexFnL1' = false := by
  decide +kernel

theorem introsortLex_l2_allocas :
    introsortLexFnL2'.allocas = [{ size := 16, align := 16 }] := by
  decide

/-! ## 2. `wpBlockTerm` / `wpOps` Shorthands & 16-Byte Local Alloca Invariant -/

abbrev wpLexIntroBlk (ext : Arm64EnvCtx) (onExit : ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (blk : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm arm64V4Arch .erased ext { tlsBase := 0#64 }
    introsortLexFnL2' ab post tailPost (fun o _ => onExit o) blk args

abbrev wpLexIntroOps (ext : Arm64EnvCtx) (onExit : ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (ops : List Op) (env : List Val)
    (k : List Val → SepProp) : SepProp :=
  wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab
    (fun o _ => onExit o) ops env k

/-- 16-byte stack swap scratch slot (`[ab 0 .. ab 0 + 16)`): either uninitialized or holding a `Pod16`. -/
@[expose] def LexTemp16 (ab : AllocaId → BitVec 64) : SepProp :=
  ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗
  (ptsToUninit (ab 0) 16 ∨ₛ (∃ₛ v : Pod16, ptsTo (ab 0) .full (pod16Bytes v)))

theorem allocaRes_lexIntro_eq (ab : AllocaId → BitVec 64) :
    allocaRes introsortLexFnL2'.allocas ab =
      (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16) ∗ emp := by
  rw [introsortLex_l2_allocas]
  simp [allocaRes, allocaResAux]

theorem allocaRes_lexIntro_to_temp16 (ab : AllocaId → BitVec 64) :
    allocaRes introsortLexFnL2'.allocas ab ⊢ LexTemp16 ab := by
  rw [allocaRes_lexIntro_eq, LexTemp16]
  refine Entails.trans (by sep_perm :
    ((⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16) ∗ emp) ⊢
    ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16) ?_
  exact sepConj_mono_right _ (sepOr_intro_left _ _)

theorem allocaRes_of_lexTemp16 (ab : AllocaId → BitVec 64) :
    LexTemp16 ab ⊢ |==> allocaRes introsortLexFnL2'.allocas ab := by
  rw [LexTemp16, allocaRes_lexIntro_eq]
  refine pure_sepConj_elim_left fun hB => ?_
  refine sepOr_elim ?_ (sepExists_elim fun v => ?_)
  · refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_
      (by sep_perm : ((⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16) ∗ emp) ⊢ _)
    refine Entails.trans ?_ (sepConj_mono_left emp (pure_sepConj_intro_left hB (Entails.refl _)))
    sep_perm
  · have hRec := bupd_reclaim_ptsTo (L := arm64V4Arch.logic) (ab 0) (pod16Bytes v)
    rw [pod16Bytes_length] at hRec
    refine Entails.trans hRec (bupd_mono ?_)
    refine Entails.trans ?_
      (by sep_perm : ((⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16) ∗ emp) ⊢ _)
    refine Entails.trans ?_ (sepConj_mono_left emp (pure_sepConj_intro_left hB (Entails.refl _)))
    change ptsToUninit (ab 0) 16 ⊢ ptsToUninit (ab 0) 16 ∗ emp
    sep_perm

/-! ## 3. Callee Environment Contract Predicates -/

/-- Base callee contracts available at all depths (`d ≥ 0`): tail-calls `__sort3` (`sym 9`),
    `__sort4` (`sym 6`), `__sort5` (`sym 5`) wrapped with `V4CallSpec.withTailAlloca`, plus
    heapsort helpers `__sift_down` (`sym 7`) and `__pop_heap` (`sym 8`). -/
structure IntrosortLexBaseExt (ext : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (reader : SliceBytesReader) : Prop where
  sort3Tail : ∀ a0 a1 a2 : Pod16,
    ext.calls 9 1 (V4CallSpec.withTailAlloca introsortLexFnL2'.allocas ab
      (V4CallSpec.ofCallSpecExact 1 4 0 (stdSort3Pod16LexSpec reader a0 a1 a2)))
  sort4 : ∀ a0 a1 a2 a3 : Pod16,
    ext.calls 6 4 (V4CallSpec.withTailAlloca introsortLexFnL2'.allocas ab
      (V4CallSpec.ofCallSpecExact 4 5 0 (stdSort4Pod16LexSpec reader a0 a1 a2 a3)))
  sort5 : ∀ a0 a1 a2 a3 a4 : Pod16,
    ext.calls 5 5 (V4CallSpec.withTailAlloca introsortLexFnL2'.allocas ab
      (V4CallSpec.ofCallSpecExact 5 6 0 (stdSort5Pod16LexSpec reader a0 a1 a2 a3 a4)))
  siftDown : ∀ (ys : List Pod16) (startIdx : Nat),
    ext.calls 7 1 (V4CallSpec.ofCallSpecExact 1 4 0 (stdSiftDownPod16LexSpec reader ys startIdx))
  popHeap : ∀ ys : List Pod16,
    ext.calls 8 1 (V4CallSpec.ofCallSpecExact 1 4 0 (stdPopHeapPod16LexSpec reader ys))

/-- Additional callee contracts available at depth `d ≥ 1`: non-tail pivot `__sort3` (`sym 0`),
    `__partition_with_equals_on_right` (`sym 1`), `__insertion_sort_incomplete` (`sym 2`),
    `__partition_with_equals_on_left` (`sym 4`), and recursive `__introsort` (`sym 3`, `d' ≤ maxRecDepth`). -/
structure IntrosortLexDeepExt (ext : Arm64EnvCtx) (maxRecDepth : Nat)
    (reader : SliceBytesReader) : Prop where
  sort3 : ∀ a0 a1 a2 : Pod16,
    ext.calls 0 1 (V4CallSpec.ofCallSpecExact 1 4 0 (stdSort3Pod16LexSpec reader a0 a1 a2))
  partRight : ∀ ys : List Pod16,
    ext.calls 1 2 (V4CallSpec.ofCallSpecExact 2 3 2 (stdPartRightPod16LexSpec reader ys))
  insSortInc : ∀ ys : List Pod16,
    ext.calls 2 3 (V4CallSpec.ofCallSpecExact 3 3 1 (stdInsSortIncPod16LexSpec reader ys))
  partLeft : ∀ ys : List Pod16,
    ext.calls 4 3 (V4CallSpec.ofCallSpecExact 3 3 1 (stdPartLeftPod16LexSpec reader ys))
  recIntro : ∀ (ys : List Pod16) (d' : Nat) (lm' : Bool) (dqS' : Dfrac) (sV' : Pod16),
    d' ≤ maxRecDepth →
    ext.calls 3 4 (V4CallSpec.ofCallSpecExact 4 5 0
      (stdIntrosortPod16LexSpec reader ys d' lm' dqS' sV'))

/-! ## 4. Shared `wpLexIntroOps` Stepping Helpers & Return Block `B74` -/

theorem sepExists_sepConj_elim_left {α : Type} {Φ : α → SepProp} {F Q : SepProp}
    (h : ∀ x, (Φ x ∗ F) ⊢ Q) : ((∃ₛ x, Φ x) ∗ F) ⊢ Q := by
  ipm enter as [⟨x, hx⟩, hf]
  ipm exit
  exact Entails.trans (sepConj_elim_right _ _) (h x)

theorem wpLexIntroOps_load_pod16_lo {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {base : BitVec 64} {dq : Dfrac} {xs : List Pod16} {i : Nat} {F : SepProp}
    (hi : i < xs.length) (hBound : 16 * xs.length ≤ 2 ^ 64)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 (16 * i))
    (hCont : (ptsTo base dq (pod16ListBytes xs) ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        rest (.int .w64 (xs[i]'hi).1 :: env) k) :
    (ptsTo base dq (pod16ListBytes xs) ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.load .w64 addrVar :: rest) env k :=
  wpOps_load_pod16_lo (A := arm64V4Arch) rfl hi hBound hAddr hCont

theorem wpLexIntroOps_load_pod16_hi {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {base : BitVec 64} {dq : Dfrac} {xs : List Pod16} {i : Nat} {F : SepProp}
    (hi : i < xs.length) (hBound : 16 * xs.length ≤ 2 ^ 64)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 (16 * i) + 8#64)
    (hCont : (ptsTo base dq (pod16ListBytes xs) ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        rest (.int .w64 (xs[i]'hi).2 :: env) k) :
    (ptsTo base dq (pod16ListBytes xs) ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.load .w64 addrVar :: rest) env k :=
  wpOps_load_pod16_hi (A := arm64V4Arch) rfl hi hBound hAddr hCont

theorem wpLexIntroOps_load_pod16_v128 {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {base : BitVec 64} {dq : Dfrac} {xs : List Pod16} {i : Nat} {F : SepProp}
    (hi : i < xs.length) (hBound : 16 * xs.length ≤ 2 ^ 64)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 (16 * i))
    (hCont : (ptsTo base dq (pod16ListBytes xs) ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        rest (.v128 (pod16ToU128 (xs[i]'hi)) :: env) k) :
    (ptsTo base dq (pod16ListBytes xs) ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.load .w128 addrVar :: rest) env k :=
  wpOps_load_pod16_v128 (A := arm64V4Arch) rfl hi hBound hAddr hCont

theorem wpLexIntroOps_store_pod16_v128 {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {base : BitVec 64} {xs : List Pod16} {i : Nat} {v : Pod16} {F : SepProp}
    (hi : i < xs.length) (hBound : 16 * xs.length ≤ 2 ^ 64)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 (16 * i))
    (hVal : envGet env valVar = .v128 (pod16ToU128 v))
    (hCont : (ptsTo base .full (pod16ListBytes (xs.set i v)) ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        rest env k) :
    (ptsTo base .full (pod16ListBytes xs) ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.store .w128 addrVar valVar :: rest) env k :=
  wpOps_store_pod16_v128 (A := arm64V4Arch) rfl hi hBound hAddr hVal hCont

theorem wpLexIntroOps_store_pod16_lo {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {base : BitVec 64} {xs : List Pod16} {i : Nat} {lo' : BitVec 64} {F : SepProp}
    (hi : i < xs.length) (hBound : 16 * xs.length ≤ 2 ^ 64)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 (16 * i))
    (hVal : envGet env valVar = .int .w64 lo')
    (hCont : (ptsTo base .full (pod16ListBytes (xs.set i (lo', (xs[i]'hi).2))) ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        rest env k) :
    (ptsTo base .full (pod16ListBytes xs) ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.store .w64 addrVar valVar :: rest) env k :=
  wpOps_store_pod16_lo (A := arm64V4Arch) rfl hi hBound hAddr hVal hCont

theorem wpLexIntroOps_store_pod16_hi {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {base : BitVec 64} {xs : List Pod16} {i : Nat} {hi' : BitVec 64} {F : SepProp}
    (hi : i < xs.length) (hBound : 16 * xs.length ≤ 2 ^ 64)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 (16 * i) + 8#64)
    (hVal : envGet env valVar = .int .w64 hi')
    (hCont : (ptsTo base .full (pod16ListBytes (xs.set i ((xs[i]'hi).1, hi'))) ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        rest env k) :
    (ptsTo base .full (pod16ListBytes xs) ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.store .w64 addrVar valVar :: rest) env k :=
  wpOps_store_pod16_hi (A := arm64V4Arch) rfl hi hBound hAddr hVal hCont

theorem wpLexIntroOps_load_u64 {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {ptrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {a : BitVec 64} {dq : Dfrac} {v : BitVec 64} {F : SepProp}
    (hAddr : (envGet env ptrVar).as64 = a)
    (hCont : (ptsToU64 a dq v ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        rest (.int .w64 v :: env) k) :
    (ptsToU64 a dq v ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.load .w64 ptrVar :: rest) env k := by
  rw [ptsToU64] at hCont ⊢
  refine wpOps_load_ptsTo_erased (A := arm64V4Arch) (w := .w64) hAddr (by simp) ?_
  rw [val_decodeLE_leBytes64]
  exact hCont

theorem wpLexIntroOps_load_elem_lo {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {ptrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {a : BitVec 64} {dq : Dfrac} {x : Pod16} {F : SepProp}
    (hAddr : (envGet env ptrVar).as64 = a)
    (hCont : (ptsTo a dq (pod16Bytes x) ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        rest (.int .w64 x.1 :: env) k) :
    (ptsTo a dq (pod16Bytes x) ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.load .w64 ptrVar :: rest) env k := by
  rw [ptsToPod16_eq_pair64] at hCont ⊢
  refine Entails.trans (by sep_perm) ?_
  refine wpLexIntroOps_load_u64 hAddr ?_
  exact Entails.trans (by sep_perm) hCont

theorem wpLexIntroOps_load_elem_hi {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {ptrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {a : BitVec 64} {dq : Dfrac} {x : Pod16} {F : SepProp}
    (hAddr : (envGet env ptrVar).as64 = a + 8#64)
    (hCont : (ptsTo a dq (pod16Bytes x) ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        rest (.int .w64 x.2 :: env) k) :
    (ptsTo a dq (pod16Bytes x) ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.load .w64 ptrVar :: rest) env k := by
  rw [ptsToPod16_eq_pair64] at hCont ⊢
  refine Entails.trans (Q := ptsToU64 (a + 8#64) dq x.2 ∗ (ptsToU64 a dq x.1 ∗ F))
    (by sep_perm) ?_
  refine wpLexIntroOps_load_u64 hAddr ?_
  exact Entails.trans (by sep_perm) hCont

theorem wpLexIntroOps_load_reader_byte {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {reader : SliceBytesReader} {s : Pod16} {i : Nat} {F : SepProp}
    (hv : reader.valid s) (hi : i < s.2.toNat)
    (hAddr : (envGet env addrVar).as64 = s.1 + BitVec.ofNat 64 i)
    (hCont : (reader.mem ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o) rest
        (.int .w8 ((reader.bytesOf s)[i]'(by rw [reader.len_eq s hv]; exact hi)) :: env) k) :
    (reader.mem ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.load .w8 addrVar :: rest) env k :=
  wpOps_load_reader_byte (A := arm64V4Arch) rfl hv hi hAddr hCont

theorem wpLexIntroOps_store_temp16 {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {ptrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {v : Pod16} {F : SepProp}
    (hAddr : (envGet env ptrVar).as64 = ab 0)
    (hVal : envGet env valVar = .v128 (pod16ToU128 v))
    (hCont : (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0) .full (pod16Bytes v) ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        rest env k) :
    (LexTemp16 ab ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.store .w128 ptrVar valVar :: rest) env k := by
  unfold LexTemp16
  refine Entails.trans (by sep_perm :
    ((⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗
      (ptsToUninit (ab 0) 16 ∨ₛ (∃ₛ w : Pod16, ptsTo (ab 0) .full (pod16Bytes w)))) ∗ F) ⊢
    ⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗
      ((ptsToUninit (ab 0) 16 ∨ₛ (∃ₛ w : Pod16, ptsTo (ab 0) .full (pod16Bytes w))) ∗ F)) ?_
  refine pure_sepConj_elim_left fun hB => ?_
  rw [sepOr_sepConj_left]
  refine sepOr_elim ?_ ?_
  · refine wpOps_store_uninit_exact_pulled_erased (A := arm64V4Arch) (w := .w128)
      (a := ab 0) (v := .v128 (pod16ToU128 v)) (F := F) rfl hAddr hVal ?_
    rw [show Val.encodeLE .w128 (.v128 (pod16ToU128 v)) = pod16Bytes v by
      simp [Val.encodeLE, leBytes128_pod16ToU128]]
    exact Entails.trans (pure_sepConj_intro_left hB (Entails.refl _)) hCont
  · refine sepExists_sepConj_elim_left fun v0 => ?_
    refine wpOps_store_full_erased (A := arm64V4Arch) (w := .w128) hAddr (by simp [pod16Bytes_length]) ?_
    rw [hVal, show Val.encodeLE .w128 (.v128 (pod16ToU128 v)) = pod16Bytes v by
      simp [Val.encodeLE, leBytes128_pod16ToU128]]
    exact Entails.trans (pure_sepConj_intro_left hB (Entails.refl _)) hCont

theorem wpLexIntroOps_load_temp16_release {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {ptrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {v : Pod16} {F : SepProp}
    (hAddr : (envGet env ptrVar).as64 = ab 0)
    (hCont : (LexTemp16 ab ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        rest (.v128 (pod16ToU128 v) :: env) k) :
    (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0) .full (pod16Bytes v) ∗ F) ⊢
      wpOps arm64V4Arch .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.load .w128 ptrVar :: rest) env k := by
  refine pure_sepConj_elim_left fun hB => ?_
  rw [← leBytes128_pod16ToU128 v]
  refine wpOps_load_ptsTo_erased (A := arm64V4Arch) (w := .w128) hAddr (by simp) ?_
  rw [val_decodeLE_leBytes128, leBytes128_pod16ToU128]
  refine Entails.trans ?_ hCont
  unfold LexTemp16
  refine Entails.trans (pure_sepConj_intro_left hB (Entails.refl _)) ?_
  refine Entails.trans (by sep_perm :
    (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0) .full (pod16Bytes v) ∗ F) ⊢
    (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0) .full (pod16Bytes v)) ∗ F) ?_
  refine sepConj_mono_left F (sepConj_mono_right _ ?_)
  exact Entails.trans (sepExists_intro (fun w : Pod16 => ptsTo (ab 0) .full (pod16Bytes w)) v)
    (sepOr_intro_right _ _)

/-- Return block `B74`: immediately discharges `wpLexIntroBlk ... 74 []` from `post []`. -/
theorem wpLexIntro_B74_ret {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp} {P : SepProp}
    (h : P ⊢ post []) :
    P ⊢ wpLexIntroBlk ext onExit ab post tailPost 74 [] := by
  prog_enter; prog_term; exact h

/-- Return block `B74` reclaiming `LexTemp16 ab` into `|==> (allocaRes ... ab ∗ Q)`. -/
theorem wpLexIntro_B74_reclaim {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp} {P Q : SepProp}
    (hQ : P ⊢ Q)
    (hEq : post [] = |==> (allocaRes introsortLexFnL2'.allocas ab ∗ Q)) :
    (LexTemp16 ab ∗ P) ⊢ wpLexIntroBlk ext onExit ab post tailPost 74 [] := by
  refine wpLexIntro_B74_ret ?_
  rw [hEq]
  exact Entails.trans (sepConj_mono (allocaRes_of_lexTemp16 ab) hQ) (bupd_frame_r _ _)

/-! ## 5. Shared Pure `BitVec`, `bytesLt`, & `List` Helpers -/

theorem bv64_and1_eq_of_getLsbD {r0 : BitVec 64} {b : Bool} (hr : r0.getLsbD 0 = b) :
    (r0 &&& 1#64) = if b then 1#64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  cases k with
  | zero => cases b <;> simp only [BitVec.getLsbD_and, hr] <;> decide
  | succ m =>
    have hm : (1#64).getLsbD (m + 1) = false := by
      simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]
    cases b <;> simp [hm]

theorem bv64_and1_eq_zero_iff {r0 : BitVec 64} {b : Bool} (hr : r0.getLsbD 0 = b) :
    ((r0 &&& 1#64) == 0#64) = !b := by
  rw [bv64_and1_eq_of_getLsbD hr]; cases b <;> decide

theorem bv64_and1_ne_zero_iff {r0 : BitVec 64} {b : Bool} (hr : r0.getLsbD 0 = b) :
    ((r0 &&& 1#64) != 0#64) = b := by
  rw [bv64_and1_eq_of_getLsbD hr]; cases b <;> decide

theorem bv64_zext_trunc32_getLsbD0 (v : BitVec 64) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 v)).getLsbD 0 = v.getLsbD 0 := by
  simp [BitVec.zeroExtend, BitVec.truncate]

theorem bv64_zext_trunc32_and1_getLsbD0 (v : BitVec 64) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 v &&& 1#32)).getLsbD 0 = v.getLsbD 0 := by
  simp [BitVec.zeroExtend, BitVec.truncate]

theorem bv64_zext_or0_trunc32_getLsbD0 (v : BitVec 64) :
    (BitVec.zeroExtend 64 (0#32 ||| BitVec.truncate 32 v)).getLsbD 0 = v.getLsbD 0 := by
  simp [BitVec.zeroExtend, BitVec.truncate]

theorem bv64_len_uge2 {n : Nat} (hn : n < 2 ^ 48) :
    (2#64 : BitVec 64).ule (BitVec.ofNat 64 n) = decide (2 ≤ n) := by
  simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]

theorem bv64_len_sgt2 {n : Nat} (hn : n < 2 ^ 48) :
    (2#64 : BitVec 64).slt (BitVec.ofNat 64 n) = decide (3 ≤ n) := by
  have h1 : (BitVec.ofNat 64 n).toInt = (n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
    rw [ite_eq_left (by omega)]
  simp only [BitVec.slt, show (2#64 : BitVec 64).toInt = 2 by decide, h1]
  by_cases h : 3 ≤ n <;> simp [h] <;> omega

theorem bv64_len_sle23 {n : Nat} (hn : n < 2 ^ 48) :
    (BitVec.ofNat 64 n).sle 23#64 = decide (n ≤ 23) := by
  have h1 : (BitVec.ofNat 64 n).toInt = (n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
    rw [ite_eq_left (by omega)]
  simp only [BitVec.sle, show (23#64 : BitVec 64).toInt = 23 by decide, h1]
  by_cases h : n ≤ 23 <;> simp [h] <;> omega

theorem bv64_len_ult129 {n : Nat} (hn : n < 2 ^ 48) :
    (BitVec.ofNat 64 n).ult 0x81#64 = decide (n < 129) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]

theorem bv64_len_ugt2 {n : Nat} (hn : n < 2 ^ 48) :
    (2#64 : BitVec 64).ult (BitVec.ofNat 64 n) = decide (2 < n) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]

theorem bv64_len_eq {n k : Nat} (hn : n < 2 ^ 64) (hk : k < 2 ^ 64) :
    (BitVec.ofNat 64 n == BitVec.ofNat 64 k) = decide (n = k) := by
  by_cases h : n = k
  · subst h; simp
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro heq
    have ht := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hk] at ht
    omega

theorem bv64_ofNat_eq_zero {a : Nat} (ha : a < 2 ^ 64) :
    (BitVec.ofNat 64 a == 0#64) = decide (a = 0) :=
  bv64_len_eq ha (by decide)

theorem bv64_eq_zero_iff (x : BitVec 64) :
    (x == 0#64) = decide (x.toNat = 0) := by
  have h := bv64_ofNat_eq_zero x.isLt
  rwa [BitVec.ofNat_toNat] at h

theorem bv64_ofNat_sub {a b : Nat} (hba : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show a - b < 2 ^ 64 by omega)]
  omega

theorem bv64_sub1_init {x : BitVec 64} (hx : x.toNat ≠ 0) :
    x - 1#64 = BitVec.ofNat 64 (x.toNat - 1 - 0) := by
  have h := bv64_ofNat_sub (a := x.toNat) (b := 1) (by omega) x.isLt
  simpa [BitVec.ofNat_toNat] using h

theorem bv64_sub1_ofNat_pred {n i : Nat} (hi : ¬ n - 1 - i = 0) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 (n - 1 - i) - 1#64 = BitVec.ofNat 64 (n - 1 - (i + 1)) := by
  have h1 := bv64_ofNat_sub (a := n - 1 - i) (b := 1) (by omega) (by omega)
  simpa [show n - 1 - i - 1 = n - 1 - (i + 1) by omega] using h1

theorem bv64_lshr1_ofNat (n : Nat) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> 1 = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (show n / 2 < 2 ^ 64 by omega), Nat.shiftRight_eq_div_pow]

theorem bv8_zext32_ult (a b : BitVec 8) :
    (a.zeroExtend 32).ult (b.zeroExtend 32) = decide (a < b) := by
  simp only [BitVec.ult, BitVec.lt_def, BitVec.zeroExtend, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (show a.toNat < 2 ^ 32 by have := a.isLt; omega),
    Nat.mod_eq_of_lt (show b.toNat < 2 ^ 32 by have := b.isLt; omega)]

theorem bv8_zext64_trunc32 (a : BitVec 8) :
    (a.zeroExtend 64).truncate 32 = a.zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (show a.toNat < 2 ^ 64 by have := a.isLt; omega),
    Nat.mod_eq_of_lt (show a.toNat < 2 ^ 32 by have := a.isLt; omega)]

theorem bv64_add_16_mul_eq_iff (first : BitVec 64) {i m : Nat}
    (hi : 16 * i < 2 ^ 64) (hm : 16 * m < 2 ^ 64) :
    (first + BitVec.ofNat 64 (16 * i) == first + BitVec.ofNat 64 (16 * m)) = decide (i = m) := by
  by_cases h : i = m
  · subst h; simp
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro heq
    have hsub : BitVec.ofNat 64 (16 * i) = BitVec.ofNat 64 (16 * m) := by bv_omega
    have ht := congrArg BitVec.toNat hsub
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hm] at ht
    omega

theorem bv64_16_mul_add_neg16 (base : BitVec 64) {i : Nat} (hi : 1 ≤ i) :
    base + BitVec.ofNat 64 (16 * i) + 0xfffffffffffffff0#64 = base + BitVec.ofNat 64 (16 * (i - 1)) := by
  rw [show 16 * i = 16 * (i - 1) + 16 by omega]; bv_omega

theorem bv64_16_mul_add_24 (base : BitVec 64) (i : Nat) :
    base + BitVec.ofNat 64 (16 * i) + 24#64 = base + BitVec.ofNat 64 (16 * (i + 1)) + 8#64 := by
  rw [show 16 * (i + 1) = 16 * i + 16 by omega]; bv_omega

theorem bv64_last_sub_drop_16 (base : BitVec 64) {n k : Nat} (hk : k ≤ n) :
    base + BitVec.ofNat 64 (16 * n) =
      (base + BitVec.ofNat 64 (16 * k)) + BitVec.ofNat 64 (16 * (n - k)) := by
  rw [show 16 * n = 16 * k + 16 * (n - k) by omega, BitVec.ofNat_add, BitVec.add_assoc]

theorem bytesLt_of_zero_left (r : SliceBytesReader) {a b : Pod16}
    (ha : r.valid a) (hb : r.valid b) (ha0 : a.2.toNat = 0) :
    r.lexLt a b = decide (b.2.toNat ≠ 0) := by
  unfold SliceBytesReader.lexLt
  have hlenA : (r.bytesOf a).length = 0 := by rw [r.len_eq a ha, ha0]
  have hlenB : (r.bytesOf b).length = b.2.toNat := r.len_eq b hb
  have hA : r.bytesOf a = [] := List.eq_nil_of_length_eq_zero hlenA
  rw [hA]
  cases hB : r.bytesOf b with
  | nil =>
    have : b.2.toNat = 0 := by rw [← hlenB, hB]; rfl
    simp [bytesLt, this]
  | cons _ _ =>
    have : b.2.toNat ≠ 0 := by rw [← hlenB, hB]; simp
    simp [bytesLt, this]

theorem bytesLt_of_zero_right (r : SliceBytesReader) {a b : Pod16}
    (hb : r.valid b) (hb0 : b.2.toNat = 0) :
    r.lexLt a b = false := by
  unfold SliceBytesReader.lexLt
  have hB : r.bytesOf b = [] := List.eq_nil_of_length_eq_zero (by rw [r.len_eq b hb, hb0])
  rw [hB]
  cases r.bytesOf a <;> rfl

theorem bytesLt_drop_true_of_lt {A B : List (BitVec 8)} {i : Nat}
    (hiA : i < A.length) (hiB : i < B.length) (hlt : A[i] < B[i]) :
    bytesLt (A.drop i) (B.drop i) = true := by
  rw [bytesLt_drop_succ A B i hiA hiB]; simp [hlt]

theorem bytesLt_drop_false_of_gt {A B : List (BitVec 8)} {i : Nat}
    (hiA : i < A.length) (hiB : i < B.length) (hge : ¬ A[i] < B[i]) (hgt : B[i] < A[i]) :
    bytesLt (A.drop i) (B.drop i) = false := by
  rw [bytesLt_drop_succ A B i hiA hiB]; simp [hge, hgt]

theorem bytesLt_drop_step_eq {A B : List (BitVec 8)} {i : Nat}
    (hiA : i < A.length) (hiB : i < B.length) (hge : ¬ A[i] < B[i]) (hle : ¬ B[i] < A[i]) :
    bytesLt (A.drop i) (B.drop i) = bytesLt (A.drop (i + 1)) (B.drop (i + 1)) := by
  rw [bytesLt_drop_succ A B i hiA hiB]; simp [hge, hle]

theorem list_set_pod16_pair (xs : List Pod16) {i : Nat} (hi : i < xs.length) (p : Pod16) :
    (xs.set i (p.1, (xs[i]'hi).2)).set i (((xs.set i (p.1, (xs[i]'hi).2))[i]'(by simp [hi])).1, p.2) =
      xs.set i p := by
  rw [List.getElem_set_self, List.set_set]

theorem ptsTo_pod16List_three (first : BitVec 64) (a0 a1 a2 : Pod16) :
    ptsTo first .full (pod16ListBytes [a0, a1, a2]) =
      ptsTo first .full (pod16Bytes a0) ∗
      ptsTo (first + 16#64) .full (pod16Bytes a1) ∗
      ptsTo (first + 32#64) .full (pod16Bytes a2) := by
  have h1 := pod16Array_split_at first .full [a0, a1, a2] 1 (by simp) (by simp)
  have h2 := pod16Array_split_at (first + 16#64) .full [a1, a2] 1 (by simp) (by simp)
  have hs : ∀ x : Pod16, pod16ListBytes [x] = pod16Bytes x := fun x => by
    simp [pod16ListBytes]
  simp only [List.take, List.drop, hs] at h1 h2
  have ha1 : first + BitVec.ofNat 64 (16 * 1) = first + 16#64 := rfl
  have ha2 : first + 16#64 + BitVec.ofNat 64 (16 * 1) = first + 32#64 := by bv_omega
  rw [ha1] at h1; rw [ha2] at h2
  rw [h1, h2]

theorem ptsTo_pod16List_four (first : BitVec 64) (a0 a1 a2 a3 : Pod16) :
    ptsTo first .full (pod16ListBytes [a0, a1, a2, a3]) =
      ptsTo first .full (pod16Bytes a0) ∗
      ptsTo (first + 16#64) .full (pod16Bytes a1) ∗
      ptsTo (first + 32#64) .full (pod16Bytes a2) ∗
      ptsTo (first + 48#64) .full (pod16Bytes a3) := by
  have h1 := pod16Array_split_at first .full [a0, a1, a2, a3] 1 (by simp) (by simp)
  have hs : pod16ListBytes [a0] = pod16Bytes a0 := by simp [pod16ListBytes]
  simp only [List.take, List.drop, hs] at h1
  have ha1 : first + BitVec.ofNat 64 (16 * 1) = first + 16#64 := rfl
  rw [ha1] at h1
  rw [h1, ptsTo_pod16List_three]
  have ha2 : first + 16#64 + 16#64 = first + 32#64 := by bv_omega
  have ha3 : first + 16#64 + 32#64 = first + 48#64 := by bv_omega
  rw [ha2, ha3]

theorem ptsTo_pod16List_five (first : BitVec 64) (a0 a1 a2 a3 a4 : Pod16) :
    ptsTo first .full (pod16ListBytes [a0, a1, a2, a3, a4]) =
      ptsTo first .full (pod16Bytes a0) ∗
      ptsTo (first + 16#64) .full (pod16Bytes a1) ∗
      ptsTo (first + 32#64) .full (pod16Bytes a2) ∗
      ptsTo (first + 48#64) .full (pod16Bytes a3) ∗
      ptsTo (first + 64#64) .full (pod16Bytes a4) := by
  have h1 := pod16Array_split_at first .full [a0, a1, a2, a3, a4] 1 (by simp) (by simp)
  have hs : pod16ListBytes [a0] = pod16Bytes a0 := by simp [pod16ListBytes]
  simp only [List.take, List.drop, hs] at h1
  have ha1 : first + BitVec.ofNat 64 (16 * 1) = first + 16#64 := rfl
  rw [ha1] at h1
  rw [h1, ptsTo_pod16List_four]
  have ha2 : first + 16#64 + 16#64 = first + 32#64 := by bv_omega
  have ha3 : first + 16#64 + 32#64 = first + 48#64 := by bv_omega
  have ha4 : first + 16#64 + 48#64 = first + 64#64 := by bv_omega
  rw [ha2, ha3, ha4]

end

end VerifiedLibraries.Libcxx.Sort.Pod16LexIntrosort
