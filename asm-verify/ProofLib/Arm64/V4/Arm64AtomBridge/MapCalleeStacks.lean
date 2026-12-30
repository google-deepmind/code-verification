/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2.Unwind
public import ProofLib.Arm64.V4.Arm64Abi
public import ProofLib.Arm64.V4.Arm64AtomTypes
public import ProofLib.Arm64.V4.Arm64Rules
public import ProofLib.Arm64.V4.Arm64RulesMemExt
public import ProofLib.Arm64.V4.Arm64StackProbe
public import ProofLib.Arm64.Core.Lo12Reloc
public import ProofLib.Arm64.Core.ObjUnit
public import ProofLib.Arm64.V4.Arm64AtomBridge.Checkers
public import ProofLib.Arm64.V4.Arm64AtomBridge.Defs

import ProofLib.Arm64.BV.Decode
import ProofLib.Core.V4.L1.Prologue
import ProofLib.Core.V4.WP.Algebra
import ProofLib.Arm64.Effects.Hoare
import ProofLib.Core.IPM.Dsl
import ProofLib.Arm64.Logic.World
import ProofLib.Arm64.Sep.Tactics

/-!
# `Arm64AtomBridge.MapCalleeStacks`

Internal block-instruction callee-stack re-parameterization lemma (`checkArm64AtomBlockInsnsSlow_mapCalleeStacks`).
-/

set_option autoImplicit false

namespace ProofLib.Arm64.V4

open _root_.Arm64
open ProofLib.V4
open ProofLib.V4.L1
open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open AtomSep.Effects
open AtomSep.IPM

private theorem callConvToCallSig?_isSome_irrel (cc : CallConv Arm64Loc) (n1 n2 : Nat) (fl : AbiFlavor) :
    (callConvToCallSig? cc n1 fl).isSome = (callConvToCallSig? cc n2 fl).isSome := by
  unfold callConvToCallSig?
  cases cc.argLocs.mapM arm64LocToRegLoc? <;> cases cc.retLocs.mapM arm64LocToRegLoc? <;>
    simp [callConvToCallSigAux]

private theorem find?_map_calleeStack (callees : List Arm64AtomCalleeDesc)
    (f : Arm64AtomCalleeDesc → Nat)
    (sym : SymId) (ccId : CallConvId) (tgt : TargetRef) (addend : Int) :
    (callees.map fun d => { d with stackNeed := f d }).find?
      (fun c => (c.sym == sym) && (c.ccId == ccId) && (c.target == tgt) && (c.addend == addend)) =
    (callees.find?
      (fun c => (c.sym == sym) && (c.ccId == ccId) && (c.target == tgt) && (c.addend == addend))).map
      (fun d => { d with stackNeed := f d }) := by
  induction callees with
  | nil => rfl
  | cons d ds ih =>
      simp only [List.map_cons, List.find?_cons]
      cases ((d.sym == sym) && (d.ccId == ccId) && (d.target == tgt) && (d.addend == addend)) with
      | true => rfl
      | false => exact ih

private theorem checkArm64AtomCall26D64_mapCalleeStacks_some (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc) (hints : Arm64AtomHints)
    (maxCallee' : Nat) (f : Arm64AtomCalleeDesc → Nat)
    (hCallLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.maxCalleeStack → f d ≤ maxCallee')
    {off : Nat} {st st' : Arm64StepState} {op : Op}
    (h : checkArm64AtomCall26D64 atom ccTable cc hints off st op = some st') :
    checkArm64AtomCall26D64 atom ccTable cc
      { hints with maxCalleeStack := maxCallee', callees := hints.callees.map fun d => { d with stackNeed := f d } }
      off st op = some st' := by
  cases op with
  | call sym ccId argVars =>
      simp only [checkArm64AtomCall26D64] at h ⊢
      cases hRel : relocSiteAt atom.relocs off with
      | none => simp only [hRel] at h; simp at h
      | some r =>
          simp only [hRel] at h ⊢
          rw [find?_map_calleeStack]
          cases hFind : hints.callees.find? (fun c =>
              (c.sym == sym) && (c.ccId == ccId) && (c.target == r.target) && (c.addend == r.addend)) with
          | none => simp only [hFind] at h; simp at h
          | some desc =>
              simp only [hFind, Option.map_some] at h ⊢
              cases hCc : ccTable.lookup ccId with
              | none => simp only [hCc] at h; simp at h
              | some calleeCc =>
                  simp only [hCc] at h ⊢
                  have hMem : desc ∈ hints.callees := List.mem_of_find?_eq_some hFind
                  have hSigEq := callConvToCallSig?_isSome_irrel calleeCc desc.stackNeed (f desc) desc.flavor
                  cases hGo : hints.goFpRedZone with
                  | true =>
                      simp only [hGo, ↓reduceIte] at h ⊢
                      split at h
                      · rename_i hCond
                        simp only [Bool.and_eq_true] at hCond
                        rcases hCond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
                        have hFLe : decide (f desc ≤ maxCallee') = true :=
                          decide_eq_true (hCallLe desc hMem (of_decide_eq_true h7))
                        have hCond' :
                            ((r.kind == .call26) && decide (r.offset = off) &&
                              ((word32OfBytesLE atom.bytes off &&& 0xfc000000#32) == 0x94000000#32) &&
                              !calleeCc.callerReturnSlot && decide (calleeCc.stackAlign = 16) &&
                              decide (st.spOffset = -(hints.frameSize : Int)) &&
                              decide (f desc ≤ maxCallee') &&
                              ((desc.flavor == .goInternal) &&
                                !(calleeCc.argLocs.any fun l => arm64LocEq l Arm64Loc.x16 || arm64LocEq l Arm64Loc.x30)) &&
                              (desc.flavor != .goInternal || desc.preserveDRegs.isEmpty) &&
                              checkLocsVars st.locMap calleeCc.argLocs argVars &&
                              @retAddrDisjoint Arm64Loc arm64LocDecEq (some Arm64Loc.x30) cc
                                st.retState [Arm64Loc.x30] &&
                              arm64SavedOkAcrossFnSpecCallD64For desc.flavor st.savedMap) = true := by
                          simp only [Bool.and_eq_true, hFLe, h1, h2, h3, h4, h5, h6, h8, h9, h10, h11, h12, and_self]
                        simpa only [hCond', ↓reduceIte] using h
                      · cases h
                  | false =>
                      simp only [hGo, Bool.false_eq_true, ↓reduceIte] at h ⊢
                      split at h
                      · rename_i hCond
                        simp only [Bool.and_eq_true] at hCond
                        rcases hCond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
                        have hFLe : decide (f desc ≤ maxCallee') = true :=
                          decide_eq_true (hCallLe desc hMem (of_decide_eq_true h7))
                        have hCond' :
                            ((r.kind == .call26) && decide (r.offset = off) &&
                              ((word32OfBytesLE atom.bytes off &&& 0xfc000000#32) == 0x94000000#32) &&
                              !calleeCc.callerReturnSlot && decide (calleeCc.stackAlign = 16) &&
                              decide (st.spOffset = -(hints.frameSize : Int)) &&
                              decide (f desc ≤ maxCallee') &&
                              ((callConvToCallSig? calleeCc (f desc) desc.flavor).isSome &&
                                !(calleeCc.argLocs.any fun l => arm64LocEq l Arm64Loc.x30)) &&
                              (desc.flavor != .goInternal || desc.preserveDRegs.isEmpty) &&
                              checkLocsVars st.locMap calleeCc.argLocs argVars &&
                              @retAddrDisjoint Arm64Loc arm64LocDecEq (some Arm64Loc.x30) cc
                                st.retState [Arm64Loc.x30] &&
                              arm64SavedOkAcrossFnSpecCallD64For desc.flavor st.savedMap) = true := by
                          simp only [Bool.and_eq_true, hFLe, ← hSigEq, h1, h2, h3, h4, h5, h6, h8, h9, h10, h11, h12, and_self]
                        simpa only [hCond', ↓reduceIte] using h
                      · cases h
  | _ => simp [checkArm64AtomCall26D64] at h

private theorem checkArm64AtomCall26Ops_mapCalleeStacks_some (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc) (hints : Arm64AtomHints)
    (maxCallee' : Nat) (f : Arm64AtomCalleeDesc → Nat)
    (hCallLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.maxCalleeStack → f d ≤ maxCallee')
    {off : Nat} {st st' : Arm64StepState} {remOps opsAfter : List Op}
    (h : checkArm64AtomCall26Ops atom ccTable cc hints off st remOps = some (st', opsAfter)) :
    checkArm64AtomCall26Ops atom ccTable cc
      { hints with maxCalleeStack := maxCallee', callees := hints.callees.map fun d => { d with stackNeed := f d } }
      off st remOps = some (st', opsAfter) := by
  cases remOps with
  | nil => simp [checkArm64AtomCall26Ops] at h
  | cons op opsRest =>
      cases op with
      | call sym ccId argVars =>
          simp only [checkArm64AtomCall26Ops] at h ⊢
          cases hCall : checkArm64AtomCall26D64 atom ccTable cc hints off st (.call sym ccId argVars) with
          | none => simp only [hCall] at h; simp at h
          | some stMid =>
              have hCall' := checkArm64AtomCall26D64_mapCalleeStacks_some atom ccTable cc hints
                maxCallee' f hCallLe hCall
              simp only [hCall] at h
              simp only [hCall']
              cases hRel : relocSiteAt atom.relocs off with
              | none => simp only [hRel] at h; simp at h
              | some r =>
                  simp only [hRel] at h ⊢
                  rw [find?_map_calleeStack]
                  cases hFind : hints.callees.find? (fun c =>
                      (c.sym == sym) && (c.ccId == ccId) && (c.target == r.target) && (c.addend == r.addend)) with
                  | none => simp only [hFind] at h; simp at h
                  | some desc =>
                      simpa only [hFind, Option.map_some] using h
      | _ => simp [checkArm64AtomCall26Ops] at h

private theorem checkArm64AtomSelfCall_mapCalleeStacks_some (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc) (hints : Arm64AtomHints)
    (maxCallee' : Nat) (f : Arm64AtomCalleeDesc → Nat)
    (hCallLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.maxCalleeStack → f d ≤ maxCallee')
    {off : Nat} {disp : BitVec 64} {st st' : Arm64StepState} {op : Op}
    (h : checkArm64AtomSelfCall atom ccTable cc hints off disp st op = some st') :
    checkArm64AtomSelfCall atom ccTable cc
      { hints with maxCalleeStack := maxCallee', callees := hints.callees.map fun d => { d with stackNeed := f d } }
      off disp st op = some st' := by
  cases op with
  | call sym ccId argVars =>
      simp only [checkArm64AtomSelfCall] at h ⊢
      split at h
      · cases h
      · rename_i hZeroNot
        rw [ite_eq_right hZeroNot]
        rw [find?_map_calleeStack]
        cases hFind : hints.callees.find? (fun c =>
            (c.sym == sym) && (c.ccId == ccId) &&
            (c.target == .atom atom.id 0) && (c.addend == 0)) with
        | none => simp only [hFind] at h; simp at h
        | some desc =>
            simp only [hFind, Option.map_some] at h ⊢
            cases hCc : ccTable.lookup ccId with
            | none => simp only [hCc] at h; simp at h
            | some calleeCc =>
                simp only [hCc] at h ⊢
                have hMem : desc ∈ hints.callees := List.mem_of_find?_eq_some hFind
                have hSigEq := callConvToCallSig?_isSome_irrel calleeCc desc.stackNeed (f desc) desc.flavor
                cases hGo : hints.goFpRedZone with
                | true =>
                    simp only [hGo, ↓reduceIte] at h ⊢
                    split at h
                    · rename_i hCond
                      simp only [Bool.and_eq_true] at hCond
                      rcases hCond with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
                      have hFLe : decide (f desc ≤ maxCallee') = true :=
                        decide_eq_true (hCallLe desc hMem (of_decide_eq_true h4))
                      have hCond' :
                          (!calleeCc.callerReturnSlot && decide (calleeCc.stackAlign = 16) &&
                            decide (st.spOffset = -(hints.frameSize : Int)) &&
                            decide (f desc ≤ maxCallee') &&
                            ((desc.flavor == .goInternal) &&
                              !(calleeCc.argLocs.any fun l => arm64LocEq l Arm64Loc.x16 || arm64LocEq l Arm64Loc.x30)) &&
                            checkLocsVars st.locMap calleeCc.argLocs argVars &&
                            @retAddrDisjoint Arm64Loc arm64LocDecEq (some Arm64Loc.x30) cc
                              st.retState [Arm64Loc.x30] &&
                            arm64SavedOkAcrossFnSpecCallD64For desc.flavor st.savedMap) = true := by
                        simp only [Bool.and_eq_true, hFLe, h1, h2, h3, h5, h6, h7, h8, and_self]
                      simpa only [hCond', ↓reduceIte] using h
                    · cases h
                | false =>
                    simp only [hGo, Bool.false_eq_true, ↓reduceIte] at h ⊢
                    split at h
                    · rename_i hCond
                      simp only [Bool.and_eq_true] at hCond
                      rcases hCond with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
                      have hFLe : decide (f desc ≤ maxCallee') = true :=
                        decide_eq_true (hCallLe desc hMem (of_decide_eq_true h4))
                      have hCond' :
                          (!calleeCc.callerReturnSlot && decide (calleeCc.stackAlign = 16) &&
                            decide (st.spOffset = -(hints.frameSize : Int)) &&
                            decide (f desc ≤ maxCallee') &&
                            ((callConvToCallSig? calleeCc (f desc) desc.flavor).isSome &&
                              !(calleeCc.argLocs.any fun l => arm64LocEq l Arm64Loc.x30)) &&
                            checkLocsVars st.locMap calleeCc.argLocs argVars &&
                            @retAddrDisjoint Arm64Loc arm64LocDecEq (some Arm64Loc.x30) cc
                              st.retState [Arm64Loc.x30] &&
                            arm64SavedOkAcrossFnSpecCallD64For desc.flavor st.savedMap) = true := by
                        simp only [Bool.and_eq_true, hFLe, ← hSigEq, h1, h2, h3, h5, h6, h7, h8, and_self]
                      simpa only [hCond', ↓reduceIte] using h
                    · cases h
  | _ => simp [checkArm64AtomSelfCall] at h

private theorem checkArm64AtomTailJump26_mapCalleeStacks (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc) (hints : Arm64AtomHints)
    (initFreeSlots : List Int)
    (maxCallee' : Nat) (f : Arm64AtomCalleeDesc → Nat)
    (hNotGo : hints.goFpRedZone = false)
    (hTailLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      f d ≤ hints.frameSize + maxCallee')
    (hTailTop :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true ∨
      (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        f d ≤ frameChunksTopNonAllocaBytes hints.chunks))
    {off : Nat} {r : RelocSite} (hrMem : r ∈ atom.relocs)
    {st : Arm64StepState} {freeSlots : List Int} {remOps : List Op} {term : Term}
    (h : checkArm64AtomTailJump26 atom ccTable cc hints initFreeSlots off r st freeSlots remOps term = true) :
    checkArm64AtomTailJump26 atom ccTable cc
      { hints with maxCalleeStack := maxCallee', callees := hints.callees.map fun d => { d with stackNeed := f d } }
      initFreeSlots off r st freeSlots remOps term = true := by
  unfold checkArm64AtomTailJump26 at h ⊢
  have hAllocEq : checkArm64AtomTailJump26Alloc atom ccTable cc
      { hints with maxCalleeStack := maxCallee', callees := hints.callees.map fun d => { d with stackNeed := f d } }
      initFreeSlots off r st freeSlots remOps term =
    checkArm64AtomTailJump26Alloc atom ccTable cc hints initFreeSlots off r st freeSlots remOps term := rfl
  rw [hAllocEq]
  cases hAlloc : checkArm64AtomTailJump26Alloc atom ccTable cc hints initFreeSlots off r st freeSlots remOps term with
  | true => simp
  | false =>
      simp only [hAlloc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hEmp : hints.tailAllocCallees.isEmpty with
      | false => simp only [hEmp, Bool.not_false, ↓reduceIte] at h; cases h
      | true =>
          simp only [hEmp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases remOps with
          | cons _ _ => simp at h
          | nil =>
              cases term with
              | tailCall sym ccId argVars =>
                  simp only [] at h ⊢
                  rw [find?_map_calleeStack]
                  cases hFind : hints.callees.find? (fun c =>
                      (c.sym == sym) && (c.ccId == ccId) && (c.target == r.target) && (c.addend == r.addend)) with
                  | none => simp only [hFind] at h; simp at h
                  | some desc =>
                      simp only [hFind, Option.map_some] at h ⊢
                      cases hCc : ccTable.lookup ccId with
                      | none => simp only [hCc] at h; simp at h
                      | some calleeCc =>
                          simp only [hCc, hNotGo, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h ⊢
                          have hMem : desc ∈ hints.callees := List.mem_of_find?_eq_some hFind
                          have hFindPred := List.find?_some hFind
                          simp only [Bool.and_eq_true, beq_iff_eq] at hFindPred
                          rcases hFindPred with ⟨⟨⟨_, _⟩, hTgtEq⟩, hAddEq⟩
                          have hSigEq := callConvToCallSig?_isSome_irrel calleeCc desc.stackNeed (f desc) desc.flavor
                          rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨h5a, h5b⟩⟩, h6⟩, h7⟩, h8⟩, h9⟩
                          have hFLe : decide (f desc ≤ hints.frameSize + maxCallee') = true :=
                            decide_eq_true (hTailLe desc hMem (of_decide_eq_true h4))
                          have hTop : (frameChunksNoLocalAllocas hints.chunks ||
                              decide (f desc ≤ frameChunksTopNonAllocaBytes hints.chunks)) = true := by
                            cases hNoLoc : frameChunksNoLocalAllocas hints.chunks with
                            | true => simp
                            | false =>
                                simp only [hNoLoc, Bool.false_or] at h5a ⊢
                                rcases hTailTop with hNo | hNoJmp | hAllTop
                                · simp [hNo] at hNoLoc
                                · have hAll := List.all_eq_true.mp hNoJmp r hrMem
                                  have hKind : r.kind = .jump26 := eq_of_beq h1
                                  simp [hKind] at hAll
                                · have hHasJmp : arm64CalleeHasJump26 atom desc = true :=
                                    List.any_eq_true.mpr ⟨r, hrMem, by simp [eq_of_beq h1, hTgtEq, hAddEq]⟩
                                  exact decide_eq_true (hAllTop desc hMem hHasJmp (of_decide_eq_true h5a))
                          simp only [hFLe, hTop, ← hSigEq, h1, h2, h3, h5b, h6, h7, h8, h9, and_self]
              | _ => simp at h

private theorem checkArm64AtomBlr_mapCalleeStacks (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (maxCallee' : Nat)
    (f : Arm64AtomCalleeDesc → Nat)
    (hIndLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ maxCallee')
    (off : Nat) (insn : Instr) (st : Arm64StepState) (op : Op) (st' : Arm64StepState)
    (h : checkArm64AtomBlr ccTable cc hints off insn st op = some st') :
    checkArm64AtomBlr ccTable cc
      { hints with maxCalleeStack := maxCallee', callees := hints.callees.map fun d => { d with stackNeed := f d } }
      off insn st op = some st' := by
  cases insn <;> cases op <;> try (dsimp only [checkArm64AtomBlr] at h; cases h)
  next rn fnPtrVar ccId argVars =>
  dsimp only [checkArm64AtomBlr] at h ⊢
  cases hGpr : arm64GprLoc? rn with
  | none => simp [hGpr] at h
  | some fnLoc =>
      simp only [hGpr] at h ⊢
      cases hFind : hints.indCalls.find? (fun c => (c.offset == off) && (c.ccId == ccId) && !c.isTail) with
      | some desc => simp only [hFind] at h ⊢; exact h
      | none =>
          simp only [hFind] at h ⊢
          cases hGo : hints.goFpRedZone with
          | true => simp [hGo] at h
          | false =>
          simp only [hGo, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases hFind2 : hints.indCallees.find? (fun c => (c.off == off) && (c.ccId == ccId)) with
          | none => simp only [hFind2] at h ⊢; exact h
          | some desc =>
              simp only [hFind2] at h ⊢
              cases hCc : ccTable.lookup ccId with
              | none => simp [hCc] at h
              | some calleeCc =>
                  simp only [hCc] at h ⊢
                  have hLe' : decide (desc.stackNeed ≤ maxCallee') = true :=
                    decide_eq_true (hIndLe desc (List.mem_of_find?_eq_some hFind2))
                  split at h
                  · rename_i hCond
                    simp only [Bool.and_eq_true] at hCond
                    rcases hCond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, _h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
                    have hCond' : ((arm64Lookup st.locMap fnLoc == some fnPtrVar) &&
                        !calleeCc.callerReturnSlot &&
                        decide (calleeCc.stackAlign = 16) &&
                        decide (st.spOffset = -(hints.frameSize : Int)) &&
                        decide (desc.stackNeed ≤ maxCallee') &&
                        (callConvToCallSig? calleeCc desc.stackNeed desc.flavor).isSome &&
                        !(calleeCc.argLocs.any fun l => arm64LocEq l Arm64Loc.x30) &&
                        checkLocsVars st.locMap calleeCc.argLocs argVars &&
                        @retAddrDisjoint Arm64Loc arm64LocDecEq (some Arm64Loc.x30) cc
                          st.retState [Arm64Loc.x30] &&
                        arm64SavedOkAcrossFnSpecCallD64For desc.flavor st.savedMap) = true := by
                      simp only [Bool.and_eq_true, hLe', h1, h2, h3, h4, h6, h7, h8, h9, h10, and_self]
                    simpa only [hCond', ↓reduceIte] using h
                  · cases h

private theorem checkArm64AtomTailBr_mapCalleeStacks (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (maxCallee' : Nat)
    (f : Arm64AtomCalleeDesc → Nat)
    (hIndLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ maxCallee')
    (off : Nat) (insn : Instr) (st : Arm64StepState) (remOps : List Op) (term : Term)
    (h : checkArm64AtomTailBr ccTable cc hints off insn st remOps term = true) :
    checkArm64AtomTailBr ccTable cc
      { hints with maxCalleeStack := maxCallee', callees := hints.callees.map fun d => { d with stackNeed := f d } }
      off insn st remOps term = true := by
  unfold checkArm64AtomTailBr at h ⊢
  cases hGo : hints.goFpRedZone with
  | true => simp [hGo] at h
  | false =>
  simp only [hGo, Bool.false_eq_true, ↓reduceIte] at h ⊢
  cases insn <;> cases remOps <;> cases term <;> try (simp at h)
  next rn fnPtrVar ccId argVars =>
  cases hGpr : arm64GprLoc? rn with
  | none => simp [hGpr] at h
  | some fnLoc =>
      simp only [hGpr] at h ⊢
      cases hFind : hints.indCalls.find? (fun c => (c.offset == off) && (c.ccId == ccId) && c.isTail) with
      | some desc => simpa only [hFind] using h
      | none =>
          simp only [hFind] at h ⊢
          cases hFind2 : hints.indCallees.find? (fun c => (c.off == off) && (c.ccId == ccId)) with
          | none => simp only [hFind2] at h ⊢; exact h
          | some desc =>
              simp only [hFind2] at h ⊢
              cases hCc : ccTable.lookup ccId with
              | none => simp [hCc] at h
              | some calleeCc =>
                  simp only [hCc, Bool.and_eq_true] at h ⊢
                  have hLe' : decide (desc.stackNeed ≤ hints.frameSize + maxCallee') = true :=
                    decide_eq_true (Nat.le_trans (hIndLe desc (List.mem_of_find?_eq_some hFind2)) (Nat.le_add_left _ _))
                  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, _h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩
                  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hLe'⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩

private theorem checkArm64AtomBlr_none_of_not_blr (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (off : Nat) (insn : Instr)
    (st : Arm64StepState) (op : Op)
    (h : ∀ rn, insn ≠ .blr rn) :
    checkArm64AtomBlr ccTable cc hints off insn st op = none := by
  cases insn with
  | blr rn => exact absurd rfl (h rn)
  | _ => rfl

private theorem checkArm64AtomTailBr_false_of_not_br (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (off : Nat) (insn : Instr)
    (st : Arm64StepState) (remOps : List Op) (term : Term)
    (h : ∀ rn, insn ≠ .br rn) :
    checkArm64AtomTailBr ccTable cc hints off insn st remOps term = false := by
  unfold checkArm64AtomTailBr
  cases hints.goFpRedZone with
  | true => rfl
  | false =>
      cases insn with
      | br rn => exact absurd rfl (h rn)
      | _ => rfl

private theorem findArm64InsnSplitAux_none_of (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st : Arm64StepState)
    (hNone : ∀ ops, checkArm64Insn lm cc pc insn st ops = none) :
    ∀ revPref rest, findArm64InsnSplitAux lm cc pc insn st revPref rest = none
  | revPref, [] => by simp [findArm64InsnSplitAux, hNone]
  | revPref, op :: more => by
      simp [findArm64InsnSplitAux, hNone,
        findArm64InsnSplitAux_none_of lm cc pc insn st hNone (op :: revPref) more]

private theorem findArm64MemExtInsnSplitAux_none_of (cc : CallConv Arm64Loc)
    (localBaseOff? : Option Int) (insn : Instr) (st : Arm64StepState)
    (hNone : ∀ ops, checkArm64MemExtInsn cc localBaseOff? insn st ops = none) :
    ∀ revPref rest, findArm64MemExtInsnSplitAux cc localBaseOff? insn st revPref rest = none
  | revPref, [] => by simp [findArm64MemExtInsnSplitAux, hNone]
  | revPref, op :: more => by
      simp [findArm64MemExtInsnSplitAux, hNone,
        findArm64MemExtInsnSplitAux_none_of cc localBaseOff? insn st hNone (op :: revPref) more]

private theorem checkArm64Insn_none_of_br_bl_blr (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr)
    (hInsn : (∃ rn, insn = .br rn) ∨ (∃ disp, insn = .bl disp) ∨ (∃ rn, insn = .blr rn))
    (st : Arm64StepState) (ops : List Op) :
    checkArm64Insn lm cc pc insn st ops = none := by
  unfold checkArm64Insn
  rcases hInsn with ⟨rn, rfl⟩ | ⟨disp, rfl⟩ | ⟨rn, rfl⟩
  · have hA : checkArm64AluInsn lm cc (.br rn) st ops = none := by
      cases ops with
      | nil => rfl
      | cons _ ps' => cases ps' <;> simp [checkArm64AluInsn, arm64RawClassify, arm64RawClassifyLegacy, arm64RawSimdClassify]
    simp [hA, checkArm64FlagsInsn, checkArm64MemInsn, checkArm64SimdMemInsn]
  · have hA : checkArm64AluInsn lm cc (.bl disp) st ops = none := by
      cases ops with
      | nil => rfl
      | cons _ ps' => cases ps' <;> simp [checkArm64AluInsn, arm64RawClassify, arm64RawClassifyLegacy, arm64RawSimdClassify]
    simp [hA, checkArm64FlagsInsn, checkArm64MemInsn, checkArm64SimdMemInsn]
  · have hA : checkArm64AluInsn lm cc (.blr rn) st ops = none := by
      cases ops with
      | nil => rfl
      | cons _ ps' => cases ps' <;> simp [checkArm64AluInsn, arm64RawClassify, arm64RawClassifyLegacy, arm64RawSimdClassify]
    simp [hA, checkArm64FlagsInsn, checkArm64MemInsn, checkArm64SimdMemInsn]

private theorem checkArm64AtomNoRelocStep_none_of_br_bl_blr (cc : CallConv Arm64Loc)
    (localBaseOff? : Option Int) (insn : Instr)
    (hInsn : (∃ rn, insn = .br rn) ∨ (∃ disp, insn = .bl disp) ∨ (∃ rn, insn = .blr rn))
    (st : Arm64StepState) (freeSlots : List Int) (ops : List Op)
    (reqCpu : _root_.Arm64.CpuProfile := .baseline) :
    checkArm64AtomNoRelocStep cc localBaseOff? insn st freeSlots ops reqCpu = none := by
  have h1 : findArm64InsnSplit .erased cc 0#64 insn st ops = none :=
    findArm64InsnSplitAux_none_of _ _ _ _ _
      (checkArm64Insn_none_of_br_bl_blr .erased cc 0#64 insn hInsn st) [] ops
  have h2 : findArm64MemExtInsnSplit cc localBaseOff? insn st ops = none :=
    findArm64MemExtInsnSplitAux_none_of _ _ _ _ (fun ps => by
      rcases hInsn with ⟨rn, rfl⟩ | ⟨disp, rfl⟩ | ⟨rn, rfl⟩ <;>
        cases localBaseOff? <;> simp [checkArm64MemExtInsn, checkSpAllocaAddrInsn, checkSpAllocaMemInsn]) [] ops
  rcases hInsn with ⟨rn, rfl⟩ | ⟨disp, rfl⟩ | ⟨rn, rfl⟩ <;>
    simp [checkArm64AtomNoRelocStep, checkArm64PrologueStpSpill, checkArm64PrologueStrSpill,
      checkArm64EpilogueLdpReload, checkArm64EpilogueLdrReload,
      checkArm64AtomSvc, checkArm64AtomMovkUndef, checkArm64AtomSpFlagsStep,
      AtomSep.instrSupportedBy, insnPcIrrel, h1, h2]

public section

theorem checkArm64AtomBlockInsnsSlow_mapCalleeStacks (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc) (hints : Arm64AtomHints)
    (maxCallee' : Nat) (f : Arm64AtomCalleeDesc → Nat)
    (hNotGo : hints.goFpRedZone = false)
    (hCallLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.maxCalleeStack → f d ≤ maxCallee')
    (hTailLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      f d ≤ hints.frameSize + maxCallee')
    (hTailTop :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true ∨
      (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        f d ≤ frameChunksTopNonAllocaBytes hints.chunks))
    (hIndLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ maxCallee')
    (mcfg0 : MachCFG Instr) (initFreeSlots : List Int) (term : Term) :
    ∀ (count curOff : Nat) (st : Arm64StepState) (freeSlots : List Int)
      (d64Spills : List (Arm64Loc × Int)) (remOps : List Op),
      checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term count curOff st freeSlots d64Spills remOps = true →
      checkArm64AtomBlockInsnsSlow atom ccTable cc
        { hints with maxCalleeStack := maxCallee', callees := hints.callees.map fun d => { d with stackNeed := f d } }
        mcfg0 initFreeSlots term count curOff st freeSlots d64Spills remOps = true := by
  let hints' : Arm64AtomHints :=
    { hints with maxCalleeStack := maxCallee', callees := hints.callees.map fun d => { d with stackNeed := f d } }
  change ∀ (count curOff : Nat) (st : Arm64StepState) (freeSlots : List Int)
      (d64Spills : List (Arm64Loc × Int)) (remOps : List Op),
      checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term count curOff st freeSlots d64Spills remOps = true →
      checkArm64AtomBlockInsnsSlow atom ccTable cc hints' mcfg0 initFreeSlots term count curOff st freeSlots d64Spills remOps = true
  intro count
  induction count using Nat.strongRecOn with
  | ind count ihAll =>
  cases count with
  | zero => intro curOff st freeSlots d64Spills remOps h; exact h
  | succ n =>
      intro curOff st freeSlots d64Spills remOps h
      unfold checkArm64AtomBlockInsnsSlow at h ⊢
      cases hRel : relocSiteAt atom.relocs curOff with
      | some r =>
          simp only [hRel] at h ⊢
          by_cases hJmp : (r.kind == .jump26) = true
          · simp only [hJmp, ↓reduceIte, Bool.and_eq_true] at h ⊢
            exact ⟨h.1, checkArm64AtomTailJump26_mapCalleeStacks atom ccTable cc hints initFreeSlots
              maxCallee' f hNotGo hTailLe hTailTop (List.mem_of_find?_eq_some hRel) h.2⟩
          · have hJmpF : (r.kind == .jump26) = false := Bool.eq_false_iff.mpr hJmp
            simp only [hJmpF, Bool.false_eq_true, ↓reduceIte] at h ⊢
            by_cases hAdrp : (r.kind == .adrpHi21) = true
            · simp only [hAdrp, ↓reduceIte] at h ⊢
              have hJtEq : checkArm64AtomJumpTable atom cc hints' mcfg0 curOff st term =
                  checkArm64AtomJumpTable atom cc hints mcfg0 curOff st term := rfl
              rw [hJtEq]
              split at h
              · rename_i hJt
                rw [ite_eq_left hJt]; exact h
              · rename_i hNotJt
                rw [ite_eq_right hNotJt]
                cases hSingle : checkArm64AtomSingleAdrp atom cc hints curOff st remOps with
                | some res =>
                    have hSingle' : checkArm64AtomSingleAdrp atom cc hints' curOff st remOps = some res := hSingle
                    simp only [hSingle] at h; simp only [hSingle']
                    exact ihAll n (Nat.lt_succ_self n) (curOff + 4) res.1 freeSlots d64Spills res.2 h
                | none =>
                    have hSingle' : checkArm64AtomSingleAdrp atom cc hints' curOff st remOps = none := hSingle
                    simp only [hSingle] at h; simp only [hSingle']
                    cases n with
                    | zero => simp at h
                    | succ n' =>
                        cases remOps with
                        | nil => simp at h
                        | cons op opsRest =>
                            cases hAdrpAdd : checkArm64AtomAdrpAdd atom cc hints curOff r st op with
                            | none => simp [hAdrpAdd] at h
                            | some st' =>
                                have hAdrpAdd' : checkArm64AtomAdrpAdd atom cc hints' curOff r st op = some st' := hAdrpAdd
                                simp only [hAdrpAdd] at h; simp only [hAdrpAdd']
                                exact ihAll n' (by omega) (curOff + 8) st' freeSlots d64Spills opsRest h
            · have hAdrpF : (r.kind == .adrpHi21) = false := Bool.eq_false_iff.mpr hAdrp
              simp only [hAdrpF, Bool.false_eq_true, ↓reduceIte] at h ⊢
              by_cases hAddLo : (r.kind == .addLo12) = true
              · simp only [hAddLo, ↓reduceIte] at h ⊢
                cases hSingle : checkArm64AtomSingleAddLo12 atom cc hints curOff st remOps with
                | some res =>
                    have hSingle' : checkArm64AtomSingleAddLo12 atom cc hints' curOff st remOps = some res := hSingle
                    simp only [hSingle] at h; simp only [hSingle']
                    exact ihAll n (Nat.lt_succ_self n) (curOff + 4) res.1 freeSlots d64Spills res.2 h
                | none =>
                    have hSingle' : checkArm64AtomSingleAddLo12 atom cc hints' curOff st remOps = none := hSingle
                    simp only [hSingle] at h; simp only [hSingle']
                    cases hStand : checkArm64AtomStandaloneReloc atom cc hints curOff r st remOps with
                    | none => simp [hStand] at h
                    | some res =>
                        have hStand' : checkArm64AtomStandaloneReloc atom cc hints' curOff r st remOps = some res := hStand
                        simp only [hStand] at h; simp only [hStand']
                        exact ihAll n (Nat.lt_succ_self n) (curOff + 4) res.1 freeSlots d64Spills res.2 h
              · have hAddLoF : (r.kind == .addLo12) = false := Bool.eq_false_iff.mpr hAddLo
                simp only [hAddLoF, Bool.false_eq_true, ↓reduceIte] at h ⊢
                by_cases hLdst : (lo12RelocScale? r.kind).isSome = true
                · simp only [hLdst, ↓reduceIte] at h ⊢
                  cases hL : checkArm64AtomLdstLo12 atom cc hints curOff st remOps with
                  | some res =>
                      have hL' : checkArm64AtomLdstLo12 atom cc hints' curOff st remOps = some res := hL
                      simp only [hL] at h; simp only [hL']
                      exact ihAll n (Nat.lt_succ_self n) (curOff + 4) res.1 freeSlots d64Spills res.2 h
                  | none =>
                      have hL' : checkArm64AtomLdstLo12 atom cc hints' curOff st remOps = none := hL
                      simp only [hL] at h; simp only [hL']
                      cases hE : checkArm64AtomLdstLo12Ext atom cc hints curOff st remOps with
                      | some res =>
                          have hE' : checkArm64AtomLdstLo12Ext atom cc hints' curOff st remOps = some res := hE
                          simp only [hE] at h; simp only [hE']
                          exact ihAll n (Nat.lt_succ_self n) (curOff + 4) res.1 freeSlots d64Spills res.2 h
                      | none =>
                          have hE' : checkArm64AtomLdstLo12Ext atom cc hints' curOff st remOps = none := hE
                          simp only [hE] at h; simp only [hE']
                          cases hStand : checkArm64AtomStandaloneReloc atom cc hints curOff r st remOps with
                          | none => simp [hStand] at h
                          | some res =>
                              have hStand' : checkArm64AtomStandaloneReloc atom cc hints' curOff r st remOps = some res := hStand
                              simp only [hStand] at h; simp only [hStand']
                              exact ihAll n (Nat.lt_succ_self n) (curOff + 4) res.1 freeSlots d64Spills res.2 h
                · have hLdstF : (lo12RelocScale? r.kind).isSome = false := Bool.eq_false_iff.mpr hLdst
                  simp only [hLdstF, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  by_cases hGotP : (r.kind == .adrGotPage) = true
                  · simp only [hGotP, ↓reduceIte] at h ⊢
                    cases hG : checkArm64AtomAdrpGot atom cc hints curOff st remOps with
                    | some res =>
                        have hG' : checkArm64AtomAdrpGot atom cc hints' curOff st remOps = some res := hG
                        simp only [hG] at h; simp only [hG']
                        exact ihAll n (Nat.lt_succ_self n) (curOff + 4) res.1 freeSlots d64Spills res.2 h
                    | none =>
                        have hG' : checkArm64AtomAdrpGot atom cc hints' curOff st remOps = none := hG
                        simp only [hG] at h; simp only [hG']
                        cases hS : checkArm64AtomSingleAdrp atom cc hints curOff st remOps with
                        | some res =>
                            have hS' : checkArm64AtomSingleAdrp atom cc hints' curOff st remOps = some res := hS
                            simp only [hS] at h; simp only [hS']
                            exact ihAll n (Nat.lt_succ_self n) (curOff + 4) res.1 freeSlots d64Spills res.2 h
                        | none =>
                            have hS' : checkArm64AtomSingleAdrp atom cc hints' curOff st remOps = none := hS
                            simp only [hS] at h; simp only [hS']
                            cases n with
                            | zero => simp at h
                            | succ n' =>
                                cases hGp : checkArm64AtomGotPair atom cc hints curOff st remOps with
                                | none => simp [hGp] at h
                                | some res =>
                                    have hGp' : checkArm64AtomGotPair atom cc hints' curOff st remOps = some res := hGp
                                    simp only [hGp] at h; simp only [hGp']
                                    exact ihAll n' (by omega) (curOff + 8) res.1 freeSlots d64Spills res.2 h
                  · have hGotPF : (r.kind == .adrGotPage) = false := Bool.eq_false_iff.mpr hGotP
                    simp only [hGotPF, Bool.false_eq_true, ↓reduceIte] at h ⊢
                    by_cases hGotL : (r.kind == .ld64GotLo12Nc) = true
                    · simp only [hGotL, ↓reduceIte] at h ⊢
                      cases hG : checkArm64AtomGotLdr atom cc hints curOff st remOps with
                      | some res =>
                          have hG' : checkArm64AtomGotLdr atom cc hints' curOff st remOps = some res := hG
                          simp only [hG] at h; simp only [hG']
                          exact ihAll n (Nat.lt_succ_self n) (curOff + 4) res.1 freeSlots d64Spills res.2 h
                      | none =>
                          have hG' : checkArm64AtomGotLdr atom cc hints' curOff st remOps = none := hG
                          simp only [hG] at h; simp only [hG']
                          cases hE : checkArm64AtomLdstLo12Ext atom cc hints curOff st remOps with
                          | none => simp [hE] at h
                          | some res =>
                              have hE' : checkArm64AtomLdstLo12Ext atom cc hints' curOff st remOps = some res := hE
                              simp only [hE] at h; simp only [hE']
                              exact ihAll n (Nat.lt_succ_self n) (curOff + 4) res.1 freeSlots d64Spills res.2 h
                    · have hGotLF : (r.kind == .ld64GotLo12Nc) = false := Bool.eq_false_iff.mpr hGotL
                      simp only [hGotLF, Bool.false_eq_true, ↓reduceIte] at h ⊢
                      by_cases hTlsD : (r.kind == .tlsdescAdrPage21) = true
                      · simp only [hTlsD, ↓reduceIte] at h ⊢
                        cases n with
                        | zero => simp at h
                        | succ n1 =>
                          cases n1 with
                          | zero => simp at h
                          | succ n2 =>
                            cases n2 with
                            | zero => simp at h
                            | succ n' =>
                              cases remOps with
                              | nil => simp at h
                              | cons op opsRest =>
                                cases hTd : checkArm64AtomTlsDesc atom cc hints curOff st op with
                                | none => simp [hTd] at h
                                | some st' =>
                                    have hTd' : checkArm64AtomTlsDesc atom cc hints' curOff st op = some st' := hTd
                                    simp only [hTd] at h; simp only [hTd']
                                    exact ihAll n' (by omega) (curOff + 16) st' freeSlots d64Spills opsRest h
                      · have hTlsDF : (r.kind == .tlsdescAdrPage21) = false := Bool.eq_false_iff.mpr hTlsD
                        simp only [hTlsDF, Bool.false_eq_true, ↓reduceIte] at h ⊢
                        cases hCall : checkArm64AtomCall26Ops atom ccTable cc hints curOff st remOps with
                        | none => simp [hCall] at h
                        | some res =>
                            simp only [hCall] at h
                            have hCall' : checkArm64AtomCall26Ops atom ccTable cc hints' curOff st remOps = some res :=
                              checkArm64AtomCall26Ops_mapCalleeStacks_some atom ccTable cc hints
                                maxCallee' f hCallLe hCall
                            simp only [hCall']
                            exact ihAll n (Nat.lt_succ_self n) (curOff + 4) res.1 freeSlots d64Spills res.2 h
      | none =>
          simp only [hRel] at h ⊢
          by_cases hB : decide (curOff % 4 = 0 ∧ curOff + 4 ≤ atom.bytes.length) = true
          · simp only [hB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases hDec : _root_.Arm64.decode (word32OfBytesLE atom.bytes curOff) with
            | none => simp [hDec] at h
            | some insn =>
                simp only [hDec] at h ⊢
                by_cases hSvcB : ((insn == .system false 0#16) && (word32OfBytesLE atom.bytes curOff != AtomSep.svc0InstrWord)) = true
                · simp [hSvcB] at h
                · have hSvcBF : ((insn == .system false 0#16) && (word32OfBytesLE atom.bytes curOff != AtomSep.svc0InstrWord)) = false :=
                    Bool.eq_false_iff.mpr hSvcB
                  simp only [hSvcBF, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  by_cases hTailBr : ((n == 0) && checkArm64AtomTailBr ccTable cc hints curOff insn st remOps term) = true
                  · simp only [hTailBr, ↓reduceIte] at h
                    simp only [Bool.and_eq_true] at hTailBr
                    have hTailBr' : ((n == 0) && checkArm64AtomTailBr ccTable cc hints' curOff insn st remOps term) = true := by
                      simp only [Bool.and_eq_true]
                      exact ⟨hTailBr.1, checkArm64AtomTailBr_mapCalleeStacks ccTable cc hints maxCallee' f hIndLe curOff insn st remOps term hTailBr.2⟩
                    simpa only [hTailBr', ↓reduceIte] using h
                  · have hTailBrF : ((n == 0) && checkArm64AtomTailBr ccTable cc hints curOff insn st remOps term) = false :=
                      Bool.eq_false_iff.mpr hTailBr
                    simp only [hTailBrF, Bool.false_eq_true, ↓reduceIte] at h
                    -- Note: if `hints'` accepts `TailBr` when `hints` didn't, it can only happen for `insn = .br rn` & `term = .tailCallInd ...`
                    -- where `checkArm64AtomSwitch` and `checkArm64Term` and everything else fail anyway, so `h` would already be false!
                    -- Wait: `checkArm64AtomTailBr` returns `true` only when `n = 0`, `insn = .br rn`, `remOps = []`, `term = .tailCallInd ...`.
                    by_cases hTailBr' : ((n == 0) && checkArm64AtomTailBr ccTable cc hints' curOff insn st remOps term) = true
                    · simp only [Bool.and_eq_true, beq_iff_eq] at hTailBr'
                      rcases hTailBr' with ⟨rfl, hTB'⟩
                      cases insn <;> cases remOps <;> cases term <;> try (simp [checkArm64AtomTailBr] at hTB')
                      rename_i rn _ _ _
                      have hNoR := checkArm64AtomNoRelocStep_none_of_br_bl_blr cc
                        (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks)) (.br rn)
                        (Or.inl ⟨rn, rfl⟩) st freeSlots [] hints.reqCpu
                      simp [checkArm64AtomSwitch, checkArm64Term, checkArm64AtomSelfCallOpt,
                        checkArm64AtomBlrOrSelfAdr, checkArm64AtomStackProbeSlow,
                        checkArm64AtomD64Step,
                        checkArm64AtomD64Prologue, checkArm64AtomD64Epilogue,
                        checkArm64PrologueStpSimdD64Spill, checkArm64PrologueStrSimdD64Spill,
                        checkArm64EpilogueLdpSimdD64Reload, checkArm64EpilogueLdrSimdD64Reload,
                        checkArm64AtomStpD64Spill, checkArm64AtomLdpD64Reload,
                        checkArm64AtomGoMultiInsn,
                        hNoR, checkArm64AtomMixedStep, checkArm64MixedStpSpill, checkArm64MixedLdpReload,
                        checkArm64FramePtrSetup, checkArm64AtomGoFramePtrSetup] at h
                    · have hTailBr'F : ((n == 0) && checkArm64AtomTailBr ccTable cc hints' curOff insn st remOps term) = false :=
                        Bool.eq_false_iff.mpr hTailBr'
                      simp only [hTailBr'F, Bool.false_eq_true, ↓reduceIte]
                      by_cases hSw : ((n == 0) &&
                          checkArm64AtomSwitch atom hints mcfg0
                            (fun b => (Option.map Arm64AtomBlockHint.entryLocs hints.blocks[b]?).getD [])
                            (fun b => (Option.map Arm64AtomBlockHint.spOff hints.blocks[b]?).getD 0)
                            (fun b => (Option.map Arm64AtomBlockHint.saved hints.blocks[b]?).getD [])
                            (fun b => (Option.map Arm64AtomBlockHint.retState hints.blocks[b]?).getD .inReg)
                            curOff insn st remOps term) = true
                      · have hSw' : ((n == 0) &&
                            checkArm64AtomSwitch atom hints' mcfg0
                              (fun b => (Option.map Arm64AtomBlockHint.entryLocs hints'.blocks[b]?).getD [])
                              (fun b => (Option.map Arm64AtomBlockHint.spOff hints'.blocks[b]?).getD 0)
                              (fun b => (Option.map Arm64AtomBlockHint.saved hints'.blocks[b]?).getD [])
                              (fun b => (Option.map Arm64AtomBlockHint.retState hints'.blocks[b]?).getD .inReg)
                              curOff insn st remOps term) = true := hSw
                        simp only [hSw, ↓reduceIte] at h
                        simpa only [hSw', ↓reduceIte] using h
                      · have hSwF : ((n == 0) &&
                            checkArm64AtomSwitch atom hints mcfg0
                              (fun b => (Option.map Arm64AtomBlockHint.entryLocs hints.blocks[b]?).getD [])
                              (fun b => (Option.map Arm64AtomBlockHint.spOff hints.blocks[b]?).getD 0)
                              (fun b => (Option.map Arm64AtomBlockHint.saved hints.blocks[b]?).getD [])
                              (fun b => (Option.map Arm64AtomBlockHint.retState hints.blocks[b]?).getD .inReg)
                              curOff insn st remOps term) = false := Bool.eq_false_iff.mpr hSw
                        have hSwF' : ((n == 0) &&
                            checkArm64AtomSwitch atom hints' mcfg0
                              (fun b => (Option.map Arm64AtomBlockHint.entryLocs hints'.blocks[b]?).getD [])
                              (fun b => (Option.map Arm64AtomBlockHint.spOff hints'.blocks[b]?).getD 0)
                              (fun b => (Option.map Arm64AtomBlockHint.saved hints'.blocks[b]?).getD [])
                              (fun b => (Option.map Arm64AtomBlockHint.retState hints'.blocks[b]?).getD .inReg)
                              curOff insn st remOps term) = false := hSwF
                        simp only [hSwF, Bool.false_eq_true, ↓reduceIte] at h
                        simp only [hSwF', Bool.false_eq_true, ↓reduceIte]
                        by_cases hTerm : ((n == 0) &&
                            checkArm64Term cc mcfg0
                              (fun b => (Option.map Arm64AtomBlockHint.entryLocs hints.blocks[b]?).getD [])
                              (fun b => (Option.map Arm64AtomBlockHint.spOff hints.blocks[b]?).getD 0)
                              (fun b => (Option.map Arm64AtomBlockHint.saved hints.blocks[b]?).getD [])
                              (fun b => (Option.map Arm64AtomBlockHint.retState hints.blocks[b]?).getD .inReg)
                              (BitVec.ofNat 64 curOff) insn st remOps term) = true
                        · have hTerm' : ((n == 0) &&
                              checkArm64Term cc mcfg0
                                (fun b => (Option.map Arm64AtomBlockHint.entryLocs hints'.blocks[b]?).getD [])
                                (fun b => (Option.map Arm64AtomBlockHint.spOff hints'.blocks[b]?).getD 0)
                                (fun b => (Option.map Arm64AtomBlockHint.saved hints'.blocks[b]?).getD [])
                                (fun b => (Option.map Arm64AtomBlockHint.retState hints'.blocks[b]?).getD .inReg)
                                (BitVec.ofNat 64 curOff) insn st remOps term) = true := hTerm
                          simp only [hTerm, ↓reduceIte] at h
                          simpa only [hTerm', ↓reduceIte] using h
                        · have hTermF : ((n == 0) &&
                              checkArm64Term cc mcfg0
                                (fun b => (Option.map Arm64AtomBlockHint.entryLocs hints.blocks[b]?).getD [])
                                (fun b => (Option.map Arm64AtomBlockHint.spOff hints.blocks[b]?).getD 0)
                                (fun b => (Option.map Arm64AtomBlockHint.saved hints.blocks[b]?).getD [])
                                (fun b => (Option.map Arm64AtomBlockHint.retState hints.blocks[b]?).getD .inReg)
                                (BitVec.ofNat 64 curOff) insn st remOps term) = false := Bool.eq_false_iff.mpr hTerm
                          have hTermF' : ((n == 0) &&
                              checkArm64Term cc mcfg0
                                (fun b => (Option.map Arm64AtomBlockHint.entryLocs hints'.blocks[b]?).getD [])
                                (fun b => (Option.map Arm64AtomBlockHint.spOff hints'.blocks[b]?).getD 0)
                                (fun b => (Option.map Arm64AtomBlockHint.saved hints'.blocks[b]?).getD [])
                                (fun b => (Option.map Arm64AtomBlockHint.retState hints'.blocks[b]?).getD .inReg)
                                (BitVec.ofNat 64 curOff) insn st remOps term) = false := hTermF
                          simp only [hTermF, Bool.false_eq_true, ↓reduceIte] at h
                          simp only [hTermF', Bool.false_eq_true, ↓reduceIte]
                          cases hSelf : checkArm64AtomSelfCallOpt atom ccTable cc hints curOff insn st remOps with
                          | some res =>
                              simp only [hSelf] at h
                              have hSelf' : checkArm64AtomSelfCallOpt atom ccTable cc hints' curOff insn st remOps = some res := by
                                cases insn <;> cases remOps <;> try (simp [checkArm64AtomSelfCallOpt] at hSelf)
                                next disp op opsRest =>
                                simp only [checkArm64AtomSelfCallOpt, Option.map_eq_some_iff] at hSelf ⊢
                                rcases hSelf with ⟨st1, hSC, rfl⟩
                                exact ⟨st1, checkArm64AtomSelfCall_mapCalleeStacks_some atom ccTable cc hints
                                  maxCallee' f hCallLe hSC, rfl⟩
                              simp only [hSelf']
                              exact ihAll n (Nat.lt_succ_self n) (curOff + 4) res.1 freeSlots d64Spills res.2 h
                          | none =>
                              simp only [hSelf] at h
                              have hSelf' : checkArm64AtomSelfCallOpt atom ccTable cc hints' curOff insn st remOps = none := by
                                cases hS' : checkArm64AtomSelfCallOpt atom ccTable cc hints' curOff insn st remOps with
                                | none => rfl
                                | some res =>
                                    cases insn <;> try (simp [checkArm64AtomSelfCallOpt] at hS')
                                    rename_i disp
                                    have hNoR := checkArm64AtomNoRelocStep_none_of_br_bl_blr cc
                                      (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks)) (.bl disp)
                                      (Or.inr (Or.inl ⟨disp, rfl⟩)) st freeSlots remOps hints.reqCpu
                                    simp [checkArm64AtomStackProbeSlow, checkArm64AtomD64Step,
                                      checkArm64AtomD64Prologue, checkArm64AtomD64Epilogue,
                                      checkArm64PrologueStpSimdD64Spill, checkArm64PrologueStrSimdD64Spill,
                                      checkArm64EpilogueLdpSimdD64Reload, checkArm64EpilogueLdrSimdD64Reload,
                                      checkArm64AtomStpD64Spill, checkArm64AtomLdpD64Reload,
                                      checkArm64AtomGoMultiInsn,
                                      hNoR, checkArm64AtomMixedStep, checkArm64MixedStpSpill, checkArm64MixedLdpReload,
                                      checkArm64FramePtrSetup, checkArm64AtomGoFramePtrSetup] at h
                                    cases remOps <;> simp [checkArm64AtomBlrOrSelfAdr, checkArm64AtomBlr, checkArm64AtomSelfAdr] at h
                              simp only [hSelf']
                              have hAfterBA : ∀ (opsCur : List Op),
                                  (match checkArm64AtomStackProbeSlow atom cc
                                      (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
                                      curOff insn st opsCur with
                                   | some (st', opsRest) =>
                                       match (generalizing := false) n with
                                       | n' + 4 =>
                                           checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term n' (curOff + 20) st' freeSlots d64Spills opsRest
                                       | _ => false
                                   | none =>
                                    match checkArm64AtomD64Step cc (hints.blocks.any fun b => !b.d64Spills.isEmpty) insn st freeSlots d64Spills with
                                  | some (st', fs', d64') =>
                                      checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term n (curOff + 4) st' fs' d64' opsCur
                                  | none =>
                                      match checkArm64AtomGoMultiInsn atom cc curOff n insn st freeSlots with
                                      | some (extra, st', fs') =>
                                          match (generalizing := false) extra, n with
                                          | 1, n' + 1 =>
                                              checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term n' (curOff + 8) st' fs' d64Spills opsCur
                                          | 2, n' + 2 =>
                                              checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term n' (curOff + 12) st' fs' d64Spills opsCur
                                          | 3, n' + 3 =>
                                              checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term n' (curOff + 16) st' fs' d64Spills opsCur
                                          | 4, n' + 4 =>
                                              checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term n' (curOff + 20) st' fs' d64Spills opsCur
                                          | _, _ => false
                                      | none =>
                                          match checkArm64AtomNoRelocStep cc
                                              (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
                                              insn st freeSlots opsCur hints.reqCpu with
                                          | some (st', fs', opsRest) =>
                                              checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term n (curOff + 4) st' fs' d64Spills opsRest
                                          | none =>
                                              match checkArm64AtomMixedStep cc
                                                  (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
                                                  insn st freeSlots opsCur with
                                              | some (st', fs', opsRest) =>
                                                  checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term n (curOff + 4) st' fs' d64Spills opsRest
                                              | none =>
                                                  match checkArm64FramePtrSetup cc insn st [] with
                                                  | some st' =>
                                                      checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term n (curOff + 4) st' freeSlots d64Spills opsCur
                                                  | none =>
                                                      match checkArm64AtomGoFramePtrSetup cc insn st with
                                                      | some st' =>
                                                          checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term n (curOff + 4) st' freeSlots d64Spills opsCur
                                                      | none => false) = true →
                                  (match checkArm64AtomStackProbeSlow atom cc
                                      (some (frameChunksLocalBaseOffAt hints'.frameBaseOff hints'.chunks))
                                      curOff insn st opsCur with
                                   | some (st', opsRest) =>
                                       match (generalizing := false) n with
                                       | n' + 4 =>
                                           checkArm64AtomBlockInsnsSlow atom ccTable cc hints' mcfg0 initFreeSlots term n' (curOff + 20) st' freeSlots d64Spills opsRest
                                       | _ => false
                                   | none =>
                                    match checkArm64AtomD64Step cc (hints'.blocks.any fun b => !b.d64Spills.isEmpty) insn st freeSlots d64Spills with
                                  | some (st', fs', d64') =>
                                      checkArm64AtomBlockInsnsSlow atom ccTable cc hints' mcfg0 initFreeSlots term n (curOff + 4) st' fs' d64' opsCur
                                  | none =>
                                      match checkArm64AtomGoMultiInsn atom cc curOff n insn st freeSlots with
                                      | some (extra, st', fs') =>
                                          match (generalizing := false) extra, n with
                                          | 1, n' + 1 =>
                                              checkArm64AtomBlockInsnsSlow atom ccTable cc hints' mcfg0 initFreeSlots term n' (curOff + 8) st' fs' d64Spills opsCur
                                          | 2, n' + 2 =>
                                              checkArm64AtomBlockInsnsSlow atom ccTable cc hints' mcfg0 initFreeSlots term n' (curOff + 12) st' fs' d64Spills opsCur
                                          | 3, n' + 3 =>
                                              checkArm64AtomBlockInsnsSlow atom ccTable cc hints' mcfg0 initFreeSlots term n' (curOff + 16) st' fs' d64Spills opsCur
                                          | 4, n' + 4 =>
                                              checkArm64AtomBlockInsnsSlow atom ccTable cc hints' mcfg0 initFreeSlots term n' (curOff + 20) st' fs' d64Spills opsCur
                                          | _, _ => false
                                      | none =>
                                          match checkArm64AtomNoRelocStep cc
                                              (some (frameChunksLocalBaseOffAt hints'.frameBaseOff hints'.chunks))
                                              insn st freeSlots opsCur hints'.reqCpu with
                                          | some (st', fs', opsRest) =>
                                              checkArm64AtomBlockInsnsSlow atom ccTable cc hints' mcfg0 initFreeSlots term n (curOff + 4) st' fs' d64Spills opsRest
                                          | none =>
                                              match checkArm64AtomMixedStep cc
                                                  (some (frameChunksLocalBaseOffAt hints'.frameBaseOff hints'.chunks))
                                                  insn st freeSlots opsCur with
                                              | some (st', fs', opsRest) =>
                                                  checkArm64AtomBlockInsnsSlow atom ccTable cc hints' mcfg0 initFreeSlots term n (curOff + 4) st' fs' d64Spills opsRest
                                              | none =>
                                                  match checkArm64FramePtrSetup cc insn st [] with
                                                  | some st' =>
                                                      checkArm64AtomBlockInsnsSlow atom ccTable cc hints' mcfg0 initFreeSlots term n (curOff + 4) st' freeSlots d64Spills opsCur
                                                  | none =>
                                                      match checkArm64AtomGoFramePtrSetup cc insn st with
                                                      | some st' =>
                                                          checkArm64AtomBlockInsnsSlow atom ccTable cc hints' mcfg0 initFreeSlots term n (curOff + 4) st' freeSlots d64Spills opsCur
                                                      | none => false) = true := by
                                intro opsCur hTail
                                have hBaseEq' : hints'.frameBaseOff = hints.frameBaseOff := rfl
                                have hChunksEq' : hints'.chunks = hints.chunks := rfl
                                have hBlocksEq' : hints'.blocks = hints.blocks := rfl
                                rw [hBaseEq', hChunksEq', hBlocksEq']
                                cases hPr : checkArm64AtomStackProbeSlow atom cc
                                    (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
                                    curOff insn st opsCur with
                                | some res =>
                                    rcases res with ⟨st', opsRest⟩
                                    simp only [hPr] at hTail ⊢
                                    cases n with
                                    | zero => cases hTail
                                    | succ n1 =>
                                    cases n1 with
                                    | zero => cases hTail
                                    | succ n2 =>
                                    cases n2 with
                                    | zero => cases hTail
                                    | succ n3 =>
                                    cases n3 with
                                    | zero => cases hTail
                                    | succ n' =>
                                        exact ihAll n' (by omega) (curOff + 20) st' freeSlots d64Spills opsRest hTail
                                | none =>
                                 simp only [hPr] at hTail ⊢
                                 cases hD64Step : checkArm64AtomD64Step cc (hints.blocks.any fun b => !b.d64Spills.isEmpty) insn st freeSlots d64Spills with
                                | some res =>
                                    simp only [hD64Step] at hTail ⊢
                                    exact ihAll n (Nat.lt_succ_self n) (curOff + 4) res.1 res.2.1 res.2.2 opsCur hTail
                                | none =>
                                    simp only [hD64Step] at hTail ⊢
                                    cases hGoM : checkArm64AtomGoMultiInsn atom cc curOff n insn st freeSlots with
                                    | some goRes =>
                                        rcases goRes with ⟨extra, st', fs'⟩
                                        simp only [hGoM] at hTail ⊢
                                        cases extra with
                                        | zero => cases hTail
                                        | succ e1 =>
                                        cases e1 with
                                        | zero =>
                                            cases n with
                                            | zero => cases hTail
                                            | succ n' => exact ihAll n' (by omega) (curOff + 8) st' fs' d64Spills opsCur hTail
                                        | succ e2 =>
                                        cases e2 with
                                        | zero =>
                                            cases n with
                                            | zero => cases hTail
                                            | succ n1 => cases n1 with
                                              | zero => cases hTail
                                              | succ n' => exact ihAll n' (by omega) (curOff + 12) st' fs' d64Spills opsCur hTail
                                        | succ e3 =>
                                        cases e3 with
                                        | zero =>
                                            cases n with
                                            | zero => cases hTail
                                            | succ n1 => cases n1 with
                                              | zero => cases hTail
                                              | succ n2 => cases n2 with
                                                | zero => cases hTail
                                                | succ n' => exact ihAll n' (by omega) (curOff + 16) st' fs' d64Spills opsCur hTail
                                        | succ e4 =>
                                        cases e4 with
                                        | zero =>
                                            cases n with
                                            | zero => cases hTail
                                            | succ n1 => cases n1 with
                                              | zero => cases hTail
                                              | succ n2 => cases n2 with
                                                | zero => cases hTail
                                                | succ n3 => cases n3 with
                                                  | zero => cases hTail
                                                  | succ n' => exact ihAll n' (by omega) (curOff + 20) st' fs' d64Spills opsCur hTail
                                        | succ _ => cases hTail
                                    | none =>
                                        simp only [hGoM] at hTail ⊢
                                        cases hStep : checkArm64AtomNoRelocStep cc
                                            (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
                                            insn st freeSlots opsCur hints.reqCpu with
                                        | some res =>
                                            simp only [hStep] at hTail ⊢
                                            exact ihAll n (Nat.lt_succ_self n) (curOff + 4) res.1 res.2.1 d64Spills res.2.2 hTail
                                        | none =>
                                            simp only [hStep] at hTail ⊢
                                            cases hMix : checkArm64AtomMixedStep cc
                                                (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
                                                insn st freeSlots opsCur with
                                            | some res =>
                                                simp only [hMix] at hTail ⊢
                                                exact ihAll n (Nat.lt_succ_self n) (curOff + 4) res.1 res.2.1 d64Spills res.2.2 hTail
                                            | none =>
                                                simp only [hMix] at hTail ⊢
                                                cases hFp : checkArm64FramePtrSetup cc insn st [] with
                                                | some st' =>
                                                    simp only [hFp] at hTail ⊢
                                                    exact ihAll n (Nat.lt_succ_self n) (curOff + 4) st' freeSlots d64Spills opsCur hTail
                                                | none =>
                                                    simp only [hFp] at hTail ⊢
                                                    cases hGoFp : checkArm64AtomGoFramePtrSetup cc insn st with
                                                    | none => simp [hGoFp] at hTail
                                                    | some st' =>
                                                        simp only [hGoFp] at hTail ⊢
                                                        exact ihAll n (Nat.lt_succ_self n) (curOff + 4) st' freeSlots d64Spills opsCur hTail
                              cases remOps with
                              | nil =>
                                  simp only [checkArm64AtomBlrOrSelfAdr] at h ⊢
                                  exact hAfterBA [] h
                              | cons op opsRest =>
                                  simp only [checkArm64AtomBlrOrSelfAdr] at h ⊢
                                  cases hBlr : checkArm64AtomBlr ccTable cc hints curOff insn st op with
                                  | some st1 =>
                                      simp only [hBlr] at h
                                      have hBlr' : checkArm64AtomBlr ccTable cc hints' curOff insn st op = some st1 :=
                                        checkArm64AtomBlr_mapCalleeStacks ccTable cc hints maxCallee' f hIndLe curOff insn st op st1 hBlr
                                      simp only [hBlr']
                                      exact ihAll n (Nat.lt_succ_self n) (curOff + 4) st1 freeSlots d64Spills opsRest h
                                  | none =>
                                      simp only [hBlr] at h
                                      cases hBlr' : checkArm64AtomBlr ccTable cc hints' curOff insn st op with
                                      | some _ =>
                                          cases insn <;> try (simp [checkArm64AtomBlr] at hBlr')
                                          rename_i rn
                                          have hNoR := checkArm64AtomNoRelocStep_none_of_br_bl_blr cc
                                            (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks)) (.blr rn)
                                            (Or.inr (Or.inr ⟨rn, rfl⟩)) st freeSlots (op :: opsRest) hints.reqCpu
                                          simp [checkArm64AtomSelfAdr,
                                            checkArm64AtomStackProbeSlow, checkArm64AtomD64Step,
                                            checkArm64AtomD64Prologue, checkArm64AtomD64Epilogue,
                                            checkArm64PrologueStpSimdD64Spill, checkArm64PrologueStrSimdD64Spill,
                                            checkArm64EpilogueLdpSimdD64Reload, checkArm64EpilogueLdrSimdD64Reload,
                                            checkArm64AtomStpD64Spill, checkArm64AtomLdpD64Reload,
                                            checkArm64AtomGoMultiInsn,
                                            hNoR, checkArm64AtomMixedStep, checkArm64MixedStpSpill, checkArm64MixedLdpReload,
                                            checkArm64FramePtrSetup, checkArm64AtomGoFramePtrSetup] at h
                                      | none =>
                                          cases hSa : checkArm64AtomSelfAdr atom cc hints curOff insn st op with
                                          | some st1 =>
                                              have hSa' : checkArm64AtomSelfAdr atom cc hints' curOff insn st op = some st1 := hSa
                                              simp only [hSa, Option.map_some] at h
                                              simp only [hSa', Option.map_some]
                                              exact ihAll n (Nat.lt_succ_self n) (curOff + 4) st1 freeSlots d64Spills opsRest h
                                          | none =>
                                              have hSa' : checkArm64AtomSelfAdr atom cc hints' curOff insn st op = none := hSa
                                              simp only [hSa, Option.map_none] at h
                                              simp only [hSa', Option.map_none]
                                              exact hAfterBA (op :: opsRest) h
          · have hBF : decide (curOff % 4 = 0 ∧ curOff + 4 ≤ atom.bytes.length) = false := Bool.eq_false_iff.mpr hB
            simp [hBF] at h

end -- public section

end ProofLib.Arm64.V4
