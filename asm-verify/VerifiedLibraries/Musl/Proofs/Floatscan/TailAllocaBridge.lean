/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64AtomBridge
public import ProofLib.Core.V4.L2.Raise

import ProofLib.Arm64.Sep.Tactics

/-!
# Local-Alloca Tail-Call Bridge (`VerifiedLibraries.Musl.Proofs.Floatscan.TailAllocaBridge`)

Generic Cert 1 hint-partitioning and L2 lifting bridge for AArch64 `CodeAtom`s that allocate
`.localAlloca` stack chunks and tail-call external callees whose stack budgets exceed the
top non-alloca region (`frameChunksTopNonAllocaBytes`).

Given an existing `checkArm64Atom atom ccTable hints fn = true` certificate with
`hints.tailAllocCallees = []` and zero-stack callee descriptors:
- `partitionTailAllocHints` moves tail-only callee symbols into `tailAllocCallees`;
- `checkArm64Atom_partitionTailAllocHints` re-establishes `checkArm64Atom` structurally
  (zero `decide +kernel`);
- `arm64AtomBridge_l2_tpidrWithTailAlloca` composes the tail-alloca bridge with L2 raising;
- `abiCallOk_of_abiLowerSoundTermTpidrWithTailAlloca_withTpidr` and
  `fnSpecAt_of_abiLowerSoundTermTpidrWithTailAlloca_withTpidr` lift directly into `AbiCallOk` /
  `FnSpecAt` for contracts carrying `tpidrOwn .discarded tp` inside `pre`/`post`;
- `wpFnTerm_tlsBase_irrel` transports `wpFnTerm` across `cfg.tlsBase` when `fnUsesTlsBase fn = false`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Floatscan

open Arm64 Arm64.Obj AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.Arm64.V4

/-! ## 1. Hint Partitioning & Structural Cert 1 Preservation -/

/-- Partition `hints.callees` into non-tail `callees` (`!isTailSym d.sym`) and
    `.localAlloca`-reclaiming `tailAllocCallees` (`isTailSym d.sym`). -/
@[expose] public def partitionTailAllocHints (isTailSym : SymId → Bool)
    (hints : Arm64AtomHints) : Arm64AtomHints :=
  { hints with
    callees := hints.callees.filter (fun d => !isTailSym d.sym)
    tailAllocCallees := hints.callees.filter (fun d => isTailSym d.sym) }

section PartitionProof

private def noTailCallOp (isTailSym : SymId → Bool) : Op → Bool
  | .call sym _ _ => !isTailSym sym
  | _ => true

private theorem find?_filter_eq {α : Type _} (xs : List α) (p q : α → Bool)
    (hImp : ∀ x, p x = true → q x = true) :
    (xs.filter q).find? p = xs.find? p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases hp : p x with
      | true =>
          have hq : q x = true := hImp x hp
          simp only [List.filter_cons, hq, ↓reduceIte, List.find?_cons, hp]
      | false =>
          cases hq : q x <;> simp only [List.filter_cons, hq, ↓reduceIte, Bool.false_eq_true, List.find?_cons, hp, ih]

private theorem all_of_suffix {α : Type _} {p : α → Bool} {xs ys : List α}
    (hSuf : xs <:+ ys) (hAll : ys.all p = true) : xs.all p = true := by
  rcases hSuf with ⟨pref, rfl⟩
  simp only [List.all_append, Bool.and_eq_true] at hAll
  exact hAll.2

private theorem suffix_cons_trans {α : Type _} {xs ys : List α} {a : α}
    (h : xs <:+ ys) : xs <:+ a :: ys :=
  h.trans (List.suffix_cons a ys)

local macro "step_opt " h:ident : tactic =>
  `(tactic| ((try dsimp +zetaHave only at $h:ident); split at $h:ident <;> first | cases $h:ident | skip))

local macro "close_suffix" : tactic =>
  `(tactic| repeat (first | exact List.suffix_refl _ | apply suffix_cons_trans))

private theorem suffix_of_stripArm64OpsPrefix :
    ∀ (expected ops rest : List Op),
      stripArm64OpsPrefix expected ops = some rest → rest <:+ ops
  | [], _, _, h => by cases h; exact List.suffix_refl _
  | _ :: es, o :: os, rest, h => by
      simp only [stripArm64OpsPrefix] at h
      split at h
      · exact suffix_cons_trans (suffix_of_stripArm64OpsPrefix es os rest h)
      · cases h
  | _ :: _, [], _, h => by cases h

private theorem suffix_of_matchArm64OpPrefix :
    ∀ (expected ops rest : List Op),
      matchArm64OpPrefix expected ops = some rest → rest <:+ ops
  | [], _, _, h => by cases h; exact List.suffix_refl _
  | _ :: es, o :: os, rest, h => by
      simp only [matchArm64OpPrefix] at h
      split at h
      · exact suffix_cons_trans (suffix_of_matchArm64OpPrefix es os rest h)
      · cases h
  | _ :: _, [], _, h => by cases h

private theorem suffix_of_matchArm64OpsPrefix :
    ∀ (expected ops rest : List Op),
      matchArm64OpsPrefix expected ops = some rest → rest <:+ ops
  | [], _, _, h => by cases h; exact List.suffix_refl _
  | _ :: es, o :: os, rest, h => by
      simp only [matchArm64OpsPrefix] at h
      split at h
      · exact suffix_cons_trans (suffix_of_matchArm64OpsPrefix es os rest h)
      · cases h
  | _ :: _, [], _, h => by cases h

private theorem suffix_of_atomMatchOpsPrefix :
    ∀ (expected ops rest : List Op),
      atomMatchOpsPrefix expected ops = some rest → rest <:+ ops
  | [], _, _, h => by cases h; exact List.suffix_refl _
  | _ :: es, o :: os, rest, h => by
      simp only [atomMatchOpsPrefix] at h
      split at h
      · exact suffix_cons_trans (suffix_of_atomMatchOpsPrefix es os rest h)
      · cases h
  | _ :: _, [], _, h => by cases h

private theorem suffix_of_checkArm64AtomUndefLocs (cc : CallConv Arm64Loc) :
    ∀ (ls : List Arm64Loc) (st st' : Arm64StepState) (ops rest : List Op),
      checkArm64AtomUndefLocs cc ls st ops = some (st', rest) → rest <:+ ops
  | [], _, _, _, _, h => by cases h; exact List.suffix_refl _
  | _ :: ls, _, st', .undef _ :: os, rest, h => by
      simp only [checkArm64AtomUndefLocs] at h
      split at h
      · exact suffix_cons_trans (suffix_of_checkArm64AtomUndefLocs cc ls _ st' os rest h)
      · cases h
  | _ :: _, _, _, [], _, h => by cases h
  | _ :: _, _, _, .pure _ _ :: _, _, h => by cases h
  | _ :: _, _, _, .load _ _ :: _, _, h => by cases h
  | _ :: _, _, _, .store _ _ _ :: _, _, h => by cases h
  | _ :: _, _, _, .call _ _ _ :: _, _, h => by cases h
  | _ :: _, _, _, .callInd _ _ _ :: _, _, h => by cases h
  | _ :: _, _, _, .syscall _ _ :: _, _, h => by cases h
  | _ :: _, _, _, .assert _ :: _, _, h => by cases h
  | _ :: _, _, _, .isaRaw _ _ :: _, _, h => by cases h

private theorem suffix_of_checkPreserveLow64Ops (preLocMap : LocMap Arm64Loc) :
    ∀ (shift : Nat) (curLm lm' : LocMap Arm64Loc) (ks : List Nat) (ops rest : List Op),
      checkPreserveLow64Ops preLocMap shift curLm ks ops = some (lm', rest) → rest <:+ ops
  | _, _, _, [], _, _, h => by cases h; exact List.suffix_refl _
  | shift, curLm, lm', k :: ks, ops, rest, h => by
      unfold checkPreserveLow64Ops at h
      split at h
      · dsimp +zetaHave only at h; split at h
        · exact suffix_of_checkPreserveLow64Ops preLocMap shift curLm lm' ks ops rest h
        · split at h
          · split at h
            · exact suffix_cons_trans
                (suffix_of_checkPreserveLow64Ops preLocMap (shift + 1) _ lm' ks _ rest h)
            · cases h
          · cases h
      · cases h

private theorem suffix_of_bindMissingSvcArgs :
    ∀ (locs : List Arm64Loc) (lm lm' : LocMap Arm64Loc) (n n' : Nat) (ops rest : List Op),
      bindMissingSvcArgs locs lm n ops = some (lm', n', rest) → rest <:+ ops
  | [], _, _, _, _, _, _, h => by cases h; exact List.suffix_refl _
  | _ :: ls, lm, lm', n, n', ops, rest, h => by
      unfold bindMissingSvcArgs at h
      split at h
      · exact suffix_of_bindMissingSvcArgs ls lm lm' n n' ops rest h
      · split at h
        · exact suffix_cons_trans (suffix_of_bindMissingSvcArgs ls _ lm' (n + 1) n' _ rest h)
        · cases h

private theorem suffix_of_findArm64MemExtInsnSplitAux (cc : CallConv Arm64Loc)
    (localBaseOff? : Option Int) (insn : Instr) (st : Arm64StepState) :
    ∀ (revPref ops : List Op) (st' : Arm64StepState) (ops1 ops2 : List Op),
      findArm64MemExtInsnSplitAux cc localBaseOff? insn st revPref ops = some (st', ops1, ops2) →
      ops2 <:+ ops
  | _, [], _, _, _, h => by
      unfold findArm64MemExtInsnSplitAux at h; step_opt h; exact List.suffix_refl _
  | revPref, op :: more, st', ops1, ops2, h => by
      unfold findArm64MemExtInsnSplitAux at h
      cases hC : checkArm64MemExtInsn cc localBaseOff? insn st revPref.reverse with
      | some _ => simp only [hC, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2.2]; exact List.suffix_refl _
      | none =>
          simp only [hC] at h
          exact suffix_cons_trans
            (suffix_of_findArm64MemExtInsnSplitAux cc localBaseOff? insn st (op :: revPref) more st' ops1 ops2 h)

private theorem suffix_of_findArm64StxrInsnSplitAux (cc : CallConv Arm64Loc)
    (insn : Instr) (st : Arm64StepState) :
    ∀ (revPref ops : List Op) (st' : Arm64StepState) (ops1 ops2 : List Op),
      findArm64StxrInsnSplitAux cc insn st revPref ops = some (st', ops1, ops2) →
      ops2 <:+ ops
  | _, [], _, _, _, h => by
      unfold findArm64StxrInsnSplitAux at h; step_opt h; exact List.suffix_refl _
  | revPref, op :: more, st', ops1, ops2, h => by
      unfold findArm64StxrInsnSplitAux at h
      cases hC : checkArm64StxrInsn .erased cc insn st revPref.reverse with
      | some _ => simp only [hC, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2.2]; exact List.suffix_refl _
      | none =>
          simp only [hC] at h
          exact suffix_cons_trans
            (suffix_of_findArm64StxrInsnSplitAux cc insn st (op :: revPref) more st' ops1 ops2 h)

private theorem suffix_of_checkArm64AtomSvc (cc : CallConv Arm64Loc) (insn : Instr)
    (st st' : Arm64StepState) (remOps opsRest : List Op)
    (h : checkArm64AtomSvc cc insn st remOps = some (st', opsRest)) :
    opsRest <:+ remOps := by
  have hBind : ∀ (xs : List Op),
      (match bindMissingSvcArgs arm64SyscallArgLocs st.locMap 0 xs with
       | none => none
       | some (lmBind, nBound, opsAfterBind) =>
           match opsAfterBind with
           | .syscall nrVar sysArgs :: os =>
               let stBind := { st with locMap := lmBind }
               let stBindNext := { st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift lmBind 1) Arm64Loc.x0 0 }
               if checkArm64SvcNoExitInsn cc (.system false 0#16) stBind stBindNext [.syscall nrVar sysArgs] then
                 some ({ st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap (nBound + 1)) Arm64Loc.x0 0 }, os)
               else none
           | _ => none) = some (st', opsRest) → opsRest <:+ xs := by
    intro xs hB
    cases hBindEq : bindMissingSvcArgs arm64SyscallArgLocs st.locMap 0 xs with
    | none => simp [hBindEq] at hB
    | some res =>
        rcases res with ⟨lmB, nB, opsAfter⟩
        simp only [hBindEq] at hB
        match opsAfter, hBindEq, hB with
        | .syscall _ _ :: os, hBindEq, hB =>
            step_opt hB
            exact (List.suffix_cons _ _).trans (suffix_of_bindMissingSvcArgs _ _ _ _ _ _ _ hBindEq)
  unfold checkArm64AtomSvc at h
  cases insn with
  | system b imm =>
      cases b with
      | true => cases h
      | false =>
          by_cases hImm : imm = 0#16
          · subst hImm
            cases remOps with
            | nil => exact hBind [] h
            | cons o os =>
                cases o with
                | syscall _ _ => step_opt h; step_opt h; exact List.suffix_cons _ _
                | _ => exact hBind _ h
          · simp [hImm] at h
  | _ => cases h

private theorem suffix_of_checkArm64AtomMovkUndef (cc : CallConv Arm64Loc) (insn : Instr)
    (st st' : Arm64StepState) (remOps ops2 : List Op)
    (h : checkArm64AtomMovkUndef cc insn st remOps = some (st', ops2)) :
    ops2 <:+ remOps := by
  unfold checkArm64AtomMovkUndef at h
  cases insn with
  | moveWide w op rd imm hw =>
      cases op with
      | MOVK =>
          step_opt h
          rename_i l _
          cases hU : checkArm64AtomUndefLocs cc [l] st remOps with
          | none => simp [hU] at h
          | some resU =>
              rcases resU with ⟨st1, ops1⟩
              simp only [hU] at h
              cases hS : findArm64InsnSplit .erased cc 0#64 (.moveWide w .MOVK rd imm hw) st1 ops1 with
              | none => simp [hS] at h
              | some resS =>
                  rcases resS with ⟨st2, o1, o2⟩
                  simp only [hS, Option.some.injEq, Prod.mk.injEq] at h
                  rw [← h.2]
                  exact List.IsSuffix.trans ⟨o1, (findArm64InsnSplit_sound .erased cc 0#64 _ st1 st2 ops1 o1 o2 hS).2⟩
                    (suffix_of_checkArm64AtomUndefLocs cc [l] st st1 remOps ops1 hU)
      | _ => cases h
  | _ => cases h

private theorem suffix_of_findArm64FlagsSplitAux (lm : LeakModel) (cc : CallConv Arm64Loc)
    (insn : Instr) (st : Arm64StepState) :
    ∀ (revPref ops : List Op) (st' : Arm64StepState) (o1 o2 : List Op),
      findArm64FlagsSplitAux lm cc insn st revPref ops = some (st', o1, o2) → o2 <:+ ops
  | revPref, [], st', o1, o2, h => by
      simp only [findArm64FlagsSplitAux] at h
      cases hChk : checkArm64FlagsInsn lm cc insn st revPref.reverse with
      | none => rw [hChk] at h; cases h
      | some st1 => rw [hChk] at h; cases h; exact List.suffix_refl _
  | revPref, op :: more, st', o1, o2, h => by
      simp only [findArm64FlagsSplitAux] at h
      cases hChk : checkArm64FlagsInsn lm cc insn st revPref.reverse with
      | some st1 => rw [hChk] at h; cases h; exact List.suffix_refl _
      | none =>
          rw [hChk] at h
          exact suffix_cons_trans (suffix_of_findArm64FlagsSplitAux lm cc insn st (op :: revPref) more st' o1 o2 h)

private theorem suffix_of_checkArm64AtomSpFlagsStep (cc : CallConv Arm64Loc) (localBaseOff : Int)
    (insn : Instr) (st st' : Arm64StepState) (remOps ops2 : List Op)
    (h : checkArm64AtomSpFlagsStep cc localBaseOff insn st remOps = some (st', ops2)) :
    ops2 <:+ remOps := by
  unfold checkArm64AtomSpFlagsStep at h
  dsimp only at h
  cases remOps with
  | nil => simp only [ite_self] at h; cases h
  | cons op0 rest =>
      dsimp only at h
      cases hOp0 : arm64OpEq op0 (.pure (.allocaAddr 0 (st.spOffset - localBaseOff)) []) with
      | false => rw [hOp0] at h; simp only [Bool.false_eq_true, ↓reduceIte, ite_self] at h; cases h
      | true =>
          rw [hOp0] at h; simp only [↓reduceIte] at h
          cases hF : findArm64FlagsSplit .erased cc insn
              { st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) .sp 0 } rest with
          | none => rw [hF] at h; simp only [ite_self] at h; cases h
          | some res =>
              rcases res with ⟨st1, o1, o2⟩
              rw [hF] at h; dsimp only at h
              have hEq : ({ st1 with locMap := @LocMap.kill Arm64Loc arm64LocDecEq st1.locMap .sp }, o2) = (st', ops2) :=
                (by intro P _ a b hIte; by_cases hP : P <;> simp [hP] at hIte; exact hIte :
                  ∀ {P : Prop} [Decidable P] {a b : Arm64StepState × List Op},
                    (if P then none else some a) = some b → a = b) h
              rw [← (Prod.mk.inj hEq).2]
              exact suffix_cons_trans (suffix_of_findArm64FlagsSplitAux .erased cc insn _ [] rest st1 o1 o2 hF)

private theorem suffix_of_checkArm64AtomNoRelocStep (cc : CallConv Arm64Loc)
    (localBaseOff? : Option Int) (insn : Instr) (st st' : Arm64StepState)
    (freeSlots fs' : List Int) (remOps opsRest : List Op)
    (h : checkArm64AtomNoRelocStep cc localBaseOff? insn st freeSlots remOps = some (st', fs', opsRest)) :
    opsRest <:+ remOps := by
  unfold checkArm64AtomNoRelocStep at h
  cases h1 : checkArm64PrologueStpSpill cc insn st with
  | some r1 =>
      simp only [h1] at h; step_opt h; step_opt h; step_opt h; exact List.suffix_refl _
  | none =>
      simp only [h1] at h
      cases h2 : checkArm64PrologueStrSpill cc insn st with
      | some r2 =>
          simp only [h2] at h; step_opt h; step_opt h; exact List.suffix_refl _
      | none =>
          simp only [h2] at h
          cases h3 : checkArm64EpilogueLdpReload cc insn st with
          | some r3 =>
              simp only [h3] at h; step_opt h; exact List.suffix_refl _
          | none =>
              simp only [h3] at h
              cases h4 : checkArm64EpilogueLdrReload cc insn st with
              | some r4 =>
                  simp only [h4] at h; step_opt h; exact List.suffix_refl _
              | none =>
                  simp only [h4] at h
                  cases h5 : checkArm64AtomSvc cc insn st remOps with
                  | some r5 =>
                      simp only [h5] at h; cases h
                      exact suffix_of_checkArm64AtomSvc cc insn st r5.1 remOps r5.2 h5
                  | none =>
                      simp only [h5] at h; step_opt h
                      cases h6 : findArm64InsnSplit .erased cc 0#64 insn st remOps with
                      | some r6 =>
                          simp only [h6] at h; cases h
                          exact ⟨r6.2.1, (findArm64InsnSplit_sound .erased cc 0#64 insn st r6.1 remOps r6.2.1 r6.2.2 h6).2⟩
                      | none =>
                          simp only [h6] at h
                          cases h7 : findArm64MemExtInsnSplit cc localBaseOff? insn st remOps with
                          | some r7 =>
                              simp only [h7] at h; cases h
                              exact suffix_of_findArm64MemExtInsnSplitAux cc localBaseOff? insn st [] remOps r7.1 r7.2.1 r7.2.2 h7
                          | none =>
                              simp only [h7] at h
                              cases h8 : findArm64StxrInsnSplit cc insn st remOps with
                              | some r8 =>
                                  simp only [h8] at h; cases h
                                  unfold findArm64StxrInsnSplit at h8
                                  cases insn with
                                  | stxr _ _ _ _ _ =>
                                      exact suffix_of_findArm64StxrInsnSplitAux cc _ st [] remOps r8.1 r8.2.1 r8.2.2 h8
                                  | _ => cases h8
                              | none =>
                                  simp only [h8] at h
                                  cases h9 : checkArm64AtomMovkUndef cc insn st remOps with
                                  | none =>
                                      simp only [h9] at h
                                      cases localBaseOff? with
                                      | none => simp at h
                                      | some localBaseOff =>
                                          simp only [Option.bind_some] at h
                                          cases h10 : checkArm64AtomSpFlagsStep cc localBaseOff insn st remOps with
                                          | none => simp [h10] at h
                                          | some r10 =>
                                              simp only [h10, Option.some.injEq, Prod.mk.injEq] at h
                                              rcases h with ⟨_, _, rfl⟩
                                              exact suffix_of_checkArm64AtomSpFlagsStep cc localBaseOff insn st r10.1 remOps r10.2 h10
                                  | some r9 =>
                                      simp only [h9] at h; cases h
                                      exact suffix_of_checkArm64AtomMovkUndef cc insn st r9.1 remOps r9.2 h9

private theorem suffix_of_checkArm64MixedStpHalf (cc : CallConv Arm64Loc) (localBaseOff : Int)
    (rtSaved rtLocal : _root_.Arm64.Reg) (savedEaOff localEaOff newSpOff : Int) (isPre : Bool)
    (st st' : Arm64StepState) (ea : Int) (remOps opsRest : List Op)
    (h : checkArm64MixedStpHalf cc localBaseOff rtSaved rtLocal savedEaOff localEaOff newSpOff isPre st remOps =
      some (ea, st', opsRest)) :
    opsRest <:+ remOps := by
  unfold checkArm64MixedStpHalf at h
  step_opt h; step_opt h; step_opt h
  exact suffix_of_matchArm64OpsPrefix _ remOps opsRest ‹_›

private theorem suffix_of_checkArm64MixedLdpHalf (cc : CallConv Arm64Loc) (localBaseOff : Int)
    (rtSaved rtLocal : _root_.Arm64.Reg) (savedEaOff localEaOff newSpOff : Int) (isPost : Bool)
    (st st' : Arm64StepState) (ea : Int) (remOps opsRest : List Op)
    (h : checkArm64MixedLdpHalf cc localBaseOff rtSaved rtLocal savedEaOff localEaOff newSpOff isPost st remOps =
      some (ea, st', opsRest)) :
    opsRest <:+ remOps := by
  unfold checkArm64MixedLdpHalf at h
  step_opt h; step_opt h; step_opt h; step_opt h; step_opt h
  exact suffix_of_matchArm64OpsPrefix _ remOps opsRest ‹_›

private theorem suffix_of_checkArm64MixedStpSpill (cc : CallConv Arm64Loc) (localBaseOff : Int)
    (insn : Instr) (st st' : Arm64StepState) (ea : Int) (remOps opsRest : List Op)
    (h : checkArm64MixedStpSpill cc localBaseOff insn st remOps = some (ea, st', opsRest)) :
    opsRest <:+ remOps := by
  unfold checkArm64MixedStpSpill at h; step_opt h
  cases insn with
  | stp w rt1 rt2 addr =>
      cases w with
      | W64 =>
          step_opt h; step_opt h; step_opt h
          · exact suffix_of_checkArm64MixedStpHalf cc localBaseOff rt1 rt2 _ _ _ _ st st' ea remOps opsRest ‹_›
          · exact suffix_of_checkArm64MixedStpHalf cc localBaseOff rt2 rt1 _ _ _ _ st st' ea remOps opsRest h
      | _ => cases h
  | _ => cases h

private theorem suffix_of_checkArm64MixedLdpReload (cc : CallConv Arm64Loc) (localBaseOff : Int)
    (insn : Instr) (st st' : Arm64StepState) (ea : Int) (remOps opsRest : List Op)
    (h : checkArm64MixedLdpReload cc localBaseOff insn st remOps = some (ea, st', opsRest)) :
    opsRest <:+ remOps := by
  unfold checkArm64MixedLdpReload at h; step_opt h
  cases insn with
  | ldp w signed rt1 rt2 addr =>
      cases w with
      | W64 =>
          cases signed with
          | true => cases h
          | false =>
              step_opt h; step_opt h; step_opt h; step_opt h
              · exact suffix_of_checkArm64MixedLdpHalf cc localBaseOff rt1 rt2 _ _ _ _ st st' ea remOps opsRest ‹_›
              · exact suffix_of_checkArm64MixedLdpHalf cc localBaseOff rt2 rt1 _ _ _ _ st st' ea remOps opsRest h
      | _ => cases h
  | _ => cases h

private theorem suffix_of_checkArm64AtomMixedStep (cc : CallConv Arm64Loc)
    (localBaseOff? : Option Int) (insn : Instr) (st st' : Arm64StepState)
    (freeSlots fs' : List Int) (remOps opsRest : List Op)
    (h : checkArm64AtomMixedStep cc localBaseOff? insn st freeSlots remOps = some (st', fs', opsRest)) :
    opsRest <:+ remOps := by
  unfold checkArm64AtomMixedStep at h
  cases localBaseOff? with
  | none => cases h
  | some localBaseOff =>
      simp only [Option.bind_some] at h
      cases hStp : checkArm64MixedStpSpill cc localBaseOff insn st remOps with
      | some r =>
          simp only [hStp] at h; step_opt h
          exact suffix_of_checkArm64MixedStpSpill cc localBaseOff insn st r.2.1 r.1 remOps r.2.2 hStp
      | none =>
          simp only [hStp] at h
          cases hLdp : checkArm64MixedLdpReload cc localBaseOff insn st remOps with
          | none => simp [hLdp] at h
          | some r =>
              simp only [hLdp] at h; cases h
              exact suffix_of_checkArm64MixedLdpReload cc localBaseOff insn st r.2.1 r.1 remOps r.2.2 hLdp

private theorem suffix_of_checkArm64AtomSingleAdrp (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (st st' : Arm64StepState) (remOps opsRest : List Op)
    (h : checkArm64AtomSingleAdrp atom cc hints off st remOps = some (st', opsRest)) :
    opsRest <:+ remOps := by
  unfold checkArm64AtomSingleAdrp at h; step_opt h; step_opt h; step_opt h
  rename_i hM; rw [matchSingleAdrpOps?_eq_some.mp hM]
  split at h
  · step_opt h; step_opt h; step_opt h; close_suffix
  · split at h
    · step_opt h; step_opt h; step_opt h; close_suffix
    · simp at h

private theorem suffix_of_checkArm64AtomSingleAddLo12 (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (st st' : Arm64StepState) (remOps opsRest : List Op)
    (h : checkArm64AtomSingleAddLo12 atom cc hints off st remOps = some (st', opsRest)) :
    opsRest <:+ remOps := by
  unfold checkArm64AtomSingleAddLo12 at h; step_opt h; step_opt h
  step_opt h; step_opt h; step_opt h
  rename_i hM; rw [matchLo12AddOps?_eq_some.mp hM]
  step_opt h; close_suffix

private theorem suffix_of_checkArm64AtomStandaloneReloc (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (r : RelocSite) (st st' : Arm64StepState)
    (remOps opsRest : List Op)
    (h : checkArm64AtomStandaloneReloc atom cc hints off r st remOps = some (st', opsRest)) :
    opsRest <:+ remOps := by
  unfold checkArm64AtomStandaloneReloc at h
  step_opt h; step_opt h; step_opt h; step_opt h
  exact suffix_of_stripArm64OpsPrefix _ _ _ ‹_›

private theorem suffix_of_checkArm64AtomLdstLo12 (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (st st' : Arm64StepState) (remOps opsRest : List Op)
    (h : checkArm64AtomLdstLo12 atom cc hints off st remOps = some (st', opsRest)) :
    opsRest <:+ remOps := by
  unfold checkArm64AtomLdstLo12 at h; step_opt h; step_opt h; step_opt h
  rename_i scale _ _
  cases hD : decodeLo12MemWord? scale (word32OfBytesLE atom.bytes off) 0#64 with
  | none => simp [hD] at h
  | some insn =>
      simp only [hD] at h
      cases insn with
      | ldr rw sz signed rt addr =>
          cases addr with
          | Offset rn _ =>
              step_opt h; step_opt h; step_opt h
              rename_i hM; rw [matchLo12LoadOps?_eq_some.mp hM]
              step_opt h; step_opt h; step_opt h
              exact suffix_cons_trans (suffix_cons_trans (suffix_cons_trans (suffix_cons_trans
                (suffix_cons_trans (suffix_of_matchArm64OpPrefix _ _ _ ‹_›)))))
          | _ => cases h
      | str sz rt addr =>
          cases addr with
          | Offset rn _ =>
              step_opt h; step_opt h; step_opt h
              rename_i hM; rw [matchLo12AddOps?_eq_some.mp hM]
              step_opt h
              cases rt with
              | xzr =>
                  step_opt h
                  exact suffix_cons_trans (suffix_cons_trans (suffix_cons_trans
                    (suffix_cons_trans (suffix_of_matchArm64OpPrefix _ _ _ ‹_›))))
              | gpr _ =>
                  step_opt h; step_opt h
                  cases sz <;> (
                    step_opt h
                    exact suffix_cons_trans (suffix_cons_trans (suffix_cons_trans
                      (suffix_cons_trans (suffix_of_matchArm64OpPrefix _ _ _ ‹_›)))))
              | sp => cases h
          | _ => cases h
      | _ => cases h

private theorem suffix_of_checkArm64AtomLdstLo12Ext (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (st st' : Arm64StepState) (remOps opsRest : List Op)
    (h : checkArm64AtomLdstLo12Ext atom cc hints off st remOps = some (st', opsRest)) :
    opsRest <:+ remOps := by
  unfold checkArm64AtomLdstLo12Ext at h; step_opt h; step_opt h; step_opt h
  split at h <;> (
    step_opt h; step_opt h; step_opt h; step_opt h; step_opt h
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    rcases h with ⟨os, hA, _, rfl⟩
    exact suffix_cons_trans (suffix_of_atomMatchOpsPrefix _ _ os hA))

private theorem suffix_of_checkArm64AtomAdrpGot (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (st st' : Arm64StepState) (remOps opsRest : List Op)
    (h : checkArm64AtomAdrpGot atom cc hints off st remOps = some (st', opsRest)) :
    opsRest <:+ remOps := by
  unfold checkArm64AtomAdrpGot at h
  step_opt h; step_opt h; step_opt h; step_opt h; step_opt h; step_opt h; close_suffix

private theorem suffix_of_checkArm64AtomGotPair (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (st st' : Arm64StepState) (remOps opsRest : List Op)
    (h : checkArm64AtomGotPair atom cc hints off st remOps = some (st', opsRest)) :
    opsRest <:+ remOps := by
  unfold checkArm64AtomGotPair at h
  step_opt h; step_opt h; step_opt h; step_opt h; step_opt h; close_suffix

private theorem suffix_of_checkArm64AtomGotLdr (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (st st' : Arm64StepState) (remOps opsRest : List Op)
    (h : checkArm64AtomGotLdr atom cc hints off st remOps = some (st', opsRest)) :
    opsRest <:+ remOps := by
  unfold checkArm64AtomGotLdr at h
  step_opt h; step_opt h; step_opt h; step_opt h; step_opt h
  rename_i hM; rw [matchGotLdrOps?_eq_some.mp hM]
  step_opt h; step_opt h; close_suffix

private theorem suffix_of_checkArm64AtomCall26Ops (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc) (hints : Arm64AtomHints)
    (off : Nat) (st st' : Arm64StepState) (remOps opsRest : List Op)
    (h : checkArm64AtomCall26Ops atom ccTable cc hints off st remOps = some (st', opsRest)) :
    opsRest <:+ remOps := by
  unfold checkArm64AtomCall26Ops at h
  step_opt h; step_opt h; step_opt h; step_opt h; step_opt h; step_opt h
  exact suffix_cons_trans (suffix_of_checkPreserveLow64Ops _ _ _ _ _ _ _ ‹_›)

private theorem suffix_of_checkArm64AtomSelfCallOpt (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc) (hints : Arm64AtomHints)
    (off : Nat) (insn : Instr) (st st' : Arm64StepState) (remOps opsRest : List Op)
    (h : checkArm64AtomSelfCallOpt atom ccTable cc hints off insn st remOps = some (st', opsRest)) :
    opsRest <:+ remOps := by
  unfold checkArm64AtomSelfCallOpt at h
  split at h
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    rcases h with ⟨_, _, _, rfl⟩; exact List.suffix_cons _ _
  · cases h

private theorem checkArm64AtomTailJump26_partition (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (isTailSym : SymId → Bool) (hints : Arm64AtomHints) (initFreeSlots : List Int)
    (off : Nat) (r : RelocSite) (st : Arm64StepState) (freeSlots : List Int)
    (remOps : List Op) (term : Term)
    (hNoGoFp : hints.goFpRedZone = false)
    (hHasAlloc : hasLocalAllocaChunk hints.chunks = true)
    (hTailEmpty : hints.tailAllocCallees = [])
    (hZeroStack : ∀ d ∈ hints.callees, d.stackNeed = 0)
    (hTerm : match term with | .tailCall sym _ _ => isTailSym sym = true | _ => True)
    (h : checkArm64AtomTailJump26 atom ccTable cc hints initFreeSlots off r st freeSlots remOps term = true) :
    checkArm64AtomTailJump26 atom ccTable cc (partitionTailAllocHints isTailSym hints)
      initFreeSlots off r st freeSlots remOps term = true := by
  unfold checkArm64AtomTailJump26 at h ⊢
  have hAllocFalse :
      checkArm64AtomTailJump26Alloc atom ccTable cc hints initFreeSlots off r st freeSlots remOps term = false := by
    unfold checkArm64AtomTailJump26Alloc
    simp only [hNoGoFp, Bool.false_eq_true, ↓reduceIte]
    cases remOps with
    | cons _ _ => rfl
    | nil => cases term <;> simp [hTailEmpty]
  simp only [hAllocFalse, Bool.false_eq_true, ↓reduceIte, hTailEmpty, List.isEmpty_nil,
    Bool.not_true] at h
  cases remOps with
  | cons _ _ => simp at h
  | nil =>
      cases term with
      | tailCall sym ccId argVars =>
          have hSymTail : isTailSym sym = true := hTerm
          simp only at h
          cases hFind : hints.callees.find? (fun c =>
              (c.sym == sym) && (c.ccId == ccId) && (c.target == r.target) && (c.addend == r.addend)) with
          | none => simp [hFind] at h
          | some desc =>
              simp only [hFind] at h
              cases hCc : ccTable.lookup ccId with
              | none => simp [hCc] at h
              | some calleeCc =>
                  simp only [hCc, hNoGoFp, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
                  have hZero : desc.stackNeed = 0 := hZeroStack desc (List.mem_of_find?_eq_some hFind)
                  have hFind' : (hints.callees.filter (fun d => isTailSym d.sym)).find? (fun c =>
                      (c.sym == sym) && (c.ccId == ccId) && (c.target == r.target) && (c.addend == r.addend)) =
                      some desc := by
                    rw [find?_filter_eq _ _ _ (fun c hc => by
                      simp only [Bool.and_eq_true, beq_iff_eq] at hc; rw [hc.1.1.1]; exact hSymTail)]
                    exact hFind
                  have hAllocTrue :
                      checkArm64AtomTailJump26Alloc atom ccTable cc (partitionTailAllocHints isTailSym hints)
                        initFreeSlots off r st freeSlots [] (.tailCall sym ccId argVars) = true := by
                    unfold checkArm64AtomTailJump26Alloc
                    simp only [partitionTailAllocHints, hNoGoFp, Bool.false_eq_true, ↓reduceIte,
                      hHasAlloc, Bool.true_and, hFind', hCc]
                    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, _h4⟩, ⟨_h5, h6⟩⟩, h7⟩, h8⟩, h9⟩, h10⟩
                    rw [hZero] at h6
                    simp only [Bool.and_eq_true, h1, h2, h3, h6, h7, h8, h9, h10, and_self]
                  simp only [hAllocTrue, ↓reduceIte]
      | _ => simp at h

private theorem checkArm64AtomCall26D64_partition_eq (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (isTailSym : SymId → Bool) (hints : Arm64AtomHints)
    (off : Nat) (st : Arm64StepState) (sym : SymId) (ccId : CallConvId) (argVars : List VarId)
    (hNotTail : !isTailSym sym = true) :
    checkArm64AtomCall26D64 atom ccTable cc (partitionTailAllocHints isTailSym hints) off st
      (.call sym ccId argVars) =
    checkArm64AtomCall26D64 atom ccTable cc hints off st (.call sym ccId argVars) := by
  unfold checkArm64AtomCall26D64
  cases relocSiteAt atom.relocs off with
  | none => rfl
  | some r =>
      dsimp only [partitionTailAllocHints]
      rw [find?_filter_eq _ _ _ (fun c hc => by
        simp only [Bool.and_eq_true, beq_iff_eq] at hc; rw [hc.1.1.1]; exact hNotTail)]
      rfl

private theorem checkArm64AtomCall26Ops_partition_eq (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (isTailSym : SymId → Bool) (hints : Arm64AtomHints)
    (off : Nat) (st : Arm64StepState) (remOps : List Op)
    (hOps : remOps.all (noTailCallOp isTailSym) = true) :
    checkArm64AtomCall26Ops atom ccTable cc (partitionTailAllocHints isTailSym hints) off st remOps =
    checkArm64AtomCall26Ops atom ccTable cc hints off st remOps := by
  cases remOps with
  | nil => rfl
  | cons op opsRest =>
      cases op with
      | call sym ccId argVars =>
          simp only [List.all_cons, noTailCallOp, Bool.and_eq_true] at hOps
          dsimp only [checkArm64AtomCall26Ops]
          rw [checkArm64AtomCall26D64_partition_eq atom ccTable cc isTailSym hints off st sym ccId argVars hOps.1]
          cases checkArm64AtomCall26D64 atom ccTable cc hints off st (.call sym ccId argVars) with
          | none => rfl
          | some stMid =>
              cases relocSiteAt atom.relocs off with
              | none => rfl
              | some r =>
                  dsimp only [partitionTailAllocHints]
                  rw [find?_filter_eq _ _ _ (fun c hc => by
                    simp only [Bool.and_eq_true, beq_iff_eq] at hc; rw [hc.1.1.1]; exact hOps.1)]
      | _ => rfl

private theorem checkArm64AtomSelfCallOpt_partition_eq (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (isTailSym : SymId → Bool) (hints : Arm64AtomHints)
    (off : Nat) (insn : Instr) (st : Arm64StepState) (remOps : List Op)
    (hOps : remOps.all (noTailCallOp isTailSym) = true) :
    checkArm64AtomSelfCallOpt atom ccTable cc (partitionTailAllocHints isTailSym hints) off insn st remOps =
    checkArm64AtomSelfCallOpt atom ccTable cc hints off insn st remOps := by
  cases insn <;> cases remOps <;> try rfl
  next disp op opsRest =>
    cases op with
    | call sym ccId argVars =>
        simp only [List.all_cons, noTailCallOp, Bool.and_eq_true] at hOps
        unfold checkArm64AtomSelfCallOpt checkArm64AtomSelfCall
        dsimp only [partitionTailAllocHints]
        rw [find?_filter_eq _ _ _ (fun c hc => by
          simp only [Bool.and_eq_true, beq_iff_eq] at hc; rw [hc.1.1.1]; exact hOps.1)]
        rfl
    | _ => rfl

private theorem checkArm64AtomBlockInsnsSlow_partition (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (isTailSym : SymId → Bool) (hints : Arm64AtomHints)
    (mcfg0 : MachCFG Instr) (initFreeSlots : List Int) (term : Term)
    (hNoGoFp : hints.goFpRedZone = false)
    (hHasAlloc : hasLocalAllocaChunk hints.chunks = true)
    (hTailEmpty : hints.tailAllocCallees = [])
    (hZeroStack : ∀ d ∈ hints.callees, d.stackNeed = 0)
    (hTerm : match term with | .tailCall sym _ _ => isTailSym sym = true | _ => True) :
    ∀ (count curOff : Nat) (st : Arm64StepState) (freeSlots : List Int)
      (d64Spills : List (Arm64Loc × Int)) (remOps : List Op),
      remOps.all (noTailCallOp isTailSym) = true →
      checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
        count curOff st freeSlots d64Spills remOps = true →
      checkArm64AtomBlockInsnsSlow atom ccTable cc (partitionTailAllocHints isTailSym hints)
        mcfg0 initFreeSlots term count curOff st freeSlots d64Spills remOps = true := by
  let hints' := partitionTailAllocHints isTailSym hints
  intro count
  induction count using Nat.strongRecOn with
  | ind count ihAll =>
  cases count with
  | zero => intro curOff st freeSlots d64Spills remOps _ h; exact h
  | succ n =>
      intro curOff st freeSlots d64Spills remOps hOps h
      change checkArm64AtomBlockInsnsSlow atom ccTable cc hints' mcfg0 initFreeSlots term
        (n + 1) curOff st freeSlots d64Spills remOps = true
      unfold checkArm64AtomBlockInsnsSlow at h ⊢
      cases hRel : relocSiteAt atom.relocs curOff with
      | some r =>
          simp only [hRel] at h ⊢
          by_cases hJmp : (r.kind == .jump26) = true
          · simp only [hJmp, ↓reduceIte, Bool.and_eq_true] at h ⊢
            exact ⟨h.1, checkArm64AtomTailJump26_partition atom ccTable cc isTailSym hints
              initFreeSlots curOff r st freeSlots remOps term hNoGoFp hHasAlloc hTailEmpty hZeroStack hTerm h.2⟩
          · have hJmpF : (r.kind == .jump26) = false := Bool.eq_false_iff.mpr hJmp
            simp only [hJmpF, Bool.false_eq_true, ↓reduceIte] at h ⊢
            by_cases hAdrp : (r.kind == .adrpHi21) = true
            · simp only [hAdrp, ↓reduceIte] at h ⊢
              have hJtEq : checkArm64AtomJumpTable atom cc hints' mcfg0 curOff st term =
                  checkArm64AtomJumpTable atom cc hints mcfg0 curOff st term := rfl
              change (if ((n == 5) && remOps.isEmpty &&
                  checkArm64AtomJumpTable atom cc hints' mcfg0 curOff st term) = true then _ else _) = true
              rw [hJtEq]
              split at h
              · rename_i hJt; rw [ite_eq_left hJt]; exact h
              · rename_i hNotJt
                rw [ite_eq_right hNotJt]
                cases hSingle : checkArm64AtomSingleAdrp atom cc hints curOff st remOps with
                | some res =>
                    have hSingle' : checkArm64AtomSingleAdrp atom cc hints' curOff st remOps = some res := hSingle
                    simp only [hSingle] at h; simp only [hSingle']
                    exact ihAll n (Nat.lt_succ_self n) (curOff + 4) res.1 freeSlots d64Spills res.2
                      (all_of_suffix (suffix_of_checkArm64AtomSingleAdrp atom cc hints curOff st res.1 remOps res.2 hSingle) hOps) h
                | none =>
                    have hSingle' : checkArm64AtomSingleAdrp atom cc hints' curOff st remOps = none := hSingle
                    simp only [hSingle] at h; simp only [hSingle']
                    cases n with
                    | zero => simp at h
                    | succ n' =>
                        cases remOps with
                        | nil => simp at h
                        | cons op opsRest =>
                            cases hAA : checkArm64AtomAdrpAdd atom cc hints curOff r st op with
                            | none => simp [hAA] at h
                            | some st' =>
                                have hAA' : checkArm64AtomAdrpAdd atom cc hints' curOff r st op = some st' := hAA
                                simp only [hAA] at h; simp only [hAA']
                                exact ihAll n' (by omega) (curOff + 8) st' freeSlots d64Spills opsRest
                                  (all_of_suffix (List.suffix_cons op opsRest) hOps) h
            · have hAdrpF : (r.kind == .adrpHi21) = false := Bool.eq_false_iff.mpr hAdrp
              simp only [hAdrpF, Bool.false_eq_true, ↓reduceIte] at h ⊢
              by_cases hAddLo : (r.kind == .addLo12) = true
              · simp only [hAddLo, ↓reduceIte] at h ⊢
                cases hS : checkArm64AtomSingleAddLo12 atom cc hints curOff st remOps with
                | some res =>
                    have hS' : checkArm64AtomSingleAddLo12 atom cc hints' curOff st remOps = some res := hS
                    simp only [hS] at h; simp only [hS']
                    exact ihAll n (Nat.lt_succ_self n) (curOff + 4) res.1 freeSlots d64Spills res.2
                      (all_of_suffix (suffix_of_checkArm64AtomSingleAddLo12 atom cc hints curOff st res.1 remOps res.2 hS) hOps) h
                | none =>
                    have hS' : checkArm64AtomSingleAddLo12 atom cc hints' curOff st remOps = none := hS
                    simp only [hS] at h; simp only [hS']
                    cases hSt : checkArm64AtomStandaloneReloc atom cc hints curOff r st remOps with
                    | none => simp [hSt] at h
                    | some res =>
                        have hSt' : checkArm64AtomStandaloneReloc atom cc hints' curOff r st remOps = some res := hSt
                        simp only [hSt] at h; simp only [hSt']
                        exact ihAll n (Nat.lt_succ_self n) (curOff + 4) res.1 freeSlots d64Spills res.2
                          (all_of_suffix (suffix_of_checkArm64AtomStandaloneReloc atom cc hints curOff r st res.1 remOps res.2 hSt) hOps) h
              · have hAddLoF : (r.kind == .addLo12) = false := Bool.eq_false_iff.mpr hAddLo
                simp only [hAddLoF, Bool.false_eq_true, ↓reduceIte] at h ⊢
                by_cases hLdst : (lo12RelocScale? r.kind).isSome = true
                · simp only [hLdst, ↓reduceIte] at h ⊢
                  cases hL : checkArm64AtomLdstLo12 atom cc hints curOff st remOps with
                  | some res =>
                      have hL' : checkArm64AtomLdstLo12 atom cc hints' curOff st remOps = some res := hL
                      simp only [hL] at h; simp only [hL']
                      exact ihAll n (Nat.lt_succ_self n) (curOff + 4) res.1 freeSlots d64Spills res.2
                        (all_of_suffix (suffix_of_checkArm64AtomLdstLo12 atom cc hints curOff st res.1 remOps res.2 hL) hOps) h
                  | none =>
                      have hL' : checkArm64AtomLdstLo12 atom cc hints' curOff st remOps = none := hL
                      simp only [hL] at h; simp only [hL']
                      cases hE : checkArm64AtomLdstLo12Ext atom cc hints curOff st remOps with
                      | some res =>
                          have hE' : checkArm64AtomLdstLo12Ext atom cc hints' curOff st remOps = some res := hE
                          simp only [hE] at h; simp only [hE']
                          exact ihAll n (Nat.lt_succ_self n) (curOff + 4) res.1 freeSlots d64Spills res.2
                            (all_of_suffix (suffix_of_checkArm64AtomLdstLo12Ext atom cc hints curOff st res.1 remOps res.2 hE) hOps) h
                      | none =>
                          have hE' : checkArm64AtomLdstLo12Ext atom cc hints' curOff st remOps = none := hE
                          simp only [hE] at h; simp only [hE']
                          cases hSt : checkArm64AtomStandaloneReloc atom cc hints curOff r st remOps with
                          | none => simp [hSt] at h
                          | some res =>
                              have hSt' : checkArm64AtomStandaloneReloc atom cc hints' curOff r st remOps = some res := hSt
                              simp only [hSt] at h; simp only [hSt']
                              exact ihAll n (Nat.lt_succ_self n) (curOff + 4) res.1 freeSlots d64Spills res.2
                                (all_of_suffix (suffix_of_checkArm64AtomStandaloneReloc atom cc hints curOff r st res.1 remOps res.2 hSt) hOps) h
                · have hLdstF : (lo12RelocScale? r.kind).isSome = false := Bool.eq_false_iff.mpr hLdst
                  simp only [hLdstF, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  by_cases hGotP : (r.kind == .adrGotPage) = true
                  · simp only [hGotP, ↓reduceIte] at h ⊢
                    cases hG : checkArm64AtomAdrpGot atom cc hints curOff st remOps with
                    | some res =>
                        have hG' : checkArm64AtomAdrpGot atom cc hints' curOff st remOps = some res := hG
                        simp only [hG] at h; simp only [hG']
                        exact ihAll n (Nat.lt_succ_self n) (curOff + 4) res.1 freeSlots d64Spills res.2
                          (all_of_suffix (suffix_of_checkArm64AtomAdrpGot atom cc hints curOff st res.1 remOps res.2 hG) hOps) h
                    | none =>
                        have hG' : checkArm64AtomAdrpGot atom cc hints' curOff st remOps = none := hG
                        simp only [hG] at h; simp only [hG']
                        cases hS : checkArm64AtomSingleAdrp atom cc hints curOff st remOps with
                        | some res =>
                            have hS' : checkArm64AtomSingleAdrp atom cc hints' curOff st remOps = some res := hS
                            simp only [hS] at h; simp only [hS']
                            exact ihAll n (Nat.lt_succ_self n) (curOff + 4) res.1 freeSlots d64Spills res.2
                              (all_of_suffix (suffix_of_checkArm64AtomSingleAdrp atom cc hints curOff st res.1 remOps res.2 hS) hOps) h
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
                                    exact ihAll n' (by omega) (curOff + 8) res.1 freeSlots d64Spills res.2
                                      (all_of_suffix (suffix_of_checkArm64AtomGotPair atom cc hints curOff st res.1 remOps res.2 hGp) hOps) h
                  · have hGotPF : (r.kind == .adrGotPage) = false := Bool.eq_false_iff.mpr hGotP
                    simp only [hGotPF, Bool.false_eq_true, ↓reduceIte] at h ⊢
                    by_cases hGotL : (r.kind == .ld64GotLo12Nc) = true
                    · simp only [hGotL, ↓reduceIte] at h ⊢
                      cases hG : checkArm64AtomGotLdr atom cc hints curOff st remOps with
                      | some res =>
                          have hG' : checkArm64AtomGotLdr atom cc hints' curOff st remOps = some res := hG
                          simp only [hG] at h; simp only [hG']
                          exact ihAll n (Nat.lt_succ_self n) (curOff + 4) res.1 freeSlots d64Spills res.2
                            (all_of_suffix (suffix_of_checkArm64AtomGotLdr atom cc hints curOff st res.1 remOps res.2 hG) hOps) h
                      | none =>
                          have hG' : checkArm64AtomGotLdr atom cc hints' curOff st remOps = none := hG
                          simp only [hG] at h; simp only [hG']
                          cases hE : checkArm64AtomLdstLo12Ext atom cc hints curOff st remOps with
                          | none => simp [hE] at h
                          | some res =>
                              have hE' : checkArm64AtomLdstLo12Ext atom cc hints' curOff st remOps = some res := hE
                              simp only [hE] at h; simp only [hE']
                              exact ihAll n (Nat.lt_succ_self n) (curOff + 4) res.1 freeSlots d64Spills res.2
                                (all_of_suffix (suffix_of_checkArm64AtomLdstLo12Ext atom cc hints curOff st res.1 remOps res.2 hE) hOps) h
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
                                    exact ihAll n' (by omega) (curOff + 16) st' freeSlots d64Spills opsRest
                                      (all_of_suffix (List.suffix_cons op opsRest) hOps) h
                      · have hTlsDF : (r.kind == .tlsdescAdrPage21) = false := Bool.eq_false_iff.mpr hTlsD
                        simp only [hTlsDF, Bool.false_eq_true, ↓reduceIte] at h ⊢
                        rw [checkArm64AtomCall26Ops_partition_eq atom ccTable cc isTailSym hints curOff st remOps hOps]
                        cases hCall : checkArm64AtomCall26Ops atom ccTable cc hints curOff st remOps with
                        | none => simp [hCall] at h
                        | some res =>
                            simp only [hCall] at h ⊢
                            exact ihAll n (Nat.lt_succ_self n) (curOff + 4) res.1 freeSlots d64Spills res.2
                              (all_of_suffix (suffix_of_checkArm64AtomCall26Ops atom ccTable cc hints curOff st res.1 remOps res.2 hCall) hOps) h
      | none =>
          simp only [hRel] at h ⊢
          by_cases hB : decide (curOff % 4 = 0 ∧ curOff + 4 ≤ atom.bytes.length) = true
          · simp only [hB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases hDec : _root_.Arm64.decode (word32OfBytesLE atom.bytes curOff) with
            | none => simp [hDec] at h
            | some insn =>
                simp only [hDec] at h ⊢
                by_cases hSvcB : ((insn == .system false 0#16) &&
                    (word32OfBytesLE atom.bytes curOff != AtomSep.svc0InstrWord)) = true
                · simp [hSvcB] at h
                · have hSvcBF : ((insn == .system false 0#16) &&
                      (word32OfBytesLE atom.bytes curOff != AtomSep.svc0InstrWord)) = false :=
                    Bool.eq_false_iff.mpr hSvcB
                  simp only [hSvcBF, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  have hTbEq : checkArm64AtomTailBr ccTable cc hints' curOff insn st remOps term =
                      checkArm64AtomTailBr ccTable cc hints curOff insn st remOps term := rfl
                  by_cases hTb : ((n == 0) && checkArm64AtomTailBr ccTable cc hints curOff insn st remOps term) = true
                  · have hTb' : ((n == 0) && checkArm64AtomTailBr ccTable cc hints' curOff insn st remOps term) = true := by
                      rw [hTbEq]; exact hTb
                    simp only [hTb, ↓reduceIte] at h; simpa only [hTb', ↓reduceIte] using h
                  · have hTbF : ((n == 0) && checkArm64AtomTailBr ccTable cc hints curOff insn st remOps term) = false :=
                      Bool.eq_false_iff.mpr hTb
                    have hTbF' : ((n == 0) && checkArm64AtomTailBr ccTable cc hints' curOff insn st remOps term) = false := by
                      rw [hTbEq]; exact hTbF
                    simp only [hTbF, Bool.false_eq_true, ↓reduceIte] at h
                    simp only [hTbF', Bool.false_eq_true, ↓reduceIte]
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
                      simp only [hSw, ↓reduceIte] at h; simp only [hSw', ↓reduceIte]; exact h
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
                      by_cases hTm : ((n == 0) &&
                          checkArm64Term cc mcfg0
                            (fun b => (Option.map Arm64AtomBlockHint.entryLocs hints.blocks[b]?).getD [])
                            (fun b => (Option.map Arm64AtomBlockHint.spOff hints.blocks[b]?).getD 0)
                            (fun b => (Option.map Arm64AtomBlockHint.saved hints.blocks[b]?).getD [])
                            (fun b => (Option.map Arm64AtomBlockHint.retState hints.blocks[b]?).getD .inReg)
                            (BitVec.ofNat 64 curOff) insn st remOps term) = true
                      · have hTm' : ((n == 0) &&
                            checkArm64Term cc mcfg0
                              (fun b => (Option.map Arm64AtomBlockHint.entryLocs hints'.blocks[b]?).getD [])
                              (fun b => (Option.map Arm64AtomBlockHint.spOff hints'.blocks[b]?).getD 0)
                              (fun b => (Option.map Arm64AtomBlockHint.saved hints'.blocks[b]?).getD [])
                              (fun b => (Option.map Arm64AtomBlockHint.retState hints'.blocks[b]?).getD .inReg)
                              (BitVec.ofNat 64 curOff) insn st remOps term) = true := hTm
                        simp only [hTm, ↓reduceIte] at h; simp only [hTm', ↓reduceIte]; exact h
                      · have hTmF : ((n == 0) &&
                            checkArm64Term cc mcfg0
                              (fun b => (Option.map Arm64AtomBlockHint.entryLocs hints.blocks[b]?).getD [])
                              (fun b => (Option.map Arm64AtomBlockHint.spOff hints.blocks[b]?).getD 0)
                              (fun b => (Option.map Arm64AtomBlockHint.saved hints.blocks[b]?).getD [])
                              (fun b => (Option.map Arm64AtomBlockHint.retState hints.blocks[b]?).getD .inReg)
                              (BitVec.ofNat 64 curOff) insn st remOps term) = false := Bool.eq_false_iff.mpr hTm
                        have hTmF' : ((n == 0) &&
                            checkArm64Term cc mcfg0
                              (fun b => (Option.map Arm64AtomBlockHint.entryLocs hints'.blocks[b]?).getD [])
                              (fun b => (Option.map Arm64AtomBlockHint.spOff hints'.blocks[b]?).getD 0)
                              (fun b => (Option.map Arm64AtomBlockHint.saved hints'.blocks[b]?).getD [])
                              (fun b => (Option.map Arm64AtomBlockHint.retState hints'.blocks[b]?).getD .inReg)
                              (BitVec.ofNat 64 curOff) insn st remOps term) = false := hTmF
                        simp only [hTmF, Bool.false_eq_true, ↓reduceIte] at h
                        simp only [hTmF', Bool.false_eq_true, ↓reduceIte]
                        have hScEq := checkArm64AtomSelfCallOpt_partition_eq atom ccTable cc isTailSym
                          hints curOff insn st remOps hOps
                        cases hSc : checkArm64AtomSelfCallOpt atom ccTable cc hints curOff insn st remOps with
                        | some res =>
                            have hSc' : checkArm64AtomSelfCallOpt atom ccTable cc hints' curOff insn st remOps = some res := by
                              rw [hScEq]; exact hSc
                            simp only [hSc] at h; simp only [hSc']
                            exact ihAll n (Nat.lt_succ_self n) (curOff + 4) res.1 freeSlots d64Spills res.2
                              (all_of_suffix (suffix_of_checkArm64AtomSelfCallOpt atom ccTable cc hints curOff insn st res.1 remOps res.2 hSc) hOps) h
                        | none =>
                            have hSc' : checkArm64AtomSelfCallOpt atom ccTable cc hints' curOff insn st remOps = none := by
                              rw [hScEq]; exact hSc
                            simp only [hSc] at h; simp only [hSc']
                            have hTailD64 :
                                ∀ (opsCur : List Op),
                                  opsCur.all (noTailCallOp isTailSym) = true →
                                  (match checkArm64AtomStackProbeSlow atom cc
                                      (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
                                      curOff insn st opsCur with
                                   | some (st', opsRest) =>
                                       match (generalizing := false) n with
                                       | n' + 4 =>
                                           checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                             n' (curOff + 20) st' freeSlots d64Spills opsRest
                                       | _ => false
                                   | none =>
                                    match (if (!d64Spills.isEmpty || hints.blocks.any fun b => !b.d64Spills.isEmpty) then
                                      match checkArm64AtomD64Prologue insn st freeSlots d64Spills with
                                      | some res => some res
                                      | none => checkArm64AtomD64Epilogue cc insn st freeSlots d64Spills
                                    else
                                      match checkArm64AtomStpD64Spill insn st freeSlots with
                                      | some (st', fs') => some (st', fs', d64Spills)
                                      | none =>
                                          match checkArm64AtomLdpD64Reload insn st freeSlots with
                                          | some (st', fs') => some (st', fs', d64Spills)
                                          | none =>
                                              match checkArm64AtomD64Prologue insn st freeSlots d64Spills with
                                              | some res => some res
                                              | none => checkArm64AtomD64Epilogue cc insn st freeSlots d64Spills) with
                                  | some (st', fs', d64') =>
                                      checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                        n (curOff + 4) st' fs' d64' opsCur
                                  | none =>
                                      match checkArm64AtomGoMultiInsn atom cc curOff n insn st freeSlots with
                                      | some (extra, st', fs') =>
                                          match (generalizing := false) extra, n with
                                          | 1, n' + 1 =>
                                              checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                                n' (curOff + 8) st' fs' d64Spills opsCur
                                          | 2, n' + 2 =>
                                              checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                                n' (curOff + 12) st' fs' d64Spills opsCur
                                          | 3, n' + 3 =>
                                              checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                                n' (curOff + 16) st' fs' d64Spills opsCur
                                          | 4, n' + 4 =>
                                              checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                                n' (curOff + 20) st' fs' d64Spills opsCur
                                          | _, _ => false
                                      | none =>
                                          match checkArm64AtomNoRelocStep cc
                                              (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
                                              insn st freeSlots opsCur with
                                          | some (st', fs', opsRest) =>
                                              checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                                n (curOff + 4) st' fs' d64Spills opsRest
                                          | none =>
                                              match checkArm64AtomMixedStep cc
                                                  (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
                                                  insn st freeSlots opsCur with
                                              | some (st', fs', opsRest) =>
                                                  checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                                    n (curOff + 4) st' fs' d64Spills opsRest
                                              | none =>
                                                  match checkArm64FramePtrSetup cc insn st [] with
                                                  | some st' =>
                                                      checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                                        n (curOff + 4) st' freeSlots d64Spills opsCur
                                                  | none =>
                                                      match checkArm64AtomGoFramePtrSetup cc insn st with
                                                      | some st' =>
                                                          checkArm64AtomBlockInsnsSlow atom ccTable cc hints mcfg0 initFreeSlots term
                                                            n (curOff + 4) st' freeSlots d64Spills opsCur
                                                      | none => false) = true →
                                  (match checkArm64AtomStackProbeSlow atom cc
                                      (some (frameChunksLocalBaseOffAt hints'.frameBaseOff hints'.chunks))
                                      curOff insn st opsCur with
                                   | some (st', opsRest) =>
                                       match (generalizing := false) n with
                                       | n' + 4 =>
                                           checkArm64AtomBlockInsnsSlow atom ccTable cc hints' mcfg0 initFreeSlots term
                                             n' (curOff + 20) st' freeSlots d64Spills opsRest
                                       | _ => false
                                   | none =>
                                    match (if (!d64Spills.isEmpty || hints'.blocks.any fun b => !b.d64Spills.isEmpty) then
                                      match checkArm64AtomD64Prologue insn st freeSlots d64Spills with
                                      | some res => some res
                                      | none => checkArm64AtomD64Epilogue cc insn st freeSlots d64Spills
                                    else
                                      match checkArm64AtomStpD64Spill insn st freeSlots with
                                      | some (st', fs') => some (st', fs', d64Spills)
                                      | none =>
                                          match checkArm64AtomLdpD64Reload insn st freeSlots with
                                          | some (st', fs') => some (st', fs', d64Spills)
                                          | none =>
                                              match checkArm64AtomD64Prologue insn st freeSlots d64Spills with
                                              | some res => some res
                                              | none => checkArm64AtomD64Epilogue cc insn st freeSlots d64Spills) with
                                  | some (st', fs', d64') =>
                                      checkArm64AtomBlockInsnsSlow atom ccTable cc hints' mcfg0 initFreeSlots term
                                        n (curOff + 4) st' fs' d64' opsCur
                                  | none =>
                                      match checkArm64AtomGoMultiInsn atom cc curOff n insn st freeSlots with
                                      | some (extra, st', fs') =>
                                          match (generalizing := false) extra, n with
                                          | 1, n' + 1 =>
                                              checkArm64AtomBlockInsnsSlow atom ccTable cc hints' mcfg0 initFreeSlots term
                                                n' (curOff + 8) st' fs' d64Spills opsCur
                                          | 2, n' + 2 =>
                                              checkArm64AtomBlockInsnsSlow atom ccTable cc hints' mcfg0 initFreeSlots term
                                                n' (curOff + 12) st' fs' d64Spills opsCur
                                          | 3, n' + 3 =>
                                              checkArm64AtomBlockInsnsSlow atom ccTable cc hints' mcfg0 initFreeSlots term
                                                n' (curOff + 16) st' fs' d64Spills opsCur
                                          | 4, n' + 4 =>
                                              checkArm64AtomBlockInsnsSlow atom ccTable cc hints' mcfg0 initFreeSlots term
                                                n' (curOff + 20) st' fs' d64Spills opsCur
                                          | _, _ => false
                                      | none =>
                                          match checkArm64AtomNoRelocStep cc
                                              (some (frameChunksLocalBaseOffAt hints'.frameBaseOff hints'.chunks))
                                              insn st freeSlots opsCur with
                                          | some (st', fs', opsRest) =>
                                              checkArm64AtomBlockInsnsSlow atom ccTable cc hints' mcfg0 initFreeSlots term
                                                n (curOff + 4) st' fs' d64Spills opsRest
                                          | none =>
                                              match checkArm64AtomMixedStep cc
                                                  (some (frameChunksLocalBaseOffAt hints'.frameBaseOff hints'.chunks))
                                                  insn st freeSlots opsCur with
                                              | some (st', fs', opsRest) =>
                                                  checkArm64AtomBlockInsnsSlow atom ccTable cc hints' mcfg0 initFreeSlots term
                                                    n (curOff + 4) st' fs' d64Spills opsRest
                                              | none =>
                                                  match checkArm64FramePtrSetup cc insn st [] with
                                                  | some st' =>
                                                      checkArm64AtomBlockInsnsSlow atom ccTable cc hints' mcfg0 initFreeSlots term
                                                        n (curOff + 4) st' freeSlots d64Spills opsCur
                                                  | none =>
                                                      match checkArm64AtomGoFramePtrSetup cc insn st with
                                                      | some st' =>
                                                          checkArm64AtomBlockInsnsSlow atom ccTable cc hints' mcfg0 initFreeSlots term
                                                            n (curOff + 4) st' freeSlots d64Spills opsCur
                                                      | none => false) = true := by
                              intro opsCur hOpsCur hCur
                              cases hPr : checkArm64AtomStackProbeSlow atom cc
                                  (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
                                  curOff insn st opsCur with
                              | some res =>
                                  rcases res with ⟨st', opsRest⟩
                                  have hPr' : checkArm64AtomStackProbeSlow atom cc
                                      (some (frameChunksLocalBaseOffAt hints'.frameBaseOff hints'.chunks))
                                      curOff insn st opsCur = some (st', opsRest) := hPr
                                  simp only [hPr] at hCur; simp only [hPr']
                                  have hOpsSub : ∀ o ∈ opsRest, o ∈ opsCur := by
                                    unfold checkArm64AtomStackProbeSlow at hPr
                                    cases insn <;> try (simp at hPr)
                                    rename_i w0 op0 rd0 rn0 totalPages shift0
                                    cases w0 <;> cases op0 <;> cases rd0 <;> cases rn0 <;> cases shift0 <;>
                                      try (simp at hPr)
                                    exact (checkArm64StackProbeLoopWords_props hPr.2).1
                                  have hOpsRest : opsRest.all (noTailCallOp isTailSym) = true :=
                                    List.all_eq_true.mpr fun o ho => List.all_eq_true.mp hOpsCur o (hOpsSub o ho)
                                  cases n with
                                  | zero => cases hCur
                                  | succ n1 =>
                                  cases n1 with
                                  | zero => cases hCur
                                  | succ n2 =>
                                  cases n2 with
                                  | zero => cases hCur
                                  | succ n3 =>
                                  cases n3 with
                                  | zero => cases hCur
                                  | succ n' =>
                                      exact ihAll n' (by omega) (curOff + 20) st' freeSlots d64Spills opsRest hOpsRest hCur
                              | none =>
                              have hPr' : checkArm64AtomStackProbeSlow atom cc
                                  (some (frameChunksLocalBaseOffAt hints'.frameBaseOff hints'.chunks))
                                  curOff insn st opsCur = none := hPr
                              simp only [hPr] at hCur; simp only [hPr']
                              cases hD64 : (if (!d64Spills.isEmpty || hints.blocks.any fun b => !b.d64Spills.isEmpty) then
                                  match checkArm64AtomD64Prologue insn st freeSlots d64Spills with
                                  | some res => some res
                                  | none => checkArm64AtomD64Epilogue cc insn st freeSlots d64Spills
                                else
                                  match checkArm64AtomStpD64Spill insn st freeSlots with
                                  | some (st', fs') => some (st', fs', d64Spills)
                                  | none =>
                                      match checkArm64AtomLdpD64Reload insn st freeSlots with
                                      | some (st', fs') => some (st', fs', d64Spills)
                                      | none =>
                                          match checkArm64AtomD64Prologue insn st freeSlots d64Spills with
                                          | some res => some res
                                          | none => checkArm64AtomD64Epilogue cc insn st freeSlots d64Spills) with
                              | some res =>
                                  rcases res with ⟨st', fs', d64'⟩
                                  have hD64' : (if (!d64Spills.isEmpty || hints'.blocks.any fun b => !b.d64Spills.isEmpty) then
                                      match checkArm64AtomD64Prologue insn st freeSlots d64Spills with
                                      | some res => some res
                                      | none => checkArm64AtomD64Epilogue cc insn st freeSlots d64Spills
                                    else
                                      match checkArm64AtomStpD64Spill insn st freeSlots with
                                      | some (st', fs') => some (st', fs', d64Spills)
                                      | none =>
                                          match checkArm64AtomLdpD64Reload insn st freeSlots with
                                          | some (st', fs') => some (st', fs', d64Spills)
                                          | none =>
                                              match checkArm64AtomD64Prologue insn st freeSlots d64Spills with
                                              | some res => some res
                                              | none => checkArm64AtomD64Epilogue cc insn st freeSlots d64Spills) =
                                      some (st', fs', d64') := hD64
                                  simp only [hD64] at hCur; simp only [hD64']
                                  exact ihAll n (Nat.lt_succ_self n) (curOff + 4) st' fs' d64' opsCur hOpsCur hCur
                              | none =>
                                  have hD64' : (if (!d64Spills.isEmpty || hints'.blocks.any fun b => !b.d64Spills.isEmpty) then
                                      match checkArm64AtomD64Prologue insn st freeSlots d64Spills with
                                      | some res => some res
                                      | none => checkArm64AtomD64Epilogue cc insn st freeSlots d64Spills
                                    else
                                      match checkArm64AtomStpD64Spill insn st freeSlots with
                                      | some (st', fs') => some (st', fs', d64Spills)
                                      | none =>
                                          match checkArm64AtomLdpD64Reload insn st freeSlots with
                                          | some (st', fs') => some (st', fs', d64Spills)
                                          | none =>
                                              match checkArm64AtomD64Prologue insn st freeSlots d64Spills with
                                              | some res => some res
                                              | none => checkArm64AtomD64Epilogue cc insn st freeSlots d64Spills) =
                                      none := hD64
                                  simp only [hD64] at hCur; simp only [hD64']
                                  cases hGo : checkArm64AtomGoMultiInsn atom cc curOff n insn st freeSlots with
                                  | some res =>
                                      rcases res with ⟨extra, st', fs'⟩
                                      simp only [hGo] at hCur ⊢
                                      cases extra with
                                      | zero => cases hCur
                                      | succ e1 =>
                                      cases e1 with
                                      | zero =>
                                          cases n with
                                          | zero => cases hCur
                                          | succ n' => exact ihAll n' (by omega) (curOff + 8) st' fs' d64Spills opsCur hOpsCur hCur
                                      | succ e2 =>
                                      cases e2 with
                                      | zero =>
                                          cases n with
                                          | zero => cases hCur
                                          | succ n1 =>
                                          cases n1 with
                                          | zero => cases hCur
                                          | succ n' => exact ihAll n' (by omega) (curOff + 12) st' fs' d64Spills opsCur hOpsCur hCur
                                      | succ e3 =>
                                      cases e3 with
                                      | zero =>
                                          cases n with
                                          | zero => cases hCur
                                          | succ n1 =>
                                          cases n1 with
                                          | zero => cases hCur
                                          | succ n2 =>
                                          cases n2 with
                                          | zero => cases hCur
                                          | succ n' => exact ihAll n' (by omega) (curOff + 16) st' fs' d64Spills opsCur hOpsCur hCur
                                      | succ e4 =>
                                      cases e4 with
                                      | zero =>
                                          cases n with
                                          | zero => cases hCur
                                          | succ n1 =>
                                          cases n1 with
                                          | zero => cases hCur
                                          | succ n2 =>
                                          cases n2 with
                                          | zero => cases hCur
                                          | succ n3 =>
                                          cases n3 with
                                          | zero => cases hCur
                                          | succ n' => exact ihAll n' (by omega) (curOff + 20) st' fs' d64Spills opsCur hOpsCur hCur
                                      | succ _ => cases hCur
                                  | none =>
                                      simp only [hGo] at hCur ⊢
                                      cases hNR : checkArm64AtomNoRelocStep cc
                                          (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
                                          insn st freeSlots opsCur with
                                      | some res =>
                                          rcases res with ⟨st', fs', opsRest⟩
                                          have hNR' : checkArm64AtomNoRelocStep cc
                                              (some (frameChunksLocalBaseOffAt hints'.frameBaseOff hints'.chunks))
                                              insn st freeSlots opsCur = some (st', fs', opsRest) := hNR
                                          simp only [hNR] at hCur; simp only [hNR']
                                          exact ihAll n (Nat.lt_succ_self n) (curOff + 4) st' fs' d64Spills opsRest
                                            (all_of_suffix (suffix_of_checkArm64AtomNoRelocStep cc _ insn st st' freeSlots fs' opsCur opsRest hNR) hOpsCur) hCur
                                      | none =>
                                          have hNR' : checkArm64AtomNoRelocStep cc
                                              (some (frameChunksLocalBaseOffAt hints'.frameBaseOff hints'.chunks))
                                              insn st freeSlots opsCur = none := hNR
                                          simp only [hNR] at hCur; simp only [hNR']
                                          cases hMx : checkArm64AtomMixedStep cc
                                              (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
                                              insn st freeSlots opsCur with
                                          | some res =>
                                              rcases res with ⟨st', fs', opsRest⟩
                                              have hMx' : checkArm64AtomMixedStep cc
                                                  (some (frameChunksLocalBaseOffAt hints'.frameBaseOff hints'.chunks))
                                                  insn st freeSlots opsCur = some (st', fs', opsRest) := hMx
                                              simp only [hMx] at hCur; simp only [hMx']
                                              exact ihAll n (Nat.lt_succ_self n) (curOff + 4) st' fs' d64Spills opsRest
                                                (all_of_suffix (suffix_of_checkArm64AtomMixedStep cc _ insn st st' freeSlots fs' opsCur opsRest hMx) hOpsCur) hCur
                                          | none =>
                                              have hMx' : checkArm64AtomMixedStep cc
                                                  (some (frameChunksLocalBaseOffAt hints'.frameBaseOff hints'.chunks))
                                                  insn st freeSlots opsCur = none := hMx
                                              simp only [hMx] at hCur; simp only [hMx']
                                              cases hFp : checkArm64FramePtrSetup cc insn st [] with
                                              | some st' =>
                                                  simp only [hFp] at hCur ⊢
                                                  exact ihAll n (Nat.lt_succ_self n) (curOff + 4) st' freeSlots d64Spills opsCur hOpsCur hCur
                                              | none =>
                                                  simp only [hFp] at hCur ⊢
                                                  cases hGFp : checkArm64AtomGoFramePtrSetup cc insn st with
                                                  | none => simp [hGFp] at hCur
                                                  | some st' =>
                                                      simp only [hGFp] at hCur ⊢
                                                      exact ihAll n (Nat.lt_succ_self n) (curOff + 4) st' freeSlots d64Spills opsCur hOpsCur hCur
                            cases remOps with
                            | nil =>
                                simp only [checkArm64AtomBlrOrSelfAdr] at h ⊢
                                exact hTailD64 [] hOps h
                            | cons op opsRest =>
                                simp only [checkArm64AtomBlrOrSelfAdr] at h ⊢
                                cases hBlr : checkArm64AtomBlr ccTable cc hints curOff insn st op with
                                | some st1 =>
                                    have hBlr' : checkArm64AtomBlr ccTable cc hints' curOff insn st op = some st1 := hBlr
                                    simp only [hBlr] at h; simp only [hBlr']
                                    exact ihAll n (Nat.lt_succ_self n) (curOff + 4) st1 freeSlots d64Spills opsRest
                                      (all_of_suffix (List.suffix_cons op opsRest) hOps) h
                                | none =>
                                    have hBlr' : checkArm64AtomBlr ccTable cc hints' curOff insn st op = none := hBlr
                                    simp only [hBlr] at h; simp only [hBlr']
                                    cases hAdr : checkArm64AtomSelfAdr atom cc hints curOff insn st op with
                                    | some st1 =>
                                        have hAdr' : checkArm64AtomSelfAdr atom cc hints' curOff insn st op = some st1 := hAdr
                                        simp only [hAdr] at h; simp only [hAdr']
                                        exact ihAll n (Nat.lt_succ_self n) (curOff + 4) st1 freeSlots d64Spills opsRest
                                          (all_of_suffix (List.suffix_cons op opsRest) hOps) h
                                    | none =>
                                        have hAdr' : checkArm64AtomSelfAdr atom cc hints' curOff insn st op = none := hAdr
                                        simp only [hAdr] at h; simp only [hAdr']
                                        exact hTailD64 (op :: opsRest) hOps h
          · have hBF : decide (curOff % 4 = 0 ∧ curOff + 4 ≤ atom.bytes.length) = false :=
              Bool.eq_false_iff.mpr hB
            simp [hBF] at h

private theorem checkArm64AtomBlocksAux_partition (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (isTailSym : SymId → Bool) (hints : Arm64AtomHints)
    (mcfg0 : MachCFG Instr) (initFreeSlots : List Int)
    (hNoGoFp : hints.goFpRedZone = false)
    (hHasAlloc : hasLocalAllocaChunk hints.chunks = true)
    (hTailEmpty : hints.tailAllocCallees = [])
    (hZeroStack : ∀ d ∈ hints.callees, d.stackNeed = 0) :
    ∀ (hs : List Arm64AtomBlockHint) (bs : List V4Block),
      bs.all (fun b => b.ops.all (noTailCallOp isTailSym)) = true →
      bs.all (fun b => match b.term with | .tailCall sym _ _ => isTailSym sym | _ => true) = true →
      checkArm64AtomBlocksAux atom ccTable cc hints mcfg0 initFreeSlots hs bs = true →
      checkArm64AtomBlocksAux atom ccTable cc (partitionTailAllocHints isTailSym hints)
        mcfg0 initFreeSlots hs bs = true
  | [], [], _, _, _ => rfl
  | h :: hs, b :: bs, hOps, hTerms, hChk => by
      simp only [List.all_cons, Bool.and_eq_true] at hOps hTerms
      simp only [checkArm64AtomBlocksAux, Bool.and_eq_true] at hChk ⊢
      refine ⟨?_, checkArm64AtomBlocksAux_partition atom ccTable cc isTailSym hints mcfg0 initFreeSlots
        hNoGoFp hHasAlloc hTailEmpty hZeroStack hs bs hOps.2 hTerms.2 hChk.2⟩
      unfold checkArm64AtomBlock at hChk ⊢
      cases hD : h.dead with
      | true => simpa only [hD, ↓reduceIte] using hChk.1
      | false =>
          have h1 := hChk.1
          simp only [hD, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
          cases hS : h.stop with
          | true => simp only [hS, ↓reduceIte] at h1; cases h1
          | false =>
              simp only [hS, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
              cases hU : checkArm64AtomUndefLocs cc h.undefLocs
                  { locMap := h.entryLocs, spOffset := h.spOff, savedMap := h.saved,
                    retState := h.retState, spills := hints.spills } b.ops with
              | none => simp [hU] at h1
              | some uRes =>
                  have hU' : checkArm64AtomUndefLocs cc h.undefLocs
                      { locMap := h.entryLocs, spOffset := h.spOff, savedMap := h.saved,
                        retState := h.retState,
                        spills := (partitionTailAllocHints isTailSym hints).spills } b.ops = some uRes := hU
                  simp only [hU] at h1
                  simp only [hU']
                  rw [checkArm64AtomBlockInsns_eq_true_iff] at h1 ⊢
                  refine ⟨h1.1, checkArm64AtomBlockInsnsSlow_partition atom ccTable cc isTailSym hints
                    mcfg0 initFreeSlots b.term hNoGoFp hHasAlloc hTailEmpty hZeroStack ?_
                    h.insnsLen h.off uRes.1 h.freeSlots h.d64Spills uRes.2
                    (all_of_suffix (suffix_of_checkArm64AtomUndefLocs cc h.undefLocs _ uRes.1 b.ops uRes.2 hU) hOps.1)
                    h1.2⟩
                  cases hT : b.term with
                  | tailCall sym ccId argVars =>
                      have hT1 := hTerms.1
                      simp only [hT] at hT1
                      exact hT1
                  | _ => trivial
  | [], _ :: _, _, _, h => by simp [checkArm64AtomBlocksAux] at h
  | _ :: _, [], _, _, h => by simp [checkArm64AtomBlocksAux] at h

end PartitionProof

public section

/-- Re-establish `checkArm64Atom` after partitioning `hints.callees` into non-tail `callees`
    and `.localAlloca`-reclaiming `tailAllocCallees`, purely structurally (zero `decide +kernel`). -/
theorem checkArm64Atom_partitionTailAllocHints
    (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (isTailSym : SymId → Bool) (hints : Arm64AtomHints) (fn : V4Fn)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hHasAlloc : hasLocalAllocaChunk hints.chunks = true)
    (hTailEmpty : hints.tailAllocCallees = [])
    (hZeroStack : ∀ d ∈ hints.callees, d.stackNeed = 0)
    (hOps : fn.blocks.all (fun b => b.ops.all fun
      | .call sym _ _ => !isTailSym sym
      | _ => true) = true)
    (hTerms : fn.blocks.all (fun b =>
      match b.term with
      | .tailCall sym _ _ => isTailSym sym
      | _ => true) = true) :
    checkArm64Atom atom ccTable (partitionTailAllocHints isTailSym hints) fn = true := by
  unfold checkArm64Atom at hChk ⊢
  cases hCc : ccTable.lookup fn.cc with
  | none => simp [hCc] at hChk
  | some cc =>
      simp only [hCc, Bool.and_eq_true] at hChk ⊢
      have hNoGoFp : hints.goFpRedZone = false := by
        have hHdr := hChk.1
        unfold checkArm64AtomHeaderFor at hHdr
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hHdr
        exact hHdr.1.1.1.1.1.1.1.1.1.1.1
      refine ⟨hChk.1, checkArm64AtomBlocksAux_partition atom ccTable cc isTailSym hints
        (mcfgOfBase 0#64 fn.entry hints.blocks)
        (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
        hNoGoFp hHasAlloc hTailEmpty hZeroStack hints.blocks fn.blocks hOps hTerms hChk.2⟩

/-! ## 2. Top-Level L1 & L2 Tail-Alloca Bridges -/

/-- Placement-generic L1 soundness theorem with `.localAlloca` tail-call stack reclamation,
    derived directly from an existing `checkArm64Atom` certificate (with `tailAllocCallees = []`
    and zero-stack callee descriptors) via `checkArm64Atom_partitionTailAllocHints` and
    `arm64AtomBridge_abiLowerSoundTermTpidrWith_tailAlloc`. -/
theorem arm64AtomBridge_l1_tpidrWithTailAlloca
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (isTailSym : SymId → Bool) (hints : Arm64AtomHints) (fn : V4Fn)
    (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (maxCalleeStack : Nat)
    (calleeStack : Arm64AtomCalleeDesc → Nat)
    (tailAllocStack : Arm64AtomCalleeDesc → Nat := calleeStack)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hHasAlloc : hasLocalAllocaChunk hints.chunks = true)
    (hTailEmpty : hints.tailAllocCallees = [])
    (hZeroStack : ∀ d ∈ hints.callees, d.stackNeed = 0)
    (hOps : fn.blocks.all (fun b => b.ops.all fun
      | .call sym _ _ => !isTailSym sym
      | _ => true) = true)
    (hTerms : fn.blocks.all (fun b =>
      match b.term with
      | .tailCall sym _ _ => isTailSym sym
      | _ => true) = true)
    (hStackLe : ∀ d ∈ hints.callees, !isTailSym d.sym = true → calleeStack d ≤ maxCalleeStack)
    (hTailAllocStackLe : ∀ d ∈ hints.callees, isTailSym d.sym = true →
      tailAllocStack d ≤ hints.frameSize + maxCalleeStack)
    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.callees →
      !isTailSym desc.sym = true →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hTailAllocCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.callees →
      isTailSym desc.sym = true →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (tailAllocStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      ∃ calleeSpec : V4CallSpec SepProp,
        (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ calleeSpec.pre args)) ∧
        (∀ args rets, calleeSpec.post args rets ⊢ spec.post args rets) ∧
        (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig calleeSpec)))
    (hDataRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64DataRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.dataRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ _ _ h; cases h)
    (hSyms : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomSymDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.syms →
      (envCtx ab).symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ _ _ h; cases h)
    (hNoPlainTailAlloca :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      (hints.callees.filter (fun d => isTailSym d.sym)).isEmpty = false ∨
      fn.blocks.all (fun b => match b.term with | .tailCall _ _ _ => false | _ => true) = true := by
      exact Or.inr (Or.inl (by decide)))
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : ∀ d ∈ hints.tailAllocIndCallees, False := by intro _ h; cases h)
    (hNoJumpTablesExt : ∀ d ∈ hints.jumpTablesExt, False := by intro _ h; cases h)
    (hNoIndCalls : ∀ d ∈ hints.indCalls, False := by intro _ h; cases h)
    (hNoIndOrig : ∀ d ∈ hints.indCallees, False := by intro _ h; cases h)
    (hNoGotRefs : ∀ d ∈ hints.gotRefs, False := by intro _ h; cases h)
    (hNoGotPairs : ∀ d ∈ hints.gotPairs, False := by intro _ h; cases h)
    (hNoTlsDescRefs : ∀ d ∈ hints.tlsDescRefs, False := by intro _ h; cases h) :
    Arm64AbiLowerSoundTermTpidrWithTailAlloca onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn := by
  have hChk' := checkArm64Atom_partitionTailAllocHints atom ccTable isTailSym hints fn
    hChk hHasAlloc hTailEmpty hZeroStack hOps hTerms
  exact arm64AtomBridge_abiLowerSoundTermTpidrWith_tailAlloc onExit atom pl ctx ccTable cc
    (partitionTailAllocHints isTailSym hints) fn envCtx maxCalleeStack calleeStack
    (tailAllocStack := tailAllocStack)
    (hcc := hcc) (hPres := hPres) (hCode := hCode) (hVen := hVen) (hChk := hChk')
    (hStackLe := fun d hd => by
      rcases List.mem_filter.mp hd with ⟨hMem, hNotTail⟩
      exact hStackLe d hMem hNotTail)
    (hTailAllocStackLe := fun d hd => by
      rcases List.mem_filter.mp hd with ⟨hMem, hTail⟩
      exact hTailAllocStackLe d hMem hTail)
    (hIndStackLe := fun d hd => False.elim (hNoIndExt d hd))
    (hTailAllocIndStackLe := fun d hd => False.elim (hNoTailInd d hd))
    (hCalls := fun ab desc calleeCc sig spec hLay hd hCc hSig hCall => by
      rcases List.mem_filter.mp hd with ⟨hMem, hNotTail⟩
      exact hCalls ab desc calleeCc sig spec hLay hMem hNotTail hCc hSig hCall)
    (hTailAllocCalls := fun ab desc calleeCc sig spec hLay hd hCc hSig hCall => by
      rcases List.mem_filter.mp hd with ⟨hMem, hTail⟩
      exact hTailAllocCalls ab desc calleeCc sig spec hLay hMem hTail hCc hSig hCall)
    (hCallsInd := fun _ d _ _ _ _ _ hd => False.elim (hNoIndExt d hd))
    (hTailAllocIndCalls := fun _ d _ _ _ _ _ hd => False.elim (hNoTailInd d hd))
    (hDataRefs := hDataRefs)
    (hJumpTables := fun _ d _ hd => False.elim (hNoJumpTablesExt d hd))
    (hSyms := hSyms)
    (hIndCalls := fun _ d _ _ _ _ hd => False.elim (hNoIndCalls d hd))
    (hGotRefs := fun _ d _ hd => False.elim (hNoGotRefs d hd))
    (hNoPlainTailAlloca := hNoPlainTailAlloca)
    (hNoIndOrig := hNoIndOrig)
    (hGotPairs := fun _ d _ hd => False.elim (hNoGotPairs d hd))
    (hTlsDescRefs := fun _ d _ hd => False.elim (hNoTlsDescRefs d hd))

/-- Placement-generic L2 soundness theorem with `.localAlloca` tail-call stack reclamation,
    derived directly from an existing `checkArm64Atom` certificate (with `tailAllocCallees = []`
    and zero-stack callee descriptors) via `arm64AtomBridge_l1_tpidrWithTailAlloca` and
    `L2.raiseFn_refines_term`. -/
theorem arm64AtomBridge_l2_tpidrWithTailAlloca
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (isTailSym : SymId → Bool) (hints : Arm64AtomHints) (fn : V4Fn)
    (l2Hints : L2Hints := L2Hints.default)
    (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (maxCalleeStack : Nat)
    (calleeStack : Arm64AtomCalleeDesc → Nat)
    (tailAllocStack : Arm64AtomCalleeDesc → Nat := calleeStack)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hHasAlloc : hasLocalAllocaChunk hints.chunks = true)
    (hTailEmpty : hints.tailAllocCallees = [])
    (hZeroStack : ∀ d ∈ hints.callees, d.stackNeed = 0)
    (hOps : fn.blocks.all (fun b => b.ops.all fun
      | .call sym _ _ => !isTailSym sym
      | _ => true) = true)
    (hTerms : fn.blocks.all (fun b =>
      match b.term with
      | .tailCall sym _ _ => isTailSym sym
      | _ => true) = true)
    (hStackLe : ∀ d ∈ hints.callees, !isTailSym d.sym = true → calleeStack d ≤ maxCalleeStack)
    (hTailAllocStackLe : ∀ d ∈ hints.callees, isTailSym d.sym = true →
      tailAllocStack d ≤ hints.frameSize + maxCalleeStack)
    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.callees →
      !isTailSym desc.sym = true →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hTailAllocCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.callees →
      isTailSym desc.sym = true →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (tailAllocStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      ∃ calleeSpec : V4CallSpec SepProp,
        (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ calleeSpec.pre args)) ∧
        (∀ args rets, calleeSpec.post args rets ⊢ spec.post args rets) ∧
        (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig calleeSpec)))
    (hDataRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64DataRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.dataRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ _ _ h; cases h)
    (hSyms : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomSymDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.syms →
      (envCtx ab).symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ _ _ h; cases h)
    (hNoPlainTailAlloca :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      (hints.callees.filter (fun d => isTailSym d.sym)).isEmpty = false ∨
      fn.blocks.all (fun b => match b.term with | .tailCall _ _ _ => false | _ => true) = true := by
      exact Or.inr (Or.inl (by decide)))
    (hNoIndExt : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : ∀ d ∈ hints.tailAllocIndCallees, False := by intro _ h; cases h)
    (hNoJumpTablesExt : ∀ d ∈ hints.jumpTablesExt, False := by intro _ h; cases h)
    (hNoIndCalls : ∀ d ∈ hints.indCalls, False := by intro _ h; cases h)
    (hNoIndOrig : ∀ d ∈ hints.indCallees, False := by intro _ h; cases h)
    (hNoGotRefs : ∀ d ∈ hints.gotRefs, False := by intro _ h; cases h)
    (hNoGotPairs : ∀ d ∈ hints.gotPairs, False := by intro _ h; cases h)
    (hNoTlsDescRefs : ∀ d ∈ hints.tlsDescRefs, False := by intro _ h; cases h)
    (hRo : RodataCtxOk arm64V4Arch ctx l2Hints.rodata := by intro _ _ _ _ h; simp [RodataTable.lookup] at h)
    (hRaw : RawTableConsistent arm64V4Arch (rawTableLookup l2Hints.rawTable) := by
      exact rawTableConsistent_empty arm64V4Arch) :
    Arm64AbiLowerSoundTermTpidrWithTailAlloca onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks)
      (raiseFn .erased fn l2Hints) := by
  have hL1 := arm64AtomBridge_l1_tpidrWithTailAlloca onExit atom pl ctx ccTable cc
    isTailSym hints fn envCtx maxCalleeStack calleeStack (tailAllocStack := tailAllocStack)
    (hcc := hcc) (hPres := hPres) (hCode := hCode) (hVen := hVen) (hChk := hChk)
    (hHasAlloc := hHasAlloc) (hTailEmpty := hTailEmpty) (hZeroStack := hZeroStack)
    (hOps := hOps) (hTerms := hTerms) (hStackLe := hStackLe)
    (hTailAllocStackLe := hTailAllocStackLe) (hCalls := hCalls)
    (hTailAllocCalls := hTailAllocCalls) (hDataRefs := hDataRefs) (hSyms := hSyms)
    (hNoPlainTailAlloca := hNoPlainTailAlloca) (hNoIndExt := hNoIndExt)
    (hNoTailInd := hNoTailInd) (hNoJumpTablesExt := hNoJumpTablesExt)
    (hNoIndCalls := hNoIndCalls) (hNoIndOrig := hNoIndOrig) (hNoGotRefs := hNoGotRefs)
    (hNoGotPairs := hNoGotPairs) (hNoTlsDescRefs := hNoTlsDescRefs)
  have hPers : arm64V4Arch.logic.Persistent ctx :=
    arm64V4Arch.logic.persistent_of_pers_eq ctx
      (Entails.antisymm (pers_elim ctx) (SepPersistent.persistent (P := ctx)))
  exact Arm64AbiLowerSoundTermTpidrWithTailAlloca.of_refines
    (raiseFn_meta .erased fn l2Hints).2.2
    (Entails.refl ctx)
    (raiseFn_refines_term arm64V4Arch .erased ctx hPers fn l2Hints hRo hRaw)
    hL1

/-! ## 3. `tpidrOwn`-Carrying `AbiCallOk` / `FnSpecAt` & `tlsBase`-Irrelevance Helpers -/

/-- Lift `Arm64AbiLowerSoundTermTpidrWithTailAlloca` into `AbiCallOk` when `spec.pre` already
    supplies persistent `tpidrOwn .discarded tp` (so no `SepNoTpidr` instances are needed). -/
theorem abiCallOk_of_abiLowerSoundTermTpidrWithTailAlloca_withTpidr
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {tp : BitVec 64} {spec : V4CallSpec SepProp}
    (hPreTp : ∀ args, spec.pre args ⊢ spec.pre args ∗ tpidrOwn .discarded tp)
    (hLower : Arm64AbiLowerSoundTermTpidrWithTailAlloca onExit entry ctx envCtx cc stackNeed
      flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (ctx ∗ spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> spec.post args rets)
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec] at hcap ⊢
  let args := readCallConvArgs cc rb
  obtain ⟨ab, hAb, hReach⟩ := hLower tp rb cap (spec.post args) (spec.post args) hsp hcap
  have hCurried : ctx ∗ spec.pre args ⊢
      (allocaRes fn.allocas ab -∗
        uninitBupd arm64V4Arch.logic
          (wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fn ab
            (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
            (fun rets => |==> spec.post args rets)
            (fun out _ => onExit out) args)) :=
    sepImp_intro (Entails.trans (by sep_perm)
      (Entails.trans (hWp args ab hAb) (uninitBupd_intro arm64V4Arch.logic _)))
  refine Reaches.conseq ?_ (fun pc' => ?_) hReach
  · refine Entails.trans (sepConj_mono_left _ (by sep_perm : ctx ⊢ ctx ∗ ctx)) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPreTp args)))) ?_
    refine Entails.trans
      (Q := (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (ctx ∗ spec.pre args)) ∗ tpidrOwn .discarded tp)
      (by sep_perm) ?_
    exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hCurried)))
  · refine Entails.trans (sepConj_elim_left _ _) ?_
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    exact sepOr_elim (Entails.refl _) (Entails.refl _)

/-- Lift `Arm64AbiLowerSoundTermTpidrWithTailAlloca` into persistent ABI V2 `FnSpecAt` when
    `spec.pre` already supplies persistent `tpidrOwn .discarded tp` (zero `SepNoTpidr` instances). -/
theorem fnSpecAt_of_abiLowerSoundTermTpidrWithTailAlloca_withTpidr
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {tp : BitVec 64} {spec : V4CallSpec SepProp} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hPreTp : ∀ args, spec.pre args ⊢ spec.pre args ∗ tpidrOwn .discarded tp)
    (hLower : Arm64AbiLowerSoundTermTpidrWithTailAlloca onExit entry ctx envCtx cc stackNeed
      flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (ctx ∗ spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> spec.post args rets)
          (fun out _ => onExit out) args) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) := by
  have hFlav : sig.flavor = flavor := by
    unfold callConvToCallSig? callConvToCallSigAux at hSig
    split at hSig
    · cases hSig; rfl
    · cases hSig
  apply fnSpecAt_of_abiCallOk
  rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
  dsimp only [V4CallSpec.toCallSpec]; rw [hFlav]
  exact abiCallOk_of_abiLowerSoundTermTpidrWithTailAlloca_withTpidr hPreTp hLower hWp

private theorem evalCorePureOp_tlsBase_irrel (symAddr : SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) (tls1 tls2 : BitVec 64) (pop : CorePureOp) (args : List Val)
    (hNoTls : pop ≠ .tlsBase) :
    evalCorePureOp symAddr ab tls1 pop args = evalCorePureOp symAddr ab tls2 pop args := by
  cases pop <;> first | exact absurd rfl hNoTls | rfl

private theorem wpOp_tlsBase_irrel (envCtx : Arm64EnvCtx) (cfg1 cfg2 : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (op : Op) (hNoTls : opUsesTlsBase op = false) (env : List Val) (k : List Val → SepProp) :
    wpOp arm64V4Arch .erased envCtx cfg1 ab onExit op env k =
    wpOp arm64V4Arch .erased envCtx cfg2 ab onExit op env k := by
  cases op with
  | pure pop argVars =>
      have hPop : pop ≠ .tlsBase := by intro hEq; subst hEq; simp [opUsesTlsBase] at hNoTls
      dsimp only [wpOp, arm64V4Arch]
      rw [evalCorePureOp_tlsBase_irrel _ _ cfg1.tlsBase cfg2.tlsBase pop _ hPop]
  | syscall _ _ => simp [opUsesTlsBase] at hNoTls
  | isaRaw id args =>
      dsimp only [wpOp]
      have hRel : ∀ outs, arm64V4Arch.rawRel cfg1 id (envGetList env args) outs =
          arm64V4Arch.rawRel cfg2 id (envGetList env args) outs := fun outs => by
        rw [arm64V4Arch_rawRel]
        exact propext ⟨arm64RawRel_cfg_irrel cfg1 cfg2 id _ outs,
                       arm64RawRel_cfg_irrel cfg2 cfg1 id _ outs⟩
      simp only [hRel]
  | _ => rfl

private theorem wpOps_tlsBase_irrel (envCtx : Arm64EnvCtx) (cfg1 cfg2 : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (ops : List Op) (hNoTls : ops.any opUsesTlsBase = false) :
    ∀ (env : List Val) (k1 k2 : List Val → SepProp),
      (∀ env', k1 env' ⊢ k2 env') →
      wpOps arm64V4Arch .erased envCtx cfg1 ab onExit ops env k1 ⊢
      wpOps arm64V4Arch .erased envCtx cfg2 ab onExit ops env k2 := by
  induction ops with
  | nil => intro env k1 k2 hk; exact hk env
  | cons op rest ih =>
      simp only [List.any_cons, Bool.or_eq_false_iff] at hNoTls
      intro env k1 k2 hk
      simp only [wpOps]
      rw [wpOp_tlsBase_irrel envCtx cfg1 cfg2 ab onExit op hNoTls.1 env]
      exact wpOp_mono arm64V4Arch .erased envCtx cfg2 ab (fun _ _ h => h) op env
        (fun env' => ih hNoTls.2 env' k1 k2 hk)

/-- When `fnUsesTlsBase fn = false`, `wpFnTerm` is independent of `cfg.tlsBase`. -/
theorem wpFnTerm_tlsBase_irrel (envCtx : Arm64EnvCtx) (cfg1 cfg2 : Arm64CallCfg)
    (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (hNoTls : fnUsesTlsBase fn = false) (args : List Val) :
    wpFnTerm arm64V4Arch .erased envCtx cfg1 fn ab post tailPost onExit args ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg2 fn ab post tailPost onExit args := by
  refine wpBlockTerm_ind arm64V4Arch .erased envCtx cfg1 fn ab post tailPost onExit
    (wpBlockTerm arm64V4Arch .erased envCtx cfg2 fn ab post tailPost onExit) ?_ fn.entry args
  intro b vs
  refine Entails.trans ?_ (wpBlockTerm_unfold arm64V4Arch .erased envCtx cfg2 fn ab post tailPost onExit b vs)
  unfold wpBlockStep
  cases hBlk : fn.blocks[b]? with
  | none => exact Entails.refl _
  | some blk =>
      have hMem : blk ∈ fn.blocks := List.mem_of_getElem? hBlk
      have hBlkNoTls : blk.ops.any opUsesTlsBase = false := by
        cases hT : blk.ops.any opUsesTlsBase with
        | false => rfl
        | true =>
            unfold fnUsesTlsBase at hNoTls
            have hAny : fn.blocks.any (fun blk => blk.ops.any opUsesTlsBase) = true :=
              List.any_eq_true.mpr ⟨blk, hMem, hT⟩
            rw [hAny] at hNoTls; cases hNoTls
      simp only
      exact sepConj_mono_right _ (wpOps_tlsBase_irrel envCtx cfg1 cfg2 ab onExit blk.ops hBlkNoTls vs.reverse _ _
        (fun _ => Entails.refl _))

/-- Fast-path `AbiCallOk` lifter composing an L1 tail-alloca bridge with an L2 `wpFnTerm` proof at
    any fixed `cfg` (e.g. `{ tlsBase := 0#64 }`), checking `fnUsesTlsBase fn = false` on L1 `fn`
    to avoid kernel-reducing `raiseFn` on large functions. -/
theorem abiCallOk_of_l1_tpidrWithTailAlloca_l2Wp_withTpidr
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {l2Hints : L2Hints} {cfg : Arm64CallCfg}
    {tp : BitVec 64} {spec : V4CallSpec SepProp}
    (hPreTp : ∀ args, spec.pre args ⊢ spec.pre args ∗ tpidrOwn .discarded tp)
    (hLowerL1 : Arm64AbiLowerSoundTermTpidrWithTailAlloca onExit entry ctx envCtx cc stackNeed
      flavor abPred fn)
    (hNoTls : fnUsesTlsBase fn = false)
    (hWpL2 : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (ctx ∗ spec.pre args ∗ allocaRes (raiseFn .erased fn l2Hints).allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased (envCtx ab) cfg (raiseFn .erased fn l2Hints) ab
          (fun rets => |==> (allocaRes (raiseFn .erased fn l2Hints).allocas ab ∗ spec.post args rets))
          (fun rets => |==> spec.post args rets)
          (fun out _ => onExit out) args)
    (hRo : RodataCtxOk arm64V4Arch ctx l2Hints.rodata := by intro _ _ _ _ h; simp [RodataTable.lookup] at h)
    (hRaw : RawTableConsistent arm64V4Arch (rawTableLookup l2Hints.rawTable) := by
      exact rawTableConsistent_empty arm64V4Arch) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) flavor := by
  have hAlloc : (raiseFn .erased fn l2Hints).allocas = fn.allocas :=
    (raiseFn_meta .erased fn l2Hints).2.2
  have hPers : arm64V4Arch.logic.Persistent ctx :=
    arm64V4Arch.logic.persistent_of_pers_eq ctx
      (Entails.antisymm (pers_elim ctx) (SepPersistent.persistent (P := ctx)))
  have hRef := raiseFn_refines_term arm64V4Arch .erased ctx hPers fn l2Hints hRo hRaw
  refine abiCallOk_of_abiLowerSoundTermTpidrWithTailAlloca_withTpidr hPreTp hLowerL1 ?_
  intro args ab hAb
  have hStep1 :
      (ctx ∗ spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        (ctx ∗ wpFnTerm arm64V4Arch .erased (envCtx ab) cfg (raiseFn .erased fn l2Hints) ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> spec.post args rets)
          (fun out _ => onExit out) args) := by
    refine Entails.trans (sepConj_mono_left _ (by sep_perm : ctx ⊢ ctx ∗ ctx)) ?_
    refine Entails.trans (by sep_perm :
        (ctx ∗ ctx) ∗ spec.pre args ∗ allocaRes fn.allocas ab ⊢
        ctx ∗ (ctx ∗ spec.pre args ∗ allocaRes fn.allocas ab)) ?_
    refine sepConj_mono_right _ ?_
    have hW := hWpL2 args ab hAb
    rw [hAlloc] at hW
    exact hW
  refine Entails.trans hStep1 ?_
  refine Entails.trans (sepConj_mono_left _ (SepPersistent.persistent (P := ctx))) ?_
  exact Entails.trans (hRef (envCtx ab) cfg ab _ _ _ args)
    (wpFnTerm_tlsBase_irrel (envCtx ab) cfg { tlsBase := tp } fn ab _ _ _ hNoTls args)

/-- Fast-path `FnSpecAt` lifter composing an L1 tail-alloca bridge with an L2 `wpFnTerm` proof at
    any fixed `cfg` (e.g. `{ tlsBase := 0#64 }`), checking `fnUsesTlsBase fn = false` on L1 `fn`. -/
theorem fnSpecAt_of_l1_tpidrWithTailAlloca_l2Wp_withTpidr
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {l2Hints : L2Hints} {cfg : Arm64CallCfg}
    {tp : BitVec 64} {spec : V4CallSpec SepProp} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hPreTp : ∀ args, spec.pre args ⊢ spec.pre args ∗ tpidrOwn .discarded tp)
    (hLowerL1 : Arm64AbiLowerSoundTermTpidrWithTailAlloca onExit entry ctx envCtx cc stackNeed
      flavor abPred fn)
    (hNoTls : fnUsesTlsBase fn = false)
    (hWpL2 : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (ctx ∗ spec.pre args ∗ allocaRes (raiseFn .erased fn l2Hints).allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased (envCtx ab) cfg (raiseFn .erased fn l2Hints) ab
          (fun rets => |==> (allocaRes (raiseFn .erased fn l2Hints).allocas ab ∗ spec.post args rets))
          (fun rets => |==> spec.post args rets)
          (fun out _ => onExit out) args)
    (hRo : RodataCtxOk arm64V4Arch ctx l2Hints.rodata := by intro _ _ _ _ h; simp [RodataTable.lookup] at h)
    (hRaw : RawTableConsistent arm64V4Arch (rawTableLookup l2Hints.rawTable) := by
      exact rawTableConsistent_empty arm64V4Arch) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) := by
  have hFlav : sig.flavor = flavor := by
    unfold callConvToCallSig? callConvToCallSigAux at hSig
    split at hSig
    · cases hSig; rfl
    · cases hSig
  apply fnSpecAt_of_abiCallOk
  rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
  dsimp only [V4CallSpec.toCallSpec]; rw [hFlav]
  exact abiCallOk_of_l1_tpidrWithTailAlloca_l2Wp_withTpidr hPreTp hLowerL1 hNoTls hWpL2 hRo hRaw

end

end VerifiedLibraries.Musl.Floatscan
