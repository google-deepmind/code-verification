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
public import ProofLib.Arm64.V4.Arm64AtomBridge.StepBase
public import ProofLib.Arm64.V4.Arm64AtomBridge.BlockHyps

import ProofLib.Arm64.BV.Decode
import ProofLib.Core.V4.L1.Prologue
import ProofLib.Core.V4.WP.Algebra
import ProofLib.Arm64.Effects.Hoare
import ProofLib.Core.IPM.Dsl
import ProofLib.Arm64.Logic.World
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.V4.Arm64AtomBridge.SavedRetCore
import ProofLib.Arm64.V4.Arm64AtomBridge.SavedRet
import ProofLib.Arm64.V4.Arm64AtomBridge.StepCalls
import ProofLib.Arm64.V4.Arm64AtomBridge.StepD64Mixed
import ProofLib.Arm64.V4.Arm64AtomBridge.StepPrefixGo
import ProofLib.Arm64.V4.Arm64AtomBridge.StepReloc

/-!
# `Arm64AtomBridge.BlockNonReloc`

Internal non-relocation step cases (`stepSvcSplit`, `stepProEpi`, `run`, `selfCall`, `blrAdr`, `stackProbe`, `d64`) for `checkArm64AtomBlockInsns_sound`.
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

local macro "fwd_ih_u" x:ident : term =>
  `(fun m hm c st fs d64 ops f e tr s h1 hSl h2 h3 h4 h5 h6 h7 hOff =>
    $x m hm c st fs d64 ops f e tr s h1 hSl h2 h3 h4 h5 h6 h7 (hOff := by first | exact hOff | exact ⟨hOff.1, by omega⟩))

private theorem checkArm64AtomBlockInsns_sound_nonReloc_stepSvcSplit
    {tpidrMode : Option Dfrac} {exactPres svcNoTpidr : Bool} {outerFlavor : AbiFlavor} {trackSlots : Bool}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {fn : V4Fn}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {rb0 : MachineRegs} {cap maxCalleeStack : Nat}
    {calleeStack tailAllocStack : Arm64AtomCalleeDesc → Nat}
    {indCalleeStack : Arm64IndCallDesc → Nat}
    {indCalleeExtStack tailAllocIndStack : Arm64IndCalleeDesc → Nat}
    {ab : AllocaId → BitVec 64} {blkId : BlockId} {blkOps : List Op} {term : Term}
    {post tailPost : List Val → SepProp}
    {jump : BlockId → List Val → SepProp} {cont : BitVec 64 → SepProp}
    (H : BlockInsnsHyps tpidrMode exactPres outerFlavor trackSlots atom pl ctx ccTable cc hints fn onExit onUnwind envCtx tp rb0 cap maxCalleeStack calleeStack tailAllocStack indCalleeStack indCalleeExtStack tailAllocIndStack ab blkId blkOps term post tailPost jump cont)
    (n curOff : Nat) (st : Arm64StepState) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int)) (remOps : List Op)
    (fs : FrameState Arm64Loc) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
    (s : _root_.Arm64.State)
    (insn : _root_.Arm64.Instr)
    (st' : Arm64StepState) (fs' : List Int) (opsRest : List Op)
    (hCompat : FsCompatOpt exactPres rb0 ab fs)
    (hSlots : SlotPermInv trackSlots hints st.savedMap st.retState freeSlots d64Spills)
    (hOpsSub : ∀ o ∈ remOps, o ∈ blkOps)
    (hLive : ∀ i < n + 1, isLiveAtomOffset hints (curOff + i * 4))
    (hNoD64 : exactPres = true → ∀ i < n + 1, (relocSiteAt atom.relocs (curOff + i * 4)).isNone = true →
      match _root_.Arm64.decode (word32OfBytesLE atom.bytes (curOff + i * 4)) with
      | some (.ldrSimd .D64 vt _) => !arm64IsD8To15 vt = true
      | some (.ldpSimd .D64 vt1 vt2 _) => (!arm64IsD8To15 vt1 || !arm64IsD8To15 vt2) = true
      | _ => True)
    (hNoTp : tpidrMode = none →
      checkAtomNoMrsTpidrBlockInsnsSlow atom (n + 1) curOff = true ∨
      remOps.all (fun op => !opUsesTlsBase op) = true)
    (hNoSvc : svcNoTpidr = true ∨ tpidrMode = some .discarded ∨
      (tpidrMode = none ∧ checkAtomNoTpidrBlockInsnsSlow atom (n + 1) curOff = true) ∨
      remOps.all (fun op => !opUsesSyscall op) = true)
    (hCodeAt : ctx ⊢ arm64DecodedAt (pl.atomAddr atom.id + BitVec.ofNat 64 curOff) insn)
    (hNoTpSplit : checkAtomNoTpidrBlockInsnsSlow atom (n + 1) curOff = true →
      insnUsesTpidr insn = false ∧ checkAtomNoTpidrBlockInsnsSlow atom n (curOff + 4) = true)
    (hNoMrsTpSplit : checkAtomNoMrsTpidrBlockInsnsSlow atom (n + 1) curOff = true →
      insnReadsTpidr insn = false ∧ checkAtomNoMrsTpidrBlockInsnsSlow atom n (curOff + 4) = true)
    (hPro : checkArm64PrologueStpSpill cc insn st = none)
    (hProStr : checkArm64PrologueStrSpill cc insn st = none)
    (hEpi : checkArm64EpilogueLdpReload cc insn st = none)
    (hEpiLdr : checkArm64EpilogueLdrReload cc insn st = none)
    (hStepChk : checkArm64AtomNoRelocStep cc
      (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
      insn st freeSlots remOps = some (st', fs', opsRest))
    (hChkStep : checkArm64AtomBlockInsnsSlow atom ccTable cc hints (mcfgOfBase 0#64 fn.entry hints.blocks)
      (frameChunksInitSlots hints.frameBaseOff hints.chunks) term
      n (curOff + 4) st' fs' d64Spills opsRest = true)
    (ih : ∀ m < n + 1, BlockInsnsSlowPropAt (fun off' => curOff < off' ∧ off' ≤ curOff + 16) tpidrMode exactPres svcNoTpidr trackSlots atom pl ctx ccTable cc hints fn onExit envCtx tp rb0 cap ab blkId blkOps term post tailPost jump cont m) :
    BlockInsnsGoal tpidrMode svcNoTpidr atom pl ctx cc hints onExit envCtx tp rb0 cap blkId term post tailPost jump cont curOff st freeSlots d64Spills remOps fs env tr s := by
  have hSp0Al := H.hSp0Al
  have hAb0 := H.hAb0
  let base := pl.atomAddr atom.id
  let StackRem := StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗ frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks
  have hNextPc : (base + BitVec.ofNat 64 curOff) + 4#64 = base + BitVec.ofNat 64 (curOff + 4) := blockInsns_nextPc base curOff 4
  have hLive4 : ∀ i < n, isLiveAtomOffset hints (curOff + 4 + i * 4) := blockInsns_liveShift (m := n) (k := 1) (by omega) hLive
  have hNoD64_4 : exactPres = true → ∀ i < n, (relocSiteAt atom.relocs (curOff + 4 + i * 4)).isNone = true → match _root_.Arm64.decode (word32OfBytesLE atom.bytes (curOff + 4 + i * 4)) with | some (.ldrSimd .D64 vt _) => !arm64IsD8To15 vt = true | some (.ldpSimd .D64 vt1 vt2 _) => (!arm64IsD8To15 vt1 || !arm64IsD8To15 vt2) = true | _ => True := blockInsns_noD64Shift (m := n) (k := 1) (by omega) hNoD64
  have hSubAll : ∀ {opsRest : List Op} {p : Op → Bool}, (∀ o ∈ opsRest, o ∈ remOps) → remOps.all p = true → opsRest.all p = true := fun hSub hAll => List.all_eq_true.mpr fun o ho => List.all_eq_true.mp hAll o (hSub o ho)
  have hMkNoTp4 : ∀ {opsRest : List Op}, (∀ o ∈ opsRest, o ∈ remOps) →
      (tpidrMode = none → checkAtomNoMrsTpidrBlockInsnsSlow atom n (curOff + 4) = true ∨
        opsRest.all (fun o => !opUsesTlsBase o) = true) :=
    fun hSub hF => (hNoTp hF).imp (fun h => (hNoMrsTpSplit h).2) (hSubAll hSub)
  have hMkNoSvc4 : ∀ {opsRest : List Op}, (∀ o ∈ opsRest, o ∈ remOps) →
      (svcNoTpidr = true ∨ tpidrMode = some .discarded ∨
        (tpidrMode = none ∧ checkAtomNoTpidrBlockInsnsSlow atom n (curOff + 4) = true) ∨
        opsRest.all (fun o => !opUsesSyscall o) = true) := fun hSub => by
    rcases hNoSvc with hS0 | h | ⟨hN, hT⟩ | hS
    · exact Or.inl hS0
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨hN, (hNoTpSplit hT).2⟩))
    · exact Or.inr (Or.inr (Or.inr (hSubAll hSub hS)))
  unfold checkArm64AtomNoRelocStep at hStepChk
  simp only [hPro, hProStr, hEpi, hEpiLdr] at hStepChk
  cases hSvcChk : checkArm64AtomSvc cc insn st remOps with
  | some p =>
      rcases p with ⟨st1, ops1⟩
      simp only [hSvcChk] at hStepChk
      injection hStepChk with hEqTup
      have hStEq : st1 = st' := congrArg Prod.fst hEqTup
      have hFsEq : freeSlots = fs' := congrArg (fun x => x.2.1) hEqTup
      have hOpsEq : ops1 = opsRest := congrArg (fun x => x.2.2) hEqTup
      subst st1; subst fs'; subst ops1
      have hSubR := checkArm64AtomSvc_ops_sub hSvcChk
      cases svcNoTpidr with
      | true =>
        simp only [BlockInsnsGoal, arm64V4ArchOpt_true]
        let FrameStep :=
          l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
          StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp
        refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_extract_erased (useTpidr := false) hCodeAt)) ?_
        refine Entails.trans (Q := arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗
            L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
              st.locMap st.savedMap st.retState env tr s ∗
            FrameStep ∗
            wpOps arm64V4ArchNoTpidr .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
              remOps env (fun env'' => wpTerm arm64V4ArchNoTpidr .erased envCtx blkId jump post tailPost term env''))
          (by dsimp only [FrameStep, StackRem]; sep_perm) ?_
        exact checkArm64AtomSvc_noTpidr_step (cc := cc)
          (pc := base + BitVec.ofNat 64 curOff) (insn := insn)
          (st := st) (st' := st') (remOps := remOps) (opsRest := opsRest)
          (onExit := onExit) (envCtx := envCtx) (cfg := { tlsBase := tp })
          (fs := fs) (env := env) (tr := tr) (s := s) (F := FrameStep)
          (k := fun env'' => wpTerm arm64V4ArchNoTpidr .erased envCtx blkId jump post tailPost term env'')
          (cont := cont) hSvcChk
          (fun s' env' tr' => by
            rw [hNextPc]
            exact Entails.trans (by dsimp only [FrameStep, StackRem]; sep_perm)
              (ih n (Nat.lt_succ_self n) (curOff + 4) st' freeSlots d64Spills opsRest fs env' tr' s'
                hCompat (slotPerm_of_savedRetEq hSlots (checkArm64AtomSvc_saved_ret hSvcChk))
                (fun o ho => hOpsSub o (hSubR o ho)) hLive4 hNoD64_4 hChkStep
                (hMkNoTp4 hSubR) (Or.inl rfl)))
      | false =>
      simp only [BlockInsnsGoal, arm64V4ArchOpt_false]
      rcases hNoSvc with hSvcTrue | hDisc | ⟨_, hNoTpC⟩ | hNoSysc
      · cases hSvcTrue
      · subst hDisc
        let FrameStep :=
          l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
          StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills
        refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_extract_erased (useTpidr := false) hCodeAt)) ?_
        refine Entails.trans (Q := arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗
            (L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                st.locMap st.savedMap st.retState env tr s ∗ tpidrOwn .discarded tp) ∗
            FrameStep ∗
            wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
              remOps env (fun env'' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env''))
          (by dsimp only [FrameStep, StackRem, tpidrOpt]; sep_perm) ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ l1StepRelFalse_to_true)) ?_
        exact checkArm64AtomSvc_step (cc := cc)
          (pc := base + BitVec.ofNat 64 curOff) (insn := insn)
          (st := st) (st' := st') (remOps := remOps) (opsRest := opsRest)
          (onExit := onExit) (envCtx := envCtx) (cfg := { tlsBase := tp })
          (fs := fs) (env := env) (tr := tr) (s := s) (F := FrameStep)
          (k := fun env'' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost term env'')
          (cont := cont) hSvcChk
          (fun s' env' tr' => by
            rw [hNextPc]
            refine Entails.trans (sepConj_mono_left _ l1StepRelTrue_to_false) ?_
            exact Entails.trans (by dsimp only [FrameStep, StackRem, tpidrOpt]; sep_perm)
              (ih n (Nat.lt_succ_self n) (curOff + 4) st' freeSlots d64Spills opsRest fs env' tr' s'
                hCompat (slotPerm_of_savedRetEq hSlots (checkArm64AtomSvc_saved_ret hSvcChk))
                (fun o ho => hOpsSub o (hSubR o ho)) hLive4 hNoD64_4 hChkStep
                (fun h => by cases h) (Or.inr (Or.inl rfl))))
      · exfalso
        have hNoTpInsn := (hNoTpSplit hNoTpC).1
        cases insn with
        | system isHvc imm =>
            cases isHvc with
            | true => simp [checkArm64AtomSvc] at hSvcChk
            | false =>
                by_cases hImm : imm = 0#16
                · subst hImm; simp [insnUsesTpidr] at hNoTpInsn
                · simp [checkArm64AtomSvc, hImm] at hSvcChk
        | _ => simp [checkArm64AtomSvc] at hSvcChk
      · exact False.elim (arm64_noSvc_of_all_noSyscall hSvcChk hNoSysc)
  | none =>
  simp only [hSvcChk] at hStepChk
  -- Branch 3: Standard PC-irrelevant instruction, MemExt, or STXR
  split at hStepChk
  · rename_i hPcIrr
    cases hSplit : findArm64InsnSplit .erased cc 0#64 insn st remOps with
    | none =>
        simp only [hSplit] at hStepChk
        cases hExtSplit : findArm64MemExtInsnSplit cc
            (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
            insn st remOps with
        | none =>
            simp only [hExtSplit] at hStepChk
            cases hStxrSplit : findArm64StxrInsnSplit cc insn st remOps with
            | none =>
                simp only [hStxrSplit] at hStepChk
                cases hMovk : checkArm64AtomMovkUndef cc insn st remOps with
                | none =>
                    simp only [hMovk, Option.bind_some] at hStepChk
                    cases hSpFlg : checkArm64AtomSpFlagsStep cc
                        (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks)
                        insn st remOps with
                    | none => simp only [hSpFlg] at hStepChk; cases hStepChk
                    | some r =>
                        rcases r with ⟨st2, ops2⟩
                        simp only [hSpFlg] at hStepChk
                        injection hStepChk with hEqTup
                        have hStEq : st2 = st' := congrArg Prod.fst hEqTup
                        have hFsEq : freeSlots = fs' := congrArg (fun x => x.2.1) hEqTup
                        have hOpsEq : ops2 = opsRest := congrArg (fun x => x.2.2) hEqTup
                        subst st2; subst fs'; subst ops2
                        have hSubR := checkArm64AtomSpFlagsStep_ops_sub hSpFlg
                        have hAb0Fs : fs.ab 0 = fs.entrySp + intToBv64 (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks) := by
                          rw [fsCompatOpt_ab hCompat, fsCompatOpt_entrySp hCompat, hAb0]
                        let FrameSp := StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp
                        refine Entails.trans (by dsimp only [FrameSp, StackRem]; sep_perm)
                          (checkArm64AtomSpFlagsStep_step (svcNoTpidr := svcNoTpidr)
                            (ctx := ctx) (cc := cc)
                            (localBaseOff := frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks)
                            (pc := base + BitVec.ofNat 64 curOff) (insn := insn)
                            (st := st) (st' := st') (remOps := remOps) (opsRest := opsRest)
                            (onExit := onExit) (envCtx := envCtx) (cfg := { tlsBase := tp })
                            (fs := fs) (env := env) (tr := tr) (s := s) (F := FrameSp)
                            (k := fun env'' => wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env'')
                            (cont := cont) hAb0Fs hCodeAt hSpFlg
                            (fun s' env' tr' => by
                              rw [hNextPc]
                              exact Entails.trans (by dsimp only [FrameSp, StackRem]; sep_perm)
                                (ih n (Nat.lt_succ_self n) (curOff + 4) st' freeSlots d64Spills opsRest fs env' tr' s'
                                  hCompat (slotPerm_of_savedRetEq hSlots (checkArm64AtomSpFlagsStep_saved_ret hSpFlg))
                                  (fun o ho => hOpsSub o (hSubR o ho)) hLive4 hNoD64_4 hChkStep
                                  (hMkNoTp4 hSubR) (hMkNoSvc4 hSubR))))
                | some r =>
                    rcases r with ⟨st2, ops2⟩
                    simp only [hMovk] at hStepChk
                    injection hStepChk with hEqTup
                    have hStEq : st2 = st' := congrArg Prod.fst hEqTup
                    have hFsEq : freeSlots = fs' := congrArg (fun x => x.2.1) hEqTup
                    have hOpsEq : ops2 = opsRest := congrArg (fun x => x.2.2) hEqTup
                    subst st2; subst fs'; subst ops2
                    cases insn with
                    | moveWide w op rd imm16 hw =>
                        cases op with
                        | MOVK =>
                            unfold checkArm64AtomMovkUndef at hMovk
                            cases hReg : Arm64Loc.ofReg? rd with
                            | none => simp only [hReg] at hMovk; cases hMovk
                            | some l =>
                                simp only [hReg] at hMovk
                                cases hUndef : checkArm64AtomUndefLocs cc [l] st remOps with
                                | none => simp only [hUndef] at hMovk; cases hMovk
                                | some uRes =>
                                    rcases uRes with ⟨st1, opsU⟩
                                    simp only [hUndef] at hMovk
                                    cases hMSplit : findArm64InsnSplit .erased cc 0#64 (.moveWide w .MOVK rd imm16 hw) st1 opsU with
                                    | none => simp only [hMSplit] at hMovk; cases hMovk
                                    | some mRes =>
                                        rcases mRes with ⟨stM, ops1, ops2'⟩
                                        simp only [hMSplit, Option.some.injEq, Prod.mk.injEq] at hMovk
                                        rcases hMovk with ⟨rfl, rfl⟩
                                        have ⟨hInsn0, hApp⟩ := findArm64InsnSplit_sound .erased cc 0#64
                                          (.moveWide w .MOVK rd imm16 hw) st1 stM opsU ops1 ops2' hMSplit
                                        have hSubU := checkArm64AtomUndefLocs_ops_sub cc [l] st st1 remOps opsU hUndef
                                        have hSubR : ∀ o ∈ ops2', o ∈ remOps := fun o ho =>
                                          hSubU o (by rw [← hApp]; exact List.mem_append_right _ ho)
                                        have hInsnPc : checkArm64Insn .erased cc (base + BitVec.ofNat 64 curOff)
                                            (.moveWide w .MOVK rd imm16 hw) st1 ops1 = some stM := by
                                          rw [← checkArm64Insn_pcIrrel .erased cc (base + BitVec.ofNat 64 curOff)
                                            (.moveWide w .MOVK rd imm16 hw) st1 ops1 rfl]
                                          exact hInsn0
                                        let FrameU :=
                                          StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills ∗
                                          tpidrOpt tpidrMode tp
                                        have hUndefStep := checkArm64AtomUndefLocs_sound (useTpidr := false) (svcNoTpidr := svcNoTpidr)
                                          cc (effErased ∗ ctx) envCtx { tlsBase := tp } fs (fun out _ => onExit out)
                                          (fun env'' => wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env'')
                                          FrameU (WpAtEff (fun out _ => onExit out) (base + BitVec.ofNat 64 curOff) cont)
                                          [l] st st1 remOps opsU env tr s hUndef (fun envU => by
                                            have hSimInsn := checkArm64Insn_soundOpt false .erased (effErased ∗ ctx) cc
                                              (base + BitVec.ofNat 64 curOff) (.moveWide w .MOVK rd imm16 hw) st1 stM ops1
                                              hInsnPc (fun _ => rfl)
                                              envCtx { tlsBase := tp } fs (fun out _ => onExit out) envU tr s
                                              (fun env' => wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                                                (fun out _ => onExit out) ops2' env' (fun env'' =>
                                                  wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env''))
                                            let FrameStep :=
                                              l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                                              StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp
                                            refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt false)
                                              (pc1 := base + BitVec.ofNat 64 curOff + 4#64)
                                              (mid := (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val,
                                                ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                                                L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                                                  (fs.withSpOffset stM.spOffset) stM.locMap stM.savedMap
                                                  stM.retState env' tr' s' ∗
                                                wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                                                  (fun out _ => onExit out) ops2' env' (fun env'' =>
                                                    wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env'')) ∗
                                                FrameStep) ?_ ?_
                                            · have hWpEq :
                                                wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                                                  (fun out _ => onExit out) opsU envU (fun env'' =>
                                                    wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env'') =
                                                wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                                                  (fun out _ => onExit out) ops1 envU (fun env' =>
                                                    wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                                                      (fun out _ => onExit out) ops2' env' (fun env'' =>
                                                        wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env'')) := by
                                                rw [← hApp]
                                                exact wpOps_append (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                                                  (fun out _ => onExit out) ops1 ops2' envU (fun env'' =>
                                                    wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env'')
                                              have hWpEnt :
                                                  wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                                                    (fun out _ => onExit out) opsU envU (fun env'' =>
                                                      wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env'') ⊢
                                                  wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                                                    (fun out _ => onExit out) ops1 envU (fun env' =>
                                                      wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                                                        (fun out _ => onExit out) ops2' env' (fun env'' =>
                                                          wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env'')) := by
                                                rw [hWpEq]; exact Entails.rfl
                                              refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
                                                (sepConj_mono_right _ hWpEnt))) ?_
                                              refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_step_erased (useTpidr := false) hCodeAt)) ?_
                                              refine Entails.trans
                                                (Q := (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                                                  arm64ModeCtx .erased ∗ arm64DecodedAt (base + BitVec.ofNat 64 curOff) (.moveWide w .MOVK rd imm16 hw) ∗
                                                  L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                                                    (fs.withSpOffset st1.spOffset) st1.locMap st1.savedMap st1.retState envU tr s ∗
                                                  wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                                                    (fun out _ => onExit out) ops1 envU (fun env' =>
                                                      wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                                                        (fun out _ => onExit out) ops2' env' (fun env'' =>
                                                          wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env''))) ∗
                                                  FrameStep)
                                                (by dsimp only [FrameU, FrameStep, StackRem]; sep_perm) ?_
                                              refine Entails.trans (sepConj_mono_left FrameStep
                                                (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                                                  (wpOps_arm64V4ArchOpt_to_arm64V4Arch svcNoTpidr .erased envCtx { tlsBase := tp } fs.ab
                                                    (fun out _ => onExit out) ops1 envU _)))))) ?_
                                              exact L0Machine.wpAtEffAt_frame (arm64L0MachineOpt false) FrameStep hSimInsn
                                            · rw [hNextPc]; simp only [sepExists_sepConj_left]
                                              apply sepExists_elim; intro s'; apply sepExists_elim; intro env'; apply sepExists_elim; intro tr'
                                              refine Entails.trans ?_
                                                (by rw [arm64L0MachineOpt_wpAtEff_eq]
                                                    exact ih n (Nat.lt_succ_self n) (curOff + 4) stM freeSlots d64Spills ops2' fs env' tr' s'
                                                      hCompat (slotPerm_of_savedRetEq (slotPerm_of_savedRetEq hSlots (checkArm64AtomUndefLocs_saved_ret hUndef)) (checkArm64Insn_saved_ret hInsn0))
                                                      (fun o ho => hOpsSub o (hSubR o ho)) hLive4 hNoD64_4 hChkStep
                                                      (hMkNoTp4 hSubR) (hMkNoSvc4 hSubR))
                                              dsimp only [FrameStep, StackRem]; sep_perm)
                                        refine Entails.trans ?_ hUndefStep
                                        dsimp only [FrameU, StackRem]; sep_perm
                        | MOVZ | MOVN => simp [checkArm64AtomMovkUndef] at hMovk
                    | _ => simp [checkArm64AtomMovkUndef] at hMovk
            | some r =>
                rcases r with ⟨st1, ops1, ops2⟩
                simp only [hStxrSplit] at hStepChk
                injection hStepChk with hEqTup
                have hStEq : st1 = st' := congrArg Prod.fst hEqTup
                have hFsEq : freeSlots = fs' := congrArg (fun x => x.2.1) hEqTup
                have hOpsEq : ops2 = opsRest := congrArg (fun x => x.2.2) hEqTup
                subst st1; subst fs'; subst ops2
                have ⟨hStxr0, hApp⟩ := findArm64StxrInsnSplit_sound cc
                  insn st st' remOps ops1 opsRest hStxrSplit
                have hSubR : ∀ o ∈ opsRest, o ∈ remOps := fun o ho => by rw [← hApp]; exact List.mem_append_right _ ho
                have hSimStxr := checkArm64StxrInsn_eff_soundOpt false .erased
                  (effErased ∗ ctx) cc (base + BitVec.ofNat 64 curOff)
                  insn st st' ops1 hStxr0
                  envCtx { tlsBase := tp } fs (fun out _ => onExit out) env tr s
                  (fun env' => wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                    (fun out _ => onExit out) opsRest env' (fun env'' =>
                      wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env''))
                let FrameStep :=
                  l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                  StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp
                refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt false)
                  (pc1 := base + BitVec.ofNat 64 curOff + 4#64)
                  (mid := (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val,
                    ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                    L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                      (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap
                      st'.retState env' tr' s' ∗
                    wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                      (fun out _ => onExit out) opsRest env' (fun env'' =>
                        wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env'')) ∗
                    FrameStep) ?_ ?_
                · have hWpApp := wpOps_append (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                    (fun out _ => onExit out) ops1 opsRest env (fun env'' =>
                      wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env'')
                  rw [← hApp, hWpApp]
                  refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_step_erased (useTpidr := false) hCodeAt)) ?_
                  refine Entails.trans
                    (Q := (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                      arm64ModeCtx .erased ∗ arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗
                      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                        (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
                      wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                        (fun out _ => onExit out) ops1 env (fun env' =>
                          wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                            (fun out _ => onExit out) opsRest env' (fun env'' =>
                              wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env''))) ∗
                      FrameStep)
                    (by dsimp only [FrameStep, StackRem]; sep_perm) ?_
                  refine Entails.trans (sepConj_mono_left FrameStep
                    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                      (wpOps_arm64V4ArchOpt_to_arm64V4Arch svcNoTpidr .erased envCtx { tlsBase := tp } fs.ab
                        (fun out _ => onExit out) ops1 env _)))))) ?_
                  exact L0Machine.wpAtEffAt_frame (arm64L0MachineOpt false) FrameStep hSimStxr
                · rw [hNextPc]; simp only [sepExists_sepConj_left]
                  apply sepExists_elim; intro s'; apply sepExists_elim; intro env'; apply sepExists_elim; intro tr'
                  refine Entails.trans ?_
                    (by rw [arm64L0MachineOpt_wpAtEff_eq]
                        exact ih n (Nat.lt_succ_self n) (curOff + 4) st' freeSlots d64Spills opsRest fs env' tr' s'
                          hCompat (slotPerm_of_savedRetEq hSlots (checkArm64StxrInsn_saved_ret hStxr0))
                          (fun o ho => hOpsSub o (hSubR o ho)) hLive4 hNoD64_4 hChkStep
                          (hMkNoTp4 hSubR) (hMkNoSvc4 hSubR))
                  dsimp only [FrameStep, StackRem]; sep_perm
        | some r =>
          rcases r with ⟨st1, ops1, ops2⟩
          simp only [hExtSplit] at hStepChk
          injection hStepChk with hEqTup
          have hStEq : st1 = st' := congrArg Prod.fst hEqTup
          have hFsEq : freeSlots = fs' := congrArg (fun x => x.2.1) hEqTup
          have hOpsEq : ops2 = opsRest := congrArg (fun x => x.2.2) hEqTup
          subst st1; subst fs'; subst ops2
          have ⟨hExt0, hApp⟩ := findArm64MemExtInsnSplit_sound cc
            (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
            insn st st' remOps ops1 opsRest hExtSplit
          have hSubR : ∀ o ∈ opsRest, o ∈ remOps := fun o ho => by rw [← hApp]; exact List.mem_append_right _ ho
          have hBaseOk : ∀ baseOff,
              some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks) = some baseOff →
              fs.ab 0 = fs.entrySp + intToBv64 baseOff ∧ fs.entrySp.toNat % 16 = 0 := by
            intro baseOff hEqB
            injection hEqB with hEqB'; subst hEqB'
            exact ⟨by rw [fsCompatOpt_ab hCompat, fsCompatOpt_entrySp hCompat, hAb0],
                   by rw [fsCompatOpt_entrySp hCompat]; exact hSp0Al⟩
          have hSimExt := checkArm64MemExtInsn_soundOpt false .erased (effErased ∗ ctx) cc
            (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
            (base + BitVec.ofNat 64 curOff) insn st st' ops1 hExt0
            envCtx { tlsBase := tp } fs (fun out _ => onExit out) env tr s
            (fun env' => wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
              (fun out _ => onExit out) opsRest env' (fun env'' =>
                wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env''))
            hBaseOk
          let FrameStep :=
            l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
            StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp
          refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt false)
            (pc1 := base + BitVec.ofNat 64 curOff + 4#64)
            (mid := (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val,
              ∃ₛ tr' : List (AsmCore.Effect RegWidth),
              L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap
                st'.retState env' tr' s' ∗
              wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                (fun out _ => onExit out) opsRest env' (fun env'' =>
                  wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env'')) ∗
              FrameStep) ?_ ?_
          · have hWpApp := wpOps_append (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
              (fun out _ => onExit out) ops1 opsRest env (fun env'' =>
                wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env'')
            rw [← hApp, hWpApp]
            refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_step_erased (useTpidr := false) hCodeAt)) ?_
            refine Entails.trans
              (Q := (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                arm64ModeCtx .erased ∗ arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗
                L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                  { fs with spOffset := st.spOffset } st.locMap st.savedMap st.retState env tr s ∗
                wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                  (fun out _ => onExit out) ops1 env (fun env' =>
                    wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                      (fun out _ => onExit out) opsRest env' (fun env'' =>
                        wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env''))) ∗
                FrameStep)
              (by dsimp only [FrameStep, StackRem, FrameState.withSpOffset]; sep_perm) ?_
            refine Entails.trans (sepConj_mono_left FrameStep
              (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                (wpOps_arm64V4ArchOpt_to_arm64V4Arch svcNoTpidr .erased envCtx { tlsBase := tp } fs.ab
                  (fun out _ => onExit out) ops1 env _)))))) ?_
            exact L0Machine.wpAtEffAt_frame (arm64L0MachineOpt false) FrameStep hSimExt
          · rw [hNextPc]; simp only [sepExists_sepConj_left]
            apply sepExists_elim; intro s'; apply sepExists_elim; intro env'; apply sepExists_elim; intro tr'
            refine Entails.trans ?_
              (by rw [arm64L0MachineOpt_wpAtEff_eq]
                  exact ih n (Nat.lt_succ_self n) (curOff + 4) st' freeSlots d64Spills opsRest fs env' tr' s'
                    hCompat (slotPerm_of_savedRetEq hSlots (checkArm64MemExtInsn_saved_ret hExt0))
                    (fun o ho => hOpsSub o (hSubR o ho)) hLive4 hNoD64_4 hChkStep
                    (hMkNoTp4 hSubR) (hMkNoSvc4 hSubR))
            dsimp only [FrameStep, StackRem, FrameState.withSpOffset]; sep_perm
    | some r =>
        rcases r with ⟨st1, ops1, ops2⟩
        simp only [hSplit] at hStepChk
        injection hStepChk with hEqTup
        have hStEq : st1 = st' := congrArg Prod.fst hEqTup
        have hFsEq : freeSlots = fs' := congrArg (fun x => x.2.1) hEqTup
        have hOpsEq : ops2 = opsRest := congrArg (fun x => x.2.2) hEqTup
        subst st1; subst fs'; subst ops2
        have ⟨hInsn0, hApp⟩ := findArm64InsnSplit_sound .erased cc 0#64 insn st st' remOps ops1 opsRest hSplit
        have hSubR : ∀ o ∈ opsRest, o ∈ remOps := fun o ho => by rw [← hApp]; exact List.mem_append_right _ ho
        have hSub1 : ∀ o ∈ ops1, o ∈ remOps := fun o ho => by rw [← hApp]; exact List.mem_append_left _ ho
        have hInsnPc : checkArm64Insn .erased cc (base + BitVec.ofNat 64 curOff) insn st ops1 = some st' := by
          rw [← checkArm64Insn_pcIrrel .erased cc (base + BitVec.ofNat 64 curOff) insn st ops1 hPcIrr]
          exact hInsn0
        by_cases hInsnNoTp : insnUsesTpidr insn = false
        · have hSimInsn := checkArm64Insn_soundOpt false .erased (effErased ∗ ctx) cc
            (base + BitVec.ofNat 64 curOff) insn st st' ops1 hInsnPc (fun _ => hInsnNoTp)
            envCtx { tlsBase := tp } fs (fun out _ => onExit out) env tr s
            (fun env' => wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
              (fun out _ => onExit out) opsRest env' (fun env'' =>
                wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env''))
          let FrameStep :=
            l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
            StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp
          refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt false)
            (pc1 := base + BitVec.ofNat 64 curOff + 4#64)
            (mid := (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val,
              ∃ₛ tr' : List (AsmCore.Effect RegWidth),
              L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap
                st'.retState env' tr' s' ∗
              wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                (fun out _ => onExit out) opsRest env' (fun env'' =>
                  wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env'')) ∗
              FrameStep) ?_ ?_
          · have hWpApp := wpOps_append (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
              (fun out _ => onExit out) ops1 opsRest env (fun env'' =>
                wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env'')
            rw [← hApp, hWpApp]
            refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_step_erased (useTpidr := false) hCodeAt)) ?_
            refine Entails.trans
              (Q := (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                arm64ModeCtx .erased ∗ arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗
                L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                  (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
                wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                  (fun out _ => onExit out) ops1 env (fun env' =>
                    wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                      (fun out _ => onExit out) opsRest env' (fun env'' =>
                        wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env''))) ∗
                FrameStep)
              (by dsimp only [FrameStep, StackRem]; sep_perm) ?_
            refine Entails.trans (sepConj_mono_left FrameStep
              (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                (wpOps_arm64V4ArchOpt_to_arm64V4Arch svcNoTpidr .erased envCtx { tlsBase := tp } fs.ab
                  (fun out _ => onExit out) ops1 env _)))))) ?_
            exact L0Machine.wpAtEffAt_frame (arm64L0MachineOpt false) FrameStep hSimInsn
          · rw [hNextPc]; simp only [sepExists_sepConj_left]
            apply sepExists_elim; intro s'; apply sepExists_elim; intro env'; apply sepExists_elim; intro tr'
            refine Entails.trans ?_
              (by rw [arm64L0MachineOpt_wpAtEff_eq]
                  exact ih n (Nat.lt_succ_self n) (curOff + 4) st' freeSlots d64Spills opsRest fs env' tr' s'
                    hCompat (slotPerm_of_savedRetEq hSlots (checkArm64Insn_saved_ret hInsn0))
                    (fun o ho => hOpsSub o (hSubR o ho)) hLive4 hNoD64_4 hChkStep
                    (hMkNoTp4 hSubR) (hMkNoSvc4 hSubR))
            dsimp only [FrameStep, StackRem]; sep_perm
        · -- `insnUsesTpidr insn = true` in `checkArm64Insn` => must be `MRS rt, TPIDR_EL0`
          have hIsMrs : ∃ rt, insn = .sysReg true 0x5e82#15 rt := by
            cases insn with
            | sysReg isRead sysCode rt =>
                cases isRead with
                | false => simp [insnUsesTpidr] at hInsnNoTp
                | true =>
                    by_cases hC : sysCode = 0x5e82#15
                    · subst hC; exact ⟨rt, rfl⟩
                    · simp [insnUsesTpidr, hC] at hInsnNoTp
            | system isHvc imm =>
                have hRaw : arm64RawClassify (.system isHvc imm) = none := rfl
                simp [checkArm64Insn, checkArm64AluInsn, checkArm64FlagsInsn, checkArm64MemInsn,
                  checkArm64SimdMemInsn, hRaw] at hInsnPc
                rcases ops1 with _ | ⟨_, _ | _⟩ <;> cases hInsnPc
            | _ => simp [insnUsesTpidr] at hInsnNoTp
          rcases hIsMrs with ⟨rt, rfl⟩
          cases hTpM : tpidrMode with
          | some dqTp =>
              let FrameMrs := StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills
              have hWpApp := wpOps_append (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                (fun out _ => onExit out) ops1 opsRest env (fun env'' =>
                  wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env'')
              have hFrameOp := wpOps_frame_l arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                (fun out _ => onExit out)
                (fun R0 nr0 args0 k0 => arm64WpSyscall_frame .erased { tlsBase := tp } (fun out _ => onExit out) R0 nr0 args0 k0)
                FrameMrs ops1 env
                (fun env' => wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                  (fun out _ => onExit out) opsRest env' (fun env'' =>
                    wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env''))
              have hStep := checkArm64AtomMrsTpidr_step (ctx := ctx) (cc := cc)
                (pc := base + BitVec.ofNat 64 curOff) (rt := rt)
                (st := st) (st' := st') (ops := ops1)
                (onExit := onExit) (envCtx := envCtx) (dqTp := dqTp) (tp := tp)
                (fs := fs) (env := env) (tr := tr) (s := s)
                (k := fun env' => FrameMrs ∗
                  wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                    (fun out _ => onExit out) opsRest env' (fun env'' =>
                      wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env''))
                (cont := cont) hCodeAt hInsnPc
                (fun s' env' => by
                  rw [hNextPc]
                  exact Entails.trans (by rw [hTpM]; dsimp only [FrameMrs, StackRem, tpidrOpt]; sep_perm)
                    (ih n (Nat.lt_succ_self n) (curOff + 4) st' freeSlots d64Spills opsRest fs env' tr s'
                      hCompat (slotPerm_of_savedRetEq hSlots (checkArm64Insn_saved_ret hInsn0))
                      (fun o ho => hOpsSub o (hSubR o ho)) hLive4 hNoD64_4 hChkStep
                      (fun h => by rw [hTpM] at h; cases h) (hMkNoSvc4 hSubR)))
              dsimp only [BlockInsnsGoal]
              rw [← hApp, hWpApp]
              refine Entails.trans (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                  L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                    st.locMap st.savedMap st.retState env tr s ∗
                  tpidrOwn dqTp tp ∗
                  (FrameMrs ∗ wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                    (fun out _ => onExit out) ops1 env (fun env' =>
                      wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                        (fun out _ => onExit out) opsRest env' (fun env'' =>
                          wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env''))))
                (by dsimp only [FrameMrs, StackRem, tpidrOpt]; sep_perm) ?_
              refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                (Entails.trans (sepConj_mono_right _
                  (wpOps_arm64V4ArchOpt_to_arm64V4Arch svcNoTpidr .erased envCtx { tlsBase := tp } fs.ab
                    (fun out _ => onExit out) ops1 env _)) hFrameOp)))) hStep
          | none =>
              rcases hNoTp hTpM with hNoMrsC | hNoTlsRem
              · exfalso; have := (hNoMrsTpSplit hNoMrsC).1; simp [insnReadsTpidr] at this
              · have ⟨hOps1Nil, hZr, hStEq'⟩ := arm64_noTls_of_checkInsn hInsnPc (hSubAll hSub1 hNoTlsRem)
                subst hOps1Nil; subst st'
                simp only [List.nil_append] at hApp; subst opsRest
                haveI : SepPersistent (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx)) :=
                  l1Ctx_pers (arm64L0MachineOpt false) .erased (effErased ∗ ctx)
                have hCtxDup : l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ⊢
                    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                     effErased ∗ arm64DecodedAt (base + BitVec.ofNat 64 curOff) (.sysReg true 0x5e82#15 rt)) := by
                  have hED : l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ⊢
                      (effErased ∗ arm64DecodedAt (base + BitVec.ofNat 64 curOff) (.sysReg true 0x5e82#15 rt)) := by
                    simp only [l1Ctx, v4_sepConj, v4_pers]
                    exact Entails.trans (sepConj_elim_left _ _) (Entails.trans (pers_elim _) (sepConj_mono_right _ hCodeAt))
                  exact Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ hED)
                refine Entails.trans (sepConj_mono_left _ hCtxDup) ?_
                simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
                  arm64L0MachineOpt_leakRes_erased, arm64StateOwnOpt, arm64TpidrOwnOpt, v4_sepConj, v4_pure]
                refine Entails.trans (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                    s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗ _) (by sep_perm) ?_
                refine pure_sepConj_elim_left fun hP => ?_
                let FrameMrs := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                  PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt false) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                  StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills ∗
                  wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                    remOps env (fun env'' => wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env'')
                have hStep := arm64_step_mrs_tpidr_xzr_wp (onExit := onExit)
                  (pc := base + BitVec.ofNat 64 curOff) (rt := rt) (rb := MachineRegs.ofState s) hZr
                refine Entails.trans (Q := (effErased ∗ arm64DecodedAt (base + BitVec.ofNat 64 curOff)
                    (.sysReg true 0x5e82#15 rt) ∗ regsOwn (MachineRegs.ofState s)) ∗ FrameMrs)
                  (by dsimp only [FrameMrs, StackRem, tpidrOpt]; sep_perm) ?_
                refine Entails.trans (sepConj_mono_left FrameMrs hStep) ?_
                refine Entails.trans (wpAtEff_frame FrameMrs) (Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_)
                refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_)) wpAtEff_bind
                refine Entails.trans (sepConj_elim_right _ _) ?_
                rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hPc' => ?_; subst hPc'; rw [hNextPc]
                refine Entails.trans ?_
                  (ih n (Nat.lt_succ_self n) (curOff + 4) st freeSlots d64Spills remOps fs env tr s
                    hCompat hSlots hOpsSub hLive4 hNoD64_4 hChkStep (fun _ => Or.inr hNoTlsRem) (hMkNoSvc4 fun _ h => h))
                simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
                  arm64L0MachineOpt_leakRes_erased, arm64StateOwnOpt, arm64TpidrOwnOpt, v4_sepConj, v4_pure,
                  tpidrOpt, hTpM, Bool.false_eq_true, ↓reduceIte, sepConj_emp, emp_sepConj]
                refine Entails.trans
                  (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                    (regsOwn (MachineRegs.ofState s) ∗
                      PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                      retAddrRes (arm64L0MachineOpt false) cc (fs.withSpOffset st.spOffset) st.retState s) ∗
                    StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills ∗
                    wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                      remOps env (fun env'' => wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env''))
                  (by dsimp only [FrameMrs, StackRem]; sep_perm) ?_
                refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
                refine pure_sepConj_intro_left hP (by sep_perm)
  · simp at hStepChk

private theorem checkArm64AtomBlockInsns_sound_nonReloc_stepProEpi
    {tpidrMode : Option Dfrac} {exactPres svcNoTpidr : Bool} {outerFlavor : AbiFlavor} {trackSlots : Bool}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {fn : V4Fn}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {rb0 : MachineRegs} {cap maxCalleeStack : Nat}
    {calleeStack tailAllocStack : Arm64AtomCalleeDesc → Nat}
    {indCalleeStack : Arm64IndCallDesc → Nat}
    {indCalleeExtStack tailAllocIndStack : Arm64IndCalleeDesc → Nat}
    {ab : AllocaId → BitVec 64} {blkId : BlockId} {blkOps : List Op} {term : Term}
    {post tailPost : List Val → SepProp}
    {jump : BlockId → List Val → SepProp} {cont : BitVec 64 → SepProp}
    (H : BlockInsnsHyps tpidrMode exactPres outerFlavor trackSlots atom pl ctx ccTable cc hints fn onExit onUnwind envCtx tp rb0 cap maxCalleeStack calleeStack tailAllocStack indCalleeStack indCalleeExtStack tailAllocIndStack ab blkId blkOps term post tailPost jump cont)
    (n curOff : Nat) (st : Arm64StepState) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int)) (remOps : List Op)
    (fs : FrameState Arm64Loc) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
    (s : _root_.Arm64.State)
    (insn : _root_.Arm64.Instr)
    (st' : Arm64StepState) (fs' : List Int) (opsRest : List Op)
    (hCompat : FsCompatOpt exactPres rb0 ab fs)
    (hSlots : SlotPermInv trackSlots hints st.savedMap st.retState freeSlots d64Spills)
    (hOpsSub : ∀ o ∈ remOps, o ∈ blkOps)
    (hLive : ∀ i < n + 1, isLiveAtomOffset hints (curOff + i * 4))
    (hNoD64 : exactPres = true → ∀ i < n + 1, (relocSiteAt atom.relocs (curOff + i * 4)).isNone = true →
      match _root_.Arm64.decode (word32OfBytesLE atom.bytes (curOff + i * 4)) with
      | some (.ldrSimd .D64 vt _) => !arm64IsD8To15 vt = true
      | some (.ldpSimd .D64 vt1 vt2 _) => (!arm64IsD8To15 vt1 || !arm64IsD8To15 vt2) = true
      | _ => True)
    (hNoTp : tpidrMode = none →
      checkAtomNoMrsTpidrBlockInsnsSlow atom (n + 1) curOff = true ∨
      remOps.all (fun op => !opUsesTlsBase op) = true)
    (hNoSvc : svcNoTpidr = true ∨ tpidrMode = some .discarded ∨
      (tpidrMode = none ∧ checkAtomNoTpidrBlockInsnsSlow atom (n + 1) curOff = true) ∨
      remOps.all (fun op => !opUsesSyscall op) = true)
    (hCodeAt : ctx ⊢ arm64DecodedAt (pl.atomAddr atom.id + BitVec.ofNat 64 curOff) insn)
    (hNoTpSplit : checkAtomNoTpidrBlockInsnsSlow atom (n + 1) curOff = true →
      insnUsesTpidr insn = false ∧ checkAtomNoTpidrBlockInsnsSlow atom n (curOff + 4) = true)
    (hNoMrsTpSplit : checkAtomNoMrsTpidrBlockInsnsSlow atom (n + 1) curOff = true →
      insnReadsTpidr insn = false ∧ checkAtomNoMrsTpidrBlockInsnsSlow atom n (curOff + 4) = true)
    (hStepChk : checkArm64AtomNoRelocStep cc
      (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
      insn st freeSlots remOps = some (st', fs', opsRest))
    (hChkStep : checkArm64AtomBlockInsnsSlow atom ccTable cc hints (mcfgOfBase 0#64 fn.entry hints.blocks)
      (frameChunksInitSlots hints.frameBaseOff hints.chunks) term
      n (curOff + 4) st' fs' d64Spills opsRest = true)
    (ih : ∀ m < n + 1, BlockInsnsSlowPropAt (fun off' => curOff < off' ∧ off' ≤ curOff + 16) tpidrMode exactPres svcNoTpidr trackSlots atom pl ctx ccTable cc hints fn onExit envCtx tp rb0 cap ab blkId blkOps term post tailPost jump cont m) :
    BlockInsnsGoal tpidrMode svcNoTpidr atom pl ctx cc hints onExit envCtx tp rb0 cap blkId term post tailPost jump cont curOff st freeSlots d64Spills remOps fs env tr s := by
  have hSp0Al := H.hSp0Al
  let base := pl.atomAddr atom.id
  let StackRem := StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗ frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks
  have hNextPc : (base + BitVec.ofNat 64 curOff) + 4#64 = base + BitVec.ofNat 64 (curOff + 4) := blockInsns_nextPc base curOff 4
  have hLive4 : ∀ i < n, isLiveAtomOffset hints (curOff + 4 + i * 4) := blockInsns_liveShift (m := n) (k := 1) (by omega) hLive
  have hNoD64_4 : exactPres = true → ∀ i < n, (relocSiteAt atom.relocs (curOff + 4 + i * 4)).isNone = true → match _root_.Arm64.decode (word32OfBytesLE atom.bytes (curOff + 4 + i * 4)) with | some (.ldrSimd .D64 vt _) => !arm64IsD8To15 vt = true | some (.ldpSimd .D64 vt1 vt2 _) => (!arm64IsD8To15 vt1 || !arm64IsD8To15 vt2) = true | _ => True := blockInsns_noD64Shift (m := n) (k := 1) (by omega) hNoD64
  have hSubAll : ∀ {opsRest : List Op} {p : Op → Bool}, (∀ o ∈ opsRest, o ∈ remOps) → remOps.all p = true → opsRest.all p = true := fun hSub hAll => List.all_eq_true.mpr fun o ho => List.all_eq_true.mp hAll o (hSub o ho)
  have hStepChkOrig := hStepChk
  have hMkNoTp4 : ∀ {opsRest : List Op}, (∀ o ∈ opsRest, o ∈ remOps) →
      (tpidrMode = none → checkAtomNoMrsTpidrBlockInsnsSlow atom n (curOff + 4) = true ∨
        opsRest.all (fun o => !opUsesTlsBase o) = true) :=
    fun hSub hF => (hNoTp hF).imp (fun h => (hNoMrsTpSplit h).2) (hSubAll hSub)
  have hMkNoSvc4 : ∀ {opsRest : List Op}, (∀ o ∈ opsRest, o ∈ remOps) →
      (svcNoTpidr = true ∨ tpidrMode = some .discarded ∨
        (tpidrMode = none ∧ checkAtomNoTpidrBlockInsnsSlow atom n (curOff + 4) = true) ∨
        opsRest.all (fun o => !opUsesSyscall o) = true) := fun hSub => by
    rcases hNoSvc with hS0 | h | ⟨hN, hT⟩ | hS
    · exact Or.inl hS0
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨hN, (hNoTpSplit hT).2⟩))
    · exact Or.inr (Or.inr (Or.inr (hSubAll hSub hS)))
  unfold checkArm64AtomNoRelocStep at hStepChk
  -- Branch 1: Prologue STP spill
  cases hPro : checkArm64PrologueStpSpill cc insn st with
  | some p =>
      rcases p with ⟨eaOff, st1⟩
      simp only [hPro] at hStepChk
      split at hStepChk
      · rename_i hSpOff16
        have hSpOffMod : st.spOffset % 16 = 0 := of_decide_eq_true hSpOff16
        cases hRem1 : removeSlot? eaOff freeSlots with
        | none => simp only [hRem1] at hStepChk; cases hStepChk
        | some fs1 =>
            simp only [hRem1] at hStepChk
            cases hRem2 : removeSlot? (eaOff + 8) fs1 with
            | none => simp only [hRem2] at hStepChk; cases hStepChk
            | some fs2 =>
                simp only [hRem2] at hStepChk
                injection hStepChk with hEqTup
                have hStEq : st1 = st' := congrArg Prod.fst hEqTup
                have hFsEq : fs2 = fs' := congrArg (fun x => x.2.1) hEqTup
                have hOpsEq : remOps = opsRest := congrArg (fun x => x.2.2) hEqTup
                subst st1; subst fs2; subst opsRest
                have hSpEntry : fs.entrySp = rb0.sp := fsCompatOpt_entrySp hCompat
                refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _
                  (l1StepRelFalse_peek_sp tp cc fs st env tr s))) ?_
                refine Entails.trans (Q := ⌜s.sp = fs.entrySp + intToBv64 st.spOffset⌝ ∗ _)
                  (by sep_perm) (pure_sepConj_elim_left fun hSpEq => ?_)
                have hSpAl : (s.sp &&& 0xf#64) == 0#64 := by
                  rw [hSpEq, hSpEntry]; exact sp_aligned_of_offset hSp0Al hSpOffMod
                have hSlotSplit : freeSlotsRes rb0.sp freeSlots =
                    (ptsToUninit (fs.entrySp + intToBv64 eaOff) 8 ∗
                     ptsToUninit (fs.entrySp + intToBv64 (eaOff + 8)) 8 ∗
                     freeSlotsRes rb0.sp fs') := by
                  rw [hSpEntry, removeSlot?_sound rb0.sp hRem1, removeSlot?_sound rb0.sp hRem2]
                have hSimPro := checkArm64PrologueStpSpill_soundOpt false .erased
                  (effErased ∗ ctx) { tlsBase := tp } cc (fun out _ => onExit out)
                  (base + BitVec.ofNat 64 curOff) insn st st' eaOff fs env tr s hPro hSpAl
                let FrameStep :=
                  l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                  StackRem ∗ freeSlotsRes rb0.sp fs' ∗ d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp ∗
                  wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                    (fun out _ => onExit out) remOps env (fun env' =>
                      wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env')
                refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt false)
                  (pc1 := base + BitVec.ofNat 64 curOff + 4#64)
                  (mid := (∃ₛ s' : _root_.Arm64.State, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                    L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                      { fs with spOffset := st'.spOffset } st'.locMap st'.savedMap
                      st'.retState env tr' s') ∗ FrameStep) ?_ ?_
                · rw [hSlotSplit]
                  refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_step_erased (useTpidr := false) hCodeAt)) ?_
                  refine Entails.trans
                    (Q := (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                      arm64ModeCtx .erased ∗ arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗
                      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                        { fs with spOffset := st.spOffset } st.locMap st.savedMap st.retState env tr s ∗
                      (ptsToUninit (fs.entrySp + intToBv64 eaOff) 8 ∗
                       ptsToUninit (fs.entrySp + intToBv64 (eaOff + 8)) 8)) ∗ FrameStep)
                    (by dsimp only [FrameStep, StackRem, FrameState.withSpOffset]; sep_perm) ?_
                  refine Entails.trans
                    (sepConj_mono_left FrameStep
                      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                        (sepConj_mono_right _ (sepConj_mono (ptsToUninit_to_wpWritable _ _) (ptsToUninit_to_wpWritable _ _))))))) ?_
                  simp only [emp_sepConj] at hSimPro
                  exact L0Machine.wpAtEffAt_frame (arm64L0MachineOpt false) FrameStep hSimPro
                · rw [hNextPc]; simp only [sepExists_sepConj_left]
                  apply sepExists_elim; intro s'; apply sepExists_elim; intro tr'
                  refine Entails.trans ?_
                    (by rw [arm64L0MachineOpt_wpAtEff_eq]
                        exact ih n (Nat.lt_succ_self n) (curOff + 4) st' fs' d64Spills remOps fs env tr' s'
                          hCompat (checkArm64PrologueStpSpill_slotPerm hPro hRem1 hRem2 hSlots)
                          hOpsSub hLive4 hNoD64_4 hChkStep (hMkNoTp4 fun _ h => h) (hMkNoSvc4 fun _ h => h))
                  dsimp only [FrameStep, StackRem, FrameState.withSpOffset]; sep_perm
      · simp at hStepChk
  | none =>
  simp only [hPro] at hStepChk
  -- Branch 1b: Prologue STR spill
  cases hProStr : checkArm64PrologueStrSpill cc insn st with
  | some p =>
      rcases p with ⟨eaOff, st1⟩
      simp only [hProStr] at hStepChk
      split at hStepChk
      · rename_i hSpOff16
        have hSpOffMod : st.spOffset % 16 = 0 := of_decide_eq_true hSpOff16
        cases hRem1 : removeSlot? eaOff freeSlots with
        | none => simp only [hRem1] at hStepChk; cases hStepChk
        | some fs1 =>
            simp only [hRem1] at hStepChk
            injection hStepChk with hEqTup
            have hStEq : st1 = st' := congrArg Prod.fst hEqTup
            have hFsEq : fs1 = fs' := congrArg (fun x => x.2.1) hEqTup
            have hOpsEq : remOps = opsRest := congrArg (fun x => x.2.2) hEqTup
            subst st1; subst fs1; subst opsRest
            have hSpEntry : fs.entrySp = rb0.sp := fsCompatOpt_entrySp hCompat
            refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _
              (l1StepRelFalse_peek_sp tp cc fs st env tr s))) ?_
            refine Entails.trans (Q := ⌜s.sp = fs.entrySp + intToBv64 st.spOffset⌝ ∗ _)
              (by sep_perm) (pure_sepConj_elim_left fun hSpEq => ?_)
            have hSpAl : (s.sp &&& 0xf#64) == 0#64 := by
              rw [hSpEq, hSpEntry]; exact sp_aligned_of_offset hSp0Al hSpOffMod
            have hSlotSplit : freeSlotsRes rb0.sp freeSlots =
                (ptsToUninit (fs.entrySp + intToBv64 eaOff) 8 ∗ freeSlotsRes rb0.sp fs') := by
              rw [hSpEntry, removeSlot?_sound rb0.sp hRem1]
            have hSimPro := checkArm64PrologueStrSpill_soundOpt false .erased
              (effErased ∗ ctx) { tlsBase := tp } cc (fun out _ => onExit out)
              (base + BitVec.ofNat 64 curOff) insn st st' eaOff fs env tr s hProStr hSpAl
            let FrameStep :=
              l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
              StackRem ∗ freeSlotsRes rb0.sp fs' ∗ d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp ∗
              wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                (fun out _ => onExit out) remOps env (fun env' =>
                  wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env')
            refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt false)
              (pc1 := base + BitVec.ofNat 64 curOff + 4#64)
              (mid := (∃ₛ s' : _root_.Arm64.State, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                  { fs with spOffset := st'.spOffset } st'.locMap st'.savedMap
                  st'.retState env tr' s') ∗ FrameStep) ?_ ?_
            · rw [hSlotSplit]
              refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_step_erased (useTpidr := false) hCodeAt)) ?_
              refine Entails.trans
                (Q := (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                  arm64ModeCtx .erased ∗ arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗
                  L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                    { fs with spOffset := st.spOffset } st.locMap st.savedMap st.retState env tr s ∗
                  ptsToUninit (fs.entrySp + intToBv64 eaOff) 8) ∗ FrameStep)
                (by dsimp only [FrameStep, StackRem, FrameState.withSpOffset]; sep_perm) ?_
              refine Entails.trans
                (sepConj_mono_left FrameStep
                  (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                    (sepConj_mono_right _ (ptsToUninit_to_wpWritable _ _)))))) ?_
              simp only [emp_sepConj] at hSimPro
              exact L0Machine.wpAtEffAt_frame (arm64L0MachineOpt false) FrameStep hSimPro
            · rw [hNextPc]; simp only [sepExists_sepConj_left]
              apply sepExists_elim; intro s'; apply sepExists_elim; intro tr'
              refine Entails.trans ?_
                (by rw [arm64L0MachineOpt_wpAtEff_eq]
                    exact ih n (Nat.lt_succ_self n) (curOff + 4) st' fs' d64Spills remOps fs env tr' s'
                      hCompat (checkArm64PrologueStrSpill_slotPerm hProStr hRem1 hSlots)
                      hOpsSub hLive4 hNoD64_4 hChkStep (hMkNoTp4 fun _ h => h) (hMkNoSvc4 fun _ h => h))
              dsimp only [FrameStep, StackRem, FrameState.withSpOffset]; sep_perm
      · simp at hStepChk
  | none =>
  simp only [hProStr] at hStepChk
  -- Branch 2: Epilogue LDP reload
  cases hEpi : checkArm64EpilogueLdpReload cc insn st with
  | some p =>
      rcases p with ⟨eaOff, st1⟩
      simp only [hEpi] at hStepChk
      split at hStepChk
      · rename_i hSpOff16
        have hSpOffMod : st.spOffset % 16 = 0 := of_decide_eq_true hSpOff16
        injection hStepChk with hEqTup
        have hStEq : st1 = st' := congrArg Prod.fst hEqTup
        have hFsEq : eaOff :: (eaOff + 8) :: freeSlots = fs' := congrArg (fun x => x.2.1) hEqTup
        have hOpsEq : remOps = opsRest := congrArg (fun x => x.2.2) hEqTup
        subst st1; subst fs'; subst opsRest
        have hSpEntry : fs.entrySp = rb0.sp := fsCompatOpt_entrySp hCompat
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _
          (l1StepRelFalse_peek_sp tp cc fs st env tr s))) ?_
        refine Entails.trans (Q := ⌜s.sp = fs.entrySp + intToBv64 st.spOffset⌝ ∗ _)
          (by sep_perm) (pure_sepConj_elim_left fun hSpEq => ?_)
        have hSpAl : (s.sp &&& 0xf#64) == 0#64 := by
          rw [hSpEq, hSpEntry]; exact sp_aligned_of_offset hSp0Al hSpOffMod
        have hSimEpi := checkArm64EpilogueLdpReload_soundOpt false .erased
          (effErased ∗ ctx) { tlsBase := tp } cc (fun out _ => onExit out)
          (base + BitVec.ofNat 64 curOff) insn st st' eaOff fs env tr s hEpi hSpAl
          (fsCompatOpt_savedPreserved_ty hCompat)
        let FrameStep :=
          l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
          StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp ∗
          wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
            (fun out _ => onExit out) remOps env (fun env' =>
              wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env')
        refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt false)
          (pc1 := base + BitVec.ofNat 64 curOff + 4#64)
          (mid := (∃ₛ s' : _root_.Arm64.State, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
            ∃ₛ bs1 : List (BitVec 8), ∃ₛ bs2 : List (BitVec 8),
            ⌜bs1.length = 8 ∧ bs2.length = 8⌝ ∗
            L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
              { fs with spOffset := st'.spOffset } st'.locMap st'.savedMap
              st'.retState env tr' s' ∗
            ptsTo (fs.entrySp + intToBv64 eaOff) .full bs1 ∗
            ptsTo (fs.entrySp + intToBv64 (eaOff + 8)) .full bs2) ∗ FrameStep) ?_ ?_
        · refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_step_erased (useTpidr := false) hCodeAt)) ?_
          refine Entails.trans
            (Q := (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
              arm64ModeCtx .erased ∗ arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗
              L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                { fs with spOffset := st.spOffset } st.locMap st.savedMap st.retState env tr s) ∗ FrameStep)
            (by dsimp only [FrameStep, StackRem, FrameState.withSpOffset]; sep_perm) ?_
          simp only [emp_sepConj] at hSimEpi
          exact L0Machine.wpAtEffAt_frame (arm64L0MachineOpt false) FrameStep hSimEpi
        · rw [hNextPc]; simp only [sepExists_sepConj_left]
          apply sepExists_elim; intro s'; apply sepExists_elim; intro tr'
          apply sepExists_elim; intro bs1; apply sepExists_elim; intro bs2
          rw [sepConj_assoc]
          refine pure_sepConj_elim_left fun ⟨hl1, hl2⟩ => ?_
          have hb1 : ptsTo (fs.entrySp + intToBv64 eaOff) .full bs1 ⊢
              |==> ptsToUninit (rb0.sp + intToBv64 eaOff) 8 := by
            rw [hSpEntry, ← hl1]; exact ptsTo_uninit_of_full _ _
          have hb2 : ptsTo (fs.entrySp + intToBv64 (eaOff + 8)) .full bs2 ⊢
              |==> ptsToUninit (rb0.sp + intToBv64 (eaOff + 8)) 8 := by
            rw [hSpEntry, ← hl2]; exact ptsTo_uninit_of_full _ _
          have hbPair : (ptsTo (fs.entrySp + intToBv64 eaOff) .full bs1 ∗
              ptsTo (fs.entrySp + intToBv64 (eaOff + 8)) .full bs2) ⊢
              |==> (ptsToUninit (rb0.sp + intToBv64 eaOff) 8 ∗
                    ptsToUninit (rb0.sp + intToBv64 (eaOff + 8)) 8) :=
            Entails.trans (sepConj_mono hb1 hb2)
              (Entails.trans (bupd_frame_r _ _)
                (Entails.trans (bupd_mono (bupd_frame_l _ _)) (Entails.of_eq (bupd_trans _))))
          refine L0Machine.wpAtEff_bupd_left (arm64L0MachineOpt false)
            (P' := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
              L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env tr' s' ∗
              StackRem ∗ freeSlotsRes rb0.sp (eaOff :: (eaOff + 8) :: freeSlots) ∗
              d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp ∗
              wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                (fun out _ => onExit out) remOps env (fun env' =>
                  wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env')) ?_
            (by rw [arm64L0MachineOpt_wpAtEff_eq]
                exact ih n (Nat.lt_succ_self n) (curOff + 4) st'
                  (eaOff :: (eaOff + 8) :: freeSlots) d64Spills remOps fs env tr' s'
                  hCompat (checkArm64EpilogueLdpReload_slotPerm hEpi hSlots)
                  hOpsSub hLive4 hNoD64_4 hChkStep (hMkNoTp4 fun _ h => h) (hMkNoSvc4 fun _ h => h))
          simp only [freeSlotsRes]
          refine Entails.trans (Q := (ptsTo (fs.entrySp + intToBv64 eaOff) .full bs1 ∗
              ptsTo (fs.entrySp + intToBv64 (eaOff + 8)) .full bs2) ∗ _)
            (by dsimp only [FrameStep, StackRem, FrameState.withSpOffset]; sep_perm) ?_
          exact Entails.trans (sepConj_mono_left _ hbPair)
            (Entails.trans (bupd_frame_r _ _) (bupd_mono (by dsimp only [FrameStep, StackRem, FrameState.withSpOffset]; sep_perm)))
      · simp at hStepChk
  | none =>
  simp only [hEpi] at hStepChk
  -- Branch 2b: Epilogue LDR reload
  cases hEpiLdr : checkArm64EpilogueLdrReload cc insn st with
  | some p =>
      rcases p with ⟨eaOff, st1⟩
      simp only [hEpiLdr] at hStepChk
      split at hStepChk
      · rename_i hSpOff16
        have hSpOffMod : st.spOffset % 16 = 0 := of_decide_eq_true hSpOff16
        injection hStepChk with hEqTup
        have hStEq : st1 = st' := congrArg Prod.fst hEqTup
        have hFsEq : eaOff :: freeSlots = fs' := congrArg (fun x => x.2.1) hEqTup
        have hOpsEq : remOps = opsRest := congrArg (fun x => x.2.2) hEqTup
        subst st1; subst fs'; subst opsRest
        have hSpEntry : fs.entrySp = rb0.sp := fsCompatOpt_entrySp hCompat
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _
          (l1StepRelFalse_peek_sp tp cc fs st env tr s))) ?_
        refine Entails.trans (Q := ⌜s.sp = fs.entrySp + intToBv64 st.spOffset⌝ ∗ _)
          (by sep_perm) (pure_sepConj_elim_left fun hSpEq => ?_)
        have hSpAl : (s.sp &&& 0xf#64) == 0#64 := by
          rw [hSpEq, hSpEntry]; exact sp_aligned_of_offset hSp0Al hSpOffMod
        have hSimEpi := checkArm64EpilogueLdrReload_soundOpt false .erased
          (effErased ∗ ctx) { tlsBase := tp } cc (fun out _ => onExit out)
          (base + BitVec.ofNat 64 curOff) insn st st' eaOff fs env tr s hEpiLdr hSpAl
          (fsCompatOpt_savedPreserved_ty hCompat)
        let FrameStep :=
          l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
          StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp ∗
          wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
            (fun out _ => onExit out) remOps env (fun env' =>
              wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env')
        refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt false)
          (pc1 := base + BitVec.ofNat 64 curOff + 4#64)
          (mid := (∃ₛ s' : _root_.Arm64.State, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
            ∃ₛ bs1 : List (BitVec 8), ⌜bs1.length = 8⌝ ∗
            L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
              { fs with spOffset := st'.spOffset } st'.locMap st'.savedMap
              st'.retState env tr' s' ∗
            ptsTo (fs.entrySp + intToBv64 eaOff) .full bs1) ∗ FrameStep) ?_ ?_
        · refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_step_erased (useTpidr := false) hCodeAt)) ?_
          refine Entails.trans
            (Q := (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
              arm64ModeCtx .erased ∗ arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗
              L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                { fs with spOffset := st.spOffset } st.locMap st.savedMap st.retState env tr s) ∗ FrameStep)
            (by dsimp only [FrameStep, StackRem, FrameState.withSpOffset]; sep_perm) ?_
          simp only [emp_sepConj] at hSimEpi
          exact L0Machine.wpAtEffAt_frame (arm64L0MachineOpt false) FrameStep hSimEpi
        · rw [hNextPc]; simp only [sepExists_sepConj_left]
          apply sepExists_elim; intro s'; apply sepExists_elim; intro tr'; apply sepExists_elim; intro bs1
          rw [sepConj_assoc]
          refine pure_sepConj_elim_left fun hl1 => ?_
          have hb1 : ptsTo (fs.entrySp + intToBv64 eaOff) .full bs1 ⊢
              |==> ptsToUninit (rb0.sp + intToBv64 eaOff) 8 := by
            rw [hSpEntry, ← hl1]; exact ptsTo_uninit_of_full _ _
          refine L0Machine.wpAtEff_bupd_left (arm64L0MachineOpt false)
            (P' := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
              L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env tr' s' ∗
              StackRem ∗ freeSlotsRes rb0.sp (eaOff :: freeSlots) ∗
              d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp ∗
              wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                (fun out _ => onExit out) remOps env (fun env' =>
                  wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env')) ?_
            (by rw [arm64L0MachineOpt_wpAtEff_eq]
                exact ih n (Nat.lt_succ_self n) (curOff + 4) st'
                  (eaOff :: freeSlots) d64Spills remOps fs env tr' s'
                  hCompat (checkArm64EpilogueLdrReload_slotPerm hEpiLdr hSlots)
                  hOpsSub hLive4 hNoD64_4 hChkStep (hMkNoTp4 fun _ h => h) (hMkNoSvc4 fun _ h => h))
          simp only [freeSlotsRes]
          refine Entails.trans (Q := ptsTo (fs.entrySp + intToBv64 eaOff) .full bs1 ∗ _)
            (by dsimp only [FrameStep, StackRem, FrameState.withSpOffset]; sep_perm) ?_
          exact Entails.trans (sepConj_mono_left _ hb1)
            (Entails.trans (bupd_frame_r _ _) (bupd_mono (by dsimp only [FrameStep, StackRem, FrameState.withSpOffset]; sep_perm)))
      · simp at hStepChk
  | none =>
    exact checkArm64AtomBlockInsns_sound_nonReloc_stepSvcSplit H n curOff st freeSlots d64Spills remOps fs env tr s insn
      st' fs' opsRest hCompat hSlots hOpsSub hLive hNoD64 hNoTp hNoSvc hCodeAt hNoTpSplit hNoMrsTpSplit
      hPro hProStr hEpi hEpiLdr hStepChkOrig hChkStep (fwd_ih_u ih)

private theorem checkArm64AtomBlockInsns_sound_nonReloc_run
    {tpidrMode : Option Dfrac} {exactPres svcNoTpidr : Bool} {outerFlavor : AbiFlavor} {trackSlots : Bool}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {fn : V4Fn}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {rb0 : MachineRegs} {cap maxCalleeStack : Nat}
    {calleeStack tailAllocStack : Arm64AtomCalleeDesc → Nat}
    {indCalleeStack : Arm64IndCallDesc → Nat}
    {indCalleeExtStack tailAllocIndStack : Arm64IndCalleeDesc → Nat}
    {ab : AllocaId → BitVec 64} {blkId : BlockId} {blkOps : List Op} {term : Term}
    {post tailPost : List Val → SepProp}
    {jump : BlockId → List Val → SepProp} {cont : BitVec 64 → SepProp}
    (H : BlockInsnsHyps tpidrMode exactPres outerFlavor trackSlots atom pl ctx ccTable cc hints fn onExit onUnwind envCtx tp rb0 cap maxCalleeStack calleeStack tailAllocStack indCalleeStack indCalleeExtStack tailAllocIndStack ab blkId blkOps term post tailPost jump cont)
    (n curOff : Nat) (st : Arm64StepState) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int)) (remOps : List Op)
    (fs : FrameState Arm64Loc) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
    (s : _root_.Arm64.State)
    (insn : _root_.Arm64.Instr)
    (hCompat : FsCompatOpt exactPres rb0 ab fs)
    (hSlots : SlotPermInv trackSlots hints st.savedMap st.retState freeSlots d64Spills)
    (hOpsSub : ∀ o ∈ remOps, o ∈ blkOps)
    (hLive : ∀ i < n + 1, isLiveAtomOffset hints (curOff + i * 4))
    (hNoD64 : exactPres = true → ∀ i < n + 1, (relocSiteAt atom.relocs (curOff + i * 4)).isNone = true →
      match _root_.Arm64.decode (word32OfBytesLE atom.bytes (curOff + i * 4)) with
      | some (.ldrSimd .D64 vt _) => !arm64IsD8To15 vt = true
      | some (.ldpSimd .D64 vt1 vt2 _) => (!arm64IsD8To15 vt1 || !arm64IsD8To15 vt2) = true
      | _ => True)
    (hNoTp : tpidrMode = none →
      checkAtomNoMrsTpidrBlockInsnsSlow atom (n + 1) curOff = true ∨
      remOps.all (fun op => !opUsesTlsBase op) = true)
    (hNoSvc : svcNoTpidr = true ∨ tpidrMode = some .discarded ∨
      (tpidrMode = none ∧ checkAtomNoTpidrBlockInsnsSlow atom (n + 1) curOff = true) ∨
      remOps.all (fun op => !opUsesSyscall op) = true)
    (hCodeAt : ctx ⊢ arm64DecodedAt (pl.atomAddr atom.id + BitVec.ofNat 64 curOff) insn)
    (hNoTpSplit : checkAtomNoTpidrBlockInsnsSlow atom (n + 1) curOff = true →
      insnUsesTpidr insn = false ∧ checkAtomNoTpidrBlockInsnsSlow atom n (curOff + 4) = true)
    (hNoMrsTpSplit : checkAtomNoMrsTpidrBlockInsnsSlow atom (n + 1) curOff = true →
      insnReadsTpidr insn = false ∧ checkAtomNoMrsTpidrBlockInsnsSlow atom n (curOff + 4) = true)
    (hChkStep : (match checkArm64AtomNoRelocStep cc
        (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
        insn st freeSlots remOps with
      | some (st', fs', opsRest) =>
          checkArm64AtomBlockInsnsSlow atom ccTable cc hints
            (mcfgOfBase 0#64 fn.entry hints.blocks)
            (frameChunksInitSlots hints.frameBaseOff hints.chunks)
            term n (curOff + 4) st' fs' d64Spills opsRest
      | none =>
          match checkArm64AtomMixedStep cc
              (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
              insn st freeSlots remOps with
          | some (st', fs', opsRest) =>
              checkArm64AtomBlockInsnsSlow atom ccTable cc hints
                (mcfgOfBase 0#64 fn.entry hints.blocks)
                (frameChunksInitSlots hints.frameBaseOff hints.chunks)
                term n (curOff + 4) st' fs' d64Spills opsRest
          | none =>
              match checkArm64FramePtrSetup cc insn st [] with
              | some st' =>
                  checkArm64AtomBlockInsnsSlow atom ccTable cc hints
                    (mcfgOfBase 0#64 fn.entry hints.blocks)
                    (frameChunksInitSlots hints.frameBaseOff hints.chunks)
                    term n (curOff + 4) st' freeSlots d64Spills remOps
              | none =>
                  match checkArm64AtomGoFramePtrSetup cc insn st with
                  | some st' =>
                      checkArm64AtomBlockInsnsSlow atom ccTable cc hints
                        (mcfgOfBase 0#64 fn.entry hints.blocks)
                        (frameChunksInitSlots hints.frameBaseOff hints.chunks)
                        term n (curOff + 4) st' freeSlots d64Spills remOps
                  | none => false) = true)
    (ih : ∀ m < n + 1, BlockInsnsSlowPropAt (fun off' => curOff < off' ∧ off' ≤ curOff + 16) tpidrMode exactPres svcNoTpidr trackSlots atom pl ctx ccTable cc hints fn onExit envCtx tp rb0 cap ab blkId blkOps term post tailPost jump cont m) :
    BlockInsnsGoal tpidrMode svcNoTpidr atom pl ctx cc hints onExit envCtx tp rb0 cap blkId term post tailPost jump cont curOff st freeSlots d64Spills remOps fs env tr s := by
  have hSp0Al := H.hSp0Al
  have hAb0 := H.hAb0
  let base := pl.atomAddr atom.id
  let StackRem := StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗ frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks
  have hNextPc : (base + BitVec.ofNat 64 curOff) + 4#64 = base + BitVec.ofNat 64 (curOff + 4) := blockInsns_nextPc base curOff 4
  have hLive4 : ∀ i < n, isLiveAtomOffset hints (curOff + 4 + i * 4) := blockInsns_liveShift (m := n) (k := 1) (by omega) hLive
  have hNoD64_4 : exactPres = true → ∀ i < n, (relocSiteAt atom.relocs (curOff + 4 + i * 4)).isNone = true → match _root_.Arm64.decode (word32OfBytesLE atom.bytes (curOff + 4 + i * 4)) with | some (.ldrSimd .D64 vt _) => !arm64IsD8To15 vt = true | some (.ldpSimd .D64 vt1 vt2 _) => (!arm64IsD8To15 vt1 || !arm64IsD8To15 vt2) = true | _ => True := blockInsns_noD64Shift (m := n) (k := 1) (by omega) hNoD64
  have hSubAll : ∀ {opsRest : List Op} {p : Op → Bool}, (∀ o ∈ opsRest, o ∈ remOps) → remOps.all p = true → opsRest.all p = true := fun hSub hAll => List.all_eq_true.mpr fun o ho => List.all_eq_true.mp hAll o (hSub o ho)
  have hMkNoTp4 : ∀ {opsRest : List Op}, (∀ o ∈ opsRest, o ∈ remOps) →
      (tpidrMode = none → checkAtomNoMrsTpidrBlockInsnsSlow atom n (curOff + 4) = true ∨
        opsRest.all (fun o => !opUsesTlsBase o) = true) :=
    fun hSub hF => (hNoTp hF).imp (fun h => (hNoMrsTpSplit h).2) (hSubAll hSub)
  have hMkNoSvc4 : ∀ {opsRest : List Op}, (∀ o ∈ opsRest, o ∈ remOps) →
      (svcNoTpidr = true ∨ tpidrMode = some .discarded ∨
        (tpidrMode = none ∧ checkAtomNoTpidrBlockInsnsSlow atom n (curOff + 4) = true) ∨
        opsRest.all (fun o => !opUsesSyscall o) = true) := fun hSub => by
    rcases hNoSvc with hS0 | h | ⟨hN, hT⟩ | hS
    · exact Or.inl hS0
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨hN, (hNoTpSplit hT).2⟩))
    · exact Or.inr (Or.inr (Or.inr (hSubAll hSub hS)))
  cases hStepChk : checkArm64AtomNoRelocStep cc
      (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
      insn st freeSlots remOps with
  | none =>
      simp only [hStepChk] at hChkStep
      cases hMixChk : checkArm64AtomMixedStep cc
          (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
          insn st freeSlots remOps with
      | some res =>
          rcases res with ⟨st', fs', opsRest⟩
          simp only [hMixChk] at hChkStep
          have hSubR : ∀ o ∈ opsRest, o ∈ remOps := checkArm64AtomMixedStep_ops_sub hMixChk
          obtain ⟨pfx, hApp, hMixPfx⟩ := checkArm64AtomMixedStep_prefix hMixChk
          let FrameMix := StackRem ∗ d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp
          let kMix := fun env' => wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
            (fun out _ => onExit out) opsRest env' (fun env'' =>
              wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env'')
          dsimp only [BlockInsnsGoal]
          rw [hApp, wpOps_append (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
            (fun out _ => onExit out) pfx opsRest env (fun env'' =>
              wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env'')]
          refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (wpOps_arm64V4ArchOpt_to_arm64V4Arch svcNoTpidr .erased envCtx { tlsBase := tp } fs.ab
                (fun out _ => onExit out) pfx env kMix))))))) ?_
          refine Entails.trans (by dsimp only [FrameMix, StackRem]; sep_perm)
            (checkArm64AtomMixedStep_step (exactPres := exactPres) (ctx := ctx) (cc := cc)
              (localBaseOff := frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks)
              (pc := base + BitVec.ofNat 64 curOff) (insn := insn)
              (st := st) (st' := st') (freeSlots := freeSlots) (fs' := fs')
              (remOps := pfx) (opsRest := [])
              (onExit := onExit) (envCtx := envCtx) (tp := tp)
              (rb0 := rb0) (ab := ab) (fs := fs) (env := env) (tr := tr) (s := s)
              (F := FrameMix) (k := kMix)
              (cont := cont) hSp0Al hAb0 hCompat hCodeAt hMixPfx
              (fun s' env' tr' => by
                rw [hNextPc]; simp only [wpOps]
                exact Entails.trans (by dsimp only [FrameMix, StackRem, kMix]; sep_perm)
                  (ih n (Nat.lt_succ_self n) (curOff + 4) st' fs' d64Spills opsRest fs env' tr' s'
                    hCompat (checkArm64AtomMixedStep_slotPerm hMixChk hSlots)
                    (fun o ho => hOpsSub o (hSubR o ho)) hLive4 hNoD64_4 hChkStep
                    (hMkNoTp4 hSubR) (hMkNoSvc4 hSubR))))
      | none =>
          simp only [hMixChk] at hChkStep
          cases hFp : checkArm64FramePtrSetup cc insn st [] with
          | none =>
              simp only [hFp] at hChkStep
              cases hGoFp : checkArm64AtomGoFramePtrSetup cc insn st with
              | none => simp only [hGoFp] at hChkStep; cases hChkStep
              | some st' =>
                  simp only [hGoFp] at hChkStep
                  have hSimFp := checkArm64AtomGoFramePtrSetup_soundOpt (effErased ∗ ctx) cc
                    (base + BitVec.ofNat 64 curOff) insn st st' hGoFp
                    envCtx { tlsBase := tp } fs (fun out _ => onExit out) env tr s
                    (fun env' => wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                      (fun out _ => onExit out) remOps env' (fun env'' =>
                        wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env''))
                  let FrameStep :=
                    l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                    StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp
                  refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt false)
                    (pc1 := base + BitVec.ofNat 64 curOff + 4#64)
                    (mid := (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val,
                      ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                        (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap
                        st'.retState env' tr' s' ∗
                      wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                        (fun out _ => onExit out) remOps env' (fun env'' =>
                          wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env'')) ∗
                      FrameStep) ?_ ?_
                  · refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_step_erased (useTpidr := false) hCodeAt)) ?_
                    refine Entails.trans
                      (Q := (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                        arm64ModeCtx .erased ∗ arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗
                        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                          (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
                        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                          (fun out _ => onExit out) [] env (fun env' =>
                            wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                              (fun out _ => onExit out) remOps env' (fun env'' =>
                                wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env''))) ∗
                        FrameStep)
                      (by simp only [wpOps]; dsimp only [FrameStep, StackRem]; sep_perm) ?_
                    exact L0Machine.wpAtEffAt_frame (arm64L0MachineOpt false) FrameStep hSimFp
                  · rw [hNextPc]; simp only [sepExists_sepConj_left]
                    apply sepExists_elim; intro s'; apply sepExists_elim; intro env'; apply sepExists_elim; intro tr'
                    refine Entails.trans ?_
                      (by rw [arm64L0MachineOpt_wpAtEff_eq]
                          exact ih n (Nat.lt_succ_self n) (curOff + 4) st' freeSlots d64Spills remOps fs env' tr' s'
                            hCompat (slotPerm_of_savedRetEq hSlots (checkArm64AtomGoFramePtrSetup_saved_ret hGoFp))
                            hOpsSub hLive4 hNoD64_4 hChkStep (hMkNoTp4 fun _ h => h) (hMkNoSvc4 fun _ h => h))
                    dsimp only [FrameStep, StackRem]; sep_perm
          | some st' =>
              simp only [hFp] at hChkStep
              have hSimFp := checkArm64FramePtrSetup_soundOpt false .erased (effErased ∗ ctx) cc
                (base + BitVec.ofNat 64 curOff) insn st st' [] hFp
                envCtx { tlsBase := tp } fs (fun out _ => onExit out) env tr s
                (fun env' => wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                  (fun out _ => onExit out) remOps env' (fun env'' =>
                    wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env''))
              let FrameStep :=
                l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp
              refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt false)
                (pc1 := base + BitVec.ofNat 64 curOff + 4#64)
                (mid := (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val,
                  ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                  L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                    (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap
                    st'.retState env' tr' s' ∗
                  wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                    (fun out _ => onExit out) remOps env' (fun env'' =>
                      wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env'')) ∗
                  FrameStep) ?_ ?_
              · refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_step_erased (useTpidr := false) hCodeAt)) ?_
                refine Entails.trans
                  (Q := (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                    arm64ModeCtx .erased ∗ arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗
                    L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                      (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState env tr s ∗
                    wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                      (fun out _ => onExit out) [] env (fun env' =>
                        wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                          (fun out _ => onExit out) remOps env' (fun env'' =>
                            wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env''))) ∗
                    FrameStep)
                  (by simp only [wpOps]; dsimp only [FrameStep, StackRem]; sep_perm) ?_
                exact L0Machine.wpAtEffAt_frame (arm64L0MachineOpt false) FrameStep hSimFp
              · rw [hNextPc]; simp only [sepExists_sepConj_left]
                apply sepExists_elim; intro s'; apply sepExists_elim; intro env'; apply sepExists_elim; intro tr'
                refine Entails.trans ?_
                  (by rw [arm64L0MachineOpt_wpAtEff_eq]
                      exact ih n (Nat.lt_succ_self n) (curOff + 4) st' freeSlots d64Spills remOps fs env' tr' s'
                        hCompat (slotPerm_of_savedRetEq hSlots (checkArm64FramePtrSetup_saved_ret hFp))
                        hOpsSub hLive4 hNoD64_4 hChkStep (hMkNoTp4 fun _ h => h) (hMkNoSvc4 fun _ h => h))
                dsimp only [FrameStep, StackRem]; sep_perm
  | some res =>
      rcases res with ⟨st', fs', opsRest⟩
      simp only [hStepChk] at hChkStep
      exact checkArm64AtomBlockInsns_sound_nonReloc_stepProEpi H n curOff st freeSlots d64Spills remOps fs env tr s insn
        st' fs' opsRest hCompat hSlots hOpsSub hLive hNoD64 hNoTp hNoSvc hCodeAt hNoTpSplit hNoMrsTpSplit hStepChk hChkStep (fwd_ih_u ih)

public section

theorem checkArm64AtomBlockInsns_sound_nonReloc_selfCall
    {tpidrMode : Option Dfrac} {exactPres svcNoTpidr : Bool} {outerFlavor : AbiFlavor} {trackSlots : Bool}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {fn : V4Fn}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {rb0 : MachineRegs} {cap maxCalleeStack : Nat}
    {calleeStack tailAllocStack : Arm64AtomCalleeDesc → Nat}
    {indCalleeStack : Arm64IndCallDesc → Nat}
    {indCalleeExtStack tailAllocIndStack : Arm64IndCalleeDesc → Nat}
    {ab : AllocaId → BitVec 64} {blkId : BlockId} {blkOps : List Op} {term : Term}
    {post tailPost : List Val → SepProp}
    {jump : BlockId → List Val → SepProp} {cont : BitVec 64 → SepProp}
    (H : BlockInsnsHyps tpidrMode exactPres outerFlavor trackSlots atom pl ctx ccTable cc hints fn onExit onUnwind envCtx tp rb0 cap maxCalleeStack calleeStack tailAllocStack indCalleeStack indCalleeExtStack tailAllocIndStack ab blkId blkOps term post tailPost jump cont)
    (n curOff : Nat) (st : Arm64StepState) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int)) (remOps : List Op)
    (fs : FrameState Arm64Loc) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
    (s : _root_.Arm64.State)
    (insn : _root_.Arm64.Instr)
    (st' : Arm64StepState) (opsRest : List Op)
    (hCompat : FsCompatOpt exactPres rb0 ab fs)
    (hSlots : SlotPermInv trackSlots hints st.savedMap st.retState freeSlots d64Spills)
    (hOpsSub : ∀ o ∈ remOps, o ∈ blkOps)
    (hLive : ∀ i < n + 1, isLiveAtomOffset hints (curOff + i * 4))
    (hNoD64 : exactPres = true → ∀ i < n + 1, (relocSiteAt atom.relocs (curOff + i * 4)).isNone = true →
      match _root_.Arm64.decode (word32OfBytesLE atom.bytes (curOff + i * 4)) with
      | some (.ldrSimd .D64 vt _) => !arm64IsD8To15 vt = true
      | some (.ldpSimd .D64 vt1 vt2 _) => (!arm64IsD8To15 vt1 || !arm64IsD8To15 vt2) = true
      | _ => True)
    (hNoTp : tpidrMode = none →
      checkAtomNoMrsTpidrBlockInsnsSlow atom (n + 1) curOff = true ∨
      remOps.all (fun op => !opUsesTlsBase op) = true)
    (hNoSvc : svcNoTpidr = true ∨ tpidrMode = some .discarded ∨
      (tpidrMode = none ∧ checkAtomNoTpidrBlockInsnsSlow atom (n + 1) curOff = true) ∨
      remOps.all (fun op => !opUsesSyscall op) = true)
    (hCodeAt : ctx ⊢ arm64DecodedAt (pl.atomAddr atom.id + BitVec.ofNat 64 curOff) insn)
    (hNoTpSplit : checkAtomNoTpidrBlockInsnsSlow atom (n + 1) curOff = true →
      insnUsesTpidr insn = false ∧ checkAtomNoTpidrBlockInsnsSlow atom n (curOff + 4) = true)
    (hNoMrsTpSplit : checkAtomNoMrsTpidrBlockInsnsSlow atom (n + 1) curOff = true →
      insnReadsTpidr insn = false ∧ checkAtomNoMrsTpidrBlockInsnsSlow atom n (curOff + 4) = true)
    (hSelfOpt : checkArm64AtomSelfCallOpt atom ccTable cc hints curOff insn st remOps = some (st', opsRest))
    (hChk : checkArm64AtomBlockInsnsSlow atom ccTable cc hints (mcfgOfBase 0#64 fn.entry hints.blocks)
      (frameChunksInitSlots hints.frameBaseOff hints.chunks) term
      n (curOff + 4) st' freeSlots d64Spills opsRest = true)
    (ih : ∀ m < n + 1, BlockInsnsSlowPropAt (fun off' => curOff < off' ∧ off' ≤ curOff + 16) tpidrMode exactPres svcNoTpidr trackSlots atom pl ctx ccTable cc hints fn onExit envCtx tp rb0 cap ab blkId blkOps term post tailPost jump cont m) :
    BlockInsnsGoal tpidrMode svcNoTpidr atom pl ctx cc hints onExit envCtx tp rb0 cap blkId term post tailPost jump cont curOff st freeSlots d64Spills remOps fs env tr s := by
  have hBlkMem := H.hBlkMem
  have hFrameMod := H.hFrameMod
  have hSp0Al := H.hSp0Al
  have hRedSp := H.hRedSp
  have hCap := H.hCap
  have hStackLe := H.hStackLe
  have hExact := H.hExact
  have hCalls := H.hCalls
  have hGoCalls := H.hGoCalls
  let base := pl.atomAddr atom.id
  have hNextPc : (base + BitVec.ofNat 64 curOff) + 4#64 = base + BitVec.ofNat 64 (curOff + 4) := blockInsns_nextPc base curOff 4
  have hLive4 : ∀ i < n, isLiveAtomOffset hints (curOff + 4 + i * 4) := blockInsns_liveShift (m := n) (k := 1) (by omega) hLive
  have hNoD64_4 : exactPres = true → ∀ i < n, (relocSiteAt atom.relocs (curOff + 4 + i * 4)).isNone = true → match _root_.Arm64.decode (word32OfBytesLE atom.bytes (curOff + 4 + i * 4)) with | some (.ldrSimd .D64 vt _) => !arm64IsD8To15 vt = true | some (.ldpSimd .D64 vt1 vt2 _) => (!arm64IsD8To15 vt1 || !arm64IsD8To15 vt2) = true | _ => True := blockInsns_noD64Shift (m := n) (k := 1) (by omega) hNoD64
  have hSubAll : ∀ {opsRest : List Op} {p : Op → Bool}, (∀ o ∈ opsRest, o ∈ remOps) → remOps.all p = true → opsRest.all p = true := fun hSub hAll => List.all_eq_true.mpr fun o ho => List.all_eq_true.mp hAll o (hSub o ho)
  have hMkNoTp4 : ∀ {opsRest : List Op}, (∀ o ∈ opsRest, o ∈ remOps) →
      (tpidrMode = none → checkAtomNoMrsTpidrBlockInsnsSlow atom n (curOff + 4) = true ∨
        opsRest.all (fun o => !opUsesTlsBase o) = true) :=
    fun hSub hF => (hNoTp hF).imp (fun h => (hNoMrsTpSplit h).2) (hSubAll hSub)
  have hMkNoSvc4 : ∀ {opsRest : List Op}, (∀ o ∈ opsRest, o ∈ remOps) →
      (svcNoTpidr = true ∨ tpidrMode = some .discarded ∨
        (tpidrMode = none ∧ checkAtomNoTpidrBlockInsnsSlow atom n (curOff + 4) = true) ∨
        opsRest.all (fun o => !opUsesSyscall o) = true) := fun hSub => by
    rcases hNoSvc with hS0 | h | ⟨hN, hT⟩ | hS
    · exact Or.inl hS0
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨hN, (hNoTpSplit hT).2⟩))
    · exact Or.inr (Or.inr (Or.inr (hSubAll hSub hS)))
  cases exactPres with
  | true =>
      have hCalNil := (hExact rfl).1
      cases insn <;> cases remOps <;>
        simp [checkArm64AtomSelfCallOpt, checkArm64AtomSelfCall, hCalNil] at hSelfOpt
      rename_i op0 _
      cases op0 <;> simp at hSelfOpt
  | false =>
  cases insn with
  | bl disp =>
      cases remOps with
      | nil => simp [checkArm64AtomSelfCallOpt] at hSelfOpt
      | cons op opsRest' =>
          simp only [checkArm64AtomSelfCallOpt, Option.map_eq_some_iff, Prod.mk.injEq] at hSelfOpt
          rcases hSelfOpt with ⟨st1, hSelfChk, hStEq, hOpsEq⟩
          subst st1; subst opsRest'
          cases op with
          | call sym ccId argVars =>
              have hSubR : ∀ o ∈ opsRest, o ∈ (Op.call sym ccId argVars :: opsRest) :=
                fun _ ho => List.mem_cons_of_mem _ ho
              let FrameCall := frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks ∗
                freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp
              have hStep := checkArm64AtomSelfCall_step (useTpidr := false)
                (atom := atom) (pl := pl) (ctx := ctx)
                (ccTable := ccTable) (cc := cc) (hints := hints) (off := curOff) (disp := disp)
                (st := st) (st' := st') (sym := sym) (ccId := ccId) (argVars := argVars)
                (onExit := onExit) (callUnwind := v4CallUnwind fn.allocas ab onUnwind)
                (envCtx := envCtx) (tp := tp) (rb0 := rb0) (cap := cap)
                (ab := ab) (fs := fs) (env := env) (tr := tr) (s := s)
                (frameRes := FrameCall)
                (k := fun env' =>
                  wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                    (fun out _ => onExit out) opsRest env' (fun env'' =>
                      wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env''))
                (cont := cont)
                hFrameMod hSp0Al hRedSp hCap hStackLe hCompat hCodeAt hSelfChk
                (fun hNG desc' calleeCc' sig spec hd hSym hCcId hcc hsig hcall => by
                  rcases hBlkMem with ⟨b, hbMem, hbOps, _⟩
                  exact hCalls hNG desc' calleeCc' sig spec
                    ⟨b, hbMem, argVars, by
                      rw [hSym, hCcId, hbOps]
                      exact hOpsSub _ (List.mem_cons_self ..)⟩
                    hd hcc hsig hcall)
                (fun hGo desc' calleeCc' spec hd hSym hCcId hcc hfl hcall => by
                  rcases hBlkMem with ⟨b, hbMem, hbOps, _⟩
                  exact hGoCalls hGo desc' calleeCc' spec
                    ⟨b, hbMem, argVars, by
                      rw [hSym, hCcId, hbOps]
                      exact hOpsSub _ (List.mem_cons_self ..)⟩
                    hd hcc hfl hcall)
                (fun fs' s' env' tr' hCompat' hD64Eq => by
                  rw [hNextPc]
                  have hAbEq : fs'.ab = fs.ab := hCompat'.2.2.1.trans hCompat.2.2.1.symm
                  rw [← hAbEq]
                  refine Entails.trans (by dsimp only [FrameCall]; rw [← hD64Eq d64Spills]; sep_perm)
                    (ih n (Nat.lt_succ_self n) (curOff + 4) st' freeSlots d64Spills opsRest fs' env' tr' s'
                      hCompat' (slotPerm_of_savedRetEq hSlots (checkArm64AtomSelfCall_saved_ret hSelfChk))
                      (fun o ho => hOpsSub o (hSubR o ho)) hLive4 hNoD64_4 hChk
                      (hMkNoTp4 hSubR) (hMkNoSvc4 hSubR)))
                (blockInsns_callUnwind_reclaim H hCompat hSlots)
              refine Entails.trans ?_ hStep
              simp only [wpOps]
              refine Entails.trans (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                  L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                    st.locMap st.savedMap st.retState env tr s ∗
                  StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
                  FrameCall ∗
                  wpOp (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                    (fun out _ => onExit out) (.call sym ccId argVars) env (fun env' =>
                      wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                        (fun out _ => onExit out) opsRest env' (fun env'' =>
                          wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env'')))
                (by dsimp only [FrameCall]; sep_perm)
                (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                  (wpOp_arm64V4ArchOpt_to_arm64V4Arch svcNoTpidr .erased envCtx { tlsBase := tp } fs.ab
                    (fun out _ => onExit out) (.call sym ccId argVars) env _)))))
          | _ => simp [checkArm64AtomSelfCall] at hSelfChk
  | _ => simp [checkArm64AtomSelfCallOpt] at hSelfOpt

theorem checkArm64AtomBlockInsns_sound_nonReloc_blrAdr
    {tpidrMode : Option Dfrac} {exactPres svcNoTpidr : Bool} {outerFlavor : AbiFlavor} {trackSlots : Bool}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {fn : V4Fn}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {rb0 : MachineRegs} {cap maxCalleeStack : Nat}
    {calleeStack tailAllocStack : Arm64AtomCalleeDesc → Nat}
    {indCalleeStack : Arm64IndCallDesc → Nat}
    {indCalleeExtStack tailAllocIndStack : Arm64IndCalleeDesc → Nat}
    {ab : AllocaId → BitVec 64} {blkId : BlockId} {blkOps : List Op} {term : Term}
    {post tailPost : List Val → SepProp}
    {jump : BlockId → List Val → SepProp} {cont : BitVec 64 → SepProp}
    (H : BlockInsnsHyps tpidrMode exactPres outerFlavor trackSlots atom pl ctx ccTable cc hints fn onExit onUnwind envCtx tp rb0 cap maxCalleeStack calleeStack tailAllocStack indCalleeStack indCalleeExtStack tailAllocIndStack ab blkId blkOps term post tailPost jump cont)
    (n curOff : Nat) (st : Arm64StepState) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int)) (remOps : List Op)
    (fs : FrameState Arm64Loc) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
    (s : _root_.Arm64.State)
    (insn : _root_.Arm64.Instr)
    (st' : Arm64StepState) (opsRest : List Op)
    (hCompat : FsCompatOpt exactPres rb0 ab fs)
    (hSlots : SlotPermInv trackSlots hints st.savedMap st.retState freeSlots d64Spills)
    (hOpsSub : ∀ o ∈ remOps, o ∈ blkOps)
    (hLive : ∀ i < n + 1, isLiveAtomOffset hints (curOff + i * 4))
    (hNoD64 : exactPres = true → ∀ i < n + 1, (relocSiteAt atom.relocs (curOff + i * 4)).isNone = true →
      match _root_.Arm64.decode (word32OfBytesLE atom.bytes (curOff + i * 4)) with
      | some (.ldrSimd .D64 vt _) => !arm64IsD8To15 vt = true
      | some (.ldpSimd .D64 vt1 vt2 _) => (!arm64IsD8To15 vt1 || !arm64IsD8To15 vt2) = true
      | _ => True)
    (hNoTp : tpidrMode = none →
      checkAtomNoMrsTpidrBlockInsnsSlow atom (n + 1) curOff = true ∨
      remOps.all (fun op => !opUsesTlsBase op) = true)
    (hNoSvc : svcNoTpidr = true ∨ tpidrMode = some .discarded ∨
      (tpidrMode = none ∧ checkAtomNoTpidrBlockInsnsSlow atom (n + 1) curOff = true) ∨
      remOps.all (fun op => !opUsesSyscall op) = true)
    (hCodeAt : ctx ⊢ arm64DecodedAt (pl.atomAddr atom.id + BitVec.ofNat 64 curOff) insn)
    (hNoTpSplit : checkAtomNoTpidrBlockInsnsSlow atom (n + 1) curOff = true →
      insnUsesTpidr insn = false ∧ checkAtomNoTpidrBlockInsnsSlow atom n (curOff + 4) = true)
    (hNoMrsTpSplit : checkAtomNoMrsTpidrBlockInsnsSlow atom (n + 1) curOff = true →
      insnReadsTpidr insn = false ∧ checkAtomNoMrsTpidrBlockInsnsSlow atom n (curOff + 4) = true)
    (hBlrAdr : checkArm64AtomBlrOrSelfAdr atom ccTable cc hints curOff insn st remOps = some (st', opsRest))
    (hChk : checkArm64AtomBlockInsnsSlow atom ccTable cc hints (mcfgOfBase 0#64 fn.entry hints.blocks)
      (frameChunksInitSlots hints.frameBaseOff hints.chunks) term
      n (curOff + 4) st' freeSlots d64Spills opsRest = true)
    (ih : ∀ m < n + 1, BlockInsnsSlowPropAt (fun off' => curOff < off' ∧ off' ≤ curOff + 16) tpidrMode exactPres svcNoTpidr trackSlots atom pl ctx ccTable cc hints fn onExit envCtx tp rb0 cap ab blkId blkOps term post tailPost jump cont m) :
    BlockInsnsGoal tpidrMode svcNoTpidr atom pl ctx cc hints onExit envCtx tp rb0 cap blkId term post tailPost jump cont curOff st freeSlots d64Spills remOps fs env tr s := by
  have hFrameMod := H.hFrameMod
  have hSp0Al := H.hSp0Al
  have hRedSp := H.hRedSp
  have hCap := H.hCap
  have hIndStackLe := H.hIndStackLe
  have hIndExtStackLe := H.hIndExtStackLe
  have hExact := H.hExact
  have hDataRefs := H.hDataRefs
  have hIndCalls := H.hIndCalls
  have hGoIndCalls := H.hGoIndCalls
  have hCallsInd := H.hCallsInd
  have hGoCallsInd := H.hGoCallsInd
  have hCallsIndExt := H.hCallsIndExt
  have hGoCallsIndExt := H.hGoCallsIndExt
  let base := pl.atomAddr atom.id
  let StackRem := StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗ frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks
  have hNextPc : (base + BitVec.ofNat 64 curOff) + 4#64 = base + BitVec.ofNat 64 (curOff + 4) := blockInsns_nextPc base curOff 4
  have hLive4 : ∀ i < n, isLiveAtomOffset hints (curOff + 4 + i * 4) := blockInsns_liveShift (m := n) (k := 1) (by omega) hLive
  have hNoD64_4 : exactPres = true → ∀ i < n, (relocSiteAt atom.relocs (curOff + 4 + i * 4)).isNone = true → match _root_.Arm64.decode (word32OfBytesLE atom.bytes (curOff + 4 + i * 4)) with | some (.ldrSimd .D64 vt _) => !arm64IsD8To15 vt = true | some (.ldpSimd .D64 vt1 vt2 _) => (!arm64IsD8To15 vt1 || !arm64IsD8To15 vt2) = true | _ => True := blockInsns_noD64Shift (m := n) (k := 1) (by omega) hNoD64
  have hSubAll : ∀ {opsRest : List Op} {p : Op → Bool}, (∀ o ∈ opsRest, o ∈ remOps) → remOps.all p = true → opsRest.all p = true := fun hSub hAll => List.all_eq_true.mpr fun o ho => List.all_eq_true.mp hAll o (hSub o ho)
  have hMkNoTp4 : ∀ {opsRest : List Op}, (∀ o ∈ opsRest, o ∈ remOps) →
      (tpidrMode = none → checkAtomNoMrsTpidrBlockInsnsSlow atom n (curOff + 4) = true ∨
        opsRest.all (fun o => !opUsesTlsBase o) = true) :=
    fun hSub hF => (hNoTp hF).imp (fun h => (hNoMrsTpSplit h).2) (hSubAll hSub)
  have hMkNoSvc4 : ∀ {opsRest : List Op}, (∀ o ∈ opsRest, o ∈ remOps) →
      (svcNoTpidr = true ∨ tpidrMode = some .discarded ∨
        (tpidrMode = none ∧ checkAtomNoTpidrBlockInsnsSlow atom n (curOff + 4) = true) ∨
        opsRest.all (fun o => !opUsesSyscall o) = true) := fun hSub => by
    rcases hNoSvc with hS0 | h | ⟨hN, hT⟩ | hS
    · exact Or.inl hS0
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨hN, (hNoTpSplit hT).2⟩))
    · exact Or.inr (Or.inr (Or.inr (hSubAll hSub hS)))
  cases remOps with
  | nil => simp [checkArm64AtomBlrOrSelfAdr] at hBlrAdr
  | cons op opsRest' =>
      have hSubR : ∀ o ∈ opsRest', o ∈ (op :: opsRest') := fun _ ho => List.mem_cons_of_mem _ ho
      cases hBlrChk : checkArm64AtomBlr ccTable cc hints curOff insn st op with
      | some st1 =>
          simp only [checkArm64AtomBlrOrSelfAdr, hBlrChk, Option.some.injEq, Prod.mk.injEq] at hBlrAdr
          rcases hBlrAdr with ⟨rfl, rfl⟩
          cases exactPres with
          | true =>
              have hInd1 := (hExact rfl).2.1
              have hInd2 := (hExact rfl).2.2.1
              have hIndExt := (hExact rfl).2.2.2.2.1
              cases insn <;> cases op <;>
                simp [checkArm64AtomBlr, hInd1, hInd2, hIndExt] at hBlrChk
              split at hBlrChk <;> cases hBlrChk
          | false =>
          cases insn with
          | blr rn =>
              cases op with
              | callInd fnPtrVar ccId argVars =>
                  let FrameCall := frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks ∗
                    freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp
                  have hStep := checkArm64AtomBlr_step (useTpidr := false)
                    (atom := atom) (pl := pl) (ctx := ctx)
                    (ccTable := ccTable) (cc := cc) (hints := hints) (off := curOff)
                    (rn := rn) (st := st) (st' := st1)
                    (fnPtrVar := fnPtrVar) (ccId := ccId) (argVars := argVars)
                    (onExit := onExit) (callUnwind := v4CallUnwind fn.allocas ab onUnwind)
                    (envCtx := envCtx) (tp := tp) (rb0 := rb0) (cap := cap)
                    (indCalleeStack := indCalleeStack) (indCalleeExtStack := indCalleeExtStack)
                    (ab := ab) (fs := fs) (env := env) (tr := tr) (s := s)
                    (frameRes := FrameCall)
                    (k := fun env' =>
                      wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                        (fun out _ => onExit out) opsRest' env' (fun env'' =>
                          wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env''))
                    (cont := cont)
                    hFrameMod hSp0Al hRedSp hCap hIndStackLe hIndExtStackLe hCompat hCodeAt hBlrChk
                    hIndCalls hCallsInd hCallsIndExt hGoIndCalls hGoCallsInd hGoCallsIndExt
                    (fun fs' s' env' tr' hCompat' hD64Eq => by
                      rw [hNextPc]
                      have hAbEq : fs'.ab = fs.ab := hCompat'.2.2.1.trans hCompat.2.2.1.symm
                      rw [← hAbEq]
                      refine Entails.trans (by dsimp only [FrameCall]; rw [← hD64Eq d64Spills]; sep_perm)
                        (ih n (Nat.lt_succ_self n) (curOff + 4) st1 freeSlots d64Spills opsRest' fs' env' tr' s'
                          hCompat' (slotPerm_of_savedRetEq hSlots (checkArm64AtomBlr_saved_ret hBlrChk))
                          (fun o ho => hOpsSub o (hSubR o ho)) hLive4 hNoD64_4 hChk
                          (hMkNoTp4 hSubR) (hMkNoSvc4 hSubR)))
                    (blockInsns_callUnwind_reclaim H hCompat hSlots)
                  refine Entails.trans ?_ hStep
                  simp only [wpOps]
                  refine Entails.trans (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                        st.locMap st.savedMap st.retState env tr s ∗
                      StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
                      FrameCall ∗
                      wpOp (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                        (fun out _ => onExit out) (.callInd fnPtrVar ccId argVars) env (fun env' =>
                          wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                            (fun out _ => onExit out) opsRest' env' (fun env'' =>
                              wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env'')))
                    (by dsimp only [FrameCall]; sep_perm)
                    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                      (wpOp_arm64V4ArchOpt_to_arm64V4Arch svcNoTpidr .erased envCtx { tlsBase := tp } fs.ab
                        (fun out _ => onExit out) (.callInd fnPtrVar ccId argVars) env _)))))
              | _ => simp [checkArm64AtomBlr] at hBlrChk
          | _ => simp [checkArm64AtomBlr] at hBlrChk
      | none =>
          simp only [checkArm64AtomBlrOrSelfAdr, hBlrChk, Option.map_eq_some_iff, Prod.mk.injEq] at hBlrAdr
          rcases hBlrAdr with ⟨st1, hAdrChk, rfl, rfl⟩
          cases insn with
          | adr isPage rd offset =>
              cases isPage with
              | true => simp [checkArm64AtomSelfAdr] at hAdrChk
              | false =>
                  cases op with
                  | pure pop args =>
                      cases pop with
                      | symAddr sym symAddend =>
                          cases args with
                          | cons _ _ => simp [checkArm64AtomSelfAdr] at hAdrChk
                          | nil =>
                              let FrameAdr := StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗
                                d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp
                              have hStep := checkArm64AtomSelfAdr_step (atom := atom) (pl := pl) (ctx := ctx)
                                (cc := cc) (hints := hints) (off := curOff) (rd := rd) (offset := offset)
                                (st := st) (st' := st1) (sym := sym) (symAddend := symAddend)
                                (onExit := onExit) (envCtx := envCtx) (tp := tp)
                                (fs := fs) (env := env) (tr := tr) (s := s)
                                (k := fun env' => FrameAdr ∗
                                  wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                                    (fun out _ => onExit out) opsRest' env' (fun env'' =>
                                      wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env''))
                                (cont := cont) hCodeAt hAdrChk hDataRefs
                                (fun s' env' => by
                                  rw [hNextPc]
                                  exact Entails.trans (by dsimp only [FrameAdr, StackRem]; sep_perm)
                                    (ih n (Nat.lt_succ_self n) (curOff + 4) st1 freeSlots d64Spills opsRest' fs env' tr s'
                                      hCompat (slotPerm_of_savedRetEq hSlots (checkArm64AtomSelfAdr_saved_ret hAdrChk))
                                      (fun o ho => hOpsSub o (hSubR o ho)) hLive4 hNoD64_4 hChk
                                      (hMkNoTp4 hSubR) (hMkNoSvc4 hSubR)))
                              have hFrameOp :
                                  (FrameAdr ∗
                                    wpOp (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                                      (fun out _ => onExit out) (.pure (.symAddr sym symAddend) []) env (fun env' =>
                                        wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                                          (fun out _ => onExit out) opsRest' env' (fun env'' =>
                                            wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env''))) ⊢
                                  wpOp arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                    (fun out _ => onExit out) (.pure (.symAddr sym symAddend) []) env (fun env' =>
                                      FrameAdr ∗
                                      wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
                                        (fun out _ => onExit out) opsRest' env' (fun env'' =>
                                          wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env'')) :=
                                Entails.trans (sepConj_mono_right _
                                  (wpOp_arm64V4ArchOpt_to_arm64V4Arch svcNoTpidr .erased envCtx { tlsBase := tp } fs.ab
                                    (fun out _ => onExit out) (.pure (.symAddr sym symAddend) []) env _))
                                  (wpOp_frame_l arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                    (fun R0 nr0 args0 k0 =>
                                      arm64WpSyscall_frame .erased { tlsBase := tp } (fun out _ => onExit out) R0 nr0 args0 k0)
                                    FrameAdr (.pure (.symAddr sym symAddend) []) env _)
                              refine Entails.trans ?_ hStep
                              simp only [wpOps]
                              refine Entails.trans (by dsimp only [FrameAdr, StackRem]; sep_perm)
                                (sepConj_mono_right _ (sepConj_mono_right _ hFrameOp))
                      | _ => simp [checkArm64AtomSelfAdr] at hAdrChk
                  | _ => simp [checkArm64AtomSelfAdr] at hAdrChk
          | _ => simp [checkArm64AtomSelfAdr] at hAdrChk

theorem checkArm64AtomBlockInsns_sound_nonReloc_stackProbe
    {tpidrMode : Option Dfrac} {exactPres svcNoTpidr : Bool} {outerFlavor : AbiFlavor} {trackSlots : Bool}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {fn : V4Fn}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {rb0 : MachineRegs} {cap maxCalleeStack : Nat}
    {calleeStack tailAllocStack : Arm64AtomCalleeDesc → Nat}
    {indCalleeStack : Arm64IndCallDesc → Nat}
    {indCalleeExtStack tailAllocIndStack : Arm64IndCalleeDesc → Nat}
    {ab : AllocaId → BitVec 64} {blkId : BlockId} {blkOps : List Op} {term : Term}
    {post tailPost : List Val → SepProp}
    {jump : BlockId → List Val → SepProp} {cont : BitVec 64 → SepProp}
    (H : BlockInsnsHyps tpidrMode exactPres outerFlavor trackSlots atom pl ctx ccTable cc hints fn onExit onUnwind envCtx tp rb0 cap maxCalleeStack calleeStack tailAllocStack indCalleeStack indCalleeExtStack tailAllocIndStack ab blkId blkOps term post tailPost jump cont)
    (n curOff : Nat) (st : Arm64StepState) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int)) (remOps : List Op)
    (fs : FrameState Arm64Loc) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
    (s : _root_.Arm64.State)
    (insn : _root_.Arm64.Instr) (n' : Nat) (st' : Arm64StepState) (opsRest : List Op)
    (hCompat : FsCompatOpt exactPres rb0 ab fs)
    (hSlots : SlotPermInv trackSlots hints st.savedMap st.retState freeSlots d64Spills)
    (hOpsSub : ∀ o ∈ remOps, o ∈ blkOps)
    (hLive : ∀ i < n + 1, isLiveAtomOffset hints (curOff + i * 4))
    (hNoD64 : exactPres = true → ∀ i < n + 1, (relocSiteAt atom.relocs (curOff + i * 4)).isNone = true →
      match _root_.Arm64.decode (word32OfBytesLE atom.bytes (curOff + i * 4)) with
      | some (.ldrSimd .D64 vt _) => !arm64IsD8To15 vt = true
      | some (.ldpSimd .D64 vt1 vt2 _) => (!arm64IsD8To15 vt1 || !arm64IsD8To15 vt2) = true
      | _ => True)
    (hNoTp : tpidrMode = none →
      checkAtomNoMrsTpidrBlockInsnsSlow atom (n + 1) curOff = true ∨
      remOps.all (fun op => !opUsesTlsBase op) = true)
    (hNoSvc : svcNoTpidr = true ∨ tpidrMode = some .discarded ∨
      (tpidrMode = none ∧ checkAtomNoTpidrBlockInsnsSlow atom (n + 1) curOff = true) ∨
      remOps.all (fun op => !opUsesSyscall op) = true)
    (hCodeAt : ctx ⊢ arm64DecodedAt (pl.atomAddr atom.id + BitVec.ofNat 64 curOff) insn)
    (hRel : relocSiteAt atom.relocs curOff = none)
    (hOffAl : curOff % 4 = 0)
    (hnEq : n = n' + 4)
    (hProbe : checkArm64AtomStackProbeSlow atom cc
        (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks)) curOff insn st remOps =
      some (st', opsRest))
    (hChkNext : checkArm64AtomBlockInsnsSlow atom ccTable cc hints (mcfgOfBase 0#64 fn.entry hints.blocks)
      (frameChunksInitSlots hints.frameBaseOff hints.chunks) term
      n' (curOff + 20) st' freeSlots d64Spills opsRest = true)
    (ih : ∀ m < n + 1, BlockInsnsSlowPropAt (fun off' => curOff < off' ∧ off' ≤ curOff + 20) tpidrMode exactPres svcNoTpidr trackSlots atom pl ctx ccTable cc hints fn onExit envCtx tp rb0 cap ab blkId blkOps term post tailPost jump cont m) :
    BlockInsnsGoal tpidrMode svcNoTpidr atom pl ctx cc hints onExit envCtx tp rb0 cap blkId term post tailPost jump cont curOff st freeSlots d64Spills remOps fs env tr s := by
  subst hnEq
  let base := pl.atomAddr atom.id
  let lb := frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks
  unfold checkArm64AtomStackProbeSlow at hProbe
  cases insn <;> try (simp at hProbe)
  rename_i w0 op0 rd0 rn0 totalPages shift0
  cases w0 <;> cases op0 <;> cases rd0 <;> cases rn0 <;> cases shift0 <;>
    try (simp at hProbe)
  rename_i limReg
  rcases hProbe with ⟨⟨⟨⟨⟨hLen20, hR1⟩, hR2⟩, hR3⟩, hR4⟩, hLoopChk⟩
  have ⟨hOpsRestSub, hNeSvc1, hNeSvc2, hNeSvc3, hNeSvc4⟩ :=
    checkArm64StackProbeLoopWords_props hLoopChk
  have hSubAll : ∀ {p : Op → Bool}, remOps.all p = true → opsRest.all p = true :=
    fun hAll => List.all_eq_true.mpr fun o ho => List.all_eq_true.mp hAll o (hOpsRestSub o ho)
  have hOpsRestBlk : ∀ o ∈ opsRest, o ∈ blkOps := fun o ho => hOpsSub o (hOpsRestSub o ho)
  have hLive20 : ∀ i < n', isLiveAtomOffset hints (curOff + 20 + i * 4) :=
    blockInsns_liveShift (m := n') (k := 5) (by omega) hLive
  have hNoD64_20 : exactPres = true → ∀ i < n', (relocSiteAt atom.relocs (curOff + 20 + i * 4)).isNone = true →
      match _root_.Arm64.decode (word32OfBytesLE atom.bytes (curOff + 20 + i * 4)) with
      | some (.ldrSimd .D64 vt _) => !arm64IsD8To15 vt = true
      | some (.ldpSimd .D64 vt1 vt2 _) => (!arm64IsD8To15 vt1 || !arm64IsD8To15 vt2) = true
      | _ => True :=
    blockInsns_noD64Shift (m := n') (k := 5) (by omega) hNoD64
  have hNoTp20 : tpidrMode = none →
      checkAtomNoMrsTpidrBlockInsnsSlow atom n' (curOff + 20) = true ∨
      opsRest.all (fun o => !opUsesTlsBase o) = true :=
    fun hF => (hNoTp hF).imp (checkAtomNoMrsTpidrBlockInsns_drop5 hRel hR1 hR2 hR3 hR4) hSubAll
  have hNoSvc20 : svcNoTpidr = true ∨ tpidrMode = some .discarded ∨
      (tpidrMode = none ∧ checkAtomNoTpidrBlockInsnsSlow atom n' (curOff + 20) = true) ∨
      opsRest.all (fun o => !opUsesSyscall o) = true := by
    rcases hNoSvc with hS0 | h | ⟨hN, hT⟩ | hS
    · exact Or.inl hS0
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨hN, checkAtomNoTpidrBlockInsns_drop5 hRel hR1 hR2 hR3 hR4 hT⟩))
    · exact Or.inr (Or.inr (Or.inr (hSubAll hS)))
  have hDecOf : ∀ k (hk : k ∈ [4, 8, 12, 16]),
      relocSiteAt atom.relocs (curOff + k) = none →
      _root_.Arm64.decode (word32OfBytesLE atom.bytes (curOff + k)) ≠ some (.system false 0#16) →
      ∀ insnK, _root_.Arm64.decode (word32OfBytesLE atom.bytes (curOff + k)) = some insnK →
      ctx ⊢ arm64DecodedAt ((base + BitVec.ofNat 64 curOff) + BitVec.ofNat 64 k) insnK := by
    intro k hk hRk hNeSvc insnK hDk
    have hAlK : (curOff + k) % 4 = 0 := by simp at hk; omega
    have hBndK : curOff + k + 4 ≤ atom.bytes.length := by simp at hk; omega
    rw [blockInsns_nextPc base curOff k]
    exact Entails.trans H.hCode
      (codeAtomLoaded_decoded_noReloc hAlK hBndK hRk H.hAlignAtom hDk fun hS =>
        False.elim (hNeSvc (hS ▸ hDk)))
  have hDec1 := hDecOf 4 (by simp) hR1 hNeSvc1
  have hDec2 := hDecOf 8 (by simp) hR2 hNeSvc2
  have hDec3 := hDecOf 12 (by simp) hR3 hNeSvc3
  have hDec4 := hDecOf 16 (by simp) hR4 hNeSvc4
  have hAb0Fs : fs.ab 0 = fs.entrySp + intToBv64 lb := by
    rw [fsCompatOpt_entrySp hCompat, fsCompatOpt_ab hCompat]; exact H.hAb0
  have hSp0AlFs : fs.entrySp.toNat % 16 = 0 := by
    rw [fsCompatOpt_entrySp hCompat]; exact H.hSp0Al
  have hNextPc20 : (base + BitVec.ofNat 64 curOff) + 20#64 = base + BitVec.ofNat 64 (curOff + 20) :=
    blockInsns_nextPc base curOff 20
  let FrameRes := (StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
    frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks) ∗
    freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp
  have hSound := checkArm64StackProbeLoopWords_sound (svcNoTpidr := svcNoTpidr)
    (ctx := ctx) (cc := cc) (envCtx := envCtx) (cfg := { tlsBase := tp })
    (onExit := fun out _ => onExit out) (localBaseOff := lb)
    (pc := base + BitVec.ofNat 64 curOff)
    (insn0 := .addSubImm .W64 .SUB (.gpr limReg) .sp totalPages true)
    (w1 := word32OfBytesLE atom.bytes (curOff + 4))
    (w2 := word32OfBytesLE atom.bytes (curOff + 8))
    (w3 := word32OfBytesLE atom.bytes (curOff + 12))
    (w4 := word32OfBytesLE atom.bytes (curOff + 16))
    (st := st) (st' := st') (remOps := remOps) (opsRest := opsRest)
    (fs := fs) (env := env) (tr := tr) (s := s)
    (k := fun env' => wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env')
    (cont := fun pc' => FrameRes -∗ WpAtEff (fun out _ => onExit out) pc' cont)
    hLoopChk hAb0Fs hSp0AlFs hCodeAt hDec1 hDec2 hDec3 hDec4
  have hMain :
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
          { fs with spOffset := st.spOffset } st.locMap st.savedMap st.retState env tr s ∗
        wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
          (fun out _ => onExit out) remOps env
          (fun env' => wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env')) ⊢
      WpAtEff (fun out _ => onExit out) (base + BitVec.ofNat 64 curOff)
        (fun pc' => FrameRes -∗ WpAtEff (fun out _ => onExit out) pc' cont) := by
    refine hSound fun s' env' tr' => ?_
    rw [hNextPc20]
    refine Entails.trans ?_ (L0Machine.wpAtEff_refl (arm64L0MachineOpt false))
    refine sepImp_intro ?_
    refine Entails.trans ?_
      (ih n' (by omega) (curOff + 20) st' freeSlots d64Spills opsRest fs env' tr' s'
        hCompat (slotPerm_of_savedRetEq hSlots (checkArm64StackProbeLoopWords_saved_ret hLoopChk))
        hOpsRestBlk hLive20 hNoD64_20 hChkNext hNoTp20 hNoSvc20 (by omega))
    dsimp only [FrameRes]
    sep_perm
  refine Entails.trans (Q := (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
        { fs with spOffset := st.spOffset } st.locMap st.savedMap st.retState env tr s ∗
      wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab
        (fun out _ => onExit out) remOps env
        (fun env' => wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env')) ∗
    FrameRes) (by dsimp only [FrameRes]; sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ hMain) ?_
  refine Entails.trans (L0Machine.wpAtEff_frame (arm64L0MachineOpt false) FrameRes) ?_
  refine Entails.trans ?_
    (L0Machine.wpAtEff_bind (arm64L0MachineOpt false)
      (mid := fun pc' => (FrameRes -∗ WpAtEff (fun out _ => onExit out) pc' cont) ∗ FrameRes))
  refine Entails.trans (Q := _ ∗ emp) (by sep_perm) ?_
  refine sepConj_mono_right _ ?_
  refine sepForall_intro fun pc' => sepImp_intro ?_
  rw [emp_sepConj]
  exact AtomSep.sepImp_elim (Entails.refl _)

theorem checkArm64AtomBlockInsns_sound_nonReloc_d64
    {tpidrMode : Option Dfrac} {exactPres svcNoTpidr : Bool} {outerFlavor : AbiFlavor} {trackSlots : Bool}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {fn : V4Fn}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {rb0 : MachineRegs} {cap maxCalleeStack : Nat}
    {calleeStack tailAllocStack : Arm64AtomCalleeDesc → Nat}
    {indCalleeStack : Arm64IndCallDesc → Nat}
    {indCalleeExtStack tailAllocIndStack : Arm64IndCalleeDesc → Nat}
    {ab : AllocaId → BitVec 64} {blkId : BlockId} {blkOps : List Op} {term : Term}
    {post tailPost : List Val → SepProp}
    {jump : BlockId → List Val → SepProp} {cont : BitVec 64 → SepProp}
    (H : BlockInsnsHyps tpidrMode exactPres outerFlavor trackSlots atom pl ctx ccTable cc hints fn onExit onUnwind envCtx tp rb0 cap maxCalleeStack calleeStack tailAllocStack indCalleeStack indCalleeExtStack tailAllocIndStack ab blkId blkOps term post tailPost jump cont)
    (n curOff : Nat) (st : Arm64StepState) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int)) (remOps : List Op)
    (fs : FrameState Arm64Loc) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
    (s : _root_.Arm64.State)
    (insn : _root_.Arm64.Instr)
    (hCompat : FsCompatOpt exactPres rb0 ab fs)
    (hSlots : SlotPermInv trackSlots hints st.savedMap st.retState freeSlots d64Spills)
    (hOpsSub : ∀ o ∈ remOps, o ∈ blkOps)
    (hLive : ∀ i < n + 1, isLiveAtomOffset hints (curOff + i * 4))
    (hNoD64 : exactPres = true → ∀ i < n + 1, (relocSiteAt atom.relocs (curOff + i * 4)).isNone = true →
      match _root_.Arm64.decode (word32OfBytesLE atom.bytes (curOff + i * 4)) with
      | some (.ldrSimd .D64 vt _) => !arm64IsD8To15 vt = true
      | some (.ldpSimd .D64 vt1 vt2 _) => (!arm64IsD8To15 vt1 || !arm64IsD8To15 vt2) = true
      | _ => True)
    (hNoTp : tpidrMode = none →
      checkAtomNoMrsTpidrBlockInsnsSlow atom (n + 1) curOff = true ∨
      remOps.all (fun op => !opUsesTlsBase op) = true)
    (hNoSvc : svcNoTpidr = true ∨ tpidrMode = some .discarded ∨
      (tpidrMode = none ∧ checkAtomNoTpidrBlockInsnsSlow atom (n + 1) curOff = true) ∨
      remOps.all (fun op => !opUsesSyscall op) = true)
    (hCodeAt : ctx ⊢ arm64DecodedAt (pl.atomAddr atom.id + BitVec.ofNat 64 curOff) insn)
    (hNoTpSplit : checkAtomNoTpidrBlockInsnsSlow atom (n + 1) curOff = true →
      insnUsesTpidr insn = false ∧ checkAtomNoTpidrBlockInsnsSlow atom n (curOff + 4) = true)
    (hNoMrsTpSplit : checkAtomNoMrsTpidrBlockInsnsSlow atom (n + 1) curOff = true →
      insnReadsTpidr insn = false ∧ checkAtomNoMrsTpidrBlockInsnsSlow atom n (curOff + 4) = true)
    (hNoD64Cur : exactPres = true →
      match (generalizing := false) insn with
      | .ldrSimd .D64 vt _ => !arm64IsD8To15 vt = true
      | .ldpSimd .D64 vt1 vt2 _ => (!arm64IsD8To15 vt1 || !arm64IsD8To15 vt2) = true
      | _ => True)
    (hRel : relocSiteAt atom.relocs curOff = none)
    (hBoundsT : decide (curOff % 4 = 0 ∧ curOff + 4 ≤ atom.bytes.length) = true)
    (hDec : _root_.Arm64.decode (word32OfBytesLE atom.bytes curOff) = some insn)
    (hSvcBadF : ((insn == .system false 0#16) &&
      (word32OfBytesLE atom.bytes curOff != AtomSep.svc0InstrWord)) = false)
    (hIsTailBrF : ((n == 0) &&
      checkArm64AtomTailBr ccTable cc hints curOff insn st remOps term) = false)
    (hIsSwitchF : ((n == 0) &&
      checkArm64AtomSwitch atom hints (mcfgOfBase 0#64 fn.entry hints.blocks)
        (fun b => (Option.map Arm64AtomBlockHint.entryLocs hints.blocks[b]?).getD [])
        (fun b => (Option.map Arm64AtomBlockHint.spOff hints.blocks[b]?).getD 0)
        (fun b => (Option.map Arm64AtomBlockHint.saved hints.blocks[b]?).getD [])
        (fun b => (Option.map Arm64AtomBlockHint.retState hints.blocks[b]?).getD .inReg)
        curOff insn st remOps term) = false)
    (hIsTermF : ((n == 0) &&
      checkArm64Term cc (mcfgOfBase 0#64 fn.entry hints.blocks)
        (fun b => (Option.map Arm64AtomBlockHint.entryLocs hints.blocks[b]?).getD [])
        (fun b => (Option.map Arm64AtomBlockHint.spOff hints.blocks[b]?).getD 0)
        (fun b => (Option.map Arm64AtomBlockHint.saved hints.blocks[b]?).getD [])
        (fun b => (Option.map Arm64AtomBlockHint.retState hints.blocks[b]?).getD .inReg)
        (BitVec.ofNat 64 curOff) insn st remOps term) = false)
    (hSelfOpt : checkArm64AtomSelfCallOpt atom ccTable cc hints curOff insn st remOps = none)
    (hBlrAdr : checkArm64AtomBlrOrSelfAdr atom ccTable cc hints curOff insn st remOps = none)
    (hProbe : checkArm64AtomStackProbeSlow atom cc
      (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks)) curOff insn st remOps = none)
    (hChk : checkArm64AtomBlockInsnsSlow atom ccTable cc hints (mcfgOfBase 0#64 fn.entry hints.blocks)
      (frameChunksInitSlots hints.frameBaseOff hints.chunks) term
      (n + 1) curOff st freeSlots d64Spills remOps = true)
    (ih : ∀ m < n + 1, BlockInsnsSlowPropAt (fun off' => curOff < off' ∧ off' ≤ curOff + 20) tpidrMode exactPres svcNoTpidr trackSlots atom pl ctx ccTable cc hints fn onExit envCtx tp rb0 cap ab blkId blkOps term post tailPost jump cont m) :
    BlockInsnsGoal tpidrMode svcNoTpidr atom pl ctx cc hints onExit envCtx tp rb0 cap blkId term post tailPost jump cont curOff st freeSlots d64Spills remOps fs env tr s := by
  have hSp0Al := H.hSp0Al
  let base := pl.atomAddr atom.id
  let StackRem := StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗ frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks
  have hNextPc : (base + BitVec.ofNat 64 curOff) + 4#64 = base + BitVec.ofNat 64 (curOff + 4) := blockInsns_nextPc base curOff 4
  have hLive4 : ∀ i < n, isLiveAtomOffset hints (curOff + 4 + i * 4) := blockInsns_liveShift (m := n) (k := 1) (by omega) hLive
  have hNoD64_4 : exactPres = true → ∀ i < n, (relocSiteAt atom.relocs (curOff + 4 + i * 4)).isNone = true → match _root_.Arm64.decode (word32OfBytesLE atom.bytes (curOff + 4 + i * 4)) with | some (.ldrSimd .D64 vt _) => !arm64IsD8To15 vt = true | some (.ldpSimd .D64 vt1 vt2 _) => (!arm64IsD8To15 vt1 || !arm64IsD8To15 vt2) = true | _ => True := blockInsns_noD64Shift (m := n) (k := 1) (by omega) hNoD64
  have hSubAll : ∀ {opsRest : List Op} {p : Op → Bool}, (∀ o ∈ opsRest, o ∈ remOps) → remOps.all p = true → opsRest.all p = true := fun hSub hAll => List.all_eq_true.mpr fun o ho => List.all_eq_true.mp hAll o (hSub o ho)
  have hMkNoTp4 : ∀ {opsRest : List Op}, (∀ o ∈ opsRest, o ∈ remOps) →
      (tpidrMode = none → checkAtomNoMrsTpidrBlockInsnsSlow atom n (curOff + 4) = true ∨
        opsRest.all (fun o => !opUsesTlsBase o) = true) :=
    fun hSub hF => (hNoTp hF).imp (fun h => (hNoMrsTpSplit h).2) (hSubAll hSub)
  have hMkNoSvc4 : ∀ {opsRest : List Op}, (∀ o ∈ opsRest, o ∈ remOps) →
      (svcNoTpidr = true ∨ tpidrMode = some .discarded ∨
        (tpidrMode = none ∧ checkAtomNoTpidrBlockInsnsSlow atom n (curOff + 4) = true) ∨
        opsRest.all (fun o => !opUsesSyscall o) = true) := fun hSub => by
    rcases hNoSvc with hS0 | h | ⟨hN, hT⟩ | hS
    · exact Or.inl hS0
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨hN, (hNoTpSplit hT).2⟩))
    · exact Or.inr (Or.inr (Or.inr (hSubAll hSub hS)))
  have hRunNoReloc := checkArm64AtomBlockInsns_sound_nonReloc_run H n curOff st freeSlots d64Spills remOps fs env tr s
    insn hCompat hSlots hOpsSub hLive hNoD64 hNoTp hNoSvc hCodeAt hNoTpSplit hNoMrsTpSplit (ih := fwd_ih_u ih)
  have hRunGoMultiOrNoReloc :
      (match checkArm64AtomGoMultiInsn atom cc curOff n insn st freeSlots with
      | some (extra, st', fs') =>
          match (generalizing := false) extra, n with
          | 1, n' + 1 =>
              checkArm64AtomBlockInsnsSlow atom ccTable cc hints (mcfgOfBase 0#64 fn.entry hints.blocks)
                (frameChunksInitSlots hints.frameBaseOff hints.chunks) term
                n' (curOff + 8) st' fs' d64Spills remOps
          | 2, n' + 2 =>
              checkArm64AtomBlockInsnsSlow atom ccTable cc hints (mcfgOfBase 0#64 fn.entry hints.blocks)
                (frameChunksInitSlots hints.frameBaseOff hints.chunks) term
                n' (curOff + 12) st' fs' d64Spills remOps
          | 3, n' + 3 =>
              checkArm64AtomBlockInsnsSlow atom ccTable cc hints (mcfgOfBase 0#64 fn.entry hints.blocks)
                (frameChunksInitSlots hints.frameBaseOff hints.chunks) term
                n' (curOff + 16) st' fs' d64Spills remOps
          | 4, n' + 4 =>
              checkArm64AtomBlockInsnsSlow atom ccTable cc hints (mcfgOfBase 0#64 fn.entry hints.blocks)
                (frameChunksInitSlots hints.frameBaseOff hints.chunks) term
                n' (curOff + 20) st' fs' d64Spills remOps
          | _, _ => false
      | none =>
          match checkArm64AtomNoRelocStep cc
              (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
              insn st freeSlots remOps with
          | some (st', fs', opsRest) =>
              checkArm64AtomBlockInsnsSlow atom ccTable cc hints (mcfgOfBase 0#64 fn.entry hints.blocks)
                (frameChunksInitSlots hints.frameBaseOff hints.chunks) term
                n (curOff + 4) st' fs' d64Spills opsRest
          | none =>
              match checkArm64AtomMixedStep cc
                  (some (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks))
                  insn st freeSlots remOps with
              | some (st', fs', opsRest) =>
                  checkArm64AtomBlockInsnsSlow atom ccTable cc hints (mcfgOfBase 0#64 fn.entry hints.blocks)
                    (frameChunksInitSlots hints.frameBaseOff hints.chunks) term
                    n (curOff + 4) st' fs' d64Spills opsRest
              | none =>
                  match checkArm64FramePtrSetup cc insn st [] with
                  | some st' =>
                      checkArm64AtomBlockInsnsSlow atom ccTable cc hints (mcfgOfBase 0#64 fn.entry hints.blocks)
                        (frameChunksInitSlots hints.frameBaseOff hints.chunks) term
                        n (curOff + 4) st' freeSlots d64Spills remOps
                  | none =>
                      match checkArm64AtomGoFramePtrSetup cc insn st with
                      | some st' =>
                          checkArm64AtomBlockInsnsSlow atom ccTable cc hints (mcfgOfBase 0#64 fn.entry hints.blocks)
                            (frameChunksInitSlots hints.frameBaseOff hints.chunks) term
                            n (curOff + 4) st' freeSlots d64Spills remOps
                      | none => false) = true →
      BlockInsnsGoal tpidrMode svcNoTpidr atom pl ctx cc hints onExit envCtx tp rb0 cap blkId term
        post tailPost jump cont curOff st freeSlots d64Spills remOps fs env tr s := by
    intro hChkM
    cases hGoM : checkArm64AtomGoMultiInsn atom cc curOff n insn st freeSlots with
    | none =>
        simp only [hGoM] at hChkM
        exact hRunNoReloc hChkM
    | some goRes =>
        rcases goRes with ⟨extra, st', fs'⟩
        simp only [hGoM] at hChkM
        have hEntrySp : fs.entrySp = rb0.sp := fsCompatOpt_entrySp hCompat
        let FrameGo := StackRem ∗ d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp ∗
          wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
            remOps env (fun env' => wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env')
        have hCodeK : ∀ (k : Nat) (ik : _root_.Arm64.Instr),
            decodeNoRelocAt atom (curOff + k) = some ik → ik ≠ .system false 0#16 →
            ctx ⊢ arm64DecodedAt ((base + BitVec.ofNat 64 curOff) + BitVec.ofNat 64 k) ik := by
          intro k ik hDk hNe
          rw [blockInsns_nextPc base curOff k]
          exact decodeNoRelocAt_codeAt H.hAlignAtom H.hCode hDk hNe
        unfold checkArm64AtomGoMultiInsn at hGoM
        cases insn with
        | moveWide w op rd imm16 hw =>
            cases w <;> try (simp at hGoM)
            cases op <;> try (simp at hGoM)
            cases rd <;> try (simp at hGoM)
            rename_i r27
            by_cases h27 : r27 = 27#5
            · subst h27
              cases n with
              | zero => simp at hGoM
              | succ n1 =>
                  simp only at hGoM
                  cases hD1 : decodeNoRelocAt atom (curOff + 4) with
                  | none => simp [hD1] at hGoM
                  | some i1 =>
                      simp only [hD1] at hGoM
                      cases hE1 : checkArm64AtomGoLargeEpilogue cc (.moveWide .W64 .MOVZ (.gpr 27#5) imm16 hw) i1 st with
                      | some st1 =>
                          simp only [hE1, Option.some.injEq, Prod.mk.injEq] at hGoM
                          rcases hGoM with ⟨rfl, rfl, rfl⟩
                          have hNe1 : i1 ≠ .system false 0#16 := by
                            intro hEq; subst hEq; simp [checkArm64AtomGoLargeEpilogue, checkArm64AtomGoLargeEpilogueTail] at hE1
                          have hNoTp8 : tpidrMode = none →
                              checkAtomNoMrsTpidrBlockInsnsSlow atom n1 (curOff + 8) = true ∨
                              remOps.all (fun o => !opUsesTlsBase o) = true := fun hF =>
                            (hNoTp hF).imp (fun h => by
                              simpa [Nat.add_assoc] using checkAtomNoMrsTpidrBlockInsnsSlow_step_decode hD1 (hNoMrsTpSplit h).2) id
                          have hNoSvc8 : svcNoTpidr = true ∨ tpidrMode = some .discarded ∨
                              (tpidrMode = none ∧ checkAtomNoTpidrBlockInsnsSlow atom n1 (curOff + 8) = true) ∨
                              remOps.all (fun o => !opUsesSyscall o) = true := by
                            rcases hNoSvc with hS0 | h | ⟨hN, hT⟩ | hS
                            · exact Or.inl hS0
                            · exact Or.inr (Or.inl h)
                            · exact Or.inr (Or.inr (Or.inl ⟨hN, by
                                simpa [Nat.add_assoc] using checkAtomNoTpidrBlockInsnsSlow_step_decode hD1 (hNoTpSplit hT).2⟩))
                            · exact Or.inr (Or.inr (Or.inr hS))
                          refine Entails.trans (by dsimp only [FrameGo, StackRem]; sep_perm)
                            (checkArm64AtomGoLargeEpilogue_step (ctx := ctx) (cc := cc)
                              (pc := base + BitVec.ofNat 64 curOff) (tp := tp) (fs := fs) (env := env) (tr := tr) (s := s)
                              (F := freeSlotsRes rb0.sp freeSlots ∗ FrameGo)
                              (cont := cont) hCodeAt (hCodeK 4 i1 hD1 hNe1) hE1 (fun s' tr' => by
                                rw [blockInsns_nextPc base curOff 8]
                                exact Entails.trans (by dsimp only [FrameGo, StackRem]; sep_perm)
                                  (ih n1 (by omega) (curOff + 8) st1 freeSlots d64Spills remOps fs env tr' s'
                                    hCompat (slotPerm_of_savedRetEq hSlots (checkArm64AtomGoLargeEpilogue_saved_ret hE1)) hOpsSub
                                    (blockInsns_liveShift (m := n1) (k := 2) (by omega) hLive)
                                    (blockInsns_noD64Shift (m := n1) (k := 2) (by omega) hNoD64)
                                    hChkM hNoTp8 hNoSvc8)))
                      | none =>
                          simp only [hE1] at hGoM
                          by_cases hn2 : 2 ≤ n1 + 1
                          · simp only [hn2, ↓reduceIte] at hGoM
                            cases n1 with
                            | zero => omega
                            | succ n2 =>
                                cases hD2 : decodeNoRelocAt atom (curOff + 8) with
                                | none => simp [hD2] at hGoM
                                | some i2 =>
                                    simp only [hD2] at hGoM
                                    cases hE2 : checkArm64AtomGoLargeEpilogueMovk cc (.moveWide .W64 .MOVZ (.gpr 27#5) imm16 hw) i1 i2 st with
                                    | some st2 =>
                                        simp only [hE2, Option.some.injEq, Prod.mk.injEq] at hGoM
                                        rcases hGoM with ⟨rfl, rfl, rfl⟩
                                        have hNe1 : i1 ≠ .system false 0#16 := by
                                          intro hEq; subst hEq; simp [checkArm64AtomGoLargeEpilogueMovk] at hE2
                                        have hNe2 : i2 ≠ .system false 0#16 := by
                                          intro hEq; subst hEq
                                          simp only [checkArm64AtomGoLargeEpilogueMovk, checkArm64AtomGoLargeEpilogueTail] at hE2
                                          split at hE2 <;> cases hE2
                                        have hNoTp12 : tpidrMode = none →
                                            checkAtomNoMrsTpidrBlockInsnsSlow atom n2 (curOff + 12) = true ∨
                                            remOps.all (fun o => !opUsesTlsBase o) = true := fun hF =>
                                          (hNoTp hF).imp (fun h => by
                                            have h1 : checkAtomNoMrsTpidrBlockInsnsSlow atom (n2 + 1) (curOff + 8) = true := by
                                              simpa [Nat.add_assoc] using checkAtomNoMrsTpidrBlockInsnsSlow_step_decode hD1 (hNoMrsTpSplit h).2
                                            simpa [Nat.add_assoc] using checkAtomNoMrsTpidrBlockInsnsSlow_step_decode hD2 h1) id
                                        have hNoSvc12 : svcNoTpidr = true ∨ tpidrMode = some .discarded ∨
                                            (tpidrMode = none ∧ checkAtomNoTpidrBlockInsnsSlow atom n2 (curOff + 12) = true) ∨
                                            remOps.all (fun o => !opUsesSyscall o) = true := by
                                          rcases hNoSvc with hS0 | h | ⟨hN, hT⟩ | hS
                                          · exact Or.inl hS0
                                          · exact Or.inr (Or.inl h)
                                          · exact Or.inr (Or.inr (Or.inl ⟨hN, by
                                              have h1 : checkAtomNoTpidrBlockInsnsSlow atom (n2 + 1) (curOff + 8) = true := by
                                                simpa [Nat.add_assoc] using checkAtomNoTpidrBlockInsnsSlow_step_decode hD1 (hNoTpSplit hT).2
                                              simpa [Nat.add_assoc] using checkAtomNoTpidrBlockInsnsSlow_step_decode hD2 h1⟩))
                                          · exact Or.inr (Or.inr (Or.inr hS))
                                        refine Entails.trans (by dsimp only [FrameGo, StackRem]; sep_perm)
                                          (checkArm64AtomGoLargeEpilogueMovk_step (ctx := ctx) (cc := cc)
                                            (pc := base + BitVec.ofNat 64 curOff) (tp := tp) (fs := fs) (env := env) (tr := tr) (s := s)
                                            (F := freeSlotsRes rb0.sp freeSlots ∗ FrameGo)
                                            (cont := cont) hCodeAt (hCodeK 4 i1 hD1 hNe1) (hCodeK 8 i2 hD2 hNe2) hE2 (fun s' tr' => by
                                              rw [blockInsns_nextPc base curOff 12]
                                              exact Entails.trans (by dsimp only [FrameGo, StackRem]; sep_perm)
                                                (ih n2 (by omega) (curOff + 12) st2 freeSlots d64Spills remOps fs env tr' s'
                                                  hCompat (slotPerm_of_savedRetEq hSlots (checkArm64AtomGoLargeEpilogueMovk_saved_ret hE2)) hOpsSub
                                                  (blockInsns_liveShift (m := n2) (k := 3) (by omega) hLive)
                                                  (blockInsns_noD64Shift (m := n2) (k := 3) (by omega) hNoD64)
                                                  hChkM hNoTp12 hNoSvc12)))
                                    | none =>
                                        simp only [hE2] at hGoM
                                        by_cases hn3 : 3 ≤ n2 + 2
                                        · simp only [hn3, ↓reduceIte] at hGoM
                                          cases n2 with
                                          | zero => omega
                                          | succ n3 =>
                                              cases hD3 : decodeNoRelocAt atom (curOff + 12) with
                                              | none => simp [hD3] at hGoM
                                              | some i3 =>
                                                  simp only [hD3] at hGoM
                                                  cases hP3 : checkArm64AtomGoLargePrologue cc (.moveWide .W64 .MOVZ (.gpr 27#5) imm16 hw) i1 i2 i3 st freeSlots with
                                                  | some res3 =>
                                                      rcases res3 with ⟨st3, fs3⟩
                                                      simp only [hP3, Option.some.injEq, Prod.mk.injEq] at hGoM
                                                      rcases hGoM with ⟨rfl, rfl, rfl⟩
                                                      have hNe1 : i1 ≠ .system false 0#16 := by
                                                        intro hEq; subst hEq; simp [checkArm64AtomGoLargePrologue, checkArm64AtomGoLargePrologueTail] at hP3
                                                      have hNe2 : i2 ≠ .system false 0#16 := by
                                                        intro hEq; subst hEq; simp [checkArm64AtomGoLargePrologue, checkArm64AtomGoLargePrologueTail] at hP3
                                                      have hNe3 : i3 ≠ .system false 0#16 := by
                                                        intro hEq; subst hEq; simp [checkArm64AtomGoLargePrologue, checkArm64AtomGoLargePrologueTail] at hP3
                                                      have hNoTp16 : tpidrMode = none →
                                                          checkAtomNoMrsTpidrBlockInsnsSlow atom n3 (curOff + 16) = true ∨
                                                          remOps.all (fun o => !opUsesTlsBase o) = true := fun hF =>
                                                        (hNoTp hF).imp (fun h => by
                                                          have h1 : checkAtomNoMrsTpidrBlockInsnsSlow atom (n3 + 2) (curOff + 8) = true := by
                                                            simpa [Nat.add_assoc] using checkAtomNoMrsTpidrBlockInsnsSlow_step_decode hD1 (hNoMrsTpSplit h).2
                                                          have h2 : checkAtomNoMrsTpidrBlockInsnsSlow atom (n3 + 1) (curOff + 12) = true := by
                                                            simpa [Nat.add_assoc] using checkAtomNoMrsTpidrBlockInsnsSlow_step_decode hD2 h1
                                                          simpa [Nat.add_assoc] using checkAtomNoMrsTpidrBlockInsnsSlow_step_decode hD3 h2) id
                                                      have hNoSvc16 : svcNoTpidr = true ∨ tpidrMode = some .discarded ∨
                                                          (tpidrMode = none ∧ checkAtomNoTpidrBlockInsnsSlow atom n3 (curOff + 16) = true) ∨
                                                          remOps.all (fun o => !opUsesSyscall o) = true := by
                                                        rcases hNoSvc with hS0 | h | ⟨hN, hT⟩ | hS
                                                        · exact Or.inl hS0
                                                        · exact Or.inr (Or.inl h)
                                                        · exact Or.inr (Or.inr (Or.inl ⟨hN, by
                                                            have h1 : checkAtomNoTpidrBlockInsnsSlow atom (n3 + 2) (curOff + 8) = true := by
                                                              simpa [Nat.add_assoc] using checkAtomNoTpidrBlockInsnsSlow_step_decode hD1 (hNoTpSplit hT).2
                                                            have h2 : checkAtomNoTpidrBlockInsnsSlow atom (n3 + 1) (curOff + 12) = true := by
                                                              simpa [Nat.add_assoc] using checkAtomNoTpidrBlockInsnsSlow_step_decode hD2 h1
                                                            simpa [Nat.add_assoc] using checkAtomNoTpidrBlockInsnsSlow_step_decode hD3 h2⟩))
                                                        · exact Or.inr (Or.inr (Or.inr hS))
                                                      refine Entails.trans (by dsimp only [FrameGo, StackRem]; sep_perm)
                                                        (checkArm64AtomGoLargePrologue_step (ctx := ctx) (cc := cc)
                                                          (pc := base + BitVec.ofNat 64 curOff) (tp := tp) (env := env) (tr := tr) (s := s) (F := FrameGo)
                                                          (cont := cont) hEntrySp hCodeAt (hCodeK 4 i1 hD1 hNe1)
                                                          (hCodeK 8 i2 hD2 hNe2) (hCodeK 12 i3 hD3 hNe3) hP3 (fun s' tr' => by
                                                            rw [blockInsns_nextPc base curOff 16]
                                                            exact Entails.trans (by dsimp only [FrameGo, StackRem]; sep_perm)
                                                              (ih n3 (by omega) (curOff + 16) st3 fs3 d64Spills remOps fs env tr' s'
                                                                hCompat (checkArm64AtomGoLargePrologue_slotPerm hP3 hSlots) hOpsSub
                                                                (blockInsns_liveShift (m := n3) (k := 4) (by omega) hLive)
                                                                (blockInsns_noD64Shift (m := n3) (k := 4) (by omega) hNoD64)
                                                                hChkM hNoTp16 hNoSvc16)))
                                                  | none =>
                                                      simp only [hP3] at hGoM
                                                      by_cases hn4 : 4 ≤ n3 + 3
                                                      · simp only [hn4, ↓reduceIte] at hGoM
                                                        cases n3 with
                                                        | zero => omega
                                                        | succ n4 =>
                                                            cases hD4 : decodeNoRelocAt atom (curOff + 16) with
                                                            | none => simp [hD4] at hGoM
                                                            | some i4 =>
                                                                simp only [hD4] at hGoM
                                                                cases hP4 : checkArm64AtomGoLargePrologueMovk cc (.moveWide .W64 .MOVZ (.gpr 27#5) imm16 hw) i1 i2 i3 i4 st freeSlots with
                                                                | none => simp [hP4] at hGoM
                                                                | some res4 =>
                                                                    rcases res4 with ⟨st4, fs4⟩
                                                                    simp only [hP4, Option.some.injEq, Prod.mk.injEq] at hGoM
                                                                    rcases hGoM with ⟨rfl, rfl, rfl⟩
                                                                    have hNe1 : i1 ≠ .system false 0#16 := by
                                                                      intro hEq; subst hEq; simp [checkArm64AtomGoLargePrologueMovk] at hP4
                                                                    have hNe2 : i2 ≠ .system false 0#16 := by
                                                                      intro hEq; subst hEq
                                                                      simp only [checkArm64AtomGoLargePrologueMovk, checkArm64AtomGoLargePrologueTail] at hP4
                                                                      split at hP4 <;> cases hP4
                                                                    have hNe3 : i3 ≠ .system false 0#16 := by
                                                                      intro hEq; subst hEq
                                                                      simp only [checkArm64AtomGoLargePrologueMovk, checkArm64AtomGoLargePrologueTail] at hP4
                                                                      split at hP4 <;> cases hP4
                                                                    have hNe4 : i4 ≠ .system false 0#16 := by
                                                                      intro hEq; subst hEq
                                                                      simp only [checkArm64AtomGoLargePrologueMovk, checkArm64AtomGoLargePrologueTail] at hP4
                                                                      split at hP4 <;> cases hP4
                                                                    have hNoTp20 : tpidrMode = none →
                                                                        checkAtomNoMrsTpidrBlockInsnsSlow atom n4 (curOff + 20) = true ∨
                                                                        remOps.all (fun o => !opUsesTlsBase o) = true := fun hF =>
                                                                      (hNoTp hF).imp (fun h => by
                                                                        have h1 : checkAtomNoMrsTpidrBlockInsnsSlow atom (n4 + 3) (curOff + 8) = true := by
                                                                          simpa [Nat.add_assoc] using checkAtomNoMrsTpidrBlockInsnsSlow_step_decode hD1 (hNoMrsTpSplit h).2
                                                                        have h2 : checkAtomNoMrsTpidrBlockInsnsSlow atom (n4 + 2) (curOff + 12) = true := by
                                                                          simpa [Nat.add_assoc] using checkAtomNoMrsTpidrBlockInsnsSlow_step_decode hD2 h1
                                                                        have h3 : checkAtomNoMrsTpidrBlockInsnsSlow atom (n4 + 1) (curOff + 16) = true := by
                                                                          simpa [Nat.add_assoc] using checkAtomNoMrsTpidrBlockInsnsSlow_step_decode hD3 h2
                                                                        simpa [Nat.add_assoc] using checkAtomNoMrsTpidrBlockInsnsSlow_step_decode hD4 h3) id
                                                                    have hNoSvc20 : svcNoTpidr = true ∨ tpidrMode = some .discarded ∨
                                                                        (tpidrMode = none ∧ checkAtomNoTpidrBlockInsnsSlow atom n4 (curOff + 20) = true) ∨
                                                                        remOps.all (fun o => !opUsesSyscall o) = true := by
                                                                      rcases hNoSvc with hS0 | h | ⟨hN, hT⟩ | hS
                                                                      · exact Or.inl hS0
                                                                      · exact Or.inr (Or.inl h)
                                                                      · exact Or.inr (Or.inr (Or.inl ⟨hN, by
                                                                          have h1 : checkAtomNoTpidrBlockInsnsSlow atom (n4 + 3) (curOff + 8) = true := by
                                                                            simpa [Nat.add_assoc] using checkAtomNoTpidrBlockInsnsSlow_step_decode hD1 (hNoTpSplit hT).2
                                                                          have h2 : checkAtomNoTpidrBlockInsnsSlow atom (n4 + 2) (curOff + 12) = true := by
                                                                            simpa [Nat.add_assoc] using checkAtomNoTpidrBlockInsnsSlow_step_decode hD2 h1
                                                                          have h3 : checkAtomNoTpidrBlockInsnsSlow atom (n4 + 1) (curOff + 16) = true := by
                                                                            simpa [Nat.add_assoc] using checkAtomNoTpidrBlockInsnsSlow_step_decode hD3 h2
                                                                          simpa [Nat.add_assoc] using checkAtomNoTpidrBlockInsnsSlow_step_decode hD4 h3⟩))
                                                                      · exact Or.inr (Or.inr (Or.inr hS))
                                                                    refine Entails.trans (by dsimp only [FrameGo, StackRem]; sep_perm)
                                                                      (checkArm64AtomGoLargePrologueMovk_step (ctx := ctx) (cc := cc)
                                                                        (pc := base + BitVec.ofNat 64 curOff) (tp := tp) (env := env) (tr := tr) (s := s) (F := FrameGo)
                                                                        (cont := cont) hEntrySp hCodeAt (hCodeK 4 i1 hD1 hNe1)
                                                                        (hCodeK 8 i2 hD2 hNe2) (hCodeK 12 i3 hD3 hNe3) (hCodeK 16 i4 hD4 hNe4)
                                                                        hP4 (fun s' tr' => by
                                                                          rw [blockInsns_nextPc base curOff 20]
                                                                          exact Entails.trans (by dsimp only [FrameGo, StackRem]; sep_perm)
                                                                            (ih n4 (by omega) (curOff + 20) st4 fs4 d64Spills remOps fs env tr' s'
                                                                              hCompat (checkArm64AtomGoLargePrologueMovk_slotPerm hP4 hSlots) hOpsSub
                                                                              (blockInsns_liveShift (m := n4) (k := 5) (by omega) hLive)
                                                                              (blockInsns_noD64Shift (m := n4) (k := 5) (by omega) hNoD64)
                                                                              hChkM hNoTp20 hNoSvc20)))
                                                      · simp [hn4] at hGoM
                                        · simp [hn3] at hGoM
                          · simp [hn2] at hGoM
            · simp [h27] at hGoM
        | addSubImm w op rd rn imm12 shift12 =>
            cases w <;> try (simp at hGoM)
            cases op <;> try (simp at hGoM)
            cases rd <;> try (simp at hGoM)
            rename_i r20
            by_cases h20 : r20 = 20#5
            · subst h20
              cases rn <;> try (simp at hGoM)
              cases n with
              | zero => simp at hGoM
              | succ n1 =>
                  cases n1 with
                  | zero => simp at hGoM
                  | succ n2 =>
                      simp only at hGoM
                      cases hD1 : decodeNoRelocAt atom (curOff + 4) with
                      | none => simp [hD1] at hGoM
                      | some i1 =>
                          cases hD2 : decodeNoRelocAt atom (curOff + 8) with
                          | none => simp [hD1, hD2] at hGoM
                          | some i2 =>
                              simp only [hD1, hD2] at hGoM
                              cases hMed : checkArm64AtomGoMedPrologue cc (.addSubImm .W64 .SUB (.gpr 20#5) .sp imm12 shift12) i1 i2 st freeSlots with
                              | none => simp [hMed] at hGoM
                              | some resM =>
                                  rcases resM with ⟨stM, fsM⟩
                                  simp only [hMed, Option.some.injEq, Prod.mk.injEq] at hGoM
                                  rcases hGoM with ⟨rfl, rfl, rfl⟩
                                  have hNe1 : i1 ≠ .system false 0#16 := by
                                    intro hEq; subst hEq; simp [checkArm64AtomGoMedPrologue] at hMed
                                  have hNe2 : i2 ≠ .system false 0#16 := by
                                    intro hEq; subst hEq; simp [checkArm64AtomGoMedPrologue] at hMed
                                  have hNoTp12 : tpidrMode = none →
                                      checkAtomNoMrsTpidrBlockInsnsSlow atom n2 (curOff + 12) = true ∨
                                      remOps.all (fun o => !opUsesTlsBase o) = true := fun hF =>
                                    (hNoTp hF).imp (fun h => by
                                      have h1 : checkAtomNoMrsTpidrBlockInsnsSlow atom (n2 + 1) (curOff + 8) = true := by
                                        simpa [Nat.add_assoc] using checkAtomNoMrsTpidrBlockInsnsSlow_step_decode hD1 (hNoMrsTpSplit h).2
                                      simpa [Nat.add_assoc] using checkAtomNoMrsTpidrBlockInsnsSlow_step_decode hD2 h1) id
                                  have hNoSvc12 : svcNoTpidr = true ∨ tpidrMode = some .discarded ∨
                                      (tpidrMode = none ∧ checkAtomNoTpidrBlockInsnsSlow atom n2 (curOff + 12) = true) ∨
                                      remOps.all (fun o => !opUsesSyscall o) = true := by
                                    rcases hNoSvc with hS0 | h | ⟨hN, hT⟩ | hS
                                    · exact Or.inl hS0
                                    · exact Or.inr (Or.inl h)
                                    · exact Or.inr (Or.inr (Or.inl ⟨hN, by
                                        have h1 : checkAtomNoTpidrBlockInsnsSlow atom (n2 + 1) (curOff + 8) = true := by
                                          simpa [Nat.add_assoc] using checkAtomNoTpidrBlockInsnsSlow_step_decode hD1 (hNoTpSplit hT).2
                                        simpa [Nat.add_assoc] using checkAtomNoTpidrBlockInsnsSlow_step_decode hD2 h1⟩))
                                    · exact Or.inr (Or.inr (Or.inr hS))
                                  refine Entails.trans (by dsimp only [FrameGo, StackRem]; sep_perm)
                                    (checkArm64AtomGoMedPrologue_step (ctx := ctx) (cc := cc)
                                      (pc := base + BitVec.ofNat 64 curOff) (tp := tp) (env := env) (tr := tr) (s := s) (F := FrameGo)
                                      (cont := cont) hEntrySp hCodeAt (hCodeK 4 i1 hD1 hNe1)
                                      (hCodeK 8 i2 hD2 hNe2) hMed (fun s' tr' => by
                                        rw [blockInsns_nextPc base curOff 12]
                                        exact Entails.trans (by dsimp only [FrameGo, StackRem]; sep_perm)
                                          (ih n2 (by omega) (curOff + 12) stM fsM d64Spills remOps fs env tr' s'
                                            hCompat (checkArm64AtomGoMedPrologue_slotPerm hMed hSlots) hOpsSub
                                            (blockInsns_liveShift (m := n2) (k := 3) (by omega) hLive)
                                            (blockInsns_noD64Shift (m := n2) (k := 3) (by omega) hNoD64)
                                            hChkM hNoTp12 hNoSvc12)))
            · simp [h20] at hGoM
        | _ => simp at hGoM
  unfold checkArm64AtomBlockInsnsSlow at hChk
  simp only [hRel, hBoundsT, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hDec,
    hSvcBadF, hIsTailBrF, hIsSwitchF, hIsTermF, hSelfOpt, hBlrAdr, hProbe, checkArm64AtomD64Step] at hChk
  have hRunD64Pro : ∀ st' fs' d64',
      checkArm64AtomD64Prologue insn st freeSlots d64Spills = some (st', fs', d64') →
      checkArm64AtomBlockInsnsSlow atom ccTable cc hints (mcfgOfBase 0#64 fn.entry hints.blocks)
        (frameChunksInitSlots hints.frameBaseOff hints.chunks) term
        n (curOff + 4) st' fs' d64' remOps = true →
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
          st.locMap st.savedMap st.retState env tr s ∗
        StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp ∗
        wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
          remOps env (fun env' => wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env')) ⊢
      WpAtEff (fun out _ => onExit out) (base + BitVec.ofNat 64 curOff) cont := fun st' fs' d64' hProD hChk' => by
    let FrameD := StackRem ∗ tpidrOpt tpidrMode tp ∗
      wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
        remOps env (fun env' => wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env')
    refine Entails.trans (by dsimp only [FrameD, StackRem]; sep_perm)
      (checkArm64AtomD64Prologue_step (exactPres := exactPres) (ctx := ctx) (cc := cc)
        (pc := base + BitVec.ofNat 64 curOff) (insn := insn)
        (st := st) (st' := st') (freeSlots := freeSlots) (fs' := fs')
        (d64Spills := d64Spills) (d64' := d64')
        (onExit := onExit) (tp := tp) (rb0 := rb0) (ab := ab) (fs := fs)
        (env := env) (tr := tr) (s := s) (F := FrameD) (cont := cont)
        hSp0Al hCompat hCodeAt hProD
        (fun s' tr' => by
          rw [hNextPc]
          exact Entails.trans (by dsimp only [FrameD, StackRem]; sep_perm)
            (ih n (Nat.lt_succ_self n) (curOff + 4) st' fs' d64' remOps fs env tr' s'
              hCompat (checkArm64AtomD64Prologue_slotPerm hProD hSlots) hOpsSub hLive4 hNoD64_4 hChk' (hMkNoTp4 fun _ h => h) (hMkNoSvc4 fun _ h => h))))
  have hRunD64Epi : ∀ st' fs' d64',
      checkArm64AtomD64Epilogue cc insn st freeSlots d64Spills = some (st', fs', d64') →
      checkArm64AtomBlockInsnsSlow atom ccTable cc hints (mcfgOfBase 0#64 fn.entry hints.blocks)
        (frameChunksInitSlots hints.frameBaseOff hints.chunks) term
        n (curOff + 4) st' fs' d64' remOps = true →
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
          st.locMap st.savedMap st.retState env tr s ∗
        StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp ∗
        wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
          remOps env (fun env' => wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env')) ⊢
      WpAtEff (fun out _ => onExit out) (base + BitVec.ofNat 64 curOff) cont := fun st' fs' d64' hEpiD hChk' => by
    let FrameD := StackRem ∗ tpidrOpt tpidrMode tp ∗
      wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
        remOps env (fun env' => wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env')
    refine Entails.trans (by dsimp only [FrameD, StackRem]; sep_perm)
      (checkArm64AtomD64Epilogue_step (exactPres := exactPres) (ctx := ctx) (cc := cc)
        (pc := base + BitVec.ofNat 64 curOff) (insn := insn)
        (st := st) (st' := st') (freeSlots := freeSlots) (fs' := fs')
        (d64Spills := d64Spills) (d64' := d64')
        (onExit := onExit) (tp := tp) (rb0 := rb0) (ab := ab) (fs := fs)
        (env := env) (tr := tr) (s := s) (F := FrameD) (cont := cont)
        hSp0Al hCompat hNoD64Cur hCodeAt hEpiD
        (fun fsNew s' tr' hCompatNew hAbEq => by
          rw [hNextPc]
          refine Entails.trans (by dsimp only [FrameD, StackRem]; rw [← hAbEq]; sep_perm)
            (ih n (Nat.lt_succ_self n) (curOff + 4) st' fs' d64' remOps fsNew env tr' s'
              hCompatNew (checkArm64AtomD64Epilogue_slotPerm hEpiD hSlots) hOpsSub hLive4 hNoD64_4 hChk' (hMkNoTp4 fun _ h => h) (hMkNoSvc4 fun _ h => h))))
  cases hTrack : (!d64Spills.isEmpty || hints.blocks.any fun b => !b.d64Spills.isEmpty) with
  | true =>
      simp only [hTrack, ↓reduceIte] at hChk
      cases hProD : checkArm64AtomD64Prologue insn st freeSlots d64Spills with
      | some r =>
          rcases r with ⟨st', fs', d64'⟩
          simp only [hProD] at hChk
          exact hRunD64Pro st' fs' d64' hProD hChk
      | none =>
          simp only [hProD] at hChk
          cases hEpiD : checkArm64AtomD64Epilogue cc insn st freeSlots d64Spills with
          | some r =>
              rcases r with ⟨st', fs', d64'⟩
              simp only [hEpiD] at hChk
              exact hRunD64Epi st' fs' d64' hEpiD hChk
          | none =>
              simp only [hEpiD] at hChk
              exact hRunGoMultiOrNoReloc hChk
  | false =>
      simp only [hTrack, Bool.false_eq_true, ↓reduceIte] at hChk
      have hD64Nil : d64Spills = [] := by
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hTrack
        exact List.isEmpty_iff.mp hTrack.1
      cases hStpD : checkArm64AtomStpD64Spill insn st freeSlots with
      | some stpRes =>
          rcases stpRes with ⟨st', fs'⟩
          simp only [hStpD] at hChk
          cases exactPres with
          | true =>
              have hFrameSp : fs.entrySp = rb0.sp := fsCompatOpt_entrySp hCompat
              -- Wait: `checkArm64AtomStpD64Spill_step` only needs `FsCompat` for `fs.entrySp = rb0.sp`;
              -- `FsCompatExact` implies `FsCompat`!
              have hCompatF : FsCompat rb0 ab fs := by
                rcases hCompat with ⟨h1, h2, h3, h4⟩
                refine ⟨h1, h2, h3, fun l => ?_, fun _ _ => by rw [h4], by rw [h4], fun n _ _ => by rw [h4]; rfl⟩
                rw [h4]; cases l <;> rfl
              let FrameStpD := StackRem ∗ d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp ∗
                wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                  remOps env (fun env' => wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env')
              have hStep := checkArm64AtomStpD64Spill_step (useTpidr := false) (ctx := ctx) (cc := cc)
                (pc := base + BitVec.ofNat 64 curOff) (insn := insn)
                (st := st) (st' := st') (freeSlots := freeSlots) (fs' := fs')
                (onExit := onExit) (tp := tp) (rb0 := rb0) (ab := ab)
                (fs := fs) (env := env) (tr := tr) (s := s)
                (cont := fun pc' => ⌜pc' = base + BitVec.ofNat 64 (curOff + 4)⌝ ∗
                  l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                  L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st'.spOffset)
                    st'.locMap st'.savedMap st'.retState env tr s ∗
                  freeSlotsRes rb0.sp fs')
                hSp0Al hCompatF hCodeAt hStpD
                (by rw [hNextPc]; exact wpAtEff_of_reachesEff (reachesEffG_refl (A := arm64EffHoareArch)))
              have hFramed := Entails.trans (sepConj_mono_left FrameStpD hStep) (wpAtEff_frame FrameStpD)
              refine Entails.trans (Q := (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                  L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                    st.locMap st.savedMap st.retState env tr s ∗ freeSlotsRes rb0.sp freeSlots) ∗ FrameStpD)
                (by dsimp only [FrameStpD, StackRem]; sep_perm) ?_
              refine Entails.trans (Entails.trans hFramed (Entails.of_eq (sepConj_emp _).symm)) ?_
              refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_)) wpAtEff_bind
              refine Entails.trans (sepConj_elim_right _ _) ?_
              rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hPc' => ?_; subst hPc'
              refine Entails.trans (by dsimp only [FrameStpD, StackRem]; sep_perm)
                (ih n (Nat.lt_succ_self n) (curOff + 4) st' fs' d64Spills remOps fs env tr s
                  hCompat (checkArm64AtomStpD64Spill_slotPerm hStpD hSlots) hOpsSub hLive4 hNoD64_4 hChk (hMkNoTp4 fun _ h => h) (hMkNoSvc4 fun _ h => h))
          | false =>
              let FrameStpD := StackRem ∗ d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp ∗
                wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                  remOps env (fun env' => wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env')
              have hStep := checkArm64AtomStpD64Spill_step (useTpidr := false) (ctx := ctx) (cc := cc)
                (pc := base + BitVec.ofNat 64 curOff) (insn := insn)
                (st := st) (st' := st') (freeSlots := freeSlots) (fs' := fs')
                (onExit := onExit) (tp := tp) (rb0 := rb0) (ab := ab)
                (fs := fs) (env := env) (tr := tr) (s := s)
                (cont := fun pc' => ⌜pc' = base + BitVec.ofNat 64 (curOff + 4)⌝ ∗
                  l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                  L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st'.spOffset)
                    st'.locMap st'.savedMap st'.retState env tr s ∗
                  freeSlotsRes rb0.sp fs')
                hSp0Al hCompat hCodeAt hStpD
                (by rw [hNextPc]; exact wpAtEff_of_reachesEff (reachesEffG_refl (A := arm64EffHoareArch)))
              have hFramed := Entails.trans (sepConj_mono_left FrameStpD hStep) (wpAtEff_frame FrameStpD)
              refine Entails.trans (Q := (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                  L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                    st.locMap st.savedMap st.retState env tr s ∗ freeSlotsRes rb0.sp freeSlots) ∗ FrameStpD)
                (by dsimp only [FrameStpD, StackRem]; sep_perm) ?_
              refine Entails.trans (Entails.trans hFramed (Entails.of_eq (sepConj_emp _).symm)) ?_
              refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_)) wpAtEff_bind
              refine Entails.trans (sepConj_elim_right _ _) ?_
              rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hPc' => ?_; subst hPc'
              refine Entails.trans (by dsimp only [FrameStpD, StackRem]; sep_perm)
                (ih n (Nat.lt_succ_self n) (curOff + 4) st' fs' d64Spills remOps fs env tr s
                  hCompat (checkArm64AtomStpD64Spill_slotPerm hStpD hSlots) hOpsSub hLive4 hNoD64_4 hChk (hMkNoTp4 fun _ h => h) (hMkNoSvc4 fun _ h => h))
      | none =>
          simp only [hStpD] at hChk
          cases hLdpD : checkArm64AtomLdpD64Reload insn st freeSlots with
          | some ldpRes =>
              rcases ldpRes with ⟨st', fs'⟩
              simp only [hLdpD] at hChk
              cases exactPres with
              | true =>
                  have hNoD := hNoD64Cur rfl
                  cases insn with
                  | ldpSimd sz vt1 vt2 addr =>
                      cases sz with
                      | D64 =>
                          have ⟨h1, h2⟩ := checkArm64AtomLdpD64Reload_isD8To15 hLdpD
                          simp only [h1, h2, Bool.not_true, Bool.or_self] at hNoD
                          cases hNoD
                      | _ => simp [checkArm64AtomLdpD64Reload] at hLdpD
                  | _ => simp [checkArm64AtomLdpD64Reload] at hLdpD
              | false =>
                  let FrameLdpD := StackRem ∗ tpidrOpt tpidrMode tp ∗
                    wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                      remOps env (fun env' => wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env')
                  have hStep := checkArm64AtomLdpD64Reload_step (useTpidr := false) (ctx := ctx) (cc := cc)
                    (pc := base + BitVec.ofNat 64 curOff) (insn := insn)
                    (st := st) (st' := st') (freeSlots := freeSlots) (fs' := fs')
                    (onExit := onExit) (tp := tp) (rb0 := rb0) (ab := ab)
                    (fs := fs) (env := env) (tr := tr) (s := s)
                    (cont := fun pc' => ⌜pc' = base + BitVec.ofNat 64 (curOff + 4)⌝ ∗
                      ∃ₛ fsNew : FrameState Arm64Loc, ∃ₛ s' : _root_.Arm64.State,
                        ⌜FsCompat rb0 ab fsNew⌝ ∗
                        l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fsNew.withSpOffset st'.spOffset)
                          st'.locMap st'.savedMap st'.retState env tr s' ∗
                        freeSlotsRes rb0.sp fs')
                    hSp0Al hCompat hCodeAt hLdpD
                    (fun fsNew s' hCompat' => by
                      rw [hNextPc]
                      refine Entails.trans ?_ (wpAtEff_of_reachesEff (reachesEffG_refl (A := arm64EffHoareArch)))
                      refine Entails.trans ?_ (sepExists_intro _ fsNew)
                      refine Entails.trans ?_ (sepExists_intro _ s')
                      exact pure_sepConj_intro_left hCompat' Entails.rfl)
                  have hFramed := Entails.trans (sepConj_mono_left FrameLdpD hStep) (wpAtEff_frame FrameLdpD)
                  refine Entails.trans (Q := (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                        st.locMap st.savedMap st.retState env tr s ∗ freeSlotsRes rb0.sp freeSlots) ∗ FrameLdpD)
                    (by rw [hD64Nil]; simp only [d64SpillsRes]; dsimp only [FrameLdpD, StackRem]; sep_perm) ?_
                  refine Entails.trans (Entails.trans hFramed (Entails.of_eq (sepConj_emp _).symm)) ?_
                  refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_)) wpAtEff_bind
                  refine Entails.trans (sepConj_elim_right _ _) ?_
                  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hPc' => ?_; subst hPc'
                  rw [sepExists_sepConj_left]; apply sepExists_elim; intro fsNew
                  rw [sepExists_sepConj_left]; apply sepExists_elim; intro s'
                  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hCompat' => ?_
                  have hAbEq : fsNew.ab = fs.ab := hCompat'.2.2.1.trans hCompat.2.2.1.symm
                  refine Entails.trans ?_
                    (ih n (Nat.lt_succ_self n) (curOff + 4) st' fs' d64Spills remOps fsNew env tr s'
                      hCompat' (checkArm64AtomLdpD64Reload_slotPerm hLdpD hSlots) hOpsSub hLive4 hNoD64_4 hChk (hMkNoTp4 fun _ h => h) (hMkNoSvc4 fun _ h => h))
                  rw [hD64Nil, hAbEq]; simp only [d64SpillsRes]; dsimp only [FrameLdpD, StackRem]; sep_perm
          | none =>
              simp only [hLdpD] at hChk
              cases hProD : checkArm64AtomD64Prologue insn st freeSlots d64Spills with
              | some r =>
                  rcases r with ⟨st', fs', d64'⟩
                  simp only [hProD] at hChk
                  exact hRunD64Pro st' fs' d64' hProD hChk
              | none =>
                  simp only [hProD] at hChk
                  cases hEpiD : checkArm64AtomD64Epilogue cc insn st freeSlots d64Spills with
                  | some r =>
                      rcases r with ⟨st', fs', d64'⟩
                      simp only [hEpiD] at hChk
                      exact hRunD64Epi st' fs' d64' hEpiD hChk
                  | none =>
                      simp only [hEpiD] at hChk
                      exact hRunGoMultiOrNoReloc hChk

end -- public section

end ProofLib.Arm64.V4
