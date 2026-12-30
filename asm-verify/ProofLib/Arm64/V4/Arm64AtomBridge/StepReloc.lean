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
import ProofLib.Arm64.V4.Arm64AtomBridge.StepBase

/-!
# `Arm64AtomBridge.StepReloc`

Internal step soundness lemmas for `Svc`, `SingleAdrp`, `SingleAddLo12`, `AdrpGot`, `GotLdr`, `LdstLo12`, `MrsTpidr`, `Tlsdesc`, `GotPair`, and `SelfAdr`.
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

public section

public theorem checkArm64AtomSvc_step
    {cc : CallConv Arm64Loc} {pc : BitVec 64} {insn : Instr}
    {st st' : Arm64StepState} {remOps opsRest : List Op}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {fs : FrameState Arm64Loc} {env : List Val}
    {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {F : SepProp} {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hChk : checkArm64AtomSvc cc insn st remOps = some (st', opsRest))
    (hCont : ∀ (s' : _root_.Arm64.State) (env' : List Val) (tr' : List (AsmCore.Effect RegWidth)),
      (L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        F ∗
        wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out)
          opsRest env' k) ⊢
      WpAtEff (fun out _ => onExit out) (pc + 4#64) cont) :
    (arm64DecodedAt pc insn ∗
      L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      F ∗
      wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out)
        remOps env k) ⊢
    WpAtEff (fun out _ => onExit out) pc cont := by
  have hStepCore : ∀ (nrVar : VarId) (sysArgs : List VarId) (lmBind : LocMap Arm64Loc) (nBound : Nat)
      (pv : List Val),
      checkArm64SvcNoExitInsn cc (.system false 0#16)
        { st with locMap := lmBind }
        { st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift lmBind 1) Arm64Loc.x0 0 }
        [.syscall nrVar sysArgs] = true →
      { st with
        locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap (nBound + 1)) Arm64Loc.x0 0 } = st' →
      pv.length = nBound →
      (@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s →
        @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc lmBind (pv ++ env) s) →
      (wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out) remOps env k ⊢
        wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out)
          (.syscall nrVar sysArgs :: opsRest) (pv ++ env) k) →
      (arm64DecodedAt pc (.system false 0#16) ∗
        L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st.spOffset)
          st.locMap st.savedMap st.retState env tr s ∗
        F ∗
        wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out)
          remOps env k) ⊢
      WpAtEff (fun out _ => onExit out) pc cont := by
    intro nrVar sysArgs lmBind nBound pv hSvcChk hSt'Eq hPvLen hToBind hWpBind
    simp only [checkArm64SvcNoExitInsn, Bool.and_eq_true] at hSvcChk
    rcases hSvcChk with ⟨⟨⟨⟨⟨⟨hRegsChk, hDisjSav⟩, hDisjRet⟩, _⟩, _⟩, _⟩, _⟩
    have hNotSaved : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap Arm64Loc.x0 = false := by
      simpa [PreservedMap.disjointInReg] using hDisjSav
    simp only [L1StepRel, arm64L0Machine_eq_opt, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn,
      v4_tlsBase, arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure, arm64StateOwnOpt_true]
    refine Entails.trans
      (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
          s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = cfg.tlsBase⌝ ∗
        (arm64DecodedAt pc (.system false 0#16) ∗
         arm64StateOwn s ∗
         PreservedMap.interp (arm64L0MachineOpt true) (fs.withSpOffset st.spOffset) st.savedMap s ∗
         retAddrRes (arm64L0MachineOpt true) cc (fs.withSpOffset st.spOffset) st.retState s ∗
         F ∗
         wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out)
           remOps env k))
      (by sep_perm)
      (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ => ?_)
    have hMatchBind := hToBind hMatch
    have hSysMatch : arm64SyscallRegsMatch
        (envGet (pv ++ env) nrVar).as64
        (envGetList (pv ++ env) sysArgs)
        (MachineRegs.ofState s) :=
      checkArm64SvcRegs_match hMatchBind hRegsChk
    have hStepSvc := arm64_step_svc_any_wp .erased (cfg := cfg)
      (onExit := fun out _ => onExit out) (pc := pc)
      (nr := (envGet (pv ++ env) nrVar).as64)
      (args := envGetList (pv ++ env) sysArgs)
      (s := s) (tr := tr)
      (k := fun r => wpOps arm64V4Arch .erased envCtx cfg fs.ab
        (fun out _ => onExit out) opsRest (r :: (pv ++ env)) k)
      hTlsEq hSysMatch
    let FrameR :=
      PreservedMap.interp (arm64L0MachineOpt true) (fs.withSpOffset st.spOffset) st.savedMap s ∗
      retAddrRes (arm64L0MachineOpt true) cc (fs.withSpOffset st.spOffset) st.retState s ∗ F
    have hWpStep : (arm64DecodedAt pc (.system false 0#16) ∗
        arm64StateOwn s ∗
        PreservedMap.interp (arm64L0MachineOpt true) (fs.withSpOffset st.spOffset) st.savedMap s ∗
        retAddrRes (arm64L0MachineOpt true) cc (fs.withSpOffset st.spOffset) st.retState s ∗
        F ∗
        wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out)
          remOps env k) ⊢
        arm64L0Machine.wpAtEffAt (fun out _ => onExit out) pc (pc + 4#64)
          ((∃ₛ r : BitVec 64, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
            arm64StateOwn (arm64ApplyRegs { MachineRegs.ofState s with x0 := r } s) ∗
            arm64L0Machine.leakRes .erased tr' ∗
            wpOps arm64V4Arch .erased envCtx cfg fs.ab
              (fun out _ => onExit out) opsRest (.int .w64 r :: (pv ++ env)) k) ∗
           FrameR) := by
      refine Entails.trans
        (Q := (arm64DecodedAt pc (.system false 0#16) ∗ arm64StateOwn s ∗
            arm64L0Machine.leakRes .erased tr ∗
            wpOps arm64V4Arch .erased envCtx cfg fs.ab
              (fun out _ => onExit out) remOps env k) ∗ FrameR)
        (by dsimp only [FrameR]; simp only [arm64L0Machine_leakRes_erased]; sep_perm) ?_
      refine Entails.trans (sepConj_mono_left FrameR
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hWpBind)))) ?_
      simp only [wpOps, wpOp, arm64V4Arch_emitLeak_erased, v4_sepConj, emp_sepConj]
      exact L0Machine.wpAtEffAt_frame arm64L0Machine FrameR hStepSvc
    refine L0Machine.wpAtEffAt_bind arm64L0Machine (pc1 := pc + 4#64)
      (mid := (∃ₛ r : BitVec 64, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        arm64StateOwn (arm64ApplyRegs { MachineRegs.ofState s with x0 := r } s) ∗
        arm64L0Machine.leakRes .erased tr' ∗
        wpOps arm64V4Arch .erased envCtx cfg fs.ab
          (fun out _ => onExit out) opsRest (.int .w64 r :: (pv ++ env)) k) ∗
        FrameR) hWpStep ?_
    simp only [sepExists_sepConj_left]
    apply sepExists_elim; intro r
    apply sepExists_elim; intro tr'
    have hRbEq : { MachineRegs.ofState s with x0 := r } =
        (MachineRegs.ofState s).writeReg64 (.gpr 0#5) r := rfl
    rw [hRbEq]
    have hEnvSh : ∀ idx, envGet (.int .w64 r :: (pv ++ env)) (idx + (nBound + 1)) = envGet env idx := by
      intro idx
      simp only [envGet, List.getD]
      have hGe : pv.length ≤ idx + nBound := by omega
      rw [show idx + (nBound + 1) = (idx + nBound) + 1 from (Nat.add_assoc idx nBound 1).symm,
        List.getElem?_cons_succ, List.getElem?_append_right hGe,
        hPvLen, Nat.add_sub_cancel]
    have hUpd := arm64_writeGpr_l1StepRel (useTpidr := true) (cc := cc) (fs := fs) (st := st)
      (tp := cfg.tlsBase) (env := env) (envRest := pv ++ env) (tr' := tr')
      (s := s) (rd := .gpr 0#5) (loc := Arm64Loc.x0) (v := r) (shiftN := nBound + 1)
      rfl hNotSaved hDisjRet hMatch hSpEq hTlsEq hEnvSh
    let s' := arm64ApplyRegs ((MachineRegs.ofState s).writeReg64 (.gpr 0#5) r) s
    refine Entails.trans ?_ (by rw [arm64L0Machine_wpAtEff_eq]; exact hCont s' (.int .w64 r :: (pv ++ env)) tr')
    rw [← hSt'Eq]
    have hState' : arm64StateOwn s' = (regsOwn ((MachineRegs.ofState s).writeReg64 (.gpr 0#5) r) ∗ tpidrOwn .discarded s.tpidrEl0) := by
      simp [arm64StateOwn, s', arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
    have hL1CfgEq : L1StepRel (arm64L0MachineOpt true) .erased { tlsBase := cfg.tlsBase } cc
        (fs.withSpOffset st.spOffset)
        (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap (nBound + 1)) Arm64Loc.x0 0)
        st.savedMap st.retState (.int .w64 r :: (pv ++ env)) tr' s' =
        L1StepRel arm64L0Machine .erased cfg cc
          (fs.withSpOffset st.spOffset)
          (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap (nBound + 1)) Arm64Loc.x0 0)
          st.savedMap st.retState (.int .w64 r :: (pv ++ env)) tr' s' := by
      simp only [L1StepRel, arm64L0Machine_eq_opt, v4_tlsBase]
      rfl
    refine Entails.trans
      (Q := (regsOwn ((MachineRegs.ofState s).writeReg64 (.gpr 0#5) r) ∗
          arm64TpidrOwnOpt true s.tpidrEl0 ∗
          PreservedMap.interp (arm64L0MachineOpt true) (fs.withSpOffset st.spOffset) st.savedMap s ∗
          retAddrRes (arm64L0MachineOpt true) cc (fs.withSpOffset st.spOffset) st.retState s) ∗
        F ∗
        wpOps arm64V4Arch .erased envCtx cfg fs.ab
          (fun out _ => onExit out) opsRest (.int .w64 r :: (pv ++ env)) k)
      (by dsimp only [FrameR, s'] at *; rw [hState']; simp only [arm64L0Machine_leakRes_erased, arm64TpidrOwnOpt, ↓reduceIte]; sep_perm) ?_
    exact sepConj_mono_left _ (Entails.trans hUpd (Entails.of_eq hL1CfgEq))
  cases insn with
  | system isHvc imm =>
      cases isHvc with
      | true => simp [checkArm64AtomSvc] at hChk
      | false =>
          by_cases hImm : imm = 0#16
          · subst hImm
            simp only [checkArm64AtomSvc] at hChk
            have hDirect : ∀ nrVar sysArgs opsRest0,
                remOps = .syscall nrVar sysArgs :: opsRest0 →
                (if checkArm64SvcNoExitInsn cc (.system false 0#16) st
                    { st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) Arm64Loc.x0 0 }
                    [.syscall nrVar sysArgs] then
                  some ({ st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) Arm64Loc.x0 0 }, opsRest0)
                else none) = some (st', opsRest) →
                (arm64DecodedAt pc (.system false 0#16) ∗
                  L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st.spOffset)
                    st.locMap st.savedMap st.retState env tr s ∗
                  F ∗
                  wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out)
                    remOps env k) ⊢
                WpAtEff (fun out _ => onExit out) pc cont := by
              intro nrVar sysArgs opsRest0 hRemEq hIf
              split at hIf
              · rename_i hSvcChk
                simp only [Option.some.injEq, Prod.mk.injEq] at hIf
                rcases hIf with ⟨hSt'Eq, hOpsEq⟩
                subst opsRest0
                exact hStepCore nrVar sysArgs st.locMap 0 [] hSvcChk hSt'Eq rfl
                  (fun hM => hM) (by rw [hRemEq]; exact Entails.rfl)
              · cases hIf
            have hFallback :
                (match bindMissingSvcArgs arm64SyscallArgLocs st.locMap 0 remOps with
                 | none => none
                 | some (lmBind, nBound, opsAfterBind) =>
                     match opsAfterBind with
                     | .syscall nrVar sysArgs :: opsRest0 =>
                         let stBind := { st with locMap := lmBind }
                         let stBindNext :=
                           { st with
                             locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift lmBind 1) Arm64Loc.x0 0 }
                         if checkArm64SvcNoExitInsn cc (.system false 0#16) stBind stBindNext [.syscall nrVar sysArgs] then
                           some ({ st with
                             locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap (nBound + 1)) Arm64Loc.x0 0 },
                             opsRest0)
                         else none
                     | _ => none) = some (st', opsRest) →
                (arm64DecodedAt pc (.system false 0#16) ∗
                  L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st.spOffset)
                    st.locMap st.savedMap st.retState env tr s ∗
                  F ∗
                  wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out)
                    remOps env k) ⊢
                WpAtEff (fun out _ => onExit out) pc cont := by
              intro hF
              cases hBind : bindMissingSvcArgs arm64SyscallArgLocs st.locMap 0 remOps with
              | none => simp only [hBind] at hF; cases hF
              | some bindRes =>
                  rcases bindRes with ⟨lmBind, nBound, opsAfterBind⟩
                  simp only [hBind] at hF
                  cases opsAfterBind with
                  | nil => cases hF
                  | cons op0 opsRest0 =>
                      cases op0 with
                      | syscall nrVar sysArgs =>
                          cases hSvcChk : checkArm64SvcNoExitInsn cc (.system false 0#16)
                              { st with locMap := lmBind }
                              { st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift lmBind 1) Arm64Loc.x0 0 }
                              [.syscall nrVar sysArgs] with
                          | false => simp only [hSvcChk, Bool.false_eq_true, ↓reduceIte] at hF; cases hF
                          | true =>
                              simp only [hSvcChk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hF
                              rcases hF with ⟨hSt'Eq, hOpsEq⟩
                              subst opsRest0
                              have hArgTys : ∀ l ∈ arm64SyscallArgLocs, l.ty = .int .w64 := by
                                intro l hl
                                simp only [arm64SyscallArgLocs, List.mem_cons, List.not_mem_nil, or_false] at hl
                                rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
                              -- Extract `EnvMatches` from `L1StepRel` before invoking `bindMissingSvcArgs_sound`
                              simp only [L1StepRel, arm64L0Machine_eq_opt, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn,
                                v4_tlsBase, arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure, arm64StateOwnOpt_true]
                              refine Entails.trans
                                (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                                    s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = cfg.tlsBase⌝ ∗
                                  (arm64DecodedAt pc (.system false 0#16) ∗
                                   arm64StateOwn s ∗
                                   PreservedMap.interp (arm64L0MachineOpt true) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                   retAddrRes (arm64L0MachineOpt true) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                                   F ∗
                                   wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out)
                                     remOps env k))
                                (by sep_perm)
                                (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ => ?_)
                              rcases bindMissingSvcArgs_sound (svcNoTpidr := false) arm64SyscallArgLocs hArgTys st.locMap lmBind
                                  0 nBound remOps (.syscall nrVar sysArgs :: opsRest) env hBind hMatch
                                with ⟨pv, hPvLen, _, hMatchBind, hWpBind⟩
                              refine Entails.trans ?_
                                (hStepCore nrVar sysArgs lmBind nBound pv hSvcChk hSt'Eq (by omega)
                                  (fun _ => hMatchBind) hWpBind)
                              simp only [L1StepRel, arm64L0Machine_eq_opt, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn,
                                v4_tlsBase, arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure, arm64StateOwnOpt_true]
                              refine Entails.trans
                                (Q := (arm64StateOwn s ∗ emp ∗
                                    PreservedMap.interp (arm64L0MachineOpt true) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                    retAddrRes (arm64L0MachineOpt true) cc (fs.withSpOffset st.spOffset) st.retState s) ∗
                                  (arm64DecodedAt pc (.system false 0#16) ∗ F ∗
                                   wpOps arm64V4Arch .erased envCtx cfg fs.ab (fun out _ => onExit out)
                                     remOps env k))
                                (by sep_perm) ?_
                              refine Entails.trans (sepConj_mono_left _
                                (pure_sepConj_intro_left (And.intro hMatch (And.intro hSpEq hTlsEq)) Entails.rfl)) (by sep_perm)
                      | _ => cases hF
            cases remOps with
            | nil => exact hFallback hChk
            | cons opHead opsTail =>
                cases opHead with
                | syscall nrVar sysArgs =>
                    exact hDirect nrVar sysArgs opsTail rfl hChk
                | _ =>
                    exact hFallback hChk
          · simp [checkArm64AtomSvc, hImm] at hChk
  | _ => simp [checkArm64AtomSvc] at hChk

public theorem checkArm64AtomSvc_noTpidr_step
    {cc : CallConv Arm64Loc} {pc : BitVec 64} {insn : Instr}
    {st st' : Arm64StepState} {remOps opsRest : List Op}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {fs : FrameState Arm64Loc} {env : List Val}
    {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {F : SepProp} {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hChk : checkArm64AtomSvc cc insn st remOps = some (st', opsRest))
    (hCont : ∀ (s' : _root_.Arm64.State) (env' : List Val) (tr' : List (AsmCore.Effect RegWidth)),
      (L1StepRel (arm64L0MachineOpt false) .erased cfg cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        F ∗
        wpOps arm64V4ArchNoTpidr .erased envCtx cfg fs.ab (fun out _ => onExit out)
          opsRest env' k) ⊢
      WpAtEff (fun out _ => onExit out) (pc + 4#64) cont) :
    (arm64DecodedAt pc insn ∗
      L1StepRel (arm64L0MachineOpt false) .erased cfg cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      F ∗
      wpOps arm64V4ArchNoTpidr .erased envCtx cfg fs.ab (fun out _ => onExit out)
        remOps env k) ⊢
    WpAtEff (fun out _ => onExit out) pc cont := by
  have hStepCore : ∀ (nrVar : VarId) (sysArgs : List VarId) (lmBind : LocMap Arm64Loc) (nBound : Nat)
      (pv : List Val),
      checkArm64SvcNoExitInsn cc (.system false 0#16)
        { st with locMap := lmBind }
        { st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift lmBind 1) Arm64Loc.x0 0 }
        [.syscall nrVar sysArgs] = true →
      { st with
        locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap (nBound + 1)) Arm64Loc.x0 0 } = st' →
      pv.length = nBound →
      (@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s →
        @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc lmBind (pv ++ env) s) →
      (wpOps arm64V4ArchNoTpidr .erased envCtx cfg fs.ab (fun out _ => onExit out) remOps env k ⊢
        wpOps arm64V4ArchNoTpidr .erased envCtx cfg fs.ab (fun out _ => onExit out)
          (.syscall nrVar sysArgs :: opsRest) (pv ++ env) k) →
      (arm64DecodedAt pc (.system false 0#16) ∗
        L1StepRel (arm64L0MachineOpt false) .erased cfg cc (fs.withSpOffset st.spOffset)
          st.locMap st.savedMap st.retState env tr s ∗
        F ∗
        wpOps arm64V4ArchNoTpidr .erased envCtx cfg fs.ab (fun out _ => onExit out)
          remOps env k) ⊢
      WpAtEff (fun out _ => onExit out) pc cont := by
    intro nrVar sysArgs lmBind nBound pv hSvcChk hSt'Eq hPvLen hToBind hWpBind
    simp only [checkArm64SvcNoExitInsn, Bool.and_eq_true] at hSvcChk
    rcases hSvcChk with ⟨⟨⟨⟨⟨⟨hRegsChk, hDisjSav⟩, hDisjRet⟩, _⟩, _⟩, _⟩, _⟩
    have hNotSaved : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap Arm64Loc.x0 = false := by
      simpa [PreservedMap.disjointInReg] using hDisjSav
    simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn,
      v4_tlsBase, arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure]
    refine Entails.trans
      (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
          s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = cfg.tlsBase⌝ ∗
        (arm64DecodedAt pc (.system false 0#16) ∗
         arm64StateOwnOpt false s ∗
         PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s ∗
         retAddrRes (arm64L0MachineOpt false) cc (fs.withSpOffset st.spOffset) st.retState s ∗
         F ∗
         wpOps arm64V4ArchNoTpidr .erased envCtx cfg fs.ab (fun out _ => onExit out)
           remOps env k))
      (by sep_perm)
      (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ => ?_)
    have hMatchBind := hToBind hMatch
    have hSysMatch : arm64SyscallRegsMatch
        (envGet (pv ++ env) nrVar).as64
        (envGetList (pv ++ env) sysArgs)
        (MachineRegs.ofState s) :=
      checkArm64SvcRegs_match hMatchBind hRegsChk
    have hStepSvc := arm64_step_svc_any_noTpidr_wp .erased (cfg := cfg)
      (onExit := fun out _ => onExit out) (pc := pc)
      (nr := (envGet (pv ++ env) nrVar).as64)
      (args := envGetList (pv ++ env) sysArgs)
      (s := s) (tr := tr)
      (k := fun r => wpOps arm64V4ArchNoTpidr .erased envCtx cfg fs.ab
        (fun out _ => onExit out) opsRest (r :: (pv ++ env)) k)
      hSysMatch
    let FrameR :=
      PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s ∗
      retAddrRes (arm64L0MachineOpt false) cc (fs.withSpOffset st.spOffset) st.retState s ∗ F
    have hWpStep : (arm64DecodedAt pc (.system false 0#16) ∗
        arm64StateOwnOpt false s ∗
        PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s ∗
        retAddrRes (arm64L0MachineOpt false) cc (fs.withSpOffset st.spOffset) st.retState s ∗
        F ∗
        wpOps arm64V4ArchNoTpidr .erased envCtx cfg fs.ab (fun out _ => onExit out)
          remOps env k) ⊢
        (arm64L0MachineOpt false).wpAtEffAt (fun out _ => onExit out) pc (pc + 4#64)
          ((∃ₛ r : BitVec 64, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
            arm64StateOwnOpt false (arm64ApplyRegs { MachineRegs.ofState s with x0 := r } s) ∗
            (arm64L0MachineOpt false).leakRes .erased tr' ∗
            wpOps arm64V4ArchNoTpidr .erased envCtx cfg fs.ab
              (fun out _ => onExit out) opsRest (.int .w64 r :: (pv ++ env)) k) ∗
           FrameR) := by
      refine Entails.trans
        (Q := (arm64DecodedAt pc (.system false 0#16) ∗ arm64StateOwnOpt false s ∗
            (arm64L0MachineOpt false).leakRes .erased tr ∗
            wpOps arm64V4ArchNoTpidr .erased envCtx cfg fs.ab
              (fun out _ => onExit out) remOps env k) ∗ FrameR)
        (by dsimp only [FrameR]; simp only [arm64L0MachineOpt_leakRes_erased]; sep_perm) ?_
      refine Entails.trans (sepConj_mono_left FrameR
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hWpBind)))) ?_
      simp only [wpOps, wpOp, arm64V4ArchNoTpidr_emitLeak_erased, arm64V4ArchNoTpidr_logic_sepConj, emp_sepConj]
      exact L0Machine.wpAtEffAt_frame (arm64L0MachineOpt false) FrameR hStepSvc
    refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt false) (pc1 := pc + 4#64)
      (mid := (∃ₛ r : BitVec 64, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        arm64StateOwnOpt false (arm64ApplyRegs { MachineRegs.ofState s with x0 := r } s) ∗
        (arm64L0MachineOpt false).leakRes .erased tr' ∗
        wpOps arm64V4ArchNoTpidr .erased envCtx cfg fs.ab
          (fun out _ => onExit out) opsRest (.int .w64 r :: (pv ++ env)) k) ∗
        FrameR) hWpStep ?_
    simp only [sepExists_sepConj_left]
    apply sepExists_elim; intro r
    apply sepExists_elim; intro tr'
    have hRbEq : { MachineRegs.ofState s with x0 := r } =
        (MachineRegs.ofState s).writeReg64 (.gpr 0#5) r := rfl
    rw [hRbEq]
    have hEnvSh : ∀ idx, envGet (.int .w64 r :: (pv ++ env)) (idx + (nBound + 1)) = envGet env idx := by
      intro idx
      simp only [envGet, List.getD]
      have hGe : pv.length ≤ idx + nBound := by omega
      rw [show idx + (nBound + 1) = (idx + nBound) + 1 from (Nat.add_assoc idx nBound 1).symm,
        List.getElem?_cons_succ, List.getElem?_append_right hGe,
        hPvLen, Nat.add_sub_cancel]
    have hUpd := arm64_writeGpr_l1StepRel (useTpidr := false) (cc := cc) (fs := fs) (st := st)
      (tp := cfg.tlsBase) (env := env) (envRest := pv ++ env) (tr' := tr')
      (s := s) (rd := .gpr 0#5) (loc := Arm64Loc.x0) (v := r) (shiftN := nBound + 1)
      rfl hNotSaved hDisjRet hMatch hSpEq hTlsEq hEnvSh
    let s' := arm64ApplyRegs ((MachineRegs.ofState s).writeReg64 (.gpr 0#5) r) s
    refine Entails.trans ?_ (by rw [arm64L0MachineOpt_wpAtEff_eq]; exact hCont s' (.int .w64 r :: (pv ++ env)) tr')
    rw [← hSt'Eq]
    have hState' : arm64StateOwnOpt false s' = (regsOwn ((MachineRegs.ofState s).writeReg64 (.gpr 0#5) r) ∗ arm64TpidrOwnOpt false s.tpidrEl0) := by
      simp [arm64StateOwnOpt, s', arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
    have hL1CfgEq : L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := cfg.tlsBase } cc
        (fs.withSpOffset st.spOffset)
        (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap (nBound + 1)) Arm64Loc.x0 0)
        st.savedMap st.retState (.int .w64 r :: (pv ++ env)) tr' s' =
        L1StepRel (arm64L0MachineOpt false) .erased cfg cc
          (fs.withSpOffset st.spOffset)
          (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap (nBound + 1)) Arm64Loc.x0 0)
          st.savedMap st.retState (.int .w64 r :: (pv ++ env)) tr' s' := by
      simp only [L1StepRel, v4_tlsBase]
    refine Entails.trans
      (Q := (regsOwn ((MachineRegs.ofState s).writeReg64 (.gpr 0#5) r) ∗
          arm64TpidrOwnOpt false s.tpidrEl0 ∗
          PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s ∗
          retAddrRes (arm64L0MachineOpt false) cc (fs.withSpOffset st.spOffset) st.retState s) ∗
        F ∗
        wpOps arm64V4ArchNoTpidr .erased envCtx cfg fs.ab
          (fun out _ => onExit out) opsRest (.int .w64 r :: (pv ++ env)) k)
      (by dsimp only [FrameR, s'] at *; rw [hState']; simp only [arm64L0MachineOpt_leakRes_erased]; sep_perm) ?_
    exact sepConj_mono_left _ (Entails.trans hUpd (Entails.of_eq hL1CfgEq))
  cases insn with
  | system isHvc imm =>
      cases isHvc with
      | true => simp [checkArm64AtomSvc] at hChk
      | false =>
          by_cases hImm : imm = 0#16
          · subst hImm
            simp only [checkArm64AtomSvc] at hChk
            have hDirect : ∀ nrVar sysArgs opsRest0,
                remOps = .syscall nrVar sysArgs :: opsRest0 →
                (if checkArm64SvcNoExitInsn cc (.system false 0#16) st
                    { st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) Arm64Loc.x0 0 }
                    [.syscall nrVar sysArgs] then
                  some ({ st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) Arm64Loc.x0 0 }, opsRest0)
                else none) = some (st', opsRest) →
                (arm64DecodedAt pc (.system false 0#16) ∗
                  L1StepRel (arm64L0MachineOpt false) .erased cfg cc (fs.withSpOffset st.spOffset)
                    st.locMap st.savedMap st.retState env tr s ∗
                  F ∗
                  wpOps arm64V4ArchNoTpidr .erased envCtx cfg fs.ab (fun out _ => onExit out)
                    remOps env k) ⊢
                WpAtEff (fun out _ => onExit out) pc cont := by
              intro nrVar sysArgs opsRest0 hRemEq hIf
              split at hIf
              · rename_i hSvcChk
                simp only [Option.some.injEq, Prod.mk.injEq] at hIf
                rcases hIf with ⟨hSt'Eq, hOpsEq⟩
                subst opsRest0
                exact hStepCore nrVar sysArgs st.locMap 0 [] hSvcChk hSt'Eq rfl
                  (fun hM => hM) (by rw [hRemEq]; exact Entails.rfl)
              · cases hIf
            have hFallback :
                (match bindMissingSvcArgs arm64SyscallArgLocs st.locMap 0 remOps with
                 | none => none
                 | some (lmBind, nBound, opsAfterBind) =>
                     match opsAfterBind with
                     | .syscall nrVar sysArgs :: opsRest0 =>
                         let stBind := { st with locMap := lmBind }
                         let stBindNext :=
                           { st with
                             locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift lmBind 1) Arm64Loc.x0 0 }
                         if checkArm64SvcNoExitInsn cc (.system false 0#16) stBind stBindNext [.syscall nrVar sysArgs] then
                           some ({ st with
                             locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap (nBound + 1)) Arm64Loc.x0 0 },
                             opsRest0)
                         else none
                     | _ => none) = some (st', opsRest) →
                (arm64DecodedAt pc (.system false 0#16) ∗
                  L1StepRel (arm64L0MachineOpt false) .erased cfg cc (fs.withSpOffset st.spOffset)
                    st.locMap st.savedMap st.retState env tr s ∗
                  F ∗
                  wpOps arm64V4ArchNoTpidr .erased envCtx cfg fs.ab (fun out _ => onExit out)
                    remOps env k) ⊢
                WpAtEff (fun out _ => onExit out) pc cont := by
              intro hF
              cases hBind : bindMissingSvcArgs arm64SyscallArgLocs st.locMap 0 remOps with
              | none => simp only [hBind] at hF; cases hF
              | some bindRes =>
                  rcases bindRes with ⟨lmBind, nBound, opsAfterBind⟩
                  simp only [hBind] at hF
                  cases opsAfterBind with
                  | nil => cases hF
                  | cons op0 opsRest0 =>
                      cases op0 with
                      | syscall nrVar sysArgs =>
                          cases hSvcChk : checkArm64SvcNoExitInsn cc (.system false 0#16)
                              { st with locMap := lmBind }
                              { st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift lmBind 1) Arm64Loc.x0 0 }
                              [.syscall nrVar sysArgs] with
                          | false => simp only [hSvcChk, Bool.false_eq_true, ↓reduceIte] at hF; cases hF
                          | true =>
                              simp only [hSvcChk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hF
                              rcases hF with ⟨hSt'Eq, hOpsEq⟩
                              subst opsRest0
                              have hArgTys : ∀ l ∈ arm64SyscallArgLocs, l.ty = .int .w64 := by
                                intro l hl
                                simp only [arm64SyscallArgLocs, List.mem_cons, List.not_mem_nil, or_false] at hl
                                rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
                              simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn,
                                v4_tlsBase, arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure]
                              refine Entails.trans
                                (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                                    s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = cfg.tlsBase⌝ ∗
                                  (arm64DecodedAt pc (.system false 0#16) ∗
                                   arm64StateOwnOpt false s ∗
                                   PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                   retAddrRes (arm64L0MachineOpt false) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                                   F ∗
                                   wpOps arm64V4ArchNoTpidr .erased envCtx cfg fs.ab (fun out _ => onExit out)
                                     remOps env k))
                                (by sep_perm)
                                (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ => ?_)
                              rcases bindMissingSvcArgs_sound (svcNoTpidr := true) arm64SyscallArgLocs hArgTys st.locMap lmBind
                                  0 nBound remOps (.syscall nrVar sysArgs :: opsRest) env hBind hMatch
                                with ⟨pv, hPvLen, _, hMatchBind, hWpBind⟩
                              refine Entails.trans ?_
                                (hStepCore nrVar sysArgs lmBind nBound pv hSvcChk hSt'Eq (by omega)
                                  (fun _ => hMatchBind) hWpBind)
                              simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn,
                                v4_tlsBase, arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure]
                              refine Entails.trans
                                (Q := (arm64StateOwnOpt false s ∗ emp ∗
                                    PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                    retAddrRes (arm64L0MachineOpt false) cc (fs.withSpOffset st.spOffset) st.retState s) ∗
                                  (arm64DecodedAt pc (.system false 0#16) ∗ F ∗
                                   wpOps arm64V4ArchNoTpidr .erased envCtx cfg fs.ab (fun out _ => onExit out)
                                     remOps env k))
                                (by sep_perm) ?_
                              refine Entails.trans (sepConj_mono_left _
                                (pure_sepConj_intro_left (And.intro hMatch (And.intro hSpEq hTlsEq)) Entails.rfl)) (by sep_perm)
                      | _ => cases hF
            cases remOps with
            | nil => exact hFallback hChk
            | cons opHead opsTail =>
                cases opHead with
                | syscall nrVar sysArgs =>
                    exact hDirect nrVar sysArgs opsTail rfl hChk
                | _ =>
                    exact hFallback hChk
          · simp [checkArm64AtomSvc, hImm] at hChk
  | _ => simp [checkArm64AtomSvc] at hChk

end -- public section

private theorem val_asInt_w64_int (v : BitVec 64) : (Val.int .w64 v).asInt .w64 = v := rfl

private theorem val_as64_int (v : BitVec 64) : (Val.int .w64 v).as64 = v := rfl

public section

theorem checkArm64AtomSingleAdrp_step
    {useTpidr : Bool}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {hints : Arm64AtomHints}
    {off : Nat} {st st' : Arm64StepState} {remOps opsRest : List Op}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64}
    {fs : FrameState Arm64Loc} {env : List Val}
    {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {F : SepProp} {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hChk : checkArm64AtomSingleAdrp atom cc hints off st remOps = some (st', opsRest))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target))
    (hCont : ∀ (s' : _root_.Arm64.State) (env' : List Val),
      (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr s' ∗
        F ∗
        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
          opsRest env' k) ⊢
      WpAtEff (fun out _ => onExit out) ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64) cont) :
    (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      F ∗
      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
        remOps env k) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) cont := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  simp only [checkArm64AtomSingleAdrp] at hChk
  cases hRel : relocSiteAt atom.relocs off with
  | none => simp only [hRel] at hChk; cases hChk
  | some r =>
      simp only [hRel] at hChk
      split at hChk
      · rename_i hHdr
        simp only [Bool.and_eq_true, beq_iff_eq] at hHdr
        rcases hHdr with ⟨hStand, hw0⟩
        cases hM : matchSingleAdrpOps? remOps with
        | none => simp only [hM] at hChk; cases hChk
        | some mRes =>
            rcases mRes with ⟨sym, symAddend, rest3⟩
            simp only [hM] at hChk
            have hRemEq := matchSingleAdrpOps?_eq_some.mp hM
            subst hRemEq
            cases hMatched :
                                              (if (r.kind == .adrpHi21) then
                                                matchAtomDataOrSymRef hints sym symAddend r.target r.addend
                                              else if (r.kind == .adrGotPage) then
                                                hints.gotPairs.any fun g =>
                                                  (g.sym == sym) && (g.symAddend == symAddend) &&
                                                  (g.target == r.target) && (g.addend == r.addend)
                                              else false) with
                                            | false => simp only [hMatched, Bool.false_eq_true, ↓reduceIte] at hChk; cases hChk
                                            | true =>
                                              simp only [hMatched, ↓reduceIte] at hChk
                                              let rd := Reg.fromZRBits ((word32OfBytesLE atom.bytes off).extractLsb' 0 5)
                                              cases hGpr : arm64GprLoc? rd with
                                              | none => simp only [rd, hGpr] at hChk; cases hChk
                                              | some loc =>
                                                  simp only [rd, hGpr] at hChk
                                                  cases hClob : canClobberLoc cc st loc with
                                                  | false => simp only [hClob] at hChk; cases hChk
                                                  | true =>
                                                      simp only [hClob, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hChk
                                                      rcases hChk with ⟨hSt'Eq, rfl⟩
                                                      let targetAddr : BitVec 64 :=
                                                        if r.kind == .adrpHi21 then pl.resolveTarget r.target r.addend
                                                        else pl.gotSlot r.target
                                                      let pageAddr := Arm64.Obj.pageOf targetAddr
                                                      let rb := MachineRegs.ofState s
                                                      let rb' := rb.writeReg64 rd pageAddr
                                                      let s' := arm64ApplyRegs rb' s
                                                      have hAddrAndReach :
                                                          envCtx.symAddr sym + BitVec.ofInt 64 symAddend = targetAddr ∧
                                                          Reaches onExit pc (ctx ∗ regsOwn rb ∗ emp)
                                                            (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn rb') := by
                                                        by_cases hk1 : (r.kind == .adrpHi21) = true
                                                        · have hKind : r.kind = .adrpHi21 := beq_iff_eq.mp hk1
                                                          simp only [hk1, ↓reduceIte] at hMatched
                                                          refine ⟨?_, ?_⟩
                                                          · simp only [targetAddr, hk1, ↓reduceIte]
                                                            exact matchAtomDataOrSymRef_sound hDataRefs hSyms hMatched
                                                          · have hPage1 : pageAddr = Arm64.Obj.pageOf (pl.resolveTarget r.target r.addend) := by
                                                              simp only [pageAddr, targetAddr, hk1, ↓reduceIte]
                                                            have hRb'1 : rb' = rb.writeReg64 rd (Arm64.Obj.pageOf (pl.resolveTarget r.target r.addend)) := by
                                                              simp only [rb', hPage1]
                                                            rw [hRb'1]
                                                            exact step_atom_single_adrp hCode hRel hKind hStand hw0 hAlignAtom
                                                              (Reaches.mono_pre
                                                                (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
                                                                (Reaches.refl onExit (pc + 4#64) _))
                                                        · simp only [hk1, Bool.false_eq_true, ↓reduceIte] at hMatched
                                                          by_cases hk2 : (r.kind == .adrGotPage) = true
                                                          · have hKind : r.kind = .adrGotPage := beq_iff_eq.mp hk2
                                                            simp only [hk2, ↓reduceIte, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hMatched
                                                            rcases hMatched with ⟨desc, hDescMem, ⟨⟨hSymEq, hSymAddEq⟩, hTgtEq⟩, _⟩
                                                            refine ⟨?_, ?_⟩
                                                            · simp only [targetAddr, hk1, Bool.false_eq_true, ↓reduceIte]
                                                              rw [← hSymEq, ← hSymAddEq, ← hTgtEq]
                                                              exact (hGotPairs desc hDescMem).1
                                                            · have hPage2 : pageAddr = Arm64.Obj.pageOf (pl.gotSlot r.target) := by
                                                                simp only [pageAddr, targetAddr, hk1, Bool.false_eq_true, ↓reduceIte]
                                                              have hRb'2 : rb' = rb.writeReg64 rd (Arm64.Obj.pageOf (pl.gotSlot r.target)) := by
                                                                simp only [rb', hPage2]
                                                              rw [hRb'2]
                                                              exact step_atom_single_adrpGot hCode hRel hKind hStand hw0 hAlignAtom
                                                                (Reaches.mono_pre
                                                                  (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
                                                                  (Reaches.refl onExit (pc + 4#64) _))
                                                          · simp only [hk2, Bool.false_eq_true, ↓reduceIte] at hMatched
                                                      have hAddrEq := hAddrAndReach.1
                                                      have hReach := hAddrAndReach.2
                                                      have hNotSaved : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap loc = false := by
                                                        simp only [canClobberLoc, Bool.and_eq_true, Bool.not_eq_true'] at hClob; exact hClob.1
                                                      have hRetDisj : @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [loc] = true := by
                                                        simp only [canClobberLoc, Bool.and_eq_true] at hClob; exact hClob.2
                                                      have hWpStep : (effErased ∗ ctx ∗ regsOwn rb) ⊢
                                                          WpAtEff (fun out _ => onExit out) pc (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn rb') := by
                                                        have h1 := wpAtEff_of_reachesEff (reaches_iff_reachesEff_erased.mp hReach)
                                                        exact Entails.trans (sepConj_mono_right _ (Entails.of_eq (by sep_perm))) h1
                                                      -- Evaluate the 3 pure ops
                                                      have hSymArch : arm64V4Arch.symAddr envCtx sym = envCtx.symAddr sym := rfl
                                                      have hPageEq' : targetAddr &&& 0xfffffffffffff000#64 = pageAddr := rfl
                                                      simp only [wpOps, wpOp, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte,
                                                        evalCorePureOp, evalBinOp, val_asInt_w64_int, envGetList, List.map,
                                                        envGet_cons_zero, envGet_cons_succ, argAt, hSymArch, hAddrEq, hPageEq',
                                                        L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn,
                                                        v4_tlsBase, arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure,
                                                        arm64StateOwnOpt]
                                                      let envRest := [Val.int .w64 0xfffffffffffff000#64, Val.int .w64 targetAddr] ++ env
                                                      refine Entails.trans (sepConj_mono_left _ l1Ctx_dup_eff_ctx_erased) ?_
                                                      refine Entails.trans
                                                        (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                                                            s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
                                                          ((effErased ∗ ctx ∗ regsOwn rb) ∗
                                                            (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                                                             arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
                                                             PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                                             retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                                                             F ∗
                                                             wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                               (fun out _ => onExit out) rest3 (Val.int .w64 pageAddr :: envRest) k)))
                                                        (by dsimp only [rb, targetAddr, pageAddr, envRest]; sep_perm)
                                                        (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ => ?_)
                                                      let FrameR :=
                                                        l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                                                        arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
                                                        PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                                        retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                                                        F ∗
                                                        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                          (fun out _ => onExit out) rest3 (Val.int .w64 pageAddr :: envRest) k
                                                      have hFramed := Entails.trans (sepConj_mono_left FrameR hWpStep) (wpAtEff_frame FrameR)
                                                      refine Entails.trans (Entails.trans hFramed (Entails.of_eq (sepConj_emp _).symm)) ?_
                                                      refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_))
                                                        wpAtEff_bind
                                                      refine Entails.trans (sepConj_elim_right _ _) ?_
                                                      rw [sepConj_assoc]
                                                      refine pure_sepConj_elim_left fun hPc' => ?_
                                                      subst hPc'
                                                      have hUpd := arm64_writeGpr_l1StepRel (useTpidr := useTpidr) (cc := cc) (fs := fs) (st := st)
                                                        (tp := tp) (env := env) (envRest := envRest) (tr' := tr)
                                                        (s := s) (rd := rd) (loc := loc) (v := pageAddr) (shiftN := 3)
                                                        hGpr hNotSaved hRetDisj hMatch hSpEq hTlsEq (fun _ => rfl)
                                                      refine Entails.trans ?_ (hCont s' (Val.int .w64 pageAddr :: envRest))
                                                      rw [← hSt'Eq]
                                                      refine Entails.trans
                                                        (Q := l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                                                          (regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
                                                            PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                                            retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s) ∗
                                                          F ∗
                                                          wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                            (fun out _ => onExit out) rest3 (Val.int .w64 pageAddr :: envRest) k)
                                                        (by dsimp only [FrameR]; sep_perm) ?_
                                                      exact sepConj_mono_right _ (sepConj_mono_left _ hUpd)
      · cases hChk

theorem checkArm64AtomSingleAddLo12_step
    {useTpidr : Bool}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {hints : Arm64AtomHints}
    {off : Nat} {st st' : Arm64StepState} {remOps opsRest : List Op}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64}
    {fs : FrameState Arm64Loc} {env : List Val}
    {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {F : SepProp} {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hChk : checkArm64AtomSingleAddLo12 atom cc hints off st remOps = some (st', opsRest))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend)
    (hCont : ∀ (s' : _root_.Arm64.State) (env' : List Val),
      (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr s' ∗
        F ∗
        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
          opsRest env' k) ⊢
      WpAtEff (fun out _ => onExit out) ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64) cont) :
    (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      F ∗
      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
        remOps env k) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) cont := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  simp only [checkArm64AtomSingleAddLo12] at hChk
  cases hRel : relocSiteAt atom.relocs off with
  | none => simp only [hRel] at hChk; cases hChk
  | some r =>
      simp only [hRel] at hChk
      split at hChk
      · rename_i hHdr
        simp only [Bool.and_eq_true, beq_iff_eq] at hHdr
        rcases hHdr with ⟨⟨hKind, hStand⟩, hw0⟩
        let rd := Reg.fromSPBits ((word32OfBytesLE atom.bytes off).extractLsb' 0 5)
        let rn := Reg.fromSPBits ((word32OfBytesLE atom.bytes off).extractLsb' 5 5)
        cases hRdGpr : arm64GprLoc? rd with
        | none => simp only [rd, hRdGpr] at hChk; cases hChk
        | some rdLoc =>
          cases hRnGpr : arm64GprLoc? rn with
          | none => simp only [rd, rn, hRdGpr, hRnGpr] at hChk; cases hChk
          | some rnLoc =>
            simp only [rd, rn, hRdGpr, hRnGpr] at hChk
            cases hRnLu : arm64Lookup st.locMap rnLoc with
            | none => simp only [hRnLu] at hChk; cases hChk
            | some rnVar =>
              simp only [hRnLu] at hChk
              cases hM : matchLo12AddOps? remOps with
              | none => simp only [hM] at hChk; cases hChk
              | some mRes =>
                  rcases mRes with ⟨sym, symAddend, lhsV, rest4⟩
                  simp only [hM] at hChk
                  have hRemEq := matchLo12AddOps?_eq_some.mp hM
                  subst hRemEq
                  cases hCond : (((lhsV == rnVar + 3) && canClobberLoc cc st rdLoc) &&
                                                                  matchAtomDataOrSymRef hints sym symAddend r.target r.addend) with
                                                              | false => simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hChk; cases hChk
                                                              | true =>
                                                                    simp only [hCond, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hChk
                                                                    simp only [Bool.and_eq_true, beq_iff_eq] at hCond
                                                                    rcases hCond with ⟨⟨rfl, hClob⟩, hFind⟩
                                                                    rcases hChk with ⟨hSt'Eq, rfl⟩
                                                                    have hAddrEq : envCtx.symAddr sym + BitVec.ofInt 64 symAddend =
                                                                        pl.resolveTarget r.target r.addend :=
                                                                      matchAtomDataOrSymRef_sound hDataRefs hSyms hFind
                                                                    let targetAddr := pl.resolveTarget r.target r.addend
                                                                    let lo12 := Arm64.Obj.lo12Of targetAddr
                                                                    have hLo12Eq : targetAddr &&& 0xfff#64 = lo12 := rfl
                                                                    let rb := MachineRegs.ofState s
                                                                    let resAddr := rb.readReg64 rn + lo12
                                                                    let rb' := rb.writeReg64 rd resAddr
                                                                    let s' := arm64ApplyRegs rb' s
                                                                    have hNotSaved : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap rdLoc = false := by
                                                                      simp only [canClobberLoc, Bool.and_eq_true, Bool.not_eq_true'] at hClob; exact hClob.1
                                                                    have hRetDisj : @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [rdLoc] = true := by
                                                                      simp only [canClobberLoc, Bool.and_eq_true] at hClob; exact hClob.2
                                                                    have hReach : Reaches onExit pc (ctx ∗ regsOwn rb ∗ emp)
                                                                        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn rb') :=
                                                                      step_atom_single_addLo12 hCode hRel hKind hStand hw0 hAlignAtom
                                                                        (Reaches.mono_pre
                                                                          (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
                                                                          (Reaches.refl onExit (pc + 4#64) (regsOwn rb')))
                                                                    have hWpStep : (effErased ∗ ctx ∗ regsOwn rb) ⊢
                                                                        WpAtEff (fun out _ => onExit out) pc (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn rb') := by
                                                                      have h1 := wpAtEff_of_reachesEff (reaches_iff_reachesEff_erased.mp hReach)
                                                                      exact Entails.trans (sepConj_mono_right _ (Entails.of_eq (by sep_perm))) h1
                                                                    have hSymArch : arm64V4Arch.symAddr envCtx sym = envCtx.symAddr sym := rfl
                                                                    simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn,
                                                                      v4_tlsBase, arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure, arm64StateOwnOpt]
                                                                    refine Entails.trans (sepConj_mono_left _ l1Ctx_dup_eff_ctx_erased) ?_
                                                                    refine Entails.trans
                                                                      (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                                                                          s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
                                                                        ((effErased ∗ ctx ∗ regsOwn rb) ∗
                                                                          (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                                                                           arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
                                                                           PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                                                           retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                                                                           F ∗
                                                                           wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                                             (fun out _ => onExit out)
                                                                             (.pure (.symAddr sym symAddend) [] ::
                                                                              .pure (.const .w64 0xfff#64) [] ::
                                                                              .pure (.bin .and .w64) [1, 0] ::
                                                                              .pure (.bin .add .w64) [rnVar + 3, 0] :: rest4) env k)))
                                                                      (by dsimp only [rb]; sep_perm)
                                                                      (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ => ?_)
                                                                    have hRnEq : rb.readReg64 rn = (envGet env rnVar).as64 :=
                                                                      arm64_readReg64_of_gprLoc hRnGpr hMatch hRnLu
                                                                    have hLo12Eq' : pl.resolveTarget r.target r.addend &&& 0xfff#64 = lo12 := rfl
                                                                    simp only [wpOps, wpOp, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte,
                                                                      evalCorePureOp, evalBinOp, val_asInt_w64_eq_as64,
                                                                      envGetList, List.map, envGet_cons_zero, envGet_cons_succ, argAt,
                                                                      hSymArch, hAddrEq, hLo12Eq']
                                                                    have hAddVal : (envGet env rnVar).as64 + lo12 = resAddr := by
                                                                      rw [← hRnEq]
                                                                    rw [hAddVal]
                                                                    let envRest := [Val.int .w64 lo12, Val.int .w64 0xfff#64, Val.int .w64 targetAddr] ++ env
                                                                    let FrameR :=
                                                                      l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                                                                      arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
                                                                      PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                                                      retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                                                                      F ∗
                                                                      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                                        (fun out _ => onExit out) rest4 (Val.int .w64 resAddr :: envRest) k
                                                                    have hFramed := Entails.trans (sepConj_mono_left FrameR hWpStep) (wpAtEff_frame FrameR)
                                                                    refine Entails.trans (Entails.trans hFramed (Entails.of_eq (sepConj_emp _).symm)) ?_
                                                                    refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_))
                                                                      wpAtEff_bind
                                                                    refine Entails.trans (sepConj_elim_right _ _) ?_
                                                                    rw [sepConj_assoc]
                                                                    refine pure_sepConj_elim_left fun hPc' => ?_
                                                                    subst hPc'
                                                                    have hUpd := arm64_writeGpr_l1StepRel (useTpidr := useTpidr) (cc := cc) (fs := fs) (st := st)
                                                                      (tp := tp) (env := env) (envRest := envRest) (tr' := tr)
                                                                      (s := s) (rd := rd) (loc := rdLoc) (v := resAddr) (shiftN := 4)
                                                                      hRdGpr hNotSaved hRetDisj hMatch hSpEq hTlsEq (fun _ => rfl)
                                                                    refine Entails.trans ?_ (hCont s' (Val.int .w64 resAddr :: envRest))
                                                                    rw [← hSt'Eq]
                                                                    refine Entails.trans
                                                                      (Q := l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                                                                        (regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
                                                                          PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                                                          retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s) ∗
                                                                        F ∗
                                                                        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                                          (fun out _ => onExit out) rest4 (Val.int .w64 resAddr :: envRest) k)
                                                                      (by dsimp only [FrameR]; sep_perm) ?_
                                                                    exact sepConj_mono_right _ (sepConj_mono_left _ hUpd)
      · cases hChk

theorem checkArm64AtomAdrpGot_step
    {useTpidr : Bool}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {hints : Arm64AtomHints}
    {off : Nat} {st st' : Arm64StepState} {remOps opsRest : List Op}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64}
    {fs : FrameState Arm64Loc} {env : List Val}
    {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {F : SepProp} {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hChk : checkArm64AtomAdrpGot atom cc hints off st remOps = some (st', opsRest))
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target))
    (hCont : ∀ (s' : _root_.Arm64.State) (env' : List Val),
      (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr s' ∗
        F ∗
        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
          opsRest env' k) ⊢
      WpAtEff (fun out _ => onExit out) ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64) cont) :
    (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      F ∗
      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
        remOps env k) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) cont := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  simp only [checkArm64AtomAdrpGot] at hChk
  cases hRel : relocSiteAt atom.relocs off with
  | none => simp only [hRel] at hChk; cases hChk
  | some r =>
      simp only [hRel] at hChk
      split at hChk
      · rename_i hHdr
        simp only [Bool.and_eq_true, beq_iff_eq] at hHdr
        rcases hHdr with ⟨⟨hKind, hStand⟩, hw0⟩
        cases remOps with
        | nil => cases hChk
        | cons op1 rest1 =>
          cases op1 with
          | pure pop1 args1 =>
            cases pop1 with
            | symAddr pageSym addend1 =>
              by_cases hAdd0 : addend1 = 0
              · subst hAdd0
                cases args1 with
                | cons _ _ => cases hChk
                | nil =>
                  cases hFind : hints.gotRefs.find? (fun d => (d.pageSym == pageSym) && (d.target == r.target)) with
                  | none => simp only [hFind] at hChk; cases hChk
                  | some desc =>
                      simp only [hFind] at hChk
                      let rd := Reg.fromZRBits ((word32OfBytesLE atom.bytes off).extractLsb' 0 5)
                      cases hGpr : arm64GprLoc? rd with
                      | none => simp only [rd, hGpr] at hChk; cases hChk
                      | some loc =>
                          simp only [rd, hGpr] at hChk
                          cases hClob : canClobberLoc cc st loc with
                          | false => simp only [hClob] at hChk; cases hChk
                          | true =>
                              simp only [hClob, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hChk
                              rcases hChk with ⟨hSt'Eq, rfl⟩
                              have hDescMem : desc ∈ hints.gotRefs := List.mem_of_find?_eq_some hFind
                              have hFindPred := List.find?_some hFind
                              simp only [Bool.and_eq_true, beq_iff_eq] at hFindPred
                              rcases hFindPred with ⟨hPageEq, hTgtEq⟩
                              have hPageAddr : envCtx.symAddr pageSym + BitVec.ofInt 64 0 =
                                  Arm64.Obj.pageOf (pl.gotSlot r.target) := by
                                rw [← hPageEq, ← hTgtEq]
                                simpa using (hGotRefs desc hDescMem).1
                              let pageAddr := Arm64.Obj.pageOf (pl.gotSlot r.target)
                              let rb := MachineRegs.ofState s
                              let rb' := rb.writeReg64 rd pageAddr
                              let s' := arm64ApplyRegs rb' s
                              have hNotSaved : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap loc = false := by
                                simp only [canClobberLoc, Bool.and_eq_true, Bool.not_eq_true'] at hClob; exact hClob.1
                              have hRetDisj : @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [loc] = true := by
                                simp only [canClobberLoc, Bool.and_eq_true] at hClob; exact hClob.2
                              have hReach : Reaches onExit pc (ctx ∗ regsOwn rb ∗ emp)
                                  (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn rb') :=
                                step_atom_single_adrpGot hCode hRel hKind hStand hw0 hAlignAtom
                                  (Reaches.mono_pre
                                    (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
                                    (Reaches.refl onExit (pc + 4#64) (regsOwn rb')))
                              have hWpStep : (effErased ∗ ctx ∗ regsOwn rb) ⊢
                                  WpAtEff (fun out _ => onExit out) pc (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn rb') := by
                                have h1 := wpAtEff_of_reachesEff (reaches_iff_reachesEff_erased.mp hReach)
                                exact Entails.trans (sepConj_mono_right _ (Entails.of_eq (by sep_perm))) h1
                              have hSymArch : arm64V4Arch.symAddr envCtx pageSym = envCtx.symAddr pageSym := rfl
                              simp only [wpOps, wpOp, evalCorePureOp, hSymArch, hPageAddr,
                                L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn,
                                v4_tlsBase, arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure, arm64StateOwnOpt]
                              refine Entails.trans (sepConj_mono_left _ l1Ctx_dup_eff_ctx_erased) ?_
                              refine Entails.trans
                                (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                                    s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
                                  ((effErased ∗ ctx ∗ regsOwn rb) ∗
                                    (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                                     arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
                                     PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                     retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                                     F ∗
                                     wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                       (fun out _ => onExit out) rest1 (Val.int .w64 pageAddr :: env) k)))
                                (by dsimp only [rb, pageAddr]; sep_perm)
                                (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ => ?_)
                              let FrameR :=
                                l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                                arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
                                PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                                F ∗
                                wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                  (fun out _ => onExit out) rest1 (Val.int .w64 pageAddr :: env) k
                              have hFramed := Entails.trans (sepConj_mono_left FrameR hWpStep) (wpAtEff_frame FrameR)
                              refine Entails.trans (Entails.trans hFramed (Entails.of_eq (sepConj_emp _).symm)) ?_
                              refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_))
                                wpAtEff_bind
                              refine Entails.trans (sepConj_elim_right _ _) ?_
                              rw [sepConj_assoc]
                              refine pure_sepConj_elim_left fun hPc' => ?_
                              subst hPc'
                              have hUpd := arm64_writeGpr_l1StepRel (useTpidr := useTpidr) (cc := cc) (fs := fs) (st := st)
                                (tp := tp) (env := env) (envRest := env) (tr' := tr)
                                (s := s) (rd := rd) (loc := loc) (v := pageAddr) (shiftN := 1)
                                hGpr hNotSaved hRetDisj hMatch hSpEq hTlsEq (fun _ => rfl)
                              refine Entails.trans ?_ (hCont s' (Val.int .w64 pageAddr :: env))
                              rw [← hSt'Eq]
                              refine Entails.trans
                                (Q := l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                                  (regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
                                    PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                    retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s) ∗
                                  F ∗
                                  wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                    (fun out _ => onExit out) rest1 (Val.int .w64 pageAddr :: env) k)
                                (by dsimp only [FrameR]; sep_perm) ?_
                              exact sepConj_mono_right _ (sepConj_mono_left _ hUpd)
              · simp [hAdd0] at hChk
            | _ => cases hChk
          | _ => cases hChk
      · cases hChk

theorem checkArm64AtomGotLdr_step
    {useTpidr : Bool}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {hints : Arm64AtomHints}
    {off : Nat} {st st' : Arm64StepState} {remOps opsRest : List Op}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64}
    {fs : FrameState Arm64Loc} {env : List Val}
    {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {F : SepProp} {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hChk : checkArm64AtomGotLdr atom cc hints off st remOps = some (st', opsRest))
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target))
    (hCont : ∀ (s' : _root_.Arm64.State) (env' : List Val),
      (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr s' ∗
        F ∗
        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
          opsRest env' k) ⊢
      WpAtEff (fun out _ => onExit out) ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64) cont) :
    (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      F ∗
      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
        remOps env k) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) cont := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  simp only [checkArm64AtomGotLdr] at hChk
  cases hRel : relocSiteAt atom.relocs off with
  | none => simp only [hRel] at hChk; cases hChk
  | some r =>
      simp only [hRel] at hChk
      split at hChk
      · rename_i hHdr
        simp only [Bool.and_eq_true, beq_iff_eq] at hHdr
        rcases hHdr with ⟨⟨hKind, hStand⟩, hw0⟩
        let rn := Reg.fromSPBits ((word32OfBytesLE atom.bytes off).extractLsb' 5 5)
        let rt := Reg.fromZRBits ((word32OfBytesLE atom.bytes off).extractLsb' 0 5)
        cases hRnGpr : arm64GprLoc? rn with
        | none => simp only [rn, hRnGpr] at hChk; cases hChk
        | some rnLoc =>
          cases hRtGpr : arm64GprLoc? rt with
          | none => simp only [rn, rt, hRnGpr, hRtGpr] at hChk; cases hChk
          | some rtLoc =>
            simp only [rn, rt, hRnGpr, hRtGpr] at hChk
            cases hRnLu : arm64Lookup st.locMap rnLoc with
            | none => simp only [hRnLu] at hChk; cases hChk
            | some rnVar =>
              simp only [hRnLu] at hChk
              cases hM : matchGotLdrOps? remOps with
              | none => simp only [hM] at hChk; cases hChk
              | some mRes =>
                  rcases mRes with ⟨pageSym, lhsV, targetSym, rest4⟩
                  simp only [hM] at hChk
                  have hRemEq := matchGotLdrOps?_eq_some.mp hM
                  subst hRemEq
                  cases hCond : ((lhsV == rnVar + 1) && canClobberLoc cc st rtLoc) with
                                                      | false => simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hChk; cases hChk
                                                      | true =>
                                                        simp only [hCond, ↓reduceIte] at hChk
                                                        simp only [Bool.and_eq_true, beq_iff_eq] at hCond
                                                        rcases hCond with ⟨rfl, hClob⟩
                                                        cases hFind : hints.gotRefs.find? (fun d =>
                                                            (d.pageSym == pageSym) && (d.targetSym == targetSym) &&
                                                            (d.target == r.target)) with
                                                        | none => simp only [hFind] at hChk; cases hChk
                                                        | some desc =>
                                                            simp only [hFind, Option.some.injEq, Prod.mk.injEq] at hChk
                                                            rcases hChk with ⟨hSt'Eq, rfl⟩
                                                            have hDescMem : desc ∈ hints.gotRefs := List.mem_of_find?_eq_some hFind
                                                            have hFindPred := List.find?_some hFind
                                                            simp only [Bool.and_eq_true, beq_iff_eq] at hFindPred
                                                            rcases hFindPred with ⟨⟨hPageEq, hTgtSymEq⟩, hTgtEq⟩
                                                            rcases hGotRefs desc hDescMem with ⟨hPageRef, hTgtRef, hGotFrozen⟩
                                                            have hPageAddr : envCtx.symAddr pageSym + BitVec.ofInt 64 0 =
                                                                Arm64.Obj.pageOf (pl.gotSlot r.target) := by
                                                              rw [← hPageEq, ← hTgtEq]; simpa using hPageRef
                                                            have hTgtAddr : envCtx.symAddr targetSym + BitVec.ofInt 64 0 =
                                                                pl.targetBase r.target := by
                                                              rw [← hTgtSymEq, ← hTgtEq]; simpa using hTgtRef
                                                            have hGotR : ctx ⊢ GotSlotFrozen pl r.target := by
                                                              rw [← hTgtEq]; exact hGotFrozen
                                                            have hRnNeSp : rn ≠ .sp := by
                                                              rcases arm64GprLoc?_eq_gpr hRnGpr with ⟨idx, _, hRnEq, _⟩
                                                              rw [hRnEq]; intro h; cases h
                                                            let pageAddr := Arm64.Obj.pageOf (pl.gotSlot r.target)
                                                            let targetAddr := pl.targetBase r.target
                                                            let rb := MachineRegs.ofState s
                                                            let rb' := rb.writeReg64 rt targetAddr
                                                            let s' := arm64ApplyRegs rb' s
                                                            have hNotSaved : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap rtLoc = false := by
                                                              simp only [canClobberLoc, Bool.and_eq_true, Bool.not_eq_true'] at hClob; exact hClob.1
                                                            have hRetDisj : @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [rtLoc] = true := by
                                                              simp only [canClobberLoc, Bool.and_eq_true] at hClob; exact hClob.2
                                                            have hSymPage : arm64V4Arch.symAddr envCtx pageSym = envCtx.symAddr pageSym := rfl
                                                            have hSymTgt : arm64V4Arch.symAddr envCtx targetSym = envCtx.symAddr targetSym := rfl
                                                            simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn,
                                                              v4_tlsBase, arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure, arm64StateOwnOpt]
                                                            refine Entails.trans (sepConj_mono_left _ l1Ctx_dup_eff_ctx_erased) ?_
                                                            refine Entails.trans
                                                              (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                                                                  s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
                                                                ((effErased ∗ ctx ∗ regsOwn rb) ∗
                                                                  (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                                                                   arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
                                                                   PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                                                   retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                                                                   F ∗
                                                                   wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                                     (fun out _ => onExit out)
                                                                     (.pure (.symAddr pageSym 0) [] ::
                                                                      .pure (.cmp .eq .w64) [rnVar + 1, 0] ::
                                                                      .assert 0 ::
                                                                      .pure (.symAddr targetSym 0) [] :: rest4) env k)))
                                                              (by dsimp only [rb]; sep_perm)
                                                              (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ => ?_)
                                                            have hRnEq : rb.readReg64 rn = (envGet env rnVar).as64 :=
                                                              arm64_readReg64_of_gprLoc hRnGpr hMatch hRnLu
                                                            simp only [wpOps, wpOp, evalCorePureOp, evalCmpPred, 
                                                              val_asInt_w64_eq_as64, envGetList, List.map, envGet_cons_zero, envGet_cons_succ,
                                                              argAt, hSymPage, hSymTgt, hPageAddr, hTgtAddr,
                                                              v4_sepConj, v4_pure, Val.asBool]
                                                            refine Entails.trans
                                                              (Q := ⌜(envGet env rnVar).as64 = pageAddr⌝ ∗
                                                                ((effErased ∗ ctx ∗ regsOwn rb) ∗
                                                                  (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                                                                   arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
                                                                   PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                                                   retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                                                                   F ∗
                                                                   wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                                     (fun out _ => onExit out) rest4
                                                                     (Val.int .w64 targetAddr ::
                                                                      Val.bool ((envGet env rnVar).as64 == pageAddr) ::
                                                                      Val.int .w64 pageAddr :: env) k)))
                                                              (by dsimp only [pageAddr, targetAddr]; rw [beq_iff_eq]; sep_perm)
                                                              (pure_sepConj_elim_left fun hBaseEq0 => ?_)
                                                            have hBaseReg : rb.readReg64 rn = pageAddr := by
                                                              rw [hRnEq]; exact hBaseEq0
                                                            have hReach : Reaches onExit pc (ctx ∗ regsOwn rb ∗ emp)
                                                                (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn rb') :=
                                                              step_atom_single_gotLdr hCode hGotR hRel hKind hStand hw0 hRnNeSp hBaseReg hAlignAtom
                                                                (Reaches.mono_pre
                                                                  (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
                                                                  (Reaches.refl onExit (pc + 4#64) (regsOwn rb')))
                                                            have hWpStep : (effErased ∗ ctx ∗ regsOwn rb) ⊢
                                                                WpAtEff (fun out _ => onExit out) pc (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn rb') := by
                                                              have h1 := wpAtEff_of_reachesEff (reaches_iff_reachesEff_erased.mp hReach)
                                                              exact Entails.trans (sepConj_mono_right _ (Entails.of_eq (by sep_perm))) h1
                                                            let envRest := [Val.bool ((envGet env rnVar).as64 == pageAddr), Val.int .w64 pageAddr] ++ env
                                                            let FrameR :=
                                                              l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                                                              arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
                                                              PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                                              retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                                                              F ∗
                                                              wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                                (fun out _ => onExit out) rest4 (Val.int .w64 targetAddr :: envRest) k
                                                            have hFramed := Entails.trans (sepConj_mono_left FrameR hWpStep) (wpAtEff_frame FrameR)
                                                            refine Entails.trans (Entails.trans hFramed (Entails.of_eq (sepConj_emp _).symm)) ?_
                                                            refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_))
                                                              wpAtEff_bind
                                                            refine Entails.trans (sepConj_elim_right _ _) ?_
                                                            rw [sepConj_assoc]
                                                            refine pure_sepConj_elim_left fun hPc' => ?_
                                                            subst hPc'
                                                            have hUpd := arm64_writeGpr_l1StepRel (useTpidr := useTpidr) (cc := cc) (fs := fs) (st := st)
                                                              (tp := tp) (env := env) (envRest := envRest) (tr' := tr)
                                                              (s := s) (rd := rt) (loc := rtLoc) (v := targetAddr) (shiftN := 3)
                                                              hRtGpr hNotSaved hRetDisj hMatch hSpEq hTlsEq (fun _ => rfl)
                                                            refine Entails.trans ?_ (hCont s' (Val.int .w64 targetAddr :: envRest))
                                                            rw [← hSt'Eq]
                                                            refine Entails.trans
                                                              (Q := l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                                                                (regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
                                                                  PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                                                  retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s) ∗
                                                                F ∗
                                                                wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                                  (fun out _ => onExit out) rest4 (Val.int .w64 targetAddr :: envRest) k)
                                                              (by dsimp only [FrameR]; sep_perm) ?_
                                                            exact sepConj_mono_right _ (sepConj_mono_left _ hUpd)
      · cases hChk

end -- public section

private theorem arm64_noWrite_l1StepRel
    {useTpidr : Bool}
    {cc : CallConv Arm64Loc} {fs : FrameState Arm64Loc} {st : Arm64StepState}
    {tp : BitVec 64} {env env' : List Val} {tr' : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} {shiftN : Nat}
    (hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s)
    (hSpEq : s.sp = (fs.withSpOffset st.spOffset).currentSp)
    (hTlsEq : s.tpidrEl0 = tp)
    (hEnvShift : ∀ idx, envGet env' (idx + shiftN) = envGet env idx) :
    let s' := arm64ApplyRegs (MachineRegs.ofState s) s
    (arm64StateOwnOpt useTpidr s' ∗
      PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
      retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s) ⊢
    L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
      (LocMap.shift st.locMap shiftN) st.savedMap st.retState env' tr' s' := by
  intro s'
  have hReadEq : ∀ l : Arm64Loc, Arm64Loc.readLoc s' l = Arm64Loc.readLoc s l := by
    intro l
    rw [arm64ApplyRegs_readLoc, Arm64Loc.readMachineRegs_ofState]
  have hSp' : s'.sp = (fs.withSpOffset st.spOffset).currentSp := by
    have h1 := hReadEq .sp
    simp only [Arm64Loc.readLoc, Val.int.injEq, heq_eq_eq, true_and] at h1
    exact h1.trans hSpEq
  have hTls' : s'.tpidrEl0 = tp := by simp [s', arm64ApplyRegs_tpidr, hTlsEq]
  have hMatch' : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      (LocMap.shift st.locMap shiftN) env' s' := by
    intro l vr hlu
    rw [hReadEq l]
    rw [@LocMap.lookup_shift Arm64Loc arm64LocDecEq] at hlu
    cases hlu0 : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap l with
    | none => simp [hlu0] at hlu
    | some v0 =>
        simp only [hlu0, Option.map_some, Option.some.injEq] at hlu; subst hlu
        rw [hEnvShift v0]
        exact hMatch l v0 hlu0
  have hPresEq : PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s' =
      PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s := by
    have h1 : ∀ pm : PreservedMap Arm64Loc,
        PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) pm s' =
          PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) pm s := by
      intro pm; induction pm with
      | nil => rfl
      | cons p rest ih =>
          rcases p with ⟨l, st0⟩
          simp only [PreservedMap.interp, ih]
          cases st0 with
          | spilled _ _ => rfl
          | inReg => simp only [PreservedMap.entryRes, l0_readLoc, hReadEq l]
    exact h1 st.savedMap
  have hRetEq : retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s' =
      retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s := by
    cases st.retState with
    | spilled _ _ => simp [retAddrRes]
    | inReg =>
        cases hSl : cc.callerReturnSlot with
        | true => simp [retAddrRes, hSl]
        | false => simp [retAddrRes, hSl, l0_readLoc, l0_lrLoc, hReadEq .x30]
  simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
    arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure, hPresEq, hRetEq]
  refine pure_sepConj_intro_left ⟨hMatch', hSp', hTls'⟩ ?_
  sep_perm

private theorem mkLoadStoreInst_offset (scale opc : Nat) (rn rt : Reg) (imm1 imm2 : BitVec 64)
    {inst0 : Instr} (h : _root_.Arm64.mkLoadStoreInst scale opc rt (.Offset rn imm1) = some inst0) :
    match inst0 with
    | .ldr rw sz signed rt' (.Offset rn' _) =>
        _root_.Arm64.mkLoadStoreInst scale opc rt (.Offset rn imm2) = some (Instr.ldr rw sz signed rt' (.Offset rn' imm2))
    | .str sz rt' (.Offset rn' _) =>
        _root_.Arm64.mkLoadStoreInst scale opc rt (.Offset rn imm2) = some (Instr.str sz rt' (.Offset rn' imm2))
    | _ => True := by
  unfold _root_.Arm64.mkLoadStoreInst at h ⊢
  rcases scale with _ | _ | _ | _ | _ <;> rcases opc with _ | _ | _ | _ | _ <;>
    simp only [] at h ⊢ <;> (cases h; try rfl)

private theorem simdLo12_not_gpr {opt : Option (Bool × SimdMemSize × Nat)} {scale : Nat}
    {vt : BitVec 5} {addr : AddrMode} {inst0 : Instr}
    (h : (match opt with
      | some (isLoad, sz, sc) =>
          if sc == scale then
            if isLoad then some (Instr.ldrSimd sz vt addr) else some (Instr.strSimd sz vt addr)
          else none
      | none => none) = some inst0) :
    match inst0 with
    | .ldr _ _ _ _ (.Offset _ _) => False
    | .str _ _ (.Offset _ _) => False
    | _ => True := by
  cases opt with
  | none => cases h
  | some p =>
      rcases p with ⟨isLoad, sz, sc⟩
      cases hsc : (sc == scale) with
      | false => simp only [hsc, Bool.false_eq_true, ↓reduceIte] at h; cases h
      | true =>
          simp only [hsc, ↓reduceIte] at h
          cases isLoad <;>
            (simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h; trivial)

private theorem decodeLo12MemWord?_shift_target {scale : Nat} {w0 : BitVec 32} {target : BitVec 64}
    {inst0 : Instr} (h0 : decodeLo12MemWord? scale w0 0#64 = some inst0) :
    match inst0 with
    | .ldr rw sz signed rt (.Offset rn _) =>
        decodeLo12MemWord? scale w0 target = some (.ldr rw sz signed rt (.Offset rn (target &&& 0xfff#64)))
    | .str sz rt (.Offset rn _) =>
        decodeLo12MemWord? scale w0 target = some (.str sz rt (.Offset rn (target &&& 0xfff#64)))
    | _ => True := by
  unfold decodeLo12MemWord? at h0 ⊢
  by_cases h39 : ((w0 &&& 0xffc00000#32) &&& 0x3f000000#32 == 0x39000000#32) = true
  · simp only [h39, ↓reduceIte] at h0 ⊢
    by_cases hSc : (((w0 &&& 0xffc00000#32).extractLsb' 30 2).toNat == scale &&
        !((w0 &&& 0xffc00000#32) == 0xf9800000#32)) = true
    · simp only [hSc, ↓reduceIte] at h0 ⊢
      have hM := mkLoadStoreInst_offset scale (((w0 &&& 0xffc00000#32).extractLsb' 22 2).toNat)
        (Reg.fromSPBits (w0.extractLsb' 5 5)) (Reg.fromZRBits (w0.extractLsb' 0 5))
        (0#64 &&& 0xfff#64) (target &&& 0xfff#64) h0
      cases inst0 with
      | ldr rw sz signed rt' addr => cases addr <;> exact hM
      | str sz rt' addr => cases addr <;> exact hM
      | _ => trivial
    · simp only [hSc, Bool.false_eq_true, ↓reduceIte] at h0; cases h0
  · simp only [h39, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
    by_cases h3d : ((w0 &&& 0xffc00000#32) &&& 0x3f000000#32 == 0x3d000000#32) = true
    · simp only [h3d, ↓reduceIte] at h0 ⊢
      have hNS := simdLo12_not_gpr h0
      cases inst0 with
      | ldr _ _ _ _ addr => cases addr with | Offset _ _ => exact hNS.elim | _ => trivial
      | str _ _ addr => cases addr with | Offset _ _ => exact hNS.elim | _ => trivial
      | _ => trivial
    · simp only [h3d, Bool.false_eq_true, ↓reduceIte] at h0; cases h0

private theorem arm64MemWidth_bytes_eq (sz : MemWidth) :
    (arm64MemWidthToMemW sz).bytes = sz.bytes := by
  cases sz <;> rfl

private theorem encodeMemSizedPure_eq_encodeLE (sz : MemWidth) (v : BitVec 64) :
    encodeMemSizedPure sz v =
      Val.encodeLE (arm64MemWidthToMemW sz)
        (.int (arm64MemWidthToW sz) (v.truncate (arm64MemWidthToW sz).bits)) := by
  cases sz <;> rfl

private theorem encodeMemSizedPure_zero_eq_encodeLE (sz : MemWidth) :
    encodeMemSizedPure sz 0#64 =
      Val.encodeLE (arm64MemWidthToMemW sz) (.int (arm64MemWidthToW sz) 0) := by
  cases sz <;> rfl

private theorem bv_truncate_signExtend_32 {n : Nat} (_hn : n ≤ 32) (x : BitVec n) :
    (x.signExtend 64).truncate 32 = x.signExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  by_cases hi : i < 32
  · have hi64 : i < 64 := by omega
    simp [hi, hi64]
  · simp [hi]

private def arm64TruncLoad (rw : RegWidth) (v : BitVec 64) : BitVec 64 :=
  match rw with
  | .W64 => v
  | .W32 => (v.truncate 32).zeroExtend 64

private theorem loadExtOps_eval_ldr
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (rw : RegWidth) (sz : MemWidth) (signed : Bool) (bs : List (BitVec 8))
    (env : List Val) (k : List Val → SepProp) :
    ∃ (extVals : List Val),
      extVals.length = (loadExtOps rw sz signed).length ∧
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (loadExtOps rw sz signed)
        (Val.decodeLE (arm64MemWidthToMemW sz) bs :: env) k =
        k (extVals ++ (Val.decodeLE (arm64MemWidthToMemW sz) bs :: env)) ∧
      (envGet (extVals ++ (Val.decodeLE (arm64MemWidthToMemW sz) bs :: env)) 0 =
        Val.int .w64 (match rw with
          | .W64 => decodeMemSizedPure sz signed bs 0
          | .W32 => ((decodeMemSizedPure sz signed bs 0).truncate 32).zeroExtend 64)) := by
  cases sz with
  | X64 =>
      cases rw with
      | W64 =>
          refine ⟨[], rfl, rfl, ?_⟩
          simp [arm64MemWidthToMemW, envGet, List.getD, Val.decodeLE, decodeMemSizedPure]
      | W32 =>
          refine ⟨[Val.int .w64 (((word64OfBytesLE bs 0).truncate 32).zeroExtend 64),
                   Val.int .w32 ((word64OfBytesLE bs 0).truncate 32)], rfl, ?_, ?_⟩
          · simp [arm64MemWidthToMemW, loadExtOps, wpOps, wpOp, evalCorePureOp, envGetList, envGet,
              List.getD, argAt, Val.decodeLE, Val.asInt]
          · simp [envGet, List.getD, decodeMemSizedPure]
  | W32 =>
      cases signed with
      | false =>
          refine ⟨[Val.int .w64 ((word32OfBytesLE bs 0).zeroExtend 64)], ?_, ?_, ?_⟩
          · cases rw <;> rfl
          · cases rw <;> simp [arm64MemWidthToMemW, loadExtOps, wpOps, wpOp, evalCorePureOp,
              envGetList, envGet, List.getD, argAt, Val.decodeLE, Val.asInt]
          · cases rw
            · simp only [envGet, List.getD, List.cons_append, List.nil_append,
                List.getElem?_cons_zero, Option.getD_some, decodeMemSizedPure, Bool.false_eq_true,
                ↓reduceIte, Val.int.injEq, heq_eq_eq, true_and]
              bv_omega
            · simp [envGet, List.getD, decodeMemSizedPure]
      | true =>
          cases rw with
          | W64 =>
              refine ⟨[Val.int .w64 ((word32OfBytesLE bs 0).signExtend 64)], rfl, ?_, ?_⟩
              · have hExt : loadExtOps .W64 .W32 true = [.pure (.sext .w32 .w64) [0]] := rfl
                rw [hExt]
                simp [arm64MemWidthToMemW, wpOps, wpOp, evalCorePureOp, envGetList,
                  envGet, List.getD, argAt, Val.decodeLE, Val.asInt]
              · simp [envGet, List.getD, decodeMemSizedPure]
          | W32 =>
              refine ⟨[Val.int .w64 ((word32OfBytesLE bs 0).zeroExtend 64)], rfl, ?_, ?_⟩
              · have hExt : loadExtOps .W32 .W32 true = [.pure (.zext .w32 .w64) [0]] := rfl
                rw [hExt]
                simp [arm64MemWidthToMemW, wpOps, wpOp, evalCorePureOp, envGetList,
                  envGet, List.getD, argAt, Val.decodeLE, Val.asInt]
              · simp only [envGet, List.getD, List.cons_append, List.nil_append,
                  List.getElem?_cons_zero, Option.getD_some, decodeMemSizedPure, ↓reduceIte,
                  Val.int.injEq, heq_eq_eq, true_and]
                rw [bv_truncate_signExtend_32 (by omega)]; simp
  | H16 =>
      cases signed with
      | false =>
          refine ⟨[Val.int .w64 ((word16OfBytesLE bs 0).zeroExtend 64)], rfl, ?_, ?_⟩
          · simp [arm64MemWidthToMemW, loadExtOps, wpOps, wpOp, evalCorePureOp, envGetList, envGet,
              List.getD, argAt, Val.decodeLE, Val.asInt]
          · cases rw
            · simp only [envGet, List.getD, List.cons_append, List.nil_append,
                List.getElem?_cons_zero, Option.getD_some, decodeMemSizedPure, Bool.false_eq_true,
                ↓reduceIte, Val.int.injEq, heq_eq_eq, true_and]
              bv_omega
            · simp [envGet, List.getD, decodeMemSizedPure]
      | true =>
          cases rw with
          | W64 =>
              refine ⟨[Val.int .w64 ((word16OfBytesLE bs 0).signExtend 64)], rfl, ?_, ?_⟩
              · simp [arm64MemWidthToMemW, loadExtOps, wpOps, wpOp, evalCorePureOp, envGetList,
                  envGet, List.getD, argAt, Val.decodeLE, Val.asInt]
              · simp [envGet, List.getD, decodeMemSizedPure]
          | W32 =>
              refine ⟨[Val.int .w64 (((word16OfBytesLE bs 0).signExtend 32).zeroExtend 64),
                       Val.int .w32 ((word16OfBytesLE bs 0).signExtend 32)], rfl, ?_, ?_⟩
              · simp [arm64MemWidthToMemW, loadExtOps, wpOps, wpOp, evalCorePureOp, envGetList,
                  envGet, List.getD, argAt, Val.decodeLE, Val.asInt]
              · simp only [envGet, List.getD, List.cons_append, List.nil_append,
                  List.getElem?_cons_zero, Option.getD_some, decodeMemSizedPure, ↓reduceIte,
                  Val.int.injEq, heq_eq_eq, true_and]
                rw [bv_truncate_signExtend_32 (by omega)]
  | B8 =>
      cases signed with
      | false =>
          refine ⟨[Val.int .w64 ((bs.getD 0 0#8).zeroExtend 64)], rfl, ?_, ?_⟩
          · simp [arm64MemWidthToMemW, loadExtOps, wpOps, wpOp, evalCorePureOp, envGetList, envGet,
              List.getD, argAt, Val.decodeLE, Val.asInt]
          · cases rw
            · simp only [envGet, List.getD, List.cons_append, List.nil_append,
                List.getElem?_cons_zero, Option.getD_some, decodeMemSizedPure, Bool.false_eq_true,
                ↓reduceIte, Val.int.injEq, heq_eq_eq, true_and]
              bv_omega
            · simp [envGet, List.getD, decodeMemSizedPure]
      | true =>
          cases rw with
          | W64 =>
              refine ⟨[Val.int .w64 ((bs.getD 0 0#8).signExtend 64)], rfl, ?_, ?_⟩
              · simp [arm64MemWidthToMemW, loadExtOps, wpOps, wpOp, evalCorePureOp, envGetList,
                  envGet, List.getD, argAt, Val.decodeLE, Val.asInt]
              · simp [envGet, List.getD, decodeMemSizedPure]
          | W32 =>
              refine ⟨[Val.int .w64 (((bs.getD 0 0#8).signExtend 32).zeroExtend 64),
                       Val.int .w32 ((bs.getD 0 0#8).signExtend 32)], rfl, ?_, ?_⟩
              · simp [arm64MemWidthToMemW, loadExtOps, wpOps, wpOp, evalCorePureOp, envGetList,
                  envGet, List.getD, argAt, Val.decodeLE, Val.asInt]
              · simp only [envGet, List.getD, List.cons_append, List.nil_append,
                  List.getElem?_cons_zero, Option.getD_some, decodeMemSizedPure, ↓reduceIte,
                  Val.int.injEq, heq_eq_eq, true_and]
                rw [bv_truncate_signExtend_32 (by omega)]

private theorem machineRegs_writeReg_eq_writeReg64 (rb : MachineRegs) (rw : RegWidth)
    (rt : Reg) (v : BitVec 64) :
    rb.writeReg rw rt v =
      rb.writeReg64 rt (match rw with | .W64 => v | .W32 => (v.truncate 32).zeroExtend 64) := by
  cases rw <;> rfl

public section

theorem checkArm64AtomLdstLo12_step
    {useTpidr : Bool}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {hints : Arm64AtomHints}
    {off : Nat} {st st' : Arm64StepState} {remOps opsRest : List Op}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64}
    {fs : FrameState Arm64Loc} {env : List Val}
    {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {F : SepProp} {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hChk : checkArm64AtomLdstLo12 atom cc hints off st remOps = some (st', opsRest))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend)
    (hCont : ∀ (s' : _root_.Arm64.State) (env' : List Val) (tr' : List (AsmCore.Effect RegWidth)),
      (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        F ∗
        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
          opsRest env' k) ⊢
      WpAtEff (fun out _ => onExit out) ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64) cont) :
    (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      F ∗
      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
        remOps env k) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) cont := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  simp only [checkArm64AtomLdstLo12] at hChk
  cases hRel : relocSiteAt atom.relocs off with
  | none => simp only [hRel] at hChk; cases hChk
  | some r =>
    simp only [hRel] at hChk
    cases hScale : lo12RelocScale? r.kind with
    | none => simp only [hScale] at hChk; cases hChk
    | some scale =>
      simp only [hScale] at hChk
      by_cases hGuard : (!(decide (scale ≤ 3)) || !isStandaloneRelocOffset atom off) = true
      · simp only [hGuard, ↓reduceIte] at hChk; cases hChk
      · have hGuardF : (!(decide (scale ≤ 3)) || !isStandaloneRelocOffset atom off) = false :=
          Bool.eq_false_iff.mpr hGuard
        simp only [hGuardF, Bool.false_eq_true, ↓reduceIte] at hChk
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at hGuardF
        rcases hGuardF with ⟨hScaleLe, hStand⟩
        let w0 := word32OfBytesLE atom.bytes off
        cases hDec0 : decodeLo12MemWord? scale w0 0#64 with
        | none => simp only [w0, hDec0] at hChk; cases hChk
        | some inst0 =>
          simp only [w0, hDec0] at hChk
          cases inst0 with
          | ldr rw sz signed rt addr0 =>
            cases addr0 with
            | Offset rn imm0 =>
              dsimp only at hChk
              cases hRnGpr : arm64GprLoc? rn with
              | none => simp only [hRnGpr] at hChk; cases hChk
              | some rnLoc =>
                simp only [hRnGpr] at hChk
                cases hRnLu : arm64Lookup st.locMap rnLoc with
                | none => simp only [hRnLu] at hChk; cases hChk
                | some rnVar =>
                  simp only [hRnLu] at hChk
                  cases hM : matchLo12LoadOps? remOps with
                  | none => simp only [hM] at hChk; cases hChk
                  | some mRes =>
                      rcases mRes with ⟨sym, symAddend, lhsV, mw, tailOps⟩
                      simp only [hM] at hChk
                      have hRemEq := matchLo12LoadOps?_eq_some.mp hM
                      subst hRemEq
                      cases hCond : (((lhsV == rnVar + 3) && arm64MemWEq mw (arm64MemWidthToMemW sz)) &&
                                                                            matchAtomDataOrSymRef hints sym symAddend r.target r.addend) with
                                                                        | false => simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hChk; cases hChk
                                                                        | true =>
                                                                          simp only [hCond, ↓reduceIte] at hChk
                                                                          simp only [Bool.and_eq_true, beq_iff_eq, arm64MemWEq_iff] at hCond
                                                                          rcases hCond with ⟨⟨rfl, rfl⟩, hFind⟩
                                                                          cases hPref : matchArm64OpPrefix (loadExtOps rw sz signed) tailOps with
                                                                          | none => simp only [hPref] at hChk; cases hChk
                                                                          | some rest5 =>
                                                                            simp only [hPref] at hChk
                                                                            cases hWr : checkGprWriteUpdate cc st rt (LocMap.shift st.locMap (5 + (loadExtOps rw sz signed).length)) 0 with
                                                                            | none => simp only [hWr] at hChk; cases hChk
                                                                            | some lm' =>
                                                                                simp only [hWr, Option.some.injEq, Prod.mk.injEq] at hChk
                                                                                rcases hChk with ⟨hSt'Eq, rfl⟩
                                                                                have hTailEq : tailOps = loadExtOps rw sz signed ++ rest5 := matchArm64OpPrefix_sound hPref
                                                                                have hAddrEq : envCtx.symAddr sym + BitVec.ofInt 64 symAddend =
                                                                                    pl.resolveTarget r.target r.addend :=
                                                                                  matchAtomDataOrSymRef_sound hDataRefs hSyms hFind
                                                                                let targetAddr := pl.resolveTarget r.target r.addend
                                                                                let instT : Instr := .ldr rw sz signed rt (.Offset rn (targetAddr &&& 0xfff#64))
                                                                                have hDecT : decodeLo12MemWord? scale w0 targetAddr = some instT :=
                                                                                  decodeLo12MemWord?_shift_target (target := targetAddr) hDec0
                                                                                -- Extract `arm64DecodedAt pc instT` from `CodeAtomLoaded`
                                                                                have hCodeInst : ctx ⊢ arm64DecodedAt pc instT := by
                                                                                  refine Entails.trans hCode ?_
                                                                                  refine Entails.trans (codeAtomLoaded_word_singleReloc hRel hStand hAlignAtom) ?_
                                                                                  apply sepExists_elim; intro wElf
                                                                                  refine pure_sepConj_elim_left fun ⟨hSingle, hPcAl⟩ => ?_
                                                                                  rcases singleRelocProp_lo12 hScale hSingle with ⟨hAl, hWElf⟩
                                                                                  have hDecW : _root_.Arm64.decode wElf = some instT := by
                                                                                    rw [hWElf]
                                                                                    exact decode_lo12MemWord_of_decodeLo12MemWord? hDecT hAl
                                                                                  unfold arm64DecodedAt
                                                                                  refine Entails.trans ?_ (sepExists_intro _ wElf)
                                                                                  exact pure_sepConj_intro_left ⟨hPcAl, hDecW, fun h => by dsimp only [instT] at h; cases h⟩ Entails.rfl
                                                                                -- Unpack `L1StepRel`
                                                                                have hSymArch : arm64V4Arch.symAddr envCtx sym = envCtx.symAddr sym := rfl
                                                                                simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn,
                                                                                  v4_tlsBase, arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure]
                                                                                refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_step_erased hCodeInst)) ?_
                                                                                refine Entails.trans
                                                                                  (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                                                                                      s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
                                                                                    (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                                                                                     arm64ModeCtx .erased ∗
                                                                                     arm64DecodedAt pc instT ∗
                                                                                     arm64StateOwnOpt useTpidr s ∗
                                                                                     PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                                                                     retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                                                                                     F ∗
                                                                                     wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                                                       (fun out _ => onExit out)
                                                                                       (.pure (.symAddr sym symAddend) [] ::
                                                                                        .pure (.const .w64 0xfff#64) [] ::
                                                                                        .pure (.bin .and .w64) [1, 0] ::
                                                                                        .pure (.bin .add .w64) [rnVar + 3, 0] ::
                                                                                        .load (arm64MemWidthToMemW sz) 0 :: tailOps) env k))
                                                                                  (by sep_perm)
                                                                                  (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ => ?_)
                                                                                have hRnEq : (MachineRegs.ofState s).readReg64 rn = (envGet env rnVar).as64 :=
                                                                                  arm64_readReg64_of_gprLoc hRnGpr hMatch hRnLu
                                                                                let ea := (MachineRegs.ofState s).readReg64 rn + (targetAddr &&& 0xfff#64)
                                                                                let env4 := [Val.int .w64 ea, Val.int .w64 (targetAddr &&& 0xfff#64),
                                                                                  Val.int .w64 0xfff#64, Val.int .w64 targetAddr] ++ env
                                                                                have hEaEq : (envGet env rnVar).as64 + (targetAddr &&& 0xfff#64) = ea := by
                                                                                  rw [← hRnEq]
                                                                                simp only [wpOps, wpOp, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte,
                                                                                  evalCorePureOp, evalBinOp, val_asInt_w64_eq_as64,
                                                                                  envGetList, List.map,
                                                                                  envGet_cons_zero, envGet_cons_succ, argAt, hSymArch, hAddrEq,
                                                                                  v4_sepConj, v4_pure, v4_sepExistsT, v4_sepForallT, v4_sepImp,
                                                                                  v4_sepOr, v4_ptsTo, v4_ptsToUninit,
                                                                                  arm64V4Arch_emitLeak_erased, emp_sepConj]
                                                                                rw [hEaEq]
                                                                                -- Unpack `ptsTo ∨ₛ ptsToUninit` from `.load` via `wpAtEff_load_branch_erased`
                                                                                refine Entails.trans
                                                                                  (Q := (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                                                                                      arm64ModeCtx .erased ∗ arm64DecodedAt pc instT ∗
                                                                                      arm64StateOwnOpt useTpidr s ∗
                                                                                      PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                                                                      retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗ F) ∗
                                                                                    uninitBupd arm64V4Arch.logic
                                                                                      ((∃ₛ dq : Dfrac, ∃ₛ bs : List (BitVec 8),
                                                                                          ⌜bs.length = (arm64MemWidthToMemW sz).bytes⌝ ∗
                                                                                          ptsTo ea dq bs ∗
                                                                                          (ptsTo ea dq bs -∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                                                            (fun out _ => onExit out) tailOps
                                                                                            (Val.decodeLE (arm64MemWidthToMemW sz) bs :: env4) k)) ∨ₛ
                                                                                       (ptsToUninit ea (arm64MemWidthToMemW sz).bytes ∗
                                                                                          ∀ₛ bs : List (BitVec 8), ⌜bs.length = (arm64MemWidthToMemW sz).bytes⌝ -∗
                                                                                            ptsTo ea .full bs -∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                                                              (fun out _ => onExit out) tailOps
                                                                                              (Val.decodeLE (arm64MemWidthToMemW sz) bs :: env4) k)))
                                                                                  (by dsimp only [env4, ea, targetAddr]; sep_perm) ?_
                                                                                refine wpAtEff_load_branch_erased fun dq bs hBsLen => ?_
                                                                                have hRnNeSp : rn ≠ .sp := by
                                                                                  rcases arm64GprLoc?_eq_gpr hRnGpr with ⟨idx, _, hRnEq', _⟩
                                                                                  rw [hRnEq']; intro h; cases h
                                                                                have hSpAl : checkMemSPAligned instT (MachineRegs.ofState s) = true := by
                                                                                  rcases arm64GprLoc?_eq_gpr hRnGpr with ⟨idx, _, hRnEq', _⟩
                                                                                  dsimp only [instT]; rw [hRnEq']; rfl
                                                                                have hAd : evalMemReadAddr? pc instT (MachineRegs.ofState s) = some (ea, sz.bytes) := by
                                                                                  simp only [instT, evalMemReadAddr?, evalAddrModePure, ea]
                                                                                have hLen' : bs.length = sz.bytes := by
                                                                                  rw [hBsLen, arm64MemWidth_bytes_eq]
                                                                                let loaded64 : BitVec 64 := arm64TruncLoad rw (decodeMemSizedPure sz signed bs 0)
                                                                                let rb' : MachineRegs := (MachineRegs.ofState s).writeReg64 rt loaded64
                                                                                have hFin : evalMemReadFinish? pc instT (MachineRegs.ofState s) bs =
                                                                                    some (pc + 4#64, rb') := by
                                                                                  dsimp only [instT, rb', loaded64, arm64TruncLoad]
                                                                                  cases rw <;> rfl
                                                                                have hEff : evalMemReadEff? pc instT (MachineRegs.ofState s) =
                                                                                    some [.memRead ea sz.bytes] := by
                                                                                  simp [instT, evalMemReadEff?, evalAddrModePure, ea]
                                                                                have hDitCov : _root_.Arm64.isDitCovered instT = true := by
                                                                                  simp [instT, _root_.Arm64.isDitCovered]
                                                                                have hEffCt : AsmCore.ctTrace? ([.memRead ea sz.bytes] : List (AsmCore.Effect RegWidth)) =
                                                                                    some [.memRead ea sz.bytes] := rfl
                                                                                have hStepMem := arm64_step_mem_read_wp_opt useTpidr .erased
                                                                                  (onExit := fun out _ => onExit out) (pc := pc) (nextPc := pc + 4#64)
                                                                                  (ea := ea) (insn := instT) (s := s) (rb' := rb') (dq := dq)
                                                                                  (width := sz.bytes) (bs := bs) (tr := tr) (effs := [.memRead ea sz.bytes])
                                                                                  hSpAl hAd hLen' hFin hEff hDitCov hEffCt
                                                                                simp only [arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased] at hStepMem
                                                                                let FrameR :=
                                                                                  l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                                                                                  PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                                                                  retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                                                                                  F ∗
                                                                                  (ptsTo ea dq bs -∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                                                    (fun out _ => onExit out) tailOps
                                                                                    (Val.decodeLE (arm64MemWidthToMemW sz) bs :: env4) k)
                                                                                let s' := arm64ApplyRegs rb' s
                                                                                refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt useTpidr) (pc1 := pc + 4#64)
                                                                                  (mid := (arm64StateOwnOpt useTpidr s' ∗ emp ∗ ptsTo ea dq bs) ∗ FrameR) ?_ ?_
                                                                                · refine Entails.trans
                                                                                    (Q := (arm64ModeCtx .erased ∗ emp ∗ arm64DecodedAt pc instT ∗ emp ∗
                                                                                        arm64StateOwnOpt useTpidr s ∗ emp ∗ ptsTo ea dq bs) ∗ FrameR)
                                                                                    (by dsimp only [FrameR]; sep_perm) ?_
                                                                                  exact L0Machine.wpAtEffAt_frame (arm64L0MachineOpt useTpidr) FrameR hStepMem
                                                                                · -- Reassemble post-load state + evaluate `loadExtOps`
                                                                                  dsimp only [FrameR]
                                                                                  rcases loadExtOps_eval_ldr envCtx { tlsBase := tp } fs.ab
                                                                                      (fun out _ => onExit out) rw sz signed bs env4
                                                                                      (fun envExt => wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                                                        (fun out _ => onExit out) rest5 envExt k)
                                                                                    with ⟨extVals, hExtLen, hExtEq, hExt0⟩
                                                                                  let envFin := extVals ++ (Val.decodeLE (arm64MemWidthToMemW sz) bs :: env4)
                                                                                  have hTailEval : wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                                                      (fun out _ => onExit out) tailOps
                                                                                      (Val.decodeLE (arm64MemWidthToMemW sz) bs :: env4) k =
                                                                                      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                                                        (fun out _ => onExit out) rest5 envFin k := by
                                                                                    rw [hTailEq]
                                                                                    exact (wpOps_append arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                                                      (fun out _ => onExit out) (loadExtOps rw sz signed) rest5
                                                                                      (Val.decodeLE (arm64MemWidthToMemW sz) bs :: env4) k).trans hExtEq
                                                                                  have hEnvShift : ∀ idx, envGet envFin (idx + (5 + (loadExtOps rw sz signed).length)) = envGet env idx := by
                                                                                    intro idx
                                                                                    have hDrop : envFin.drop (5 + (loadExtOps rw sz signed).length) = env := by
                                                                                      dsimp only [envFin, env4]
                                                                                      rw [show 5 + (loadExtOps rw sz signed).length = extVals.length + 5 by omega,
                                                                                        List.drop_append, List.drop_eq_nil_of_le (by omega),
                                                                                        Nat.add_sub_cancel_left]
                                                                                      rfl
                                                                                    simp only [envGet, List.getD]
                                                                                    have hGet := List.getElem?_drop (xs := envFin) (i := 5 + (loadExtOps rw sz signed).length) (j := idx)
                                                                                    rw [hDrop, Nat.add_comm] at hGet
                                                                                    exact congrArg (fun x => x.getD (Val.default (.int .w64))) hGet.symm
                                                                                  have hWand : ((ptsTo ea dq bs -∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                                                      (fun out _ => onExit out) tailOps
                                                                                      (Val.decodeLE (arm64MemWidthToMemW sz) bs :: env4) k) ∗ ptsTo ea dq bs) ⊢
                                                                                      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                                                        (fun out _ => onExit out) rest5 envFin k := by
                                                                                    rw [hTailEval]
                                                                                    exact sepImp_mp _ _
                                                                                  -- Case split on `rt` via `checkGprWriteUpdate`
                                                                                  cases rt with
                                                                                  | sp => simp only [checkGprWriteUpdate] at hWr; cases hWr
                                                                                  | xzr =>
                                                                                      simp only [checkGprWriteUpdate, Option.some.injEq] at hWr
                                                                                      have hRbId : rb' = MachineRegs.ofState s := rfl
                                                                                      have hS'Id : s' = arm64ApplyRegs (MachineRegs.ofState s) s := by simp [s', hRbId]
                                                                                      have hUpd := arm64_noWrite_l1StepRel (useTpidr := useTpidr) (cc := cc) (fs := fs) (st := st)
                                                                                        (tp := tp) (env := env) (env' := envFin) (tr' := tr ++ (.pc pc :: [.memRead ea sz.bytes]))
                                                                                        (s := s) (shiftN := 5 + (loadExtOps rw sz signed).length)
                                                                                        hMatch hSpEq hTlsEq hEnvShift
                                                                                      refine Entails.trans ?_ (by rw [arm64L0MachineOpt_wpAtEff_eq]; exact hCont s' envFin (tr ++ (.pc pc :: [.memRead ea sz.bytes])))
                                                                                      rw [← hSt'Eq, ← hWr, hS'Id]
                                                                                      refine Entails.trans
                                                                                        (Q := l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                                                                                          (arm64StateOwnOpt useTpidr (arm64ApplyRegs (MachineRegs.ofState s) s) ∗
                                                                                            PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                                                                            retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s) ∗
                                                                                          F ∗
                                                                                          ((ptsTo ea dq bs -∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                                                              (fun out _ => onExit out) tailOps
                                                                                              (Val.decodeLE (arm64MemWidthToMemW sz) bs :: env4) k) ∗ ptsTo ea dq bs))
                                                                                        (by sep_perm) ?_
                                                                                      exact sepConj_mono_right _ (sepConj_mono hUpd (sepConj_mono_right _ hWand))
                                                                                  | gpr idx =>
                                                                                      simp only [checkGprWriteUpdate] at hWr
                                                                                      cases hRtGpr : arm64GprLoc? (.gpr idx) with
                                                                                      | none =>
                                                                                          simp only [hRtGpr, Option.some.injEq] at hWr
                                                                                          have hIdx31 : idx = 31#5 := by
                                                                                            simp only [arm64GprLoc?] at hRtGpr
                                                                                            split at hRtGpr
                                                                                            · cases hRtGpr
                                                                                            · rename_i hNlt
                                                                                              apply BitVec.eq_of_toNat_eq
                                                                                              have hLt32 := idx.isLt
                                                                                              simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
                                                                                              omega
                                                                                          have hRbId : rb' = MachineRegs.ofState s := by
                                                                                            dsimp only [rb']; rw [hIdx31]; rfl
                                                                                          have hS'Id : s' = arm64ApplyRegs (MachineRegs.ofState s) s := by simp [s', hRbId]
                                                                                          have hUpd := arm64_noWrite_l1StepRel (useTpidr := useTpidr) (cc := cc) (fs := fs) (st := st)
                                                                                            (tp := tp) (env := env) (env' := envFin) (tr' := tr ++ (.pc pc :: [.memRead ea sz.bytes]))
                                                                                            (s := s) (shiftN := 5 + (loadExtOps rw sz signed).length)
                                                                                            hMatch hSpEq hTlsEq hEnvShift
                                                                                          refine Entails.trans ?_ (by rw [arm64L0MachineOpt_wpAtEff_eq]; exact hCont s' envFin (tr ++ (.pc pc :: [.memRead ea sz.bytes])))
                                                                                          rw [← hSt'Eq, ← hWr, hS'Id]
                                                                                          refine Entails.trans
                                                                                            (Q := l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                                                                                              (arm64StateOwnOpt useTpidr (arm64ApplyRegs (MachineRegs.ofState s) s) ∗
                                                                                                PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                                                                                retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s) ∗
                                                                                              F ∗
                                                                                              ((ptsTo ea dq bs -∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                                                                  (fun out _ => onExit out) tailOps
                                                                                                  (Val.decodeLE (arm64MemWidthToMemW sz) bs :: env4) k) ∗ ptsTo ea dq bs))
                                                                                            (by sep_perm) ?_
                                                                                          exact sepConj_mono_right _ (sepConj_mono hUpd (sepConj_mono_right _ hWand))
                                                                                      | some rtLoc =>
                                                                                          simp only [hRtGpr] at hWr
                                                                                          split at hWr
                                                                                          · rename_i hClob
                                                                                            injection hWr with hLm'Eq
                                                                                            simp only [canClobberLoc, Bool.and_eq_true, Bool.not_eq_true'] at hClob
                                                                                            rcases hClob with ⟨hNotSaved, hRetDisj⟩
                                                                                            have hEnvHead : ∃ envRest, envFin = Val.int .w64 loaded64 :: envRest := by
                                                                                              cases hEf : extVals ++ (Val.decodeLE (arm64MemWidthToMemW sz) bs :: env4) with
                                                                                              | nil => simp at hEf
                                                                                              | cons hd tl =>
                                                                                                  rw [hEf] at hExt0
                                                                                                  simp only [envGet_cons_zero] at hExt0
                                                                                                  refine ⟨tl, ?_⟩
                                                                                                  dsimp only [envFin, loaded64, arm64TruncLoad]
                                                                                                  rw [hEf, hExt0]
                                                                                            rcases hEnvHead with ⟨envRest, hEnvFinEq⟩
                                                                                            have hUpd := arm64_writeGpr_l1StepRel (useTpidr := useTpidr) (cc := cc) (fs := fs) (st := st)
                                                                                              (tp := tp) (env := env) (envRest := envRest)
                                                                                              (tr' := tr ++ (.pc pc :: [.memRead ea sz.bytes]))
                                                                                              (s := s) (rd := .gpr idx) (loc := rtLoc) (v := loaded64)
                                                                                              (shiftN := 5 + (loadExtOps rw sz signed).length)
                                                                                              hRtGpr hNotSaved hRetDisj hMatch hSpEq hTlsEq
                                                                                              (by rw [← hEnvFinEq]; exact hEnvShift)
                                                                                            refine Entails.trans ?_ (by rw [arm64L0MachineOpt_wpAtEff_eq]; exact hCont s' envFin (tr ++ (.pc pc :: [.memRead ea sz.bytes])))
                                                                                            rw [← hSt'Eq, ← hLm'Eq, hEnvFinEq]
                                                                                            have hState' : arm64StateOwnOpt useTpidr s' = (regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) := by
                                                                                              simp [arm64StateOwnOpt, s', arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
                                                                                            refine Entails.trans
                                                                                              (Q := l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                                                                                                (regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
                                                                                                  PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                                                                                  retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s) ∗
                                                                                                F ∗
                                                                                                ((ptsTo ea dq bs -∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                                                                    (fun out _ => onExit out) tailOps
                                                                                                    (Val.decodeLE (arm64MemWidthToMemW sz) bs :: env4) k) ∗ ptsTo ea dq bs))
                                                                                              (by rw [hState']; sep_perm) ?_
                                                                                            exact sepConj_mono_right _ (sepConj_mono hUpd (sepConj_mono_right _ (by rw [← hEnvFinEq]; exact hWand)))
                                                                                          · cases hWr
            | _ => simp at hChk
          | str sz rt addr0 =>
            cases addr0 with
            | Offset rn imm0 =>
              cases hRnGpr : arm64GprLoc? rn with
              | none => simp only [hRnGpr] at hChk; cases hChk
              | some rnLoc =>
                simp only [hRnGpr] at hChk
                cases hRnLu : arm64Lookup st.locMap rnLoc with
                | none => simp only [hRnLu] at hChk; cases hChk
                | some rnVar =>
                  simp only [hRnLu] at hChk
                  cases hM : matchLo12AddOps? remOps with
                  | none => simp only [hM] at hChk; cases hChk
                  | some mRes =>
                      rcases mRes with ⟨sym, symAddend, lhsV, tailOps⟩
                      simp only [hM] at hChk
                      have hRemEq := matchLo12AddOps?_eq_some.mp hM
                      subst hRemEq
                      cases hLhs : ((lhsV == rnVar + 3) &&
                                                                      matchAtomDataOrSymRef hints sym symAddend r.target r.addend) with
                                                                  | false => simp only [hLhs, Bool.false_eq_true, ↓reduceIte] at hChk; cases hChk
                                                                  | true =>
                                                                      simp only [hLhs, ↓reduceIte] at hChk
                                                                      simp only [Bool.and_eq_true, beq_iff_eq] at hLhs
                                                                      rcases hLhs with ⟨rfl, hFind⟩
                                                                      have hAddrEq : envCtx.symAddr sym + BitVec.ofInt 64 symAddend =
                                                                          pl.resolveTarget r.target r.addend :=
                                                                        matchAtomDataOrSymRef_sound hDataRefs hSyms hFind
                                                                      let targetAddr := pl.resolveTarget r.target r.addend
                                                                      let instT : Instr := .str sz rt (.Offset rn (targetAddr &&& 0xfff#64))
                                                                      have hDecT : decodeLo12MemWord? scale w0 targetAddr = some instT :=
                                                                        decodeLo12MemWord?_shift_target (target := targetAddr) hDec0
                                                                      have hCodeInst : ctx ⊢ arm64DecodedAt pc instT := by
                                                                        refine Entails.trans hCode ?_
                                                                        refine Entails.trans (codeAtomLoaded_word_singleReloc hRel hStand hAlignAtom) ?_
                                                                        apply sepExists_elim; intro wElf
                                                                        refine pure_sepConj_elim_left fun ⟨hSingle, hPcAl⟩ => ?_
                                                                        rcases singleRelocProp_lo12 hScale hSingle with ⟨hAl, hWElf⟩
                                                                        have hDecW : _root_.Arm64.decode wElf = some instT := by
                                                                          rw [hWElf]
                                                                          exact decode_lo12MemWord_of_decodeLo12MemWord? hDecT hAl
                                                                        unfold arm64DecodedAt
                                                                        refine Entails.trans ?_ (sepExists_intro _ wElf)
                                                                        exact pure_sepConj_intro_left ⟨hPcAl, hDecW, fun h => by dsimp only [instT] at h; cases h⟩ Entails.rfl
                                                                      -- Shared store-step finisher given `shiftN`, `envFin`, `hEnvShift`, and `hTailWp`
                                                                      have hFinishStore :
                                                                          ∀ (shiftN : Nat) (envFin : List Val),
                                                                            st' = { st with locMap := LocMap.shift st.locMap shiftN } →
                                                                            (∀ idx, envGet envFin (idx + shiftN) = envGet env idx) →
                                                                            (∀ (hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s),
                                                                              let ea := (MachineRegs.ofState s).readReg64 rn + (targetAddr &&& 0xfff#64)
                                                                              let newBs := encodeMemSizedPure sz ((MachineRegs.ofState s).readReg64 rt)
                                                                              let env4 := [Val.int .w64 ea, Val.int .w64 (targetAddr &&& 0xfff#64),
                                                                                Val.int .w64 0xfff#64, Val.int .w64 targetAddr] ++ env
                                                                              wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                                                (fun out _ => onExit out) tailOps env4 k =
                                                                              |==> (wpWritable arm64V4Arch.logic ea newBs.length ∗
                                                                                (ptsTo ea .full newBs -∗
                                                                                  wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                                                    (fun out _ => onExit out) opsRest envFin k))) →
                                                                            (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                                                                              L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                                                                                st.locMap st.savedMap st.retState env tr s ∗
                                                                              F ∗
                                                                              wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                                                                (.pure (.symAddr sym symAddend) [] ::
                                                                                 .pure (.const .w64 0xfff#64) [] ::
                                                                                 .pure (.bin .and .w64) [1, 0] ::
                                                                                 .pure (.bin .add .w64) [rnVar + 3, 0] :: tailOps) env k) ⊢
                                                                            WpAtEff (fun out _ => onExit out) pc cont := by
                                                                        intro shiftN envFin hSt'Eq hEnvShift hTailWp
                                                                        have hSymArch : arm64V4Arch.symAddr envCtx sym = envCtx.symAddr sym := rfl
                                                                        simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn,
                                                                          v4_tlsBase, arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure]
                                                                        refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_step_erased hCodeInst)) ?_
                                                                        refine Entails.trans
                                                                          (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                                                                              s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
                                                                            (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                                                                             arm64ModeCtx .erased ∗ arm64DecodedAt pc instT ∗
                                                                             arm64StateOwnOpt useTpidr s ∗
                                                                             PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                                                             retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                                                                             F ∗
                                                                             wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                                               (fun out _ => onExit out)
                                                                               (.pure (.symAddr sym symAddend) [] ::
                                                                                .pure (.const .w64 0xfff#64) [] ::
                                                                                .pure (.bin .and .w64) [1, 0] ::
                                                                                .pure (.bin .add .w64) [rnVar + 3, 0] :: tailOps) env k))
                                                                          (by sep_perm)
                                                                          (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ => ?_)
                                                                        have hRnEq : (MachineRegs.ofState s).readReg64 rn = (envGet env rnVar).as64 :=
                                                                          arm64_readReg64_of_gprLoc hRnGpr hMatch hRnLu
                                                                        let ea := (MachineRegs.ofState s).readReg64 rn + (targetAddr &&& 0xfff#64)
                                                                        let newBs := encodeMemSizedPure sz ((MachineRegs.ofState s).readReg64 rt)
                                                                        have hEaEq : (envGet env rnVar).as64 + (targetAddr &&& 0xfff#64) = ea := by
                                                                          rw [← hRnEq]
                                                                        simp only [wpOps, wpOp, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte,
                                                                          evalCorePureOp, evalBinOp, val_asInt_w64_eq_as64,
                                                                          envGetList, List.map,
                                                                          envGet_cons_zero, envGet_cons_succ, argAt, hSymArch, hAddrEq]
                                                                        rw [hEaEq]
                                                                        have hTW := hTailWp hMatch
                                                                        simp only [List.cons_append, List.nil_append] at hTW
                                                                        change (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                                                                          arm64ModeCtx .erased ∗ arm64DecodedAt pc instT ∗
                                                                          arm64StateOwnOpt useTpidr s ∗
                                                                          PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                                                          retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                                                                          F ∗
                                                                          wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out) tailOps
                                                                            (Val.int .w64 ea :: Val.int .w64 (targetAddr &&& 0xfff#64) ::
                                                                              Val.int .w64 0xfff#64 :: Val.int .w64 targetAddr :: env) k) ⊢ _
                                                                        rw [hTW]
                                                                        refine L0Machine.wpAtEff_bupd_left (arm64L0MachineOpt useTpidr)
                                                                          (P' := l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                                                                            arm64ModeCtx .erased ∗ arm64DecodedAt pc instT ∗
                                                                            arm64StateOwnOpt useTpidr s ∗
                                                                            PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                                                            retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                                                                            F ∗
                                                                            (wpWritable arm64V4Arch.logic ea newBs.length ∗
                                                                              (ptsTo ea .full newBs -∗
                                                                                wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                                                  (fun out _ => onExit out) opsRest envFin k)))
                                                                          (by
                                                                            refine Entails.trans (Q := (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                                                                              arm64ModeCtx .erased ∗ arm64DecodedAt pc instT ∗
                                                                              arm64StateOwnOpt useTpidr s ∗
                                                                              PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                                                              retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                                                                              F) ∗ |==> (wpWritable arm64V4Arch.logic ea newBs.length ∗
                                                                                (ptsTo ea .full newBs -∗
                                                                                  wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                                                    (fun out _ => onExit out) opsRest envFin k)))
                                                                              (by dsimp only [ea, newBs]; sep_perm)
                                                                              (Entails.trans (bupd_frame_l _ _) (bupd_mono (by sep_perm)))) ?_
                                                                        rw [arm64L0MachineOpt_wpAtEff_eq]
                                                                        have hSpAl : checkMemSPAligned instT (MachineRegs.ofState s) = true := by
                                                                          rcases arm64GprLoc?_eq_gpr hRnGpr with ⟨idx, _, hRnEq', _⟩
                                                                          dsimp only [instT]; rw [hRnEq']; rfl
                                                                        have hEvW : evalMemWrite? pc instT (MachineRegs.ofState s) =
                                                                            some (ea, newBs, pc + 4#64, MachineRegs.ofState s) := by
                                                                          simp only [instT, evalMemWrite?, evalAddrModePure, applyAddrWritebackPure, ea, newBs]
                                                                        have hEffW : evalMemWriteEff? instT (MachineRegs.ofState s) =
                                                                            some [.memWrite ea sz.bytes] := by
                                                                          simp only [instT, evalMemWriteEff?, evalAddrModePure, ea]
                                                                        have hEffCt : AsmCore.ctTrace? ([.memWrite ea sz.bytes] : List (AsmCore.Effect RegWidth)) =
                                                                            some [.memWrite ea sz.bytes] := rfl
                                                                        have hStepMem := arm64_step_mem_write_wp_opt useTpidr .erased
                                                                          (onExit := fun out _ => onExit out) (pc := pc) (nextPc := pc + 4#64)
                                                                          (ea := ea) (insn := instT) (s := s) (rb' := MachineRegs.ofState s)
                                                                          (newBs := newBs) (tr := tr) (effs := [.memWrite ea sz.bytes])
                                                                          hSpAl hEvW hEffW hEffCt
                                                                        simp only [arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased] at hStepMem
                                                                        let s' := arm64ApplyRegs (MachineRegs.ofState s) s
                                                                        let FrameR :=
                                                                          l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                                                                          PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                                                          retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                                                                          F ∗
                                                                          (ptsTo ea .full newBs -∗
                                                                            wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                                              (fun out _ => onExit out) opsRest envFin k)
                                                                        refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt useTpidr) (pc1 := pc + 4#64)
                                                                          (mid := (arm64StateOwnOpt useTpidr s' ∗ emp ∗ ptsTo ea .full newBs) ∗ FrameR) ?_ ?_
                                                                        · refine Entails.trans
                                                                            (Q := (arm64ModeCtx .erased ∗ emp ∗ arm64DecodedAt pc instT ∗ emp ∗
                                                                                arm64StateOwnOpt useTpidr s ∗ emp ∗ wpWritable arm64V4Arch.logic ea newBs.length) ∗ FrameR)
                                                                            (by dsimp only [FrameR]; sep_perm) ?_
                                                                          exact L0Machine.wpAtEffAt_frame (arm64L0MachineOpt useTpidr) FrameR hStepMem
                                                                        · have hUpd := arm64_noWrite_l1StepRel (useTpidr := useTpidr) (cc := cc) (fs := fs) (st := st)
                                                                            (tp := tp) (env := env) (env' := envFin)
                                                                            (tr' := tr ++ (.pc pc :: [.memWrite ea sz.bytes]))
                                                                            (s := s) (shiftN := shiftN) hMatch hSpEq hTlsEq hEnvShift
                                                                          have hWand : ((ptsTo ea .full newBs -∗
                                                                              wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                                                (fun out _ => onExit out) opsRest envFin k) ∗ ptsTo ea .full newBs) ⊢
                                                                              wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                                                (fun out _ => onExit out) opsRest envFin k := sepImp_mp _ _
                                                                          refine Entails.trans ?_ (by rw [arm64L0MachineOpt_wpAtEff_eq]; exact hCont s' envFin (tr ++ (.pc pc :: [.memWrite ea sz.bytes])))
                                                                          rw [hSt'Eq]
                                                                          refine Entails.trans
                                                                            (Q := l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                                                                              (arm64StateOwnOpt useTpidr s' ∗
                                                                                PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                                                                retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s) ∗
                                                                              F ∗
                                                                              ((ptsTo ea .full newBs -∗
                                                                                wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                                                                  (fun out _ => onExit out) opsRest envFin k) ∗ ptsTo ea .full newBs))
                                                                            (by dsimp only [FrameR]; sep_perm) ?_
                                                                          exact sepConj_mono_right _ (sepConj_mono hUpd (sepConj_mono_right _ hWand))
                                                                      -- Case split on `rt`
                                                                      cases rt with
                                                                      | sp => simp at hChk
                                                                      | xzr =>
                                                                          cases hPref : matchArm64OpPrefix [.pure (.const (arm64MemWidthToW sz) 0) [], .store (arm64MemWidthToMemW sz) 1 0] tailOps with
                                                                          | none => simp only [hPref] at hChk; cases hChk
                                                                          | some rest5 =>
                                                                              simp only [hPref, Option.some.injEq, Prod.mk.injEq] at hChk
                                                                              rcases hChk with ⟨hSt'Eq, rfl⟩
                                                                              have hTailEq := matchArm64OpPrefix_sound hPref
                                                                              let ea := (MachineRegs.ofState s).readReg64 rn + (targetAddr &&& 0xfff#64)
                                                                              let envFin := [Val.int (arm64MemWidthToW sz) 0, Val.int .w64 ea,
                                                                                Val.int .w64 (targetAddr &&& 0xfff#64), Val.int .w64 0xfff#64, Val.int .w64 targetAddr] ++ env
                                                                              refine hFinishStore 5 envFin hSt'Eq.symm (fun _ => rfl) fun _ => ?_
                                                                              rw [hTailEq]
                                                                              have hEnc : encodeMemSizedPure sz ((MachineRegs.ofState s).readReg64 .xzr) =
                                                                                  Val.encodeLE (arm64MemWidthToMemW sz) (.int (arm64MemWidthToW sz) 0) :=
                                                                                encodeMemSizedPure_zero_eq_encodeLE sz
                                                                              have hLenW : (encodeMemSizedPure sz ((MachineRegs.ofState s).readReg64 .xzr)).length =
                                                                                  (arm64MemWidthToMemW sz).bytes := by
                                                                                rw [length_encodeMemSizedPure, arm64MemWidth_bytes_eq]
                                                                              simp only [List.cons_append, List.nil_append, wpOps, wpOp,
                                                                                evalCorePureOp, envGet_cons_zero, envGet_cons_succ, 
                                                                                arm64V4Arch_emitLeak_erased, v4_sepConj, v4_sepImp,
                                                                                v4_ptsTo, emp_sepConj, ← hEnc, ← hLenW]
                                                                              rfl
                                                                      | gpr idx =>
                                                                          cases hRtGpr : arm64GprLoc? (.gpr idx) with
                                                                          | none => simp only [hRtGpr] at hChk; cases hChk
                                                                          | some rtLoc =>
                                                                              simp only [hRtGpr] at hChk
                                                                              cases hRtLu : arm64Lookup st.locMap rtLoc with
                                                                              | none => simp only [hRtLu] at hChk; cases hChk
                                                                              | some rtVar =>
                                                                                  simp only [hRtLu] at hChk
                                                                                  have hNarrowStore : ∀ (hNotX64 : sz ≠ .X64)
                                                                                      (hChkN : (match matchArm64OpPrefix
                                                                                        [.pure (.trunc .w64 (arm64MemWidthToW sz)) [rtVar + 4],
                                                                                         .store (arm64MemWidthToMemW sz) 1 0] tailOps with
                                                                                        | none => none
                                                                                        | some opsRest => some ({ st with locMap := LocMap.shift st.locMap 5 }, opsRest)) =
                                                                                        some (st', opsRest)),
                                                                                      (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                                                                                        L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                                                                                          st.locMap st.savedMap st.retState env tr s ∗
                                                                                        F ∗
                                                                                        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                                                                          (.pure (.symAddr sym symAddend) [] ::
                                                                                           .pure (.const .w64 0xfff#64) [] ::
                                                                                           .pure (.bin .and .w64) [1, 0] ::
                                                                                           .pure (.bin .add .w64) [rnVar + 3, 0] :: tailOps) env k) ⊢
                                                                                      WpAtEff (fun out _ => onExit out) pc cont := by
                                                                                    intro _ hChkN
                                                                                    cases hPref : matchArm64OpPrefix
                                                                                        [.pure (.trunc .w64 (arm64MemWidthToW sz)) [rtVar + 4],
                                                                                         .store (arm64MemWidthToMemW sz) 1 0] tailOps with
                                                                                    | none => simp only [hPref] at hChkN; cases hChkN
                                                                                    | some rest5 =>
                                                                                        simp only [hPref, Option.some.injEq, Prod.mk.injEq] at hChkN
                                                                                        rcases hChkN with ⟨hSt'Eq, rfl⟩
                                                                                        have hTailEq := matchArm64OpPrefix_sound hPref
                                                                                        let ea := (MachineRegs.ofState s).readReg64 rn + (targetAddr &&& 0xfff#64)
                                                                                        let env4 := [Val.int .w64 ea, Val.int .w64 (targetAddr &&& 0xfff#64),
                                                                                          Val.int .w64 0xfff#64, Val.int .w64 targetAddr] ++ env
                                                                                        let truncVal := Val.int (arm64MemWidthToW sz)
                                                                                          ((envGet env rtVar).as64.truncate (arm64MemWidthToW sz).bits)
                                                                                        let envFin := truncVal :: env4
                                                                                        refine hFinishStore 5 envFin hSt'Eq.symm (fun _ => rfl) fun hMatch => ?_
                                                                                        rw [hTailEq]
                                                                                        have hRtEq : (MachineRegs.ofState s).readReg64 (.gpr idx) = (envGet env rtVar).as64 :=
                                                                                          arm64_readReg64_of_gprLoc hRtGpr hMatch hRtLu
                                                                                        have hEnc : encodeMemSizedPure sz ((MachineRegs.ofState s).readReg64 (.gpr idx)) =
                                                                                            Val.encodeLE (arm64MemWidthToMemW sz) truncVal := by
                                                                                          rw [hRtEq]; exact encodeMemSizedPure_eq_encodeLE sz _
                                                                                        have hLenW : (encodeMemSizedPure sz ((MachineRegs.ofState s).readReg64 (.gpr idx))).length =
                                                                                            (arm64MemWidthToMemW sz).bytes := by
                                                                                          rw [length_encodeMemSizedPure, arm64MemWidth_bytes_eq]
                                                                                        dsimp only [truncVal] at hEnc
                                                                                        simp only [List.cons_append, List.nil_append, wpOps, wpOp,
                                                                                          evalCorePureOp, val_asInt_w64_eq_as64, envGetList, List.map,
                                                                                          envGet_cons_zero, envGet_cons_succ, argAt, arm64V4Arch_emitLeak_erased,
                                                                                          v4_sepConj, v4_sepImp, v4_ptsTo, emp_sepConj, ← hEnc, ← hLenW]
                                                                                        rfl
                                                                                  cases sz with
                                                                                  | X64 =>
                                                                                      cases hPref : matchArm64OpPrefix [.store .w64 0 (rtVar + 4)] tailOps with
                                                                                      | none => simp only [hPref] at hChk; cases hChk
                                                                                      | some rest5 =>
                                                                                          simp only [hPref, Option.some.injEq, Prod.mk.injEq] at hChk
                                                                                          rcases hChk with ⟨hSt'Eq, rfl⟩
                                                                                          have hTailEq := matchArm64OpPrefix_sound hPref
                                                                                          let ea := (MachineRegs.ofState s).readReg64 rn + (targetAddr &&& 0xfff#64)
                                                                                          let envFin := [Val.int .w64 ea, Val.int .w64 (targetAddr &&& 0xfff#64),
                                                                                            Val.int .w64 0xfff#64, Val.int .w64 targetAddr] ++ env
                                                                                          refine hFinishStore 4 envFin hSt'Eq.symm (fun _ => rfl) fun hMatch => ?_
                                                                                          rw [hTailEq]
                                                                                          have hValEq : envGet env rtVar = .int .w64 ((MachineRegs.ofState s).readReg64 (.gpr idx)) := by
                                                                                            rcases arm64GprLoc?_eq_gpr hRtGpr with ⟨idx', hlt, hRegEq, rfl⟩
                                                                                            cases hRegEq
                                                                                            have hBit : BitVec.ofNat 5 idx.toNat = idx := by
                                                                                              apply BitVec.eq_of_toNat_eq; simp
                                                                                            have hidx : idx ≠ 31#5 := by
                                                                                              intro h; subst h; simp at hlt
                                                                                            have hR := hMatch (.x ⟨idx.toNat, hlt⟩) rtVar hRtLu
                                                                                            rw [← Arm64Loc.readMachineRegs_ofState s] at hR
                                                                                            simpa [Arm64Loc.readMachineRegs, MachineRegs.readReg64, hBit, hidx] using hR.symm
                                                                                          have hEnc : encodeMemSizedPure .X64 ((MachineRegs.ofState s).readReg64 (.gpr idx)) =
                                                                                              Val.encodeLE .w64 (envGet env rtVar) := by
                                                                                            rw [hValEq]; rfl
                                                                                          have hLenW : (encodeMemSizedPure .X64 ((MachineRegs.ofState s).readReg64 (.gpr idx))).length =
                                                                                              MemW.w64.bytes :=
                                                                                            length_encodeMemSizedPure .X64 _
                                                                                          simp only [List.cons_append, List.nil_append, wpOps, wpOp,
                                                                                            envGet_cons_zero, envGet_cons_succ, 
                                                                                            arm64V4Arch_emitLeak_erased, v4_sepConj, v4_sepImp, v4_ptsTo,
                                                                                            emp_sepConj, ← hEnc, ← hLenW]
                                                                                          rfl
                                                                                  | B8 => exact hNarrowStore (by decide) hChk
                                                                                  | H16 => exact hNarrowStore (by decide) hChk
                                                                                  | W32 => exact hNarrowStore (by decide) hChk
            | _ => simp at hChk
          | _ => simp at hChk

end -- public section

private theorem matchArm64OpPrefix_ops_sub :
    ∀ {pref ops rest : List Op},
      matchArm64OpPrefix pref ops = some rest → ∀ o ∈ rest, o ∈ ops
  | [], _, _, h, o, ho => by simp only [matchArm64OpPrefix, Option.some.injEq] at h; rw [h]; exact ho
  | _ :: _, [], _, h, _, _ => by simp [matchArm64OpPrefix] at h
  | _ :: es, _ :: os, rest, h, o, ho => by
      simp only [matchArm64OpPrefix] at h
      split at h
      · exact List.mem_cons_of_mem _ (matchArm64OpPrefix_ops_sub h o ho)
      · cases h

private theorem bindMissingSvcArgs_ops_sub :
    ∀ {ls : List Arm64Loc} {lm lm' : LocMap Arm64Loc} {n n' : Nat} {ops rest : List Op},
      bindMissingSvcArgs ls lm n ops = some (lm', n', rest) → ∀ o ∈ rest, o ∈ ops
  | [], _, _, _, _, _, _, h, o, ho => by
      simp only [bindMissingSvcArgs, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, _, rfl⟩; exact ho
  | l :: ls, lm, lm', n, n', ops, rest, h, o, ho => by
      simp only [bindMissingSvcArgs] at h
      cases hLu : arm64Lookup lm l with
      | some _ => simp only [hLu] at h; exact bindMissingSvcArgs_ops_sub h o ho
      | none =>
          simp only [hLu] at h
          cases ops with
          | nil => cases h
          | cons op os =>
              cases op with
              | undef ty =>
                  cases ty with
                  | int w =>
                      cases w with
                      | w64 => exact List.mem_cons_of_mem _ (bindMissingSvcArgs_ops_sub h o ho)
                      | w8 | w16 | w32 => cases h
                  | bool | v128 => cases h
              | _ => cases h

public section

theorem checkArm64AtomSvc_ops_sub {cc : CallConv Arm64Loc} {insn : Instr}
    {st st' : Arm64StepState} {ops rest : List Op}
    (h : checkArm64AtomSvc cc insn st ops = some (st', rest)) :
    ∀ o ∈ rest, o ∈ ops := by
  cases insn with
  | system isBrk imm =>
      cases isBrk with
      | true => simp [checkArm64AtomSvc] at h
      | false =>
          dsimp only [checkArm64AtomSvc] at h
          split at h
          · rename_i hEq
            have hFallback :
                (match bindMissingSvcArgs arm64SyscallArgLocs st.locMap 0 ops with
                 | none => none
                 | some (lmB, nB, opsB) =>
                     match opsB with
                     | .syscall nr args :: os =>
                         if checkArm64SvcNoExitInsn cc (.system false imm)
                             { st with locMap := lmB }
                             { st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift lmB 1) Arm64Loc.x0 0 }
                             [.syscall nr args] then
                           some ({ st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap (nB + 1)) Arm64Loc.x0 0 }, os)
                         else none
                     | _ => none) = some (st', rest) →
                ∀ o ∈ rest, o ∈ ops := by
              intro hF
              cases hB : bindMissingSvcArgs arm64SyscallArgLocs st.locMap 0 ops with
              | none => rw [hB] at hF; cases hF
              | some bRes =>
                  rcases bRes with ⟨lmB, nB, opsB⟩
                  rw [hB] at hF
                  cases opsB with
                  | nil => cases hF
                  | cons op os =>
                      cases op with
                      | syscall nr args =>
                          dsimp only at hF
                          split at hF
                          · simp only [Option.some.injEq, Prod.mk.injEq] at hF
                            rcases hF with ⟨_, rfl⟩
                            intro o ho
                            exact bindMissingSvcArgs_ops_sub hB o (List.mem_cons_of_mem _ ho)
                          · cases hF
                      | _ => cases hF
            cases ops with
            | nil => exact hFallback h
            | cons opHead opsTail =>
                cases opHead with
                | syscall nr args =>
                    dsimp only at h
                    split at h
                    · simp only [Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨_, rfl⟩
                      intro o ho; exact List.mem_cons_of_mem _ ho
                    · cases h
                | _ =>
                    exact hFallback h
          · cases h
  | _ => simp [checkArm64AtomSvc] at h

theorem checkArm64AtomStandaloneReloc_ops_sub {atom : CodeAtom} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {off : Nat} {r : RelocSite}
    {st st' : Arm64StepState} {ops rest : List Op}
    (h : checkArm64AtomStandaloneReloc atom cc hints off r st ops = some (st', rest)) :
    ∀ o ∈ rest, o ∈ ops := by
  unfold checkArm64AtomStandaloneReloc at h
  cases ops with
  | nil => cases h
  | cons op0 opsTail =>
      cases op0 with
      | pure pop0 args0 =>
          cases pop0 with
          | symAddr sym symAddend =>
              cases args0 with
              | cons _ _ => cases h
              | nil =>
                  dsimp only at h
                  cases hFind : hints.dataRefs.find? (fun d =>
                      (d.sym == sym) && (d.symAddend == symAddend) &&
                      (d.target == r.target) && (d.addend == r.addend)) with
                  | none => rw [hFind] at h; cases h
                  | some _ =>
                      rw [hFind] at h; dsimp only at h
                      cases hOps : standaloneRelocOps? atom cc off r sym symAddend st with
                      | none => rw [hOps] at h; cases h
                      | some pOps =>
                          rcases pOps with ⟨expected, st1⟩
                          rw [hOps] at h; dsimp only at h
                          cases hStrip : stripArm64OpsPrefix expected (.pure (.symAddr sym symAddend) [] :: opsTail) with
                          | none => rw [hStrip] at h; cases h
                          | some rest1 =>
                              rw [hStrip] at h
                              simp only [Option.some.injEq, Prod.mk.injEq] at h
                              rcases h with ⟨_, rfl⟩
                              have hEq := stripArm64OpsPrefix_sound hStrip
                              intro o ho
                              rw [hEq]
                              exact List.mem_append_right _ ho
          | _ => cases h
      | _ => cases h

theorem checkArm64AtomSingleAdrp_ops_sub {atom : CodeAtom} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {off : Nat} {st st' : Arm64StepState} {ops rest : List Op}
    (h : checkArm64AtomSingleAdrp atom cc hints off st ops = some (st', rest)) :
    ∀ o ∈ rest, o ∈ ops := by
  unfold checkArm64AtomSingleAdrp at h
  cases hRel : relocSiteAt atom.relocs off with
  | none => simp [hRel] at h
  | some r =>
      simp only [hRel] at h
      split at h
      · cases hM : matchSingleAdrpOps? ops with
        | none => simp [hM] at h
        | some res =>
            rcases res with ⟨sym, symAddend, opsRest⟩
            simp only [hM] at h
            have hEq := matchSingleAdrpOps?_eq_some.mp hM
            subst hEq
            all_goals repeat ((try dsimp only at h); split at h <;> try ((try dsimp only at h); contradiction))
            all_goals repeat ((try dsimp only at h); split at h <;> try ((try dsimp only at h); contradiction))
            all_goals
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨_, rfl⟩
              intro o ho; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ho))
      · cases h

theorem checkArm64AtomSingleAddLo12_ops_sub {atom : CodeAtom} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {off : Nat} {st st' : Arm64StepState} {ops rest : List Op}
    (h : checkArm64AtomSingleAddLo12 atom cc hints off st ops = some (st', rest)) :
    ∀ o ∈ rest, o ∈ ops := by
  unfold checkArm64AtomSingleAddLo12 at h
  cases hM : matchLo12AddOps? ops with
  | none => repeat (split at h <;> try (simp [hM] at h))
  | some res =>
      rcases res with ⟨sym, symAddend, lhsV, opsRest⟩
      have hEq := matchLo12AddOps?_eq_some.mp hM
      subst hEq
      simp only [hM] at h
      repeat ((try dsimp only at h); split at h <;> try ((try dsimp only at h); contradiction))
      try dsimp only at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      intro o ho
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ho)))

theorem checkArm64AtomAdrpGot_ops_sub {atom : CodeAtom} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {off : Nat} {st st' : Arm64StepState} {ops rest : List Op}
    (h : checkArm64AtomAdrpGot atom cc hints off st ops = some (st', rest)) :
    ∀ o ∈ rest, o ∈ ops := by
  unfold checkArm64AtomAdrpGot at h
  repeat ((try dsimp only at h); split at h <;> try ((try dsimp only at h); contradiction))
  try dsimp only at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨_, rfl⟩
  intro o ho; exact List.mem_cons_of_mem _ ho

theorem checkArm64AtomGotLdr_ops_sub {atom : CodeAtom} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {off : Nat} {st st' : Arm64StepState} {ops rest : List Op}
    (h : checkArm64AtomGotLdr atom cc hints off st ops = some (st', rest)) :
    ∀ o ∈ rest, o ∈ ops := by
  unfold checkArm64AtomGotLdr at h
  cases hM : matchGotLdrOps? ops with
  | none => repeat (split at h <;> try (simp [hM] at h))
  | some res =>
      rcases res with ⟨pageSym, lhsV, targetSym, opsRest⟩
      have hEq := matchGotLdrOps?_eq_some.mp hM
      subst hEq
      simp only [hM] at h
      repeat ((try dsimp only at h); split at h <;> try ((try dsimp only at h); contradiction))
      try dsimp only at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      intro o ho
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ho)))

theorem checkArm64AtomLdstLo12_ops_sub {atom : CodeAtom} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {off : Nat} {st st' : Arm64StepState} {ops rest : List Op}
    (h : checkArm64AtomLdstLo12 atom cc hints off st ops = some (st', rest)) :
    ∀ o ∈ rest, o ∈ ops := by
  unfold checkArm64AtomLdstLo12 at h
  cases hRel : relocSiteAt atom.relocs off with
  | none => simp [hRel] at h
  | some r =>
    simp only [hRel] at h
    cases hSc : lo12RelocScale? r.kind with
    | none => simp [hSc] at h
    | some scale =>
      simp only [hSc] at h
      split at h
      · cases h
      · cases hDec : decodeLo12MemWord? scale (word32OfBytesLE atom.bytes off) 0#64 with
        | none => simp [hDec] at h
        | some inst0 =>
          simp only [hDec] at h
          cases inst0 with
          | ldr rw sz signed rt addr0 =>
            cases addr0 with
            | Offset rn imm0 =>
              dsimp only at h
              cases hM : matchLo12LoadOps? ops with
              | none => repeat (split at h <;> try (simp [hM] at h))
              | some res =>
                  rcases res with ⟨sym, symAddend, lhsV, mw, tailOps⟩
                  have hEq := matchLo12LoadOps?_eq_some.mp hM
                  subst hEq
                  simp only [hM] at h
                  repeat ((try dsimp only at h); split at h <;> try ((try dsimp only at h); contradiction))
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨_, rfl⟩
                  intro o ho
                  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (matchArm64OpPrefix_ops_sub ‹matchArm64OpPrefix _ _ = some _› o ho)))))
            | _ => cases h
          | str sz rt addr0 =>
            cases addr0 with
            | Offset rn imm0 =>
              dsimp only at h
              cases hM : matchLo12AddOps? ops with
              | none => repeat (split at h <;> try (simp [hM] at h))
              | some res =>
                  rcases res with ⟨sym, symAddend, lhsV, tailOps⟩
                  have hEq := matchLo12AddOps?_eq_some.mp hM
                  subst hEq
                  simp only [hM] at h
                  all_goals repeat ((try dsimp only at h); split at h <;> try ((try dsimp only at h); contradiction))
                  all_goals repeat ((try dsimp only at h); split at h <;> try ((try dsimp only at h); contradiction))
                  all_goals repeat ((try dsimp only at h); split at h <;> try ((try dsimp only at h); contradiction))
                  all_goals
                    try dsimp only at h
                    simp only [Option.some.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨_, rfl⟩
                    intro o ho
                    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                        (matchArm64OpPrefix_ops_sub ‹matchArm64OpPrefix _ _ = some _› o ho))))
            | _ => cases h
          | _ => cases h

end -- public section

private theorem pure_sepAnd_to_sepConj {φ : Prop} {Q : SepProp} :
    (⌜φ⌝ ∧ₛ Q) ⊢ (⌜φ⌝ ∗ Q) :=
  Entails.of_eq (pers_and_eq_sepConj ⌜φ⌝ Q)

public section

theorem checkTermD64Spills_ret {blocks : List Arm64AtomBlockHint}
    {d64Spills : List (Arm64Loc × Int)} {retVars : List VarId}
    (hChk : checkTermD64Spills blocks d64Spills (.ret retVars) = true) :
    d64Spills = [] := by
  simp only [checkTermD64Spills, List.isEmpty_iff] at hChk; exact hChk

end -- public section

private theorem checkTermD64Spills_tailCall {blocks : List Arm64AtomBlockHint}
    {d64Spills : List (Arm64Loc × Int)} {sym : SymId} {ccId : CallConvId} {argVars : List VarId}
    (hChk : checkTermD64Spills blocks d64Spills (.tailCall sym ccId argVars) = true) :
    d64Spills = [] := by
  simp only [checkTermD64Spills, List.isEmpty_iff] at hChk; exact hChk

private theorem checkTermD64Spills_tailCallInd {blocks : List Arm64AtomBlockHint}
    {d64Spills : List (Arm64Loc × Int)} {fnPtr : VarId} {ccId : CallConvId} {argVars : List VarId}
    (hChk : checkTermD64Spills blocks d64Spills (.tailCallInd fnPtr ccId argVars) = true) :
    d64Spills = [] := by
  simp only [checkTermD64Spills, List.isEmpty_iff] at hChk; exact hChk

public section

theorem arm64_noSyscall_of_noTls (op : Op) (h : opUsesTlsBase op = false) :
    opUsesSyscall op = false := by
  cases op <;> simp [opUsesTlsBase, opUsesSyscall] at h ⊢

theorem arm64_noSvc_of_all_noSyscall {cc : CallConv Arm64Loc} {insn : Instr}
    {st st' : Arm64StepState} {remOps opsRest : List Op}
    (hChk : checkArm64AtomSvc cc insn st remOps = some (st', opsRest))
    (hAll : remOps.all (fun op => !opUsesSyscall op) = true) : False := by
  have hNoSys : ∀ o ∈ remOps, opUsesSyscall o = false := by
    intro o ho
    have h := List.all_eq_true.mp hAll o ho
    simpa using h
  have hBindAbsurd : ∀ ops : List Op, (∀ o ∈ ops, opUsesSyscall o = false) →
      (match bindMissingSvcArgs arm64SyscallArgLocs st.locMap 0 ops with
       | none => none
       | some (lmBind, nBound, opsAfterBind) =>
           match opsAfterBind with
           | .syscall nrVar sysArgs :: opsRest' =>
               let stBind := { st with locMap := lmBind }
               let stBindNext :=
                 { st with
                   locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift lmBind 1) Arm64Loc.x0 0 }
               if checkArm64SvcNoExitInsn cc (.system false 0#16) stBind stBindNext [.syscall nrVar sysArgs] then
                 some ({ st with
                   locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap (nBound + 1)) Arm64Loc.x0 0 },
                   opsRest')
               else none
           | _ => none) = some (st', opsRest) → False := by
    intro ops hOps hM
    cases hB : bindMissingSvcArgs arm64SyscallArgLocs st.locMap 0 ops with
    | none => simp only [hB] at hM; cases hM
    | some res =>
        rcases res with ⟨lmB, nB, opsB⟩
        simp only [hB] at hM
        cases opsB with
        | nil => cases hM
        | cons opB restB =>
            cases opB with
            | syscall nr args =>
                have hMem := bindMissingSvcArgs_ops_sub hB (.syscall nr args) List.mem_cons_self
                have h := hOps (.syscall nr args) hMem
                simp [opUsesSyscall] at h
            | _ => cases hM
  cases insn with
  | system isHvc imm =>
      cases isHvc with
      | true => simp [checkArm64AtomSvc] at hChk
      | false =>
          by_cases hImm : imm = 0#16
          · subst hImm
            simp only [checkArm64AtomSvc] at hChk
            cases remOps with
            | nil => exact hBindAbsurd [] hNoSys hChk
            | cons op rest =>
                cases op with
                | syscall nr args =>
                    have h := hNoSys (.syscall nr args) List.mem_cons_self
                    simp [opUsesSyscall] at h
                | _ => exact hBindAbsurd _ hNoSys hChk
          · simp [checkArm64AtomSvc, hImm] at hChk
  | _ => simp [checkArm64AtomSvc] at hChk

theorem arm64_noTls_of_checkInsn {cc : CallConv Arm64Loc} {pc : BitVec 64}
    {rt : Reg} {st st' : Arm64StepState} {ops : List Op}
    (hChk : checkArm64Insn .erased cc pc (.sysReg true 0x5e82#15 rt) st ops = some st')
    (hNoTls : ops.all (fun op => !opUsesTlsBase op) = true) :
    ops = [] ∧ arm64IsZr rt = true ∧ st' = st := by
  unfold checkArm64Insn at hChk
  have hAlu : checkArm64AluInsn .erased cc (.sysReg true 0x5e82#15 rt) st ops = some st' := by
    cases hA : checkArm64AluInsn .erased cc (.sysReg true 0x5e82#15 rt) st ops with
    | some s1 => rw [hA] at hChk; exact hChk
    | none => rw [hA] at hChk; simp [checkArm64FlagsInsn, checkArm64MemInsn, checkArm64SimdMemInsn] at hChk
  simp only [checkArm64AluInsn, arm64AluGprCheck] at hAlu
  by_cases hz : arm64IsZr rt = true
  · simp only [hz, ↓reduceIte] at hAlu
    split at hAlu
    · rename_i hEmpty
      have hNil : ops = [] := by cases ops <;> simp at hEmpty ⊢
      injection hAlu with hStEq
      exact ⟨hNil, hz, hStEq.symm⟩
    · cases hAlu
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hAlu
    cases hGpr : arm64GprLoc? rt with
    | none => simp [hGpr] at hAlu
    | some dst =>
        simp only [hGpr] at hAlu
        split at hAlu
        · split at hAlu
          · rename_i hOpsEq
            have hEq := (arm64OpsEq_iff _ _).mp hOpsEq
            subst hEq
            simp [opUsesTlsBase] at hNoTls
          · cases hAlu
        · cases hAlu

theorem checkArm64AtomGotPair_ops_sub {atom : CodeAtom} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {off : Nat} {st st' : Arm64StepState} {ops rest : List Op}
    (h : checkArm64AtomGotPair atom cc hints off st ops = some (st', rest)) :
    ∀ o ∈ rest, o ∈ ops := by
  unfold checkArm64AtomGotPair at h
  repeat ((try dsimp only at h); split at h <;> try ((try dsimp only at h); contradiction))
  try dsimp only at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨_, rfl⟩
  intro o ho
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ho)

theorem checkArm64AtomLdstLo12Ext_ops_sub {atom : CodeAtom} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {off : Nat} {st st' : Arm64StepState} {ops rest : List Op}
    (h : checkArm64AtomLdstLo12Ext atom cc hints off st ops = some (st', rest)) :
    ∀ o ∈ rest, o ∈ ops := by
  cases ops with
  | nil => simp [checkArm64AtomLdstLo12Ext] at h
  | cons op0 rest0 =>
    cases op0 with
    | pure pop args =>
      cases pop with
      | symAddr sym symAddend =>
        cases args with
        | cons _ _ => simp [checkArm64AtomLdstLo12Ext] at h
        | nil =>
          simp only [checkArm64AtomLdstLo12Ext] at h
          cases hRel : relocSiteAt atom.relocs off with
          | none => simp only [hRel] at h; cases h
          | some r =>
              simp only [hRel] at h
              split at h
              · cases hM :
                  (if r.kind == .ld64GotLo12Nc then
                    hints.gotPairs.any fun g =>
                      (g.sym == sym) && (g.symAddend == symAddend) &&
                      (g.target == r.target) && (g.addend == r.addend)
                  else
                    matchAtomDataOrSymRef hints sym symAddend r.target r.addend) with
                | false => simp only [hM, Bool.false_eq_true, ↓reduceIte] at h; cases h
                | true =>
                  simp only [hM, ↓reduceIte] at h
                  cases hT : ldstLo12DecodeTemplate r.kind (word32OfBytesLE atom.bytes off) 0#64 with
                  | none => simp only [hT] at h; cases h
                  | some tmpl =>
                      simp only [hT] at h
                      cases hGpr : arm64GprLoc? (Reg.fromSPBits ((word32OfBytesLE atom.bytes off).extractLsb' 5 5)) with
                      | none => simp only [hGpr] at h; cases h
                      | some rnLoc =>
                          simp only [hGpr] at h
                          cases hLu : arm64Lookup st.locMap rnLoc with
                          | none => simp only [hLu] at h; cases h
                          | some rnVar =>
                              simp only [hLu] at h
                              cases hTail : ldstLo12TailCheck cc st tmpl with
                              | none => simp only [hTail] at h; cases h
                              | some pair =>
                                  rcases pair with ⟨tailOps, st1⟩
                                  simp only [hTail, Option.map_eq_some_iff, Prod.mk.injEq] at h
                                  rcases h with ⟨opsRest, hMatch, _, rfl⟩
                                  have hEq := atomMatchOpsPrefix_sound hMatch
                                  intro o ho
                                  apply List.mem_cons_of_mem
                                  rw [hEq]
                                  exact List.mem_append_right _ ho
              · cases h
      | _ => simp [checkArm64AtomLdstLo12Ext] at h
    | _ => simp [checkArm64AtomLdstLo12Ext] at h

theorem checkArm64AtomMrsTpidr_step
    {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {pc : BitVec 64} {rt : Reg}
    {st st' : Arm64StepState} {ops : List Op}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {dqTp : Dfrac} {tp : BitVec 64}
    {fs : FrameState Arm64Loc} {env : List Val}
    {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hCodeAt : ctx ⊢ arm64DecodedAt pc (.sysReg true 0x5e82#15 rt))
    (hChk : checkArm64Insn .erased cc pc (.sysReg true 0x5e82#15 rt) st ops = some st')
    (hCont : ∀ (s' : _root_.Arm64.State) (env' : List Val),
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr s' ∗
        tpidrOwn dqTp tp ∗
        k env') ⊢
      WpAtEff (fun out _ => onExit out) (pc + 4#64) cont) :
    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      tpidrOwn dqTp tp ∗
      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out) ops env k) ⊢
    WpAtEff (fun out _ => onExit out) pc cont := by
  unfold checkArm64Insn at hChk
  have hAlu : checkArm64AluInsn .erased cc (.sysReg true 0x5e82#15 rt) st ops = some st' := by
    cases hA : checkArm64AluInsn .erased cc (.sysReg true 0x5e82#15 rt) st ops with
    | some s1 => rw [hA] at hChk; exact hChk
    | none => rw [hA] at hChk; simp [checkArm64FlagsInsn, checkArm64MemInsn, checkArm64SimdMemInsn] at hChk
  simp only [checkArm64AluInsn, arm64AluGprCheck] at hAlu
  haveI : SepPersistent (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx)) :=
    l1Ctx_pers (arm64L0MachineOpt false) .erased (effErased ∗ ctx)
  have hCtxDup : l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ⊢
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗ effErased ∗ arm64DecodedAt pc (.sysReg true 0x5e82#15 rt)) := by
    have hED : l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ⊢
        (effErased ∗ arm64DecodedAt pc (.sysReg true 0x5e82#15 rt)) := by
      simp only [l1Ctx, v4_sepConj, v4_pers]
      exact Entails.trans (sepConj_elim_left _ _)
        (Entails.trans (pers_elim _) (sepConj_mono_right _ hCodeAt))
    exact Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ hED)
  by_cases hz : arm64IsZr rt = true
  · simp only [hz, ↓reduceIte] at hAlu
    split at hAlu
    · rename_i hEmpty
      have hNil : ops = [] := by cases ops <;> simp at hEmpty ⊢
      subst hNil
      injection hAlu with hStEq; subst hStEq
      simp only [wpOps]
      refine Entails.trans (sepConj_mono_left _ hCtxDup) ?_
      simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
        arm64L0MachineOpt_leakRes_erased, arm64StateOwnOpt, arm64TpidrOwnOpt,
        Bool.false_eq_true, ↓reduceIte, sepConj_emp, v4_sepConj, v4_pure]
      refine Entails.trans (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
          s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗ _) (by sep_perm) ?_
      refine pure_sepConj_elim_left fun hP => ?_
      have hWr : (MachineRegs.ofState s).writeReg64 rt tp = MachineRegs.ofState s :=
        arm64_writeReg64_isZr_eq (MachineRegs.ofState s) hz tp
      have hStep := arm64_step_mrs_tpidr_dfrac_wp (onExit := onExit) (pc := pc) (rt := rt)
        (dqTp := dqTp) (tp := tp) (rb := MachineRegs.ofState s)
      rw [hWr] at hStep
      let Frame := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s ∗
        retAddrRes (arm64L0MachineOpt false) cc (fs.withSpOffset st.spOffset) st.retState s ∗
        k env
      refine Entails.trans (Q := (effErased ∗ arm64DecodedAt pc (.sysReg true 0x5e82#15 rt) ∗
          regsOwn (MachineRegs.ofState s) ∗ tpidrOwn dqTp tp) ∗ Frame) (by dsimp only [Frame]; sep_perm) ?_
      refine Entails.trans (sepConj_mono_left Frame hStep) ?_
      refine Entails.trans (wpAtEff_frame Frame) (Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_)
      refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_)) wpAtEff_bind
      refine Entails.trans (sepConj_elim_right _ _) ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hPcEq => ?_; subst hPcEq
      refine Entails.trans ?_ (hCont s env)
      simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
        arm64L0MachineOpt_leakRes_erased, arm64StateOwnOpt, arm64TpidrOwnOpt,
        Bool.false_eq_true, ↓reduceIte, sepConj_emp, v4_sepConj, v4_pure]
      refine Entails.trans (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
          (regsOwn (MachineRegs.ofState s) ∗
            PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s ∗
            retAddrRes (arm64L0MachineOpt false) cc (fs.withSpOffset st.spOffset) st.retState s) ∗
          tpidrOwn dqTp tp ∗ k env) (by dsimp only [Frame]; sep_perm) ?_
      exact sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hP (by sep_perm)))
    · cases hAlu
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hAlu
    cases hGpr : arm64GprLoc? rt with
    | none => simp [hGpr] at hAlu
    | some dst =>
        simp only [hGpr] at hAlu
        split at hAlu
        · rename_i hCond
          simp only [Bool.and_eq_true] at hCond
          have hClob : canClobberLoc cc st dst = true := by
            simp only [canClobberLoc, Bool.and_eq_true]
            exact ⟨hCond.1, by simpa using hCond.2⟩
          split at hAlu
          · rename_i hOpsEq
            have hEq := (arm64OpsEq_iff _ _).mp hOpsEq
            subst hEq
            injection hAlu with hStEq; subst hStEq
            simp only [wpOps, wpOp, evalCorePureOp, v4_tlsBase]
            refine Entails.trans (sepConj_mono_left _ hCtxDup) ?_
            simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
              arm64L0MachineOpt_leakRes_erased, arm64StateOwnOpt, arm64TpidrOwnOpt,
              Bool.false_eq_true, ↓reduceIte, sepConj_emp, v4_sepConj, v4_pure]
            refine Entails.trans (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗ _) (by sep_perm) ?_
            refine pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ => ?_
            have hGprW : checkGprWriteUpdate cc st rt (LocMap.shift st.locMap 1) 0 =
                some (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) dst 0) := by
              cases rt with
              | sp | xzr => simp [arm64GprLoc?] at hGpr
              | gpr idx => simp [checkGprWriteUpdate, hGpr, hClob]
            have hUp := l1StepRel_gprWrite_step (useTpidr := false) (fs := fs) (w := .W64) (val := tp)
              (pushed := [Val.int .w64 tp]) hMatch rfl rfl hGprW
            dsimp only at hUp
            rcases hUp with ⟨hMatch', hSp', hTls', hPres', hRet'⟩
            let s' := arm64ApplyRegs ((MachineRegs.ofState s).writeReg64 rt tp) s
            have hStep := arm64_step_mrs_tpidr_dfrac_wp (onExit := onExit) (pc := pc) (rt := rt)
              (dqTp := dqTp) (tp := tp) (rb := MachineRegs.ofState s)
            let Frame := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
              PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s ∗
              retAddrRes (arm64L0MachineOpt false) cc (fs.withSpOffset st.spOffset) st.retState s ∗
              k (Val.int .w64 tp :: env)
            refine Entails.trans (Q := (effErased ∗ arm64DecodedAt pc (.sysReg true 0x5e82#15 rt) ∗
                regsOwn (MachineRegs.ofState s) ∗ tpidrOwn dqTp tp) ∗ Frame) (by dsimp only [Frame]; sep_perm) ?_
            refine Entails.trans (sepConj_mono_left Frame hStep) ?_
            refine Entails.trans (wpAtEff_frame Frame) (Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_)
            refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_)) wpAtEff_bind
            refine Entails.trans (sepConj_elim_right _ _) ?_
            rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hPcEq => ?_; subst hPcEq
            refine Entails.trans ?_ (hCont s' (Val.int .w64 tp :: env))
            simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
              arm64L0MachineOpt_leakRes_erased, arm64StateOwnOpt, arm64TpidrOwnOpt,
              Bool.false_eq_true, ↓reduceIte, sepConj_emp, v4_sepConj, v4_pure]
            have hRb' : MachineRegs.ofState s' = (MachineRegs.ofState s).writeReg64 rt tp :=
              arm64ApplyRegs_ofState _ _
            have hS'Eq : s' = arm64ApplyRegs ((MachineRegs.ofState s).writeReg .W64 rt tp) s := rfl
            rw [hRb', hS'Eq, hPres', hRet']
            have hSp'2 : s'.sp = (fs.withSpOffset st.spOffset).currentSp := by rw [hS'Eq, hSp', hSpEq]
            have hTls'2 : s'.tpidrEl0 = tp := by rw [hS'Eq, hTls', hTlsEq]
            have hMatch'2 : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) dst 0)
                (Val.int .w64 tp :: env) s' := hMatch'
            refine Entails.trans
              (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                (regsOwn ((MachineRegs.ofState s).writeReg64 rt tp) ∗
                  PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt false) cc (fs.withSpOffset st.spOffset) st.retState s) ∗
                tpidrOwn dqTp tp ∗ k (Val.int .w64 tp :: env))
              (by dsimp only [Frame]; sep_perm) ?_
            exact sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hMatch'2, hSp'2, hTls'2⟩ (by sep_perm)))
          · cases hAlu
        · cases hAlu

end -- public section

private theorem step_atom_singleReloc_pure {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {r : RelocSite}
    {rb rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hrel : relocSiteAt atom.relocs off = some r)
    (hstand : isStandaloneRelocOffset atom off = true)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hstep : ∀ wElf : BitVec 32,
      singleRelocRealizesWord atom.id pl (pl.atomAddr atom.id + BitVec.ofNat 64 off) off
        (word32OfBytesLE atom.bytes off) wElf r = true →
      ∃ inst, _root_.Arm64.decode wElf = some inst ∧
        evalPureInstr? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb =
          some ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64, rb') ∧
        AtomSep.instrSupportedBy .baseline inst = true)
    (hcont : Reaches onExit ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64)
      (ctx ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ regsOwn rb ∗ R) post := by
  have hdup : (ctx ∗ regsOwn rb ∗ R) ⊢ (CodeAtomLoaded atom pl ∗ (ctx ∗ regsOwn rb ∗ R)) :=
    Entails.trans (sepConj_mono_left _ (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_left _ hctx)))
      (by sep_perm)
  refine Reaches.mono_pre (Entails.trans hdup (sepConj_mono_left _ (codeAtomLoaded_word_singleReloc hrel hstand halign_atom))) ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun wElf => ?_
  rw [sepConj_assoc]
  refine Reaches.pure_left fun ⟨hSingle, hPcAl⟩ => ?_
  have hSingleComp := (singleRelocRealizesWord_iff _ _ _ _ _ _ _).mpr hSingle
  rcases hstep wElf hSingleComp with ⟨inst, hdec, heval, hcpu⟩
  refine Reaches.mono_pre (by sep_perm)
    (Reaches.step_pure_in_ctx (sepConj_elim_left _ ctx) hPcAl hdec heval (hcpu := hcpu)
      (Reaches.mono_pre (sepConj_mono_left _ (sepConj_elim_right _ ctx)) hcont))

private theorem step_atom_tlsdesc_seq {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {r0 : RelocSite}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hseq : tlsDescSeqAt atom off = some r0)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hcont : Reaches onExit ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 16#64)
      (ctx ∗ regsOwn (rb.writeReg64 .x0 (pl.resolveTarget r0.target r0.addend &&& 0xffffffff#64)) ∗ R)
      post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ regsOwn rb ∗ R) post := by
  unfold tlsDescSeqAt at hseq
  cases hrel0 : relocSiteAt atom.relocs off with
  | none => simp [hrel0] at hseq
  | some s0 =>
    cases hrel1 : relocSiteAt atom.relocs (off + 4) with
    | none => simp [hrel0, hrel1] at hseq
    | some s1 =>
      cases hrel2 : relocSiteAt atom.relocs (off + 8) with
      | none => simp [hrel0, hrel1, hrel2] at hseq
      | some s2 =>
        cases hrel3 : relocSiteAt atom.relocs (off + 12) with
        | none => simp [hrel0, hrel1, hrel2, hrel3] at hseq
        | some s3 =>
          simp only [hrel0, hrel1, hrel2, hrel3] at hseq
          split at hseq
          · rename_i hCond
            simp only [Option.some.injEq] at hseq; subst hseq
            simp only [Bool.and_eq_true, beq_iff_eq] at hCond
            rcases hCond with ⟨⟨⟨⟨⟨hk0, hk1⟩, hk2⟩, hk3⟩, ht1⟩, ha1⟩
            have hstand0 : isStandaloneRelocOffset atom off = true :=
              isStandaloneRelocOffset_of_kind hrel0
                (by rw [hk0]; decide) (by rw [hk0]; decide) (by rw [hk0]; decide)
                (by rw [hk0]; decide) (by rw [hk0]; decide) (by rw [hk0]; decide)
            have hstand1 : isStandaloneRelocOffset atom (off + 4) = true :=
              isStandaloneRelocOffset_of_kind hrel1
                (by rw [hk1]; decide) (by rw [hk1]; decide) (by rw [hk1]; decide)
                (by rw [hk1]; decide) (by rw [hk1]; decide) (by rw [hk1]; decide)
            have hstand2 : isStandaloneRelocOffset atom (off + 8) = true :=
              isStandaloneRelocOffset_of_kind hrel2
                (by rw [hk2]; decide) (by rw [hk2]; decide) (by rw [hk2]; decide)
                (by rw [hk2]; decide) (by rw [hk2]; decide) (by rw [hk2]; decide)
            have hstand3 : isStandaloneRelocOffset atom (off + 12) = true :=
              isStandaloneRelocOffset_of_kind hrel3
                (by rw [hk3]; decide) (by rw [hk3]; decide) (by rw [hk3]; decide)
                (by rw [hk3]; decide) (by rw [hk3]; decide) (by rw [hk3]; decide)
            let pc0 := pl.atomAddr atom.id + BitVec.ofNat 64 off
            let target := pl.resolveTarget s0.target s0.addend
            let rb1 := { rb with x0 := target &&& 0xffff0000#64 }
            let rb2 := { rb1 with x0 := (rb1.x0 &&& 0xffffffffffff0000#64) ||| (target &&& 0xffff#64) }
            have hpc1 : pc0 + 4#64 = pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4) := by
              dsimp only [pc0]; rw [BitVec.add_assoc]; congr 1
              apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]
            have hpc2 : (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4)) + 4#64 =
                pl.atomAddr atom.id + BitVec.ofNat 64 (off + 8) := by
              rw [BitVec.add_assoc]; congr 1
              apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]; omega
            have hpc3 : (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 8)) + 4#64 =
                pl.atomAddr atom.id + BitVec.ofNat 64 (off + 12) := by
              rw [BitVec.add_assoc]; congr 1
              apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]; omega
            have hpc4 : (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 12)) + 4#64 = pc0 + 16#64 := by
              dsimp only [pc0]; rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
              apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]; omega
            have hrb2Eq : rb2 = rb.writeReg64 .x0 (target &&& 0xffffffff#64) := by
              have hComb : ((target &&& 0xffff0000#64) &&& 0xffffffffffff0000#64) ||| (target &&& 0xffff#64) =
                  target &&& 0xffffffff#64 := AtomSep.tlsdesc_le_combine target
              dsimp only [rb2, rb1]
              rw [hComb]; rfl
            refine step_atom_singleReloc_pure hctx hrel0 hstand0 halign_atom (rb' := rb1) (fun wElf hsr => ?_) ?_
            · simp only [singleRelocRealizesWord, patchRelocWord, hk0, beq_iff_eq] at hsr
              rw [hsr]
              rcases decode_tlsdescAdrPage21Word_eval pc0 target rb with ⟨inst, hd, he⟩
              exact ⟨inst, hd, he, by rw [Option.some.inj (hd.symm.trans (decode_tlsdescAdrPage21Word target))]; rfl⟩
            · rw [hpc1]
              refine step_atom_singleReloc_pure hctx hrel1 hstand1 halign_atom (rb' := rb2) (fun wElf hsr => ?_) ?_
              · simp only [singleRelocRealizesWord, patchRelocWord, hk1, ht1, ha1, beq_iff_eq] at hsr
                rw [hsr]
                rcases decode_tlsdescLd64Lo12Word_eval _ target rb1 with ⟨inst, hd, he⟩
                exact ⟨inst, hd, he, by rw [Option.some.inj (hd.symm.trans (decode_tlsdescLd64Lo12Word target))]; rfl⟩
              · rw [hpc2]
                refine step_atom_singleReloc_pure hctx hrel2 hstand2 halign_atom (rb' := rb2) (fun wElf hsr => ?_) ?_
                · simp only [singleRelocRealizesWord, patchRelocWord, hk2, beq_iff_eq] at hsr
                  rw [hsr]
                  rcases decode_nopWord_eval _ rb2 with ⟨inst, hd, he⟩
                  exact ⟨inst, hd, he, by rw [Option.some.inj (hd.symm.trans (by decide : _root_.Arm64.decode ObjLink.nopWord = some .nop))]; rfl⟩
                · rw [hpc3]
                  refine step_atom_singleReloc_pure hctx hrel3 hstand3 halign_atom (rb' := rb2) (fun wElf hsr => ?_) ?_
                  · simp only [singleRelocRealizesWord, patchRelocWord, hk3, beq_iff_eq] at hsr
                    rw [hsr]
                    rcases decode_nopWord_eval _ rb2 with ⟨inst, hd, he⟩
                    exact ⟨inst, hd, he, by rw [Option.some.inj (hd.symm.trans (by decide : _root_.Arm64.decode ObjLink.nopWord = some .nop))]; rfl⟩
                  · rw [hpc4, hrb2Eq]; exact hcont
          · cases hseq

public section

theorem checkArm64AtomTlsDesc_step
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {hints : Arm64AtomHints}
    {off : Nat} {st st' : Arm64StepState} {sym : SymId} {symAddend : Int}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64}
    {fs : FrameState Arm64Loc} {env : List Val}
    {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hChk : checkArm64AtomTlsDesc atom cc hints off st (.pure (.symAddr sym symAddend) []) = some st')
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64)
    (hCont : ∀ (s' : _root_.Arm64.State) (env' : List Val),
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr s' ∗
        k env') ⊢
      WpAtEff (fun out _ => onExit out) ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 16#64) cont) :
    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      wpOp arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
        (.pure (.symAddr sym symAddend) []) env k) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) cont := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  simp only [checkArm64AtomTlsDesc] at hChk
  cases hSeq : tlsDescSeqAt atom off with
  | none => simp only [hSeq] at hChk; cases hChk
  | some r0 =>
      simp only [hSeq] at hChk
      cases hFind : hints.tlsDescRefs.find? (fun d =>
          (d.sym == sym) && (d.symAddend == symAddend) &&
          (d.target == r0.target) && (d.addend == r0.addend)) with
      | none => simp only [hFind] at hChk; cases hChk
      | some desc =>
          simp only [hFind] at hChk
          cases hClob : canClobberLoc cc st Arm64Loc.x0 with
          | false => simp only [hClob] at hChk; cases hChk
          | true =>
              simp only [hClob, ↓reduceIte, Option.some.injEq] at hChk
              have hDescMem : desc ∈ hints.tlsDescRefs := List.mem_of_find?_eq_some hFind
              have hFindPred := List.find?_some hFind
              simp only [Bool.and_eq_true, beq_iff_eq] at hFindPred
              rcases hFindPred with ⟨⟨⟨hSymEq, hSymAddEq⟩, hTgtEq⟩, hAddEq⟩
              have hAddrEq : envCtx.symAddr sym + BitVec.ofInt 64 symAddend =
                  pl.resolveTarget r0.target r0.addend &&& 0xffffffff#64 := by
                rw [← hSymEq, ← hSymAddEq, ← hTgtEq, ← hAddEq]; exact hTlsDescRefs desc hDescMem
              let tpoff := pl.resolveTarget r0.target r0.addend &&& 0xffffffff#64
              let rb := MachineRegs.ofState s
              let rb' := rb.writeReg64 .x0 tpoff
              have hReach : Reaches onExit pc (ctx ∗ regsOwn rb ∗ emp)
                  (fun pc' => ⌜pc' = pc + 16#64⌝ ∗ regsOwn rb') :=
                step_atom_tlsdesc_seq hCode hSeq hAlignAtom
                  (Reaches.mono_pre (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
                    (Reaches.refl onExit (pc + 16#64) (regsOwn rb')))
              have hWpStep : (effErased ∗ ctx ∗ regsOwn rb) ⊢
                  WpAtEff (fun out _ => onExit out) pc (fun pc' => ⌜pc' = pc + 16#64⌝ ∗ regsOwn rb') :=
                Entails.trans (sepConj_mono_right _ (Entails.of_eq (by sep_perm)))
                  (wpAtEff_of_reachesEff (reaches_iff_reachesEff_erased.mp hReach))
              simp only [wpOp, evalCorePureOp]
              have hSymArch : arm64V4Arch.symAddr envCtx sym = envCtx.symAddr sym := rfl
              rw [hSymArch, hAddrEq]
              have hGpr0 : arm64GprLoc? .x0 = some Arm64Loc.x0 := rfl
              exact l1StepRelFalse_writeGpr_step (tp := tp)
                (pc := pc) (nextPc := pc + 16#64) (prefixVals := []) hGpr0 hClob hWpStep
                (fun s' => by subst hChk; exact hCont s' (Val.int .w64 tpoff :: env))

theorem checkArm64AtomGotPair_step
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {hints : Arm64AtomHints}
    {off : Nat} {st st' : Arm64StepState} {remOps opsRest : List Op}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64}
    {fs : FrameState Arm64Loc} {env : List Val}
    {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hChk : checkArm64AtomGotPair atom cc hints off st remOps = some (st', opsRest))
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target))
    (hCont : ∀ (s' : _root_.Arm64.State) (env' : List Val),
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr s' ∗
        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
          opsRest env' k) ⊢
      WpAtEff (fun out _ => onExit out) ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 8#64) cont) :
    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
        remOps env k) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) cont := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  cases remOps with
  | nil => simp [checkArm64AtomGotPair] at hChk
  | cons op0 rest0 =>
    cases op0 with
    | pure pop args =>
      cases pop with
      | symAddr sym symAddend =>
        cases args with
        | cons _ _ => simp [checkArm64AtomGotPair] at hChk
        | nil =>
          cases rest0 with
          | nil => simp [checkArm64AtomGotPair] at hChk
          | cons op1 rest1 =>
            cases op1 with
            | load w1 a1 =>
              cases w1 with
              | w64 =>
                cases a1 with
                | succ _ => simp [checkArm64AtomGotPair] at hChk
                | zero =>
                  simp only [checkArm64AtomGotPair] at hChk
                  cases hPair : relaxableGotPairAt atom off with
                  | none => simp only [hPair] at hChk; cases hChk
                  | some p =>
                    rcases p with ⟨rdBits, r1⟩
                    simp only [hPair] at hChk
                    cases hFind : hints.gotPairs.find? (fun g =>
                        (g.sym == sym) && (g.symAddend == symAddend) &&
                        (g.target == r1.target) && (g.addend == r1.addend)) with
                    | none => simp only [hFind] at hChk; cases hChk
                    | some desc =>
                      simp only [hFind] at hChk
                      let rd := Reg.fromZRBits (rdBits.setWidth 5)
                      cases hGpr : arm64GprLoc? rd with
                      | none => simp only [rd, hGpr] at hChk; cases hChk
                      | some loc =>
                        simp only [rd, hGpr] at hChk
                        cases hClob : canClobberLoc cc st loc with
                        | false => simp only [hClob] at hChk; cases hChk
                        | true =>
                          simp only [hClob, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hChk
                          rcases hChk with ⟨hSt'Eq, hRestEq⟩; subst hRestEq
                          have hDescMem : desc ∈ hints.gotPairs := List.mem_of_find?_eq_some hFind
                          have hFindPred := List.find?_some hFind
                          simp only [Bool.and_eq_true, beq_iff_eq] at hFindPred
                          rcases hFindPred with ⟨⟨⟨hSymEq, hSymAddEq⟩, hTgtEq⟩, _⟩
                          have ⟨hSlotEq0, hGotFrozen0⟩ := hGotPairs desc hDescMem
                          have hSlotEq : envCtx.symAddr sym + BitVec.ofInt 64 symAddend = pl.gotSlot r1.target := by
                            rw [← hSymEq, ← hSymAddEq, ← hTgtEq]; exact hSlotEq0
                          have hGotFrozen : ctx ⊢ GotSlotFrozen pl r1.target := by
                            rw [← hTgtEq]; exact hGotFrozen0
                          let slotAddr := pl.gotSlot r1.target
                          let tgtVal := pl.targetBase r1.target
                          let rb := MachineRegs.ofState s
                          let rb' := rb.writeReg64 rd tgtVal
                          have hReach : Reaches onExit pc (ctx ∗ regsOwn rb ∗ emp)
                              (fun pc' => ⌜pc' = pc + 8#64⌝ ∗ regsOwn rb') :=
                            step_atom_gotPair hCode hGotFrozen hPair hAlignAtom
                              (Reaches.mono_pre (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
                                (Reaches.refl onExit (pc + 8#64) (regsOwn rb')))
                          have hWpStep : (effErased ∗ ctx ∗ regsOwn rb) ⊢
                              WpAtEff (fun out _ => onExit out) pc (fun pc' => ⌜pc' = pc + 8#64⌝ ∗ regsOwn rb') :=
                            Entails.trans (sepConj_mono_right _ (Entails.of_eq (by sep_perm)))
                              (wpAtEff_of_reachesEff (reaches_iff_reachesEff_erased.mp hReach))
                          have hGotFromL1 : l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ⊢
                              (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗ GotSlotFrozen pl r1.target) := by
                            haveI : SepPersistent (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx)) :=
                              l1Ctx_pers (arm64L0MachineOpt false) .erased (effErased ∗ ctx)
                            have hG : l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ⊢ GotSlotFrozen pl r1.target := by
                              simp only [l1Ctx, v4_sepConj, v4_pers]
                              exact Entails.trans (sepConj_elim_left _ _)
                                (Entails.trans (pers_elim _) (Entails.trans (sepConj_elim_right _ _) hGotFrozen))
                            exact Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ hG)
                          simp only [wpOps, wpOp, evalCorePureOp, arm64V4Arch_emitLeak_erased,
                            v4_sepConj, v4_sepExistsT, v4_sepForallT, v4_pure, v4_ptsTo, v4_ptsToUninit,
                            v4_sepOr, v4_sepImp, emp_sepConj, envGet,
                            List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64, MemW.bytes]
                          have hSymArch : arm64V4Arch.symAddr envCtx sym = envCtx.symAddr sym := rfl
                          rw [hSymArch, hSlotEq]
                          refine Entails.trans (sepConj_mono_left _ hGotFromL1) ?_
                          refine Entails.trans (Q :=
                              ((l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                                GotSlotFrozen pl r1.target) ∗
                                L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                                  st.locMap st.savedMap st.retState env tr s) ∗
                              uninitBupd arm64V4Arch.logic
                                ((∃ₛ dq : Dfrac, ∃ₛ bs : List (BitVec 8),
                                  ⌜bs.length = 8⌝ ∗ ptsTo slotAddr dq bs ∗
                                  (ptsTo slotAddr dq bs -∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                    (fun out _ => onExit out) rest1
                                    (Val.decodeLE .w64 bs :: Val.int .w64 slotAddr :: env) k)) ∨ₛ
                                  (ptsToUninit slotAddr 8 ∗ ∀ₛ bs : List (BitVec 8),
                                    ⌜bs.length = 8⌝ -∗ ptsTo slotAddr .full bs -∗
                                      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                        (fun out _ => onExit out) rest1
                                        (Val.decodeLE .w64 bs :: Val.int .w64 slotAddr :: env) k)))
                            (by dsimp only [slotAddr]; sep_perm) ?_
                          refine wpAtEff_uninitBupd_elim ?_
                          refine Entails.trans (by sep_perm : _ ⊢
                              (((∃ₛ dq : Dfrac, ∃ₛ bs : List (BitVec 8),
                                  ⌜bs.length = 8⌝ ∗ ptsTo slotAddr dq bs ∗
                                  (ptsTo slotAddr dq bs -∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                    (fun out _ => onExit out) rest1
                                    (Val.decodeLE .w64 bs :: Val.int .w64 slotAddr :: env) k)) ∨ₛ
                                (ptsToUninit slotAddr 8 ∗ ∀ₛ bs : List (BitVec 8),
                                  ⌜bs.length = 8⌝ -∗ ptsTo slotAddr .full bs -∗
                                    wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                      (fun out _ => onExit out) rest1
                                      (Val.decodeLE .w64 bs :: Val.int .w64 slotAddr :: env) k)) ∗
                                ((l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                                  GotSlotFrozen pl r1.target) ∗
                                  L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                                    st.locMap st.savedMap st.retState env tr s))) ?_
                          rw [sepOr_sepConj_left]
                          refine sepOr_elim ?_ (by
                            refine Entails.trans (Q := (ptsToUninit slotAddr 8 ∗ GotSlotFrozen pl r1.target) ∗ _)
                              (by sep_perm) ?_
                            have hDisj : (ptsToUninit slotAddr 8 ∗ GotSlotFrozen pl r1.target) ⊢ ⌜False⌝ := by
                              unfold GotSlotFrozen
                              rw [← AtomSep.Pure.leBytes64_eq_bytesLE tgtVal]
                              have hLen2 := AtomSep.Pure.leBytes64_len tgtVal
                              exact Entails.trans ptsToUninit_disjoint_ptsTo
                                (pure_elim fun h => pure_intro (by dsimp only [slotAddr] at h; omega))
                            exact Entails.trans (sepConj_mono_left _ hDisj) (pure_sepConj_elim_left False.elim))
                          rw [sepExists_sepConj_left]; apply sepExists_elim; intro dq
                          rw [sepExists_sepConj_left]; apply sepExists_elim; intro bs
                          refine Entails.trans (Q := ⌜bs.length = 8⌝ ∗
                              ((ptsTo slotAddr dq bs ∗ GotSlotFrozen pl r1.target) ∗
                                (ptsTo slotAddr dq bs -∗ wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                  (fun out _ => onExit out) rest1
                                  (Val.decodeLE .w64 bs :: Val.int .w64 slotAddr :: env) k) ∗
                                l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                                L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                                  st.locMap st.savedMap st.retState env tr s))
                            (by dsimp only [slotAddr]; sep_perm) (pure_sepConj_elim_left fun hLen => ?_)
                          have hAgree : (ptsTo slotAddr dq bs ∗ GotSlotFrozen pl r1.target) ⊢
                              (⌜bs = AsmCore.leBytes64 tgtVal⌝ ∗ ptsTo slotAddr dq bs) := by
                            unfold GotSlotFrozen
                            rw [← AtomSep.Pure.leBytes64_eq_bytesLE tgtVal]
                            have hLen2 : (AsmCore.leBytes64 tgtVal).length = 8 := AtomSep.Pure.leBytes64_len tgtVal
                            exact Entails.trans
                              (sepAnd_intro (ptsTo_agree (addr := slotAddr) (hLen.trans hLen2.symm))
                                (sepConj_elim_left _ _))
                              pure_sepAnd_to_sepConj
                          refine Entails.trans (sepConj_mono_left _ hAgree) ?_
                          rw [sepConj_assoc]
                          refine pure_sepConj_elim_left fun hBsEq => ?_
                          subst hBsEq
                          have hDec64 : Val.decodeLE .w64 (AsmCore.leBytes64 tgtVal) = Val.int .w64 tgtVal := by
                            have hEnc : Val.encodeLE .w64 (Val.int .w64 tgtVal) = AsmCore.leBytes64 tgtVal := rfl
                            rw [← hEnc]; exact Val.decodeLE_encodeLE .w64 (v := Val.int .w64 tgtVal) rfl
                          rw [hDec64]
                          refine Entails.trans (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                              L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                                st.locMap st.savedMap st.retState env tr s ∗
                              ((ptsTo slotAddr dq (AsmCore.leBytes64 tgtVal) -∗
                                  wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                    (fun out _ => onExit out) rest1
                                    (Val.int .w64 tgtVal :: Val.int .w64 slotAddr :: env) k) ∗
                                ptsTo slotAddr dq (AsmCore.leBytes64 tgtVal)))
                            (by sep_perm) ?_
                          refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_mp _ _))) ?_
                          exact l1StepRelFalse_writeGpr_step (tp := tp)
                            (pc := pc) (nextPc := pc + 8#64) (prefixVals := [Val.int .w64 slotAddr])
                            (k := fun env' => wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                              (fun out _ => onExit out) rest1 env' k)
                            hGpr hClob hWpStep (fun s' => by subst hSt'Eq; exact hCont s' _)
              | _ => simp [checkArm64AtomGotPair] at hChk
            | _ => simp [checkArm64AtomGotPair] at hChk
      | _ => simp [checkArm64AtomGotPair] at hChk
    | _ => simp [checkArm64AtomGotPair] at hChk

end -- public section

end ProofLib.Arm64.V4
