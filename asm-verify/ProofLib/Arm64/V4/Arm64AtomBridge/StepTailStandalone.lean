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

import ProofLib.Arm64.BV.Decode
import ProofLib.Core.V4.L1.Prologue
import ProofLib.Core.V4.WP.Algebra
import ProofLib.Arm64.Effects.Hoare
import ProofLib.Core.IPM.Dsl
import ProofLib.Arm64.Logic.World
import ProofLib.Arm64.Sep.Tactics

/-!
# `Arm64AtomBridge.StepTailStandalone`

Internal step soundness lemmas for tail calls (`TailJump26`, `TailBr`) and standalone relocations.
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

/-- Shared `UnwindFnSpecAt` tail-call core for both direct `.jump26` (`B`) and indirect `BR rn`
    tail calls, parameterized by `useTpidr : Bool`, `tailUnwind`, and caller-framed `frameRes`. -/
private theorem arm64AtomFnSpecTailCall_core
    {useTpidr : Bool} {outerFlavor : AbiFlavor}
    {cc calleeCc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {pc dest : BitVec 64} {insn : Instr}
    {st : Arm64StepState} {argVars : List VarId}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {tailUnwind : BitVec 64 → SepProp}
    {tp : BitVec 64} {rb0 : MachineRegs} {cap maxCalleeStack calleeNeed : Nat}
    {ab : AllocaId → BitVec 64} {fs : FrameState Arm64Loc}
    {tailPost : List Val → SepProp}
    {env : List Val} {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {sig : CallSig} {spec : V4CallSpec SepProp} {flavor : AbiFlavor}
    {frameRes : SepProp} {cont : BitVec 64 → SepProp}
    (hSp0Al : rb0.sp.toNat % 16 = 0)
    (hCap : hints.frameSize + maxCalleeStack ≤ cap)
    (hNeedLe : calleeNeed ≤ hints.frameSize + maxCalleeStack)
    (hPres : PreservedSubFor outerFlavor cc)
    (hTailFlavOk : arm64TailFlavorOk cc flavor = true)
    (hCompat : FsCompat rb0 ab fs)
    (hSp0 : st.spOffset = 0)
    (hSig : callConvToCallSig? calleeCc calleeNeed flavor = some sig)
    (hRetLocs : calleeCc.retLocs = cc.retLocs)
    (hArgsChk : checkLocsVars st.locMap calleeCc.argLocs argVars = true)
    (hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s)
    (hSpEq : s.sp = (fs.withSpOffset st.spOffset).currentSp)
    (hTlsEq : s.tpidrEl0 = tp)
    (hLrEq : Arm64Loc.readLoc s .x30 = Val.int .w64 (fs.withSpOffset st.spOffset).retAddr)
    (hPresS : PreservedMatch Arm64Loc.readLoc .sp cc (fs.withSpOffset st.spOffset).savedPreserved s)
    (hEval : evalPureInstr? pc insn (MachineRegs.ofState s) = some (dest, MachineRegs.ofState s))
    (hZero : AtomSep.Effects.isZeroMemNoSvc insn = true)
    (hDit : ∀ st0 : _root_.Arm64.State, (execInstPure insn st0).dit = st0.dit)
    (hTailPost : ∀ (pc' : BitVec 64) (rb2 : MachineRegs),
      pc' = rb0.x30 → CalleeSavedPreservedFor outerFlavor rb0 rb2 →
      (regsOwn rb2 ∗ StackBelow rb0.sp cap ∗
        tailPost (readCallConvRets cc rb2) ∗ arm64TpidrOwnOpt useTpidr tp ∗ frameRes) ⊢ cont pc')
    (hTailUnwind : ∀ pc' : BitVec 64,
      (StackBelow rb0.sp cap ∗ tailUnwind pc' ∗ arm64TpidrOwnOpt useTpidr tp ∗ frameRes) ⊢ cont pc')
    (hcpu : AtomSep.instrSupportedBy .baseline insn = true := by rfl) :
    (arm64DecodedAt pc insn ∗
      effErased ∗ arm64ModeCtx .erased ∗
      UnwindFnSpecAt ⟨onExit, tailUnwind⟩ dest (V4CallSpec.toCallSpec sig spec) ∗
      arm64StateOwnOpt useTpidr s ∗
      StackBelow rb0.sp cap ∗
      frameRes ∗
      spec.pre (envGetList env argVars) ∗
      (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals)) ⊢
    WpAtEff (fun out _ => onExit out) pc cont := by
  let rb1 := MachineRegs.ofState s
  let s1 := arm64ApplyRegs rb1 s
  have hSp1 : rb1.sp = rb0.sp := by
    have h1 : rb1.sp = s.sp := rfl
    rw [h1, hSpEq]
    simp only [FrameState.withSpOffset, FrameState.currentSp, hSp0, hCompat.1, intToBv64]
    bv_omega
  have hX30_1 : rb1.x30 = rb0.x30 := by
    have h1 : Arm64Loc.readLoc s .x30 = .int .w64 rb1.x30 := by
      rw [← Arm64Loc.readMachineRegs_ofState s]; rfl
    rw [h1] at hLrEq
    injection hLrEq with _ hV
    exact hV.trans hCompat.2.1
  have hPres01 : CalleeSavedPreservedFor outerFlavor rb0 rb1 := by
    refine calleeSavedPreservedFor_of_fsCompat hCompat hPres ?_ (by rw [hCompat.1]; exact hSp1)
    intro l hl hneSp
    rw [Arm64Loc.readMachineRegs_ofState]
    exact hPresS l hl hneSp
  have hCapCallee : (V4CallSpec.toCallSpec sig spec).sig.stackNeed ≤ cap := by
    have hNeed := (callConvToCallSig?_unpack_local hSig).2.2.1
    dsimp only [V4CallSpec.toCallSpec]; rw [hNeed]; omega
  have hArgsEq : ((V4CallSpec.toCallSpec sig spec).sig.readArgs rb1).map abiValToValExact =
      envGetList env argVars := by
    have h1 : (sig.readArgs rb1).map abiValToValExact = readCallConvArgs calleeCc rb1 := by
      rcases callConvToCallSig?_unpack_local hSig with ⟨hA, _, _, _⟩
      rw [CallSig.readArgs, List.map_map]
      exact arm64Locs_mapM_read rb1 calleeCc.argLocs sig.argLocs hA
    dsimp only [V4CallSpec.toCallSpec]
    rw [h1, readCallConvArgs]
    have hReadEq : calleeCc.argLocs.map (Arm64Loc.readMachineRegs rb1) =
        calleeCc.argLocs.map (Arm64Loc.readLoc s) := by
      apply List.map_congr_left; intro l _
      exact Arm64Loc.readMachineRegs_ofState s l
    rw [hReadEq]
    have hCL : ∀ {locs : List Arm64Loc} {vars : List VarId},
        checkLocsVars st.locMap locs vars = true →
        locs.map (Arm64Loc.readLoc s) = envGetList env vars := by
      intro locs
      induction locs with
      | nil =>
          intro vars h; cases vars with
          | nil => rfl
          | cons _ _ => simp [checkLocsVars] at h
      | cons l rest ih =>
          intro vars h; cases vars with
          | nil => simp [checkLocsVars] at h
          | cons v vs =>
              simp only [checkLocsVars, Bool.and_eq_true, beq_iff_eq] at h
              have hLu : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap l = some v := h.1
              simp only [List.map_cons, envGetList, hMatch l v hLu, ih h.2]
    exact hCL hArgsChk
  have hStepB := arm64_step_pure_erased_wp_opt useTpidr (onExit := fun out _ => onExit out)
    (pc := pc) (nextPc := dest) (insn := insn) (s := s) (rb' := rb1) (tr := tr)
    hEval hZero hDit (hcpu := hcpu)
  simp only [arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased] at hStepB
  have hCallWp :
      (effErased ∗
        UnwindFnSpecAt ⟨onExit, tailUnwind⟩ dest (V4CallSpec.toCallSpec sig spec) ∗
        regsOwn rb1 ∗
        StackBelow rb0.sp cap ∗
        spec.pre (envGetList env argVars)) ⊢
      WpAtEff (fun out _ => onExit out) dest (fun pc' =>
        (⌜pc' = rb0.x30⌝ ∗
         ∃ₛ rb2, ⌜CalleeSavedPreservedFor sig.flavor rb1 rb2⌝ ∗
           regsOwn rb2 ∗
           StackBelow rb0.sp cap ∗
           spec.post (envGetList env argVars) (readCallConvRets cc rb2))
        ∨ₛ
        (StackBelow rb0.sp cap ∗ tailUnwind pc')) := by
    have hRetsEq : ∀ rb2, (sig.readRets rb2).map abiValToValExact = readCallConvRets cc rb2 := by
      intro rb2
      rcases callConvToCallSig?_unpack_local hSig with ⟨_, hR, _, _⟩
      have h2 : (sig.readRets rb2).map abiValToValExact = readCallConvRets calleeCc rb2 := by
        rw [CallSig.readRets, List.map_map]
        exact arm64Locs_mapM_read rb2 calleeCc.retLocs sig.retLocs hR
      rw [h2]
      simp [readCallConvRets, hRetLocs]
    have hFnReach : Reaches onExit dest
        (UnwindFnSpecAt ⟨onExit, tailUnwind⟩ dest (V4CallSpec.toCallSpec sig spec) ∗
         regsOwn rb1 ∗ StackBelow rb1.sp cap ∗
         (V4CallSpec.toCallSpec sig spec).pre ((V4CallSpec.toCallSpec sig spec).sig.readArgs rb1))
        (fun pc' =>
          (⌜pc' = rb1.x30⌝ ∗ ∃ₛ rb2,
            ⌜CalleeSavedPreservedFor (V4CallSpec.toCallSpec sig spec).sig.flavor rb1 rb2⌝ ∗
            regsOwn rb2 ∗ StackBelow rb1.sp cap ∗
            (V4CallSpec.toCallSpec sig spec).post
              ((V4CallSpec.toCallSpec sig spec).sig.readArgs rb1)
              ((V4CallSpec.toCallSpec sig spec).sig.readRets rb2))
          ∨ₛ
          (StackBelow rb1.sp cap ∗ tailUnwind pc')) := by
      have hAbi := unwindFnSpecAt_iff_unwindAbiCallOk.mp
        (Entails.refl (UnwindFnSpecAt ⟨onExit, tailUnwind⟩ dest (V4CallSpec.toCallSpec sig spec)))
      exact hAbi rb1 cap (by rw [hSp1]; exact hSp0Al) hCapCallee
    have hWp := wpAtEff_of_reachesEff (reaches_iff_reachesEff_erased.mp hFnReach)
    rw [hSp1, hX30_1] at hWp
    refine Entails.trans ?_ (Entails.trans hWp (wpAtEff_mono fun pc' =>
      sepOr_elim
        (Entails.trans (sepConj_mono_right _ (sepExists_elim fun rb2 => ?_)) (sepOr_intro_left _ _))
        (sepOr_intro_right _ _)))
    · dsimp only [V4CallSpec.toCallSpec] at hArgsEq ⊢
      rw [hArgsEq]; sep_perm
    · refine Entails.trans ?_ (sepExists_intro _ rb2)
      dsimp only [V4CallSpec.toCallSpec] at hArgsEq ⊢
      rw [hArgsEq, hRetsEq rb2]; exact Entails.rfl
  let FrameAfterB :=
    effErased ∗
    UnwindFnSpecAt ⟨onExit, tailUnwind⟩ dest (V4CallSpec.toCallSpec sig spec) ∗
    StackBelow rb0.sp cap ∗
    frameRes ∗
    spec.pre (envGetList env argVars) ∗
    (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals)
  have hStepBFramed :
      ((arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗ arm64StateOwnOpt useTpidr s) ∗
        FrameAfterB) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt (fun out _ => onExit out) pc dest
        (arm64StateOwnOpt useTpidr s1 ∗ FrameAfterB) := by
    have hStep0 : (arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗ arm64StateOwnOpt useTpidr s) ⊢
        (arm64L0MachineOpt useTpidr).wpAtEffAt (fun out _ => onExit out) pc dest
          (arm64StateOwnOpt useTpidr s1) := by
      refine Entails.trans (by sep_perm) (Entails.trans hStepB ?_)
      exact wpAtEff_mono fun _ => sepConj_mono_right _ (sepConj_elim_left _ _)
    exact L0Machine.wpAtEffAt_frame (arm64L0MachineOpt useTpidr) FrameAfterB hStep0
  refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt useTpidr) (pc1 := dest)
    (mid := arm64StateOwnOpt useTpidr s1 ∗ FrameAfterB) ?_ ?_
  · refine Entails.trans ?_ hStepBFramed
    dsimp only [FrameAfterB]; sep_perm
  · let FrameCall :=
      arm64TpidrOwnOpt useTpidr tp ∗
      frameRes ∗
      (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals)
    have hState1 : arm64StateOwnOpt useTpidr s1 = (regsOwn rb1 ∗ arm64TpidrOwnOpt useTpidr tp) := by
      simp [arm64StateOwnOpt, s1, arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr, hTlsEq]
    rw [hState1]
    refine Entails.trans
      (Q := (effErased ∗ UnwindFnSpecAt ⟨onExit, tailUnwind⟩ dest (V4CallSpec.toCallSpec sig spec) ∗
          regsOwn rb1 ∗ StackBelow rb0.sp cap ∗ spec.pre (envGetList env argVars)) ∗ FrameCall)
      (by dsimp only [FrameAfterB, FrameCall]; sep_perm) ?_
    refine Entails.trans (Entails.trans (sepConj_mono_left FrameCall hCallWp) (wpAtEff_frame FrameCall))
      (wpAtEff_mono fun pc' => ?_)
    rw [sepOr_sepConj_left]
    refine sepOr_elim ?_ ?_
    · rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hPc' => ?_
      rw [sepExists_sepConj_left]; apply sepExists_elim; intro rb2
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hCsFor => ?_
      have hSigFl : sig.flavor = flavor := (callConvToCallSig?_unpack_local hSig).2.2.2
      rw [hSigFl] at hCsFor
      have hCs02 : CalleeSavedPreservedFor outerFlavor rb0 rb2 :=
        calleeSavedPreservedFor_tail_trans hPres hTailFlavOk hPres01 hCsFor
      have hWand : ((∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals) ∗
          spec.post (envGetList env argVars) (readCallConvRets cc rb2)) ⊢
          tailPost (readCallConvRets cc rb2) :=
        Entails.trans (sepConj_mono_left _ (sepForall_elim _ (readCallConvRets cc rb2))) (sepImp_mp _ _)
      refine Entails.trans ?_ (hTailPost pc' rb2 hPc' hCs02)
      refine Entails.trans
        (Q := regsOwn rb2 ∗ StackBelow rb0.sp cap ∗
          ((∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals) ∗
            spec.post (envGetList env argVars) (readCallConvRets cc rb2)) ∗
          arm64TpidrOwnOpt useTpidr tp ∗ frameRes)
        (by dsimp only [FrameCall]; sep_perm) ?_
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hWand))
    · refine Entails.trans ?_ (hTailUnwind pc')
      refine Entails.trans
        (Q := (StackBelow rb0.sp cap ∗ tailUnwind pc' ∗ arm64TpidrOwnOpt useTpidr tp ∗ frameRes) ∗
          (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals))
        (by dsimp only [FrameCall]; sep_perm)
        (sepConj_elim_left _ _)

/-- Shared `GoAbiCallOk` tail-call core for Go `-8(sp)` red-zone direct `.jump26` (`B`) tail calls,
    parameterized by `useTpidr : Bool` and caller-supplied stack capacity `tailCap`
    (either `cap` after reclaiming a no-local-alloca frame, or `0` when `calleeNeed = 0`). -/
private theorem arm64AtomGoTailCall_core
    {useTpidr : Bool}
    {ctx : SepProp} [SepPersistent ctx]
    {cc calleeCc : CallConv Arm64Loc}
    {pc dest : BitVec 64} {insn : Instr}
    {st : Arm64StepState} {argVars : List VarId}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {tp : BitVec 64} {rb0 : MachineRegs} {tailCap calleeNeed : Nat}
    {ab : AllocaId → BitVec 64} {fs : FrameState Arm64Loc}
    {tailPost : List Val → SepProp}
    {env : List Val} {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {spec : V4CallSpec SepProp} {cont : BitVec 64 → SepProp}
    (hSp0Al : rb0.sp.toNat % 16 = 0)
    (h8LeSp0 : 8 ≤ rb0.sp.toNat)
    (hNeedLe : calleeNeed ≤ tailCap)
    (hPres : PreservedSubFor .goInternal cc)
    (hCompat : FsCompat rb0 ab fs)
    (hSp0 : st.spOffset = 0)
    (hRetLocs : calleeCc.retLocs = cc.retLocs)
    (hArgsChk : checkLocsVars st.locMap calleeCc.argLocs argVars = true)
    (hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s)
    (hSpEq : s.sp = (fs.withSpOffset st.spOffset).currentSp)
    (hTlsEq : s.tpidrEl0 = tp)
    (hLrEq : Arm64Loc.readLoc s .x30 = Val.int .w64 (fs.withSpOffset st.spOffset).retAddr)
    (hPresS : PreservedMatch Arm64Loc.readLoc .sp cc (fs.withSpOffset st.spOffset).savedPreserved s)
    (hEval : evalPureInstr? pc insn (MachineRegs.ofState s) = some (dest, MachineRegs.ofState s))
    (hZero : AtomSep.Effects.isZeroMemNoSvc insn = true)
    (hDit : ∀ st0 : _root_.Arm64.State, (execInstPure insn st0).dit = st0.dit)
    (hGoTail : GoAbiCallOk onExit dest ctx (V4CallSpec.toAbiSpec calleeCc calleeNeed spec))
    (hTailPost : ∀ (pc' : BitVec 64) (rb2 : MachineRegs),
      pc' = rb0.x30 → CalleeSavedPreservedFor .goInternal rb0 rb2 →
      (regsOwn rb2 ∗ StackBelow (rb0.sp - 8#64) tailCap ∗
        tailPost (readCallConvRets cc rb2) ∗ arm64TpidrOwnOpt useTpidr tp) ⊢ cont pc')
    (hcpu : AtomSep.instrSupportedBy .baseline insn = true := by rfl) :
    (arm64DecodedAt pc insn ∗
      effErased ∗ arm64ModeCtx .erased ∗ ctx ∗
      arm64StateOwnOpt useTpidr s ∗
      StackBelow (rb0.sp - 8#64) tailCap ∗
      spec.pre (envGetList env argVars) ∗
      (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals)) ⊢
    WpAtEff (fun out _ => onExit out) pc cont := by
  let rb1 := MachineRegs.ofState s
  let s1 := arm64ApplyRegs rb1 s
  have hSp1 : rb1.sp = rb0.sp := by
    have h1 : rb1.sp = s.sp := rfl
    rw [h1, hSpEq]
    simp only [FrameState.withSpOffset, FrameState.currentSp, hSp0, hCompat.1, intToBv64]
    bv_omega
  have hX30_1 : rb1.x30 = rb0.x30 := by
    have h1 : Arm64Loc.readLoc s .x30 = .int .w64 rb1.x30 := by
      rw [← Arm64Loc.readMachineRegs_ofState s]; rfl
    rw [h1] at hLrEq
    injection hLrEq with _ hV
    exact hV.trans hCompat.2.1
  have hPres01 : CalleeSavedPreservedFor .goInternal rb0 rb1 := by
    refine calleeSavedPreservedFor_of_fsCompat hCompat hPres ?_ (by rw [hCompat.1]; exact hSp1)
    intro l hl hneSp
    rw [Arm64Loc.readMachineRegs_ofState]
    exact hPresS l hl hneSp
  have hArgsEq : readCallConvArgs calleeCc rb1 = envGetList env argVars := by
    rw [readCallConvArgs]
    have hReadEq : calleeCc.argLocs.map (Arm64Loc.readMachineRegs rb1) =
        calleeCc.argLocs.map (Arm64Loc.readLoc s) := by
      apply List.map_congr_left; intro l _
      exact Arm64Loc.readMachineRegs_ofState s l
    rw [hReadEq]
    have hCL : ∀ {locs : List Arm64Loc} {vars : List VarId},
        checkLocsVars st.locMap locs vars = true →
        locs.map (Arm64Loc.readLoc s) = envGetList env vars := by
      intro locs
      induction locs with
      | nil =>
          intro vars h; cases vars with
          | nil => rfl
          | cons _ _ => simp [checkLocsVars] at h
      | cons l rest ih =>
          intro vars h; cases vars with
          | nil => simp [checkLocsVars] at h
          | cons v vs =>
              simp only [checkLocsVars, Bool.and_eq_true, beq_iff_eq] at h
              have hLu : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap l = some v := h.1
              simp only [List.map_cons, envGetList, hMatch l v hLu, ih h.2]
    exact hCL hArgsChk
  have hStepB := arm64_step_pure_erased_wp_opt useTpidr (onExit := fun out _ => onExit out)
    (pc := pc) (nextPc := dest) (insn := insn) (s := s) (rb' := rb1) (tr := tr)
    hEval hZero hDit (hcpu := hcpu)
  simp only [arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased] at hStepB
  have hCallWp :
      (effErased ∗ ctx ∗ regsOwn rb1 ∗
        StackBelow (rb0.sp - 8#64) tailCap ∗
        spec.pre (envGetList env argVars)) ⊢
      WpAtEff (fun out _ => onExit out) dest (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb2, ⌜CalleeSavedPreservedFor .goInternal rb1 rb2⌝ ∗
          regsOwn rb2 ∗
          StackBelow (rb0.sp - 8#64) tailCap ∗
          spec.post (envGetList env argVars) (readCallConvRets cc rb2)) := by
    have hReach := hGoTail rb1 tailCap (by rw [hSp1]; exact hSp0Al) (by rw [hSp1]; exact h8LeSp0)
      (by dsimp [V4CallSpec.toAbiSpec]; omega)
    have hWp := wpAtEff_of_reachesEff (reaches_iff_reachesEff_erased.mp hReach)
    simp only [V4CallSpec.toAbiSpec, hSp1, hX30_1, hArgsEq, readCallConvRets, hRetLocs] at hWp ⊢
    exact Entails.trans (by sep_perm) hWp
  let FrameAfterB :=
    effErased ∗ ctx ∗
    StackBelow (rb0.sp - 8#64) tailCap ∗
    spec.pre (envGetList env argVars) ∗
    (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals)
  have hStepBFramed :
      ((arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗ arm64StateOwnOpt useTpidr s) ∗
        FrameAfterB) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt (fun out _ => onExit out) pc dest
        (arm64StateOwnOpt useTpidr s1 ∗ FrameAfterB) := by
    have hStep0 : (arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗ arm64StateOwnOpt useTpidr s) ⊢
        (arm64L0MachineOpt useTpidr).wpAtEffAt (fun out _ => onExit out) pc dest
          (arm64StateOwnOpt useTpidr s1) := by
      refine Entails.trans (by sep_perm) (Entails.trans hStepB ?_)
      exact wpAtEff_mono fun _ => sepConj_mono_right _ (sepConj_elim_left _ _)
    exact L0Machine.wpAtEffAt_frame (arm64L0MachineOpt useTpidr) FrameAfterB hStep0
  refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt useTpidr) (pc1 := dest)
    (mid := arm64StateOwnOpt useTpidr s1 ∗ FrameAfterB) ?_ ?_
  · refine Entails.trans ?_ hStepBFramed
    dsimp only [FrameAfterB]; sep_perm
  · let FrameCall :=
      arm64TpidrOwnOpt useTpidr tp ∗
      (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals)
    have hState1 : arm64StateOwnOpt useTpidr s1 = (regsOwn rb1 ∗ arm64TpidrOwnOpt useTpidr tp) := by
      simp [arm64StateOwnOpt, s1, arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr, hTlsEq]
    rw [hState1]
    refine Entails.trans
      (Q := (effErased ∗ ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - 8#64) tailCap ∗
          spec.pre (envGetList env argVars)) ∗ FrameCall)
      (by dsimp only [FrameAfterB, FrameCall]; sep_perm) ?_
    refine Entails.trans (Entails.trans (sepConj_mono_left FrameCall hCallWp) (wpAtEff_frame FrameCall))
      (wpAtEff_mono fun pc' => ?_)
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hPc' => ?_
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro rb2
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hCsFor => ?_
    have hCs02 : CalleeSavedPreservedFor .goInternal rb0 rb2 :=
      CalleeSavedPreservedFor.trans hPres01 hCsFor
    have hWand : ((∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals) ∗
        spec.post (envGetList env argVars) (readCallConvRets cc rb2)) ⊢
        tailPost (readCallConvRets cc rb2) :=
      Entails.trans (sepConj_mono_left _ (sepForall_elim _ (readCallConvRets cc rb2))) (sepImp_mp _ _)
    refine Entails.trans ?_ (hTailPost pc' rb2 hPc' hCs02)
    refine Entails.trans
      (Q := regsOwn rb2 ∗ StackBelow (rb0.sp - 8#64) tailCap ∗
        ((∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals) ∗
          spec.post (envGetList env argVars) (readCallConvRets cc rb2)) ∗
        arm64TpidrOwnOpt useTpidr tp)
      (by dsimp only [FrameCall]; sep_perm) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hWand))

public section

theorem frameChunksTopNonAllocaBytes_le :
    ∀ (chunks : List FrameChunk), frameChunksTopNonAllocaBytes chunks ≤ frameChunksBytes chunks
  | [] => Nat.le_refl 0
  | c :: cs => by
      unfold frameChunksTopNonAllocaBytes
      split
      · exact Nat.le_refl _
      · have ih := frameChunksTopNonAllocaBytes_le cs
        simp only [frameChunksBytes]; omega

end -- public section

private theorem frameChunks_noLocalAllocas_uninit (entrySp : BitVec 64) :
    ∀ (chunks : List FrameChunk) (curOff : Int),
      frameChunksNoLocalAllocas chunks = true →
      frameChunksBytes chunks ≤ 2 ^ 64 →
      (frameChunksPadRes entrySp curOff chunks ∗
       freeSlotsRes entrySp (frameChunksInitSlots curOff chunks)) =
      ptsToUninit (entrySp + intToBv64 curOff) (frameChunksBytes chunks)
  | [], curOff, _, _ => by
      simp [frameChunksPadRes, frameChunksInitSlots, freeSlotsRes, frameChunksBytes,
        ptsToUninit_zero]
  | .localAlloca _ _ :: _, _, hNo, _ => by
      simp [frameChunksNoLocalAllocas] at hNo
  | .saved :: cs, curOff, hNo, hBound => by
      simp only [frameChunksNoLocalAllocas, List.all_cons, Bool.true_and] at hNo
      simp only [frameChunksBytes, FrameChunk.bytes] at hBound ⊢
      have hRest := frameChunks_noLocalAllocas_uninit entrySp cs (curOff + 8) hNo (by omega)
      have hAdd : entrySp + intToBv64 curOff + BitVec.ofNat 64 8 =
          entrySp + intToBv64 (curOff + 8) := by
        rw [intToBv64_add, show intToBv64 8 = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc]
      have hSplit : ptsToUninit (entrySp + intToBv64 curOff) (8 + frameChunksBytes cs) =
          (ptsToUninit (entrySp + intToBv64 curOff) 8 ∗
           ptsToUninit (entrySp + intToBv64 (curOff + 8)) (frameChunksBytes cs)) := by
        rw [← hAdd]; exact ptsToUninit_add hBound
      simp only [frameChunksPadRes, FrameChunk.bytes, frameChunksInitSlots, freeSlotsRes]
      have hOff8 : curOff + (8 : Nat) = curOff + 8 := rfl
      rw [hOff8, hSplit, ← hRest]; sep_perm
  | .pad sz :: cs, curOff, hNo, hBound => by
      simp only [frameChunksNoLocalAllocas, List.all_cons, Bool.true_and] at hNo
      simp only [frameChunksBytes, FrameChunk.bytes] at hBound ⊢
      have hRest := frameChunks_noLocalAllocas_uninit entrySp cs (curOff + (sz : Int)) hNo (by omega)
      have hAdd : entrySp + intToBv64 curOff + BitVec.ofNat 64 sz =
          entrySp + intToBv64 (curOff + (sz : Int)) := by
        rw [intToBv64_add, ← intToBv64_ofNat' sz, BitVec.add_assoc]
      have hSplit : ptsToUninit (entrySp + intToBv64 curOff) (sz + frameChunksBytes cs) =
          (ptsToUninit (entrySp + intToBv64 curOff) sz ∗
           ptsToUninit (entrySp + intToBv64 (curOff + (sz : Int))) (frameChunksBytes cs)) := by
        rw [← hAdd]; exact ptsToUninit_add hBound
      simp only [frameChunksPadRes, frameChunksInitSlots]
      rw [hSplit, ← hRest]; sep_perm

public section

theorem frameChunks_split_topNonAlloca (entrySp : BitVec 64) :
    ∀ (chunks : List FrameChunk) (curOff : Int),
      curOff + (frameChunksBytes chunks : Int) = 0 →
      frameChunksBytes chunks ≤ 2 ^ 64 →
      ∃ R : SepProp,
        (frameChunksPadRes entrySp curOff chunks ∗
         freeSlotsRes entrySp (frameChunksInitSlots curOff chunks)) =
        (R ∗ ptsToUninit (entrySp - BitVec.ofNat 64 (frameChunksTopNonAllocaBytes chunks))
          (frameChunksTopNonAllocaBytes chunks))
  | [], curOff, _, _ => by
      refine ⟨emp, ?_⟩
      simp [frameChunksPadRes, frameChunksInitSlots, freeSlotsRes,
        frameChunksTopNonAllocaBytes, ptsToUninit_zero]
  | c :: cs, curOff, hEnd, hBound => by
      by_cases hNo : frameChunksNoLocalAllocas (c :: cs) = true
      · have hTop : frameChunksTopNonAllocaBytes (c :: cs) = frameChunksBytes (c :: cs) := by
          simp [frameChunksTopNonAllocaBytes, hNo]
        have hCurEq : curOff = -(frameChunksBytes (c :: cs) : Int) := by omega
        have hBase : entrySp - BitVec.ofNat 64 (frameChunksBytes (c :: cs)) =
            entrySp + intToBv64 curOff := by
          rw [hCurEq, BitVec.sub_eq_add_neg]; simp [intToBv64, BitVec.ofInt_neg]
        refine ⟨emp, ?_⟩
        rw [hTop, hBase, emp_sepConj]
        exact frameChunks_noLocalAllocas_uninit entrySp (c :: cs) curOff hNo hBound
      · have hNoF : frameChunksNoLocalAllocas (c :: cs) = false := Bool.eq_false_iff.mpr hNo
        have hTop : frameChunksTopNonAllocaBytes (c :: cs) = frameChunksTopNonAllocaBytes cs := by
          simp [frameChunksTopNonAllocaBytes, hNoF]
        have hEndRest : (curOff + (c.bytes : Int)) + (frameChunksBytes cs : Int) = 0 := by
          simp only [frameChunksBytes] at hEnd; omega
        have hBoundRest : frameChunksBytes cs ≤ 2 ^ 64 := by
          simp only [frameChunksBytes] at hBound; omega
        rcases frameChunks_split_topNonAlloca entrySp cs (curOff + (c.bytes : Int)) hEndRest hBoundRest with
          ⟨Rcs, hRcs⟩
        rw [hTop]
        cases c with
        | localAlloca _ sz =>
            refine ⟨Rcs, ?_⟩
            simpa only [frameChunksPadRes, frameChunksInitSlots, FrameChunk.bytes] using hRcs
        | saved =>
            refine ⟨ptsToUninit (entrySp + intToBv64 curOff) 8 ∗ Rcs, ?_⟩
            simp only [FrameChunk.bytes] at hRcs
            simp only [frameChunksPadRes, frameChunksInitSlots, freeSlotsRes, FrameChunk.bytes]
            have hOff8 : curOff + (8 : Nat) = curOff + 8 := rfl
            rw [hOff8] at hRcs ⊢
            calc (frameChunksPadRes entrySp (curOff + 8) cs ∗
                    (ptsToUninit (entrySp + intToBv64 curOff) 8 ∗
                      freeSlotsRes entrySp (frameChunksInitSlots (curOff + 8) cs)))
                = (ptsToUninit (entrySp + intToBv64 curOff) 8 ∗
                    (frameChunksPadRes entrySp (curOff + 8) cs ∗
                      freeSlotsRes entrySp (frameChunksInitSlots (curOff + 8) cs))) := by sep_perm
              _ = (ptsToUninit (entrySp + intToBv64 curOff) 8 ∗
                    (Rcs ∗ ptsToUninit (entrySp - BitVec.ofNat 64 (frameChunksTopNonAllocaBytes cs))
                      (frameChunksTopNonAllocaBytes cs))) := by rw [hRcs]
              _ = ((ptsToUninit (entrySp + intToBv64 curOff) 8 ∗ Rcs) ∗
                    ptsToUninit (entrySp - BitVec.ofNat 64 (frameChunksTopNonAllocaBytes cs))
                      (frameChunksTopNonAllocaBytes cs)) := by sep_perm
        | pad sz =>
            refine ⟨ptsToUninit (entrySp + intToBv64 curOff) sz ∗ Rcs, ?_⟩
            simp only [frameChunksPadRes, frameChunksInitSlots, FrameChunk.bytes] at hRcs ⊢
            calc ((ptsToUninit (entrySp + intToBv64 curOff) sz ∗
                    frameChunksPadRes entrySp (curOff + (sz : Int)) cs) ∗
                    freeSlotsRes entrySp (frameChunksInitSlots (curOff + (sz : Int)) cs))
                = (ptsToUninit (entrySp + intToBv64 curOff) sz ∗
                    (frameChunksPadRes entrySp (curOff + (sz : Int)) cs ∗
                      freeSlotsRes entrySp (frameChunksInitSlots (curOff + (sz : Int)) cs))) := by sep_perm
              _ = (ptsToUninit (entrySp + intToBv64 curOff) sz ∗
                    (Rcs ∗ ptsToUninit (entrySp - BitVec.ofNat 64 (frameChunksTopNonAllocaBytes cs))
                      (frameChunksTopNonAllocaBytes cs))) := by rw [hRcs]
              _ = ((ptsToUninit (entrySp + intToBv64 curOff) sz ∗ Rcs) ∗
                    ptsToUninit (entrySp - BitVec.ofNat 64 (frameChunksTopNonAllocaBytes cs))
                      (frameChunksTopNonAllocaBytes cs)) := by sep_perm

end -- public section

private theorem step_atom_adrpAdd_second {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {rdBits : BitVec 32} {r1 : RelocSite} {rb : MachineRegs}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hle4 : 4 ≤ off)
    (hpair : relaxableAdrpAddAt atom (off - 4) = some (rdBits, r1))
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hrdPage : rb.readReg64 (Reg.fromZRBits (rdBits.setWidth 5)) =
      Arm64.Obj.pageOf (pl.resolveTarget r1.target r1.addend))
    (hcont : Reaches onExit ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64)
      (ctx ∗ regsOwn (rb.writeReg64 (Reg.fromZRBits (rdBits.setWidth 5))
          (pl.resolveTarget r1.target r1.addend)) ∗ R)
      post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ regsOwn rb ∗ R) post := by
  have hEx : (ctx ∗ regsOwn rb ∗ R) ⊢
      (∃ₛ slice, ⌜codeAtomRealizesSlice atom pl slice = true⌝ ∗
        ((codeAt (pl.atomAddr atom.id) slice ∗ ctx) ∗ regsOwn rb ∗ R)) := by
    have hdup : ctx ⊢ (CodeAtomLoaded atom pl ∗ ctx) :=
      Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_left ctx hctx)
    refine Entails.trans (sepConj_mono_left (regsOwn rb ∗ R) hdup) ?_
    unfold CodeAtomLoaded
    refine Entails.trans (Q := (∃ₛ slice, ⌜codeAtomRealizesSlice atom pl slice = true⌝ ∗
      codeAt (pl.atomAddr atom.id) slice) ∗ (ctx ∗ regsOwn rb ∗ R)) (by sep_perm) ?_
    refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) ?_
    exact sepExists_mono fun slice => Entails.of_eq (by sep_perm)
  refine Reaches.mono_pre hEx ?_
  refine Reaches.exists_left fun slice => Reaches.pure_left fun hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have hextr := codeAtomRealizesSlice_adrpAdd hreal hpair
  dsimp only at hextr
  rcases hextr with ⟨hoff0_align, hoff0_bound8, hcases⟩
  have hSub4 : (off - 4) + 4 = off := Nat.sub_add_cancel hle4
  -- Extract word properties from `relaxableAdrpAddAt`
  have hProps :
      (word32OfBytesLE atom.bytes off &&& 0xffc00000#32 = 0x91000000#32) ∧
      ((word32OfBytesLE atom.bytes off).extractLsb' 0 5 = rdBits.setWidth 5) ∧
      ((word32OfBytesLE atom.bytes off).extractLsb' 5 5 = rdBits.setWidth 5) ∧
      (rdBits.setWidth 5 ≠ 31#5) := by
    unfold relaxableAdrpAddAt at hpair
    rw [hSub4] at hpair
    cases hrel0 : relocSiteAt atom.relocs (off - 4) with
    | none => rw [hrel0] at hpair; simp at hpair
    | some r1' =>
        rw [hrel0] at hpair; dsimp only at hpair
        cases hk : (r1'.kind != .adrpHi21) with
        | true => rw [hk] at hpair; simp at hpair
        | false =>
            rw [hk] at hpair; simp only [Bool.false_eq_true, ↓reduceIte] at hpair
            cases hrel1 : relocSiteAt atom.relocs off with
            | none => rw [hrel1] at hpair; simp at hpair
            | some r2 =>
                rw [hrel1] at hpair; dsimp only at hpair
                split at hpair
                · next hcond =>
                  injection hpair with hpair_eq
                  have hrd_eq : (word32OfBytesLE atom.bytes (off - 4) &&& 0x1f#32) = rdBits :=
                    congrArg Prod.fst hpair_eq
                  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
                    isAdrpWord, isAddImm64Word] at hcond
                  rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hw1⟩, hrd_w1_0⟩, hrd_w1_5⟩, hrd_ne⟩
                  rw [hrd_eq] at hrd_w1_0 hrd_w1_5 hrd_ne
                  have hExt0 : ∀ w : BitVec 32, w.extractLsb' 0 5 = (w &&& 0x1f#32).setWidth 5 := by
                    intro w; apply BitVec.eq_of_getLsbD_eq; intro i hi
                    have hm : (0x1f#32).getLsbD i = true := by
                      match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide
                    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
                      hi, hm, decide_true, Bool.true_and, Bool.and_true, Nat.zero_add]
                  have hExt5 : ∀ w : BitVec 32, w.extractLsb' 5 5 = ((w >>> 5) &&& 0x1f#32).setWidth 5 := by
                    intro w; apply BitVec.eq_of_getLsbD_eq; intro i hi
                    have hm : (0x1f#32).getLsbD i = true := by
                      match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide
                    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
                      BitVec.getLsbD_ushiftRight, hi, hm, decide_true, Bool.true_and, Bool.and_true,
                      Nat.add_comm]
                  have hNe31 : rdBits.setWidth 5 ≠ 31#5 := by
                    intro h31; apply hrd_ne; rw [← hrd_eq]
                    apply BitVec.eq_of_getLsbD_eq; intro i hi
                    by_cases h5 : i < 5
                    · have hb' := congrArg (fun x => x.getLsbD i) h31
                      rw [← hrd_eq] at hb'
                      have h31_5 : (31#5).getLsbD i = true := by
                        match i, h5 with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide
                      have h31_32 : (0x1f#32).getLsbD i = true := by
                        match i, h5 with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide
                      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, h5, h31_5, h31_32,
                        decide_true, Bool.true_and, Bool.and_true] at hb' ⊢
                      exact hb'
                    · have hlow : (0x1f#32).getLsbD i = false := by
                        change (31 : Nat).testBit i = false
                        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 31 < 2 ^ 5)
                          (Nat.pow_le_pow_right (by omega) (by omega)))
                      simp only [BitVec.getLsbD_and, hlow, Bool.and_false]
                  refine ⟨hw1, ?_, ?_, hNe31⟩
                  · rw [hExt0, hrd_w1_0]
                  · rw [hExt5, hrd_w1_5]
                · simp at hpair
  rcases hProps with ⟨hw1_hdr, hw1_rd, hw1_rn, hrd_ne31⟩
  let base := pl.atomAddr atom.id
  let pc0 := base + BitVec.ofNat 64 (off - 4)
  let pc := base + BitVec.ofNat 64 off
  let t := pl.resolveTarget r1.target r1.addend
  let idx := rdBits.setWidth 5
  have hpc_eq : pc0 + 4#64 = pc := by
    dsimp only [pc0, pc]
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hlt264 : off < 2 ^ 64 := by omega
    omega
  have halign_pc : pc.toNat % 4 = 0 := by
    have hBase4 : base.toNat % 4 = 0 := by
      have h1 : base.toNat % Nat.max atom.align 4 = 0 := hb.2.2.1
      have h2 : 4 ∣ Nat.max atom.align 4 := Nat.dvd_of_mod_eq_zero halign_atom
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h2 (Nat.dvd_of_mod_eq_zero h1))
    have hoff_align : off % 4 = 0 := by omega
    have hlt264 : off < 2 ^ 64 := by omega
    dsimp only [pc]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt264]
    have hpow : 4 ∣ 2 ^ 64 := by decide
    rw [Nat.mod_mod_of_dvd _ hpow]
    omega
  have hcode1 : (codeAt base slice ∗ ctx) ⊢ codeAt pc (leBytes32 (word32OfBytesLE slice off)) := by
    refine Entails.trans (sepConj_elim_left _ ctx) ?_
    exact @codeAt_word_of_slice_core SepProp _ codeAt (fun {_ _ _} h => codeAt_append h)
      base slice off (by omega) (by omega)
  have hdrop : ∀ Q, ((codeAt base slice ∗ ctx) ∗ Q) ⊢ (ctx ∗ Q) := fun Q =>
    sepConj_mono_left Q (sepConj_elim_right _ ctx)
  have hzr_gpr : Reg.fromZRBits idx = .gpr idx := by
    dsimp only [idx]; simp [Reg.fromZRBits, beq_eq_false_iff_ne.mpr hrd_ne31]
  have hsp_gpr : Reg.fromSPBits idx = .gpr idx := by
    dsimp only [idx]; simp [Reg.fromSPBits, beq_eq_false_iff_ne.mpr hrd_ne31]
  rw [hSub4] at hcases
  rcases hcases with ⟨_, _, hwElf1⟩ | ⟨hrange, _, hwElf1⟩
  · -- Unrelaxed `ADD :lo12:`
    rw [hwElf1] at hcode1
    rcases decode_addLo12Word_eval (pc := pc) (target := t) rb hw1_hdr with ⟨inst1, hdec1, hev1⟩
    dsimp only [idx, t] at hzr_gpr hsp_gpr hev1 ⊢
    have hsum : Arm64.Obj.pageOf (pl.resolveTarget r1.target r1.addend) +
        (pl.resolveTarget r1.target r1.addend &&& 0xfff#64) =
        pl.resolveTarget r1.target r1.addend :=
      AtomSep.Pure.pageOf_add_lo12Of _
    rw [hw1_rd, hw1_rn, hsp_gpr, ← hzr_gpr, hrdPage, hsum] at hev1
    exact Reaches.step_pure_in_ctx hcode1 halign_pc hdec1 hev1
      (hcpu := by rw [Option.some.inj (hdec1.symm.trans (decode_addLo12Word hw1_hdr))]; rfl)
      (Reaches.mono_pre (hdrop _) hcont)
  · -- Linker-relaxed `ADR`
    rw [hpc_eq] at hwElf1 hrange
    rw [hwElf1] at hcode1
    have hAdrHdr : adrTemplate rdBits &&& 0x9f000000#32 = 0x10000000#32 := by
      unfold adrTemplate
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases h5 : i < 5
      · have h0 : (0x9f000000#32).getLsbD i = false := by
          match i, h5 with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide
        have h1 : (0x10000000#32).getLsbD i = false := by
          match i, h5 with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide
        simp [BitVec.getLsbD_and, h0, h1]
      · have hm : (0x1f#32).getLsbD i = false := by
          change (31 : Nat).testBit i = false
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 31 < 2 ^ 5)
            (Nat.pow_le_pow_right (by omega) (by omega)))
        have hEq : (0x10000000#32 &&& 0x9f000000#32) = 0x10000000#32 := by decide
        have hBit := congrArg (fun x => x.getLsbD i) hEq
        simp only [BitVec.getLsbD_and] at hBit
        simp [BitVec.getLsbD_and, BitVec.getLsbD_or, hm, hBit]
    have hAdrRd : (adrTemplate rdBits).extractLsb' 0 5 = idx := by
      unfold adrTemplate
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h0 : (0x10000000#32).getLsbD i = false := by
        match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide
      have hm : (0x1f#32).getLsbD i = true := by
        match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide
      simp only [idx, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
        BitVec.getLsbD_setWidth, Nat.zero_add, hi, h0, hm, decide_true, Bool.true_and,
        Bool.and_true, Bool.false_or]
    rcases decode_adrWord_eval (pc := pc) (target := t) rb hAdrHdr hrange with ⟨inst1, hdec1, hev1⟩
    rw [hAdrRd] at hev1
    exact Reaches.step_pure_in_ctx hcode1 halign_pc hdec1 hev1
      (hcpu := by rw [Option.some.inj (hdec1.symm.trans (decode_adrWord hAdrHdr hrange))]; rfl)
      (Reaches.mono_pre (hdrop _) hcont)

public section

theorem checkArm64AtomStandaloneReloc_step
    {useTpidr : Bool}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {hints : Arm64AtomHints} {off : Nat} {r : RelocSite}
    {st st' : Arm64StepState} {remOps opsRest : List Op}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {fs : FrameState Arm64Loc}
    {env : List Val} {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hRel : relocSiteAt atom.relocs off = some r)
    (hNotSimd : isStandaloneSimdLdst r.kind (word32OfBytesLE atom.bytes off) = false)
    (hChk : checkArm64AtomStandaloneReloc atom cc hints off r st remOps = some (st', opsRest))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend)
    (hCont : ∀ (s' : _root_.Arm64.State) (env' : List Val),
      (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr s' ∗
        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
          opsRest env' k) ⊢
      WpAtEff (fun out _ => onExit out) ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64) cont) :
    (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
        remOps env k) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) cont := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  let w0 := word32OfBytesLE atom.bytes off
  let targetAddr := pl.resolveTarget r.target r.addend
  let rb := MachineRegs.ofState s
  simp only [checkArm64AtomStandaloneReloc] at hChk
  cases remOps with
  | nil => simp at hChk
  | cons op0 opsTail =>
  have hOp0 : ∃ sym symAddend, op0 = .pure (.symAddr sym symAddend) [] := by
    cases op0 with
    | pure pop0 args0 =>
        cases pop0 with
        | symAddr sym symAddend =>
            cases args0 with
            | nil => exact ⟨sym, symAddend, rfl⟩
            | cons _ _ => simp at hChk
        | _ => simp at hChk
    | _ => simp at hChk
  rcases hOp0 with ⟨sym, symAddend, rfl⟩
  cases hFind : hints.dataRefs.find? (fun d =>
      (d.sym == sym) && (d.symAddend == symAddend) &&
      (d.target == r.target) && (d.addend == r.addend)) with
  | none => simp only [hFind] at hChk; cases hChk
  | some desc =>
  simp only [hFind] at hChk
  cases hOps : standaloneRelocOps? atom cc off r sym symAddend st with
  | none => simp only [hOps] at hChk; cases hChk
  | some pOps =>
  rcases pOps with ⟨expected, st1⟩
  simp only [hOps] at hChk
  cases hStrip : stripArm64OpsPrefix expected (.pure (.symAddr sym symAddend) [] :: opsTail) with
  | none => simp only [hStrip] at hChk; cases hChk
  | some rest1 =>
  simp only [hStrip, Option.some.injEq, Prod.mk.injEq] at hChk
  rcases hChk with ⟨hStEq, hRestEq⟩; subst st1; subst rest1
  have hRemEq : (.pure (.symAddr sym symAddend) [] :: opsTail) = expected ++ opsRest :=
    stripArm64OpsPrefix_sound hStrip
  have hDescMem : desc ∈ hints.dataRefs := List.mem_of_find?_eq_some hFind
  have hFindPred := List.find?_some hFind
  simp only [Bool.and_eq_true, beq_iff_eq] at hFindPred
  rcases hFindPred with ⟨⟨⟨hSymEq, hSymAddEq⟩, hTgtEq⟩, hAddEq⟩
  have hAddrEq : envCtx.symAddr sym + BitVec.ofInt 64 symAddend = targetAddr := by
    dsimp only [targetAddr]; rw [← hSymEq, ← hSymAddEq, ← hTgtEq, ← hAddEq]; exact hDataRefs desc hDescMem
  have hCtxExtract : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢
      (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
       effErased ∗ arm64ModeCtx .erased ∗ ctx) := by
    haveI : SepPersistent (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx)) :=
      l1Ctx_pers (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx)
    have hEff : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢ effErased := by
      simp only [l1Ctx, v4_sepConj, v4_pers]
      exact Entails.trans (sepConj_elim_left _ _)
        (Entails.trans (pers_elim _) (sepConj_elim_left _ _))
    have hCtx' : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢ ctx := by
      simp only [l1Ctx, v4_sepConj, v4_pers]
      exact Entails.trans (sepConj_elim_left _ _)
        (Entails.trans (pers_elim _) (sepConj_elim_right _ _))
    have hMode : effErased ⊢ arm64ModeCtx .erased := effErased_to_channels
    ipm enter as [hL]
    ipm have [hL, hE1] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ hEff)
    ipm have [hL, hE2] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ (Entails.trans hEff hMode))
    ipm have [hL, hC1] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ hCtx')
    ipm frame!
  have hCtxExtractLdst : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢
      (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
       arm64ModeCtx .erased ∗ ctx) := by
    refine Entails.trans hCtxExtract ?_
    refine Entails.trans (Q := effErased ∗ (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
      arm64ModeCtx .erased ∗ ctx)) (by sep_perm) (sepConj_elim_right _ _)
  have hRnVal : ∀ (rn : Reg) (rnLoc : Arm64Loc) (rnVar : VarId),
      arm64GprLoc? rn = some rnLoc →
      arm64Lookup st.locMap rnLoc = some rnVar →
      @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s →
      envGet env rnVar = .int .w64 (rb.readReg64 rn) ∧ rn ≠ .sp := by
    intro rn rnLoc rnVar hGprRn hLuRn hMatch
    cases hRn : rn with
    | sp | xzr => rw [hRn] at hGprRn; simp [arm64GprLoc?] at hGprRn
    | gpr idx =>
        rw [hRn] at hGprRn; simp only [arm64GprLoc?] at hGprRn
        split at hGprRn
        · rename_i hlt; cases hGprRn
          have h1 := hMatch (.x ⟨idx.toNat, hlt⟩) rnVar hLuRn
          have hBit : BitVec.ofNat 5 idx.toNat = idx := by apply BitVec.eq_of_toNat_eq; simp
          have h2 : Arm64Loc.readMachineRegs rb (.x ⟨idx.toNat, hlt⟩) =
              .int .w64 (rb.readReg64 (.gpr idx)) := by
            simp [Arm64Loc.readMachineRegs, MachineRegs.readReg64, hBit]
          refine ⟨?_, by intro h; cases h⟩
          rw [← h1, ← Arm64Loc.readMachineRegs_ofState s, h2]
        · cases hGprRn
  unfold standaloneRelocOps? at hOps
  cases hStand : isStandaloneRelocOffset atom off with
  | false =>
      simp only [hStand, Bool.not_false, ↓reduceIte] at hOps
      split at hOps
      · rename_i hCond2
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond2
        rcases hCond2 with ⟨hKindAdd, hle4⟩
        cases hPair : relaxableAdrpAddAt atom (off - 4) with
        | none => simp only [hPair] at hOps; cases hOps
        | some pPair =>
            rcases pPair with ⟨rdBits, r1⟩
            simp only [hPair] at hOps
            split at hOps
            · rename_i hMatchPair
              simp only [Bool.and_eq_true, beq_iff_eq] at hMatchPair
              rcases hMatchPair with ⟨hTgt1, hAdd1⟩
              let rd := Reg.fromZRBits (rdBits.setWidth 5)
              cases hGprRd : arm64GprLoc? rd with
              | none => simp only [rd, hGprRd] at hOps; cases hOps
              | some rdLoc =>
                  simp only [rd, hGprRd] at hOps
                  cases hLuRd : arm64Lookup st.locMap rdLoc with
                  | none => simp only [hLuRd] at hOps; cases hOps
                  | some rnVar =>
                      simp only [hLuRd] at hOps
                      cases hGpr : checkGprWriteUpdate cc st rd (LocMap.shift st.locMap 4) 3 with
                      | none => simp only [rd, hGpr] at hOps; cases hOps
                      | some lm' =>
                          simp only [rd, hGpr, Option.some.injEq, Prod.mk.injEq] at hOps
                          rcases hOps with ⟨rfl, rfl⟩
                          rw [hRemEq]
                          rw [wpOps_append arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out) _ opsRest env k]
                          let pageVal : BitVec 64 := Arm64.Obj.pageOf targetAddr
                          let rb' := rb.writeReg64 rd targetAddr
                          let s' := arm64ApplyRegs rb' s
                          have hPageEq : targetAddr &&& ~~~0xfff#64 = pageVal := rfl
                          have hTgt1Eq : pl.resolveTarget r1.target r1.addend = targetAddr := by
                            dsimp only [targetAddr]; rw [hTgt1, hAdd1]
                          simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
                            arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure, arm64StateOwnOpt]
                          refine Entails.trans (sepConj_mono_left _ hCtxExtract) ?_
                          refine Entails.trans
                            (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                                s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
                              (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                               effErased ∗ ctx ∗ regsOwn rb ∗
                               arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
                               PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                               retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                               wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                 [.pure (.symAddr sym symAddend) [], .pure (.const .w64 (~~~0xfff#64)) [],
                                  .pure (.bin .and .w64) [1, 0], .pure (.cmp .eq .w64) [rnVar + 3, 0],
                                  .assert 0] env
                                 (fun env' => wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                   (fun out _ => onExit out) opsRest env' k)))
                            (by dsimp only [rb]; sep_perm)
                            (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ => ?_)
                          have hRnEq := (hRnVal rd rdLoc rnVar hGprRd hLuRd hMatch).1
                          let pushed : List Val :=
                            [.bool (rb.readReg64 rd == pageVal), .int .w64 pageVal,
                             .int .w64 (~~~0xfff#64), .int .w64 targetAddr]
                          have hWpEq :
                              wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                [.pure (.symAddr sym symAddend) [], .pure (.const .w64 (~~~0xfff#64)) [],
                                 .pure (.bin .and .w64) [1, 0], .pure (.cmp .eq .w64) [rnVar + 3, 0],
                                 .assert 0] env
                                (fun env' => wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                  (fun out _ => onExit out) opsRest env' k) =
                              (⌜rb.readReg64 rd = pageVal⌝ ∗
                                wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                  opsRest (pushed ++ env) k) := by
                            have hSymArch : arm64V4Arch.symAddr envCtx sym = envCtx.symAddr sym := rfl
                            simp only [wpOps, wpOp, evalCorePureOp, evalBinOp, evalCmpPred, envGetList, envGet,
                              List.map, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
                              List.getElem?_cons_succ, Option.getD_some, argAt, Val.asInt, Val.asBool,
                              BinOp.isDiv, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
                              v4_sepConj, v4_pure, hSymArch, hAddrEq, hPageEq]
                            have hEnvRn : env[rnVar]?.getD (.int .w64 0#64) = .int .w64 (rb.readReg64 rd) := by
                              simpa [envGet, List.getD_eq_getElem?_getD] using hRnEq
                            rw [hEnvRn]
                            simp only [beq_iff_eq]; rfl
                          rw [hWpEq]
                          refine Entails.trans
                            (Q := ⌜rb.readReg64 rd = pageVal⌝ ∗
                              ((effErased ∗ ctx ∗ regsOwn rb) ∗
                                (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                                 arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
                                 PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                 retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                                 wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                   opsRest (pushed ++ env) k)))
                            (by sep_perm)
                            (pure_sepConj_elim_left fun hRdPage => ?_)
                          have hReach : Reaches onExit pc (ctx ∗ regsOwn rb ∗ emp)
                              (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn rb') := by
                            have hRdPage1 : rb.readReg64 (Reg.fromZRBits (rdBits.setWidth 5)) =
                                Arm64.Obj.pageOf (pl.resolveTarget r1.target r1.addend) := by
                              rw [hTgt1Eq]; exact hRdPage
                            refine step_atom_adrpAdd_second hCode hle4 hPair hAlignAtom hRdPage1 ?_
                            rw [hTgt1Eq]
                            exact Reaches.mono_pre
                              (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
                              (Reaches.refl onExit (pc + 4#64) (regsOwn rb'))
                          have hWpStep : (effErased ∗ ctx ∗ regsOwn rb) ⊢
                              WpAtEff (fun out _ => onExit out) pc (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn rb') := by
                            have h1 := wpAtEff_of_reachesEff (reaches_iff_reachesEff_erased.mp hReach)
                            exact Entails.trans (sepConj_mono_right _ (Entails.of_eq (by sep_perm))) h1
                          let FrameR :=
                            l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                            arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
                            PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                            retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                            wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                              opsRest (pushed ++ env) k
                          have hFramed := Entails.trans (sepConj_mono_left FrameR hWpStep) (wpAtEff_frame FrameR)
                          refine Entails.trans (Entails.trans hFramed (Entails.of_eq (sepConj_emp _).symm)) ?_
                          refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_))
                            wpAtEff_bind
                          refine Entails.trans (sepConj_elim_right _ _) ?_
                          rw [sepConj_assoc]
                          refine pure_sepConj_elim_left fun hPc' => ?_; subst hPc'
                          have hWrite := l1StepRel_gprWrite_step (useTpidr := useTpidr) (cc := cc) (fs := fs) (st := st)
                            (w := .W64) (rd := rd) (val := targetAddr) (n := 4) (valVar := 3) (lm' := lm')
                            (pushed := pushed) (env := env) (s := s) hMatch rfl rfl hGpr
                          rcases hWrite with ⟨hMatch', hSp', hTls', hPresEq, hRetEq⟩
                          have hState' : arm64StateOwnOpt useTpidr s' = (regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) := by
                            simp [arm64StateOwnOpt, s', arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
                          refine Entails.trans ?_ (hCont s' (pushed ++ env))
                          simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
                            arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure, hState']
                          change _ ⊢ (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                            (⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc lm' (pushed ++ env) s' ∧
                                s'.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s'.tpidrEl0 = tp⌝ ∗
                              (regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗ emp ∗
                              PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s' ∗
                              retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s') ∗ _)
                          have hPresEq' : PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s' =
                              PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s := hPresEq
                          have hRetEq' : retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s' =
                              retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s := hRetEq
                          rw [hPresEq', hRetEq']
                          refine Entails.trans (Q := l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                            (((regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗ emp ∗
                              PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                              retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s) ∗
                             wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                               opsRest (pushed ++ env) k))
                            (by dsimp only [FrameR]; sep_perm) ?_
                          refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
                          exact pure_sepConj_intro_left ⟨hMatch', hSp'.trans hSpEq, hTls'.trans hTlsEq⟩ Entails.rfl
            · cases hOps
      · cases hOps
  | true =>
  simp only [hStand, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOps
  rw [hRemEq]
  rw [wpOps_append arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out) expected opsRest env k]
  cases hKind : r.kind with
  | adrpHi21 =>
      simp only [hKind] at hOps
      split at hOps
      · rename_i hw0B
        have hw0 : (w0 &&& 0x9f000000#32) = 0x90000000#32 := beq_iff_eq.mp hw0B
        let rd := Reg.fromZRBits (w0.extractLsb' 0 5)
        cases hGpr : checkGprWriteUpdate cc st rd (LocMap.shift st.locMap 3) 0 with
        | none => simp only [rd, w0, hGpr] at hOps; cases hOps
        | some lm' =>
            simp only [rd, w0, hGpr, Option.some.injEq, Prod.mk.injEq] at hOps
            rcases hOps with ⟨rfl, rfl⟩
            let pageVal : BitVec 64 := Arm64.Obj.pageOf targetAddr
            let rb' := rb.writeReg64 rd pageVal
            let s' := arm64ApplyRegs rb' s
            have hPageEq : targetAddr &&& ~~~0xfff#64 = pageVal := rfl
            have hReach : Reaches onExit pc (ctx ∗ regsOwn rb ∗ emp)
                (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn rb') :=
              step_atom_single_adrp hCode hRel hKind hStand hw0 hAlignAtom
                (Reaches.mono_pre
                  (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
                  (Reaches.refl onExit (pc + 4#64) (regsOwn rb')))
            have hWpStep : (effErased ∗ ctx ∗ regsOwn rb) ⊢
                WpAtEff (fun out _ => onExit out) pc (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn rb') := by
              have h1 := wpAtEff_of_reachesEff (reaches_iff_reachesEff_erased.mp hReach)
              exact Entails.trans (sepConj_mono_right _ (Entails.of_eq (by sep_perm))) h1
            simp only [wpOps, wpOp, evalCorePureOp, evalBinOp, envGetList, envGet, List.map,
              List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
              Option.getD_some, argAt, Val.asInt, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte,
              ↓reduceDIte,
              L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
              arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure, arm64StateOwnOpt]
            have hSymArch : arm64V4Arch.symAddr envCtx sym = envCtx.symAddr sym := rfl
            rw [hSymArch, hAddrEq, hPageEq]
            let pushed : List Val := [.int .w64 pageVal, .int .w64 (~~~0xfff#64), .int .w64 targetAddr]
            refine Entails.trans (sepConj_mono_left _ hCtxExtract) ?_
            refine Entails.trans
              (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                  s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
                ((effErased ∗ ctx ∗ regsOwn rb) ∗
                  (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                   arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
                   PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                   retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                   wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                     opsRest (pushed ++ env) k)))
              (by dsimp only [rb, pushed]; sep_perm)
              (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ => ?_)
            let FrameR :=
              l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
              arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
              PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
              retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
              wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                opsRest (pushed ++ env) k
            have hFramed := Entails.trans (sepConj_mono_left FrameR hWpStep) (wpAtEff_frame FrameR)
            refine Entails.trans (Entails.trans hFramed (Entails.of_eq (sepConj_emp _).symm)) ?_
            refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_))
              wpAtEff_bind
            refine Entails.trans (sepConj_elim_right _ _) ?_
            rw [sepConj_assoc]
            refine pure_sepConj_elim_left fun hPc' => ?_; subst hPc'
            have hWrite := l1StepRel_gprWrite_step (useTpidr := useTpidr) (cc := cc) (fs := fs) (st := st)
              (w := .W64) (rd := rd) (val := pageVal) (n := 3) (lm' := lm')
              (pushed := pushed) (env := env) (s := s) hMatch rfl rfl hGpr
            rcases hWrite with ⟨hMatch', hSp', hTls', hPresEq, hRetEq⟩
            have hState' : arm64StateOwnOpt useTpidr s' = (regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) := by
              simp [arm64StateOwnOpt, s', arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
            refine Entails.trans ?_ (hCont s' (pushed ++ env))
            simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
              arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure, hState']
            change _ ⊢ (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
              (⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc lm' (pushed ++ env) s' ∧
                  s'.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s'.tpidrEl0 = tp⌝ ∗
                (regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗ emp ∗
                PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s' ∗
                retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s') ∗ _)
            have hPresEq' : PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s' =
                PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s := hPresEq
            have hRetEq' : retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s' =
                retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s := hRetEq
            rw [hPresEq', hRetEq']
            refine Entails.trans (Q := l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
              ((regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗ emp ∗
                PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s) ∗
              wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                opsRest (pushed ++ env) k) (by dsimp only [FrameR]; sep_perm) ?_
            exact sepConj_mono_right _ (sepConj_mono_left _
              (pure_sepConj_intro_left ⟨hMatch', hSp'.trans hSpEq, hTls'.trans hTlsEq⟩ Entails.rfl))
      · cases hOps
  | addLo12 =>
      simp only [hKind] at hOps
      split at hOps
      · rename_i hw0B
        have hw0 : (w0 &&& 0xffc00000#32) = 0x91000000#32 := beq_iff_eq.mp hw0B
        let rd := Reg.fromSPBits (w0.extractLsb' 0 5)
        let rn := Reg.fromSPBits (w0.extractLsb' 5 5)
        cases hGprRn : arm64GprLoc? rn with
        | none => simp only [rn, w0, hGprRn] at hOps; cases hOps
        | some rnLoc =>
        simp only [rn, w0, hGprRn] at hOps
        cases hLuRn : arm64Lookup st.locMap rnLoc with
        | none => simp only [hLuRn] at hOps; cases hOps
        | some rnVar =>
        simp only [hLuRn] at hOps
        cases hGpr : checkGprWriteUpdate cc st rd (LocMap.shift st.locMap 4) 0 with
        | none => simp only [rd, w0, hGpr] at hOps; cases hOps
        | some lm' =>
            simp only [rd, w0, hGpr, Option.some.injEq, Prod.mk.injEq] at hOps
            rcases hOps with ⟨rfl, rfl⟩
            let resVal : BitVec 64 := rb.readReg64 rn + Arm64.Obj.lo12Of targetAddr
            let rb' := rb.writeReg64 rd resVal
            let s' := arm64ApplyRegs rb' s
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
            simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
              arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure, arm64StateOwnOpt]
            refine Entails.trans (sepConj_mono_left _ hCtxExtract) ?_
            refine Entails.trans
              (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                  s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
                ((effErased ∗ ctx ∗ regsOwn rb) ∗
                  (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                   arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
                   PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                   retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                   wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                     [.pure (.symAddr sym symAddend) [], .pure (.const .w64 0xfff#64) [],
                      .pure (.bin .and .w64) [1, 0], .pure (.bin .add .w64) [rnVar + 3, 0]] env
                     (fun env' => wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                       (fun out _ => onExit out) opsRest env' k))))
              (by dsimp only [rb]; sep_perm)
              (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ => ?_)
            have hRnEq := (hRnVal rn rnLoc rnVar hGprRn hLuRn hMatch).1
            have hLo12 : targetAddr &&& 0xfff#64 = Arm64.Obj.lo12Of targetAddr := rfl
            let pushed : List Val :=
              [.int .w64 resVal, .int .w64 (Arm64.Obj.lo12Of targetAddr),
               .int .w64 0xfff#64, .int .w64 targetAddr]
            have hWpEq :
                wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                  [.pure (.symAddr sym symAddend) [], .pure (.const .w64 0xfff#64) [],
                   .pure (.bin .and .w64) [1, 0], .pure (.bin .add .w64) [rnVar + 3, 0]] env
                  (fun env' => wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                    (fun out _ => onExit out) opsRest env' k) =
                wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                  opsRest (pushed ++ env) k := by
              have hSymArch : arm64V4Arch.symAddr envCtx sym = envCtx.symAddr sym := rfl
              simp only [wpOps, wpOp, evalCorePureOp, evalBinOp, envGetList, envGet, List.map,
                List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
                Option.getD_some, argAt, Val.asInt, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte,
                ↓reduceDIte, hSymArch, hAddrEq, hLo12]
              have hEnvRn : env[rnVar]?.getD (.int .w64 0#64) = .int .w64 (rb.readReg64 rn) := by
                simpa [envGet, List.getD_eq_getElem?_getD] using hRnEq
              rw [hEnvRn]; rfl
            rw [hWpEq]
            let FrameR :=
              l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
              arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
              PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
              retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
              wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                opsRest (pushed ++ env) k
            have hFramed := Entails.trans (sepConj_mono_left FrameR hWpStep) (wpAtEff_frame FrameR)
            refine Entails.trans (Entails.trans hFramed (Entails.of_eq (sepConj_emp _).symm)) ?_
            refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_))
              wpAtEff_bind
            refine Entails.trans (sepConj_elim_right _ _) ?_
            rw [sepConj_assoc]
            refine pure_sepConj_elim_left fun hPc' => ?_; subst hPc'
            have hWrite := l1StepRel_gprWrite_step (useTpidr := useTpidr) (cc := cc) (fs := fs) (st := st)
              (w := .W64) (rd := rd) (val := resVal) (n := 4) (lm' := lm')
              (pushed := pushed) (env := env) (s := s) hMatch rfl rfl hGpr
            rcases hWrite with ⟨hMatch', hSp', hTls', hPresEq, hRetEq⟩
            have hState' : arm64StateOwnOpt useTpidr s' = (regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) := by
              simp [arm64StateOwnOpt, s', arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
            refine Entails.trans ?_ (hCont s' (pushed ++ env))
            simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
              arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure, hState']
            have hPresEq' : PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s' =
                PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s := hPresEq
            have hRetEq' : retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s' =
                retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s := hRetEq
            rw [hPresEq', hRetEq']
            refine Entails.trans (Q := l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
              ((regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗ emp ∗
                PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s) ∗
              wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                opsRest (pushed ++ env) k) (by dsimp only [FrameR]; sep_perm) ?_
            exact sepConj_mono_right _ (sepConj_mono_left _
              (pure_sepConj_intro_left ⟨hMatch', hSp'.trans hSpEq, hTls'.trans hTlsEq⟩ Entails.rfl))
      · cases hOps
  | ldst64Lo12 =>
      simp only [hKind] at hOps
      let rt := Reg.fromZRBits (w0.extractLsb' 0 5)
      let rn := Reg.fromSPBits (w0.extractLsb' 5 5)
      cases hGprRn : arm64GprLoc? rn with
      | none => simp only [rn, w0, hGprRn] at hOps; cases hOps
      | some rnLoc =>
      simp only [rn, w0, hGprRn] at hOps
      cases hLuRn : arm64Lookup st.locMap rnLoc with
      | none => simp only [hLuRn] at hOps; cases hOps
      | some rnVar =>
      simp only [hLuRn] at hOps
      -- Extract `wElf`, `Lo12Aligned 3 targetAddr`, and `wElf = lo12Word 3 w0 targetAddr`
      refine Entails.trans (sepConj_mono_left _ hCtxExtractLdst) ?_
      refine Entails.trans (Q := ctx ∗ _) (by sep_perm) ?_
      refine Entails.trans (sepConj_mono_left _ (Entails.trans hCode
        (codeAtomLoaded_word_singleReloc hRel hStand hAlignAtom))) ?_
      rw [sepExists_sepConj_left]; apply sepExists_elim; intro wElf
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hSingle, hPcAl⟩ => ?_
      have hSingleComp := (singleRelocRealizesWord_iff _ _ _ _ _ _ _).mpr hSingle
      simp only [singleRelocRealizesWord, hKind, Bool.and_eq_true, lo12AlignedBV_iff, beq_iff_eq] at hSingleComp
      rcases hSingleComp with ⟨hLoAl, hWElfEq⟩
      let ea := rb.readReg64 rn + (targetAddr &&& 0xfff#64)
      let pEa : List Val :=
        [.int .w64 ea, .int .w64 (targetAddr &&& 0xfff#64), .int .w64 0xfff#64, .int .w64 targetAddr]
      -- Unpack `L1StepRel`
      simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
        arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure]
      refine Entails.trans (Q :=
        ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
          s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗ _)
        (by sep_perm) (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ => ?_)
      rcases hRnVal rn rnLoc rnVar hGprRn hLuRn hMatch with ⟨hRnEq, hRnNeSp⟩
      have hEaWp : ∀ (k0 : List Val → SepProp),
          wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
            [.pure (.symAddr sym symAddend) [], .pure (.const .w64 0xfff#64) [],
             .pure (.bin .and .w64) [1, 0], .pure (.bin .add .w64) [rnVar + 3, 0]] env k0 =
          k0 (pEa ++ env) := by
        intro k0
        have hSymArch : arm64V4Arch.symAddr envCtx sym = envCtx.symAddr sym := rfl
        simp only [wpOps, wpOp, evalCorePureOp, evalBinOp, envGetList, envGet, List.map,
          List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, argAt, Val.asInt, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte,
          ↓reduceDIte, hSymArch, hAddrEq]
        have hEnvRn : env[rnVar]?.getD (.int .w64 0#64) = .int .w64 (rb.readReg64 rn) := by
          simpa [envGet, List.getD_eq_getElem?_getD] using hRnEq
        rw [hEnvRn]; rfl
      split at hOps
      · -- LDR Xt, [Xn, #:lo12:sym]
        rename_i hwHdrB
        have hwHdr : (w0 &&& 0xffc00000#32) = 0xf9400000#32 := beq_iff_eq.mp hwHdrB
        cases hGpr : checkGprWriteUpdate cc st rt (LocMap.shift st.locMap 5) 0 with
        | none => simp only [rt, w0, hGpr] at hOps; cases hOps
        | some lm' =>
            simp only [rt, w0, hGpr, Option.some.injEq, Prod.mk.injEq] at hOps
            rcases hOps with ⟨rfl, rfl⟩
            let insn : Instr := .ldr .W64 .X64 false rt (.Offset rn (targetAddr &&& 0xfff#64))
            have hDec : _root_.Arm64.decode wElf = some insn := by
              rw [hWElfEq]; exact decode_ldstLo12Word_ldr64 hwHdr hLoAl
            have hDecoded : codeAt pc (leBytes32 wElf) ⊢ arm64DecodedAt pc insn := by
              unfold arm64DecodedAt
              refine Entails.trans ?_ (sepExists_intro _ wElf)
              exact pure_sepConj_intro_left ⟨hPcAl, hDec, fun h => by dsimp only [insn] at h; cases h⟩ Entails.rfl
            rw [wpOps_append arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out), hEaWp]
            simp only [wpOps, wpOp, arm64V4Arch_emitLeak_erased, v4_sepConj, v4_sepOr,
              v4_sepExistsT, v4_sepForallT, v4_sepImp, v4_pure, v4_ptsTo, v4_ptsToUninit,
              MemW.bytes, envGet, List.getD_eq_getElem?_getD, List.cons_append,
              List.getElem?_cons_zero, Option.getD_some, Val.as64, pEa]
            refine Entails.trans (Q :=
              (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
               arm64ModeCtx .erased ∗
               codeAt pc (leBytes32 wElf) ∗
               arm64StateOwnOpt useTpidr s ∗
               PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
               retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s) ∗
              uninitBupd arm64V4Arch.logic
                ((∃ₛ dq : Dfrac, ∃ₛ bs : List (BitVec 8),
                    ⌜bs.length = 8⌝ ∗ ptsTo ea dq bs ∗
                    (ptsTo ea dq bs -∗
                      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                        opsRest (Val.decodeLE .w64 bs :: (pEa ++ env)) k)) ∨ₛ
                 (ptsToUninit ea 8 ∗
                    ∀ₛ bs : List (BitVec 8), ⌜bs.length = 8⌝ -∗ ptsTo ea .full bs -∗
                      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                        opsRest (Val.decodeLE .w64 bs :: (pEa ++ env)) k)))
              (by dsimp only [pEa, pc]; sep_perm) ?_
            refine wpAtEff_load_branch_erased fun dq bs hLenBs => ?_
            let rawVal := AtomSep.decodeMemSizedPure .X64 false bs 0
            let rb' := rb.writeReg .W64 rt rawVal
            let s' := arm64ApplyRegs rb' s
            have hSpChk : AtomSep.checkMemSPAligned insn rb = true := by
              dsimp only [insn, AtomSep.checkMemSPAligned, AtomSep.checkAddrSPAlignedPure]
              cases hRn : rn with
              | sp => exact absurd hRn hRnNeSp
              | gpr _ | xzr => rfl
            have hStep := arm64_step_mem_read_wp_opt useTpidr .erased (onExit := fun out _ => onExit out)
              (pc := pc) (nextPc := pc + 4#64) (ea := ea) (insn := insn) (s := s) (rb' := rb')
              (dq := dq) (width := 8) (bs := bs) (tr := tr) (effs := [.memRead ea 8])
              hSpChk rfl hLenBs rfl rfl rfl rfl
            simp only [arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased] at hStep
            let FrameLdr :=
              l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
              PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
              retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
              (ptsTo ea dq bs -∗
                wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                  opsRest (Val.decodeLE .w64 bs :: (pEa ++ env)) k)
            refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt useTpidr) (pc1 := pc + 4#64)
              (mid := (arm64StateOwnOpt useTpidr s' ∗ emp ∗ ptsTo ea dq bs) ∗ FrameLdr) ?_ ?_
            · refine Entails.trans (Q :=
                (arm64ModeCtx .erased ∗ emp ∗ codeAt pc (leBytes32 wElf) ∗ emp ∗
                  arm64StateOwnOpt useTpidr s ∗ emp ∗ ptsTo ea dq bs) ∗ FrameLdr)
                (by dsimp only [FrameLdr]; sep_perm) ?_
              refine L0Machine.wpAtEffAt_frame (arm64L0MachineOpt useTpidr) FrameLdr ?_
              exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hDecoded))) hStep
            · have hWrite := l1StepRel_gprWrite_step (useTpidr := useTpidr) (cc := cc) (fs := fs) (st := st)
                (w := .W64) (rd := rt) (val := rawVal) (n := 5) (lm' := lm')
                (pushed := Val.decodeLE .w64 bs :: pEa) (env := env) (s := s) hMatch rfl rfl hGpr
              rcases hWrite with ⟨hMatch', hSp', hTls', hPresEq, hRetEq⟩
              rw [arm64L0MachineOpt_wpAtEff_eq]
              refine Entails.trans ?_ (hCont s' (Val.decodeLE .w64 bs :: pEa ++ env))
              simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
                arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure, List.cons_append]
              have hPresEq' : PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s' =
                  PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s := hPresEq
              have hRetEq' : retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s' =
                  retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s := hRetEq
              rw [hPresEq', hRetEq']
              refine Entails.trans (Q :=
                l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                (arm64StateOwnOpt useTpidr s' ∗ emp ∗
                  PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s) ∗
                ((ptsTo ea dq bs -∗
                    wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                      opsRest (Val.decodeLE .w64 bs :: (pEa ++ env)) k) ∗ ptsTo ea dq bs))
                (by dsimp only [FrameLdr]; sep_perm) ?_
              exact sepConj_mono_right _ (sepConj_mono
                (pure_sepConj_intro_left ⟨hMatch', hSp'.trans hSpEq, hTls'.trans hTlsEq⟩ Entails.rfl)
                (sepImp_mp _ _))
      · split at hOps
        · -- STR Xt, [Xn, #:lo12:sym]
          rename_i _ hwHdrB
          have hwHdr : (w0 &&& 0xffc00000#32) = 0xf9000000#32 := beq_iff_eq.mp hwHdrB
          cases hLuRt : lookupRegOps (LocMap.shift st.locMap 4) rt with
          | none => simp only [rt, w0, hLuRt] at hOps; cases hOps
          | some pRt =>
              rcases pRt with ⟨vOps, kv, vVar⟩
              simp only [rt, w0, hLuRt, Option.some.injEq, Prod.mk.injEq] at hOps
              rcases hOps with ⟨rfl, rfl⟩
              let insn : Instr := .str .X64 rt (.Offset rn (targetAddr &&& 0xfff#64))
              have hDec : _root_.Arm64.decode wElf = some insn := by
                rw [hWElfEq]; exact decode_ldstLo12Word_str64 hwHdr hLoAl
              have hDecoded : codeAt pc (leBytes32 wElf) ⊢ arm64DecodedAt pc insn := by
                unfold arm64DecodedAt
                refine Entails.trans ?_ (sepExists_intro _ wElf)
                exact pure_sepConj_intro_left ⟨hPcAl, hDec, fun h => by dsimp only [insn] at h; cases h⟩ Entails.rfl
              have hVStep : ∃ pV : List Val, pV.length = kv ∧
                  (∀ k0, wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                    (fun out _ => onExit out) vOps (pEa ++ env) k0 = k0 (pV ++ pEa ++ env)) ∧
                  envGet (pV ++ pEa ++ env) kv = .int .w64 ea ∧
                  envGet (pV ++ pEa ++ env) vVar = .int .w64 (rb.readReg64 rt) := by
                cases hRt : rt with
                | sp =>
                    have hNotSp : Reg.fromZRBits (w0.extractLsb' 0 5) ≠ .sp := by
                      unfold Reg.fromZRBits; split <;> intro h <;> cases h
                    exact absurd hRt hNotSp
                | xzr =>
                    simp only [lookupRegOps, hRt, Option.some.injEq, Prod.mk.injEq] at hLuRt
                    rcases hLuRt with ⟨rfl, rfl, rfl⟩
                    exact ⟨[.int .w64 0#64], rfl, fun _ => rfl, rfl, rfl⟩
                | gpr idx =>
                    simp only [lookupRegOps, hRt] at hLuRt
                    cases hLoc : arm64RegOrSpLoc? (.gpr idx) with
                    | none => simp only [hLoc] at hLuRt; cases hLuRt
                    | some rtLoc =>
                        simp only [hLoc] at hLuRt
                        cases hLu : @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 4) rtLoc with
                        | none => simp only [hLu] at hLuRt; cases hLuRt
                        | some v0 =>
                            simp only [hLu, Option.some.injEq, Prod.mk.injEq] at hLuRt
                            rcases hLuRt with ⟨rfl, rfl, rfl⟩
                            rw [@LocMap.lookup_shift Arm64Loc arm64LocDecEq] at hLu
                            cases hLu0 : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap rtLoc with
                            | none => simp [hLu0] at hLu
                            | some v1 =>
                                simp only [hLu0, Option.map_some, Option.some.injEq] at hLu; subst hLu
                                have hGprRt : arm64GprLoc? (.gpr idx) = some rtLoc := hLoc
                                have hVal := (hRnVal (.gpr idx) rtLoc v1 hGprRt hLu0 hMatch).1
                                refine ⟨[], rfl, fun _ => rfl, rfl, ?_⟩
                                simpa [envGet, List.getD_eq_getElem?_getD, pEa] using hVal
              rcases hVStep with ⟨pV, hPVLen, hVWp, hEaAtKv, hValAtV⟩
              rw [List.append_assoc,
                wpOps_append arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out), hEaWp,
                wpOps_append arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out), hVWp]
              simp only [wpOps, wpOp, arm64V4Arch_emitLeak_erased, v4_sepConj, v4_bupd, v4_sepImp,
                v4_ptsTo, MemW.bytes, hEaAtKv, hValAtV, Val.as64]
              have hEnc : Val.encodeLE .w64 (.int .w64 (rb.readReg64 rt)) =
                  AtomSep.encodeMemSizedPure .X64 (rb.readReg64 rt) := rfl
              rw [hEnc]
              have hSpChk : AtomSep.checkMemSPAligned insn rb = true := by
                dsimp only [insn, AtomSep.checkMemSPAligned, AtomSep.checkAddrSPAlignedPure]
                cases hRn : rn with
                | sp => exact absurd hRn hRnNeSp
                | gpr _ | xzr => rfl
              let newBs := AtomSep.encodeMemSizedPure .X64 (rb.readReg64 rt)
              let s' := arm64ApplyRegs rb s
              have hStep := arm64_step_mem_write_wp_opt useTpidr .erased (onExit := fun out _ => onExit out)
                (pc := pc) (nextPc := pc + 4#64) (ea := ea) (insn := insn) (s := s) (rb' := rb)
                (newBs := newBs) (tr := tr) (effs := [.memWrite ea 8])
                hSpChk rfl rfl rfl
              simp only [arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased] at hStep
              refine L0Machine.wpAtEff_bupd_left (arm64L0MachineOpt useTpidr) (P' :=
                l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                arm64ModeCtx .erased ∗ codeAt pc (leBytes32 wElf) ∗ arm64StateOwnOpt useTpidr s ∗
                PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                wpWritable arm64V4Arch.logic ea 8 ∗
                (ptsTo ea .full newBs -∗
                  wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                    opsRest (pV ++ pEa ++ env) k))
                (by
                  refine Entails.trans (Q :=
                    (|==> (wpWritable arm64V4Arch.logic ea 8 ∗
                      (ptsTo ea .full newBs -∗
                        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                          opsRest (pV ++ pEa ++ env) k))) ∗
                    (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                     arm64ModeCtx .erased ∗ codeAt pc (leBytes32 wElf) ∗ arm64StateOwnOpt useTpidr s ∗
                     PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                     retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s))
                    (by sep_perm) ?_
                  exact Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))) ?_
              let FrameStr :=
                l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                (ptsTo ea .full newBs -∗
                  wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                    opsRest (pV ++ pEa ++ env) k)
              refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt useTpidr) (pc1 := pc + 4#64)
                (mid := (arm64StateOwnOpt useTpidr s' ∗ emp ∗ ptsTo ea .full newBs) ∗ FrameStr) ?_ ?_
              · refine Entails.trans (Q :=
                  (arm64ModeCtx .erased ∗ emp ∗ codeAt pc (leBytes32 wElf) ∗ emp ∗
                    arm64StateOwnOpt useTpidr s ∗ emp ∗ wpWritable arm64V4Arch.logic ea 8) ∗ FrameStr)
                  (by dsimp only [FrameStr]; sep_perm) ?_
                refine L0Machine.wpAtEffAt_frame (arm64L0MachineOpt useTpidr) FrameStr ?_
                exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hDecoded))) hStep
              · have hReadS' : ∀ l, Arm64Loc.readLoc s' l = Arm64Loc.readLoc s l := fun l => by
                  rw [arm64ApplyRegs_readLoc, Arm64Loc.readMachineRegs_ofState]
                have hSp' : s'.sp = s.sp := by
                  have h1 := hReadS' .sp
                  simp only [Arm64Loc.readLoc, Val.int.injEq, heq_eq_eq, true_and] at h1; exact h1
                have hTls' : s'.tpidrEl0 = s.tpidrEl0 := arm64ApplyRegs_tpidr rb s
                have hMatch' : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                    (LocMap.shift st.locMap (4 + kv)) (pV ++ pEa ++ env) s' := by
                  intro l v hlu
                  rw [hReadS' l]
                  rw [@LocMap.lookup_shift Arm64Loc arm64LocDecEq] at hlu
                  cases hlu0 : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap l with
                  | none => simp [hlu0] at hlu
                  | some v0 =>
                      simp only [hlu0, Option.map_some, Option.some.injEq] at hlu; subst hlu
                      have hGe : envGet ((pV ++ pEa) ++ env) (v0 + (4 + kv)) = envGet env v0 := by
                        simp only [envGet, List.getD_eq_getElem?_getD]
                        have hLen : (pV ++ pEa).length = 4 + kv := by simp [pEa, hPVLen]; omega
                        rw [List.getElem?_append_right (by omega), hLen, Nat.add_sub_cancel]
                      rw [hGe]; exact hMatch l v0 hlu0
                have hPresEq : PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s' =
                    PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s := by
                  induction st.savedMap with
                  | nil => rfl
                  | cons p rest ih =>
                      rcases p with ⟨l, st0⟩; simp only [PreservedMap.interp, ih]
                      cases st0 with
                      | spilled _ _ => rfl
                      | inReg => simp only [PreservedMap.entryRes, l0_readLoc, hReadS' l]
                have hRetEq : retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s' =
                    retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s := by
                  cases st.retState with
                  | spilled _ _ => simp [retAddrRes]
                  | inReg => cases cc.callerReturnSlot <;> simp [retAddrRes, l0_readLoc, l0_lrLoc, hReadS' .x30]
                rw [arm64L0MachineOpt_wpAtEff_eq]
                refine Entails.trans ?_ (hCont s' (pV ++ pEa ++ env))
                simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
                  arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure, hPresEq, hRetEq]
                refine Entails.trans (Q :=
                  l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                  (arm64StateOwnOpt useTpidr s' ∗ emp ∗
                    PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                    retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s) ∗
                  ((ptsTo ea .full newBs -∗
                      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                        opsRest (pV ++ pEa ++ env) k) ∗ ptsTo ea .full newBs))
                  (by dsimp only [FrameStr]; sep_perm) ?_
                exact sepConj_mono_right _ (sepConj_mono
                  (pure_sepConj_intro_left ⟨hMatch', hSp'.trans hSpEq, hTls'.trans hTlsEq⟩ (by sep_perm))
                  (sepImp_mp _ _))
        · split at hOps
          · rename_i _ _ hwD
            simp only [isStandaloneSimdLdst, hKind] at hNotSimd
            simp [hwD] at hNotSimd
          · split at hOps
            · rename_i _ _ _ hwD
              simp only [isStandaloneSimdLdst, hKind] at hNotSimd
              simp [hwD] at hNotSimd
            · cases hOps
  | ldst128Lo12 =>
      simp only [hKind] at hOps
      cases hGprRn : arm64GprLoc? (Reg.fromSPBits (w0.extractLsb' 5 5)) with
      | none => simp only [w0, hGprRn] at hOps; cases hOps
      | some rnLoc =>
          simp only [w0, hGprRn] at hOps
          cases hLuRn : arm64Lookup st.locMap rnLoc with
          | none => simp only [hLuRn] at hOps; cases hOps
          | some rnVar =>
              simp only [hLuRn] at hOps
              split at hOps
              · rename_i hwQ
                simp only [isStandaloneSimdLdst, hKind] at hNotSimd
                simp [hwQ] at hNotSimd
              · split at hOps
                · rename_i _ hwQ
                  simp only [isStandaloneSimdLdst, hKind] at hNotSimd
                  simp [hwQ] at hNotSimd
                · cases hOps
  | ldst32Lo12 =>
      simp only [hKind] at hOps
      let rt := Reg.fromZRBits (w0.extractLsb' 0 5)
      let rn := Reg.fromSPBits (w0.extractLsb' 5 5)
      cases hGprRn : arm64GprLoc? rn with
      | none => simp only [rn, w0, hGprRn] at hOps; cases hOps
      | some rnLoc =>
      simp only [rn, w0, hGprRn] at hOps
      cases hLuRn : arm64Lookup st.locMap rnLoc with
      | none => simp only [hLuRn] at hOps; cases hOps
      | some rnVar =>
      simp only [hLuRn] at hOps
      refine Entails.trans (sepConj_mono_left _ hCtxExtractLdst) ?_
      refine Entails.trans (Q := ctx ∗ _) (by sep_perm) ?_
      refine Entails.trans (sepConj_mono_left _ (Entails.trans hCode
        (codeAtomLoaded_word_singleReloc hRel hStand hAlignAtom))) ?_
      rw [sepExists_sepConj_left]; apply sepExists_elim; intro wElf
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hSingle, hPcAl⟩ => ?_
      have hSingleComp := (singleRelocRealizesWord_iff _ _ _ _ _ _ _).mpr hSingle
      simp only [singleRelocRealizesWord, hKind, Bool.and_eq_true, lo12AlignedBV_iff, beq_iff_eq] at hSingleComp
      rcases hSingleComp with ⟨hLoAl, hWElfEq⟩
      let ea := rb.readReg64 rn + (targetAddr &&& 0xfff#64)
      let pEa : List Val :=
        [.int .w64 ea, .int .w64 (targetAddr &&& 0xfff#64), .int .w64 0xfff#64, .int .w64 targetAddr]
      simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
        arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure]
      refine Entails.trans (Q :=
        ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
          s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗ _)
        (by sep_perm) (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ => ?_)
      rcases hRnVal rn rnLoc rnVar hGprRn hLuRn hMatch with ⟨hRnEq, hRnNeSp⟩
      have hEaWp : ∀ (k0 : List Val → SepProp),
          wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
            [.pure (.symAddr sym symAddend) [], .pure (.const .w64 0xfff#64) [],
             .pure (.bin .and .w64) [1, 0], .pure (.bin .add .w64) [rnVar + 3, 0]] env k0 =
          k0 (pEa ++ env) := by
        intro k0
        have hSymArch : arm64V4Arch.symAddr envCtx sym = envCtx.symAddr sym := rfl
        simp only [wpOps, wpOp, evalCorePureOp, evalBinOp, envGetList, envGet, List.map,
          List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, argAt, Val.asInt, BinOp.isDiv, Bool.false_eq_true, ↓reduceIte,
          ↓reduceDIte, hSymArch, hAddrEq]
        have hEnvRn : env[rnVar]?.getD (.int .w64 0#64) = .int .w64 (rb.readReg64 rn) := by
          simpa [envGet, List.getD_eq_getElem?_getD] using hRnEq
        rw [hEnvRn]; rfl
      split at hOps
      · -- LDR Wt, [Xn, #:lo12:sym]
        rename_i hwHdrB
        have hwHdr : (w0 &&& 0xffc00000#32) = 0xb9400000#32 := beq_iff_eq.mp hwHdrB
        cases hGpr : checkGprWriteUpdate cc st rt (LocMap.shift st.locMap 6) 0 with
        | none => simp only [rt, w0, hGpr] at hOps; cases hOps
        | some lm' =>
            simp only [rt, w0, hGpr, Option.some.injEq, Prod.mk.injEq] at hOps
            rcases hOps with ⟨rfl, rfl⟩
            let insn : Instr := .ldr .W32 .W32 false rt (.Offset rn (targetAddr &&& 0xfff#64))
            have hDec : _root_.Arm64.decode wElf = some insn := by
              rw [hWElfEq]; exact decode_ldstLo12Word_ldr32 hwHdr hLoAl
            have hDecoded : codeAt pc (leBytes32 wElf) ⊢ arm64DecodedAt pc insn := by
              unfold arm64DecodedAt
              refine Entails.trans ?_ (sepExists_intro _ wElf)
              exact pure_sepConj_intro_left ⟨hPcAl, hDec, fun h => by dsimp only [insn] at h; cases h⟩ Entails.rfl
            rw [wpOps_append arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out), hEaWp]
            simp only [wpOps, wpOp, arm64V4Arch_emitLeak_erased, v4_sepConj, v4_sepOr,
              v4_sepExistsT, v4_sepForallT, v4_sepImp, v4_pure, v4_ptsTo, v4_ptsToUninit,
              MemW.bytes, envGet, List.getD_eq_getElem?_getD, List.cons_append,
              List.getElem?_cons_zero, Option.getD_some, Val.as64, pEa]
            refine Entails.trans (Q :=
              (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
               arm64ModeCtx .erased ∗
               codeAt pc (leBytes32 wElf) ∗
               arm64StateOwnOpt useTpidr s ∗
               PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
               retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s) ∗
              uninitBupd arm64V4Arch.logic
                ((∃ₛ dq : Dfrac, ∃ₛ bs : List (BitVec 8),
                    ⌜bs.length = 4⌝ ∗ ptsTo ea dq bs ∗
                    (ptsTo ea dq bs -∗
                      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                        opsRest
                        (evalCorePureOp (arm64V4Arch.symAddr envCtx) fs.ab (arm64V4Arch.tlsBase { tlsBase := tp })
                            (.zext .w32 .w64) [Val.decodeLE .w32 bs] ::
                          Val.decodeLE .w32 bs :: (pEa ++ env)) k)) ∨ₛ
                 (ptsToUninit ea 4 ∗
                    ∀ₛ bs : List (BitVec 8), ⌜bs.length = 4⌝ -∗ ptsTo ea .full bs -∗
                      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                        opsRest
                        (evalCorePureOp (arm64V4Arch.symAddr envCtx) fs.ab (arm64V4Arch.tlsBase { tlsBase := tp })
                            (.zext .w32 .w64) [Val.decodeLE .w32 bs] ::
                          Val.decodeLE .w32 bs :: (pEa ++ env)) k)))
              (by dsimp only [pEa, pc, evalCorePureOp, envGetList, envGet, List.getD_eq_getElem?_getD,
                    List.getElem?_cons_zero, Option.getD_some]; sep_perm) ?_
            refine wpAtEff_load_branch_erased fun dq bs hLenBs => ?_
            let rawVal := AtomSep.decodeMemSizedPure .W32 false bs 0
            let rb' := rb.writeReg .W32 rt rawVal
            let s' := arm64ApplyRegs rb' s
            have hSpChk : AtomSep.checkMemSPAligned insn rb = true := by
              dsimp only [insn, AtomSep.checkMemSPAligned, AtomSep.checkAddrSPAlignedPure]
              cases hRn : rn with
              | sp => exact absurd hRn hRnNeSp
              | gpr _ | xzr => rfl
            have hStep := arm64_step_mem_read_wp_opt useTpidr .erased (onExit := fun out _ => onExit out)
              (pc := pc) (nextPc := pc + 4#64) (ea := ea) (insn := insn) (s := s) (rb' := rb')
              (dq := dq) (width := 4) (bs := bs) (tr := tr) (effs := [.memRead ea 4])
              hSpChk rfl hLenBs rfl rfl rfl rfl
            simp only [arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased] at hStep
            let zVal := evalCorePureOp (arm64V4Arch.symAddr envCtx) fs.ab (arm64V4Arch.tlsBase { tlsBase := tp })
              (.zext .w32 .w64) [Val.decodeLE .w32 bs]
            let pushed : List Val := zVal :: Val.decodeLE .w32 bs :: pEa
            have hZValEq : zVal = .int .w64 ((rawVal.truncate 32).zeroExtend 64) := by
              simp [zVal, rawVal, evalCorePureOp, Val.decodeLE, AtomSep.decodeMemSizedPure,
                argAt, Val.asInt, List.getD]
            let FrameLdr :=
              l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
              PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
              retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
              (ptsTo ea dq bs -∗
                wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                  opsRest (pushed ++ env) k)
            refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt useTpidr) (pc1 := pc + 4#64)
              (mid := (arm64StateOwnOpt useTpidr s' ∗ emp ∗ ptsTo ea dq bs) ∗ FrameLdr) ?_ ?_
            · refine Entails.trans (Q :=
                (arm64ModeCtx .erased ∗ emp ∗ codeAt pc (leBytes32 wElf) ∗ emp ∗
                  arm64StateOwnOpt useTpidr s ∗ emp ∗ ptsTo ea dq bs) ∗ FrameLdr)
                (by dsimp only [FrameLdr, pushed, zVal]; sep_perm) ?_
              refine L0Machine.wpAtEffAt_frame (arm64L0MachineOpt useTpidr) FrameLdr ?_
              exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hDecoded))) hStep
            · have hWrite := l1StepRel_gprWrite_step (useTpidr := useTpidr) (cc := cc) (fs := fs) (st := st)
                (w := .W32) (rd := rt) (val := rawVal) (n := 6) (lm' := lm')
                (pushed := pushed) (env := env) (s := s) hMatch rfl
                (by simpa [pushed, envGet] using hZValEq) hGpr
              rcases hWrite with ⟨hMatch', hSp', hTls', hPresEq, hRetEq⟩
              rw [arm64L0MachineOpt_wpAtEff_eq]
              refine Entails.trans ?_ (hCont s' (pushed ++ env))
              simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
                arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure]
              have hPresEq' : PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s' =
                  PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s := hPresEq
              have hRetEq' : retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s' =
                  retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s := hRetEq
              rw [hPresEq', hRetEq']
              refine Entails.trans (Q :=
                l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                (arm64StateOwnOpt useTpidr s' ∗ emp ∗
                  PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s) ∗
                ((ptsTo ea dq bs -∗
                    wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                      opsRest (pushed ++ env) k) ∗ ptsTo ea dq bs))
                (by dsimp only [FrameLdr]; sep_perm) ?_
              exact sepConj_mono_right _ (sepConj_mono
                (pure_sepConj_intro_left ⟨hMatch', hSp'.trans hSpEq, hTls'.trans hTlsEq⟩ Entails.rfl)
                (sepImp_mp _ _))
      · split at hOps
        · -- STR Wt, [Xn, #:lo12:sym]
          rename_i _ hwHdrB
          have hwHdr : (w0 &&& 0xffc00000#32) = 0xb9000000#32 := beq_iff_eq.mp hwHdrB
          cases hLuRt : lookupRegOps (LocMap.shift st.locMap 4) rt with
          | none => simp only [rt, w0, hLuRt] at hOps; cases hOps
          | some pRt =>
              rcases pRt with ⟨vOps, kv, vVar⟩
              simp only [rt, w0, hLuRt, Option.some.injEq, Prod.mk.injEq] at hOps
              rcases hOps with ⟨rfl, rfl⟩
              let insn : Instr := .str .W32 rt (.Offset rn (targetAddr &&& 0xfff#64))
              have hDec : _root_.Arm64.decode wElf = some insn := by
                rw [hWElfEq]; exact decode_ldstLo12Word_str32 hwHdr hLoAl
              have hDecoded : codeAt pc (leBytes32 wElf) ⊢ arm64DecodedAt pc insn := by
                unfold arm64DecodedAt
                refine Entails.trans ?_ (sepExists_intro _ wElf)
                exact pure_sepConj_intro_left ⟨hPcAl, hDec, fun h => by dsimp only [insn] at h; cases h⟩ Entails.rfl
              have hVStep : ∃ pV : List Val, pV.length = kv ∧
                  (∀ k0, wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                    (fun out _ => onExit out) vOps (pEa ++ env) k0 = k0 (pV ++ pEa ++ env)) ∧
                  envGet (pV ++ pEa ++ env) kv = .int .w64 ea ∧
                  envGet (pV ++ pEa ++ env) vVar = .int .w64 (rb.readReg64 rt) := by
                cases hRt : rt with
                | sp =>
                    have hNotSp : Reg.fromZRBits (w0.extractLsb' 0 5) ≠ .sp := by
                      unfold Reg.fromZRBits; split <;> intro h <;> cases h
                    exact absurd hRt hNotSp
                | xzr =>
                    simp only [lookupRegOps, hRt, Option.some.injEq, Prod.mk.injEq] at hLuRt
                    rcases hLuRt with ⟨rfl, rfl, rfl⟩
                    exact ⟨[.int .w64 0#64], rfl, fun _ => rfl, rfl, rfl⟩
                | gpr idx =>
                    simp only [lookupRegOps, hRt] at hLuRt
                    cases hLoc : arm64RegOrSpLoc? (.gpr idx) with
                    | none => simp only [hLoc] at hLuRt; cases hLuRt
                    | some rtLoc =>
                        simp only [hLoc] at hLuRt
                        cases hLu : @LocMap.lookup Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 4) rtLoc with
                        | none => simp only [hLu] at hLuRt; cases hLuRt
                        | some v0 =>
                            simp only [hLu, Option.some.injEq, Prod.mk.injEq] at hLuRt
                            rcases hLuRt with ⟨rfl, rfl, rfl⟩
                            rw [@LocMap.lookup_shift Arm64Loc arm64LocDecEq] at hLu
                            cases hLu0 : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap rtLoc with
                            | none => simp [hLu0] at hLu
                            | some v1 =>
                                simp only [hLu0, Option.map_some, Option.some.injEq] at hLu; subst hLu
                                have hGprRt : arm64GprLoc? (.gpr idx) = some rtLoc := hLoc
                                have hVal := (hRnVal (.gpr idx) rtLoc v1 hGprRt hLu0 hMatch).1
                                refine ⟨[], rfl, fun _ => rfl, rfl, ?_⟩
                                simpa [envGet, List.getD_eq_getElem?_getD, pEa] using hVal
              rcases hVStep with ⟨pV, hPVLen, hVWp, hEaAtKv, hValAtV⟩
              let tVal : Val := .int .w32 ((rb.readReg64 rt).truncate 32)
              let pushed : List Val := tVal :: (pV ++ pEa)
              rw [List.append_assoc,
                wpOps_append arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out), hEaWp,
                wpOps_append arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out), hVWp]
              have hValGet : (pV ++ pEa ++ env)[vVar]?.getD (.int .w64 0#64) =
                  .int .w64 (rb.readReg64 rt) := by
                simpa [envGet, List.getD_eq_getElem?_getD] using hValAtV
              have hEaGet : (pV ++ pEa ++ env)[kv]?.getD (.int .w64 0#64) = .int .w64 ea := by
                simpa [envGet, List.getD_eq_getElem?_getD] using hEaAtKv
              simp only [wpOps, wpOp, evalCorePureOp, envGetList, envGet, List.map, argAt, Val.asInt,
                List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
                Option.getD_some, ↓reduceDIte, arm64V4Arch_emitLeak_erased, v4_sepConj, v4_bupd,
                v4_sepImp, v4_ptsTo, MemW.bytes, hValGet, hEaGet, Val.as64]
              have hEnc : Val.encodeLE .w32 (.int .w32 ((rb.readReg64 rt).truncate 32)) =
                  AtomSep.encodeMemSizedPure .W32 (rb.readReg64 rt) := rfl
              rw [hEnc]
              have hSpChk : AtomSep.checkMemSPAligned insn rb = true := by
                dsimp only [insn, AtomSep.checkMemSPAligned, AtomSep.checkAddrSPAlignedPure]
                cases hRn : rn with
                | sp => exact absurd hRn hRnNeSp
                | gpr _ | xzr => rfl
              let newBs := AtomSep.encodeMemSizedPure .W32 (rb.readReg64 rt)
              let s' := arm64ApplyRegs rb s
              have hStep := arm64_step_mem_write_wp_opt useTpidr .erased (onExit := fun out _ => onExit out)
                (pc := pc) (nextPc := pc + 4#64) (ea := ea) (insn := insn) (s := s) (rb' := rb)
                (newBs := newBs) (tr := tr) (effs := [.memWrite ea 4])
                hSpChk rfl rfl rfl
              simp only [arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased] at hStep
              refine L0Machine.wpAtEff_bupd_left (arm64L0MachineOpt useTpidr) (P' :=
                l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                arm64ModeCtx .erased ∗ codeAt pc (leBytes32 wElf) ∗ arm64StateOwnOpt useTpidr s ∗
                PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                wpWritable arm64V4Arch.logic ea 4 ∗
                (ptsTo ea .full newBs -∗
                  wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                    opsRest (pushed ++ env) k))
                (by
                  refine Entails.trans (Q :=
                    (|==> (wpWritable arm64V4Arch.logic ea 4 ∗
                      (ptsTo ea .full newBs -∗
                        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                          opsRest (pushed ++ env) k))) ∗
                    (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                     arm64ModeCtx .erased ∗ codeAt pc (leBytes32 wElf) ∗ arm64StateOwnOpt useTpidr s ∗
                     PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                     retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s))
                    (by dsimp only [pushed]; simp only [List.cons_append, List.append_assoc]; sep_perm) ?_
                  exact Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))) ?_
              let FrameStr :=
                l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                (ptsTo ea .full newBs -∗
                  wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                    opsRest (pushed ++ env) k)
              refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt useTpidr) (pc1 := pc + 4#64)
                (mid := (arm64StateOwnOpt useTpidr s' ∗ emp ∗ ptsTo ea .full newBs) ∗ FrameStr) ?_ ?_
              · refine Entails.trans (Q :=
                  (arm64ModeCtx .erased ∗ emp ∗ codeAt pc (leBytes32 wElf) ∗ emp ∗
                    arm64StateOwnOpt useTpidr s ∗ emp ∗ wpWritable arm64V4Arch.logic ea 4) ∗ FrameStr)
                  (by dsimp only [FrameStr]; sep_perm) ?_
                refine L0Machine.wpAtEffAt_frame (arm64L0MachineOpt useTpidr) FrameStr ?_
                exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hDecoded))) hStep
              · have hReadS' : ∀ l, Arm64Loc.readLoc s' l = Arm64Loc.readLoc s l := fun l => by
                  rw [arm64ApplyRegs_readLoc, Arm64Loc.readMachineRegs_ofState]
                have hSp' : s'.sp = s.sp := by
                  have h1 := hReadS' .sp
                  simp only [Arm64Loc.readLoc, Val.int.injEq, heq_eq_eq, true_and] at h1; exact h1
                have hTls' : s'.tpidrEl0 = s.tpidrEl0 := arm64ApplyRegs_tpidr rb s
                have hMatch' : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                    (LocMap.shift st.locMap (4 + kv + 1)) (pushed ++ env) s' := by
                  intro l v hlu
                  rw [hReadS' l]
                  rw [@LocMap.lookup_shift Arm64Loc arm64LocDecEq] at hlu
                  cases hlu0 : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap l with
                  | none => simp [hlu0] at hlu
                  | some v0 =>
                      simp only [hlu0, Option.map_some, Option.some.injEq] at hlu; subst hlu
                      have hGe : envGet (pushed ++ env) (v0 + (4 + kv + 1)) = envGet env v0 := by
                        simp only [envGet, List.getD_eq_getElem?_getD]
                        have hLen : pushed.length = 4 + kv + 1 := by simp [pushed, pEa, hPVLen]; omega
                        rw [List.getElem?_append_right (by omega), hLen, Nat.add_sub_cancel]
                      rw [hGe]; exact hMatch l v0 hlu0
                have hPresEq : PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s' =
                    PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s := by
                  induction st.savedMap with
                  | nil => rfl
                  | cons p rest ih =>
                      rcases p with ⟨l, st0⟩; simp only [PreservedMap.interp, ih]
                      cases st0 with
                      | spilled _ _ => rfl
                      | inReg => simp only [PreservedMap.entryRes, l0_readLoc, hReadS' l]
                have hRetEq : retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s' =
                    retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s := by
                  cases st.retState with
                  | spilled _ _ => simp [retAddrRes]
                  | inReg => cases cc.callerReturnSlot <;> simp [retAddrRes, l0_readLoc, l0_lrLoc, hReadS' .x30]
                rw [arm64L0MachineOpt_wpAtEff_eq]
                refine Entails.trans ?_ (hCont s' (pushed ++ env))
                simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
                  arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure, hPresEq, hRetEq]
                refine Entails.trans (Q :=
                  l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                  (arm64StateOwnOpt useTpidr s' ∗ emp ∗
                    PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                    retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s) ∗
                  ((ptsTo ea .full newBs -∗
                      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                        opsRest (pushed ++ env) k) ∗ ptsTo ea .full newBs))
                  (by dsimp only [FrameStr]; sep_perm) ?_
                exact sepConj_mono_right _ (sepConj_mono
                  (pure_sepConj_intro_left ⟨hMatch', hSp'.trans hSpEq, hTls'.trans hTlsEq⟩ (by sep_perm))
                  (sepImp_mp _ _))
        · cases hOps
  | _ => simp [hKind] at hOps

theorem checkArm64AtomTailJump26_step
    {useTpidr : Bool} {outerFlavor : AbiFlavor}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {fn : V4Fn}
    {off : Nat} {r : RelocSite} {st : Arm64StepState} {freeSlots : List Int}
    {sym : SymId} {ccId : CallConvId} {argVars : List VarId}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {callUnwind : BitVec 64 → SepProp}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {rb0 : MachineRegs} {cap maxCalleeStack : Nat}
    {calleeStack : Arm64AtomCalleeDesc → Nat}
    {ab : AllocaId → BitVec 64} {fs : FrameState Arm64Loc} {blkId : BlockId}
    {env : List Val} {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {PadRes frameRes : SepProp}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {cont : BitVec 64 → SepProp}
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0)
    (hSp0Al : rb0.sp.toNat % 16 = 0)
    (hRedSp : hints.frameSize + hints.redZoneBytes ≤ rb0.sp.toNat)
    (hCap : hints.frameSize + maxCalleeStack ≤ cap)
    (hTailStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      calleeStack d ≤ hints.frameSize + maxCalleeStack)
    (hTailTopLe : hints.goFpRedZone = false →
      frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true ∨
      (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks))
    (hGoTailZero : hints.goFpRedZone = true → frameChunksNoLocalAllocas hints.chunks = false →
      ∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed = 0 → calleeStack d = 0)
    (hGoOuter : hints.goFpRedZone = true → outerFlavor = .goInternal)
    (hPres : PreservedSubFor outerFlavor cc)
    (hChunksAlloc : checkFrameChunksAllocasAux 0 hints.chunks fn.allocas = true)
    (hReclaim : (StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
        allocaRes fn.allocas ab ∗ PadRes ∗
        freeSlotsRes rb0.sp (frameChunksInitSlots hints.frameBaseOff hints.chunks)) =
      StackBelow (hints.stackEntryBase rb0.sp) cap)
    (hTopSplit : hints.goFpRedZone = false →
      let topBytes := frameChunksTopNonAllocaBytes hints.chunks
      topBytes ≤ rb0.sp.toNat ∧ topBytes ≤ 2 ^ 64 ∧
      ∃ R : SepProp,
        (PadRes ∗ freeSlotsRes rb0.sp (frameChunksInitSlots hints.frameBaseOff hints.chunks)) =
        (R ∗ ptsToUninit (rb0.sp - BitVec.ofNat 64 topBytes) topBytes))
    (hCompat : FsCompat rb0 ab fs)
    (hRel : relocSiteAt atom.relocs off = some r)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hLive : isLiveAtomOffset hints off)
    (hChk : checkArm64AtomTailJump26 atom ccTable cc hints
      (frameChunksInitSlots hints.frameBaseOff hints.chunks)
      off r st freeSlots [] (.tailCall sym ccId argVars) = true)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False)
    (hCalls : hints.goFpRedZone = false →
      ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      desc.sym = sym →
      desc.ccId = ccId →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ UnwindFnSpecAt ⟨onExit, callUnwind⟩ (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hGoCalls : hints.goFpRedZone = true →
      ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      desc.sym = sym →
      desc.ccId = ccId →
      ccTable.lookup desc.ccId = some calleeCc →
      desc.flavor = .goInternal →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      GoAbiCallOk onExit (pl.resolveTarget desc.target desc.addend) ctx
        (V4CallSpec.toAbiSpec calleeCc (calleeStack desc) spec))
    (hTailExit : ∀ (pc' : BitVec 64) (rb' : MachineRegs),
      pc' = rb0.x30 → CalleeSavedPreservedFor outerFlavor rb0 rb' →
      (regsOwn rb' ∗
        StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
        PadRes ∗
        freeSlotsRes rb0.sp (frameChunksInitSlots hints.frameBaseOff hints.chunks) ∗
        tailPost (readCallConvRets cc rb') ∗
        arm64TpidrOwnOpt useTpidr tp ∗ frameRes) ⊢ cont pc')
    (hTailUnwind : hints.goFpRedZone = false → ∀ pc' : BitVec 64,
      (StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
        PadRes ∗
        freeSlotsRes rb0.sp (frameChunksInitSlots hints.frameBaseOff hints.chunks) ∗
        callUnwind pc' ∗ arm64TpidrOwnOpt useTpidr tp ∗ frameRes) ⊢ cont pc') :
    (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
      PadRes ∗
      freeSlotsRes rb0.sp freeSlots ∗
      frameRes ∗
      wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.tailCall sym ccId argVars) env) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) cont := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  let initFreeSlots := frameChunksInitSlots hints.frameBaseOff hints.chunks
  let StackRem := StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize)
  -- Unpack `checkArm64AtomTailJump26`
  have hTailNil : hints.tailAllocCallees = [] := by
    cases hL : hints.tailAllocCallees with
    | nil => rfl
    | cons d _ => exact False.elim (hNoTailAlloc d (by rw [hL]; exact List.mem_cons_self))
  unfold checkArm64AtomTailJump26 at hChk
  have hAllocFalse : checkArm64AtomTailJump26Alloc atom ccTable cc hints
      (frameChunksInitSlots hints.frameBaseOff hints.chunks) off r st freeSlots []
      (.tailCall sym ccId argVars) = false := by
    unfold checkArm64AtomTailJump26Alloc
    cases hints.goFpRedZone <;> simp [hTailNil]
  simp only [hAllocFalse, hTailNil, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hChk
  cases hFind : hints.callees.find? (fun c =>
      (c.sym == sym) && (c.ccId == ccId) && (c.target == r.target) && (c.addend == r.addend)) with
  | none => rw [hFind] at hChk; cases hChk
  | some desc =>
    rw [hFind] at hChk
    cases hCc : ccTable.lookup ccId with
    | none => rw [hCc] at hChk; cases hChk
    | some calleeCc =>
      rw [hCc] at hChk
      dsimp only at hChk
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hChk
      rcases hChk with ⟨⟨⟨⟨⟨⟨⟨⟨hKind, hOffEq⟩, hw0⟩, hNeedLe0⟩, hTailSpecOk⟩, hTailFlavOk⟩,
        _hV815⟩, hTailChk⟩, hFsPerm⟩
      have hDescMem : desc ∈ hints.callees := List.mem_of_find?_eq_some hFind
      have hNeedLe : calleeStack desc ≤ hints.frameSize + maxCalleeStack :=
        hTailStackLe desc hDescMem hNeedLe0
      have hFindPred := List.find?_some hFind
      simp only [Bool.and_eq_true, beq_iff_eq] at hFindPred
      rcases hFindPred with ⟨⟨⟨hSymEq, hCcIdEq⟩, hTgtEq⟩, hAddEq⟩
      -- Unpack `checkArm64TailCallTerm`
      simp only [checkArm64TailCallTerm, hCc, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hTailChk
      rcases hTailChk with ⟨⟨⟨⟨⟨⟨⟨hNoSlot, _hCalleeNoSlot⟩, hSpOff0⟩, hRetInRegB⟩,
        hSavedAllB⟩, hRetLocsEqB⟩, _hPresSub⟩, hArgsChk⟩
      have hRetInReg : st.retState = .inReg := by
        cases h : st.retState <;> simp [h, SavedLocState.beq] at hRetInRegB; rfl
      have hSavedAll : st.savedMap = @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc :=
        arm64SavedMapEq_sound' hSavedAllB
      have hRetLocsEq : calleeCc.retLocs = cc.retLocs := arm64LocListEq_sound' hRetLocsEqB
      have hPermEq : freeSlotsRes rb0.sp freeSlots = freeSlotsRes rb0.sp initFreeSlots :=
        permSlots_sound rb0.sp hFsPerm
      have hStand : isStandaloneRelocOffset atom off = true :=
        isStandaloneRelocOffset_of_kind hRel
          (by rw [hKind]; decide) (by rw [hKind]; decide)
          (by rw [hKind]; decide) (by rw [hKind]; decide)
          (by rw [hKind]; decide) (by rw [hKind]; decide)
      have hRelMem : r ∈ atom.relocs := (relocSiteAt_some hRel).1
      -- Unpack `wpTerm (.tailCall ...)`
      simp only [wpTerm, v4_hasCall, v4_sepExistsT, v4_sepConj, v4_pure, v4_sepForallT, v4_sepImp]
      simp only [sepExists_sepConj_right]; apply sepExists_elim; intro spec
      refine Entails.trans (Q := ⌜envCtx.calls sym ccId spec⌝ ∗ _) (by sep_perm)
        (pure_sepConj_elim_left fun hEnvCall => ?_)
      cases hGoRed : hints.goFpRedZone with
      | false =>
        simp only [hGoRed, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
          decide_eq_true_eq, Option.isSome_iff_exists] at hTailSpecOk
        rcases hTailSpecOk with ⟨hAllocaOrZero, ⟨sig0, hSig0⟩⟩
        let sig := { sig0 with stackNeed := calleeStack desc }
        have hSig : callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig :=
          callConvToCallSig?_withStack hSig0
        have hCalleeInfo := hCalls hGoRed desc calleeCc sig spec hDescMem hSymEq hCcIdEq
          (by rw [hCcIdEq]; exact hCc) hSig (by rw [hSymEq, hCcIdEq]; exact hEnvCall)
        rcases hCalleeInfo with ⟨hNotUndef, hFnSpecBase⟩
        have hFnSpecDest : ctx ⊢ UnwindFnSpecAt ⟨onExit, callUnwind⟩ (pl.callTargetAddend atom.id off r.target r.addend)
            (V4CallSpec.toCallSpec sig spec) := by
          have h1 : ctx ⊢ (AtomLiveVeneersLoaded atom hints pl ∗
              UnwindFnSpecAt ⟨onExit, callUnwind⟩ (pl.resolveTarget r.target r.addend) (V4CallSpec.toCallSpec sig spec)) := by
            rw [← hTgtEq, ← hAddEq]
            exact Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hVen hFnSpecBase)
          have h2 := atomLiveVeneersLoaded_unwindCallTargetAddend (env := ⟨onExit, callUnwind⟩) (atom := atom)
            (hints := hints) (pl := pl) (r := r) (spec := V4CallSpec.toCallSpec sig spec)
            hRelMem (Or.inr hKind) (by rw [hOffEq]; exact hLive)
          rw [hOffEq] at h2
          exact Entails.trans h1 h2
        have hCtxExtract : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢
            (effErased ∗ arm64ModeCtx .erased ∗
             CodeAtomLoaded atom pl ∗
             UnwindFnSpecAt ⟨onExit, callUnwind⟩ (pl.callTargetAddend atom.id off r.target r.addend)
               (V4CallSpec.toCallSpec sig spec)) := by
          haveI : SepPersistent (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx)) :=
            l1Ctx_pers (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx)
          have hEff : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢ effErased := by
            simp only [l1Ctx, v4_sepConj, v4_pers]
            exact Entails.trans (sepConj_elim_left _ _)
              (Entails.trans (pers_elim _) (sepConj_elim_left _ _))
          have hCtx' : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢ ctx := by
            simp only [l1Ctx, v4_sepConj, v4_pers]
            exact Entails.trans (sepConj_elim_left _ _)
              (Entails.trans (pers_elim _) (sepConj_elim_right _ _))
          have hCtxAll : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢
              (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
               effErased ∗ arm64ModeCtx .erased ∗
               CodeAtomLoaded atom pl ∗
               UnwindFnSpecAt ⟨onExit, callUnwind⟩ (pl.callTargetAddend atom.id off r.target r.addend)
                 (V4CallSpec.toCallSpec sig spec)) := by
            ipm enter as [hL]
            ipm have [hL, hE1] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ hEff)
            ipm have [hL, hM] consuming hL by l1Ctx_dup_mode_erased (useTpidr := useTpidr) (ctx := ctx)
            ipm have [hL, hC] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ (Entails.trans hCtx' hCode))
            ipm have [hL, hF] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ (Entails.trans hCtx' hFnSpecDest))
            ipm frame!
          exact Entails.trans hCtxAll (sepConj_elim_right _ _)
        refine Entails.trans (sepConj_mono_left _ hCtxExtract) ?_
        refine Entails.trans (Q := CodeAtomLoaded atom pl ∗ _) (by sep_perm) ?_
        refine Entails.trans (sepConj_mono_left _
          (codeAtomLoaded_word_singleReloc hRel hStand hAlignAtom)) ?_
        rw [sepExists_sepConj_left]; apply sepExists_elim; intro wElf
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hSingle, hPcAl⟩ => ?_
        have hSingleComp := (singleRelocRealizesWord_iff _ _ _ _ _ _ _).mpr hSingle
        have hNotUndefR : pl.isUndefWeakTarget r.target = false := by rw [← hTgtEq]; exact hNotUndef
        simp only [singleRelocRealizesWord, hKind, hNotUndefR,
          Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, branchInRangeBV_iff, beq_iff_eq] at hSingleComp
        rcases hSingleComp with ⟨hRange, hWElfEq⟩
        let dest := pl.callTargetAddend atom.id off r.target r.addend
        have hDecB : _root_.Arm64.decode wElf = some (.b (dest - pc)) := by
          rw [hWElfEq]; exact decode_branchWord_b hw0 hRange
        have hDecodedB : codeAt pc (leBytes32 wElf) ⊢ arm64DecodedAt pc (.b (dest - pc)) := by
          unfold arm64DecodedAt
          refine Entails.trans ?_ (sepExists_intro _ wElf)
          exact pure_sepConj_intro_left ⟨hPcAl, hDecB, fun h => by cases h⟩ Entails.rfl
        -- Unpack `L1StepRel`, `retAddrRes`, and `PreservedMap.interp`
        simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
          arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure, hRetInReg, hSavedAll,
          retAddrRes, l0_lrLoc, hNoSlot, Bool.false_eq_true, ↓reduceIte]
        refine Entails.trans
          (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
              s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
            ⌜Arm64Loc.readLoc s .x30 = .int .w64 (fs.withSpOffset st.spOffset).retAddr⌝ ∗
            PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset)
              (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc) s ∗
            (codeAt pc (leBytes32 wElf) ∗ effErased ∗ arm64ModeCtx .erased ∗
             UnwindFnSpecAt ⟨onExit, callUnwind⟩ dest (V4CallSpec.toCallSpec sig spec) ∗
             arm64StateOwnOpt useTpidr s ∗ StackRem ∗ PadRes ∗ freeSlotsRes rb0.sp freeSlots ∗
             frameRes ∗
             spec.pre (envGetList env argVars) ∗
             (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals)))
          (by dsimp only [pc, dest, StackRem]; sep_perm)
          (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ =>
           pure_sepConj_elim_left fun hLrEq => ?_)
        have hToPres := PreservedMap.to_preservedMatch (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) s
        simp only [v4_pure, l0_spLoc, l0_readLoc] at hToPres
        refine Entails.trans (sepConj_mono_left _ hToPres) (pure_sepConj_elim_left fun hPresS => ?_)
        let rb1 := MachineRegs.ofState s
        let s1 := arm64ApplyRegs rb1 s
        have hSp1 : rb1.sp = rb0.sp := by
          have h1 : rb1.sp = s.sp := rfl
          rw [h1, hSpEq, FrameState.currentSp_zero (fs.withSpOffset st.spOffset) hSpOff0]
          exact hCompat.1
        have hX30_1 : rb1.x30 = rb0.x30 := by
          have h2 : Arm64Loc.readLoc s .x30 = .int .w64 rb1.x30 := by
            rw [← Arm64Loc.readMachineRegs_ofState s]; rfl
          rw [h2] at hLrEq
          injection hLrEq with _ hEq
          exact hEq.trans hCompat.2.1
        have hCs01 : CalleeSavedPreservedFor outerFlavor rb0 rb1 := by
          refine calleeSavedPreservedFor_of_fsCompat hCompat hPres ?_ (hSp1.trans hCompat.1.symm)
          intro l hl hneSp
          exact (Arm64Loc.readMachineRegs_ofState s l).trans (hPresS l hl hneSp)
        have hArgsEq : ((V4CallSpec.toCallSpec sig spec).sig.readArgs rb1).map abiValToValExact =
            envGetList env argVars := by
          have h1 : (sig.readArgs rb1).map abiValToValExact = readCallConvArgs calleeCc rb1 := by
            rcases callConvToCallSig?_unpack_local hSig with ⟨hA, _, _, _⟩
            rw [CallSig.readArgs, List.map_map]
            exact arm64Locs_mapM_read rb1 calleeCc.argLocs sig.argLocs hA
          dsimp only [V4CallSpec.toCallSpec]
          rw [h1, readCallConvArgs]
          have hReadEq : calleeCc.argLocs.map (Arm64Loc.readMachineRegs rb1) =
              calleeCc.argLocs.map (Arm64Loc.readLoc s) := by
            apply List.map_congr_left; intro l _
            exact Arm64Loc.readMachineRegs_ofState s l
          rw [hReadEq]
          have hCL : ∀ {locs : List Arm64Loc} {vars : List VarId},
              checkLocsVars st.locMap locs vars = true →
              locs.map (Arm64Loc.readLoc s) = envGetList env vars := by
            intro locs
            induction locs with
            | nil =>
                intro vars h
                cases vars with
                | nil => rfl
                | cons _ _ => simp [checkLocsVars] at h
            | cons l rest ih =>
                intro vars h; cases vars with
                | nil => simp [checkLocsVars] at h
                | cons v vs =>
                    simp only [checkLocsVars, Bool.and_eq_true, beq_iff_eq] at h
                    simp only [List.map_cons, envGetList, hMatch l v h.1, ih h.2]
          exact hCL hArgsChk
        have hRetsEq : ∀ rb2, (sig.readRets rb2).map abiValToValExact = readCallConvRets cc rb2 := by
          intro rb2
          rcases callConvToCallSig?_unpack_local hSig with ⟨_, hR, _, _⟩
          rw [CallSig.readRets, List.map_map]
          change sig.retLocs.map (fun rl => abiValToValExact (rl.read rb2)) = readCallConvRets cc rb2
          rw [arm64Locs_mapM_read rb2 calleeCc.retLocs sig.retLocs hR, readCallConvRets, hRetLocsEq]
        have hSigFl : sig.flavor = desc.flavor := (callConvToCallSig?_unpack_local hSig).2.2.2
        have hEvalB : evalPureInstr? pc (.b (dest - pc)) (MachineRegs.ofState s) = some (dest, rb1) := by
          have hPcAdd : pc + (dest - pc) = dest := by bv_omega
          change some (pc + (dest - pc), rb1) = some (dest, rb1)
          rw [hPcAdd]
        have hStepB := arm64_step_pure_erased_wp_opt useTpidr (onExit := fun out _ => onExit out)
          (pc := pc) (nextPc := dest) (insn := .b (dest - pc)) (s := s) (rb' := rb1) (tr := tr)
          hEvalB rfl (fun st0 => AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl st0)
        simp only [arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased] at hStepB
        let FrameAfterB :=
          effErased ∗
          UnwindFnSpecAt ⟨onExit, callUnwind⟩ dest (V4CallSpec.toCallSpec sig spec) ∗
          StackRem ∗ PadRes ∗ freeSlotsRes rb0.sp initFreeSlots ∗
          frameRes ∗
          spec.pre (envGetList env argVars) ∗
          (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals)
        have hStepBFramed :
            ((arm64ModeCtx .erased ∗ arm64DecodedAt pc (.b (dest - pc)) ∗ arm64StateOwnOpt useTpidr s) ∗
              FrameAfterB) ⊢
            (arm64L0MachineOpt useTpidr).wpAtEffAt (fun out _ => onExit out) pc dest
              (arm64StateOwnOpt useTpidr s1 ∗ FrameAfterB) := by
          have hStep0 : (arm64ModeCtx .erased ∗ arm64DecodedAt pc (.b (dest - pc)) ∗ arm64StateOwnOpt useTpidr s) ⊢
              (arm64L0MachineOpt useTpidr).wpAtEffAt (fun out _ => onExit out) pc dest (arm64StateOwnOpt useTpidr s1) := by
            refine Entails.trans (by sep_perm) (Entails.trans hStepB ?_)
            exact wpAtEff_mono fun _ => sepConj_mono_right _ (sepConj_elim_left _ _)
          exact L0Machine.wpAtEffAt_frame (arm64L0MachineOpt useTpidr) FrameAfterB hStep0
        refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt useTpidr) (pc1 := dest)
          (mid := arm64StateOwnOpt useTpidr s1 ∗ FrameAfterB) ?_ ?_
        · rw [hPermEq]
          refine Entails.trans ?_ hStepBFramed
          refine Entails.trans
            (Q := (arm64ModeCtx .erased ∗ codeAt pc (leBytes32 wElf) ∗ arm64StateOwnOpt useTpidr s) ∗ FrameAfterB)
            (by dsimp only [FrameAfterB]; sep_perm) ?_
          exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ hDecodedB))
        · have hState1 : arm64StateOwnOpt useTpidr s1 = (regsOwn rb1 ∗ arm64TpidrOwnOpt useTpidr tp) := by
            simp [arm64StateOwnOpt, s1, arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr, hTlsEq]
          rw [hState1]
          have hSp1Al : rb1.sp.toNat % 16 = 0 := by rw [hSp1]; exact hSp0Al
          have hSigNeed : (V4CallSpec.toCallSpec sig spec).sig.stackNeed = calleeStack desc :=
            (callConvToCallSig?_unpack_local hSig).2.2.1
          by_cases hNoLoc : frameChunksNoLocalAllocas hints.chunks = true
          · -- Subcase A: no local allocas (`fn.allocas = []`), reclaim full `StackBelow rb0.sp cap`
            have hAllNil : fn.allocas = [] :=
              allocas_nil_of_noLocalAllocas 0 hints.chunks fn.allocas hNoLoc hChunksAlloc
            have hEntrySp : hints.stackEntryBase rb0.sp = rb0.sp := by
              simp [Arm64AtomHints.stackEntryBase, hGoRed]
            have hBack : (StackRem ∗ PadRes ∗ freeSlotsRes rb0.sp initFreeSlots) = StackBelow rb0.sp cap := by
              have hR := hReclaim
              rw [hAllNil, allocaRes_nil, hEntrySp] at hR
              dsimp only [StackRem, initFreeSlots]
              rw [← hR]; sep_perm
            have hCapCallee : (V4CallSpec.toCallSpec sig spec).sig.stackNeed ≤ cap := by
              rw [hSigNeed]; omega
            have hFnReach := (unwindFnSpecAt_iff_unwindAbiCallOk.mp
              (Entails.refl (UnwindFnSpecAt ⟨onExit, callUnwind⟩ dest (V4CallSpec.toCallSpec sig spec))))
              rb1 cap hSp1Al hCapCallee
            have hWp := wpAtEff_of_reachesEff (reaches_iff_reachesEff_erased.mp hFnReach)
            rw [hSp1, hX30_1] at hWp
            let FrameTail :=
              arm64TpidrOwnOpt useTpidr tp ∗
              frameRes ∗
              (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals)
            refine Entails.trans
              (Q := (effErased ∗ UnwindFnSpecAt ⟨onExit, callUnwind⟩ dest (V4CallSpec.toCallSpec sig spec) ∗
                regsOwn rb1 ∗ StackBelow rb0.sp cap ∗
                (V4CallSpec.toCallSpec sig spec).pre ((V4CallSpec.toCallSpec sig spec).sig.readArgs rb1)) ∗
                FrameTail) ?_ ?_
            · dsimp only [V4CallSpec.toCallSpec, FrameAfterB, FrameTail] at hArgsEq ⊢
              rw [hArgsEq, ← hBack]; sep_perm
            · refine Entails.trans (sepConj_mono_left _ hWp)
                (Entails.trans (wpAtEff_frame FrameTail) (wpAtEff_mono fun pc' => ?_))
              rw [sepOr_sepConj_left]
              refine sepOr_elim ?_ ?_
              · rw [sepConj_assoc]
                refine pure_sepConj_elim_left fun hPc' => ?_
                rw [sepExists_sepConj_left]; apply sepExists_elim; intro rb2
                rw [sepConj_assoc]
                refine pure_sepConj_elim_left fun hCs12For => ?_
                have hCs02 : CalleeSavedPreservedFor outerFlavor rb0 rb2 :=
                  calleeSavedPreservedFor_tail_trans hPres hTailFlavOk hCs01
                    (by dsimp only [V4CallSpec.toCallSpec] at hCs12For; rw [hSigFl] at hCs12For; exact hCs12For)
                have hWand : ((∀ₛ rv : List Val, spec.post (envGetList env argVars) rv -∗ tailPost rv) ∗
                    spec.post (envGetList env argVars) (readCallConvRets cc rb2)) ⊢
                    tailPost (readCallConvRets cc rb2) :=
                  Entails.trans (sepConj_mono_left _ (sepForall_elim _ (readCallConvRets cc rb2)))
                    (sepImp_mp _ _)
                refine Entails.trans ?_ (hTailExit pc' rb2 hPc' hCs02)
                dsimp only [CallSpec.toAbiSpec, V4CallSpec.toCallSpec, FrameTail] at hArgsEq ⊢
                rw [hArgsEq, hRetsEq rb2, ← hBack]
                refine Entails.trans
                  (Q := regsOwn rb2 ∗ StackRem ∗ PadRes ∗ freeSlotsRes rb0.sp initFreeSlots ∗
                    ((∀ₛ rv : List Val, spec.post (envGetList env argVars) rv -∗ tailPost rv) ∗
                     spec.post (envGetList env argVars) (readCallConvRets cc rb2)) ∗
                    arm64TpidrOwnOpt useTpidr tp ∗ frameRes)
                  (by sep_perm) ?_
                exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                  (sepConj_mono_right _ (sepConj_mono_left _ hWand))))
              · refine Entails.trans ?_ (hTailUnwind hGoRed pc')
                rw [← hBack]
                refine Entails.trans
                  (Q := (StackRem ∗ PadRes ∗ freeSlotsRes rb0.sp initFreeSlots ∗
                      callUnwind pc' ∗ arm64TpidrOwnOpt useTpidr tp ∗ frameRes) ∗
                    (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals))
                  (by dsimp only [FrameTail]; sep_perm)
                  (sepConj_elim_left _ _)
          · -- Subcase B: `calleeStack desc ≤ frameChunksTopNonAllocaBytes hints.chunks`
            have hNeedLeTop0 : desc.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks := by
              rcases hAllocaOrZero with h | h
              · exact absurd h hNoLoc
              · exact h
            let topBytes := frameChunksTopNonAllocaBytes hints.chunks
            let cNeed := calleeStack desc
            have hNeedLeTop' : cNeed ≤ topBytes := by
              rcases hTailTopLe hGoRed with hNo | hNoJmp | hTopMap
              · exact absurd hNo hNoLoc
              · have hAll := List.all_eq_true.mp hNoJmp r hRelMem
                simp [hKind] at hAll
              · have hHasJmp : arm64CalleeHasJump26 atom desc = true :=
                  List.any_eq_true.mpr ⟨r, hRelMem, by simp [hKind, hTgtEq, hAddEq]⟩
                exact hTopMap desc hDescMem hHasJmp hNeedLeTop0
            rcases hTopSplit hGoRed with ⟨hTopLeSp, hTopLe264, Rlow, hSplitTop⟩
            have hNeedLeSp1 : cNeed ≤ rb1.sp.toNat := by
              rw [hSp1]; exact Nat.le_trans hNeedLeTop' hTopLeSp
            have hCapCallee : (V4CallSpec.toCallSpec sig spec).sig.stackNeed ≤ cNeed := by
              rw [hSigNeed]; exact Nat.le_refl _
            have hFnReach := (unwindFnSpecAt_iff_unwindAbiCallOk.mp
              (Entails.refl (UnwindFnSpecAt ⟨onExit, callUnwind⟩ dest (V4CallSpec.toCallSpec sig spec))))
              rb1 cNeed hSp1Al hCapCallee
            have hWp := wpAtEff_of_reachesEff (reaches_iff_reachesEff_erased.mp hFnReach)
            rw [hX30_1] at hWp
            have hRemAdd : (topBytes - cNeed) + cNeed = topBytes :=
              Nat.sub_add_cancel hNeedLeTop'
            have hAddrEq : (rb0.sp - BitVec.ofNat 64 topBytes) + BitVec.ofNat 64 (topBytes - cNeed) =
                rb0.sp - BitVec.ofNat 64 cNeed := by
              have hBvAdd : BitVec.ofNat 64 (topBytes - cNeed) + BitVec.ofNat 64 cNeed =
                  BitVec.ofNat 64 topBytes := by
                rw [← BitVec.ofNat_add, hRemAdd]
              rw [← hBvAdd]; bv_omega
            have hSplitPts : ptsToUninit (rb0.sp - BitVec.ofNat 64 topBytes) topBytes =
                (ptsToUninit (rb0.sp - BitVec.ofNat 64 topBytes) (topBytes - cNeed) ∗
                 ptsToUninit (rb0.sp - BitVec.ofNat 64 cNeed) cNeed) := by
              have h1 := ptsToUninit_add (addr := rb0.sp - BitVec.ofNat 64 topBytes)
                (m := topBytes - cNeed) (n := cNeed) (by omega)
              rw [hRemAdd, hAddrEq] at h1
              exact h1
            have hPadSplit : (PadRes ∗ freeSlotsRes rb0.sp initFreeSlots) =
                ((Rlow ∗ ptsToUninit (rb0.sp - BitVec.ofNat 64 topBytes) (topBytes - cNeed)) ∗
                 ptsToUninit (rb0.sp - BitVec.ofNat 64 cNeed) cNeed) := by
              dsimp only [initFreeSlots]
              rw [hSplitTop, hSplitPts]; sep_perm
            have hToStk : ptsToUninit (rb0.sp - BitVec.ofNat 64 cNeed) cNeed ⊢
                StackBelow rb1.sp cNeed := by
              unfold StackBelow
              exact pure_sepConj_intro_left hNeedLeSp1 (by rw [hSp1]; exact Entails.rfl)
            have hFromStk : StackBelow rb1.sp cNeed ⊢
                ptsToUninit (rb0.sp - BitVec.ofNat 64 cNeed) cNeed := by
              unfold StackBelow
              rw [hSp1]; exact sepConj_elim_right _ _
            let FrameTail :=
              StackRem ∗
              (Rlow ∗ ptsToUninit (rb0.sp - BitVec.ofNat 64 topBytes) (topBytes - cNeed)) ∗
              arm64TpidrOwnOpt useTpidr tp ∗
              frameRes ∗
              (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals)
            refine Entails.trans
              (Q := (effErased ∗ UnwindFnSpecAt ⟨onExit, callUnwind⟩ dest (V4CallSpec.toCallSpec sig spec) ∗
                regsOwn rb1 ∗ StackBelow rb1.sp cNeed ∗
                (V4CallSpec.toCallSpec sig spec).pre ((V4CallSpec.toCallSpec sig spec).sig.readArgs rb1)) ∗
                FrameTail) ?_ ?_
            · dsimp only [V4CallSpec.toCallSpec, FrameAfterB, FrameTail] at hArgsEq ⊢
              rw [hArgsEq]
              refine Entails.trans
                (Q := (effErased ∗ UnwindFnSpecAt ⟨onExit, callUnwind⟩ dest (V4CallSpec.toCallSpec sig spec) ∗
                  regsOwn rb1 ∗ ptsToUninit (rb0.sp - BitVec.ofNat 64 cNeed) cNeed ∗
                  spec.pre (envGetList env argVars)) ∗ FrameTail) ?_ ?_
              · dsimp only [FrameTail]
                have hP : (PadRes ∗ freeSlotsRes rb0.sp initFreeSlots) =
                    ((Rlow ∗ ptsToUninit (rb0.sp - BitVec.ofNat 64 topBytes) (topBytes - cNeed)) ∗
                     ptsToUninit (rb0.sp - BitVec.ofNat 64 cNeed) cNeed) := hPadSplit
                refine Entails.trans
                  (Q := (effErased ∗ UnwindFnSpecAt ⟨onExit, callUnwind⟩ dest (V4CallSpec.toCallSpec sig spec) ∗
                    regsOwn rb1 ∗ spec.pre (envGetList env argVars) ∗ StackRem ∗ arm64TpidrOwnOpt useTpidr tp ∗
                    frameRes ∗
                    (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals)) ∗
                    (PadRes ∗ freeSlotsRes rb0.sp initFreeSlots))
                  (by sep_perm) ?_
                rw [hP]; sep_perm
              · exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
                  (sepConj_mono_right _ (sepConj_mono_left _ hToStk))))
            · refine Entails.trans (sepConj_mono_left _ hWp)
                (Entails.trans (wpAtEff_frame FrameTail) (wpAtEff_mono fun pc' => ?_))
              rw [sepOr_sepConj_left]
              refine sepOr_elim ?_ ?_
              · rw [sepConj_assoc]
                refine pure_sepConj_elim_left fun hPc' => ?_
                rw [sepExists_sepConj_left]; apply sepExists_elim; intro rb2
                rw [sepConj_assoc]
                refine pure_sepConj_elim_left fun hCs12For => ?_
                have hCs02 : CalleeSavedPreservedFor outerFlavor rb0 rb2 :=
                  calleeSavedPreservedFor_tail_trans hPres hTailFlavOk hCs01
                    (by dsimp only [V4CallSpec.toCallSpec] at hCs12For; rw [hSigFl] at hCs12For; exact hCs12For)
                have hWand : ((∀ₛ rv : List Val, spec.post (envGetList env argVars) rv -∗ tailPost rv) ∗
                    spec.post (envGetList env argVars) (readCallConvRets cc rb2)) ⊢
                    tailPost (readCallConvRets cc rb2) :=
                  Entails.trans (sepConj_mono_left _ (sepForall_elim _ (readCallConvRets cc rb2)))
                    (sepImp_mp _ _)
                refine Entails.trans ?_ (hTailExit pc' rb2 hPc' hCs02)
                dsimp only [CallSpec.toAbiSpec, V4CallSpec.toCallSpec, FrameTail] at hArgsEq ⊢
                rw [hArgsEq, hRetsEq rb2]
                refine Entails.trans
                  (Q := regsOwn rb2 ∗ StackRem ∗
                    ((Rlow ∗ ptsToUninit (rb0.sp - BitVec.ofNat 64 topBytes) (topBytes - cNeed)) ∗
                      StackBelow rb1.sp cNeed) ∗
                    ((∀ₛ rv : List Val, spec.post (envGetList env argVars) rv -∗ tailPost rv) ∗
                     spec.post (envGetList env argVars) (readCallConvRets cc rb2)) ∗
                    arm64TpidrOwnOpt useTpidr tp ∗ frameRes)
                  (by sep_perm) ?_
                refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
                  (sepConj_mono (sepConj_mono_right _ hFromStk) (sepConj_mono_left _ hWand)))) ?_
                rw [← hPadSplit]; sep_perm
              · refine Entails.trans ?_ (hTailUnwind hGoRed pc')
                refine Entails.trans
                  (Q := (StackRem ∗
                      ((Rlow ∗ ptsToUninit (rb0.sp - BitVec.ofNat 64 topBytes) (topBytes - cNeed)) ∗
                        StackBelow rb1.sp cNeed) ∗
                      callUnwind pc' ∗ arm64TpidrOwnOpt useTpidr tp ∗ frameRes) ∗
                    (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals))
                  (by dsimp only [FrameTail]; sep_perm) ?_
                refine Entails.trans (sepConj_elim_left _ _) ?_
                refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _
                  (sepConj_mono_right _ hFromStk))) ?_
                rw [← hPadSplit]; sep_perm
      | true =>
        -- Go `-8(sp)` red-zone direct `.jump26` tail call
        have hOuterGo : outerFlavor = .goInternal := hGoOuter hGoRed
        subst hOuterGo
        simp only [hGoRed, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_true_eq] at hTailSpecOk
        rcases hTailSpecOk with ⟨⟨hFlavGo0, hNoX16X30⟩, hNoLocOrZero⟩
        have hFlavGo : desc.flavor = .goInternal := by
          cases hFl : desc.flavor with
          | goInternal => rfl
          | sysv | fixedX18 => rw [hFl] at hFlavGo0; cases hFlavGo0
        have h8LeSp0 : 8 ≤ rb0.sp.toNat := by
          simp only [Arm64AtomHints.redZoneBytes, hGoRed, ↓reduceIte] at hRedSp; omega
        have hNoX16 : calleeCc.argLocs.any (fun l => arm64LocEq l .x16) = false := by
          cases hA : calleeCc.argLocs.any (fun l => arm64LocEq l .x16) with
          | false => rfl
          | true =>
              obtain ⟨l, hl, hEq16⟩ := List.any_eq_true.mp hA
              have hAny : calleeCc.argLocs.any (fun l => arm64LocEq l Arm64Loc.x16 || arm64LocEq l Arm64Loc.x30) = true :=
                List.any_eq_true.mpr ⟨l, hl, by simp [hEq16]⟩
              rw [hNoX16X30] at hAny; cases hAny
        have hCalleeInfo := hGoCalls hGoRed desc calleeCc spec hDescMem hSymEq hCcIdEq
          (by rw [hCcIdEq]; exact hCc) hFlavGo (by rw [hSymEq, hCcIdEq]; exact hEnvCall)
        rcases hCalleeInfo with ⟨hNotUndef, hGoBase⟩
        have hGoDest : GoAbiCallOk onExit (pl.callTargetAddend atom.id off r.target r.addend) ctx
            (V4CallSpec.toAbiSpec calleeCc (calleeStack desc) spec) := by
          have hBaseR : GoAbiCallOk onExit (pl.resolveTarget r.target r.addend) ctx
              (V4CallSpec.toAbiSpec calleeCc (calleeStack desc) spec) := by
            rw [← hTgtEq, ← hAddEq]; exact hGoBase
          have hTrans := atomLiveVeneersLoaded_callTargetAddend_go (onExit := onExit)
            (atom := atom) (hints := hints) (pl := pl) (r := r) (ctx := ctx)
            (spec := V4CallSpec.toAbiSpec calleeCc (calleeStack desc) spec)
            hVen hRelMem (Or.inr hKind) (by rw [hOffEq]; exact hLive)
            (V4CallSpec.toAbiSpec_frameX16 hNoX16) hBaseR
          rw [hOffEq] at hTrans
          exact hTrans
        have hCtxExtract : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢
            (effErased ∗ arm64ModeCtx .erased ∗ CodeAtomLoaded atom pl ∗ ctx) := by
          haveI : SepPersistent (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx)) :=
            l1Ctx_pers (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx)
          have hEff : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢ effErased := by
            simp only [l1Ctx, v4_sepConj, v4_pers]
            exact Entails.trans (sepConj_elim_left _ _)
              (Entails.trans (pers_elim _) (sepConj_elim_left _ _))
          have hCtx' : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢ ctx := by
            simp only [l1Ctx, v4_sepConj, v4_pers]
            exact Entails.trans (sepConj_elim_left _ _)
              (Entails.trans (pers_elim _) (sepConj_elim_right _ _))
          have hCtxAll : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢
              (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
               effErased ∗ arm64ModeCtx .erased ∗ CodeAtomLoaded atom pl ∗ ctx) := by
            ipm enter as [hL]
            ipm have [hL, hE1] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ hEff)
            ipm have [hL, hM] consuming hL by l1Ctx_dup_mode_erased (useTpidr := useTpidr) (ctx := ctx)
            ipm have [hL, hC] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ (Entails.trans hCtx' hCode))
            ipm have [hL, hX] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ hCtx')
            ipm frame!
          exact Entails.trans hCtxAll (sepConj_elim_right _ _)
        refine Entails.trans (sepConj_mono_left _ hCtxExtract) ?_
        refine Entails.trans (Q := CodeAtomLoaded atom pl ∗ _) (by sep_perm) ?_
        refine Entails.trans (sepConj_mono_left _
          (codeAtomLoaded_word_singleReloc hRel hStand hAlignAtom)) ?_
        rw [sepExists_sepConj_left]; apply sepExists_elim; intro wElf
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hSingle, hPcAl⟩ => ?_
        have hSingleComp := (singleRelocRealizesWord_iff _ _ _ _ _ _ _).mpr hSingle
        have hNotUndefR : pl.isUndefWeakTarget r.target = false := by rw [← hTgtEq]; exact hNotUndef
        simp only [singleRelocRealizesWord, hKind, hNotUndefR,
          Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, branchInRangeBV_iff, beq_iff_eq] at hSingleComp
        rcases hSingleComp with ⟨hRange, hWElfEq⟩
        let dest := pl.callTargetAddend atom.id off r.target r.addend
        have hDecB : _root_.Arm64.decode wElf = some (.b (dest - pc)) := by
          rw [hWElfEq]; exact decode_branchWord_b hw0 hRange
        have hDecodedB : codeAt pc (leBytes32 wElf) ⊢ arm64DecodedAt pc (.b (dest - pc)) := by
          unfold arm64DecodedAt
          refine Entails.trans ?_ (sepExists_intro _ wElf)
          exact pure_sepConj_intro_left ⟨hPcAl, hDecB, fun h => by cases h⟩ Entails.rfl
        have hEvalB : evalPureInstr? pc (.b (dest - pc)) (MachineRegs.ofState s) =
            some (dest, MachineRegs.ofState s) := by
          have hPcAdd : pc + (dest - pc) = dest := by bv_omega
          change some (pc + (dest - pc), _) = some (dest, _)
          rw [hPcAdd]
        simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
          arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure, hRetInReg, hSavedAll,
          retAddrRes, l0_lrLoc, hNoSlot, Bool.false_eq_true, ↓reduceIte]
        have hToPres := PreservedMap.to_preservedMatch (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) s
        simp only [v4_pure, l0_spLoc, l0_readLoc] at hToPres
        rw [hPermEq]
        refine Entails.trans
          (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
              s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
            ⌜Arm64Loc.readLoc s .x30 = .int .w64 (fs.withSpOffset st.spOffset).retAddr⌝ ∗
            PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset)
              (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc) s ∗
            (codeAt pc (leBytes32 wElf) ∗ effErased ∗ arm64ModeCtx .erased ∗ ctx ∗
             arm64StateOwnOpt useTpidr s ∗ StackRem ∗ PadRes ∗ freeSlotsRes rb0.sp initFreeSlots ∗
             spec.pre (envGetList env argVars) ∗
             (frameRes ∗
              (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals))))
          (by dsimp only [pc, dest, StackRem, initFreeSlots]; sep_perm)
          (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ =>
           pure_sepConj_elim_left fun hLrEq =>
             Entails.trans (sepConj_mono_left _ hToPres)
               (pure_sepConj_elim_left fun hPresS => ?_))
        by_cases hNoLoc : frameChunksNoLocalAllocas hints.chunks = true
        · -- Subcase A (Go): no local allocas (`fn.allocas = []`), reclaim full `StackBelow (rb0.sp - 8) cap`
          have hAllNil : fn.allocas = [] :=
            allocas_nil_of_noLocalAllocas 0 hints.chunks fn.allocas hNoLoc hChunksAlloc
          have hEntrySp : hints.stackEntryBase rb0.sp = rb0.sp - 8#64 := by
            simp [Arm64AtomHints.stackEntryBase, hGoRed]
          have hBack : (StackRem ∗ PadRes ∗ freeSlotsRes rb0.sp initFreeSlots) =
              StackBelow (rb0.sp - 8#64) cap := by
            have hR := hReclaim
            rw [hAllNil, allocaRes_nil, hEntrySp] at hR
            dsimp only [StackRem, initFreeSlots]
            rw [← hR]; sep_perm
          refine Entails.trans ?_ (arm64AtomGoTailCall_core (useTpidr := useTpidr) (ctx := ctx)
            (cc := cc) (calleeCc := calleeCc) (pc := pc) (dest := dest) (insn := .b (dest - pc))
            (st := st) (argVars := argVars) (onExit := onExit) (tp := tp) (rb0 := rb0)
            (tailCap := cap) (calleeNeed := calleeStack desc) (ab := ab) (fs := fs)
            (tailPost := fun rv => frameRes ∗ tailPost rv) (env := env) (tr := tr) (s := s) (spec := spec) (cont := cont)
            hSp0Al h8LeSp0 (by omega) hPres hCompat hSpOff0 hRetLocsEq hArgsChk
            hMatch hSpEq hTlsEq hLrEq hPresS hEvalB rfl
            (fun st0 => AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl st0) hGoDest
            (fun pc' rb2 hPc' hCs02 => by
              rw [← hBack]
              refine Entails.trans ?_ (hTailExit pc' rb2 hPc' hCs02)
              dsimp only [StackRem, initFreeSlots]; sep_perm))
          refine Entails.trans (sepConj_mono hDecodedB
            (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                (sepConj_mono_right _ (frame_forall_wand frameRes (spec.post (envGetList env argVars)) tailPost)))))))))) ?_
          rw [← hBack]; sep_perm
        · -- Subcase B (Go): local allocas exist, `calleeStack desc = 0`; frame caller's frame around `tailCap := 0`
          have hNoLocFalse : frameChunksNoLocalAllocas hints.chunks = false :=
            Bool.eq_false_iff.mpr hNoLoc
          have hNeed0 : desc.stackNeed = 0 := by
            rcases hNoLocOrZero with h | h
            · exact absurd h hNoLoc
            · exact h
          have hHasJmp : arm64CalleeHasJump26 atom desc = true :=
            List.any_eq_true.mpr ⟨r, hRelMem, by simp [hKind, hTgtEq, hAddEq]⟩
          have hCalleeNeed0 : calleeStack desc = 0 :=
            hGoTailZero hGoRed hNoLocFalse desc hDescMem hHasJmp hNeed0
          let FrameKeep := StackRem ∗ PadRes ∗ freeSlotsRes rb0.sp initFreeSlots ∗ frameRes
          have hCore := arm64AtomGoTailCall_core (useTpidr := useTpidr) (ctx := ctx)
            (cc := cc) (calleeCc := calleeCc) (pc := pc) (dest := dest) (insn := .b (dest - pc))
            (st := st) (argVars := argVars) (onExit := onExit) (tp := tp) (rb0 := rb0)
            (tailCap := 0) (calleeNeed := calleeStack desc) (ab := ab) (fs := fs)
            (tailPost := tailPost) (env := env) (tr := tr) (s := s) (spec := spec)
            (cont := fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb2,
              ⌜CalleeSavedPreservedFor .goInternal rb0 rb2⌝ ∗
              regsOwn rb2 ∗ tailPost (readCallConvRets cc rb2) ∗ arm64TpidrOwnOpt useTpidr tp)
            hSp0Al h8LeSp0 (by omega) hPres hCompat hSpOff0 hRetLocsEq hArgsChk
            hMatch hSpEq hTlsEq hLrEq hPresS hEvalB rfl
            (fun st0 => AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl st0) hGoDest
            (fun pc' rb2 hPc' hCs02 => by
              simp only [stackBelow_zero]
              refine pure_sepConj_intro_left hPc' ?_
              refine Entails.trans ?_ (sepExists_intro _ rb2)
              exact pure_sepConj_intro_left hCs02 (by sep_perm))
          simp only [stackBelow_zero] at hCore
          refine Entails.trans
            (Q := (arm64DecodedAt pc (.b (dest - pc)) ∗ effErased ∗ arm64ModeCtx .erased ∗ ctx ∗
              arm64StateOwnOpt useTpidr s ∗ emp ∗ spec.pre (envGetList env argVars) ∗
              (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals)) ∗
              FrameKeep) ?_ ?_
          · refine Entails.trans (sepConj_mono_left _ hDecodedB) ?_
            dsimp only [FrameKeep]; sep_perm
          · refine Entails.trans (sepConj_mono_left FrameKeep hCore)
              (Entails.trans (wpAtEff_frame FrameKeep) (wpAtEff_mono fun pc' => ?_))
            rw [sepConj_assoc]
            refine pure_sepConj_elim_left fun hPc' => ?_
            rw [sepExists_sepConj_left]; apply sepExists_elim; intro rb2
            rw [sepConj_assoc]
            refine pure_sepConj_elim_left fun hCs02 => ?_
            refine Entails.trans ?_ (hTailExit pc' rb2 hPc' hCs02)
            dsimp only [FrameKeep, StackRem, initFreeSlots]; sep_perm

/-- Soundness step for a relocated `.jump26` tail-call `B` terminator when the callee
    precondition reclaims `allocaRes fn.allocas ab` before the tail call, allowing the
    tail-callee to receive the full `StackBelow rb0.sp cap`. -/
theorem checkArm64AtomTailJump26_step_reclaim
    {useTpidr : Bool} {outerFlavor : AbiFlavor}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {fn : V4Fn}
    {off : Nat} {r : RelocSite} {st : Arm64StepState} {freeSlots : List Int}
    {sym : SymId} {ccId : CallConvId} {argVars : List VarId}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {tailUnwind : BitVec 64 → SepProp}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {rb0 : MachineRegs} {cap maxCalleeStack : Nat}
    {calleeStack tailAllocStack : Arm64AtomCalleeDesc → Nat}
    {ab : AllocaId → BitVec 64} {fs : FrameState Arm64Loc} {blkId : BlockId}
    {env : List Val} {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {PadRes frameRes : SepProp}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {cont : BitVec 64 → SepProp}
    (hNotGo : hints.goFpRedZone = false)
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0)
    (hSp0Al : rb0.sp.toNat % 16 = 0)
    (hCap : hints.frameSize + maxCalleeStack ≤ cap)
    (hTailStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      calleeStack d ≤ hints.frameSize + maxCalleeStack)
    (hTailAllocStackLe : ∀ d ∈ hints.tailAllocCallees,
      tailAllocStack d ≤ hints.frameSize + maxCalleeStack)
    (hPres : PreservedSubFor outerFlavor cc)
    (hReclaim : (StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
        allocaRes fn.allocas ab ∗ PadRes ∗
        freeSlotsRes rb0.sp (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)) =
      StackBelow rb0.sp cap)
    (hCompat : FsCompat rb0 ab fs)
    (hRel : relocSiteAt atom.relocs off = some r)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hLive : isLiveAtomOffset hints off)
    (hChk : checkArm64AtomTailJump26 atom ccTable cc hints
      (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
      off r st freeSlots [] (.tailCall sym ccId argVars) = true)
    (hTailCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      hints.tailAllocCallees.isEmpty = true →
      desc ∈ hints.callees →
      desc.sym = sym →
      desc.ccId = ccId →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      ∃ realSpec : V4CallSpec SepProp,
        (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ realSpec.pre args)) ∧
        (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
        pl.isUndefWeakTarget desc.target = false ∧
        (ctx ⊢ UnwindFnSpecAt ⟨onExit, tailUnwind⟩ (pl.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig realSpec)))
    (hTailAllocCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.tailAllocCallees →
      desc.sym = sym →
      desc.ccId = ccId →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (tailAllocStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      ∃ realSpec : V4CallSpec SepProp,
        (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ realSpec.pre args)) ∧
        (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
        pl.isUndefWeakTarget desc.target = false ∧
        (ctx ⊢ UnwindFnSpecAt ⟨onExit, tailUnwind⟩ (pl.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig realSpec)))
    (hTailPost : ∀ (pc' : BitVec 64) (rb2 : MachineRegs),
      pc' = rb0.x30 → CalleeSavedPreservedFor outerFlavor rb0 rb2 →
      (regsOwn rb2 ∗ StackBelow rb0.sp cap ∗
        tailPost (readCallConvRets cc rb2) ∗ arm64TpidrOwnOpt useTpidr tp ∗ frameRes) ⊢ cont pc')
    (hTailUnwind : ∀ pc' : BitVec 64,
      (StackBelow rb0.sp cap ∗ tailUnwind pc' ∗ arm64TpidrOwnOpt useTpidr tp ∗ frameRes) ⊢ cont pc') :
    (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
      PadRes ∗
      freeSlotsRes rb0.sp freeSlots ∗
      frameRes ∗
      wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.tailCall sym ccId argVars) env) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) cont := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  let initFreeSlots := frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks
  have hUnpack : ∃ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc) (calleeNeed : Nat) (sig : CallSig),
      ccTable.lookup ccId = some calleeCc ∧
      r.kind = .jump26 ∧ r.offset = off ∧
      (word32OfBytesLE atom.bytes off &&& 0xfc000000#32) = 0x14000000#32 ∧
      calleeNeed ≤ hints.frameSize + maxCalleeStack ∧
      callConvToCallSig? calleeCc calleeNeed desc.flavor = some sig ∧
      arm64TailFlavorOk cc desc.flavor = true ∧
      checkArm64TailCallTerm ccTable cc (.b 0#64) st [] (.tailCall sym ccId argVars) = true ∧
      permSlots freeSlots initFreeSlots = true ∧
      desc.sym = sym ∧ desc.ccId = ccId ∧ desc.target = r.target ∧ desc.addend = r.addend ∧
      (∀ spec : V4CallSpec SepProp, envCtx.calls sym ccId spec →
        ∃ realSpec : V4CallSpec SepProp,
          (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ realSpec.pre args)) ∧
          (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
          pl.isUndefWeakTarget desc.target = false ∧
          (ctx ⊢ UnwindFnSpecAt ⟨onExit, tailUnwind⟩ (pl.resolveTarget desc.target desc.addend)
            (V4CallSpec.toCallSpec sig realSpec))) := by
    unfold checkArm64AtomTailJump26 at hChk
    cases hAlloc : checkArm64AtomTailJump26Alloc atom ccTable cc hints
        (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks) off r st freeSlots []
        (.tailCall sym ccId argVars) with
    | true =>
        unfold checkArm64AtomTailJump26Alloc at hAlloc
        simp only [hNotGo, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hAlloc
        cases hFindA : hints.tailAllocCallees.find? (fun c =>
            (c.sym == sym) && (c.ccId == ccId) && (c.target == r.target) && (c.addend == r.addend)) with
        | none => rw [hFindA] at hAlloc; cases hAlloc.2
        | some desc =>
            have hA := hAlloc.2; rw [hFindA] at hA
            cases hCc : ccTable.lookup ccId with
            | none => rw [hCc] at hA; cases hA
            | some calleeCc =>
                rw [hCc] at hA; dsimp only at hA
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
                  Option.isSome_iff_exists] at hA
                rcases hA with ⟨⟨⟨⟨⟨⟨⟨hKind, hOffEq⟩, hw0⟩, ⟨sig0, hSig0⟩⟩, hTailFlavOk⟩, _⟩, hTailChk⟩, hFsPerm⟩
                have hDescMem : desc ∈ hints.tailAllocCallees := List.mem_of_find?_eq_some hFindA
                have hFindPred := List.find?_some hFindA
                simp only [Bool.and_eq_true, beq_iff_eq] at hFindPred
                rcases hFindPred with ⟨⟨⟨hSymEq, hCcIdEq⟩, hTgtEq⟩, hAddEq⟩
                let sig := { sig0 with stackNeed := tailAllocStack desc }
                have hSig := callConvToCallSig?_withStack (n2 := tailAllocStack desc) hSig0
                exact ⟨desc, calleeCc, tailAllocStack desc, sig, rfl, hKind, hOffEq, hw0,
                  hTailAllocStackLe desc hDescMem, hSig, hTailFlavOk, hTailChk, hFsPerm,
                  hSymEq, hCcIdEq, hTgtEq, hAddEq,
                  fun spec hEnvCall => hTailAllocCalls desc calleeCc sig spec hDescMem hSymEq hCcIdEq
                    (by rw [hCcIdEq]; exact hCc) hSig (by rw [hSymEq, hCcIdEq]; exact hEnvCall)⟩
    | false =>
        simp only [hAlloc, Bool.false_eq_true, ↓reduceIte] at hChk
        cases hEmp : hints.tailAllocCallees.isEmpty with
        | false => simp only [hEmp, Bool.not_false, ↓reduceIte] at hChk; cases hChk
        | true =>
            simp only [hEmp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hChk
            cases hFind : hints.callees.find? (fun c =>
                (c.sym == sym) && (c.ccId == ccId) && (c.target == r.target) && (c.addend == r.addend)) with
            | none => rw [hFind] at hChk; cases hChk
            | some desc =>
                rw [hFind] at hChk
                cases hCc : ccTable.lookup ccId with
                | none => rw [hCc] at hChk; cases hChk
                | some calleeCc =>
                    rw [hCc] at hChk; dsimp only at hChk
                    simp only [hNotGo, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
                      decide_eq_true_eq, Option.isSome_iff_exists, Bool.or_eq_true] at hChk
                    rcases hChk with ⟨⟨⟨⟨⟨⟨⟨⟨hKind, hOffEq⟩, hw0⟩, hNeedLe0⟩, ⟨_, ⟨sig0, hSig0⟩⟩⟩,
                      hTailFlavOk⟩, _⟩, hTailChk⟩, hFsPerm⟩
                    have hDescMem : desc ∈ hints.callees := List.mem_of_find?_eq_some hFind
                    have hFindPred := List.find?_some hFind
                    simp only [Bool.and_eq_true, beq_iff_eq] at hFindPred
                    rcases hFindPred with ⟨⟨⟨hSymEq, hCcIdEq⟩, hTgtEq⟩, hAddEq⟩
                    let sig := { sig0 with stackNeed := calleeStack desc }
                    have hSig := callConvToCallSig?_withStack (n2 := calleeStack desc) hSig0
                    exact ⟨desc, calleeCc, calleeStack desc, sig, rfl, hKind, hOffEq, hw0,
                      hTailStackLe desc hDescMem hNeedLe0, hSig, hTailFlavOk, hTailChk, hFsPerm,
                      hSymEq, hCcIdEq, hTgtEq, hAddEq,
                      fun spec hEnvCall => hTailCalls desc calleeCc sig spec hEmp hDescMem hSymEq hCcIdEq
                        (by rw [hCcIdEq]; exact hCc) hSig (by rw [hSymEq, hCcIdEq]; exact hEnvCall)⟩
  rcases hUnpack with ⟨desc, calleeCc, calleeNeed, sig, hCc, hKind, hOffEq, hw0, hNeedLe,
    hSig, hTailFlavOk, hTailChk, hFsPerm, hSymEq, hCcIdEq, hTgtEq, hAddEq, hGetCalleeInfo⟩
  simp only [checkArm64TailCallTerm, hCc, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at hTailChk
  rcases hTailChk with ⟨⟨⟨⟨⟨⟨⟨hNoSlot, _hCalleeNoSlot⟩, hSp0⟩, hRetInRegB⟩,
    hSavedAllB⟩, hRetLocsEqB⟩, _hPresSub⟩, hArgsChk⟩
  have hRetState : st.retState = .inReg := by
    cases h : st.retState <;> simp [h, SavedLocState.beq] at hRetInRegB; rfl
  have hSavedAll : st.savedMap = @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc :=
    arm64SavedMapEq_sound' hSavedAllB
  have hRetLocs : calleeCc.retLocs = cc.retLocs := arm64LocListEq_sound' hRetLocsEqB
  have hPermEq : freeSlotsRes rb0.sp freeSlots = freeSlotsRes rb0.sp initFreeSlots :=
    permSlots_sound rb0.sp hFsPerm
  simp only [wpTerm, v4_hasCall, v4_sepExistsT, v4_sepConj, v4_pure, v4_sepForallT, v4_sepImp]
  simp only [sepExists_sepConj_right]; apply sepExists_elim; intro spec
  refine Entails.trans (Q := ⌜envCtx.calls sym ccId spec⌝ ∗ _) (by sep_perm)
    (pure_sepConj_elim_left fun hEnvCall => ?_)
  have hCalleeInfo := hGetCalleeInfo spec hEnvCall
  rcases hCalleeInfo with ⟨realSpec, hPreBupd, hPostImpl, hNotUndef, hFnSpecBase⟩
  have hStand : isStandaloneRelocOffset atom off = true :=
    isStandaloneRelocOffset_of_kind hRel
      (by rw [hKind]; decide) (by rw [hKind]; decide)
      (by rw [hKind]; decide) (by rw [hKind]; decide)
      (by rw [hKind]; decide) (by rw [hKind]; decide)
  have hRelMem : r ∈ atom.relocs := (relocSiteAt_some hRel).1
  have hFnSpecDest : ctx ⊢ UnwindFnSpecAt ⟨onExit, tailUnwind⟩ (pl.callTargetAddend atom.id off r.target r.addend)
      (V4CallSpec.toCallSpec sig realSpec) := by
    have h1 : ctx ⊢ (AtomLiveVeneersLoaded atom hints pl ∗
        UnwindFnSpecAt ⟨onExit, tailUnwind⟩ (pl.resolveTarget r.target r.addend) (V4CallSpec.toCallSpec sig realSpec)) := by
      rw [← hTgtEq, ← hAddEq]
      exact Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hVen hFnSpecBase)
    have h2 := atomLiveVeneersLoaded_unwindCallTargetAddend (env := ⟨onExit, tailUnwind⟩) (atom := atom)
      (hints := hints) (pl := pl) (r := r) (spec := V4CallSpec.toCallSpec sig realSpec)
      hRelMem (Or.inr hKind) (by rw [hOffEq]; exact hLive)
    rw [hOffEq] at h2
    exact Entails.trans h1 h2
  have hCtxExtract : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢
      (effErased ∗ arm64ModeCtx .erased ∗
       CodeAtomLoaded atom pl ∗
       UnwindFnSpecAt ⟨onExit, tailUnwind⟩ (pl.callTargetAddend atom.id off r.target r.addend)
         (V4CallSpec.toCallSpec sig realSpec)) := by
    haveI : SepPersistent (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx)) :=
      l1Ctx_pers (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx)
    have hEff : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢ effErased := by
      simp only [l1Ctx, v4_sepConj, v4_pers]
      exact Entails.trans (sepConj_elim_left _ _)
        (Entails.trans (pers_elim _) (sepConj_elim_left _ _))
    have hCtx' : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢ ctx := by
      simp only [l1Ctx, v4_sepConj, v4_pers]
      exact Entails.trans (sepConj_elim_left _ _)
        (Entails.trans (pers_elim _) (sepConj_elim_right _ _))
    have hCtxAll : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢
        (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
         effErased ∗ arm64ModeCtx .erased ∗
         CodeAtomLoaded atom pl ∗
         UnwindFnSpecAt ⟨onExit, tailUnwind⟩ (pl.callTargetAddend atom.id off r.target r.addend)
           (V4CallSpec.toCallSpec sig realSpec)) := by
      ipm enter as [hL]
      ipm have [hL, hE1] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ hEff)
      ipm have [hL, hM] consuming hL by l1Ctx_dup_mode_erased (useTpidr := useTpidr) (ctx := ctx)
      ipm have [hL, hC] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ (Entails.trans hCtx' hCode))
      ipm have [hL, hF] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ (Entails.trans hCtx' hFnSpecDest))
      ipm frame!
    exact Entails.trans hCtxAll (sepConj_elim_right _ _)
  refine Entails.trans (sepConj_mono_left _ hCtxExtract) ?_
  refine Entails.trans (Q := CodeAtomLoaded atom pl ∗ _) (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _
    (codeAtomLoaded_word_singleReloc hRel hStand hAlignAtom)) ?_
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro wElf
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hSingle, hPcAl⟩ => ?_
  have hSingleComp := (singleRelocRealizesWord_iff _ _ _ _ _ _ _).mpr hSingle
  have hNotUndefR : pl.isUndefWeakTarget r.target = false := by rw [← hTgtEq]; exact hNotUndef
  simp only [singleRelocRealizesWord, hKind, hNotUndefR,
    Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, branchInRangeBV_iff, beq_iff_eq] at hSingleComp
  rcases hSingleComp with ⟨hRange, hWElfEq⟩
  let dest := pl.callTargetAddend atom.id off r.target r.addend
  have hDecB : _root_.Arm64.decode wElf = some (.b (dest - pc)) := by
    rw [hWElfEq]; exact decode_branchWord_b hw0 hRange
  have hDecodedB : codeAt pc (leBytes32 wElf) ⊢ arm64DecodedAt pc (.b (dest - pc)) := by
    unfold arm64DecodedAt
    refine Entails.trans ?_ (sepExists_intro _ wElf)
    exact pure_sepConj_intro_left ⟨hPcAl, hDecB, fun h => by cases h⟩ Entails.rfl
  simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
    arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure, hRetState, hSavedAll,
    retAddrRes, l0_lrLoc, hNoSlot, Bool.false_eq_true, ↓reduceIte]
  have hToPres := PreservedMap.to_preservedMatch (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) s
  simp only [v4_pure, l0_spLoc, l0_readLoc] at hToPres
  rw [hPermEq]
  refine Entails.trans
    (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
        s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
      (⌜Arm64Loc.readLoc s .x30 = Val.int .w64 (fs.withSpOffset st.spOffset).retAddr⌝ ∗
       (PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset)
          (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc) s ∗
        (codeAt pc (leBytes32 wElf) ∗
         effErased ∗ arm64ModeCtx .erased ∗
         UnwindFnSpecAt ⟨onExit, tailUnwind⟩ dest (V4CallSpec.toCallSpec sig realSpec) ∗
         arm64StateOwnOpt useTpidr s ∗
         StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
         PadRes ∗
         freeSlotsRes rb0.sp initFreeSlots ∗
         frameRes ∗
         spec.pre (envGetList env argVars) ∗
         (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals)))))
    (by dsimp only [pc, dest, initFreeSlots]; sep_perm)
    (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ =>
      pure_sepConj_elim_left fun hLrEq =>
        Entails.trans (sepConj_mono_left _ hToPres)
          (pure_sepConj_elim_left fun hPresS => ?_))
  rw [← arm64L0MachineOpt_wpAtEff_eq]
  refine L0Machine.wpAtEff_bupd_left (arm64L0MachineOpt useTpidr)
    (P' := arm64DecodedAt pc (.b (dest - pc)) ∗
      effErased ∗ arm64ModeCtx .erased ∗
      UnwindFnSpecAt ⟨onExit, tailUnwind⟩ dest (V4CallSpec.toCallSpec sig realSpec) ∗
      arm64StateOwnOpt useTpidr s ∗
      StackBelow rb0.sp cap ∗
      frameRes ∗
      realSpec.pre (envGetList env argVars) ∗
      (∀ₛ retVals : List Val, realSpec.post (envGetList env argVars) retVals -∗ tailPost retVals))
    (by
      have hPostWand :
          (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals) ⊢
          (∀ₛ retVals : List Val, realSpec.post (envGetList env argVars) retVals -∗ tailPost retVals) := by
        apply sepForall_intro; intro retVals
        refine sepImp_intro ?_
        exact Entails.trans
          (sepConj_mono (sepForall_elim _ retVals) (hPostImpl (envGetList env argVars) retVals))
          (sepImp_mp _ _)
      refine Entails.trans
        (Q := spec.pre (envGetList env argVars) ∗
          (codeAt pc (leBytes32 wElf) ∗
           effErased ∗ arm64ModeCtx .erased ∗
           UnwindFnSpecAt ⟨onExit, tailUnwind⟩ dest (V4CallSpec.toCallSpec sig realSpec) ∗
           arm64StateOwnOpt useTpidr s ∗
           StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
           PadRes ∗
           freeSlotsRes rb0.sp initFreeSlots ∗
           frameRes ∗
           (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals)))
        (by sep_perm) ?_
      refine Entails.trans (sepConj_mono_left _ (hPreBupd (envGetList env argVars)))
        (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
      refine Entails.trans
        (Q := codeAt pc (leBytes32 wElf) ∗
          effErased ∗ arm64ModeCtx .erased ∗
          UnwindFnSpecAt ⟨onExit, tailUnwind⟩ dest (V4CallSpec.toCallSpec sig realSpec) ∗
          arm64StateOwnOpt useTpidr s ∗
          (StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
            allocaRes fn.allocas ab ∗ PadRes ∗ freeSlotsRes rb0.sp initFreeSlots) ∗
          frameRes ∗
          realSpec.pre (envGetList env argVars) ∗
          (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals))
        (by dsimp only [initFreeSlots]; sep_perm) ?_
      rw [hReclaim]
      exact sepConj_mono hDecodedB
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hPostWand)))))))) ?_
  rw [arm64L0MachineOpt_wpAtEff_eq]
  have hEvalB : evalPureInstr? pc (.b (dest - pc)) (MachineRegs.ofState s) =
      some (dest, MachineRegs.ofState s) := by
    have hPcAdd : pc + (dest - pc) = dest := by bv_omega
    change some (pc + (dest - pc), _) = some (dest, _)
    rw [hPcAdd]
  exact arm64AtomFnSpecTailCall_core (useTpidr := useTpidr) (outerFlavor := outerFlavor)
    (cc := cc) (calleeCc := calleeCc)
    (hints := hints) (pc := pc) (dest := dest) (insn := .b (dest - pc))
    (st := st) (argVars := argVars) (onExit := onExit) (tailUnwind := tailUnwind) (tp := tp) (rb0 := rb0)
    (cap := cap) (maxCalleeStack := maxCalleeStack) (calleeNeed := calleeNeed)
    (ab := ab) (fs := fs) (tailPost := tailPost) (env := env) (tr := tr) (s := s)
    (sig := sig) (spec := realSpec) (flavor := desc.flavor) (frameRes := frameRes) (cont := cont)
    hSp0Al hCap hNeedLe hPres hTailFlavOk hCompat hSp0 hSig hRetLocs hArgsChk
    hMatch hSpEq hTlsEq hLrEq hPresS hEvalB rfl
    (fun st0 => AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl st0) hTailPost hTailUnwind

/-- Soundness step for a non-relocated `BR rn` indirect tail call (`Term.tailCallInd`). -/
theorem checkArm64AtomTailBr_step
    {useTpidr : Bool} {outerFlavor : AbiFlavor}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {fn : V4Fn} {off : Nat} {rn : Reg} {st : Arm64StepState}
    {fnPtrVar : VarId} {ccId : CallConvId} {argVars : List VarId}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {callUnwind tailUnwind : BitVec 64 → SepProp}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {rb0 : MachineRegs} {cap maxCalleeStack : Nat}
    {indCalleeStack : Arm64IndCallDesc → Nat}
    {indCalleeExtStack tailAllocIndStack : Arm64IndCalleeDesc → Nat}
    {ab : AllocaId → BitVec 64} {fs : FrameState Arm64Loc}
    {blkId : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp}
    {env : List Val} {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {frameRes : SepProp} {cont : BitVec 64 → SepProp}
    (hSp0Al : rb0.sp.toNat % 16 = 0)
    (hCap : hints.frameSize + maxCalleeStack ≤ cap)
    (hTailIndStackLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      indCalleeStack d ≤ hints.frameSize + maxCalleeStack)
    (hIndExtTailStackLe : ∀ d ∈ hints.indCalleesExt,
      indCalleeExtStack d ≤ hints.frameSize + maxCalleeStack)
    (hTailAllocIndStackLe : ∀ d ∈ hints.tailAllocIndCallees,
      tailAllocIndStack d ≤ hints.frameSize + maxCalleeStack)
    (hPres : PreservedSubFor outerFlavor cc)
    (hCompat : FsCompat rb0 ab fs)
    (hCodeAt : ctx ⊢ arm64DecodedAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (.br rn))
    (hChk : checkArm64AtomTailBr ccTable cc hints off (.br rn) st []
      (.tailCallInd fnPtrVar ccId argVars) = true)
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ UnwindFnSpecAt ⟨onExit, callUnwind⟩ targetPc
          (if desc.isTail then V4CallSpec.toCallSpec sig spec
           else V4CallSpec.toCallSpecAtSp sig (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec)))
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ UnwindFnSpecAt ⟨onExit, callUnwind⟩ fnPtr (V4CallSpec.toCallSpec sig spec))
    (hCallsIndExt : ∀ (desc : Arm64IndCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalleesExt →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeExtStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ UnwindFnSpecAt ⟨onExit, callUnwind⟩ fnPtr (V4CallSpec.toCallSpec sig spec))
    (hTailAllocIndCalls : ∀ (desc : Arm64IndCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.tailAllocIndCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (tailAllocIndStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ∃ realSpec : V4CallSpec SepProp,
        (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ realSpec.pre args)) ∧
        (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
        (ctx ⊢ UnwindFnSpecAt ⟨onExit, tailUnwind⟩ fnPtr (V4CallSpec.toCallSpec sig realSpec)))
    (hReclaim : (StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
        allocaRes fn.allocas ab ∗
        frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks ∗
        freeSlotsRes rb0.sp (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)) =
      StackBelow rb0.sp cap)
    (hTailStack :
      hints.chunks.any (fun | .localAlloca _ _ => true | _ => false) = false →
      ((StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
        frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks) ∗
        freeSlotsRes rb0.sp (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)) =
      StackBelow rb0.sp cap)
    (hTailPost : ∀ (pc' : BitVec 64) (rb2 : MachineRegs),
      hints.chunks.any (fun | .localAlloca _ _ => true | _ => false) = false →
      pc' = rb0.x30 → CalleeSavedPreservedFor outerFlavor rb0 rb2 →
      (regsOwn rb2 ∗ StackBelow rb0.sp cap ∗
        tailPost (readCallConvRets cc rb2) ∗ arm64TpidrOwnOpt useTpidr tp ∗ frameRes) ⊢ cont pc')
    (hTailPostAlloc : ∀ (pc' : BitVec 64) (rb2 : MachineRegs),
      hints.tailAllocIndCallees ≠ [] →
      pc' = rb0.x30 → CalleeSavedPreservedFor outerFlavor rb0 rb2 →
      (regsOwn rb2 ∗ StackBelow rb0.sp cap ∗
        tailPost (readCallConvRets cc rb2) ∗ arm64TpidrOwnOpt useTpidr tp ∗ frameRes) ⊢ cont pc')
    (hTailUnwindNoAlloc : ∀ pc' : BitVec 64,
      hints.chunks.any (fun | .localAlloca _ _ => true | _ => false) = false →
      (StackBelow rb0.sp cap ∗ callUnwind pc' ∗ arm64TpidrOwnOpt useTpidr tp ∗ frameRes) ⊢ cont pc')
    (hTailUnwindAlloc : ∀ pc' : BitVec 64,
      (StackBelow rb0.sp cap ∗ tailUnwind pc' ∗ arm64TpidrOwnOpt useTpidr tp ∗ frameRes) ⊢ cont pc') :
    (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      (StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
        frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks) ∗
      freeSlotsRes rb0.sp (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks) ∗
      frameRes ∗
      wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.tailCallInd fnPtrVar ccId argVars) env) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) cont := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  simp only [checkArm64AtomTailBr] at hChk
  cases hGoRed : hints.goFpRedZone with
  | true => simp only [hGoRed, ↓reduceIte] at hChk; cases hChk
  | false =>
  simp only [hGoRed, Bool.false_eq_true, ↓reduceIte] at hChk
  cases hLoc : arm64GprLoc? rn with
  | none => simp only [hLoc] at hChk; cases hChk
  | some fnLoc =>
    simp only [hLoc] at hChk
    have hEither :
        (∃ (calleeCc : CallConv Arm64Loc) (flavor : AbiFlavor),
          ccTable.lookup ccId = some calleeCc ∧
          arm64Lookup st.locMap fnLoc = some fnPtrVar ∧
          hints.chunks.any (fun | .localAlloca _ _ => true | _ => false) = false ∧
          cc.callerReturnSlot = false ∧
          st.spOffset = 0 ∧
          arm64TailFlavorOk cc flavor = true ∧
          SavedLocState.beq st.retState .inReg = true ∧
          arm64SavedMapEq st.savedMap (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc) = true ∧
          arm64LocListEq calleeCc.retLocs cc.retLocs = true ∧
          checkLocsVars st.locMap calleeCc.argLocs argVars = true ∧
          (∀ (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
            envCtx.callsInd targetPc ccId spec →
            ∃ (indStack : Nat) (sig : CallSig),
              indStack ≤ hints.frameSize + maxCalleeStack ∧
              callConvToCallSig? calleeCc indStack flavor = some sig ∧
              (ctx ⊢ UnwindFnSpecAt ⟨onExit, callUnwind⟩ targetPc (V4CallSpec.toCallSpec sig spec)))) ∨
        (∃ (desc : Arm64IndCalleeDesc) (calleeCc : CallConv Arm64Loc) (sig : CallSig),
          desc ∈ hints.tailAllocIndCallees ∧
          desc.ccId = ccId ∧
          ccTable.lookup ccId = some calleeCc ∧
          arm64Lookup st.locMap fnLoc = some fnPtrVar ∧
          cc.callerReturnSlot = false ∧
          st.spOffset = 0 ∧
          callConvToCallSig? calleeCc (tailAllocIndStack desc) desc.flavor = some sig ∧
          arm64TailFlavorOk cc desc.flavor = true ∧
          SavedLocState.beq st.retState .inReg = true ∧
          arm64SavedMapEq st.savedMap (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc) = true ∧
          arm64LocListEq calleeCc.retLocs cc.retLocs = true ∧
          checkLocsVars st.locMap calleeCc.argLocs argVars = true) := by
      cases hFind : hints.indCalls.find? (fun c => (c.offset == off) && (c.ccId == ccId) && c.isTail) with
      | some desc =>
        left
        simp only [hFind] at hChk
        cases hCc : ccTable.lookup ccId with
        | none => simp only [hCc] at hChk; cases hChk
        | some calleeCc =>
          simp only [hCc, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
            Option.isSome_iff_exists] at hChk
          rcases hChk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hFnLu, hNoAlloc⟩, hNoSlot⟩, _⟩, _⟩, hSp0⟩, _⟩, hTailFlavOk⟩,
            hRetInReg⟩, hSavedEq⟩, hRetLocsEq⟩, hArgsChk⟩
          have hDescMem : desc ∈ hints.indCalls := List.mem_of_find?_eq_some hFind
          have hFindPred := List.find?_some hFind
          simp only [Bool.and_eq_true, beq_iff_eq] at hFindPred
          rcases hFindPred with ⟨⟨_, hCcIdEq⟩, hIsTail⟩
          refine ⟨calleeCc, desc.flavor, rfl, hFnLu, hNoAlloc, hNoSlot, hSp0, hTailFlavOk, hRetInReg, hSavedEq, hRetLocsEq,
            hArgsChk, fun targetPc spec hEnvCall => ?_⟩
          obtain ⟨indStack, sig, hNeedLe, hSig, hFnSpecDest⟩ :=
            hIndCalls desc calleeCc targetPc spec hDescMem (by rw [hCcIdEq]; exact hCc)
              (by rw [hCcIdEq]; exact hEnvCall)
          simp only [hIsTail, ↓reduceIte] at hNeedLe hFnSpecDest
          exact ⟨indStack, sig, hNeedLe, hSig, hFnSpecDest⟩
      | none =>
        simp only [hFind] at hChk
        cases hFind2 : hints.indCallees.find? (fun c => (c.off == off) && (c.ccId == ccId)) with
        | some desc =>
          left
          simp only [hFind2] at hChk
          cases hCc : ccTable.lookup ccId with
          | none => simp only [hCc] at hChk; cases hChk
          | some calleeCc =>
            simp only [hCc, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
              Option.isSome_iff_exists] at hChk
            rcases hChk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hFnLu, hNoAlloc⟩, hNoSlot⟩, _⟩, _⟩, hSp0⟩, hNeedLe0⟩, ⟨sig0, hSig0⟩⟩,
              hTailFlavOk⟩, hRetInReg⟩, hSavedEq⟩, hRetLocsEq⟩, hArgsChk⟩
            have hDescMem : desc ∈ hints.indCallees := List.mem_of_find?_eq_some hFind2
            have hFindPred := List.find?_some hFind2
            simp only [Bool.and_eq_true, beq_iff_eq] at hFindPred
            rcases hFindPred with ⟨_, hCcIdEq⟩
            have hNeedLe := hTailIndStackLe desc hDescMem hNeedLe0
            let sig := { sig0 with stackNeed := indCalleeStack desc }
            have hSig : callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig :=
              callConvToCallSig?_withStack hSig0
            exact ⟨calleeCc, desc.flavor, rfl, hFnLu, hNoAlloc, hNoSlot, hSp0, hTailFlavOk, hRetInReg, hSavedEq, hRetLocsEq,
              hArgsChk, fun targetPc spec hEnvCall => ⟨indCalleeStack desc, sig, hNeedLe, hSig,
                hCallsInd desc calleeCc sig targetPc spec hDescMem (by rw [hCcIdEq]; exact hCc) hSig
                  (by rw [hCcIdEq]; exact hEnvCall)⟩⟩
        | none =>
          simp only [hFind2] at hChk
          cases hHas : hasLocalAllocaChunk hints.chunks with
          | false =>
            left
            simp only [hHas, Bool.false_eq_true, ↓reduceIte] at hChk
            cases hFind3 : hints.indCalleesExt.find? (fun c => (c.off == off) && (c.ccId == ccId)) with
            | none => simp only [hFind3] at hChk; cases hChk
            | some desc =>
              simp only [hFind3] at hChk
              cases hCc : ccTable.lookup ccId with
              | none => simp only [hCc] at hChk; cases hChk
              | some calleeCc =>
                simp only [hCc, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
                  Option.isSome_iff_exists] at hChk
                rcases hChk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hFnLu, hNoSlot⟩, _⟩, _⟩, hSp0⟩, ⟨sig0, hSig0⟩⟩, hTailFlavOk⟩,
                  hRetInReg⟩, hSavedEq⟩, hRetLocsEq⟩, hArgsChk⟩
                have hDescMem : desc ∈ hints.indCalleesExt := List.mem_of_find?_eq_some hFind3
                have hFindPred := List.find?_some hFind3
                simp only [Bool.and_eq_true, beq_iff_eq] at hFindPred
                rcases hFindPred with ⟨_, hCcIdEq⟩
                have hNeedLe := hIndExtTailStackLe desc hDescMem
                let sig := { sig0 with stackNeed := indCalleeExtStack desc }
                have hSig : callConvToCallSig? calleeCc (indCalleeExtStack desc) desc.flavor = some sig :=
                  callConvToCallSig?_withStack hSig0
                exact ⟨calleeCc, desc.flavor, rfl, hFnLu, hHas, hNoSlot, hSp0, hTailFlavOk, hRetInReg, hSavedEq, hRetLocsEq,
                  hArgsChk, fun targetPc spec hEnvCall => ⟨indCalleeExtStack desc, sig, hNeedLe, hSig,
                    hCallsIndExt desc calleeCc sig targetPc spec hDescMem (by rw [hCcIdEq]; exact hCc) hSig
                      (by rw [hCcIdEq]; exact hEnvCall)⟩⟩
          | true =>
            right
            simp only [hHas, ↓reduceIte] at hChk
            cases hFind3 : hints.tailAllocIndCallees.find? (fun c => (c.off == off) && (c.ccId == ccId)) with
            | none => simp only [hFind3] at hChk; cases hChk
            | some desc =>
              simp only [hFind3] at hChk
              cases hCc : ccTable.lookup ccId with
              | none => simp only [hCc] at hChk; cases hChk
              | some calleeCc =>
                simp only [hCc, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
                  Option.isSome_iff_exists] at hChk
                rcases hChk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hFnLu, hNoSlot⟩, _⟩, _⟩, hSp0⟩, ⟨sig0, hSig0⟩⟩, hTailFlavOk⟩,
                  hRetInReg⟩, hSavedEq⟩, hRetLocsEq⟩, hArgsChk⟩
                have hDescMem : desc ∈ hints.tailAllocIndCallees := List.mem_of_find?_eq_some hFind3
                have hFindPred := List.find?_some hFind3
                simp only [Bool.and_eq_true, beq_iff_eq] at hFindPred
                let sig := { sig0 with stackNeed := tailAllocIndStack desc }
                have hSig : callConvToCallSig? calleeCc (tailAllocIndStack desc) desc.flavor = some sig :=
                  callConvToCallSig?_withStack hSig0
                exact ⟨desc, calleeCc, sig, hDescMem, hFindPred.2, rfl, hFnLu, hNoSlot, hSp0,
                  hSig, hTailFlavOk, hRetInReg, hSavedEq, hRetLocsEq, hArgsChk⟩
    rcases hEither with hExtract | hAllocExtract
    · rcases hExtract with ⟨calleeCc, flavor, _hCc, hFnLu, hNoAlloc, hNoSlot, hSp0, hTailFlavOk, hRetInReg, hSavedEq,
        hRetLocsEq, hArgsChk, hGetSpec⟩
      have hRetState : st.retState = .inReg := by
        cases h : st.retState <;> simp [h, SavedLocState.beq] at hRetInReg; rfl
      have hSavedAll : st.savedMap = @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc :=
        arm64SavedMapEq_sound' hSavedEq
      have hRetLocs : calleeCc.retLocs = cc.retLocs := arm64LocListEq_sound' hRetLocsEq
      have hStackEq := hTailStack hNoAlloc
      let dest := (envGet env fnPtrVar).as64
      simp only [wpTerm, arm64V4Arch_emitLeak_erased, v4_hasCallInd, v4_sepExistsT,
        v4_sepConj, v4_pure, v4_sepForallT, v4_sepImp, v4_bupd, emp_sepConj]
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_l _ _)))))
        (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_l _ _))))
          (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_l _ _)))
            (Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _))
              (Entails.trans (bupd_frame_l _ _)
                (Entails.trans (bupd_mono ?_) (AtomSep.Effects.instElimBupdWpAtEff (fun out _ => onExit out) pc _).1)))))
      simp only [sepExists_sepConj_right]; apply sepExists_elim; intro spec
      refine Entails.trans (Q := ⌜envCtx.callsInd dest ccId spec⌝ ∗ _) (by sep_perm)
        (pure_sepConj_elim_left fun hEnvCall => ?_)
      obtain ⟨indStack, sig, hNeedLe, hSig, hFnSpecDest⟩ := hGetSpec dest spec hEnvCall
      have hCtxExtract : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢
          (effErased ∗ arm64ModeCtx .erased ∗ arm64DecodedAt pc (.br rn) ∗
           UnwindFnSpecAt ⟨onExit, callUnwind⟩ dest (V4CallSpec.toCallSpec sig spec)) := by
        haveI : SepPersistent (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx)) :=
          l1Ctx_pers (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx)
        have hEff : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢ effErased := by
          simp only [l1Ctx, v4_sepConj, v4_pers]
          exact Entails.trans (sepConj_elim_left _ _)
            (Entails.trans (pers_elim _) (sepConj_elim_left _ _))
        have hCtx' : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢ ctx := by
          simp only [l1Ctx, v4_sepConj, v4_pers]
          exact Entails.trans (sepConj_elim_left _ _)
            (Entails.trans (pers_elim _) (sepConj_elim_right _ _))
        have hMode : effErased ⊢ arm64ModeCtx .erased := effErased_to_channels
        ipm enter as [hL]
        ipm have [hL, hE1] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ hEff)
        ipm have [hL, hE2] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ (Entails.trans hEff hMode))
        ipm have [hL, hD1] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ (Entails.trans hCtx' hCodeAt))
        ipm have [hL, hF1] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ (Entails.trans hCtx' hFnSpecDest))
        ipm frame!
      refine Entails.trans (sepConj_mono_left _ hCtxExtract) ?_
      rw [hRetState, hSavedAll]
      simp only [L1StepRel, retAddrRes, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn,
        l0_lrLoc, v4_tlsBase, arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure,
        hNoSlot, Bool.false_eq_true, ↓reduceIte]
      have hToPres := PreservedMap.to_preservedMatch (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) s
      simp only [v4_pure, l0_spLoc, l0_readLoc] at hToPres
      refine Entails.trans
        (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
            s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
          (⌜Arm64Loc.readLoc s .x30 = Val.int .w64 (fs.withSpOffset st.spOffset).retAddr⌝ ∗
           (PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset)
              (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc) s ∗
            (arm64DecodedAt pc (.br rn) ∗
             effErased ∗ arm64ModeCtx .erased ∗
             UnwindFnSpecAt ⟨onExit, callUnwind⟩ dest (V4CallSpec.toCallSpec sig spec) ∗
             arm64StateOwnOpt useTpidr s ∗
             ((StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
               frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks) ∗
              freeSlotsRes rb0.sp (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)) ∗
             frameRes ∗
             spec.pre (envGetList env argVars) ∗
             (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals)))))
        (by dsimp only [pc, dest]; sep_perm)
        (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ =>
          pure_sepConj_elim_left fun hLrEq =>
            Entails.trans (sepConj_mono_left _ hToPres)
              (pure_sepConj_elim_left fun hPresS => ?_))
      rw [hStackEq]
      have hTgtEq : (MachineRegs.ofState s).readReg64 rn = dest := by
        have h1 := hMatch fnLoc fnPtrVar hFnLu
        rw [readReg64_of_readLoc_gpr_bridge s rn fnLoc hLoc] at h1
        dsimp only [dest]; rw [← h1]
      have hEvalBr : evalPureInstr? pc (.br rn) (MachineRegs.ofState s) =
          some (dest, MachineRegs.ofState s) := by
        rw [← hTgtEq]; rfl
      exact arm64AtomFnSpecTailCall_core (useTpidr := useTpidr) (outerFlavor := outerFlavor)
        (cc := cc) (calleeCc := calleeCc)
        (hints := hints) (pc := pc) (dest := dest) (insn := .br rn)
        (st := st) (argVars := argVars) (onExit := onExit) (tailUnwind := callUnwind) (tp := tp) (rb0 := rb0)
        (cap := cap) (maxCalleeStack := maxCalleeStack) (calleeNeed := indStack)
        (ab := ab) (fs := fs) (tailPost := tailPost) (env := env) (tr := tr) (s := s)
        (sig := sig) (spec := spec) (flavor := flavor) (frameRes := frameRes) (cont := cont)
        hSp0Al hCap hNeedLe hPres hTailFlavOk hCompat hSp0 hSig hRetLocs hArgsChk
        hMatch hSpEq hTlsEq hLrEq hPresS hEvalBr rfl
        (fun st0 => AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl st0)
        (fun pc' rb2 hPc' hCs02 => hTailPost pc' rb2 hNoAlloc hPc' hCs02)
        (fun pc' => hTailUnwindNoAlloc pc' hNoAlloc)
    · rcases hAllocExtract with ⟨desc, calleeCc, sig, hDescMem, hCcIdEq, hCc, hFnLu, hNoSlot, hSp0,
        hSig, hTailFlavOk, hRetInReg, hSavedEq, hRetLocsEq, hArgsChk⟩
      have hNeNil : hints.tailAllocIndCallees ≠ [] := fun hE => by rw [hE] at hDescMem; cases hDescMem
      have hNeedLe := hTailAllocIndStackLe desc hDescMem
      have hRetState : st.retState = .inReg := by
        cases h : st.retState <;> simp [h, SavedLocState.beq] at hRetInReg; rfl
      have hSavedAll : st.savedMap = @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc :=
        arm64SavedMapEq_sound' hSavedEq
      have hRetLocs : calleeCc.retLocs = cc.retLocs := arm64LocListEq_sound' hRetLocsEq
      let dest := (envGet env fnPtrVar).as64
      simp only [wpTerm, arm64V4Arch_emitLeak_erased, v4_hasCallInd, v4_sepExistsT,
        v4_sepConj, v4_pure, v4_sepForallT, v4_sepImp, v4_bupd, emp_sepConj]
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_l _ _)))))
        (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_l _ _))))
          (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_l _ _)))
            (Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _))
              (Entails.trans (bupd_frame_l _ _)
                (Entails.trans (bupd_mono ?_) (AtomSep.Effects.instElimBupdWpAtEff (fun out _ => onExit out) pc _).1)))))
      simp only [sepExists_sepConj_right]; apply sepExists_elim; intro spec
      refine Entails.trans (Q := ⌜envCtx.callsInd dest ccId spec⌝ ∗ _) (by sep_perm)
        (pure_sepConj_elim_left fun hEnvCall => ?_)
      obtain ⟨realSpec, hPreBupd, hPostImpl, hFnSpecDest⟩ :=
        hTailAllocIndCalls desc calleeCc sig dest spec hDescMem
          (by rw [hCcIdEq]; exact hCc) hSig (by rw [hCcIdEq]; exact hEnvCall)
      have hCtxExtract : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢
          (effErased ∗ arm64ModeCtx .erased ∗ arm64DecodedAt pc (.br rn) ∗
           UnwindFnSpecAt ⟨onExit, tailUnwind⟩ dest (V4CallSpec.toCallSpec sig realSpec)) := by
        haveI : SepPersistent (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx)) :=
          l1Ctx_pers (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx)
        have hEff : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢ effErased := by
          simp only [l1Ctx, v4_sepConj, v4_pers]
          exact Entails.trans (sepConj_elim_left _ _)
            (Entails.trans (pers_elim _) (sepConj_elim_left _ _))
        have hCtx' : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢ ctx := by
          simp only [l1Ctx, v4_sepConj, v4_pers]
          exact Entails.trans (sepConj_elim_left _ _)
            (Entails.trans (pers_elim _) (sepConj_elim_right _ _))
        have hMode : effErased ⊢ arm64ModeCtx .erased := effErased_to_channels
        ipm enter as [hL]
        ipm have [hL, hE1] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ hEff)
        ipm have [hL, hE2] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ (Entails.trans hEff hMode))
        ipm have [hL, hD1] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ (Entails.trans hCtx' hCodeAt))
        ipm have [hL, hF1] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ (Entails.trans hCtx' hFnSpecDest))
        ipm frame!
      refine Entails.trans (sepConj_mono_left _ hCtxExtract) ?_
      rw [hRetState, hSavedAll]
      simp only [L1StepRel, retAddrRes, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn,
        l0_lrLoc, v4_tlsBase, arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure,
        hNoSlot, Bool.false_eq_true, ↓reduceIte]
      have hToPres := PreservedMap.to_preservedMatch (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) s
      simp only [v4_pure, l0_spLoc, l0_readLoc] at hToPres
      refine Entails.trans
        (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
            s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
          (⌜Arm64Loc.readLoc s .x30 = Val.int .w64 (fs.withSpOffset st.spOffset).retAddr⌝ ∗
           (PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset)
              (@PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc) s ∗
            (arm64DecodedAt pc (.br rn) ∗
             effErased ∗ arm64ModeCtx .erased ∗
             UnwindFnSpecAt ⟨onExit, tailUnwind⟩ dest (V4CallSpec.toCallSpec sig realSpec) ∗
             arm64StateOwnOpt useTpidr s ∗
             StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
             frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks ∗
             freeSlotsRes rb0.sp (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks) ∗
             frameRes ∗
             spec.pre (envGetList env argVars) ∗
             (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals)))))
        (by dsimp only [pc, dest]; sep_perm)
        (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ =>
          pure_sepConj_elim_left fun hLrEq =>
            Entails.trans (sepConj_mono_left _ hToPres)
              (pure_sepConj_elim_left fun hPresS => ?_))
      rw [← arm64L0MachineOpt_wpAtEff_eq]
      refine L0Machine.wpAtEff_bupd_left (arm64L0MachineOpt useTpidr)
        (P' := arm64DecodedAt pc (.br rn) ∗
          effErased ∗ arm64ModeCtx .erased ∗
          UnwindFnSpecAt ⟨onExit, tailUnwind⟩ dest (V4CallSpec.toCallSpec sig realSpec) ∗
          arm64StateOwnOpt useTpidr s ∗
          StackBelow rb0.sp cap ∗
          frameRes ∗
          realSpec.pre (envGetList env argVars) ∗
          (∀ₛ retVals : List Val, realSpec.post (envGetList env argVars) retVals -∗ tailPost retVals))
        (by
          have hPostWand :
              (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals) ⊢
              (∀ₛ retVals : List Val, realSpec.post (envGetList env argVars) retVals -∗ tailPost retVals) := by
            apply sepForall_intro; intro retVals
            refine sepImp_intro ?_
            exact Entails.trans
              (sepConj_mono (sepForall_elim _ retVals) (hPostImpl (envGetList env argVars) retVals))
              (sepImp_mp _ _)
          refine Entails.trans
            (Q := spec.pre (envGetList env argVars) ∗
              (arm64DecodedAt pc (.br rn) ∗
               effErased ∗ arm64ModeCtx .erased ∗
               UnwindFnSpecAt ⟨onExit, tailUnwind⟩ dest (V4CallSpec.toCallSpec sig realSpec) ∗
               arm64StateOwnOpt useTpidr s ∗
               StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
               frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks ∗
               freeSlotsRes rb0.sp (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks) ∗
               frameRes ∗
               (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals)))
            (by sep_perm) ?_
          refine Entails.trans (sepConj_mono_left _ (hPreBupd (envGetList env argVars)))
            (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
          refine Entails.trans
            (Q := arm64DecodedAt pc (.br rn) ∗
              effErased ∗ arm64ModeCtx .erased ∗
              UnwindFnSpecAt ⟨onExit, tailUnwind⟩ dest (V4CallSpec.toCallSpec sig realSpec) ∗
              arm64StateOwnOpt useTpidr s ∗
              (StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                allocaRes fn.allocas ab ∗
                frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks ∗
                freeSlotsRes rb0.sp (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)) ∗
              frameRes ∗
              realSpec.pre (envGetList env argVars) ∗
              (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ tailPost retVals))
            (by sep_perm) ?_
          rw [hReclaim]
          exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ hPostWand)))))))) ?_
      rw [arm64L0MachineOpt_wpAtEff_eq]
      have hTgtEq : (MachineRegs.ofState s).readReg64 rn = dest := by
        have h1 := hMatch fnLoc fnPtrVar hFnLu
        rw [readReg64_of_readLoc_gpr_bridge s rn fnLoc hLoc] at h1
        dsimp only [dest]; rw [← h1]
      have hEvalBr : evalPureInstr? pc (.br rn) (MachineRegs.ofState s) =
          some (dest, MachineRegs.ofState s) := by
        rw [← hTgtEq]; rfl
      exact arm64AtomFnSpecTailCall_core (useTpidr := useTpidr) (outerFlavor := outerFlavor)
        (cc := cc) (calleeCc := calleeCc)
        (hints := hints) (pc := pc) (dest := dest) (insn := .br rn)
        (st := st) (argVars := argVars) (onExit := onExit) (tailUnwind := tailUnwind) (tp := tp) (rb0 := rb0)
        (cap := cap) (maxCalleeStack := maxCalleeStack) (calleeNeed := tailAllocIndStack desc)
        (ab := ab) (fs := fs) (tailPost := tailPost) (env := env) (tr := tr) (s := s)
        (sig := sig) (spec := realSpec) (flavor := desc.flavor) (frameRes := frameRes) (cont := cont)
        hSp0Al hCap hNeedLe hPres hTailFlavOk hCompat hSp0 hSig hRetLocs hArgsChk
        hMatch hSpEq hTlsEq hLrEq hPresS hEvalBr rfl
        (fun st0 => AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl st0)
        (fun pc' rb2 hPc' hCs02 => hTailPostAlloc pc' rb2 hNeNil hPc' hCs02)
        hTailUnwindAlloc

theorem checkArm64AtomBlocksAux_getElem? (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (mcfg0 : MachCFG Instr)
    (initFreeSlots : List Int) :
    ∀ (hs : List Arm64AtomBlockHint) (bs : List V4Block),
      checkArm64AtomBlocksAux atom ccTable cc hints mcfg0 initFreeSlots hs bs = true →
      ∀ (i : Nat) (h : Arm64AtomBlockHint) (b : V4Block),
        hs[i]? = some h → bs[i]? = some b →
        checkArm64AtomBlock atom ccTable cc hints mcfg0 initFreeSlots h b = true
  | [], [], _, _, _, _, hh, _ => by simp at hh
  | [], _ :: _, hChk, _, _, _, _, _ => by simp [checkArm64AtomBlocksAux] at hChk
  | _ :: _, [], hChk, _, _, _, _, _ => by simp [checkArm64AtomBlocksAux] at hChk
  | h0 :: hs, b0 :: bs, hChk, 0, h, b, hh, hb => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hh hb
      subst hh; subst hb
      simp only [checkArm64AtomBlocksAux, Bool.and_eq_true] at hChk
      exact hChk.1
  | _ :: hs, _ :: bs, hChk, i + 1, h, b, hh, hb => by
      simp only [List.getElem?_cons_succ] at hh hb
      simp only [checkArm64AtomBlocksAux, Bool.and_eq_true] at hChk
      exact checkArm64AtomBlocksAux_getElem? atom ccTable cc hints mcfg0 initFreeSlots hs bs
        hChk.2 i h b hh hb

theorem checkArm64AtomSegmentBlocksAux_getElem? (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (mcfg0 : MachCFG Instr)
    (initFreeSlots : List Int) :
    ∀ (hs : List Arm64AtomBlockHint) (bs : List V4Block),
      checkArm64AtomSegmentBlocksAux atom ccTable cc hints mcfg0 initFreeSlots hs bs = true →
      ∀ (i : Nat) (h : Arm64AtomBlockHint) (b : V4Block),
        hs[i]? = some h → bs[i]? = some b →
        checkArm64AtomSegmentBlock atom ccTable cc hints mcfg0 initFreeSlots h b = true
  | [], [], _, _, _, _, hh, _ => by simp at hh
  | [], _ :: _, hChk, _, _, _, _, _ => by simp [checkArm64AtomSegmentBlocksAux] at hChk
  | _ :: _, [], hChk, _, _, _, _, _ => by simp [checkArm64AtomSegmentBlocksAux] at hChk
  | h0 :: hs, b0 :: bs, hChk, 0, h, b, hh, hb => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hh hb
      subst hh; subst hb
      simp only [checkArm64AtomSegmentBlocksAux, Bool.and_eq_true] at hChk
      exact hChk.1
  | _ :: hs, _ :: bs, hChk, i + 1, h, b, hh, hb => by
      simp only [List.getElem?_cons_succ] at hh hb
      simp only [checkArm64AtomSegmentBlocksAux, Bool.and_eq_true] at hChk
      exact checkArm64AtomSegmentBlocksAux_getElem? atom ccTable cc hints mcfg0 initFreeSlots hs bs
        hChk.2 i h b hh hb

theorem checkArm64SegmentNoNonStopExitAux_getElem? :
    ∀ (hs : List Arm64AtomBlockHint) (bs : List V4Block),
      checkArm64SegmentNoNonStopExitAux hs bs = true →
      ∀ (i : Nat) (h : Arm64AtomBlockHint) (b : V4Block),
        hs[i]? = some h → bs[i]? = some b → h.dead = false → h.stop = false →
        (match b.term with | .br _ _ | .condBr _ _ _ _ _ | .switch _ _ _ | .unreachable => True | _ => False)
  | [], [], _, _, _, _, hh, _, _, _ => by simp at hh
  | [], _ :: _, hChk, _, _, _, _, _, _, _ => by simp [checkArm64SegmentNoNonStopExitAux] at hChk
  | _ :: _, [], hChk, _, _, _, _, _, _, _ => by simp [checkArm64SegmentNoNonStopExitAux] at hChk
  | h0 :: hs, b0 :: bs, hChk, 0, h, b, hh, hb, hnd, hns => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hh hb
      subst hh; subst hb
      simp only [checkArm64SegmentNoNonStopExitAux, Bool.and_eq_true, hnd, hns, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte] at hChk
      cases ht : b0.term <;> simp [ht] at hChk ⊢
  | _ :: hs, _ :: bs, hChk, i + 1, h, b, hh, hb, hnd, hns => by
      simp only [List.getElem?_cons_succ] at hh hb
      simp only [checkArm64SegmentNoNonStopExitAux, Bool.and_eq_true] at hChk
      exact checkArm64SegmentNoNonStopExitAux_getElem? hs bs hChk.2 i h b hh hb hnd hns

end -- public section

private theorem arm64WpSyscallNoTpidr_frame (lm : LeakModel) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (R : SepProp) (nr : BitVec 64) (args : List Val) (k : Val → SepProp) :
    (R ∗ arm64V4ArchNoTpidr.wpSyscall lm cfg onExit nr args k) ⊢
      arm64V4ArchNoTpidr.wpSyscall lm cfg onExit nr args (fun r => R ∗ k r) := by
  dsimp only [arm64V4ArchNoTpidr, arm64WpSyscallNoTpidr]
  cases lm with
  | traced =>
      ipm enter as [_, pure hF]
      exact False.elim hF
  | erased =>
  cases arm64SyscallContract.whitelist nr with
  | none =>
      dsimp only
      ipm enter as [_, pure hF]
      exact False.elim hF
  | some sc =>
      dsimp only
      cases sc.isExiting with
      | true =>
          simp only [↓reduceIte]
          ipm enter as [hR, hW]
          ipm intro pc, rb, tr, hPure, hSite
          ipm have hRes from hyp hW with [val pc, val rb, val tr, hyp hPure, hyp hSite]
          ipm goal exact hRes
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          ipm enter as [hR, hW]
          ipm intro pc, rb, tr, hPure, hSite, onExit', hSub
          ipm have hWp from hyp hW with
            [val pc, val rb, val tr, hyp hPure, hyp hSite, val onExit', hyp hSub]
          ipm have hF consuming [hWp, hR] by AtomSep.Effects.wpAtEff_frame R
          have hPostMono : ∀ pc' : BitVec 64,
              ((⌜pc' = pc + 4#64⌝ ∗ arm64DitInv .erased ∗
                ∃ₛ r : BitVec 64, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                  arm64SyscallLeakRes .erased tr' ∗ AtomSep.regsOwn { rb with x0 := r } ∗
                  k (.int .w64 r)) ∗ R) ⊢
              (⌜pc' = pc + 4#64⌝ ∗ arm64DitInv .erased ∗
                ∃ₛ r : BitVec 64, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                  arm64SyscallLeakRes .erased tr' ∗ AtomSep.regsOwn { rb with x0 := r } ∗
                  (R ∗ k (.int .w64 r))) := by
            intro pc'
            ipm enter as [[pure hPc, [hDit, ⟨r, ⟨tr', [hLk, [hRegs, hK]]⟩⟩]], hR0]
            ipm goal split
            · ipm goal pure; exact hPc
            · ipm goal split left [hDit]
              · ipm goal exact hDit
              · ipm goal exists r, tr'
                ipm frame!
          ipm have hF2 consuming hF by AtomSep.Effects.wpAtEff_mono hPostMono
          ipm goal exact hF2

private theorem arm64WpSyscallOpt_frame (svcNoTpidr : Bool) (lm : LeakModel) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (R : SepProp) (nr : BitVec 64) (args : List Val) (k : Val → SepProp) :
    (R ∗ (arm64V4ArchOpt svcNoTpidr).wpSyscall lm cfg onExit nr args k) ⊢
      (arm64V4ArchOpt svcNoTpidr).wpSyscall lm cfg onExit nr args (fun r => R ∗ k r) := by
  cases svcNoTpidr with
  | false => exact arm64WpSyscall_frame lm cfg onExit R nr args k
  | true => exact arm64WpSyscallNoTpidr_frame lm cfg onExit R nr args k

end ProofLib.Arm64.V4
