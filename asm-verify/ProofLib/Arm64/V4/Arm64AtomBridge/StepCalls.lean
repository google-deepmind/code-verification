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
# `Arm64AtomBridge.StepCalls`

Internal step soundness lemmas for calls (`Call26D64`, `SelfCall`, `Blr`), `D64` spill/reload, `AdrpAdd`, and `MovkUndef`.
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

/-- Shared `UnwindFnSpecAt` call-step core for both direct `.call26` (`BL`) and indirect `BLR rn`
    calls, parameterized by `useTpidr : Bool`, `callUnwind`, and caller-framed `frameRes`. -/
private theorem arm64AtomFnSpecCall_core
    {useTpidr : Bool}
    {ctx : SepProp} [SepPersistent ctx]
    {cc calleeCc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {pc dest : BitVec 64} {insn : Instr}
    {st st' : Arm64StepState} {argVars : List VarId}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {callUnwind : BitVec 64 → SepProp}
    {tp : BitVec 64} {rb0 : MachineRegs} {cap maxCalleeStack calleeNeed : Nat}
    {ab : AllocaId → BitVec 64} {fs : FrameState Arm64Loc}
    {env : List Val} {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {sig : CallSig} {spec : V4CallSpec SepProp} {flavor : AbiFlavor}
    {frameRes : SepProp}
    {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hFrameMod : hints.frameSize % 16 = 0)
    (hSp0Al : rb0.sp.toNat % 16 = 0)
    (hCap : hints.frameSize + maxCalleeStack ≤ cap)
    (hNeedLe : calleeNeed ≤ maxCalleeStack)
    (hCompat : FsCompat rb0 ab fs)
    (hSpOff : st.spOffset = -(hints.frameSize : Int))
    (hSig : callConvToCallSig? calleeCc calleeNeed flavor = some sig)
    (hNoX30 : (calleeCc.argLocs.any fun l => arm64LocEq l Arm64Loc.x30) = false)
    (hArgsChk : checkLocsVars st.locMap calleeCc.argLocs argVars = true)
    (hRetDisj : @retAddrDisjoint Arm64Loc arm64LocDecEq (some Arm64Loc.x30) cc
      st.retState [Arm64Loc.x30] = true)
    (hSavedOk : arm64SavedOkAcrossFnSpecCallD64For flavor st.savedMap = true)
    (hSt'Eq : { st with locMap := arm64AtomCallNextLocMapFor flavor st.locMap calleeCc } = st')
    (hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s)
    (hSpEq : s.sp = (fs.withSpOffset st.spOffset).currentSp)
    (hTlsEq : s.tpidrEl0 = tp)
    (hEval : evalPureInstr? pc insn (MachineRegs.ofState s) =
      some (dest, (MachineRegs.ofState s).writeReg64 Reg.lr (pc + 4#64)))
    (hZero : AtomSep.Effects.isZeroMemNoSvc insn = true)
    (hDit : ∀ st0 : _root_.Arm64.State, (execInstPure insn st0).dit = st0.dit)
    (hCont : ∀ (fs' : FrameState Arm64Loc) (s' : _root_.Arm64.State)
        (env' : List Val) (tr' : List (AsmCore.Effect RegWidth)),
      FsCompat rb0 ab fs' →
      (∀ slots, d64SpillsRes fs' slots = d64SpillsRes fs slots) →
      (∃ pref : List Val, env' = pref ++ env ∧ pref.length = calleeCc.retLocs.length) →
      (flavor ≠ .goInternal →
        ∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 →
          (s'.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 =
            (s.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64) →
      (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fs'.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
        frameRes ∗
        k env') ⊢
      WpAtEff (fun out _ => onExit out) (pc + 4#64) cont)
    (hUnwind : ∀ pc' : BitVec 64,
      (StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
        callUnwind pc' ∗
        PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
        retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
        arm64TpidrOwnOpt useTpidr tp ∗
        frameRes) ⊢
      cont pc')
    (hcpu : AtomSep.instrSupportedBy .baseline insn = true := by rfl) :
    (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
      effErased ∗ arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗
      UnwindFnSpecAt ⟨onExit, callUnwind⟩ dest (V4CallSpec.toCallSpecAtSp sig (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec) ∗
      arm64StateOwnOpt useTpidr s ∗
      PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
      retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
      StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
      frameRes ∗
      spec.pre (envGetList env argVars) ∗
      (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ k (retVals.reverse ++ env))) ⊢
    WpAtEff (fun out _ => onExit out) pc cont := by
  let rb1 : MachineRegs := (MachineRegs.ofState s).writeReg64 Reg.lr (pc + 4#64)
  let s1 : _root_.Arm64.State := arm64ApplyRegs rb1 s
  have hStepBl := arm64_step_pure_erased_wp_opt useTpidr (onExit := fun out _ => onExit out)
    (pc := pc) (nextPc := dest) (insn := insn) (s := s) (rb' := rb1) (tr := tr)
    hEval hZero hDit (hcpu := hcpu)
  simp only [arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased] at hStepBl
  have hSp1 : rb1.sp = rb0.sp - BitVec.ofNat 64 hints.frameSize := by
    have h1 : rb1.sp = s.sp := rfl
    rw [h1, hSpEq]
    simp only [FrameState.withSpOffset, FrameState.currentSp, hSpOff, hCompat.1]
    rw [BitVec.sub_eq_add_neg]; simp [intToBv64, BitVec.ofInt_neg]
  have hSp1Al : rb1.sp.toNat % 16 = 0 := by
    rw [hSp1]
    have hNeg : rb0.sp - BitVec.ofNat 64 hints.frameSize =
        rb0.sp + intToBv64 (-(hints.frameSize : Int)) := by
      rw [BitVec.sub_eq_add_neg]; simp [intToBv64, BitVec.ofInt_neg]
    rw [hNeg]
    have hAl := sp_aligned_of_offset hSp0Al (by omega : (-(hints.frameSize : Int)) % 16 = 0)
    rw [beq_iff_eq] at hAl
    have hToNat := congrArg BitVec.toNat hAl
    rw [BitVec.toNat_and] at hToNat
    have hMask : (0xf#64 : BitVec 64).toNat = 15 := rfl
    rw [hMask, Nat.and_two_pow_sub_one_eq_mod _ 4] at hToNat
    simpa using hToNat
  have hCapCallee :
      (V4CallSpec.toCallSpecAtSp sig (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec).sig.stackNeed ≤
        cap - hints.frameSize := by
    have hNeed := (callConvToCallSig?_unpack_local hSig).2.2.1
    dsimp only [V4CallSpec.toCallSpecAtSp, CallSig.withSp_stackNeed]; rw [hNeed]; omega
  have hX30_1 : rb1.x30 = pc + 4#64 := rfl
  have hS1Other : ∀ l : Arm64Loc, l ≠ .x30 → Arm64Loc.readLoc s1 l = Arm64Loc.readLoc s l := by
    intro l hne
    have hR : Arm64Loc.readLoc s1 l = Arm64Loc.readMachineRegs rb1 l := by
      rw [arm64ApplyRegs_readLoc]
    rw [hR]
    have hRbEq : rb1 = MachineRegs.ofState (Arm64Loc.writeLoc s .x30 (.int .w64 (pc + 4#64))) := by
      have h1 := MachineRegs.ofState_writeReg64 s (.gpr 30#5) (pc + 4#64)
      simpa [rb1, Reg.lr, Arm64Loc.writeLoc, Arm64Loc.x30, _root_.Arm64.CpuState.writeReg64,
        Val.as64] using h1.symm
    rw [hRbEq, Arm64Loc.readMachineRegs_ofState]
    exact Arm64Loc.readLoc_writeLoc_other s hne.symm _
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
      apply List.map_congr_left; intro l hl
      have hne : l ≠ .x30 := by
        intro h30; subst h30
        rw [List.any_eq_false] at hNoX30
        have := hNoX30 .x30 hl; simp [arm64LocEq] at this
      have hS1 := hS1Other l hne
      rw [arm64ApplyRegs_readLoc] at hS1
      exact hS1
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
              have hLu : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap l = some v := h.1
              simp only [List.map_cons, envGetList, hMatch l v hLu, ih h.2]
    exact hCL hArgsChk
  have hCallWp :
      (effErased ∗
        UnwindFnSpecAt ⟨onExit, callUnwind⟩ dest (V4CallSpec.toCallSpecAtSp sig (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec) ∗
        regsOwn rb1 ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
        spec.pre (envGetList env argVars)) ⊢
      WpAtEff (fun out _ => onExit out) dest (fun pc' =>
        (⌜pc' = pc + 4#64⌝ ∗
         ∃ₛ rb2, ⌜CalleeSavedPreservedFor sig.flavor rb1 rb2⌝ ∗
           regsOwn rb2 ∗
           StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
           spec.post (envGetList env argVars) (readCallConvRets calleeCc rb2))
        ∨ₛ
        (StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
          callUnwind pc')) := by
    have hRetsEq : ∀ rb2, (sig.readRets rb2).map abiValToValExact = readCallConvRets calleeCc rb2 := by
      intro rb2
      rcases callConvToCallSig?_unpack_local hSig with ⟨_, hR, _, _⟩
      rw [CallSig.readRets, List.map_map]
      exact arm64Locs_mapM_read rb2 calleeCc.retLocs sig.retLocs hR
    let spSpec := V4CallSpec.toCallSpecAtSp sig (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec
    have hFnReach : Reaches onExit dest
        (UnwindFnSpecAt ⟨onExit, callUnwind⟩ dest spSpec ∗
         regsOwn rb1 ∗ StackBelow rb1.sp (cap - hints.frameSize) ∗
         spSpec.pre (spSpec.sig.readArgs rb1))
        (fun pc' =>
          (⌜pc' = rb1.x30⌝ ∗ ∃ₛ rb2,
            ⌜CalleeSavedPreservedFor spSpec.sig.flavor rb1 rb2⌝ ∗
            regsOwn rb2 ∗ StackBelow rb1.sp (cap - hints.frameSize) ∗
            spSpec.post (spSpec.sig.readArgs rb1) (spSpec.sig.readRets rb2))
          ∨ₛ
          (StackBelow rb1.sp (cap - hints.frameSize) ∗ callUnwind pc')) := by
      have hAbi := unwindFnSpecAt_iff_unwindAbiCallOk.mp
        (Entails.refl (UnwindFnSpecAt ⟨onExit, callUnwind⟩ dest spSpec))
      exact hAbi rb1 (cap - hints.frameSize) hSp1Al hCapCallee
    have hEffReach := reaches_iff_reachesEff_erased.mp hFnReach
    have hWp := wpAtEff_of_reachesEff hEffReach
    rw [hSp1, hX30_1] at hWp
    refine Entails.trans ?_ (Entails.trans hWp (wpAtEff_mono fun pc' =>
      sepOr_elim
        (Entails.trans (sepConj_mono_right _ (sepExists_elim fun rb2 => ?_)) (sepOr_intro_left _ _))
        (sepOr_intro_right _ _)))
    · dsimp only [spSpec, V4CallSpec.toCallSpecAtSp, V4CallSpec.toCallSpec] at hArgsEq ⊢
      simp only [CallSig.withSp_readArgs_a64_sp, CallSig.withSp_readArgs_take]
      rw [hArgsEq]
      refine Entails.trans (Q := effErased ∗
          (UnwindFnSpecAt ⟨onExit, callUnwind⟩ dest (V4CallSpec.toCallSpecAtSp sig (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec) ∗
            regsOwn rb1 ∗ StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
            spec.pre (envGetList env argVars)))
        (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (pure_sepConj_intro_left hSp1 Entails.rfl)))))
    · refine Entails.trans ?_ (sepExists_intro _ rb2)
      dsimp only [spSpec, V4CallSpec.toCallSpecAtSp, V4CallSpec.toCallSpec,
        CallSig.withSp_flavor, CallSig.withSp_readRets] at hArgsEq ⊢
      simp only [CallSig.withSp_readArgs_take]
      rw [hArgsEq, hRetsEq rb2]; exact Entails.rfl
  let FrameAfterBl :=
    l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
    effErased ∗
    UnwindFnSpecAt ⟨onExit, callUnwind⟩ dest (V4CallSpec.toCallSpecAtSp sig (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec) ∗
    StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
    PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
    retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
    frameRes ∗
    spec.pre (envGetList env argVars) ∗
    (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗
      k (retVals.reverse ++ env))
  have hStepBlFramed :
      ((arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗ arm64StateOwnOpt useTpidr s) ∗
        FrameAfterBl) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt (fun out _ => onExit out) pc dest
        (arm64StateOwnOpt useTpidr s1 ∗ FrameAfterBl) := by
    have hStep0 : (arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗ arm64StateOwnOpt useTpidr s) ⊢
        (arm64L0MachineOpt useTpidr).wpAtEffAt (fun out _ => onExit out) pc dest
          (arm64StateOwnOpt useTpidr s1) := by
      refine Entails.trans (by sep_perm) (Entails.trans hStepBl ?_)
      exact wpAtEff_mono fun _ => sepConj_mono_right _ (sepConj_elim_left _ _)
    exact L0Machine.wpAtEffAt_frame (arm64L0MachineOpt useTpidr) FrameAfterBl hStep0
  refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt useTpidr) (pc1 := dest)
    (mid := arm64StateOwnOpt useTpidr s1 ∗ FrameAfterBl) ?_ ?_
  · refine Entails.trans ?_ hStepBlFramed
    dsimp only [FrameAfterBl]; sep_perm
  · let FrameCall :=
      l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
      arm64TpidrOwnOpt useTpidr s1.tpidrEl0 ∗
      PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
      retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
      frameRes ∗
      (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗
        k (retVals.reverse ++ env))
    have hState1 : arm64StateOwnOpt useTpidr s1 = (regsOwn rb1 ∗ arm64TpidrOwnOpt useTpidr s1.tpidrEl0) := by
      simp [arm64StateOwnOpt, s1, arm64ApplyRegs_ofState]
    have hCallFramed : (arm64StateOwnOpt useTpidr s1 ∗ FrameAfterBl) ⊢
        WpAtEff (fun out _ => onExit out) dest (fun pc' =>
          ((⌜pc' = pc + 4#64⌝ ∗
            ∃ₛ rb2, ⌜CalleeSavedPreservedFor sig.flavor rb1 rb2⌝ ∗
              regsOwn rb2 ∗
              StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
              spec.post (envGetList env argVars) (readCallConvRets calleeCc rb2))
           ∨ₛ
           (StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
             callUnwind pc')) ∗
          FrameCall) := by
      rw [hState1]
      refine Entails.trans
        (Q := (effErased ∗
            UnwindFnSpecAt ⟨onExit, callUnwind⟩ dest (V4CallSpec.toCallSpecAtSp sig (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec) ∗
            regsOwn rb1 ∗
            StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
            spec.pre (envGetList env argVars)) ∗ FrameCall)
        (by dsimp only [FrameAfterBl, FrameCall]; sep_perm) ?_
      exact Entails.trans (sepConj_mono_left _ hCallWp) (wpAtEff_frame FrameCall)
    refine Entails.trans (Entails.trans hCallFramed
      (Entails.of_eq (sepConj_emp _).symm)) ?_
    refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_))
      wpAtEff_bind
    refine Entails.trans (sepConj_elim_right _ _) ?_
    rw [sepOr_sepConj_left]
    refine sepOr_elim ?_ ?_
    rotate_left
    · refine wpAtEff_of_reachesEff (reachesEffG_conseq (A := arm64EffHoareArch) (Entails.refl _)
        (reachesEffG_refl (A := arm64EffHoareArch) (onExit := fun out _ => onExit out) (pc := pc'))
        (fun pc'' => pure_sepConj_elim_left fun hEq => by
          subst hEq
          have hS1Tls : s1.tpidrEl0 = tp := by rw [arm64ApplyRegs_tpidr, hTlsEq]
          refine Entails.trans ?_ (hUnwind pc'')
          refine Entails.trans
            (Q := (StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
              callUnwind pc'' ∗
              PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
              retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
              arm64TpidrOwnOpt useTpidr s1.tpidrEl0 ∗
              frameRes) ∗
             (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
              (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗
                k (retVals.reverse ++ env))))
            (by dsimp only [FrameCall]; sep_perm) ?_
          rw [hS1Tls]
          exact sepConj_elim_left _ _))
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hPc' => ?_
    subst hPc'
    rw [sepExists_sepConj_left]
    apply sepExists_elim; intro rb2
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hCsFor => ?_
    have hSigFl : sig.flavor = flavor := (callConvToCallSig?_unpack_local hSig).2.2.2
    rw [hSigFl] at hCsFor
    let s2 : _root_.Arm64.State := arm64ApplyRegs rb2 s1
    have hRb2Eq : MachineRegs.ofState s2 = rb2 := arm64ApplyRegs_ofState rb2 s1
    have hRb1Eq : MachineRegs.ofState s1 = rb1 := arm64ApplyRegs_ofState rb1 s
    have hS2Sp : s2.sp = s.sp := by
      have h1 : s2.sp = rb2.sp := by
        have := congrArg MachineRegs.sp hRb2Eq; simpa [MachineRegs.ofState] using this
      have h2 : rb1.sp = s.sp := rfl
      rw [h1, hCsFor.sp_eq, h2]
    have hS2Tls : s2.tpidrEl0 = tp := by
      rw [arm64ApplyRegs_tpidr, arm64ApplyRegs_tpidr, hTlsEq]
    have hState2 : (regsOwn rb2 ∗ arm64TpidrOwnOpt useTpidr s1.tpidrEl0) = arm64StateOwnOpt useTpidr s2 := by
      simp [arm64StateOwnOpt, hRb2Eq, s2, arm64ApplyRegs_tpidr]
    have hPresS1 : PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s =
        PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s1 :=
      preservedMap_interp_eq_of_other_x30 (arm64SavedOk_no_x30_inReg_for hSavedOk) hS1Other
    let retVals := readCallConvRets calleeCc rb2
    have hRetsS2 : calleeCc.retLocs.map (Arm64Loc.readLoc s2) = retVals := by
      dsimp only [retVals, readCallConvRets]
      apply List.map_congr_left; intro l _
      rw [← Arm64Loc.readMachineRegs_ofState s2, hRb2Eq]
    have hEnvLen : ∃ pref : List Val,
        retVals.reverse ++ env = pref ++ env ∧ pref.length = calleeCc.retLocs.length :=
      ⟨retVals.reverse, rfl, by simp [retVals, readCallConvRets]⟩
    have hWandK : ((∀ₛ rv : List Val, spec.post (envGetList env argVars) rv -∗ k (rv.reverse ++ env)) ∗
        spec.post (envGetList env argVars) retVals) ⊢ k (retVals.reverse ++ env) :=
      Entails.trans (sepConj_mono_left _ (sepForall_elim _ retVals)) (sepImp_mp _ _)
    by_cases hGo : flavor = .goInternal
    · subst hGo
      have hS2Gpr : ∀ l ∈ arm64GprCalleeSavedFor .goInternal, Arm64Loc.readLoc s2 l = Arm64Loc.readLoc s1 l := by
        intro l hl
        rw [← Arm64Loc.readMachineRegs_ofState s2, ← Arm64Loc.readMachineRegs_ofState s1,
          hRb2Eq, hRb1Eq]
        exact gpr_eq_of_goInternal hCsFor hl
      have hPresSync :
          PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ⊢
          PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s2 := by
        rw [hPresS1]
        exact preservedMap_goInternal_sync hSavedOk hS2Gpr
      have hRetEq : retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s =
          retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s2 := by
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
        rw [locMap_lookup_filter_key'] at hl
        cases hsurv : arm64AtomCallSurvivingLocFor .goInternal l with
        | false => rw [hsurv] at hl; cases hl
        | true =>
            rw [hsurv] at hl
            have hOrig := hMatch l v hl
            simp only [arm64AtomCallSurvivingLocFor, Bool.or_eq_true, List.any_eq_true] at hsurv
            rcases hsurv with hsp | ⟨pl', hplMem, hplEq⟩
            · have hlSp : l = .sp := arm64LocIdx_inj (eq_of_beq hsp)
              subst hlSp; simp [Arm64Loc.readLoc, hS2Sp] at hOrig ⊢; exact hOrig
            · have hEq : pl' = l := arm64LocIdx_inj (eq_of_beq hplEq)
              subst hEq
              have hne30 : pl' ≠ .x30 := by
                intro h30; subst h30; simp [arm64GprCalleeSavedFor] at hplMem
              rw [hS2Gpr pl' hplMem, hS1Other pl' hne30, hOrig]
      have hNextMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
          (arm64AtomCallNextLocMapFor .goInternal st.locMap calleeCc) (retVals.reverse ++ env) s2 := by
        dsimp only [arm64AtomCallNextLocMapFor, LocMap.pushLocs]
        rw [← hRetsS2]
        exact envMatches_pushLocsAux_live' hKeptMatch
      have hStepRel2 :
          (arm64StateOwnOpt useTpidr s2 ∗
           PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s2 ∗
           retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s2) ⊢
          L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fs.withSpOffset st'.spOffset)
            st'.locMap st'.savedMap st'.retState (retVals.reverse ++ env) tr s2 := by
        rw [← hSt'Eq]
        simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
          arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure]
        refine pure_sepConj_intro_left ⟨hNextMatch, ?_, hS2Tls⟩ ?_
        · rw [hS2Sp, hSpEq]; rfl
        · sep_perm
      refine Entails.trans ?_
        (hCont fs s2 (retVals.reverse ++ env) tr hCompat (fun _ => rfl) hEnvLen (fun hne => absurd rfl hne))
      refine Entails.trans
        (Q := l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
          ((regsOwn rb2 ∗ arm64TpidrOwnOpt useTpidr s1.tpidrEl0) ∗
           PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
           retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s) ∗
          StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
          frameRes ∗
          ((∀ₛ rv : List Val, spec.post (envGetList env argVars) rv -∗ k (rv.reverse ++ env)) ∗
           spec.post (envGetList env argVars) retVals))
        (by dsimp only [FrameCall, retVals]; sep_perm) ?_
      rw [hState2, hRetEq]
      refine sepConj_mono_right _ (sepConj_mono ?_ (sepConj_mono_right _ (sepConj_mono_right _ hWandK)))
      exact Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hPresSync)) hStepRel2
    · have hCs : CalleeSavedPreserved rb1 rb2 := hCsFor.toSysv hGo
      have hSavedOkAapcs : arm64SavedOkAcrossFnSpecCallD64 st.savedMap = true := by
        cases flavor with
        | sysv => exact hSavedOk
        | fixedX18 => exact hSavedOk
        | goInternal => exact absurd rfl hGo
      have hGprEq : arm64GprCalleeSavedFor flavor = arm64GprCalleeSaved := by
        cases flavor with
        | sysv | fixedX18 => rfl
        | goInternal => exact absurd rfl hGo
      have hCsS : CalleeSavedPreserved (MachineRegs.ofState s1) (MachineRegs.ofState s2) := by
        rw [hRb1Eq, hRb2Eq]; exact hCs
      have hS2Gpr : ∀ l ∈ arm64GprCalleeSaved, Arm64Loc.readLoc s2 l = Arm64Loc.readLoc s1 l := by
        intro l hl
        rw [← Arm64Loc.readMachineRegs_ofState s2, ← Arm64Loc.readMachineRegs_ofState s1,
          hRb2Eq, hRb1Eq]
        exact gpr_eq_of_calleeSaved hCs hl
      let fs' : FrameState Arm64Loc := fsUpdateV8To15 st.savedMap fs rb2
      have hFs'Eq : fsUpdateV8To15 st.savedMap (fs.withSpOffset st.spOffset) (MachineRegs.ofState s2) =
          fs'.withSpOffset st.spOffset := by
        rw [hRb2Eq]; rfl
      have hPresSync :
          PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ⊢
          ⌜∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 → (Arm64Loc.v n, .inReg) ∈ st.savedMap →
            Arm64Loc.readLoc s1 (.v n) = fs.savedPreserved (.v n)⌝ ∗
          PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs'.withSpOffset st.spOffset) st.savedMap s2 := by
        rw [hPresS1, ← hFs'Eq]
        exact preservedMap_v815_sync hSavedOkAapcs hCsS hS2Gpr
      have hRetEq : retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s =
          retAddrRes (arm64L0MachineOpt useTpidr) cc (fs'.withSpOffset st.spOffset) st.retState s2 := by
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
          (st.locMap.filter fun p => arm64AtomCallSurvivingLocFor flavor p.1) env s2 := by
        intro l v hl
        rw [locMap_lookup_filter_key'] at hl
        cases hsurv : arm64AtomCallSurvivingLocFor flavor l with
        | false => rw [hsurv] at hl; cases hl
        | true =>
            rw [hsurv] at hl
            have hOrig := hMatch l v hl
            simp only [arm64AtomCallSurvivingLocFor, hGprEq, Bool.or_eq_true, List.any_eq_true] at hsurv
            rcases hsurv with hsp | ⟨pl', hplMem, hplEq⟩
            · have hlSp : l = .sp := arm64LocIdx_inj (eq_of_beq hsp)
              subst hlSp; simp [Arm64Loc.readLoc, hS2Sp] at hOrig ⊢; exact hOrig
            · have hEq : pl' = l := arm64LocIdx_inj (eq_of_beq hplEq)
              subst hEq
              have hne30 : pl' ≠ .x30 := by
                intro h30; subst h30; simp [arm64GprCalleeSaved] at hplMem
              rw [hS2Gpr pl' hplMem, hS1Other pl' hne30, hOrig]
      have hNextMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
          (arm64AtomCallNextLocMapFor flavor st.locMap calleeCc) (retVals.reverse ++ env) s2 := by
        dsimp only [arm64AtomCallNextLocMapFor, LocMap.pushLocs]
        rw [← hRetsS2]
        exact envMatches_pushLocsAux_live' hKeptMatch
      have hStepRel2 :
          (arm64StateOwnOpt useTpidr s2 ∗
           PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs'.withSpOffset st.spOffset) st.savedMap s2 ∗
           retAddrRes (arm64L0MachineOpt useTpidr) cc (fs'.withSpOffset st.spOffset) st.retState s2) ⊢
          L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fs'.withSpOffset st'.spOffset)
            st'.locMap st'.savedMap st'.retState (retVals.reverse ++ env) tr s2 := by
        rw [← hSt'Eq]
        simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
          arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure]
        refine pure_sepConj_intro_left ⟨hNextMatch, ?_, hS2Tls⟩ ?_
        · rw [hS2Sp, hSpEq]; rfl
        · sep_perm
      refine Entails.trans
        (Q := PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
          (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
           (regsOwn rb2 ∗ arm64TpidrOwnOpt useTpidr s1.tpidrEl0) ∗
           retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
           StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
           frameRes ∗
           ((∀ₛ rv : List Val, spec.post (envGetList env argVars) rv -∗ k (rv.reverse ++ env)) ∗
            spec.post (envGetList env argVars) retVals)))
        (by dsimp only [FrameCall, retVals]; sep_perm) ?_
      refine Entails.trans (sepConj_mono_left _ hPresSync) ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hSync => ?_
      have hCompat' : FsCompat rb0 ab fs' := by
        have hEqFs' : fs' = fsUpdateV8To15 st.savedMap fs (MachineRegs.ofState s2) := by rw [hRb2Eq]
        rw [hEqFs']
        exact fsCompat_updateV8To15 hCompat hCsS hSync
      have hD815 : ∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 →
          (s2.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 =
            (s.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 := by
        intro n h8 h15
        have hS2 : s2.readVReg128 (BitVec.ofNat 5 n.val) =
            rb2.readVReg128 (BitVec.ofNat 5 n.val) := by
          rw [← MachineRegs.readVReg128_ofState, hRb2Eq]
        have hS0 : rb1.readVReg128 (BitVec.ofNat 5 n.val) =
            s.readVReg128 (BitVec.ofNat 5 n.val) := by
          rw [← MachineRegs.readVReg128_ofState]; rfl
        rw [hS2, ← hS0]
        exact d815_eq_of_calleeSaved hCs n h8 h15
      have hD64Eq : ∀ slots, d64SpillsRes fs' slots = d64SpillsRes fs slots := by
        intro slots
        have hEqFs' : fs' = fsUpdateV8To15 st.savedMap fs (MachineRegs.ofState s2) := by rw [hRb2Eq]
        rw [hEqFs']
        exact d64SpillsRes_fsUpdateV8To15 hCsS hSync slots
      refine Entails.trans ?_ (hCont fs' s2 (retVals.reverse ++ env) tr hCompat' hD64Eq hEnvLen (fun _ => hD815))
      rw [hState2, hRetEq]
      refine Entails.trans
        (Q := l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
          (arm64StateOwnOpt useTpidr s2 ∗
           PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs'.withSpOffset st.spOffset) st.savedMap s2 ∗
           retAddrRes (arm64L0MachineOpt useTpidr) cc (fs'.withSpOffset st.spOffset) st.retState s2) ∗
          StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
          frameRes ∗
          ((∀ₛ rv : List Val, spec.post (envGetList env argVars) rv -∗ k (rv.reverse ++ env)) ∗
           spec.post (envGetList env argVars) retVals))
        (by sep_perm) ?_
      exact sepConj_mono_right _ (sepConj_mono hStepRel2 (sepConj_mono_right _ (sepConj_mono_right _ hWandK)))

/-- Shared `GoAbiCallOk` call-step core for Go `-8(sp)` red-zone direct `.call26` (`BL`),
    self-call (`BL`), and indirect (`BLR rn`) calls, parameterized by `useTpidr : Bool`. -/
private theorem arm64AtomGoCall_core
    {useTpidr : Bool}
    {ctx : SepProp} [SepPersistent ctx]
    {cc calleeCc : CallConv Arm64Loc} {hints : Arm64AtomHints}
    {pc dest : BitVec 64} {insn : Instr} {st st' : Arm64StepState} {argVars : List VarId}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {tp : BitVec 64} {rb0 : MachineRegs} {cap maxCalleeStack calleeNeed : Nat}
    {ab : AllocaId → BitVec 64} {fs : FrameState Arm64Loc}
    {env : List Val} {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {spec : V4CallSpec SepProp} {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hGoRed : hints.goFpRedZone = true)
    (hFrameMod : hints.frameSize % 16 = 0)
    (hSp0Al : rb0.sp.toNat % 16 = 0)
    (hRedSp : hints.frameSize + 8 ≤ rb0.sp.toNat)
    (hCap : hints.frameSize + maxCalleeStack ≤ cap)
    (hNeedLe : calleeNeed ≤ maxCalleeStack)
    (hCompat : FsCompat rb0 ab fs)
    (hSpOff : st.spOffset = -(hints.frameSize : Int))
    (hNoX30 : (calleeCc.argLocs.any fun l => arm64LocEq l Arm64Loc.x16 || arm64LocEq l Arm64Loc.x30) = false)
    (hArgsChk : checkLocsVars st.locMap calleeCc.argLocs argVars = true)
    (hRetDisj : @retAddrDisjoint Arm64Loc arm64LocDecEq (some Arm64Loc.x30) cc
      st.retState [Arm64Loc.x30] = true)
    (hSavedOk : arm64SavedOkAcrossFnSpecCallD64For .goInternal st.savedMap = true)
    (hSt'Eq : { st with locMap := arm64AtomCallNextLocMapFor .goInternal st.locMap calleeCc } = st')
    (hMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s)
    (hSpEq : s.sp = (fs.withSpOffset st.spOffset).currentSp)
    (hTlsEq : s.tpidrEl0 = tp)
    (hEval : evalPureInstr? pc insn (MachineRegs.ofState s) =
      some (dest, (MachineRegs.ofState s).writeReg64 Reg.lr (pc + 4#64)))
    (hZero : AtomSep.Effects.isZeroMemNoSvc insn = true)
    (hDit : ∀ st0 : _root_.Arm64.State, (execInstPure insn st0).dit = st0.dit)
    (hGoCall : GoAbiCallOk onExit dest ctx
      (V4CallSpec.toAbiSpecAtSp calleeCc calleeNeed (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec))
    (hCont : ∀ (fs' : FrameState Arm64Loc) (s' : _root_.Arm64.State)
        (env' : List Val) (tr' : List (AsmCore.Effect RegWidth)),
      FsCompat rb0 ab fs' →
      (∀ slots, d64SpillsRes fs' slots = d64SpillsRes fs slots) →
      (∃ pref : List Val, env' = pref ++ env ∧ pref.length = calleeCc.retLocs.length) →
      (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fs'.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
        k env') ⊢
      WpAtEff (fun out _ => onExit out) (pc + 4#64) cont)
    (hcpu : AtomSep.instrSupportedBy .baseline insn = true := by rfl) :
    (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
      effErased ∗ arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗
      ctx ∗
      arm64StateOwnOpt useTpidr s ∗
      PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
      retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
      StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
      spec.pre (envGetList env argVars) ∗
      (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ k (retVals.reverse ++ env))) ⊢
    WpAtEff (fun out _ => onExit out) pc cont := by
  let rb1 : MachineRegs := (MachineRegs.ofState s).writeReg64 Reg.lr (pc + 4#64)
  let s1 : _root_.Arm64.State := arm64ApplyRegs rb1 s
  have hStepBl := arm64_step_pure_erased_wp_opt useTpidr (onExit := fun out _ => onExit out)
    (pc := pc) (nextPc := dest) (insn := insn) (s := s) (rb' := rb1) (tr := tr)
    hEval hZero hDit (hcpu := hcpu)
  simp only [arm64L0MachineOpt_ditCtx_erased, arm64L0MachineOpt_leakRes_erased] at hStepBl
  have hSp1 : rb1.sp = rb0.sp - BitVec.ofNat 64 hints.frameSize := by
    have h1 : rb1.sp = s.sp := rfl
    rw [h1, hSpEq]
    simp only [FrameState.withSpOffset, FrameState.currentSp, hSpOff, hCompat.1]
    rw [BitVec.sub_eq_add_neg]; simp [intToBv64, BitVec.ofInt_neg]
  have hSp1Sub8 : rb1.sp - 8#64 = hints.stackRemBase rb0.sp := by
    simp only [Arm64AtomHints.stackRemBase, Arm64AtomHints.stackEntryBase, hGoRed, ↓reduceIte, hSp1]
    bv_omega
  have hSp1Al : rb1.sp.toNat % 16 = 0 := by
    rw [hSp1]
    have hNeg : rb0.sp - BitVec.ofNat 64 hints.frameSize =
        rb0.sp + intToBv64 (-(hints.frameSize : Int)) := by
      rw [BitVec.sub_eq_add_neg]; simp [intToBv64, BitVec.ofInt_neg]
    rw [hNeg]
    have hAl := sp_aligned_of_offset hSp0Al (by omega : (-(hints.frameSize : Int)) % 16 = 0)
    rw [beq_iff_eq] at hAl
    have hToNat := congrArg BitVec.toNat hAl
    rw [BitVec.toNat_and] at hToNat
    have hMask : (0xf#64 : BitVec 64).toNat = 15 := rfl
    rw [hMask, Nat.and_two_pow_sub_one_eq_mod _ 4] at hToNat
    simpa using hToNat
  have h8LeSp1 : 8 ≤ rb1.sp.toNat := by
    rw [hSp1]
    have hFrameLt : hints.frameSize < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega) rb0.sp.isLt
    have hSub : (rb0.sp - BitVec.ofNat 64 hints.frameSize).toNat = rb0.sp.toNat - hints.frameSize := by
      rw [BitVec.toNat_sub_of_le]
      · simp [Nat.mod_eq_of_lt hFrameLt]
      · rw [BitVec.le_def]; simp [Nat.mod_eq_of_lt hFrameLt]; omega
    omega
  have hX30_1 : rb1.x30 = pc + 4#64 := rfl
  have hS1Other : ∀ l : Arm64Loc, l ≠ .x30 → Arm64Loc.readLoc s1 l = Arm64Loc.readLoc s l := by
    intro l hne
    have hR : Arm64Loc.readLoc s1 l = Arm64Loc.readMachineRegs rb1 l := by
      rw [arm64ApplyRegs_readLoc]
    rw [hR]
    have hRbEq : rb1 = MachineRegs.ofState (Arm64Loc.writeLoc s .x30 (.int .w64 (pc + 4#64))) := by
      have h1 := MachineRegs.ofState_writeReg64 s (.gpr 30#5) (pc + 4#64)
      simpa [rb1, Reg.lr, Arm64Loc.writeLoc, Arm64Loc.x30, _root_.Arm64.CpuState.writeReg64,
        Val.as64] using h1.symm
    rw [hRbEq, Arm64Loc.readMachineRegs_ofState]
    exact Arm64Loc.readLoc_writeLoc_other s hne.symm _
  have hArgsEq : readCallConvArgs calleeCc rb1 = envGetList env argVars := by
    rw [readCallConvArgs]
    have hReadEq : calleeCc.argLocs.map (Arm64Loc.readMachineRegs rb1) =
        calleeCc.argLocs.map (Arm64Loc.readLoc s) := by
      apply List.map_congr_left; intro l hl
      have hne : l ≠ .x30 := by
        intro h30; subst h30
        rw [List.any_eq_false] at hNoX30
        have := hNoX30 .x30 hl; simp [arm64LocEq] at this
      have hS1 := hS1Other l hne
      rw [arm64ApplyRegs_readLoc] at hS1
      exact hS1
    rw [hReadEq]
    have hCL : ∀ {locs : List Arm64Loc} {vars : List VarId},
        checkLocsVars st.locMap locs vars = true →
        locs.map (Arm64Loc.readLoc s) = envGetList env vars := by
      intro locs
      induction locs with
      | nil =>
          intro vars h; cases vars with | nil => rfl | cons _ _ => simp [checkLocsVars] at h
      | cons l rest ih =>
          intro vars h; cases vars with
          | nil => simp [checkLocsVars] at h
          | cons v vs =>
              simp only [checkLocsVars, Bool.and_eq_true, beq_iff_eq] at h
              have hLu : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap l = some v := h.1
              simp only [List.map_cons, envGetList, hMatch l v hLu, ih h.2]
    exact hCL hArgsChk
  have hCallWp :
      (effErased ∗ ctx ∗ regsOwn rb1 ∗
        StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
        spec.pre (envGetList env argVars)) ⊢
      WpAtEff (fun out _ => onExit out) dest (fun pc' =>
        ⌜pc' = pc + 4#64⌝ ∗
        ∃ₛ rb2, ⌜CalleeSavedPreservedFor .goInternal rb1 rb2⌝ ∗
          regsOwn rb2 ∗
          StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
          spec.post (envGetList env argVars) (readCallConvRets calleeCc rb2)) := by
    have hReach := hGoCall rb1 (cap - hints.frameSize) hSp1Al h8LeSp1
      (by dsimp [V4CallSpec.toAbiSpecAtSp]; omega)
    have hEffReach := reaches_iff_reachesEff_erased.mp hReach
    have hWp := wpAtEff_of_reachesEff hEffReach
    simp only [V4CallSpec.toAbiSpecAtSp, hSp1Sub8, hX30_1, hArgsEq] at hWp
    refine Entails.trans ?_ hWp
    refine Entails.trans (Q := effErased ∗ (ctx ∗ regsOwn rb1 ∗
        StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
        spec.pre (envGetList env argVars))) (by sep_perm) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (pure_sepConj_intro_left hSp1 Entails.rfl))))
  let FrameAfterBl :=
    l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
    effErased ∗ ctx ∗
    StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
    PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
    retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
    spec.pre (envGetList env argVars) ∗
    (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗
      k (retVals.reverse ++ env))
  have hStepBlFramed :
      ((arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗ arm64StateOwnOpt useTpidr s) ∗
        FrameAfterBl) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt (fun out _ => onExit out) pc dest
        (arm64StateOwnOpt useTpidr s1 ∗ FrameAfterBl) := by
    have hStep0 : (arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗ arm64StateOwnOpt useTpidr s) ⊢
        (arm64L0MachineOpt useTpidr).wpAtEffAt (fun out _ => onExit out) pc dest
          (arm64StateOwnOpt useTpidr s1) := by
      refine Entails.trans (by sep_perm) (Entails.trans hStepBl ?_)
      exact wpAtEff_mono fun _ => sepConj_mono_right _ (sepConj_elim_left _ _)
    exact L0Machine.wpAtEffAt_frame (arm64L0MachineOpt useTpidr) FrameAfterBl hStep0
  refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt useTpidr) (pc1 := dest)
    (mid := arm64StateOwnOpt useTpidr s1 ∗ FrameAfterBl) ?_ ?_
  · refine Entails.trans ?_ hStepBlFramed
    dsimp only [FrameAfterBl]; sep_perm
  · let FrameCall :=
      l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
      arm64TpidrOwnOpt useTpidr s1.tpidrEl0 ∗
      PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
      retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
      (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗
        k (retVals.reverse ++ env))
    have hState1 : arm64StateOwnOpt useTpidr s1 = (regsOwn rb1 ∗ arm64TpidrOwnOpt useTpidr s1.tpidrEl0) := by
      simp [arm64StateOwnOpt, s1, arm64ApplyRegs_ofState]
    have hCallFramed : (arm64StateOwnOpt useTpidr s1 ∗ FrameAfterBl) ⊢
        WpAtEff (fun out _ => onExit out) dest (fun pc' =>
          (⌜pc' = pc + 4#64⌝ ∗
           ∃ₛ rb2, ⌜CalleeSavedPreservedFor .goInternal rb1 rb2⌝ ∗
             regsOwn rb2 ∗
             StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
             spec.post (envGetList env argVars) (readCallConvRets calleeCc rb2)) ∗
          FrameCall) := by
      rw [hState1]
      refine Entails.trans
        (Q := (effErased ∗ ctx ∗ regsOwn rb1 ∗
            StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
            spec.pre (envGetList env argVars)) ∗ FrameCall)
        (by dsimp only [FrameAfterBl, FrameCall]; sep_perm) ?_
      exact Entails.trans (sepConj_mono_left _ hCallWp) (wpAtEff_frame FrameCall)
    refine Entails.trans (Entails.trans hCallFramed
      (Entails.of_eq (sepConj_emp _).symm)) ?_
    refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_))
      wpAtEff_bind
    refine Entails.trans (sepConj_elim_right _ _) ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hPc' => ?_
    subst hPc'
    rw [sepExists_sepConj_left]
    apply sepExists_elim; intro rb2
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hCsFor => ?_
    let s2 : _root_.Arm64.State := arm64ApplyRegs rb2 s1
    have hRb2Eq : MachineRegs.ofState s2 = rb2 := arm64ApplyRegs_ofState rb2 s1
    have hRb1Eq : MachineRegs.ofState s1 = rb1 := arm64ApplyRegs_ofState rb1 s
    have hS2Sp : s2.sp = s.sp := by
      have h1 : s2.sp = rb2.sp := by
        have := congrArg MachineRegs.sp hRb2Eq; simpa [MachineRegs.ofState] using this
      have h2 : rb1.sp = s.sp := rfl
      rw [h1, hCsFor.sp_eq, h2]
    have hS2Tls : s2.tpidrEl0 = tp := by
      rw [arm64ApplyRegs_tpidr, arm64ApplyRegs_tpidr, hTlsEq]
    have hState2 : (regsOwn rb2 ∗ arm64TpidrOwnOpt useTpidr s1.tpidrEl0) = arm64StateOwnOpt useTpidr s2 := by
      simp [arm64StateOwnOpt, hRb2Eq, s2, arm64ApplyRegs_tpidr]
    have hPresS1 : PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s =
        PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s1 :=
      preservedMap_interp_eq_of_other_x30 (arm64SavedOk_no_x30_inReg_for hSavedOk) hS1Other
    let retVals := readCallConvRets calleeCc rb2
    have hRetsS2 : calleeCc.retLocs.map (Arm64Loc.readLoc s2) = retVals := by
      dsimp only [retVals, readCallConvRets]
      apply List.map_congr_left; intro l _
      rw [← Arm64Loc.readMachineRegs_ofState s2, hRb2Eq]
    have hEnvLen : ∃ pref : List Val,
        retVals.reverse ++ env = pref ++ env ∧ pref.length = calleeCc.retLocs.length :=
      ⟨retVals.reverse, rfl, by simp [retVals, readCallConvRets]⟩
    have hWandK : ((∀ₛ rv : List Val, spec.post (envGetList env argVars) rv -∗ k (rv.reverse ++ env)) ∗
        spec.post (envGetList env argVars) retVals) ⊢ k (retVals.reverse ++ env) :=
      Entails.trans (sepConj_mono_left _ (sepForall_elim _ retVals)) (sepImp_mp _ _)
    have hS2Gpr : ∀ l ∈ arm64GprCalleeSavedFor .goInternal, Arm64Loc.readLoc s2 l = Arm64Loc.readLoc s1 l := by
      intro l hl
      rw [← Arm64Loc.readMachineRegs_ofState s2, ← Arm64Loc.readMachineRegs_ofState s1,
        hRb2Eq, hRb1Eq]
      exact gpr_eq_of_goInternal hCsFor hl
    have hPresSync :
        PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ⊢
        PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s2 := by
      rw [hPresS1]
      exact preservedMap_goInternal_sync hSavedOk hS2Gpr
    have hRetEq : retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s =
        retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s2 := by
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
      rw [locMap_lookup_filter_key'] at hl
      cases hsurv : arm64AtomCallSurvivingLocFor .goInternal l with
      | false => rw [hsurv] at hl; cases hl
      | true =>
          rw [hsurv] at hl
          have hOrig := hMatch l v hl
          simp only [arm64AtomCallSurvivingLocFor, Bool.or_eq_true, List.any_eq_true] at hsurv
          rcases hsurv with hsp | ⟨pl', hplMem, hplEq⟩
          · have hlSp : l = .sp := arm64LocIdx_inj (eq_of_beq hsp)
            subst hlSp; simp [Arm64Loc.readLoc, hS2Sp] at hOrig ⊢; exact hOrig
          · have hEq : pl' = l := arm64LocIdx_inj (eq_of_beq hplEq)
            subst hEq
            have hne30 : pl' ≠ .x30 := by
              intro h30; subst h30; simp [arm64GprCalleeSavedFor] at hplMem
            rw [hS2Gpr pl' hplMem, hS1Other pl' hne30, hOrig]
    have hNextMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
        (arm64AtomCallNextLocMapFor .goInternal st.locMap calleeCc) (retVals.reverse ++ env) s2 := by
      dsimp only [arm64AtomCallNextLocMapFor, LocMap.pushLocs]
      rw [← hRetsS2]
      exact envMatches_pushLocsAux_live' hKeptMatch
    have hStepRel2 :
        (arm64StateOwnOpt useTpidr s2 ∗
         PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s2 ∗
         retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s2) ⊢
        L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState (retVals.reverse ++ env) tr s2 := by
      rw [← hSt'Eq]
      simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
        arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure]
      refine pure_sepConj_intro_left ⟨hNextMatch, ?_, hS2Tls⟩ ?_
      · rw [hS2Sp, hSpEq]; rfl
      · sep_perm
    refine Entails.trans ?_
      (hCont fs s2 (retVals.reverse ++ env) tr hCompat (fun _ => rfl) hEnvLen)
    refine Entails.trans
      (Q := l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
        ((regsOwn rb2 ∗ arm64TpidrOwnOpt useTpidr s1.tpidrEl0) ∗
         PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
         retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s) ∗
        StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
        ((∀ₛ rv : List Val, spec.post (envGetList env argVars) rv -∗ k (rv.reverse ++ env)) ∗
         spec.post (envGetList env argVars) retVals))
      (by dsimp only [FrameCall, retVals]; sep_perm) ?_
    rw [hState2, hRetEq]
    refine sepConj_mono_right _ (sepConj_mono ?_ (sepConj_mono_right _ hWandK))
    exact Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hPresSync)) hStepRel2

public section

theorem checkArm64AtomCall26D64_step
    {useTpidr : Bool}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {off : Nat} {st st' : Arm64StepState}
    {sym : SymId} {ccId : CallConvId} {argVars : List VarId}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {callUnwind : BitVec 64 → SepProp}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {rb0 : MachineRegs} {cap maxCalleeStack : Nat}
    {calleeStack : Arm64AtomCalleeDesc → Nat}
    {ab : AllocaId → BitVec 64} {fs : FrameState Arm64Loc}
    {env : List Val} {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {frameRes : SepProp}
    {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0)
    (hFrameMod : hints.frameSize % 16 = 0)
    (hSp0Al : rb0.sp.toNat % 16 = 0)
    (hRedSp : hints.frameSize + hints.redZoneBytes ≤ rb0.sp.toNat)
    (hCap : hints.frameSize + maxCalleeStack ≤ cap)
    (hStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.maxCalleeStack → calleeStack d ≤ maxCalleeStack)
    (hCompat : FsCompat rb0 ab fs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hLive : isLiveAtomOffset hints off)
    (hChk : checkArm64AtomCall26D64 atom ccTable cc hints off st (.call sym ccId argVars) = some st')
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
        (V4CallSpec.toCallSpecAtSp sig (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec)))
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
        (V4CallSpec.toAbiSpecAtSp calleeCc (calleeStack desc) (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec))
    (hCont : ∀ (fs' : FrameState Arm64Loc) (s' : _root_.Arm64.State)
        (env' : List Val) (tr' : List (AsmCore.Effect RegWidth)),
      FsCompat rb0 ab fs' →
      (∀ slots, d64SpillsRes fs' slots = d64SpillsRes fs slots) →
      @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s →
      (∀ calleeCc : CallConv Arm64Loc, ccTable.lookup ccId = some calleeCc →
        ∃ pref : List Val, env' = pref ++ env ∧ pref.length = calleeCc.retLocs.length) →
      (∀ (r : RelocSite) (desc : Arm64AtomCalleeDesc),
        relocSiteAt atom.relocs off = some r →
        hints.callees.find? (fun c =>
          (c.sym == sym) && (c.ccId == ccId) && (c.target == r.target) && (c.addend == r.addend)) = some desc →
        desc.flavor ≠ .goInternal →
        ∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 →
          (s'.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 =
            (s.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64) →
      (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fs'.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
        frameRes ∗
        k env') ⊢
      WpAtEff (fun out _ => onExit out) ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64) cont)
    (hUnwind : hints.goFpRedZone = false → ∀ pc' : BitVec 64,
      (StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
        callUnwind pc' ∗
        PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
        retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
        arm64TpidrOwnOpt useTpidr tp ∗
        frameRes) ⊢
      cont pc') :
    (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
      frameRes ∗
      wpOp arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
        (.call sym ccId argVars) env k) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) cont := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  simp only [checkArm64AtomCall26D64] at hChk
  cases hRel : relocSiteAt atom.relocs off with
  | none => simp only [hRel] at hChk; simp at hChk
  | some r =>
    simp only [hRel] at hChk
    cases hFind : hints.callees.find? (fun c =>
        (c.sym == sym) && (c.ccId == ccId) && (c.target == r.target) && (c.addend == r.addend)) with
    | none => simp only [hFind] at hChk; simp at hChk
    | some desc =>
      simp only [hFind] at hChk
      cases hCc : ccTable.lookup ccId with
      | none => simp only [hCc] at hChk; simp at hChk
      | some calleeCc =>
        simp only [hCc] at hChk
        have hSplitChk :
            ((r.kind == .call26) && decide (r.offset = off) &&
              ((word32OfBytesLE atom.bytes off &&& 0xfc000000#32) == 0x94000000#32) &&
              !calleeCc.callerReturnSlot && decide (calleeCc.stackAlign = 16) &&
              decide (st.spOffset = -(hints.frameSize : Int)) &&
              decide (desc.stackNeed ≤ hints.maxCalleeStack) &&
              (if hints.goFpRedZone then
                (desc.flavor == .goInternal) &&
                !(calleeCc.argLocs.any fun l => arm64LocEq l Arm64Loc.x16 || arm64LocEq l Arm64Loc.x30)
              else
                (callConvToCallSig? calleeCc desc.stackNeed desc.flavor).isSome &&
                !(calleeCc.argLocs.any fun l => arm64LocEq l Arm64Loc.x30)) &&
              (desc.flavor != .goInternal || desc.preserveDRegs.isEmpty) &&
              checkLocsVars st.locMap calleeCc.argLocs argVars &&
              @retAddrDisjoint Arm64Loc arm64LocDecEq (some Arm64Loc.x30) cc
                st.retState [Arm64Loc.x30] &&
              arm64SavedOkAcrossFnSpecCallD64For desc.flavor st.savedMap) = true ∧
            { st with locMap := arm64AtomCallNextLocMapFor desc.flavor st.locMap calleeCc } = st' := by
          cases hGo0 : hints.goFpRedZone with
          | true =>
              simp only [hGo0, ↓reduceIte] at hChk ⊢
              split at hChk
              · injection hChk with hEq; exact ⟨‹_›, hEq⟩
              · cases hChk
          | false =>
              simp only [hGo0, Bool.false_eq_true, ↓reduceIte] at hChk ⊢
              split at hChk
              · injection hChk with hEq; exact ⟨‹_›, hEq⟩
              · cases hChk
        rcases hSplitChk with ⟨hCond, hSt'Eq⟩
        · have hDescMem : desc ∈ hints.callees := List.mem_of_find?_eq_some hFind
          have hFindPred := List.find?_some hFind
          simp only [Bool.and_eq_true, beq_iff_eq] at hFindPred
          rcases hFindPred with ⟨⟨⟨hSymEq, hCcIdEq⟩, hTgtEq⟩, hAddEq⟩
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hCond
          rcases hCond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hKind, hOffEq⟩, hw0⟩, _hNoSlot⟩, _hAlign16⟩, hSpOff⟩,
            hNeedLe0⟩, hCallSpecOk⟩, _hPresD⟩, hArgsChk⟩, hRetDisj⟩, hSavedOk⟩
          have hNeedLe : calleeStack desc ≤ maxCalleeStack := hStackLe desc hDescMem hNeedLe0
          have hStand : isStandaloneRelocOffset atom off = true :=
            isStandaloneRelocOffset_of_kind hRel
              (by rw [hKind]; decide) (by rw [hKind]; decide)
              (by rw [hKind]; decide) (by rw [hKind]; decide)
              (by rw [hKind]; decide) (by rw [hKind]; decide)
          have hRelMem : r ∈ atom.relocs := (relocSiteAt_some hRel).1
          simp only [wpOp, v4_hasCall, v4_sepExistsT, v4_sepConj, v4_pure, v4_sepForallT, v4_sepImp]
          simp only [sepExists_sepConj_right]; apply sepExists_elim; intro spec
          refine Entails.trans (Q := ⌜envCtx.calls sym ccId spec⌝ ∗ _) (by sep_perm)
            (pure_sepConj_elim_left fun hEnvCall => ?_)
          cases hGoRed : hints.goFpRedZone with
          | false =>
              simp only [hGoRed, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                Option.isSome_iff_exists, Bool.not_eq_true'] at hCallSpecOk
              rcases hCallSpecOk with ⟨⟨sig0, hSig0⟩, hNoX30⟩
              let sig := { sig0 with stackNeed := calleeStack desc }
              have hSig : callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig :=
                callConvToCallSig?_withStack hSig0
              have hCalleeInfo := hCalls hGoRed desc calleeCc sig spec hDescMem hSymEq hCcIdEq
                (by rw [hCcIdEq]; exact hCc) hSig (by rw [hSymEq, hCcIdEq]; exact hEnvCall)
              rcases hCalleeInfo with ⟨hNotUndef, hFnSpecBase⟩
              have hFnSpecDest : ctx ⊢ UnwindFnSpecAt ⟨onExit, callUnwind⟩ (pl.callTargetAddend atom.id off r.target r.addend)
                  (V4CallSpec.toCallSpecAtSp sig (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec) := by
                have h1 : ctx ⊢ (AtomLiveVeneersLoaded atom hints pl ∗
                    UnwindFnSpecAt ⟨onExit, callUnwind⟩ (pl.resolveTarget r.target r.addend)
                      (V4CallSpec.toCallSpecAtSp sig (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec)) := by
                  rw [← hTgtEq, ← hAddEq]
                  exact Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hVen hFnSpecBase)
                have h2 := atomLiveVeneersLoaded_unwindCallTargetAddend (env := ⟨onExit, callUnwind⟩) (atom := atom)
                  (hints := hints) (pl := pl) (r := r)
                  (spec := V4CallSpec.toCallSpecAtSp sig (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec)
                  hRelMem (Or.inl hKind) (by rw [hOffEq]; exact hLive)
                rw [hOffEq] at h2
                exact Entails.trans h1 h2
              have hCtxExtract : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢
                  (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                   effErased ∗ arm64ModeCtx .erased ∗
                   CodeAtomLoaded atom pl ∗
                   UnwindFnSpecAt ⟨onExit, callUnwind⟩ (pl.callTargetAddend atom.id off r.target r.addend)
                     (V4CallSpec.toCallSpecAtSp sig (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec)) := by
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
                ipm have [hL, hC1] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ (Entails.trans hCtx' hCode))
                ipm have [hL, hF1] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ (Entails.trans hCtx' hFnSpecDest))
                ipm frame!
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
              have hDecBl : _root_.Arm64.decode wElf = some (.bl (dest - pc)) := by
                rw [hWElfEq]
                exact decode_branchWord_bl hw0 hRange
              have hDecodedBl : codeAt pc (leBytes32 wElf) ⊢ arm64DecodedAt pc (.bl (dest - pc)) := by
                unfold arm64DecodedAt
                refine Entails.trans ?_ (sepExists_intro _ wElf)
                exact pure_sepConj_intro_left ⟨hPcAl, hDecBl, fun h => by cases h⟩ Entails.rfl
              have hStackBaseEq : hints.stackRemBase rb0.sp = rb0.sp - BitVec.ofNat 64 hints.frameSize := by
                simp [Arm64AtomHints.stackRemBase, Arm64AtomHints.stackEntryBase, hGoRed]
              rw [hStackBaseEq]
              simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
                arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure]
              refine Entails.trans
                (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                    s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
                  ((codeAt pc (leBytes32 wElf) ∗
                    l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                    effErased ∗ arm64ModeCtx .erased ∗
                    UnwindFnSpecAt ⟨onExit, callUnwind⟩ dest (V4CallSpec.toCallSpecAtSp sig (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec) ∗
                    arm64StateOwnOpt useTpidr s ∗
                    PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                    retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                    StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                    frameRes ∗
                    spec.pre (envGetList env argVars) ∗
                    (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ k (retVals.reverse ++ env))) ∗
                   (CodeAtomLoaded atom pl ∗ emp ∗ ⌜envCtx.calls sym ccId spec⌝)))
                (by dsimp only [pc, dest]; sep_perm)
                (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ =>
                  Entails.trans (sepConj_elim_left _ _) ?_)
              have hEvalBl : evalPureInstr? pc (.bl (dest - pc)) (MachineRegs.ofState s) =
                  some (dest, (MachineRegs.ofState s).writeReg64 Reg.lr (pc + 4#64)) := by
                have hPcAdd : pc + (dest - pc) = dest := by bv_omega
                change some (pc + (dest - pc), _) = some (dest, _)
                rw [hPcAdd]
              refine Entails.trans ?_
                (arm64AtomFnSpecCall_core (useTpidr := useTpidr) (ctx := ctx) (cc := cc)
                  (calleeCc := calleeCc) (hints := hints) (pc := pc) (dest := dest)
                  (insn := .bl (dest - pc)) (st := st) (st' := st') (argVars := argVars)
                  (onExit := onExit) (callUnwind := callUnwind) (tp := tp) (rb0 := rb0) (cap := cap)
                  (maxCalleeStack := maxCalleeStack) (calleeNeed := calleeStack desc)
                  (ab := ab) (fs := fs) (env := env) (tr := tr) (s := s)
                  (sig := sig) (spec := spec) (flavor := desc.flavor) (frameRes := frameRes) (k := k) (cont := cont)
                  hFrameMod hSp0Al hCap hNeedLe hCompat hSpOff hSig hNoX30 hArgsChk hRetDisj
                  hSavedOk hSt'Eq hMatch hSpEq hTlsEq hEvalBl rfl
                  (fun st0 => AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl st0)
                  (fun fs' s' env' tr' hCompat' hD64Eq hEnvLen hD815 => by
                    rw [← hStackBaseEq]
                    exact hCont fs' s' env' tr' hCompat' hD64Eq hMatch
                      (fun calleeCc' hCc' => by rw [hCc] at hCc'; cases hCc'; exact hEnvLen)
                      (fun r' desc' hRel' hFind' hNeGo => by
                        rw [hRel] at hRel'; cases hRel'
                        rw [hFind] at hFind'; cases hFind'
                        exact hD815 hNeGo))
                  (hUnwind hGoRed))
              refine Entails.trans (sepConj_mono_left _ hDecodedBl) (by sep_perm)
          | true =>
              simp only [hGoRed, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hCallSpecOk
              rcases hCallSpecOk with ⟨hFlavGo0, hNoX16X30⟩
              have hFlavGo : desc.flavor = .goInternal := by
                cases hFl : desc.flavor with
                | goInternal => rfl
                | sysv | fixedX18 => rw [hFl] at hFlavGo0; cases hFlavGo0
              have hNoX16 : (calleeCc.argLocs.any fun l => arm64LocEq l Arm64Loc.x16) = false := by
                rw [List.any_eq_false] at hNoX16X30 ⊢
                intro l hl hEq
                exact hNoX16X30 l hl (by simp [hEq])
              have hCalleeInfo := hGoCalls hGoRed desc calleeCc spec hDescMem hSymEq hCcIdEq
                (by rw [hCcIdEq]; exact hCc) hFlavGo (by rw [hSymEq, hCcIdEq]; exact hEnvCall)
              rcases hCalleeInfo with ⟨hNotUndef, hGoBase⟩
              have hGoDest : GoAbiCallOk onExit (pl.callTargetAddend atom.id off r.target r.addend) ctx
                  (V4CallSpec.toAbiSpecAtSp calleeCc (calleeStack desc) (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec) := by
                have hVenGo := atomLiveVeneersLoaded_callTargetAddend_go (onExit := onExit)
                  (atom := atom) (hints := hints) (pl := pl) (r := r) (ctx := ctx)
                  hVen hRelMem (Or.inl hKind) (by rw [hOffEq]; exact hLive)
                  (V4CallSpec.toAbiSpecAtSp_frameX16 hNoX16)
                  (by rw [← hTgtEq, ← hAddEq]; exact hGoBase)
                rw [hOffEq] at hVenGo
                exact hVenGo
              have hCtxExtract : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢
                  (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                   effErased ∗ arm64ModeCtx .erased ∗ CodeAtomLoaded atom pl ∗ ctx) := by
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
                ipm have [hL, hC1] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ (Entails.trans hCtx' hCode))
                ipm have [hL, hX1] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ hCtx')
                ipm frame!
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
              have hDecBl : _root_.Arm64.decode wElf = some (.bl (dest - pc)) := by
                rw [hWElfEq]
                exact decode_branchWord_bl hw0 hRange
              have hDecodedBl : codeAt pc (leBytes32 wElf) ⊢ arm64DecodedAt pc (.bl (dest - pc)) := by
                unfold arm64DecodedAt
                refine Entails.trans ?_ (sepExists_intro _ wElf)
                exact pure_sepConj_intro_left ⟨hPcAl, hDecBl, fun h => by cases h⟩ Entails.rfl
              simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
                arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure]
              refine Entails.trans
                (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                    s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
                  ((codeAt pc (leBytes32 wElf) ∗
                    l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                    effErased ∗ arm64ModeCtx .erased ∗ ctx ∗
                    arm64StateOwnOpt useTpidr s ∗
                    PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                    retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                    StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
                    spec.pre (envGetList env argVars) ∗
                    (frameRes ∗
                     (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ k (retVals.reverse ++ env)))) ∗
                   (CodeAtomLoaded atom pl ∗ emp ∗ ⌜envCtx.calls sym ccId spec⌝)))
                (by dsimp only [pc, dest]; sep_perm)
                (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ =>
                  Entails.trans (sepConj_elim_left _ _) ?_)
              have hEvalBl : evalPureInstr? pc (.bl (dest - pc)) (MachineRegs.ofState s) =
                  some (dest, (MachineRegs.ofState s).writeReg64 Reg.lr (pc + 4#64)) := by
                have hPcAdd : pc + (dest - pc) = dest := by bv_omega
                change some (pc + (dest - pc), _) = some (dest, _)
                rw [hPcAdd]
              have hRedSp8 : hints.frameSize + 8 ≤ rb0.sp.toNat := by
                simpa [Arm64AtomHints.redZoneBytes, hGoRed] using hRedSp
              rw [hFlavGo] at hSavedOk hSt'Eq
              refine Entails.trans ?_
                (arm64AtomGoCall_core (useTpidr := useTpidr) (ctx := ctx) (cc := cc)
                  (calleeCc := calleeCc) (hints := hints) (pc := pc) (dest := dest)
                  (insn := .bl (dest - pc)) (st := st) (st' := st') (argVars := argVars)
                  (onExit := onExit) (tp := tp) (rb0 := rb0) (cap := cap)
                  (maxCalleeStack := maxCalleeStack) (calleeNeed := calleeStack desc)
                  (ab := ab) (fs := fs) (env := env) (tr := tr) (s := s)
                  (spec := spec) (k := fun env' => frameRes ∗ k env') (cont := cont)
                  hGoRed hFrameMod hSp0Al hRedSp8 hCap hNeedLe hCompat hSpOff hNoX16X30
                  hArgsChk hRetDisj hSavedOk hSt'Eq hMatch hSpEq hTlsEq hEvalBl rfl
                  (fun st0 => AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl st0)
                  hGoDest
                  (fun fs' s' env' tr' hCompat' hD64Eq hEnvLen =>
                    Entails.trans (by sep_perm)
                      (hCont fs' s' env' tr' hCompat' hD64Eq hMatch
                        (fun calleeCc' hCc' => by rw [hCc] at hCc'; cases hCc'; exact hEnvLen)
                        (fun r' desc' hRel' hFind' hNeGo => by
                          rw [hRel] at hRel'; cases hRel'
                          rw [hFind] at hFind'; cases hFind'
                          exact absurd hFlavGo hNeGo))))
              refine Entails.trans (sepConj_mono hDecodedBl
                (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                  (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                    (sepConj_mono_right _ (frame_forall_wand frameRes (spec.post (envGetList env argVars))
                      (fun rv => k (rv.reverse ++ env))))))))))))) (by sep_perm)

theorem checkArm64AtomSelfCall_step
    {useTpidr : Bool}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {off : Nat} {disp : BitVec 64} {st st' : Arm64StepState}
    {sym : SymId} {ccId : CallConvId} {argVars : List VarId}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {callUnwind : BitVec 64 → SepProp}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {rb0 : MachineRegs} {cap maxCalleeStack : Nat}
    {calleeStack : Arm64AtomCalleeDesc → Nat}
    {ab : AllocaId → BitVec 64} {fs : FrameState Arm64Loc}
    {env : List Val} {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {frameRes : SepProp}
    {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hFrameMod : hints.frameSize % 16 = 0)
    (hSp0Al : rb0.sp.toNat % 16 = 0)
    (hRedSp : hints.frameSize + hints.redZoneBytes ≤ rb0.sp.toNat)
    (hCap : hints.frameSize + maxCalleeStack ≤ cap)
    (hStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.maxCalleeStack → calleeStack d ≤ maxCalleeStack)
    (hCompat : FsCompat rb0 ab fs)
    (hCodeAt : ctx ⊢ arm64DecodedAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (.bl disp))
    (hChk : checkArm64AtomSelfCall atom ccTable cc hints off disp st (.call sym ccId argVars) = some st')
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
        (V4CallSpec.toCallSpecAtSp sig (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec)))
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
        (V4CallSpec.toAbiSpecAtSp calleeCc (calleeStack desc) (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec))
    (hCont : ∀ (fs' : FrameState Arm64Loc) (s' : _root_.Arm64.State)
        (env' : List Val) (tr' : List (AsmCore.Effect RegWidth)),
      FsCompat rb0 ab fs' →
      (∀ slots, d64SpillsRes fs' slots = d64SpillsRes fs slots) →
      (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fs'.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
        frameRes ∗
        k env') ⊢
      WpAtEff (fun out _ => onExit out) ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64) cont)
    (hUnwind : hints.goFpRedZone = false → ∀ pc' : BitVec 64,
      (StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
        callUnwind pc' ∗
        PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
        retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
        arm64TpidrOwnOpt useTpidr tp ∗
        frameRes) ⊢
      cont pc') :
    (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
      frameRes ∗
      wpOp arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
        (.call sym ccId argVars) env k) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) cont := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  let dest := pl.atomAddr atom.id
  simp only [checkArm64AtomSelfCall] at hChk
  split at hChk
  · cases hChk
  · rename_i hZeroNot
    have hZeroNat : (BitVec.ofNat 64 off + disp).toNat = 0 := by
      have hT : decide ((BitVec.ofNat 64 off + disp).toNat = 0) = true := by
        cases hD : decide ((BitVec.ofNat 64 off + disp).toNat = 0) with
        | true => rfl
        | false => simp_all
      exact of_decide_eq_true hT
    have hDispEq : disp = dest - pc := by
      have hSum0 : BitVec.ofNat 64 off + disp = 0#64 := BitVec.eq_of_toNat_eq hZeroNat
      dsimp only [dest, pc]; bv_omega
    cases hFind : hints.callees.find? (fun c =>
        (c.sym == sym) && (c.ccId == ccId) &&
        (c.target == .atom atom.id 0) && (c.addend == 0)) with
    | none => simp only [hFind] at hChk; simp at hChk
    | some desc =>
      simp only [hFind] at hChk
      cases hCc : ccTable.lookup ccId with
      | none => simp only [hCc] at hChk; simp at hChk
      | some calleeCc =>
        simp only [hCc] at hChk
        have hSplitChk :
            (!calleeCc.callerReturnSlot && decide (calleeCc.stackAlign = 16) &&
              decide (st.spOffset = -(hints.frameSize : Int)) &&
              decide (desc.stackNeed ≤ hints.maxCalleeStack) &&
              (if hints.goFpRedZone then
                (desc.flavor == .goInternal) &&
                !(calleeCc.argLocs.any fun l => arm64LocEq l Arm64Loc.x16 || arm64LocEq l Arm64Loc.x30)
              else
                (callConvToCallSig? calleeCc desc.stackNeed desc.flavor).isSome &&
                !(calleeCc.argLocs.any fun l => arm64LocEq l Arm64Loc.x30)) &&
              checkLocsVars st.locMap calleeCc.argLocs argVars &&
              @retAddrDisjoint Arm64Loc arm64LocDecEq (some Arm64Loc.x30) cc
                st.retState [Arm64Loc.x30] &&
              arm64SavedOkAcrossFnSpecCallD64For desc.flavor st.savedMap) = true ∧
            { st with locMap := arm64AtomCallNextLocMapFor desc.flavor st.locMap calleeCc } = st' := by
          cases hGo0 : hints.goFpRedZone with
          | true =>
              simp only [hGo0, ↓reduceIte] at hChk ⊢
              split at hChk
              · injection hChk with hEq; exact ⟨‹_›, hEq⟩
              · cases hChk
          | false =>
              simp only [hGo0, Bool.false_eq_true, ↓reduceIte] at hChk ⊢
              split at hChk
              · injection hChk with hEq; exact ⟨‹_›, hEq⟩
              · cases hChk
        rcases hSplitChk with ⟨hCond, hSt'Eq⟩
        · have hDescMem : desc ∈ hints.callees := List.mem_of_find?_eq_some hFind
          have hFindPred := List.find?_some hFind
          simp only [Bool.and_eq_true, beq_iff_eq] at hFindPred
          rcases hFindPred with ⟨⟨⟨hSymEq, hCcIdEq⟩, hTgtEq⟩, hAddEq⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hCond
          rcases hCond with ⟨⟨⟨⟨⟨⟨⟨_hNoSlot, _hAlign16⟩, hSpOff⟩,
            hNeedLe0⟩, hCallSpecOk⟩, hArgsChk⟩, hRetDisj⟩, hSavedOk⟩
          have hNeedLe : calleeStack desc ≤ maxCalleeStack := hStackLe desc hDescMem hNeedLe0
          have hDestEq : pl.resolveTarget desc.target desc.addend = dest := by
            rw [hTgtEq, hAddEq]
            simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, dest]
          have hCodeBl : ctx ⊢ arm64DecodedAt pc (.bl (dest - pc)) := by
            rw [← hDispEq]; exact hCodeAt
          have hEvalBl : evalPureInstr? pc (.bl (dest - pc)) (MachineRegs.ofState s) =
              some (dest, (MachineRegs.ofState s).writeReg64 Reg.lr (pc + 4#64)) := by
            have hPcAdd : pc + (dest - pc) = dest := by bv_omega
            change some (pc + (dest - pc), _) = some (dest, _)
            rw [hPcAdd]
          simp only [wpOp, v4_hasCall, v4_sepExistsT, v4_sepConj, v4_pure, v4_sepForallT, v4_sepImp]
          simp only [sepExists_sepConj_right]; apply sepExists_elim; intro spec
          refine Entails.trans (Q := ⌜envCtx.calls sym ccId spec⌝ ∗ _) (by sep_perm)
            (pure_sepConj_elim_left fun hEnvCall => ?_)
          cases hGoRed : hints.goFpRedZone with
          | false =>
              simp only [hGoRed, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                Option.isSome_iff_exists, Bool.not_eq_true'] at hCallSpecOk
              rcases hCallSpecOk with ⟨⟨sig0, hSig0⟩, hNoX30⟩
              let sig := { sig0 with stackNeed := calleeStack desc }
              have hSig : callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig :=
                callConvToCallSig?_withStack hSig0
              have hCalleeInfo := hCalls hGoRed desc calleeCc sig spec hDescMem hSymEq hCcIdEq
                (by rw [hCcIdEq]; exact hCc) hSig (by rw [hSymEq, hCcIdEq]; exact hEnvCall)
              have hFnSpecDest : ctx ⊢ UnwindFnSpecAt ⟨onExit, callUnwind⟩ dest
                  (V4CallSpec.toCallSpecAtSp sig (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec) := by
                rw [← hDestEq]; exact hCalleeInfo.2
              have hCtxExtract : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢
                  (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                   effErased ∗ arm64ModeCtx .erased ∗
                   arm64DecodedAt pc (.bl (dest - pc)) ∗
                   UnwindFnSpecAt ⟨onExit, callUnwind⟩ dest (V4CallSpec.toCallSpecAtSp sig (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec)) := by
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
                ipm have [hL, hC1] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ (Entails.trans hCtx' hCodeBl))
                ipm have [hL, hF1] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ (Entails.trans hCtx' hFnSpecDest))
                ipm frame!
              have hStackBaseEq : hints.stackRemBase rb0.sp = rb0.sp - BitVec.ofNat 64 hints.frameSize := by
                simp [Arm64AtomHints.stackRemBase, Arm64AtomHints.stackEntryBase, hGoRed]
              rw [hStackBaseEq]
              refine Entails.trans (sepConj_mono_left _ hCtxExtract) ?_
              simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
                arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure]
              refine Entails.trans
                (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                    s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
                  ((l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                    effErased ∗ arm64ModeCtx .erased ∗
                    arm64DecodedAt pc (.bl (dest - pc)) ∗
                    UnwindFnSpecAt ⟨onExit, callUnwind⟩ dest (V4CallSpec.toCallSpecAtSp sig (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec) ∗
                    arm64StateOwnOpt useTpidr s ∗
                    PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                    retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                    StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                    frameRes ∗
                    spec.pre (envGetList env argVars) ∗
                    (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ k (retVals.reverse ++ env))) ∗
                   emp))
                (by dsimp only [pc, dest]; sep_perm)
                (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ =>
                  Entails.trans (sepConj_elim_left _ _) ?_)
              exact arm64AtomFnSpecCall_core (useTpidr := useTpidr) (ctx := ctx) (cc := cc)
                (calleeCc := calleeCc) (hints := hints) (pc := pc) (dest := dest)
                (insn := .bl (dest - pc)) (st := st) (st' := st') (argVars := argVars)
                (onExit := onExit) (callUnwind := callUnwind) (tp := tp) (rb0 := rb0) (cap := cap)
                (maxCalleeStack := maxCalleeStack) (calleeNeed := calleeStack desc)
                (ab := ab) (fs := fs) (env := env) (tr := tr) (s := s)
                (sig := sig) (spec := spec) (flavor := desc.flavor) (frameRes := frameRes) (k := k) (cont := cont)
                hFrameMod hSp0Al hCap hNeedLe hCompat hSpOff hSig hNoX30 hArgsChk hRetDisj
                hSavedOk hSt'Eq hMatch hSpEq hTlsEq hEvalBl rfl
                (fun st0 => AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl st0)
                (fun fs' s' env' tr' hCompat' hD64Eq _ _ => by
                  rw [← hStackBaseEq]
                  exact hCont fs' s' env' tr' hCompat' hD64Eq)
                (hUnwind hGoRed)
          | true =>
              simp only [hGoRed, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hCallSpecOk
              rcases hCallSpecOk with ⟨hFlavGo0, hNoX16X30⟩
              have hFlavGo : desc.flavor = .goInternal := by
                cases hFl : desc.flavor with
                | goInternal => rfl
                | sysv | fixedX18 => rw [hFl] at hFlavGo0; cases hFlavGo0
              have hCalleeInfo := hGoCalls hGoRed desc calleeCc spec hDescMem hSymEq hCcIdEq
                (by rw [hCcIdEq]; exact hCc) hFlavGo (by rw [hSymEq, hCcIdEq]; exact hEnvCall)
              have hGoDest : GoAbiCallOk onExit dest ctx
                  (V4CallSpec.toAbiSpecAtSp calleeCc (calleeStack desc) (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec) := by
                rw [← hDestEq]; exact hCalleeInfo.2
              have hCtxExtract : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢
                  (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                   effErased ∗ arm64ModeCtx .erased ∗ arm64DecodedAt pc (.bl (dest - pc)) ∗ ctx) := by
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
                ipm have [hL, hC1] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ (Entails.trans hCtx' hCodeBl))
                ipm have [hL, hX1] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ hCtx')
                ipm frame!
              refine Entails.trans (sepConj_mono_left _ hCtxExtract) ?_
              simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
                arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure]
              refine Entails.trans
                (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                    s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
                  ((l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                    effErased ∗ arm64ModeCtx .erased ∗
                    arm64DecodedAt pc (.bl (dest - pc)) ∗ ctx ∗
                    arm64StateOwnOpt useTpidr s ∗
                    PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                    retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                    StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
                    spec.pre (envGetList env argVars) ∗
                    (frameRes ∗
                     (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ k (retVals.reverse ++ env)))) ∗
                   emp))
                (by dsimp only [pc, dest]; sep_perm)
                (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ =>
                  Entails.trans (sepConj_elim_left _ _) ?_)
              have hRedSp8 : hints.frameSize + 8 ≤ rb0.sp.toNat := by
                simpa [Arm64AtomHints.redZoneBytes, hGoRed] using hRedSp
              rw [hFlavGo] at hSavedOk hSt'Eq
              refine Entails.trans ?_
                (arm64AtomGoCall_core (useTpidr := useTpidr) (ctx := ctx) (cc := cc)
                  (calleeCc := calleeCc) (hints := hints) (pc := pc) (dest := dest)
                  (insn := .bl (dest - pc)) (st := st) (st' := st') (argVars := argVars)
                  (onExit := onExit) (tp := tp) (rb0 := rb0) (cap := cap)
                  (maxCalleeStack := maxCalleeStack) (calleeNeed := calleeStack desc)
                  (ab := ab) (fs := fs) (env := env) (tr := tr) (s := s)
                  (spec := spec) (k := fun env' => frameRes ∗ k env') (cont := cont)
                  hGoRed hFrameMod hSp0Al hRedSp8 hCap hNeedLe hCompat hSpOff hNoX16X30
                  hArgsChk hRetDisj hSavedOk hSt'Eq hMatch hSpEq hTlsEq hEvalBl rfl
                  (fun st0 => AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl st0)
                  hGoDest
                  (fun fs' s' env' tr' hCompat' hD64Eq _ =>
                    Entails.trans (by sep_perm) (hCont fs' s' env' tr' hCompat' hD64Eq)))
              exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                  (sepConj_mono_right _ (sepConj_mono_right _ (frame_forall_wand frameRes
                    (spec.post (envGetList env argVars)) (fun rv => k (rv.reverse ++ env))))))))))))

end -- public section

private theorem envGet_append_right_local (pref env : List Val) (v : VarId) :
    envGet (pref ++ env) (v + pref.length) = envGet env v := by
  induction pref with
  | nil => simp [envGet]
  | cons _ rest ih =>
      simp only [List.cons_append, List.length_cons, Nat.add_succ]
      exact ih

public section

theorem checkPreserveLow64Ops_ops_suffix {preLocMap : LocMap Arm64Loc}
    {regs : List Nat} :
    ∀ {shift : Nat} {curLocMap locMap' : LocMap Arm64Loc} {remOps opsAfter : List Op},
      checkPreserveLow64Ops preLocMap shift curLocMap regs remOps = some (locMap', opsAfter) →
      ∀ o ∈ opsAfter, o ∈ remOps := by
  induction regs with
  | nil =>
      intro shift curLocMap locMap' remOps opsAfter hChk o ho
      simp only [checkPreserveLow64Ops, Option.some.injEq, Prod.mk.injEq] at hChk
      rcases hChk with ⟨_, rfl⟩
      exact ho
  | cons kReg ks ih =>
      intro shift curLocMap locMap' remOps opsAfter hChk o ho
      simp only [checkPreserveLow64Ops] at hChk
      split at hChk
      · cases hLu : arm64Lookup preLocMap (.v ⟨kReg, by omega⟩) with
        | none =>
            simp only [hLu] at hChk
            exact ih hChk o ho
        | some var0 =>
            simp only [hLu] at hChk
            split at hChk
            · split at hChk
              · exact List.mem_cons_of_mem _ (ih hChk o ho)
              · cases hChk
            · cases hChk
      · cases hChk

end -- public section

private theorem stepPreserveLow64Ops
    {svcNoTpidr : Bool}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {preLocMap : LocMap Arm64Loc} {env0 : List Val} {s0 s2 : _root_.Arm64.State}
    (hPreMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc preLocMap env0 s0)
    (hD815 : ∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 →
      (s2.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 =
        (s0.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64)
    {regs : List Nat} :
    ∀ {pref : List Val} {curLocMap locMap' : LocMap Arm64Loc} {remOps opsAfter : List Op}
      {k : List Val → SepProp},
      @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc curLocMap (pref ++ env0) s2 →
      checkPreserveLow64Ops preLocMap pref.length curLocMap regs remOps = some (locMap', opsAfter) →
      wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx cfg ab onExit remOps (pref ++ env0) k ⊢
      ∃ₛ env' : List Val,
        ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc locMap' env' s2⌝ ∗
        wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx cfg ab onExit opsAfter env' k := by
  induction regs with
  | nil =>
      intro pref curLocMap locMap' remOps opsAfter k hCurMatch hChk
      simp only [checkPreserveLow64Ops, Option.some.injEq, Prod.mk.injEq] at hChk
      rcases hChk with ⟨rfl, rfl⟩
      refine Entails.trans ?_ (sepExists_intro _ (pref ++ env0))
      exact pure_sepConj_intro_left hCurMatch Entails.rfl
  | cons kReg ks ih =>
      intro pref curLocMap locMap' remOps opsAfter k hCurMatch hChk
      simp only [checkPreserveLow64Ops] at hChk
      split at hChk
      · rename_i hk
        cases hLu : arm64Lookup preLocMap (.v ⟨kReg, by omega⟩) with
        | none =>
            simp only [hLu] at hChk
            exact ih hCurMatch hChk
        | some var0 =>
            simp only [hLu] at hChk
            split at hChk
            · rename_i srcVar opsRest
              split at hChk
              · rename_i hSrcBeq
                have hSrc : srcVar = var0 + pref.length := eq_of_beq hSrcBeq
                subst hSrc
                let n : Fin 32 := ⟨kReg, by omega⟩
                let vOut : BitVec 128 := s2.readVReg128 (BitVec.ofNat 5 n.val)
                let pref' : List Val := .v128 vOut :: pref
                have hVIn : envGet (pref ++ env0) (var0 + pref.length) =
                    .v128 (s0.readVReg128 (BitVec.ofNat 5 n.val)) := by
                  rw [envGet_append_right_local, ← hPreMatch (.v n) var0 hLu]
                  rfl
                have hRawRel : arm64RawRel cfg 0x118
                    [envGet (pref ++ env0) (var0 + pref.length)] [.v128 vOut] := by
                  rw [hVIn, arm64RawRel_preserveLow64]
                  exact ⟨s0.readVReg128 (BitVec.ofNat 5 n.val), vOut,
                    rfl, rfl, hD815 n hk.1 hk.2⟩
                have hTbl : (arm64V4ArchOpt svcNoTpidr).rawTable 0x118 =
                    some (.pureUndef, .ditSafe, [.v128]) := by
                  change arm64V4Arch.rawTable 0x118 = _
                  rw [arm64V4Arch_rawTable]; rfl
                have hStep1 :
                    wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx cfg ab onExit
                      (.isaRaw 0x118 [var0 + pref.length] :: opsRest) (pref ++ env0) k ⊢
                    wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx cfg ab onExit
                      opsRest (pref' ++ env0) k := by
                  have hP : arm64RawRel cfg 0x118
                      [envGet (pref ++ env0) (var0 + pref.length)] [.v128 vOut] ∧
                      ([Val.v128 vOut]).length = ([Ty.v128]).length := ⟨hRawRel, rfl⟩
                  have hRawEq : (arm64V4ArchOpt svcNoTpidr).rawRel = arm64RawRel := by
                    change arm64V4Arch.rawRel = arm64RawRel; exact arm64V4Arch_rawRel
                  simp only [wpOps, wpOp, hTbl, hRawEq, envGetList, List.map_cons, List.map_nil]
                  refine Entails.trans (sepConj_elim_right _ _) ?_
                  refine Entails.trans (sepForall_elim _ [.v128 vOut]) ?_
                  refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
                  refine Entails.trans (sepConj_mono_left _ (pure_intro hP)) ?_
                  simp only [pref', List.reverse_cons, List.reverse_nil, List.nil_append,
                    List.cons_append]
                  exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_mp _ _)
                have hCurMatch' :
                    @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                      (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift curLocMap 1) (.v n) 0)
                      (pref' ++ env0) s2 := by
                  simpa only [pref', List.cons_append, vOut, Arm64Loc.readLoc,
                    CpuState.readVReg128] using
                    (@LocMap.envMatches_bind_live _ Arm64Loc arm64LocDecEq
                      Arm64Loc.readLoc curLocMap (pref ++ env0) s2 hCurMatch (.v n))
                have hLen' : pref'.length = pref.length + 1 := rfl
                rw [← hLen'] at hChk
                exact Entails.trans hStep1 (ih hCurMatch' hChk)
              · cases hChk
            · cases hChk
      · cases hChk

public section

theorem l1StepRel_stepPreserveLow64Ops
    {useTpidr : Bool} {svcNoTpidr : Bool}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {cc : CallConv Arm64Loc}
    {fs : FrameState Arm64Loc} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {preLocMap curLocMap locMap' : LocMap Arm64Loc}
    {savedMap : PreservedMap Arm64Loc} {retState : SavedLocState}
    {env0 pref : List Val} {tr : List (AsmCore.Effect RegWidth)} {s0 s2 : _root_.Arm64.State}
    {regs : List Nat} {remOps opsAfter : List Op} {k : List Val → SepProp}
    (hPreMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc preLocMap env0 s0)
    (hD815 : ∀ n : Fin 32, 8 ≤ n.val → n.val ≤ 15 →
      (s2.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64 =
        (s0.readVReg128 (BitVec.ofNat 5 n.val)).truncate 64)
    (hChk : checkPreserveLow64Ops preLocMap pref.length curLocMap regs remOps = some (locMap', opsAfter)) :
    (L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc fs curLocMap savedMap retState (pref ++ env0) tr s2 ∗
     wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } ab onExit remOps (pref ++ env0) k) ⊢
    ∃ₛ env' : List Val,
      L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc fs locMap' savedMap retState env' tr s2 ∗
      wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } ab onExit opsAfter env' k := by
  simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
    arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure]
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hCurMatch, hSp, hTls⟩ => ?_
  have hStep := stepPreserveLow64Ops (svcNoTpidr := svcNoTpidr) (envCtx := envCtx) (cfg := { tlsBase := tp }) (ab := ab)
    (onExit := onExit) hPreMatch hD815 hCurMatch hChk (k := k)
  refine Entails.trans (sepConj_mono_right _ hStep) ?_
  rw [sepExists_sepConj_right]
  apply sepExists_elim; intro env'
  refine Entails.trans ?_ (sepExists_intro _ env')
  refine Entails.trans (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc locMap' env' s2⌝ ∗ _)
    (by sep_perm) (pure_sepConj_elim_left fun hNextMatch => ?_)
  refine Entails.trans
    (Q := (arm64StateOwnOpt useTpidr s2 ∗ emp ∗ PreservedMap.interp (arm64L0MachineOpt useTpidr) fs savedMap s2 ∗
           retAddrRes (arm64L0MachineOpt useTpidr) cc fs retState s2) ∗
          wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } ab onExit opsAfter env' k)
    (by sep_perm) ?_
  exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨hNextMatch, hSp, hTls⟩ Entails.rfl)

/-- Soundness step for a non-relocated `BLR rn` indirect call (`Op.callInd`). -/
theorem checkArm64AtomBlr_step
    {useTpidr : Bool}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {ccTable : CallConvTable Arm64Loc} {cc : CallConv Arm64Loc}
    {hints : Arm64AtomHints} {off : Nat} {rn : Reg} {st st' : Arm64StepState}
    {fnPtrVar : VarId} {ccId : CallConvId} {argVars : List VarId}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {callUnwind : BitVec 64 → SepProp}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {rb0 : MachineRegs} {cap maxCalleeStack : Nat}
    {indCalleeStack : Arm64IndCallDesc → Nat}
    {indCalleeExtStack : Arm64IndCalleeDesc → Nat}
    {ab : AllocaId → BitVec 64} {fs : FrameState Arm64Loc}
    {env : List Val} {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {frameRes : SepProp}
    {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hFrameMod : hints.frameSize % 16 = 0)
    (hSp0Al : rb0.sp.toNat % 16 = 0)
    (hRedSp : hints.frameSize + hints.redZoneBytes ≤ rb0.sp.toNat)
    (hCap : hints.frameSize + maxCalleeStack ≤ cap)
    (hIndStackLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.maxCalleeStack →
      indCalleeStack d ≤ maxCalleeStack)
    (hIndExtStackLe : ∀ d ∈ hints.indCalleesExt, indCalleeExtStack d ≤ maxCalleeStack)
    (hCompat : FsCompat rb0 ab fs)
    (hCodeAt : ctx ⊢ arm64DecodedAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (.blr rn))
    (hChk : checkArm64AtomBlr ccTable cc hints off (.blr rn) st (.callInd fnPtrVar ccId argVars) = some st')
    (hIndCalls : hints.goFpRedZone = false →
      ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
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
    (hCallsInd : hints.goFpRedZone = false →
      ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ UnwindFnSpecAt ⟨onExit, callUnwind⟩ fnPtr (V4CallSpec.toCallSpec sig spec))
    (hCallsIndExt : hints.goFpRedZone = false →
      ∀ (desc : Arm64IndCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalleesExt →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeExtStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ UnwindFnSpecAt ⟨onExit, callUnwind⟩ fnPtr (V4CallSpec.toCallSpec sig spec))
    (hGoIndCalls : hints.goFpRedZone = true →
      ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      desc.flavor = .goInternal →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        GoAbiCallOk onExit targetPc ctx
          (V4CallSpec.toAbiSpecAtSp calleeCc indStack (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec))
    (_hGoCallsInd : hints.goFpRedZone = true →
      ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      desc.flavor = .goInternal →
      envCtx.callsInd fnPtr desc.ccId spec →
      GoAbiCallOk onExit fnPtr ctx
        (V4CallSpec.toAbiSpecAtSp calleeCc (indCalleeStack desc) (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec))
    (_hGoCallsIndExt : hints.goFpRedZone = true →
      ∀ (desc : Arm64IndCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalleesExt →
      ccTable.lookup desc.ccId = some calleeCc →
      desc.flavor = .goInternal →
      envCtx.callsInd fnPtr desc.ccId spec →
      GoAbiCallOk onExit fnPtr ctx
        (V4CallSpec.toAbiSpecAtSp calleeCc (indCalleeExtStack desc) (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec))
    (hCont : ∀ (fs' : FrameState Arm64Loc) (s' : _root_.Arm64.State)
        (env' : List Val) (tr' : List (AsmCore.Effect RegWidth)),
      FsCompat rb0 ab fs' →
      (∀ slots, d64SpillsRes fs' slots = d64SpillsRes fs slots) →
      (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fs'.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
        frameRes ∗
        k env') ⊢
      WpAtEff (fun out _ => onExit out) ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64) cont)
    (hUnwind : hints.goFpRedZone = false → ∀ pc' : BitVec 64,
      (StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
        callUnwind pc' ∗
        PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
        retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
        arm64TpidrOwnOpt useTpidr tp ∗
        frameRes) ⊢
      cont pc') :
    (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
      frameRes ∗
      wpOp arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
        (.callInd fnPtrVar ccId argVars) env k) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) cont := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  simp only [checkArm64AtomBlr] at hChk
  cases hLoc : arm64GprLoc? rn with
  | none => simp only [hLoc] at hChk; simp at hChk
  | some fnLoc =>
    simp only [hLoc] at hChk
    cases hGoRed : hints.goFpRedZone with
    | false =>
      have hExtract : ∃ (calleeCc : CallConv Arm64Loc) (flavor : AbiFlavor),
          ccTable.lookup ccId = some calleeCc ∧
          arm64Lookup st.locMap fnLoc = some fnPtrVar ∧
          st.spOffset = -(hints.frameSize : Int) ∧
          calleeCc.argLocs.any (fun l => arm64LocEq l Arm64Loc.x30) = false ∧
          checkLocsVars st.locMap calleeCc.argLocs argVars = true ∧
          @retAddrDisjoint Arm64Loc arm64LocDecEq (some Arm64Loc.x30) cc st.retState [Arm64Loc.x30] = true ∧
          arm64SavedOkAcrossFnSpecCallD64For flavor st.savedMap = true ∧
          { st with locMap := arm64AtomCallNextLocMapFor flavor st.locMap calleeCc } = st' ∧
          (∀ (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
            envCtx.callsInd targetPc ccId spec →
            ∃ (indStack : Nat) (sig : CallSig),
              indStack ≤ maxCalleeStack ∧
              callConvToCallSig? calleeCc indStack flavor = some sig ∧
              (ctx ⊢ UnwindFnSpecAt ⟨onExit, callUnwind⟩ targetPc
                (V4CallSpec.toCallSpecAtSp sig (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec))) := by
        cases hFind : hints.indCalls.find? (fun c => (c.offset == off) && (c.ccId == ccId) && !c.isTail) with
        | some desc =>
          simp only [hFind] at hChk
          cases hCc : ccTable.lookup ccId with
          | none => simp only [hCc] at hChk; cases hChk
          | some calleeCc =>
            simp only [hCc, hGoRed, Bool.false_eq_true, ↓reduceIte] at hChk
            split at hChk
            · rename_i hCond
              injection hChk with hSt'Eq
              have hDescMem : desc ∈ hints.indCalls := List.mem_of_find?_eq_some hFind
              have hFindPred := List.find?_some hFind
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hFindPred
              rcases hFindPred with ⟨⟨_, hCcIdEq⟩, hNotTail⟩
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
                Option.isSome_iff_exists] at hCond
              rcases hCond with ⟨⟨⟨⟨⟨⟨⟨hFnLu, _⟩, _⟩, hSpOff⟩, ⟨_, hNoX30⟩⟩, hArgsChk⟩, hRetDisj⟩, hSavedOk⟩
              refine ⟨calleeCc, desc.flavor, rfl, hFnLu, hSpOff, hNoX30, hArgsChk, hRetDisj, hSavedOk, hSt'Eq,
                fun targetPc spec hEnvCall => ?_⟩
              obtain ⟨indStack, sig, hNeedLe, hSig, hFnSpecDest⟩ :=
                hIndCalls hGoRed desc calleeCc targetPc spec hDescMem (by rw [hCcIdEq]; exact hCc)
                  (by rw [hCcIdEq]; exact hEnvCall)
              simp only [hNotTail, Bool.false_eq_true, ↓reduceIte] at hNeedLe hFnSpecDest
              exact ⟨indStack, sig, hNeedLe, hSig, hFnSpecDest⟩
            · cases hChk
        | none =>
          simp only [hFind, hGoRed, Bool.false_eq_true, ↓reduceIte] at hChk
          cases hFind2 : hints.indCallees.find? (fun c => (c.off == off) && (c.ccId == ccId)) with
          | none =>
            simp only [hFind2] at hChk
            cases hFind3 : hints.indCalleesExt.find? (fun c => (c.off == off) && (c.ccId == ccId)) with
            | none => simp only [hFind3] at hChk; cases hChk
            | some desc =>
              simp only [hFind3] at hChk
              cases hCc : ccTable.lookup ccId with
              | none => simp only [hCc] at hChk; cases hChk
              | some calleeCc =>
                simp only [hCc] at hChk
                split at hChk
                · rename_i hCond
                  injection hChk with hSt'Eq
                  have hDescMem : desc ∈ hints.indCalleesExt := List.mem_of_find?_eq_some hFind3
                  have hFindPred := List.find?_some hFind3
                  simp only [Bool.and_eq_true, beq_iff_eq] at hFindPred
                  rcases hFindPred with ⟨_, hCcIdEq⟩
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
                    Option.isSome_iff_exists] at hCond
                  rcases hCond with ⟨⟨⟨⟨⟨⟨⟨⟨hFnLu, _⟩, _⟩, hSpOff⟩, ⟨sig0, hSig0⟩⟩, hNoX30⟩,
                    hArgsChk⟩, hRetDisj⟩, hSavedOk⟩
                  have hNeedLe := hIndExtStackLe desc hDescMem
                  let sig := { sig0 with stackNeed := indCalleeExtStack desc }
                  have hSig : callConvToCallSig? calleeCc (indCalleeExtStack desc) desc.flavor = some sig :=
                    callConvToCallSig?_withStack hSig0
                  exact ⟨calleeCc, desc.flavor, rfl, hFnLu, hSpOff, hNoX30, hArgsChk, hRetDisj, hSavedOk, hSt'Eq,
                    fun targetPc spec hEnvCall => ⟨indCalleeExtStack desc, sig, hNeedLe, hSig,
                      Entails.trans
                        (hCallsIndExt hGoRed desc calleeCc sig targetPc spec hDescMem (by rw [hCcIdEq]; exact hCc) hSig
                          (by rw [hCcIdEq]; exact hEnvCall))
                        UnwindFnSpecAt.toCallSpecAtSp_of_toCallSpec⟩⟩
                · cases hChk
          | some desc =>
            simp only [hFind2] at hChk
            cases hCc : ccTable.lookup ccId with
            | none => simp only [hCc] at hChk; cases hChk
            | some calleeCc =>
              simp only [hCc] at hChk
              split at hChk
              · rename_i hCond
                injection hChk with hSt'Eq
                have hDescMem : desc ∈ hints.indCallees := List.mem_of_find?_eq_some hFind2
                have hFindPred := List.find?_some hFind2
                simp only [Bool.and_eq_true, beq_iff_eq] at hFindPred
                rcases hFindPred with ⟨_, hCcIdEq⟩
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
                  Option.isSome_iff_exists] at hCond
                rcases hCond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hFnLu, _⟩, _⟩, hSpOff⟩, hNeedLe0⟩, ⟨sig0, hSig0⟩⟩, hNoX30⟩,
                  hArgsChk⟩, hRetDisj⟩, hSavedOk⟩
                have hNeedLe := hIndStackLe desc hDescMem hNeedLe0
                let sig := { sig0 with stackNeed := indCalleeStack desc }
                have hSig : callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig :=
                  callConvToCallSig?_withStack hSig0
                exact ⟨calleeCc, desc.flavor, rfl, hFnLu, hSpOff, hNoX30, hArgsChk, hRetDisj, hSavedOk, hSt'Eq,
                  fun targetPc spec hEnvCall => ⟨indCalleeStack desc, sig, hNeedLe, hSig,
                    Entails.trans
                      (hCallsInd hGoRed desc calleeCc sig targetPc spec hDescMem (by rw [hCcIdEq]; exact hCc) hSig
                        (by rw [hCcIdEq]; exact hEnvCall))
                      UnwindFnSpecAt.toCallSpecAtSp_of_toCallSpec⟩⟩
              · cases hChk
      rcases hExtract with ⟨calleeCc, flavor, _hCc, hFnLu, hSpOff, hNoX30, hArgsChk, hRetDisj,
        hSavedOk, hSt'Eq, hGetSpec⟩
      let dest := (envGet env fnPtrVar).as64
      have hStackBaseEq : hints.stackRemBase rb0.sp = rb0.sp - BitVec.ofNat 64 hints.frameSize := by
        simp [Arm64AtomHints.stackRemBase, Arm64AtomHints.stackEntryBase, hGoRed]
      rw [hStackBaseEq]
      simp only [wpOp, arm64V4Arch_emitLeak_erased, v4_hasCallInd, v4_sepExistsT,
        v4_sepConj, v4_pure, v4_sepForallT, v4_sepImp, v4_bupd, emp_sepConj]
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_l _ _))))
        (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_l _ _)))
          (Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _))
            (Entails.trans (bupd_frame_l _ _)
              (Entails.trans (bupd_mono ?_) (AtomSep.Effects.instElimBupdWpAtEff (fun out _ => onExit out) pc _).1))))
      simp only [sepExists_sepConj_right]; apply sepExists_elim; intro spec
      refine Entails.trans (Q := ⌜envCtx.callsInd dest ccId spec⌝ ∗ _) (by sep_perm)
        (pure_sepConj_elim_left fun hEnvCall => ?_)
      obtain ⟨indStack, sig, hNeedLe, hSig, hFnSpecDest⟩ := hGetSpec dest spec hEnvCall
      have hCtxExtract : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢
          (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
           effErased ∗ arm64ModeCtx .erased ∗ arm64DecodedAt pc (.blr rn) ∗
           UnwindFnSpecAt ⟨onExit, callUnwind⟩ dest
             (V4CallSpec.toCallSpecAtSp sig (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec)) := by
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
      simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
        arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure]
      refine Entails.trans
        (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
            s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
          ((l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
            effErased ∗ arm64ModeCtx .erased ∗ arm64DecodedAt pc (.blr rn) ∗
            UnwindFnSpecAt ⟨onExit, callUnwind⟩ dest
              (V4CallSpec.toCallSpecAtSp sig (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec) ∗
            arm64StateOwnOpt useTpidr s ∗
            PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
            retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
            StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
            frameRes ∗
            spec.pre (envGetList env argVars) ∗
            (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ k (retVals.reverse ++ env))) ∗
           (emp ∗ ⌜envCtx.callsInd dest ccId spec⌝)))
        (by dsimp only [pc, dest]; sep_perm)
        (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ =>
          Entails.trans (sepConj_elim_left _ _) ?_)
      have hTgtEq : (MachineRegs.ofState s).readReg64 rn = dest := by
        have h1 := hMatch fnLoc fnPtrVar hFnLu
        rw [readReg64_of_readLoc_gpr_bridge s rn fnLoc hLoc] at h1
        dsimp only [dest]; rw [← h1]
      have hEvalBlr : evalPureInstr? pc (.blr rn) (MachineRegs.ofState s) =
          some (dest, (MachineRegs.ofState s).writeReg64 Reg.lr (pc + 4#64)) := by
        rw [← hTgtEq]; rfl
      exact arm64AtomFnSpecCall_core (useTpidr := useTpidr) (ctx := ctx) (cc := cc)
        (calleeCc := calleeCc) (hints := hints) (pc := pc) (dest := dest)
        (insn := .blr rn) (st := st) (st' := st') (argVars := argVars)
        (onExit := onExit) (callUnwind := callUnwind) (tp := tp) (rb0 := rb0) (cap := cap)
        (maxCalleeStack := maxCalleeStack) (calleeNeed := indStack)
        (ab := ab) (fs := fs) (env := env) (tr := tr) (s := s)
        (sig := sig) (spec := spec) (flavor := flavor) (frameRes := frameRes) (k := k) (cont := cont)
        hFrameMod hSp0Al hCap hNeedLe hCompat hSpOff hSig hNoX30 hArgsChk hRetDisj
        hSavedOk hSt'Eq hMatch hSpEq hTlsEq hEvalBlr rfl
        (fun st0 => AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl st0)
        (fun fs' s' env' tr' hCompat' hD64Eq _ _ => by
          rw [← hStackBaseEq]
          exact hCont fs' s' env' tr' hCompat' hD64Eq)
        (hUnwind hGoRed)
    | true =>
      have hExtractGo : ∃ (calleeCc : CallConv Arm64Loc),
          ccTable.lookup ccId = some calleeCc ∧
          arm64Lookup st.locMap fnLoc = some fnPtrVar ∧
          st.spOffset = -(hints.frameSize : Int) ∧
          calleeCc.argLocs.any (fun l => arm64LocEq l Arm64Loc.x16 || arm64LocEq l Arm64Loc.x30) = false ∧
          checkLocsVars st.locMap calleeCc.argLocs argVars = true ∧
          @retAddrDisjoint Arm64Loc arm64LocDecEq (some Arm64Loc.x30) cc st.retState [Arm64Loc.x30] = true ∧
          arm64SavedOkAcrossFnSpecCallD64For .goInternal st.savedMap = true ∧
          { st with locMap := arm64AtomCallNextLocMapFor .goInternal st.locMap calleeCc } = st' ∧
          (∀ (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
            envCtx.callsInd targetPc ccId spec →
            ∃ (indStack : Nat),
              indStack ≤ maxCalleeStack ∧
              GoAbiCallOk onExit targetPc ctx
                (V4CallSpec.toAbiSpecAtSp calleeCc indStack (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec)) := by
        cases hFind : hints.indCalls.find? (fun c => (c.offset == off) && (c.ccId == ccId) && !c.isTail) with
        | some desc =>
          simp only [hFind] at hChk
          cases hCc : ccTable.lookup ccId with
          | none => simp only [hCc] at hChk; cases hChk
          | some calleeCc =>
            simp only [hCc, hGoRed, ↓reduceIte] at hChk
            split at hChk
            · rename_i hCond
              injection hChk with hSt'Eq
              have hDescMem : desc ∈ hints.indCalls := List.mem_of_find?_eq_some hFind
              have hFindPred := List.find?_some hFind
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hFindPred
              rcases hFindPred with ⟨⟨_, hCcIdEq⟩, hNotTail⟩
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hCond
              rcases hCond with ⟨⟨⟨⟨⟨⟨⟨hFnLu, _⟩, _⟩, hSpOff⟩, ⟨hFlavGo0, hNoX16X30⟩⟩, hArgsChk⟩, hRetDisj⟩, hSavedOk⟩
              have hFlavGo : desc.flavor = .goInternal := by
                cases hFl : desc.flavor with
                | goInternal => rfl
                | sysv | fixedX18 => rw [hFl] at hFlavGo0; cases hFlavGo0
              rw [hFlavGo] at hSavedOk hSt'Eq
              refine ⟨calleeCc, rfl, hFnLu, hSpOff, hNoX16X30, hArgsChk, hRetDisj, hSavedOk, hSt'Eq,
                fun targetPc spec hEnvCall => ?_⟩
              obtain ⟨indStack, hNeedLe, hGoSpec⟩ :=
                hGoIndCalls hGoRed desc calleeCc targetPc spec hDescMem (by rw [hCcIdEq]; exact hCc)
                  hFlavGo (by rw [hCcIdEq]; exact hEnvCall)
              simp only [hNotTail, Bool.false_eq_true, ↓reduceIte] at hNeedLe
              exact ⟨indStack, hNeedLe, hGoSpec⟩
            · cases hChk
        | none => simp [hFind, hGoRed] at hChk
      rcases hExtractGo with ⟨calleeCc, _hCc, hFnLu, hSpOff, hNoX16X30, hArgsChk, hRetDisj,
        hSavedOk, hSt'Eq, hGetSpec⟩
      let dest := (envGet env fnPtrVar).as64
      simp only [wpOp, arm64V4Arch_emitLeak_erased, v4_hasCallInd, v4_sepExistsT,
        v4_sepConj, v4_pure, v4_sepForallT, v4_sepImp, v4_bupd, emp_sepConj]
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_l _ _))))
        (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_l _ _)))
          (Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _))
            (Entails.trans (bupd_frame_l _ _)
              (Entails.trans (bupd_mono ?_) (AtomSep.Effects.instElimBupdWpAtEff (fun out _ => onExit out) pc _).1))))
      simp only [sepExists_sepConj_right]; apply sepExists_elim; intro spec
      refine Entails.trans (Q := ⌜envCtx.callsInd dest ccId spec⌝ ∗ _) (by sep_perm)
        (pure_sepConj_elim_left fun hEnvCall => ?_)
      obtain ⟨indStack, hNeedLe, hGoSpecDest⟩ := hGetSpec dest spec hEnvCall
      have hCtxExtract : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢
          (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
           effErased ∗ arm64ModeCtx .erased ∗ arm64DecodedAt pc (.blr rn) ∗ ctx) := by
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
        ipm have [hL, hX1] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ hCtx')
        ipm frame!
      refine Entails.trans (sepConj_mono_left _ hCtxExtract) ?_
      simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
        arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure]
      refine Entails.trans
        (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
            s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
          ((l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
            effErased ∗ arm64ModeCtx .erased ∗ arm64DecodedAt pc (.blr rn) ∗ ctx ∗
            arm64StateOwnOpt useTpidr s ∗
            PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
            retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
            StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
            spec.pre (envGetList env argVars) ∗
            (frameRes ∗
             (∀ₛ retVals : List Val, spec.post (envGetList env argVars) retVals -∗ k (retVals.reverse ++ env)))) ∗
           (emp ∗ ⌜envCtx.callsInd dest ccId spec⌝)))
        (by dsimp only [pc, dest]; sep_perm)
        (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ =>
          Entails.trans (sepConj_elim_left _ _) ?_)
      have hTgtEq : (MachineRegs.ofState s).readReg64 rn = dest := by
        have h1 := hMatch fnLoc fnPtrVar hFnLu
        rw [readReg64_of_readLoc_gpr_bridge s rn fnLoc hLoc] at h1
        dsimp only [dest]; rw [← h1]
      have hEvalBlr : evalPureInstr? pc (.blr rn) (MachineRegs.ofState s) =
          some (dest, (MachineRegs.ofState s).writeReg64 Reg.lr (pc + 4#64)) := by
        rw [← hTgtEq]; rfl
      have hRedSp8 : hints.frameSize + 8 ≤ rb0.sp.toNat := by
        simpa [Arm64AtomHints.redZoneBytes, hGoRed] using hRedSp
      refine Entails.trans ?_
        (arm64AtomGoCall_core (useTpidr := useTpidr) (ctx := ctx) (cc := cc)
          (calleeCc := calleeCc) (hints := hints) (pc := pc) (dest := dest)
          (insn := .blr rn) (st := st) (st' := st') (argVars := argVars)
          (onExit := onExit) (tp := tp) (rb0 := rb0) (cap := cap)
          (maxCalleeStack := maxCalleeStack) (calleeNeed := indStack)
          (ab := ab) (fs := fs) (env := env) (tr := tr) (s := s)
          (spec := spec) (k := fun env' => frameRes ∗ k env') (cont := cont)
          hGoRed hFrameMod hSp0Al hRedSp8 hCap hNeedLe hCompat hSpOff hNoX16X30
          hArgsChk hRetDisj hSavedOk hSt'Eq hMatch hSpEq hTlsEq hEvalBlr rfl
          (fun st0 => AtomSep.Effects.execInstPure_dit_of_isPureAluBranch rfl st0)
          hGoSpecDest
          (fun fs' s' env' tr' hCompat' hD64Eq _ =>
            Entails.trans (by sep_perm) (hCont fs' s' env' tr' hCompat' hD64Eq)))
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (frame_forall_wand frameRes
            (spec.post (envGetList env argVars)) (fun rv => k (rv.reverse ++ env))))))))))))

theorem checkArm64AtomStpD64Spill_step
    {useTpidr : Bool}
    {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {pc : BitVec 64} {insn : Instr}
    {st st' : Arm64StepState} {freeSlots fs' : List Int}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {tp : BitVec 64} {rb0 : MachineRegs} {ab : AllocaId → BitVec 64}
    {fs : FrameState Arm64Loc} {env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} {cont : BitVec 64 → SepProp}
    (hSp0Al : rb0.sp.toNat % 16 = 0)
    (hCompat : FsCompat rb0 ab fs)
    (hCodeAt : ctx ⊢ arm64DecodedAt pc insn)
    (hChk : checkArm64AtomStpD64Spill insn st freeSlots = some (st', fs'))
    (hCont :
      (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env tr s ∗
        freeSlotsRes rb0.sp fs') ⊢
      WpAtEff (fun out _ => onExit out) (pc + 4#64) cont) :
    (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      freeSlotsRes rb0.sp freeSlots) ⊢
    WpAtEff (fun out _ => onExit out) pc cont := by
  cases insn with
  | stpSimd sz rt1 rt2 addr =>
    cases sz with
    | B8 | H16 | S32 | Q128 => simp [checkArm64AtomStpD64Spill] at hChk
    | D64 =>
    have hOptInReg : ∀ {o : Option SavedLocState}, (o == some .inReg) = true → o = some .inReg := by
      intro o h; cases o with
      | none => cases h
      | some x => cases x with | inReg => rfl | spilled _ _ => cases h
    have hAddrInfo : ∃ imm : BitVec 64,
        (addr = .Offset .sp imm ∨ addr = .UnscaledOffset .sp imm) ∧
        (rt1 != rt2) = true ∧
        (8 ≤ rt1.toNat ∧ rt1.toNat ≤ 15) ∧
        (8 ≤ rt2.toNat ∧ rt2.toNat ≤ 15) ∧
        st.spOffset % 16 = 0 ∧
        let eaOff := st.spOffset + imm.toInt
        let l1 := Arm64Loc.v ⟨rt1.toNat, rt1.isLt⟩
        let l2 := Arm64Loc.v ⟨rt2.toNat, rt2.isLt⟩
        let sm1 := @PreservedMap.setState Arm64Loc arm64LocDecEq st.savedMap l1 (.spilled eaOff .w64)
        let sm2 := @PreservedMap.setState Arm64Loc arm64LocDecEq sm1 l2 (.spilled (eaOff + 8) .w64)
        @PreservedMap.lookup Arm64Loc arm64LocDecEq st.savedMap l1 = some .inReg ∧
        @PreservedMap.lookup Arm64Loc arm64LocDecEq sm1 l2 = some .inReg ∧
        ∃ fs1, removeSlot? eaOff freeSlots = some fs1 ∧
          removeSlot? (eaOff + 8) fs1 = some fs' ∧
          st' = { st with savedMap := sm2 } := by
      have hExtract : ∀ (imm : BitVec 64),
          (addr = .Offset .sp imm ∨ addr = .UnscaledOffset .sp imm) →
          checkArm64AtomStpD64Spill (.stpSimd .D64 rt1 rt2 addr) st freeSlots = some (st', fs') →
          (rt1 != rt2) = true ∧
          (8 ≤ rt1.toNat ∧ rt1.toNat ≤ 15) ∧
          (8 ≤ rt2.toNat ∧ rt2.toNat ≤ 15) ∧
          st.spOffset % 16 = 0 ∧
          let eaOff := st.spOffset + imm.toInt
          let l1 := Arm64Loc.v ⟨rt1.toNat, rt1.isLt⟩
          let l2 := Arm64Loc.v ⟨rt2.toNat, rt2.isLt⟩
          let sm1 := @PreservedMap.setState Arm64Loc arm64LocDecEq st.savedMap l1 (.spilled eaOff .w64)
          let sm2 := @PreservedMap.setState Arm64Loc arm64LocDecEq sm1 l2 (.spilled (eaOff + 8) .w64)
          @PreservedMap.lookup Arm64Loc arm64LocDecEq st.savedMap l1 = some .inReg ∧
          @PreservedMap.lookup Arm64Loc arm64LocDecEq sm1 l2 = some .inReg ∧
          ∃ fs1, removeSlot? eaOff freeSlots = some fs1 ∧
            removeSlot? (eaOff + 8) fs1 = some fs' ∧
            st' = { st with savedMap := sm2 } := by
        intro imm hA hIf
        rcases hA with rfl | rfl <;>
        · dsimp only [checkArm64AtomStpD64Spill] at hIf
          split at hIf
          · rename_i hG
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hG
            rcases hG with ⟨⟨⟨hNe, h1⟩, h2⟩, hSpMod⟩
            split at hIf
            · rename_i hLu1
              split at hIf
              · rename_i hLu2
                cases hR1 : removeSlot? (st.spOffset + imm.toInt) freeSlots with
                | none => simp only [hR1] at hIf; cases hIf
                | some fs1 =>
                    simp only [hR1] at hIf
                    cases hR2 : removeSlot? (st.spOffset + imm.toInt + 8) fs1 with
                    | none => simp only [hR2] at hIf; cases hIf
                    | some fs2 =>
                        simp only [hR2, Option.some.injEq, Prod.mk.injEq] at hIf
                        rcases hIf with ⟨hStEq, hFsEq⟩
                        subst hFsEq
                        exact ⟨hNe, h1, h2, hSpMod, hOptInReg hLu1, hOptInReg hLu2,
                          fs1, hR1, hR2, hStEq.symm⟩
              · cases hIf
            · cases hIf
          · cases hIf
      cases addr with
      | Offset rn imm =>
          cases rn with
          | sp => exact ⟨imm, Or.inl rfl, hExtract imm (Or.inl rfl) hChk⟩
          | gpr _ | xzr => cases hChk
      | UnscaledOffset rn imm =>
          cases rn with
          | sp => exact ⟨imm, Or.inr rfl, hExtract imm (Or.inr rfl) hChk⟩
          | gpr _ | xzr => cases hChk
      | PreIndex _ _ | PostIndex _ _ | RegOffset _ _ _ _ => cases hChk
    rcases hAddrInfo with ⟨imm, hAddr, _hNe, _h1, _h2, hSpMod, hLu1, hLu2, fs1, hRem1, hRem2, hSt'Eq⟩
    let eaOff := st.spOffset + imm.toInt
    let l1 := Arm64Loc.v ⟨rt1.toNat, rt1.isLt⟩
    let l2 := Arm64Loc.v ⟨rt2.toNat, rt2.isLt⟩
    let sm1 := @PreservedMap.setState Arm64Loc arm64LocDecEq st.savedMap l1 (.spilled eaOff .w64)
    let sm2 := @PreservedMap.setState Arm64Loc arm64LocDecEq sm1 l2 (.spilled (eaOff + 8) .w64)
    have hCtxExtract : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢
        (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗ effErased ∗
          arm64DecodedAt pc (.stpSimd .D64 rt1 rt2 addr)) := by
      haveI : SepPersistent (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx)) :=
        l1Ctx_pers (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx)
      have hE : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢ effErased := by
        simp only [l1Ctx, v4_sepConj, v4_pers]
        exact Entails.trans (sepConj_elim_left _ _) (Entails.trans (pers_elim _) (sepConj_elim_left _ _))
      have hD : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢ arm64DecodedAt pc (.stpSimd .D64 rt1 rt2 addr) := by
        simp only [l1Ctx, v4_sepConj, v4_pers]
        exact Entails.trans (sepConj_elim_left _ _)
          (Entails.trans (pers_elim _) (Entails.trans (sepConj_elim_right _ _) hCodeAt))
      ipm enter as [hL]
      ipm have [hL, hE1] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ hE)
      ipm have [hL, hD1] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ hD)
      ipm frame!
    have hSlotsEq : freeSlotsRes rb0.sp freeSlots =
        (ptsToUninit (fs.entrySp + intToBv64 eaOff) 16 ∗ freeSlotsRes rb0.sp fs') := by
      rw [removeSlot?_sound rb0.sp hRem1, removeSlot?_sound rb0.sp hRem2, hCompat.1]
      have hAdd : rb0.sp + intToBv64 eaOff + BitVec.ofNat 64 8 =
          rb0.sp + intToBv64 (eaOff + 8) := by
        rw [intToBv64_add eaOff 8, BitVec.add_assoc]; rfl
      have hUninit := ptsToUninit_add (addr := rb0.sp + intToBv64 eaOff) (n := 8) (m := 8) (by decide)
      rw [hAdd] at hUninit
      change (ptsToUninit (rb0.sp + intToBv64 eaOff) 8 ∗
        (ptsToUninit (rb0.sp + intToBv64 (eaOff + 8)) 8 ∗ freeSlotsRes rb0.sp fs')) =
        (ptsToUninit (rb0.sp + intToBv64 eaOff) (8 + 8) ∗ freeSlotsRes rb0.sp fs')
      rw [hUninit]; exact Entails.antisymm (by sep_perm) (by sep_perm)
    refine Entails.trans (sepConj_mono_left _ hCtxExtract) ?_
    rw [hSlotsEq]
    simp only [arm64DecodedAt, L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn,
      v4_tlsBase, arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure, arm64StateOwnOpt]
    refine Entails.trans
      (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
          s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
        ((∃ₛ word : BitVec 32,
          ⌜pc.toNat % 4 = 0 ∧ _root_.Arm64.decode word = some (Instr.stpSimd .D64 rt1 rt2 addr) ∧
            (Instr.stpSimd .D64 rt1 rt2 addr = Instr.system false 0#16 → word = AtomSep.svc0InstrWord)⌝ ∗
          codeAt pc (leBytes32 word)) ∗
         effErased ∗ regsOwn (MachineRegs.ofState s) ∗
         ptsToUninit (fs.entrySp + intToBv64 eaOff) 16 ∗
         l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
         arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
         PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
         retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
         freeSlotsRes rb0.sp fs'))
      (by sep_perm)
      (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ => ?_)
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro word
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hPcAl, hDecWord, _⟩ => ?_
    let rb := MachineRegs.ofState s
    let ea := fs.entrySp + intToBv64 eaOff
    let bs1 := leBytes64 ((rb.readVReg128 rt1).truncate 64)
    let bs2 := leBytes64 ((rb.readVReg128 rt2).truncate 64)
    have hSpAl : ((rb.sp &&& 0b1111#64) == 0#64) = true := by
      have h1 : rb.sp = s.sp := rfl
      rw [h1, hSpEq]; simp only [FrameState.withSpOffset, FrameState.currentSp, hCompat.1]
      exact sp_aligned_of_offset hSp0Al hSpMod
    have hSpMem : checkMemSPAligned (.stpSimd .D64 rt1 rt2 addr) rb = true := by
      rcases hAddr with rfl | rfl <;>
        simpa [checkMemSPAligned, checkAddrSPAlignedPure, AddrMode.baseReg, checkRegSPAlignedPure,
          MachineRegs.spAligned] using hSpAl
    have hEaEq : rb.readReg64 .sp + imm = ea := by
      have h1 : rb.readReg64 .sp = s.sp := rfl
      rw [h1, hSpEq]
      simp only [FrameState.withSpOffset, FrameState.currentSp, ea, eaOff]
      rw [intToBv64_add, BitVec.add_assoc]
      congr 1
      simp only [intToBv64, BitVec.ofInt_toInt]
    have hEval : evalMemWrite? pc (.stpSimd .D64 rt1 rt2 addr) rb =
        some (ea, bs1 ++ bs2, pc + 4#64, rb) := by
      rcases hAddr with rfl | rfl <;>
        simp [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure, encodeSimdSizedPure,
          hEaEq, bs1, bs2]
    have hLen16 : (bs1 ++ bs2).length = 16 := by simp [bs1, bs2]
    have hReach := Reaches.step_evalMemWrite_uninit (onExit := onExit) hPcAl hDecWord hSpMem hEval
    rw [hLen16] at hReach
    have hWpStep := wpAtEff_of_reachesEff (reaches_iff_reachesEff_erased.mp hReach)
    let FrameR :=
      l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
      arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
      PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
      retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
      freeSlotsRes rb0.sp fs'
    have hFramed := Entails.trans (sepConj_mono_left FrameR hWpStep) (wpAtEff_frame FrameR)
    refine Entails.trans
      (Q := (effErased ∗ codeAt pc (leBytes32 word) ∗ regsOwn rb ∗ ptsToUninit ea 16) ∗ FrameR)
      (by dsimp only [FrameR, rb, ea]; sep_perm) ?_
    refine Entails.trans (Entails.trans hFramed (Entails.of_eq (sepConj_emp _).symm)) ?_
    refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_))
      wpAtEff_bind
    refine Entails.trans (sepConj_elim_right _ _) ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hPc' => ?_
    subst hPc'
    have hSplitBs : ptsTo ea .full (bs1 ++ bs2) =
        (ptsTo (fs.entrySp + intToBv64 eaOff) .full (Val.encodeLE .w64 (Arm64Loc.readLoc s l1)) ∗
         ptsTo (fs.entrySp + intToBv64 (eaOff + 8)) .full (Val.encodeLE .w64 (Arm64Loc.readLoc s l2))) := by
      have h1 := ptsTo_split_at_eq (base := ea) (dq := .full) (bs := bs1 ++ bs2) (k := 8)
        (by simp [bs1, bs2]) (by simp [bs1, bs2])
      have hLen1 : bs1.length = 8 := by simp [bs1]
      rw [List.take_left' hLen1, List.drop_left' hLen1] at h1
      have hAddr2 : ea + BitVec.ofNat 64 8 = fs.entrySp + intToBv64 (eaOff + 8) := by
        dsimp only [ea]; rw [intToBv64_add eaOff 8, BitVec.add_assoc]; rfl
      have hEnc1 : bs1 = Val.encodeLE .w64 (Arm64Loc.readLoc s l1) := by
        have hBit : BitVec.ofNat 5 rt1.toNat = rt1 := by apply BitVec.eq_of_toNat_eq; simp
        dsimp only [bs1, rb, l1]
        rw [MachineRegs.readVReg128_ofState]
        change leBytes64 ((s.readVReg128 rt1).truncate 64) =
          leBytes64 ((s.readVReg128 (BitVec.ofNat 5 rt1.toNat)).truncate 64)
        rw [hBit]
      have hEnc2 : bs2 = Val.encodeLE .w64 (Arm64Loc.readLoc s l2) := by
        have hBit : BitVec.ofNat 5 rt2.toNat = rt2 := by apply BitVec.eq_of_toNat_eq; simp
        dsimp only [bs2, rb, l2]
        rw [MachineRegs.readVReg128_ofState]
        change leBytes64 ((s.readVReg128 rt2).truncate 64) =
          leBytes64 ((s.readVReg128 (BitVec.ofNat 5 rt2.toNat)).truncate 64)
        rw [hBit]
      rw [← hAddr2, ← hEnc1, ← hEnc2]
      exact h1
    have hSpill1 := PreservedMap.spill (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap l1 eaOff .w64 s hLu1
    have hSpill2 := PreservedMap.spill (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) sm1 l2 (eaOff + 8) .w64 s hLu2
    simp only [v4_entails, v4_sepConj, v4_ptsTo, l0_readLoc, FrameState.withSpOffset] at hSpill1 hSpill2
    refine Entails.trans ?_ hCont
    rw [hSt'Eq, hSplitBs]
    simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
      arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure, arm64StateOwnOpt, FrameState.withSpOffset]
    refine Entails.trans
      (Q := l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
        ((regsOwn rb ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
         (((PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
            ptsTo (fs.entrySp + intToBv64 eaOff) .full (Val.encodeLE .w64 (Arm64Loc.readLoc s l1))) ∗
           ptsTo (fs.entrySp + intToBv64 (eaOff + 8)) .full (Val.encodeLE .w64 (Arm64Loc.readLoc s l2))) ∗
          retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s)) ∗
        freeSlotsRes rb0.sp fs')
      (by dsimp only [FrameR, rb]; sep_perm) ?_
    refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
    refine pure_sepConj_intro_left ⟨hMatch, hSpEq, hTlsEq⟩ ?_
    refine Entails.trans
      (sepConj_mono_right _ (sepConj_mono_left _ (Entails.trans (sepConj_mono_left _ hSpill1) hSpill2))) ?_
    sep_perm
  | _ => simp [checkArm64AtomStpD64Spill] at hChk

theorem checkArm64AtomLdpD64Reload_step
    {useTpidr : Bool}
    {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {pc : BitVec 64} {insn : Instr}
    {st st' : Arm64StepState} {freeSlots fs' : List Int}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {tp : BitVec 64} {rb0 : MachineRegs} {ab : AllocaId → BitVec 64}
    {fs : FrameState Arm64Loc} {env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} {cont : BitVec 64 → SepProp}
    (hSp0Al : rb0.sp.toNat % 16 = 0)
    (hCompat : FsCompat rb0 ab fs)
    (hCodeAt : ctx ⊢ arm64DecodedAt pc insn)
    (hChk : checkArm64AtomLdpD64Reload insn st freeSlots = some (st', fs'))
    (hCont : ∀ (fsNew : FrameState Arm64Loc) (s' : _root_.Arm64.State),
      FsCompat rb0 ab fsNew →
      (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fsNew.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env tr s' ∗
        freeSlotsRes rb0.sp fs') ⊢
      WpAtEff (fun out _ => onExit out) (pc + 4#64) cont) :
    (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      freeSlotsRes rb0.sp freeSlots) ⊢
    WpAtEff (fun out _ => onExit out) pc cont := by
  cases insn with
  | ldpSimd sz rt1 rt2 addr =>
    cases sz with
    | B8 | H16 | S32 | Q128 => simp [checkArm64AtomLdpD64Reload] at hChk
    | D64 =>
    have hOptSpilled : ∀ {o : Option SavedLocState} {off : Int},
        (o == some (.spilled off .w64)) = true → o = some (.spilled off .w64) := by
      intro o off h; cases o with
      | none => cases h
      | some x =>
          change SavedLocState.beq x (.spilled off .w64) = true at h
          cases x with
          | inReg => cases h
          | spilled o' w' =>
              cases w' with
              | w8 | w16 | w32 | w128 => simp [SavedLocState.beq, memWEq] at h
              | w64 =>
                  have hEq : o' = off := by
                    simpa [SavedLocState.beq, memWEq] using h
                  rw [hEq]
    have hAddrInfo : ∃ imm : BitVec 64,
        (addr = .Offset .sp imm ∨ addr = .UnscaledOffset .sp imm) ∧
        rt1 ≠ rt2 ∧
        (8 ≤ rt1.toNat ∧ rt1.toNat ≤ 15) ∧
        (8 ≤ rt2.toNat ∧ rt2.toNat ≤ 15) ∧
        st.spOffset % 16 = 0 ∧
        let eaOff := st.spOffset + imm.toInt
        let l1 := Arm64Loc.v ⟨rt1.toNat, rt1.isLt⟩
        let l2 := Arm64Loc.v ⟨rt2.toNat, rt2.isLt⟩
        let sm1 := @PreservedMap.setState Arm64Loc arm64LocDecEq st.savedMap l1 .inReg
        let sm2 := @PreservedMap.setState Arm64Loc arm64LocDecEq sm1 l2 .inReg
        let lm1 := @LocMap.kill Arm64Loc arm64LocDecEq st.locMap l1
        let lm2 := @LocMap.kill Arm64Loc arm64LocDecEq lm1 l2
        (st.savedMap.all fun (l, sl) =>
          !(arm64LocEq l l1 || arm64LocEq l l2) ||
          match sl with | .spilled _ .w64 => true | _ => false) = true ∧
        @PreservedMap.lookup Arm64Loc arm64LocDecEq st.savedMap l1 = some (.spilled eaOff .w64) ∧
        @PreservedMap.lookup Arm64Loc arm64LocDecEq sm1 l2 = some (.spilled (eaOff + 8) .w64) ∧
        st' = { st with locMap := lm2, savedMap := sm2 } ∧
        fs' = eaOff :: (eaOff + 8) :: freeSlots := by
      have hExtract : ∀ (imm : BitVec 64),
          (addr = .Offset .sp imm ∨ addr = .UnscaledOffset .sp imm) →
          checkArm64AtomLdpD64Reload (.ldpSimd .D64 rt1 rt2 addr) st freeSlots = some (st', fs') →
          rt1 ≠ rt2 ∧
          (8 ≤ rt1.toNat ∧ rt1.toNat ≤ 15) ∧
          (8 ≤ rt2.toNat ∧ rt2.toNat ≤ 15) ∧
          st.spOffset % 16 = 0 ∧
          let eaOff := st.spOffset + imm.toInt
          let l1 := Arm64Loc.v ⟨rt1.toNat, rt1.isLt⟩
          let l2 := Arm64Loc.v ⟨rt2.toNat, rt2.isLt⟩
          let sm1 := @PreservedMap.setState Arm64Loc arm64LocDecEq st.savedMap l1 .inReg
          let sm2 := @PreservedMap.setState Arm64Loc arm64LocDecEq sm1 l2 .inReg
          let lm1 := @LocMap.kill Arm64Loc arm64LocDecEq st.locMap l1
          let lm2 := @LocMap.kill Arm64Loc arm64LocDecEq lm1 l2
          (st.savedMap.all fun (l, sl) =>
            !(arm64LocEq l l1 || arm64LocEq l l2) ||
            match sl with | .spilled _ .w64 => true | _ => false) = true ∧
          @PreservedMap.lookup Arm64Loc arm64LocDecEq st.savedMap l1 = some (.spilled eaOff .w64) ∧
          @PreservedMap.lookup Arm64Loc arm64LocDecEq sm1 l2 = some (.spilled (eaOff + 8) .w64) ∧
          st' = { st with locMap := lm2, savedMap := sm2 } ∧
          fs' = eaOff :: (eaOff + 8) :: freeSlots := by
        intro imm hA hIf
        rcases hA with rfl | rfl <;>
        · dsimp only [checkArm64AtomLdpD64Reload] at hIf
          split at hIf
          · rename_i hG
            simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hG
            rcases hG with ⟨⟨⟨hNe, h1⟩, h2⟩, hSpMod⟩
            split at hIf
            · rename_i hAllLu1
              simp only [Bool.and_eq_true] at hAllLu1
              split at hIf
              · rename_i hLu2
                simp only [Option.some.injEq, Prod.mk.injEq] at hIf
                exact ⟨hNe, h1, h2, hSpMod, hAllLu1.1, hOptSpilled hAllLu1.2, hOptSpilled hLu2,
                  hIf.1.symm, hIf.2.symm⟩
              · cases hIf
            · cases hIf
          · cases hIf
      cases addr with
      | Offset rn imm =>
          cases rn with
          | sp => exact ⟨imm, Or.inl rfl, hExtract imm (Or.inl rfl) hChk⟩
          | gpr _ | xzr => cases hChk
      | UnscaledOffset rn imm =>
          cases rn with
          | sp => exact ⟨imm, Or.inr rfl, hExtract imm (Or.inr rfl) hChk⟩
          | gpr _ | xzr => cases hChk
      | PreIndex _ _ | PostIndex _ _ | RegOffset _ _ _ _ => cases hChk
    rcases hAddrInfo with ⟨imm, hAddr, hNeRt, _h1, _h2, hSpMod, hAllSp, hLu1, hLu2, hSt'Eq, hFs'Eq⟩
    let eaOff := st.spOffset + imm.toInt
    let l1 := Arm64Loc.v ⟨rt1.toNat, rt1.isLt⟩
    let l2 := Arm64Loc.v ⟨rt2.toNat, rt2.isLt⟩
    let sm1 := @PreservedMap.setState Arm64Loc arm64LocDecEq st.savedMap l1 .inReg
    let sm2 := @PreservedMap.setState Arm64Loc arm64LocDecEq sm1 l2 .inReg
    let lm1 := @LocMap.kill Arm64Loc arm64LocDecEq st.locMap l1
    let lm2 := @LocMap.kill Arm64Loc arm64LocDecEq lm1 l2
    let fsNew := fsZeroHigh64 fs rt1 rt2
    have hCompat' : FsCompat rb0 ab fsNew := fsCompat_zeroHigh64 hCompat
    let v1 : BitVec 64 := (fs.savedPreserved l1).as128.truncate 64
    let v2 : BitVec 64 := (fs.savedPreserved l2).as128.truncate 64
    let rb := MachineRegs.ofState s
    let rb' := (rb.writeVReg128 rt1 (v1.zeroExtend 128)).writeVReg128 rt2 (v2.zeroExtend 128)
    let s' := arm64ApplyRegs rb' s
    have hRb'Eq : rb' = MachineRegs.ofState
        (Arm64Loc.writeLoc (Arm64Loc.writeLoc s l1 (.v128 (v1.zeroExtend 128))) l2 (.v128 (v2.zeroExtend 128))) := by
      have hBit1 : BitVec.ofNat 5 rt1.toNat = rt1 := by apply BitVec.eq_of_toNat_eq; simp
      have hBit2 : BitVec.ofNat 5 rt2.toNat = rt2 := by apply BitVec.eq_of_toNat_eq; simp
      have hW1 : Arm64Loc.writeLoc s l1 (.v128 (v1.zeroExtend 128)) =
          s.writeVReg128 rt1 (v1.zeroExtend 128) := by
        simp [l1, Arm64Loc.writeLoc, Val.as128, hBit1, _root_.Arm64.CpuState.writeVReg128]
      have hW2 : ∀ s0 : _root_.Arm64.State, Arm64Loc.writeLoc s0 l2 (.v128 (v2.zeroExtend 128)) =
          s0.writeVReg128 rt2 (v2.zeroExtend 128) := fun s0 => by
        simp [l2, Arm64Loc.writeLoc, Val.as128, hBit2, _root_.Arm64.CpuState.writeVReg128]
      rw [hW1, hW2, MachineRegs.ofState_writeVReg128, MachineRegs.ofState_writeVReg128]
    have hReadS' : ∀ l : Arm64Loc, Arm64Loc.readLoc s' l =
        Arm64Loc.readLoc
          (Arm64Loc.writeLoc (Arm64Loc.writeLoc s l1 (.v128 (v1.zeroExtend 128))) l2 (.v128 (v2.zeroExtend 128))) l := by
      intro l
      rw [arm64ApplyRegs_readLoc, hRb'Eq]
      exact Arm64Loc.readMachineRegs_ofState _ l
    have hNeLoc : l1 ≠ l2 := by
      intro hEq
      have hNat : rt1.toNat = rt2.toNat := by
        injection hEq with hFin; exact congrArg Fin.val hFin
      exact hNeRt (BitVec.eq_of_toNat_eq hNat)
    have hReadS'L1 : Arm64Loc.readLoc s' l1 = fsNew.savedPreserved l1 := by
      rw [hReadS' l1, Arm64Loc.readLoc_writeLoc_other _ hNeLoc.symm,
        Arm64Loc.readLoc_writeLoc_same _ l1 _ rfl]
      simp [fsNew, fsZeroHigh64, l1, v1]
    have hReadS'L2 : Arm64Loc.readLoc s' l2 = fsNew.savedPreserved l2 := by
      rw [hReadS' l2, Arm64Loc.readLoc_writeLoc_same _ l2 _ rfl]
      simp [fsNew, fsZeroHigh64, l2, v2]
    have hReadS'Other : ∀ l : Arm64Loc, l ≠ l1 → l ≠ l2 → Arm64Loc.readLoc s' l = Arm64Loc.readLoc s l := by
      intro l hne1 hne2
      rw [hReadS' l, Arm64Loc.readLoc_writeLoc_other _ hne2.symm,
        Arm64Loc.readLoc_writeLoc_other _ hne1.symm]
    have hPresSwitch :
        PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s =
        PreservedMap.interp (arm64L0MachineOpt useTpidr) (fsNew.withSpOffset st.spOffset) st.savedMap s' := by
      have hAux : ∀ pm : PreservedMap Arm64Loc,
          (pm.all fun (l, sl) =>
            !(arm64LocEq l l1 || arm64LocEq l l2) ||
            match sl with | .spilled _ .w64 => true | _ => false) = true →
          PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) pm s =
          PreservedMap.interp (arm64L0MachineOpt useTpidr) (fsNew.withSpOffset st.spOffset) pm s' := by
        intro pm hAll
        induction pm with
        | nil => rfl
        | cons p rest ih =>
            rcases p with ⟨l, sl⟩
            simp only [List.all_cons, Bool.and_eq_true] at hAll
            simp only [PreservedMap.interp, ih hAll.2]
            by_cases hHit : l = l1 ∨ l = l2
            · have hEqT : (arm64LocEq l l1 || arm64LocEq l l2) = true := by
                rcases hHit with rfl | rfl <;> simp [arm64LocEq]
              have hp := hAll.1
              rw [hEqT] at hp
              cases sl with
              | inReg => simp at hp
              | spilled o w =>
                  cases w <;> try (simp at hp)
                  have hEncEq : Val.encodeLE .w64 (fs.savedPreserved l) =
                      Val.encodeLE .w64 (fsNew.savedPreserved l) := by
                    rcases hHit with rfl | rfl
                    · have hTyV : (fs.savedPreserved l1).ty = .v128 := hCompat.2.2.2.1 l1
                      cases hV : fs.savedPreserved l1 with
                      | v128 x =>
                          have hTr : ((x.truncate 64).zeroExtend 128).truncate 64 = x.truncate 64 := by
                            apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
                          have hNew : fsNew.savedPreserved l1 = .v128 ((x.truncate 64).zeroExtend 128) := by
                            change (if rt1.toNat = rt1.toNat ∨ rt1.toNat = rt2.toNat then
                              Val.v128 (((fs.savedPreserved l1).as128.truncate 64).zeroExtend 128)
                              else fs.savedPreserved l1) = _
                            simp [hV, Val.as128]
                          rw [hNew]; simp [Val.encodeLE, hTr]
                      | int _ _ | bool _ => simp [hV, Val.ty] at hTyV
                    · have hTyV : (fs.savedPreserved l2).ty = .v128 := hCompat.2.2.2.1 l2
                      cases hV : fs.savedPreserved l2 with
                      | v128 x =>
                          have hTr : ((x.truncate 64).zeroExtend 128).truncate 64 = x.truncate 64 := by
                            apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
                          have hNew : fsNew.savedPreserved l2 = .v128 ((x.truncate 64).zeroExtend 128) := by
                            change (if rt2.toNat = rt1.toNat ∨ rt2.toNat = rt2.toNat then
                              Val.v128 (((fs.savedPreserved l2).as128.truncate 64).zeroExtend 128)
                              else fs.savedPreserved l2) = _
                            simp [hV, Val.as128]
                          rw [hNew]; simp [Val.encodeLE, hTr]
                      | int _ _ | bool _ => simp [hV, Val.ty] at hTyV
                  simp only [PreservedMap.entryRes, FrameState.withSpOffset, fsNew, fsZeroHigh64, hEncEq]
            · have hHit' : l ≠ l1 ∧ l ≠ l2 := ⟨fun h => hHit (Or.inl h), fun h => hHit (Or.inr h)⟩
              have hFsEq : fsNew.savedPreserved l = fs.savedPreserved l := by
                cases l with
                | v n =>
                    have hn1 : n.val ≠ rt1.toNat := by
                      intro h; apply hHit'.1; dsimp only [l1]; congr 1; exact Fin.ext h
                    have hn2 : n.val ≠ rt2.toNat := by
                      intro h; apply hHit'.2; dsimp only [l2]; congr 1; exact Fin.ext h
                    simp [fsNew, fsZeroHigh64, hn1, hn2]
                | _ => rfl
              cases sl with
              | spilled o w =>
                  simp only [PreservedMap.entryRes, FrameState.withSpOffset, hFsEq]; rfl
              | inReg =>
                  simp only [PreservedMap.entryRes, l0_readLoc, FrameState.withSpOffset,
                    hFsEq, hReadS'Other l hHit'.1 hHit'.2]
      exact hAux st.savedMap hAllSp
    have hCtxExtract : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢
        (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗ effErased ∗
          arm64DecodedAt pc (.ldpSimd .D64 rt1 rt2 addr)) := by
      haveI : SepPersistent (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx)) :=
        l1Ctx_pers (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx)
      have hE : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢ effErased := by
        simp only [l1Ctx, v4_sepConj, v4_pers]
        exact Entails.trans (sepConj_elim_left _ _) (Entails.trans (pers_elim _) (sepConj_elim_left _ _))
      have hD : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢ arm64DecodedAt pc (.ldpSimd .D64 rt1 rt2 addr) := by
        simp only [l1Ctx, v4_sepConj, v4_pers]
        exact Entails.trans (sepConj_elim_left _ _)
          (Entails.trans (pers_elim _) (Entails.trans (sepConj_elim_right _ _) hCodeAt))
      ipm enter as [hL]
      ipm have [hL, hE1] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ hE)
      ipm have [hL, hD1] consuming hL by Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ hD)
      ipm frame!
    refine Entails.trans (sepConj_mono_left _ hCtxExtract) ?_
    simp only [arm64DecodedAt, L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn,
      v4_tlsBase, arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure, arm64StateOwnOpt]
    refine Entails.trans
      (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
          s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
        ((∃ₛ word : BitVec 32,
          ⌜pc.toNat % 4 = 0 ∧ _root_.Arm64.decode word = some (Instr.ldpSimd .D64 rt1 rt2 addr) ∧
            (Instr.ldpSimd .D64 rt1 rt2 addr = Instr.system false 0#16 → word = AtomSep.svc0InstrWord)⌝ ∗
          codeAt pc (leBytes32 word)) ∗
         effErased ∗ regsOwn rb ∗
         PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
         l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
         arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
         retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
         freeSlotsRes rb0.sp freeSlots))
      (by dsimp only [rb]; sep_perm)
      (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ => ?_)
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro word
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hPcAl, hDecWord, _⟩ => ?_
    have hRel1 := PreservedMap.reload (arm64L0MachineOpt useTpidr) (fsNew.withSpOffset st.spOffset) st.savedMap
      l1 eaOff .w64 s' hLu1 hReadS'L1
    have hRel2 := PreservedMap.reload (arm64L0MachineOpt useTpidr) (fsNew.withSpOffset st.spOffset) sm1
      l2 (eaOff + 8) .w64 s' hLu2 hReadS'L2
    simp only [v4_entails, v4_sepConj, v4_ptsTo, FrameState.withSpOffset] at hRel1 hRel2
    have hRelBoth :
        PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ⊢
        (PreservedMap.interp (arm64L0MachineOpt useTpidr) (fsNew.withSpOffset st.spOffset) sm2 s' ∗
         ptsTo (fs.entrySp + intToBv64 eaOff) .full (leBytes64 v1 ++ leBytes64 v2)) := by
      rw [hPresSwitch]
      have hEnc1 : Val.encodeLE .w64 (fsNew.savedPreserved l1) = leBytes64 v1 := by
        simp [fsNew, fsZeroHigh64, l1, v1, Val.encodeLE]
      have hEnc2 : Val.encodeLE .w64 (fsNew.savedPreserved l2) = leBytes64 v2 := by
        simp [fsNew, fsZeroHigh64, l2, v2, Val.encodeLE]
      have hJoin : (ptsTo (fs.entrySp + intToBv64 eaOff) .full (leBytes64 v1) ∗
          ptsTo (fs.entrySp + intToBv64 (eaOff + 8)) .full (leBytes64 v2)) =
          ptsTo (fs.entrySp + intToBv64 eaOff) .full (leBytes64 v1 ++ leBytes64 v2) := by
        have h1 := ptsTo_split_at_eq (base := fs.entrySp + intToBv64 eaOff) (dq := .full)
          (bs := leBytes64 v1 ++ leBytes64 v2) (k := 8) (by simp) (by simp)
        have hLen1 : (leBytes64 v1).length = 8 := by simp
        rw [List.take_left' hLen1, List.drop_left' hLen1] at h1
        have hAddr2 : fs.entrySp + intToBv64 eaOff + BitVec.ofNat 64 8 =
            fs.entrySp + intToBv64 (eaOff + 8) := by
          rw [intToBv64_add eaOff 8, BitVec.add_assoc]; rfl
        rw [hAddr2] at h1
        exact h1.symm
      refine Entails.trans hRel1 ?_
      refine Entails.trans (sepConj_mono_left _ hRel2) ?_
      rw [hEnc1, hEnc2]
      have hEntryEq : fsNew.entrySp = fs.entrySp := rfl
      rw [hEntryEq]
      refine Entails.trans (Q := PreservedMap.interp (arm64L0MachineOpt useTpidr) (fsNew.withSpOffset st.spOffset) sm2 s' ∗
          (ptsTo (fs.entrySp + intToBv64 eaOff) .full (leBytes64 v1) ∗
           ptsTo (fs.entrySp + intToBv64 (eaOff + 8)) .full (leBytes64 v2))) (by sep_perm) ?_
      rw [hJoin]; exact Entails.rfl
    let ea := fs.entrySp + intToBv64 eaOff
    let bs := leBytes64 v1 ++ leBytes64 v2
    have hSpAl : ((rb.sp &&& 0b1111#64) == 0#64) = true := by
      have h1 : rb.sp = s.sp := rfl
      rw [h1, hSpEq]; simp only [FrameState.withSpOffset, FrameState.currentSp, hCompat.1]
      exact sp_aligned_of_offset hSp0Al hSpMod
    have hSpMem : checkMemSPAligned (.ldpSimd .D64 rt1 rt2 addr) rb = true := by
      rcases hAddr with rfl | rfl <;>
        simpa [checkMemSPAligned, checkAddrSPAlignedPure, AddrMode.baseReg, checkRegSPAlignedPure,
          MachineRegs.spAligned] using hSpAl
    have hEaEq : rb.readReg64 .sp + imm = ea := by
      have h1 : rb.readReg64 .sp = s.sp := rfl
      rw [h1, hSpEq]
      simp only [FrameState.withSpOffset, FrameState.currentSp, ea, eaOff]
      rw [intToBv64_add, BitVec.add_assoc]
      congr 1
      simp only [intToBv64, BitVec.ofInt_toInt]
    have hAd : evalMemReadAddr? pc (.ldpSimd .D64 rt1 rt2 addr) rb = some (ea, 16) := by
      rcases hAddr with rfl | rfl <;>
        simp [evalMemReadAddr?, evalAddrModePure, SimdMemSize.bytes, hEaEq]
    have hFin : evalMemReadFinish? pc (.ldpSimd .D64 rt1 rt2 addr) rb bs = some (pc + 4#64, rb') := by
      have hW1 : word64OfBytesLE bs 0 = v1 :=
        word64OfBytesLE_append_leBytes64_zero v1 (leBytes64 v2)
      have hW2 : word64OfBytesLE bs 8 = v2 := by
        dsimp only [bs]
        rw [word64OfBytesLE_append_leBytes64_eight, word64OfBytesLE_leBytes64]
      rcases hAddr with rfl | rfl <;>
        · change some (pc + 4#64,
            (rb.writeVReg128 rt1 ((word64OfBytesLE bs 0).zeroExtend 128)).writeVReg128
              rt2 ((word64OfBytesLE bs 8).zeroExtend 128)) = some (pc + 4#64, rb')
          rw [hW1, hW2]
    have hReach := Reaches.step_evalMemRead (onExit := onExit) (dq := .full) hPcAl hDecWord hSpMem hAd
      (by simp [bs]) hFin
    have hWpStep := wpAtEff_of_reachesEff (reaches_iff_reachesEff_erased.mp hReach)
    let FrameR :=
      l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
      arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
      PreservedMap.interp (arm64L0MachineOpt useTpidr) (fsNew.withSpOffset st.spOffset) sm2 s' ∗
      retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
      freeSlotsRes rb0.sp freeSlots
    have hFramed := Entails.trans (sepConj_mono_left FrameR hWpStep) (wpAtEff_frame FrameR)
    refine Entails.trans
      (Q := (effErased ∗ codeAt pc (leBytes32 word) ∗ regsOwn rb ∗
          PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s) ∗
        (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
         arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
         retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
         freeSlotsRes rb0.sp freeSlots))
      (by sep_perm) ?_
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ hRelBoth)))) ?_
    refine Entails.trans
      (Q := (effErased ∗ codeAt pc (leBytes32 word) ∗ regsOwn rb ∗ ptsTo ea .full bs) ∗ FrameR)
      (by dsimp only [FrameR, ea, bs]; sep_perm) ?_
    refine Entails.trans (Entails.trans hFramed (Entails.of_eq (sepConj_emp _).symm)) ?_
    refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_))
      wpAtEff_bind
    refine Entails.trans (sepConj_elim_right _ _) ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hPc' => ?_
    subst hPc'
    have hSplitBs : ptsTo ea .full bs =
        (ptsTo (rb0.sp + intToBv64 eaOff) .full (leBytes64 v1) ∗
         ptsTo (rb0.sp + intToBv64 (eaOff + 8)) .full (leBytes64 v2)) := by
      have h1 := ptsTo_split_at_eq (base := ea) (dq := .full) (bs := bs) (k := 8)
        (by simp [bs]) (by simp [bs])
      have hLen1 : (leBytes64 v1).length = 8 := by simp
      dsimp only [bs] at h1
      rw [List.take_left' hLen1, List.drop_left' hLen1] at h1
      have hAddr2 : ea + BitVec.ofNat 64 8 = rb0.sp + intToBv64 (eaOff + 8) := by
        dsimp only [ea]; rw [hCompat.1, intToBv64_add eaOff 8, BitVec.add_assoc]; rfl
      have hAddr1 : ea = rb0.sp + intToBv64 eaOff := by dsimp only [ea]; rw [hCompat.1]
      rw [← hAddr1, ← hAddr2]
      exact h1
    have hb1 : ptsTo (rb0.sp + intToBv64 eaOff) .full (leBytes64 v1) ⊢
        |==> ptsToUninit (rb0.sp + intToBv64 eaOff) 8 := by
      simpa using ptsTo_uninit_of_full (rb0.sp + intToBv64 eaOff) (leBytes64 v1)
    have hb2 : ptsTo (rb0.sp + intToBv64 (eaOff + 8)) .full (leBytes64 v2) ⊢
        |==> ptsToUninit (rb0.sp + intToBv64 (eaOff + 8)) 8 := by
      simpa using ptsTo_uninit_of_full (rb0.sp + intToBv64 (eaOff + 8)) (leBytes64 v2)
    have hbPair : ptsTo ea .full bs ⊢
        |==> (ptsToUninit (rb0.sp + intToBv64 eaOff) 8 ∗
              ptsToUninit (rb0.sp + intToBv64 (eaOff + 8)) 8) := by
      rw [hSplitBs]
      exact Entails.trans (sepConj_mono hb1 hb2)
        (Entails.trans (bupd_frame_r _ _)
          (Entails.trans (bupd_mono (bupd_frame_l _ _)) (Entails.of_eq (bupd_trans _))))
    have hMatch' : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc lm2 env s' := by
      intro l v hlu
      have hne2 : l ≠ l2 := by
        intro hEq; subst hEq
        rw [@LocMap.lookup_kill_self Arm64Loc arm64LocDecEq] at hlu; cases hlu
      rw [@LocMap.lookup_kill_ne Arm64Loc arm64LocDecEq _ _ _ hne2] at hlu
      have hne1 : l ≠ l1 := by
        intro hEq; subst hEq
        rw [@LocMap.lookup_kill_self Arm64Loc arm64LocDecEq] at hlu; cases hlu
      rw [@LocMap.lookup_kill_ne Arm64Loc arm64LocDecEq _ _ _ hne1] at hlu
      rw [hReadS'Other l hne1 hne2]
      exact hMatch l v hlu
    have hSp' : s'.sp = (fsNew.withSpOffset st.spOffset).currentSp := by
      have h1 := hReadS'Other .sp (by dsimp only [l1]; intro h; cases h) (by dsimp only [l2]; intro h; cases h)
      simp only [Arm64Loc.readLoc, Val.int.injEq, heq_eq_eq, true_and] at h1
      exact h1.trans hSpEq
    have hTls' : s'.tpidrEl0 = tp := by rw [arm64ApplyRegs_tpidr, hTlsEq]
    have hRetEq : retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s =
        retAddrRes (arm64L0MachineOpt useTpidr) cc (fsNew.withSpOffset st.spOffset) st.retState s' := by
      cases st.retState with
      | spilled _ _ => rfl
      | inReg =>
          cases hSl : cc.callerReturnSlot with
          | true => rfl
          | false =>
              have hX30 := hReadS'Other .x30 (by dsimp only [l1]; intro h; cases h) (by dsimp only [l2]; intro h; cases h)
              simp [retAddrRes, hSl, l0_readLoc, l0_lrLoc, hX30, FrameState.withSpOffset, fsNew, fsZeroHigh64]
    have hState' : arm64StateOwnOpt useTpidr s' = (regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) := by
      simp [arm64StateOwnOpt, s', arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
    refine L0Machine.wpAtEff_bupd_left (arm64L0MachineOpt useTpidr)
      (P' := l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fsNew.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env tr s' ∗
        freeSlotsRes rb0.sp fs') ?_
      (by rw [arm64L0MachineOpt_wpAtEff_eq]; exact hCont fsNew s' hCompat')
    rw [hSt'Eq, hFs'Eq]
    simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase,
      arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure, hState', freeSlotsRes]
    refine Entails.trans
      (Q := ptsTo ea .full bs ∗
        (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
         ((regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗ emp ∗
          PreservedMap.interp (arm64L0MachineOpt useTpidr) (fsNew.withSpOffset st.spOffset) sm2 s' ∗
          retAddrRes (arm64L0MachineOpt useTpidr) cc (fsNew.withSpOffset st.spOffset) st.retState s') ∗
         freeSlotsRes rb0.sp freeSlots))
      (by dsimp only [FrameR]; rw [hRetEq]; sep_perm) ?_
    refine Entails.trans (sepConj_mono_left _ hbPair)
      (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
    refine Entails.trans
      (Q := l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
        ((regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗ emp ∗
          PreservedMap.interp (arm64L0MachineOpt useTpidr) (fsNew.withSpOffset st.spOffset) sm2 s' ∗
          retAddrRes (arm64L0MachineOpt useTpidr) cc (fsNew.withSpOffset st.spOffset) st.retState s') ∗
        ptsToUninit (rb0.sp + intToBv64 eaOff) 8 ∗
        ptsToUninit (rb0.sp + intToBv64 (eaOff + 8)) 8 ∗
        freeSlotsRes rb0.sp freeSlots)
      (by sep_perm) ?_
    refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
    exact pure_sepConj_intro_left ⟨hMatch', hSp', hTls'⟩ Entails.rfl
  | _ => simp [checkArm64AtomLdpD64Reload] at hChk

theorem allocas_nil_of_noLocalAlloca {nextIdx : Nat} {chunks : List FrameChunk}
    {al : List AllocaSlot}
    (hChk : checkFrameChunksAllocasAux nextIdx chunks al = true)
    (hNo : chunks.any (fun | .localAlloca _ _ => true | _ => false) = false) :
    al = [] := by
  induction chunks generalizing nextIdx al with
  | nil =>
      cases al with
      | nil => rfl
      | cons _ _ => simp [checkFrameChunksAllocasAux] at hChk
  | cons c cs ih =>
      cases c with
      | saved => exact ih hChk hNo
      | pad _ => exact ih hChk hNo
      | localAlloca _ _ => simp at hNo

end -- public section

private theorem calleeSavedPreserved_trans {rb0 rb1 rb2 : MachineRegs}
    (h1 : CalleeSavedPreserved rb0 rb1) (h2 : CalleeSavedPreserved rb1 rb2) :
    CalleeSavedPreserved rb0 rb2 := by
  cases h1; cases h2; constructor <;> simp_all

private theorem setWidth5_and_0x1f_local (w : BitVec 32) :
    (w &&& 0x1f#32).setWidth 5 = w.extractLsb' 0 5 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hm : (0x1f#32).getLsbD i = true := by
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_extractLsb',
    hi, hm, Nat.zero_add, decide_true, Bool.true_and, Bool.and_true]

private theorem isStandaloneRelocOffset_of_adrpAdd_none {atom : CodeAtom} {off : Nat}
    {r1 r2 : RelocSite}
    (hRel1 : relocSiteAt atom.relocs off = some r1) (hk1 : r1.kind = .adrpHi21)
    (hRel2 : relocSiteAt atom.relocs (off + 4) = some r2) (hk2 : r2.kind = .addLo12)
    (hNotPair : relaxableAdrpAddAt atom off = none) :
    isStandaloneRelocOffset atom off = true ∧ isStandaloneRelocOffset atom (off + 4) = true := by
  have hGotOff : relaxableGotPairAt atom off = none := by
    unfold relaxableGotPairAt; simp [hRel1, hk1]
  have hTlsOff : relaxableTlsIePairAt atom off = none := by
    unfold relaxableTlsIePairAt; simp [hRel1, hk1]
  have hAdrp4 : relaxableAdrpAddAt atom (off + 4) = none := by
    unfold relaxableAdrpAddAt; simp [hRel2, hk2]
  have hGot4 : relaxableGotPairAt atom (off + 4) = none := by
    unfold relaxableGotPairAt; simp [hRel2, hk2]
  have hTls4 : relaxableTlsIePairAt atom (off + 4) = none := by
    unfold relaxableTlsIePairAt; simp [hRel2, hk2]
  have hPrev : ∀ (_ : 4 ≤ off),
      relaxableAdrpAddAt atom (off - 4) = none ∧
      relaxableGotPairAt atom (off - 4) = none ∧
      relaxableTlsIePairAt atom (off - 4) = none := by
    intro h4
    have hSub4 : off - 4 + 4 = off := by omega
    refine ⟨?_, ?_, ?_⟩
    · unfold relaxableAdrpAddAt
      cases relocSiteAt atom.relocs (off - 4) with
      | none => rfl
      | some r0 =>
          dsimp only; split
          · rfl
          · simp [hSub4, hRel1, hk1]
    · unfold relaxableGotPairAt
      cases relocSiteAt atom.relocs (off - 4) with
      | none => rfl
      | some r0 =>
          dsimp only; split
          · rfl
          · simp [hSub4, hRel1, hk1]
    · unfold relaxableTlsIePairAt
      cases relocSiteAt atom.relocs (off - 4) with
      | none => rfl
      | some r0 =>
          dsimp only; split
          · rfl
          · simp [hSub4, hRel1, hk1]
  constructor
  · unfold isStandaloneRelocOffset
    rw [hNotPair, hGotOff, hTlsOff]
    by_cases h4 : 4 ≤ off
    · rcases hPrev h4 with ⟨ha, hg, ht⟩
      simp [h4, ha, hg, ht]
    · simp [h4]
  · unfold isStandaloneRelocOffset
    have h4 : 4 ≤ off + 4 := by omega
    have hSub : off + 4 - 4 = off := by omega
    rw [hAdrp4, hGot4, hTls4]
    simp [h4, hSub, hNotPair, hGotOff, hTlsOff]

public section

theorem checkArm64AtomAdrpAdd_step
    {useTpidr : Bool}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {hints : Arm64AtomHints}
    {off : Nat} {r1 : RelocSite} {st st' : Arm64StepState} {op : Op}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {fs : FrameState Arm64Loc}
    {env : List Val} {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0)
    (hRel1 : relocSiteAt atom.relocs off = some r1)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend)
    (hSyms : ∀ desc ∈ hints.syms, envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend)
    (hChk : checkArm64AtomAdrpAdd atom cc hints off r1 st op = some st')
    (hCont : ∀ (s' : _root_.Arm64.State) (env' : List Val) (tr' : List (AsmCore.Effect RegWidth)),
      (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        k env') ⊢
      WpAtEff (fun out _ => onExit out) ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 8#64) cont) :
    (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      wpOp arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
        op env k) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) cont := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  -- Unpack `checkArm64AtomAdrpAdd`
  unfold checkArm64AtomAdrpAdd at hChk
  split at hChk
  · cases hChk
  · cases hRel2 : relocSiteAt atom.relocs (off + 4) with
    | none => rw [hRel2] at hChk; cases hChk
    | some r2 =>
      rw [hRel2] at hChk
      dsimp only at hChk
      split at hChk
      · rename_i hHdrs
        simp only [Bool.and_eq_true, beq_iff_eq, isAdrpWord, isAddImm64Word] at hHdrs
        rcases hHdrs with ⟨⟨⟨⟨⟨hk1, hk2⟩, hTgtEq⟩, hAddEq⟩, hw0⟩, hw1⟩
        let w0 := word32OfBytesLE atom.bytes off
        let w1 := word32OfBytesLE atom.bytes (off + 4)
        let rd1 := Reg.fromZRBits (w0.extractLsb' 0 5)
        let rd2 := Reg.fromSPBits (w1.extractLsb' 0 5)
        let rn2 := Reg.fromSPBits (w1.extractLsb' 5 5)
        cases hPairChk : checkArm64AdrpAddPairReloc cc
            (.adr true rd1 0#64) (.addSubImm .W64 .ADD rd2 rn2 0#12 false) st [op] with
        | none =>
            dsimp only [rd1, rd2, rn2, w0, w1] at hPairChk
            rw [hPairChk] at hChk; cases hChk
        | some res =>
          rcases res with ⟨sym, opAddend, st1⟩
          have hPairChk' : checkArm64AdrpAddPairReloc cc
              (.adr true (Reg.fromZRBits ((word32OfBytesLE atom.bytes off).extractLsb' 0 5)) 0#64)
              (.addSubImm .W64 .ADD (Reg.fromSPBits ((word32OfBytesLE atom.bytes (off + 4)).extractLsb' 0 5))
                (Reg.fromSPBits ((word32OfBytesLE atom.bytes (off + 4)).extractLsb' 5 5)) 0#12 false)
              st [op] = some (sym, opAddend, st1) := hPairChk
          rw [hPairChk'] at hChk
          dsimp only at hChk
          split at hChk
          · rename_i hRefAny
            injection hChk with hStEq; subst hStEq
            let t := pl.resolveTarget r1.target r1.addend
            have hTargetEq : envCtx.symAddr sym + intToBv64 opAddend = t := by
              rw [Bool.or_eq_true] at hRefAny
              rcases hRefAny with hDataAny | hSymAny
              · rw [List.any_eq_true] at hDataAny
                rcases hDataAny with ⟨desc, hDescMem, hDescCond⟩
                simp only [Bool.and_eq_true, beq_iff_eq] at hDescCond
                rcases hDescCond with ⟨⟨⟨hSymEq, hSymAddEq⟩, hDescTgtEq⟩, hDescAddEq⟩
                dsimp only [t, intToBv64]
                rw [← hSymEq, ← hSymAddEq, ← hDescTgtEq, ← hDescAddEq]
                exact hDataRefs desc hDescMem
              · rw [List.any_eq_true] at hSymAny
                rcases hSymAny with ⟨desc, hDescMem, hDescCond⟩
                simp only [Bool.and_eq_true, beq_iff_eq] at hDescCond
                rcases hDescCond with ⟨⟨hSymEq, hDescTgtEq⟩, hDescAddEq⟩
                rw [← hSymEq, hSyms desc hDescMem]
                dsimp only [t, LinkPlacement.resolveTarget]
                rw [hDescTgtEq, ← hDescAddEq, intToBv64, BitVec.ofInt_add, BitVec.add_assoc]
            cases hRelPair : relaxableAdrpAddAt atom off with
            | some p =>
              -- Case 1: relaxable `ADRP Xd + ADD Xd, Xd` (handles BOTH unrelaxed and `ld.lld`-relaxed `NOP + ADR`)
              rcases p with ⟨rdBits, r1'⟩
              have hPairProps : r1' = r1 ∧ rdBits = w0 &&& 0x1f#32 ∧ rdBits = w1 &&& 0x1f#32 := by
                have hp := hRelPair
                unfold relaxableAdrpAddAt at hp
                rw [hRel1] at hp
                simp only [hk1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hRel2] at hp
                split at hp
                · rename_i hcond
                  injection hp with hEqP
                  have hRdEq : (w0 &&& 0x1f#32) = rdBits := congrArg Prod.fst hEqP
                  have hR1Eq : r1 = r1' := congrArg Prod.snd hEqP
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  exact ⟨hR1Eq.symm, hRdEq.symm, hRdEq.symm.trans hcond.1.1.2⟩
                · cases hp
              rcases hPairProps with ⟨rfl, hRdBits0, hRdBits1⟩
              have hIdxEq0 : rdBits.setWidth 5 = w0.extractLsb' 0 5 := by
                rw [hRdBits0]; exact setWidth5_and_0x1f_local w0
              have hIdxEq1 : rdBits.setWidth 5 = w1.extractLsb' 0 5 := by
                rw [hRdBits1]; exact setWidth5_and_0x1f_local w1
              -- Unpack `checkArm64AdrpAddPairReloc` to get `loc1`, `canClobberLoc`, `op = .pure (.symAddr sym opAddend) []`
              have hUnp := hPairChk
              unfold checkArm64AdrpAddPairReloc at hUnp
              dsimp only at hUnp
              split at hUnp
              · cases hLoc1 : arm64GprLoc? rd1 with
                | none => rw [hLoc1] at hUnp; cases hUnp
                | some loc1 =>
                  rw [hLoc1] at hUnp
                  dsimp only at hUnp
                  split at hUnp
                  · cases hUnp
                  · rename_i hClobNot
                    have hClob : canClobberLoc cc st loc1 = true := by
                      simpa using hClobNot
                    cases op with
                    | pure pop pargs =>
                      cases pop with
                      | symAddr sym0 add0 =>
                        cases pargs with
                        | nil =>
                          dsimp only at hUnp
                          cases hGpr2 : checkGprWriteUpdate cc st rd2
                              (@LocMap.kill Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) loc1) 0 with
                          | none => rw [hGpr2] at hUnp; cases hUnp
                          | some lm' =>
                            rw [hGpr2] at hUnp
                            simp only [Option.some.injEq, Prod.mk.injEq] at hUnp
                            rcases hUnp with ⟨hSym0, hAdd0, hSt1Eq⟩
                            subst sym0; subst add0
                            -- `rd1 = rd2 = .gpr (rdBits.setWidth 5)`
                            have hIdxNe31 : rdBits.setWidth 5 ≠ 31#5 := by
                              intro h31
                              have hRd1Xz : rd1 = .xzr := by
                                dsimp only [rd1]; rw [← hIdxEq0, h31]; rfl
                              rw [hRd1Xz] at hLoc1; simp [arm64GprLoc?] at hLoc1
                            have hRd1Eq : rd1 = .gpr (rdBits.setWidth 5) := by
                              dsimp only [rd1]; rw [← hIdxEq0]
                              unfold Reg.fromZRBits
                              simp [beq_false_of_ne hIdxNe31]
                            have hRd2Eq : rd2 = .gpr (rdBits.setWidth 5) := by
                              dsimp only [rd2]; rw [← hIdxEq1]
                              unfold Reg.fromSPBits
                              simp [beq_false_of_ne hIdxNe31]
                            have hLoc2 : arm64GprLoc? rd2 = some loc1 := by
                              rw [hRd2Eq, ← hRd1Eq]; exact hLoc1
                            have hLm'Eq : lm' = @LocMap.set Arm64Loc arm64LocDecEq
                                (@LocMap.kill Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) loc1) loc1 0 := by
                              unfold checkGprWriteUpdate at hGpr2
                              rw [hRd2Eq] at hGpr2
                              have hG : arm64GprLoc? (.gpr (rdBits.setWidth 5)) = some loc1 := by
                                rw [← hRd1Eq]; exact hLoc1
                              simp only [hG, hClob, ↓reduceIte, Option.some.injEq] at hGpr2
                              exact hGpr2.symm
                            -- Unpack `wpOp (.pure (.symAddr sym opAddend) [])`
                            simp only [wpOp, evalCorePureOp]
                            -- Extract `effErased ∗ ctx` from `l1Ctx` and unpack `L1StepRel`
                            have hCtxPair : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢
                                (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗ effErased ∗ ctx) := by
                              haveI : SepPersistent (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx)) :=
                                l1Ctx_pers (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx)
                              have h1 : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢ (effErased ∗ ctx) := by
                                simp only [l1Ctx, v4_sepConj, v4_pers]
                                exact Entails.trans (sepConj_elim_left _ _) (pers_elim _)
                              exact Entails.trans (Entails.of_eq (pers_dup _)) (sepConj_mono_right _ h1)
                            refine Entails.trans (sepConj_mono_left _ hCtxPair) ?_
                            simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn,
                              v4_tlsBase, arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure]
                            refine Entails.trans
                              (Q := ⌜@LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s ∧
                                  s.sp = (fs.withSpOffset st.spOffset).currentSp ∧ s.tpidrEl0 = tp⌝ ∗
                                ((effErased ∗ ctx ∗ regsOwn (MachineRegs.ofState s)) ∗
                                 (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                                  arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
                                  PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                  retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                                  k (.int .w64 (envCtx.symAddr sym + BitVec.ofInt 64 opAddend) :: env))))
                              (by simp only [arm64StateOwnOpt]; sep_perm)
                              (pure_sepConj_elim_left fun ⟨hMatch, hSpEq, hTlsEq⟩ => ?_)
                            let rb' := (MachineRegs.ofState s).writeReg64 (Reg.fromZRBits (rdBits.setWidth 5)) t
                            let s' := arm64ApplyRegs rb' s
                            -- Step both unrelaxed `ADRP+ADD` and relaxed `NOP+ADR` via `step_atom_adrpAdd`
                            have hStepReach : Reaches onExit pc
                                (ctx ∗ regsOwn (MachineRegs.ofState s) ∗ emp)
                                (fun pc' => ⌜pc' = pc + 8#64⌝ ∗ ctx ∗ regsOwn rb') :=
                              step_atom_adrpAdd hCode hRelPair hAlignAtom
                                (Reaches.conseq (by sep_perm)
                                  (fun pc' => by sep_perm)
                                  (Reaches.refl (onExit := onExit) (pc := pc + 8#64) (P := ctx ∗ regsOwn rb')))
                            have hStepWp : (effErased ∗ ctx ∗ regsOwn (MachineRegs.ofState s)) ⊢
                                (arm64L0MachineOpt useTpidr).wpAtEffAt (fun out _ => onExit out) pc (pc + 8#64)
                                  (ctx ∗ regsOwn rb') := by
                              have hEff := reaches_iff_reachesEff_erased.mp hStepReach
                              have hW := wpAtEff_of_reachesEff hEff
                              refine Entails.trans (by sep_perm) hW
                            let FrameR :=
                              l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                              arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
                              PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                              retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s ∗
                              k (.int .w64 (envCtx.symAddr sym + BitVec.ofInt 64 opAddend) :: env)
                            refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt useTpidr) (pc1 := pc + 8#64)
                              (mid := (ctx ∗ regsOwn rb') ∗ FrameR)
                              (L0Machine.wpAtEffAt_frame (arm64L0MachineOpt useTpidr) FrameR hStepWp) ?_
                            -- Rebuild `L1StepRel` for `s'` and `env' = .int .w64 t :: env`
                            have hReadS' : ∀ l : Arm64Loc,
                                Arm64Loc.readLoc s' l =
                                  if l = loc1 then .int .w64 t else Arm64Loc.readLoc s l := by
                              have hG : arm64GprLoc? (.gpr (rdBits.setWidth 5)) = some loc1 := by
                                rw [← hRd1Eq]; exact hLoc1
                              have hIdxLt : (rdBits.setWidth 5).toNat < 31 := by
                                simp only [arm64GprLoc?] at hG; split at hG
                                · assumption
                                · cases hG
                              have hLoc1Val : loc1 = Arm64Loc.x ⟨(rdBits.setWidth 5).toNat, hIdxLt⟩ := by
                                simp only [arm64GprLoc?, hIdxLt, ↓reduceDIte, Option.some.injEq] at hG
                                exact hG.symm
                              have hZr : Reg.fromZRBits (rdBits.setWidth 5) = .gpr (rdBits.setWidth 5) := by
                                unfold Reg.fromZRBits; simp [beq_false_of_ne hIdxNe31]
                              have hRbEq : rb' = MachineRegs.ofState (Arm64Loc.writeLoc s loc1 (.int .w64 t)) := by
                                have h1 := MachineRegs.ofState_writeReg64 s (.gpr (rdBits.setWidth 5)) t
                                rw [hLoc1Val]
                                have hFin : BitVec.ofNat 5 (rdBits.setWidth 5).toNat = rdBits.setWidth 5 := by
                                  apply BitVec.eq_of_toNat_eq; simp
                                have hWriteEq : Arm64Loc.writeLoc s (Arm64Loc.x ⟨(rdBits.setWidth 5).toNat, hIdxLt⟩)
                                    (.int .w64 t) = s.writeReg64 (.gpr (rdBits.setWidth 5)) t := by
                                  dsimp only [Arm64Loc.writeLoc, _root_.Arm64.CpuState.writeReg64, Val.as64]
                                  rw [hFin, beq_false_of_ne hIdxNe31]; rfl
                                rw [hWriteEq, h1]
                                dsimp only [rb']; rw [hZr]
                              intro l
                              dsimp only [s']
                              rw [arm64ApplyRegs_readLoc, hRbEq, Arm64Loc.readMachineRegs_ofState]
                              by_cases hl : l = loc1
                              · subst hl
                                simp only [↓reduceIte]
                                exact Arm64Loc.readLoc_writeLoc_same s l (.int .w64 t) (by rw [hLoc1Val])
                              · simp [hl, Arm64Loc.readLoc_writeLoc_other s (Ne.symm hl)]
                            have hLoc1NeSp : loc1 ≠ .sp := by
                              have hG : arm64GprLoc? (.gpr (rdBits.setWidth 5)) = some loc1 := by
                                rw [← hRd1Eq]; exact hLoc1
                              simp only [arm64GprLoc?] at hG; split at hG
                              · cases hG; intro h; cases h
                              · cases hG
                            have hS'Sp : s'.sp = s.sp := by
                              have h := hReadS' .sp
                              simp only [hLoc1NeSp.symm, ↓reduceIte, Arm64Loc.readLoc] at h
                              injection h
                            have hS'Tls : s'.tpidrEl0 = tp := by
                              rw [arm64ApplyRegs_tpidr, hTlsEq]
                            have hClobParts :
                                @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap loc1 = false ∧
                                @retAddrDisjoint Arm64Loc arm64LocDecEq (some Arm64Loc.x30) cc
                                  st.retState [loc1] = true := by
                              unfold canClobberLoc at hClob
                              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hClob
                              exact hClob
                            have hPmEq : PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s =
                                PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s' := by
                              have hAux : ∀ (pm : PreservedMap Arm64Loc),
                                  @PreservedMap.hasInReg Arm64Loc arm64LocDecEq pm loc1 = false →
                                  PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) pm s =
                                    PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) pm s' := by
                                intro pm hno
                                induction pm with
                                | nil => rfl
                                | cons p rest ih =>
                                  rcases p with ⟨l, sl⟩
                                  simp only [PreservedMap.hasInReg, List.any_cons, Bool.or_eq_false_iff] at hno
                                  simp only [PreservedMap.interp, ih hno.2]
                                  cases sl with
                                  | spilled _ _ => rfl
                                  | inReg =>
                                    have hne : l ≠ loc1 := by
                                      intro heq; subst heq
                                      have h1 := hno.1
                                      simp at h1
                                    simp [PreservedMap.entryRes, arm64L0MachineOpt, hReadS' l, hne]
                              exact hAux st.savedMap hClobParts.1
                            have hRetEq : retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s =
                                retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s' := by
                              simp only [retAddrRes, arm64L0MachineOpt]
                              split
                              · rfl
                              · rename_i hNoCallerSlot
                                cases hst : st.retState with
                                | spilled _ _ => rfl
                                | inReg =>
                                  have hDisj := hClobParts.2
                                  simp only [retAddrDisjoint, hNoCallerSlot, hst, Bool.false_eq_true,
                                    ite_false, List.all_cons, List.all_nil, Bool.and_true] at hDisj
                                  have hne : Arm64Loc.x30 ≠ loc1 :=
                                    Ne.symm (@of_decide_eq_true _ (@instDecidableNot _ (arm64LocDecEq _ _)) hDisj)
                                  simp [hReadS' .x30, hne]
                            have hMatch' : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                                lm' (.int .w64 t :: env) s' := by
                              letI : DecidableEq Arm64Loc := arm64LocDecEq
                              rw [hLm'Eq]
                              intro l v hlk
                              by_cases hl : l = loc1
                              · subst l
                                rw [LocMap.lookup_set_self] at hlk
                                injection hlk with hv; subst hv
                                rw [hReadS' loc1]; simp only [↓reduceIte]; rfl
                              · rw [LocMap.lookup_set_ne _ 0 hl, LocMap.lookup_kill_ne _ hl] at hlk
                                rw [hReadS' l]; simp only [hl, ↓reduceIte]
                                exact LocMap.envMatches_shift_one hMatch l v hlk
                            have hValEq : envCtx.symAddr sym + BitVec.ofInt 64 opAddend = t := hTargetEq
                            have hState' : (regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) = arm64StateOwnOpt useTpidr s' := by
                              simp [arm64StateOwnOpt, s', arm64ApplyRegs_ofState, arm64ApplyRegs_tpidr]
                            have hStepRel' :
                                (arm64StateOwnOpt useTpidr s' ∗
                                 PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s' ∗
                                 retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s') ⊢
                                L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fs.withSpOffset st1.spOffset)
                                  st1.locMap st1.savedMap st1.retState (.int .w64 t :: env) tr s' := by
                              rw [← hSt1Eq]
                              simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn,
                                v4_tlsBase, arm64L0MachineOpt_leakRes_erased, v4_sepConj, v4_pure]
                              refine pure_sepConj_intro_left ⟨hMatch', hS'Sp.trans hSpEq, hS'Tls⟩ ?_
                              sep_perm
                            refine Entails.trans ?_ (by rw [arm64L0MachineOpt_wpAtEff_eq]; exact hCont s' (.int .w64 t :: env) tr)
                            refine Entails.trans
                              (Q := (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                                ((regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0) ∗
                                 PreservedMap.interp (arm64L0MachineOpt useTpidr) (fs.withSpOffset st.spOffset) st.savedMap s ∗
                                 retAddrRes (arm64L0MachineOpt useTpidr) cc (fs.withSpOffset st.spOffset) st.retState s) ∗
                                k (.int .w64 t :: env)) ∗ ctx)
                              (by dsimp only [FrameR]; rw [hValEq]; sep_perm) ?_
                            refine Entails.trans (sepConj_elim_left _ _) ?_
                            rw [hState', hPmEq, hRetEq]
                            exact sepConj_mono_right _ (sepConj_mono_left _ hStepRel')
                        | cons _ _ => simp at hUnp
                      | _ => simp at hUnp
                    | _ => simp at hUnp
              · cases hUnp
            | none =>
              -- Case 2: non-relaxable `ADRP + ADD` (e.g. `rd1 ≠ rd2`) via `codeAtomLoaded_word_singleReloc` + `checkArm64AdrpAddPairReloc_sound`
              have ⟨hStand1, hStand2⟩ := isStandaloneRelocOffset_of_adrpAdd_none hRel1 hk1 hRel2 hk2 hRelPair
              have hPc4 : pc + 4#64 = pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4) := by
                dsimp only [pc]; rw [BitVec.add_assoc]; congr 1
                apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]
              have hCtxExtract : l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ⊢
                  (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                   l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                   arm64ModeCtx .erased ∗
                   CodeAtomLoaded atom pl ∗
                   CodeAtomLoaded atom pl) := by
                haveI : SepPersistent (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx)) :=
                  l1Ctx_pers (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx)
                ipm enter as [hL]
                ipm have [hL, hL2] consuming hL by
                  Entails.of_eq (pers_dup (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx)))
                ipm have [hL, hM] consuming hL by l1Ctx_dup_mode_erased (useTpidr := useTpidr) (ctx := ctx)
                ipm have [hL, hC1] consuming hL by l1Ctx_dup_extract_erased (useTpidr := useTpidr) (ctx := ctx) hCode
                ipm have [hL, hC2] consuming hL by l1Ctx_dup_extract_erased (useTpidr := useTpidr) (ctx := ctx) hCode
                ipm frame!
              refine Entails.trans (sepConj_mono_left _ hCtxExtract) ?_
              refine Entails.trans
                (Q := CodeAtomLoaded atom pl ∗ CodeAtomLoaded atom pl ∗
                  (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                   l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                   arm64ModeCtx .erased ∗
                   L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                     st.locMap st.savedMap st.retState env tr s ∗
                   wpOp arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                     op env k))
                (by sep_perm) ?_
              refine Entails.trans (sepConj_mono
                (codeAtomLoaded_word_singleReloc hRel1 hStand1 hAlignAtom)
                (sepConj_mono_left _ (codeAtomLoaded_word_singleReloc hRel2 hStand2 hAlignAtom))) ?_
              rw [sepExists_sepConj_left]; apply sepExists_elim; intro wElf0
              rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hSingle0, hPcAl0⟩ => ?_
              rw [sepConj_left_comm, sepExists_sepConj_left]; apply sepExists_elim; intro wElf1
              rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hSingle1, hPcAl1⟩ => ?_
              have hSingleComp0 := (singleRelocRealizesWord_iff _ _ _ _ _ _ _).mpr hSingle0
              have hSingleComp1 := (singleRelocRealizesWord_iff _ _ _ _ _ _ _).mpr hSingle1
              simp only [singleRelocRealizesWord, hk1, Bool.and_eq_true, adrpInRangeBV_iff, beq_iff_eq] at hSingleComp0
              rcases hSingleComp0 with ⟨hRange0, hWElf0⟩
              simp only [singleRelocRealizesWord, hk2, beq_iff_eq] at hSingleComp1
              have hT2Eq : pl.resolveTarget r2.target r2.addend = t := by
                dsimp only [t]; rw [← hTgtEq, ← hAddEq]
              rw [hT2Eq] at hSingleComp1
              let insn1Rel : Instr := .adr true rd1 (Arm64.Obj.pageOf t - Arm64.Obj.pageOf pc)
              let insn2Rel : Instr := .addSubImm .W64 .ADD rd2 rn2 (t.extractLsb' 0 12) false
              have hDec0 : _root_.Arm64.decode wElf0 = some insn1Rel := by
                rw [hWElf0]; exact decode_adrpWord hw0 hRange0
              have hDec1 : _root_.Arm64.decode wElf1 = some insn2Rel := by
                rw [hSingleComp1]; exact decode_addLo12Word hw1
              have hDecoded0 : codeAt pc (leBytes32 wElf0) ⊢ arm64DecodedAt pc insn1Rel := by
                unfold arm64DecodedAt
                refine Entails.trans ?_ (sepExists_intro _ wElf0)
                exact pure_sepConj_intro_left ⟨hPcAl0, hDec0, fun h => by dsimp only [insn1Rel] at h; cases h⟩ Entails.rfl
              have hDecoded1 : codeAt (pc + 4#64) (leBytes32 wElf1) ⊢ arm64DecodedAt (pc + 4#64) insn2Rel := by
                unfold arm64DecodedAt
                refine Entails.trans ?_ (sepExists_intro _ wElf1)
                exact pure_sepConj_intro_left ⟨by rw [hPc4]; exact hPcAl1, hDec1, fun h => by dsimp only [insn2Rel] at h; cases h⟩ Entails.rfl
              have hPairChkRel : checkArm64AdrpAddPairReloc cc insn1Rel insn2Rel st [op] = some (sym, opAddend, st1) :=
                hPairChk
              have hRelocEq : ∀ rd1' immPage' rd2' rn2' imm12',
                  insn1Rel = .adr true rd1' immPage' →
                  insn2Rel = .addSubImm .W64 .ADD rd2' rn2' imm12' false →
                  envCtx.symAddr sym + intToBv64 opAddend =
                    (pc &&& 0xfffffffffffff000#64) + immPage' + imm12'.zeroExtend 64 := by
                intro rd1' immPage' rd2' rn2' imm12' h1 h2
                injection h1 with _ _ hImmP
                injection h2 with _ _ _ _ hImm12 _
                rw [← hImmP, ← hImm12, hTargetEq]
                have hPagePc : (pc &&& 0xfffffffffffff000#64) = Arm64.Obj.pageOf pc := rfl
                have hCancel : Arm64.Obj.pageOf pc + (Arm64.Obj.pageOf t - Arm64.Obj.pageOf pc) =
                    Arm64.Obj.pageOf t := by bv_omega
                rw [hPagePc, hCancel, lo12_zeroExtend_extractLsb']
                exact (AtomSep.Pure.pageOf_add_lo12Of t).symm
              have hSim := checkArm64AdrpAddPairReloc_soundOpt useTpidr .erased (effErased ∗ ctx) cc pc
                insn1Rel insn2Rel st st1 [op] sym opAddend hPairChkRel
                envCtx { tlsBase := tp } fs (fun out _ => onExit out) env tr s k hRelocEq
              refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt useTpidr) (pc1 := pc + 8#64)
                (mid := (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val,
                  ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                  L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc
                    { fs with spOffset := st1.spOffset }
                    st1.locMap st1.savedMap st1.retState env' tr' s' ∗ k env') ∗
                  l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx)) ?_ ?_
              · refine Entails.trans ?_ (L0Machine.wpAtEffAt_frame (arm64L0MachineOpt useTpidr) _ hSim)
                rw [← hPc4]
                refine Entails.trans
                  (Q := (l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx) ∗
                    arm64ModeCtx .erased ∗
                    codeAt pc (leBytes32 wElf0) ∗
                    codeAt (pc + 4#64) (leBytes32 wElf1) ∗
                    L1StepRel (arm64L0MachineOpt useTpidr) .erased { tlsBase := tp } cc { fs with spOffset := st.spOffset }
                      st.locMap st.savedMap st.retState env tr s ∗
                    wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                      [op] env k) ∗
                    l1Ctx (arm64L0MachineOpt useTpidr) .erased (effErased ∗ ctx))
                  (by simp only [wpOps, FrameState.withSpOffset]; sep_perm) ?_
                exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
                  (sepConj_mono hDecoded0 (sepConj_mono_left _ hDecoded1))))
              · simp only [sepExists_sepConj_left]
                apply sepExists_elim; intro s'
                apply sepExists_elim; intro env'
                apply sepExists_elim; intro tr'
                refine Entails.trans ?_ (by rw [arm64L0MachineOpt_wpAtEff_eq]; exact hCont s' env' tr')
                simp only [FrameState.withSpOffset]; sep_perm
          · cases hChk
      · cases hChk

end -- public section

private theorem arm64TyEq_sound {a b : Ty} (h : arm64TyEq a b = true) : a = b := by
  cases a <;> cases b <;> simp [arm64TyEq] at h ⊢
  rename_i w1 w2
  cases w1 <;> cases w2 <;> simp at h ⊢

public section

theorem checkArm64AtomUndefLocs_sound
    {useTpidr : Bool} {svcNoTpidr : Bool}
    (cc : CallConv Arm64Loc) (ctx : SepProp)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (k : List Val → SepProp) (F Q : SepProp) :
    ∀ (ls : List Arm64Loc) (st st' : Arm64StepState) (ops ops' : List Op)
      (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State),
      checkArm64AtomUndefLocs cc ls st ops = some (st', ops') →
      (∀ env',
        (l1Ctx (arm64L0MachineOpt useTpidr) .erased ctx ∗
          L1StepRel (arm64L0MachineOpt useTpidr) .erased cfg cc (fs.withSpOffset st'.spOffset)
            st'.locMap st'.savedMap st'.retState env' tr s ∗
          F ∗
          wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx cfg fs.ab onExit ops' env' k) ⊢ Q) →
      (l1Ctx (arm64L0MachineOpt useTpidr) .erased ctx ∗
        L1StepRel (arm64L0MachineOpt useTpidr) .erased cfg cc (fs.withSpOffset st.spOffset)
          st.locMap st.savedMap st.retState env tr s ∗
        F ∗
        wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx cfg fs.ab onExit ops env k) ⊢ Q := by
  intro ls
  induction ls with
  | nil =>
      intro st st' ops ops' env tr s hChk hCont
      simp only [checkArm64AtomUndefLocs, Option.some.injEq, Prod.mk.injEq] at hChk
      rcases hChk with ⟨rfl, rfl⟩
      exact hCont env
  | cons l rest ih =>
      intro st st' ops ops' env tr s hChk hCont
      cases ops with
      | nil => simp [checkArm64AtomUndefLocs] at hChk
      | cons op remOps =>
          cases op with
          | undef ty =>
              simp only [checkArm64AtomUndefLocs] at hChk
              split at hChk
              · rename_i hCond
                simp only [Bool.and_eq_true] at hCond
                have hTy : (arm64L0MachineOpt useTpidr).locTy l = ty := (arm64TyEq_sound hCond.1).symm
                let st1 : Arm64StepState :=
                  { st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) l 0 }
                have hStep :
                    (l1Ctx (arm64L0MachineOpt useTpidr) .erased ctx ∗
                      L1StepRel (arm64L0MachineOpt useTpidr) .erased cfg cc (fs.withSpOffset st.spOffset)
                        st.locMap st.savedMap st.retState env tr s ∗
                      wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx cfg fs.ab onExit (.undef ty :: remOps) env k) ⊢
                    (F -∗ Q) := by
                  refine sim_readUntracked (arm64L0MachineOpt useTpidr) .erased ctx envCtx cfg cc
                    (fs.withSpOffset st.spOffset) onExit st.locMap st.savedMap st.retState
                    env tr s l ty hTy []
                    (fun env' => wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx cfg fs.ab onExit remOps env' k)
                    (F -∗ Q) ?_
                  refine sepImp_intro ?_
                  refine Entails.trans ?_
                    (ih st1 st' remOps ops' ((arm64L0MachineOpt useTpidr).readLoc s l :: env) tr s hChk hCont)
                  dsimp only [st1, wpOps, v4_sepConj]
                  sep_perm
                refine Entails.trans
                  (Q := (l1Ctx (arm64L0MachineOpt useTpidr) .erased ctx ∗
                    L1StepRel (arm64L0MachineOpt useTpidr) .erased cfg cc (fs.withSpOffset st.spOffset)
                      st.locMap st.savedMap st.retState env tr s ∗
                    wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx cfg fs.ab onExit (.undef ty :: remOps) env k) ∗ F)
                  (by sep_perm) ?_
                exact Entails.trans (sepConj_mono_left F hStep) (sepImp_mp _ _)
              · cases hChk
          | _ => simp [checkArm64AtomUndefLocs] at hChk

theorem checkArm64AtomUndefLocs_ops_sub (cc : CallConv Arm64Loc) :
    ∀ (ls : List Arm64Loc) (st st' : Arm64StepState) (ops ops' : List Op),
      checkArm64AtomUndefLocs cc ls st ops = some (st', ops') →
      ∀ o ∈ ops', o ∈ ops
  | [], _, _, _, _, h, o, ho => by
      simp only [checkArm64AtomUndefLocs, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩; exact ho
  | _ :: _, _, _, [], _, h, _, _ => by simp [checkArm64AtomUndefLocs] at h
  | l :: ls, st, st', op :: rest, ops', h, o, ho => by
      cases op with
      | undef ty =>
          simp only [checkArm64AtomUndefLocs] at h
          split at h
          · exact List.mem_cons_of_mem _ (checkArm64AtomUndefLocs_ops_sub cc ls _ st' rest ops' h o ho)
          · cases h
      | _ => simp [checkArm64AtomUndefLocs] at h

/-- Soundness of `checkArm64AtomMovkUndef` for `arm64L0MachineOpt useTpidr`:
    consumes the leading `Op.undef` on the untracked destination register via
    `checkArm64AtomUndefLocs_sound`, then steps the `MOVK` instruction via
    `checkArm64Insn_soundOpt`. -/
public theorem checkArm64AtomMovkUndef_soundOpt
    (useTpidr : Bool) (ctx : SepProp) (cc : CallConv Arm64Loc) (pc : BitVec 64)
    (insn : Instr) (st st' : Arm64StepState) (remOps ops2 : List Op)
    (hChk : checkArm64AtomMovkUndef cc insn st remOps = some (st', ops2))
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (k : List Val → SepProp) :
    (l1Ctx (arm64L0MachineOpt useTpidr) .erased ctx ∗
      arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗
      L1StepRel (arm64L0MachineOpt useTpidr) .erased cfg cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch .erased envCtx cfg fs.ab onExit remOps env k) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
        (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          L1StepRel (arm64L0MachineOpt useTpidr) .erased cfg cc { fs with spOffset := st'.spOffset }
            st'.locMap st'.savedMap st'.retState env' tr' s' ∗
          wpOps arm64V4Arch .erased envCtx cfg fs.ab onExit ops2 env' k) := by
  cases insn with
  | moveWide w op rd imm16 hw =>
      cases op with
      | MOVK =>
          unfold checkArm64AtomMovkUndef at hChk
          cases hReg : Arm64Loc.ofReg? rd with
          | none => simp only [hReg] at hChk; cases hChk
          | some l =>
              simp only [hReg] at hChk
              cases hUndef : checkArm64AtomUndefLocs cc [l] st remOps with
              | none => simp only [hUndef] at hChk; cases hChk
              | some uRes =>
                  rcases uRes with ⟨st1, opsU⟩
                  simp only [hUndef] at hChk
                  cases hMSplit : findArm64InsnSplit .erased cc 0#64 (.moveWide w .MOVK rd imm16 hw) st1 opsU with
                  | none => simp only [hMSplit] at hChk; cases hChk
                  | some mRes =>
                      rcases mRes with ⟨stM, ops1, ops2'⟩
                      simp only [hMSplit, Option.some.injEq, Prod.mk.injEq] at hChk
                      rcases hChk with ⟨rfl, rfl⟩
                      have ⟨hInsn0, hApp⟩ := findArm64InsnSplit_sound .erased cc 0#64
                        (.moveWide w .MOVK rd imm16 hw) st1 stM opsU ops1 ops2' hMSplit
                      have hInsnPc : checkArm64Insn .erased cc pc
                          (.moveWide w .MOVK rd imm16 hw) st1 ops1 = some stM := by
                        rw [← checkArm64Insn_pcIrrel .erased cc pc
                          (.moveWide w .MOVK rd imm16 hw) st1 ops1 rfl]
                        exact hInsn0
                      have hUndefStep := checkArm64AtomUndefLocs_sound (useTpidr := useTpidr) (svcNoTpidr := false)
                        cc ctx envCtx cfg fs onExit k
                        (arm64ModeCtx .erased ∗ arm64DecodedAt pc (.moveWide w .MOVK rd imm16 hw))
                        ((arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
                          (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                            L1StepRel (arm64L0MachineOpt useTpidr) .erased cfg cc { fs with spOffset := stM.spOffset }
                              stM.locMap stM.savedMap stM.retState env' tr' s' ∗
                            wpOps arm64V4Arch .erased envCtx cfg fs.ab onExit ops2' env' k))
                        [l] st st1 remOps opsU env tr s hUndef (fun envU => by
                          have hSimInsn := checkArm64Insn_soundOpt useTpidr .erased ctx cc
                            pc (.moveWide w .MOVK rd imm16 hw) st1 stM ops1
                            hInsnPc (fun _ => rfl) (fun h => by cases h)
                            envCtx cfg fs onExit envU tr s
                            (fun env' => wpOps arm64V4Arch .erased envCtx cfg fs.ab onExit ops2' env' k)
                          have hWpEq :
                              wpOps arm64V4Arch .erased envCtx cfg fs.ab onExit opsU envU k =
                              wpOps arm64V4Arch .erased envCtx cfg fs.ab onExit ops1 envU
                                (fun env' => wpOps arm64V4Arch .erased envCtx cfg fs.ab onExit ops2' env' k) := by
                            rw [← hApp]
                            exact wpOps_append arm64V4Arch .erased envCtx cfg fs.ab onExit ops1 ops2' envU k
                          have hWpEnt :
                              wpOps arm64V4Arch .erased envCtx cfg fs.ab onExit opsU envU k ⊢
                              wpOps arm64V4Arch .erased envCtx cfg fs.ab onExit ops1 envU
                                (fun env' => wpOps arm64V4Arch .erased envCtx cfg fs.ab onExit ops2' env' k) := by
                            rw [hWpEq]; exact Entails.rfl
                          refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
                            (sepConj_mono_right _ hWpEnt))) ?_
                          refine Entails.trans ?_ hSimInsn
                          sep_perm)
                      refine Entails.trans ?_ hUndefStep
                      sep_perm
      | MOVZ | MOVN => simp [checkArm64AtomMovkUndef] at hChk
  | _ => simp [checkArm64AtomMovkUndef] at hChk

/-- Specialization of `checkArm64AtomMovkUndef_soundOpt` to `arm64L0Machine`. -/
public theorem checkArm64AtomMovkUndef_sound
    (ctx : SepProp) (cc : CallConv Arm64Loc) (pc : BitVec 64)
    (insn : Instr) (st st' : Arm64StepState) (remOps ops2 : List Op)
    (hChk : checkArm64AtomMovkUndef cc insn st remOps = some (st', ops2))
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (k : List Val → SepProp) :
    (l1Ctx arm64L0Machine .erased ctx ∗
      arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗
      L1StepRel arm64L0Machine .erased cfg cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch .erased envCtx cfg fs.ab onExit remOps env k) ⊢
      arm64L0Machine.wpAtEffAt onExit pc (pc + 4#64)
        (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          L1StepRel arm64L0Machine .erased cfg cc { fs with spOffset := st'.spOffset }
            st'.locMap st'.savedMap st'.retState env' tr' s' ∗
          wpOps arm64V4Arch .erased envCtx cfg fs.ab onExit ops2 env' k) :=
  checkArm64AtomMovkUndef_soundOpt true ctx cc pc insn st st' remOps ops2 hChk
    envCtx cfg fs onExit env tr s k

end -- public section

end ProofLib.Arm64.V4
