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
# `Arm64AtomBridge.StepD64Mixed`

Internal step soundness lemmas for `SelfAdr`, `MixedStep`, `D64` prologue/epilogue, and block-level effect helpers.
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

theorem selfAtomSym_eq_atomAddr {atom : CodeAtom} {pl : LinkPlacement}
    {hints : Arm64AtomHints} {envCtx : Arm64EnvCtx} {sym : SymId}
    (hAny : hints.dataRefs.any (fun d =>
      (d.sym == sym) && (d.target == .atom atom.id 0) && (d.addend == d.symAddend)) = true)
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend) :
    envCtx.symAddr sym = pl.atomAddr atom.id := by
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hAny
  rcases hAny with ⟨desc, hMem, ⟨hSymEq, hTgtEq⟩, hAddEq⟩
  have hRef := hDataRefs desc hMem
  rw [hSymEq, hTgtEq, hAddEq] at hRef
  simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase] at hRef
  bv_omega

theorem checkArm64AtomSelfAdr_step
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {hints : Arm64AtomHints}
    {off : Nat} {rd : Reg} {offset : BitVec 64}
    {st st' : Arm64StepState} {sym : SymId} {symAddend : Int}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64}
    {fs : FrameState Arm64Loc} {env : List Val}
    {tr : List (AsmCore.Effect RegWidth)} {s : _root_.Arm64.State}
    {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hCodeAt : ctx ⊢ arm64DecodedAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (.adr false rd offset))
    (hChk : checkArm64AtomSelfAdr atom cc hints off (.adr false rd offset) st
      (.pure (.symAddr sym symAddend) []) = some st')
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend)
    (hCont : ∀ (s' : _root_.Arm64.State) (env' : List Val),
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr s' ∗
        k env') ⊢
      WpAtEff (fun out _ => onExit out) ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64) cont) :
    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      wpOp arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
        (.pure (.symAddr sym symAddend) []) env k) ⊢
    WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 off) cont := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  simp only [checkArm64AtomSelfAdr] at hChk
  split at hChk
  · rename_i hOffEq
    rw [beq_iff_eq] at hOffEq
    split at hChk
    · rename_i hAny
      cases hGpr : arm64GprLoc? rd with
      | none => simp only [hGpr] at hChk; cases hChk
      | some loc =>
        simp only [hGpr] at hChk
        cases hClob : canClobberLoc cc st loc with
        | false => simp only [hClob] at hChk; cases hChk
        | true =>
          simp only [hClob, ↓reduceIte, Option.some.injEq] at hChk
          have hSymEq : envCtx.symAddr sym = pl.atomAddr atom.id := selfAtomSym_eq_atomAddr hAny hDataRefs
          have hAddrEq : envCtx.symAddr sym + BitVec.ofInt 64 symAddend = pc + offset := by
            rw [hSymEq, hOffEq]; dsimp only [pc]; bv_omega
          let targetAddr := pc + offset
          have hEvalAdr : evalPureInstr? pc (.adr false rd offset) (MachineRegs.ofState s) =
              some (pc + 4#64, (MachineRegs.ofState s).writeReg64 rd targetAddr) := rfl
          have hWpStep : (effErased ∗ ctx ∗ regsOwn (MachineRegs.ofState s)) ⊢
              WpAtEff (fun out _ => onExit out) pc
                (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn ((MachineRegs.ofState s).writeReg64 rd targetAddr)) :=
            Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hCodeAt))
              (arm64_step_decoded_pure_noTpidr_wp hEvalAdr)
          simp only [wpOp, evalCorePureOp]
          have hSymArch : arm64V4Arch.symAddr envCtx sym = envCtx.symAddr sym := rfl
          rw [hSymArch, hAddrEq]
          exact l1StepRelFalse_writeGpr_step (tp := tp)
            (pc := pc) (nextPc := pc + 4#64) (prefixVals := []) hGpr hClob hWpStep
            (fun s' => by subst hChk; exact hCont s' (Val.int .w64 targetAddr :: env))
    · cases hChk
  · cases hChk

theorem insnUsesTpidr_false_of_checkArm64Term {cc : CallConv Arm64Loc}
    {mcfg : MachCFG Instr} {entryLocs : BlockId → LocMap Arm64Loc}
    {blkSpOff : BlockId → Int} {blkSaved : BlockId → PreservedMap Arm64Loc}
    {blkRetState : BlockId → SavedLocState} {pc : BitVec 64} {insn : Instr}
    {st : Arm64StepState} {remOps : List Op} {term : Term}
    (hNe : term ≠ .unreachable)
    (h : checkArm64Term cc mcfg entryLocs blkSpOff blkSaved blkRetState pc insn st remOps term = true) :
    insnUsesTpidr insn = false := by
  cases term with
  | unreachable => exact absurd rfl hNe
  | _ => cases insn <;> simp [checkArm64Term, insnUsesTpidr] at h ⊢

theorem arm64_step_mrs_tpidr_xzr_wp
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {pc : BitVec 64} {rt : Reg} {rb : MachineRegs}
    (hz : arm64IsZr rt = true) :
    (effErased ∗ arm64DecodedAt pc (.sysReg true 0x5e82#15 rt) ∗ regsOwn rb) ⊢
      WpAtEff (fun out _ => onExit out) pc (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn rb) := by
  refine Entails.trans (Q := effErased ∗ (arm64DecodedAt pc (.sysReg true 0x5e82#15 rt) ∗ regsOwn rb))
    (by sep_perm) ?_
  refine wpAtEff_elim_tpidr_discarded fun tp0 => ?_
  have hWr : rb.writeReg64 rt tp0 = rb :=
    arm64_writeReg64_isZr_eq rb hz tp0
  have hStep := arm64_step_mrs_tpidr_dfrac_wp (onExit := onExit) (pc := pc) (rt := rt)
    (dqTp := .discarded) (tp := tp0) (rb := rb)
  rw [hWr] at hStep
  exact Entails.trans (by sep_perm) (Entails.trans hStep (wpAtEff_mono fun _ => by sep_perm))

end -- public section

private theorem matchArm64OpsPrefix_ops_sub {expected ops rest : List Op}
    (h : matchArm64OpsPrefix expected ops = some rest) : ∀ o ∈ rest, o ∈ ops := by
  induction expected generalizing ops with
  | nil => simp [matchArm64OpsPrefix] at h; subst h; exact fun _ ho => ho
  | cons e es ih =>
      cases ops with
      | nil => simp [matchArm64OpsPrefix] at h
      | cons o os =>
          simp only [matchArm64OpsPrefix] at h
          split at h
          · exact fun x hx => List.mem_cons_of_mem _ (ih h x hx)
          · cases h

private theorem checkArm64MixedStpHalf_ops_sub {cc : CallConv Arm64Loc} {localBaseOff : Int}
    {rtSaved rtLocal : _root_.Arm64.Reg} {savedEaOff localEaOff newSpOff : Int} {isPre : Bool}
    {st st' : Arm64StepState} {savedEaOff' : Int} {remOps opsRest : List Op}
    (h : checkArm64MixedStpHalf cc localBaseOff rtSaved rtLocal savedEaOff localEaOff newSpOff isPre st remOps =
      some (savedEaOff', st', opsRest)) : ∀ o ∈ opsRest, o ∈ remOps := by
  unfold checkArm64MixedStpHalf at h
  cases h1 : spillSingleReg cc rtSaved savedEaOff st with
  | none => simp [h1] at h
  | some st1 =>
      simp only [h1] at h
      cases h2 : lookupRegOps (LocMap.shift st.locMap 1) rtLocal with
      | none => simp [h2] at h
      | some p =>
          rcases p with ⟨vOps, kv, vVar⟩
          simp only [h2] at h
          generalize hPref : matchArm64OpsPrefix
            ([.pure (.allocaAddr 0 (localEaOff - localBaseOff)) []] ++ vOps ++ [.store .w64 kv vVar]) remOps = m at h
          cases m with
          | none => cases h
          | some opsR =>
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨_, _, rfl⟩
              exact matchArm64OpsPrefix_ops_sub hPref

private theorem checkArm64MixedStpAddr_ops_sub {cc : CallConv Arm64Loc} {localBaseOff : Int}
    {rt1 rt2 : _root_.Arm64.Reg} {st st' : Arm64StepState} {savedEaOff : Int}
    {remOps opsRest : List Op} :
    ∀ (ai : Option (Int × Int × Bool)),
      (match ai with
      | none => none
      | some (eaOff, newSpOff, isPre) =>
          if isPre && @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp then none
          else
            match checkArm64MixedStpHalf cc localBaseOff rt1 rt2 eaOff (eaOff + 8) newSpOff isPre st remOps with
            | some res => some res
            | none => checkArm64MixedStpHalf cc localBaseOff rt2 rt1 (eaOff + 8) eaOff newSpOff isPre st remOps) =
        some (savedEaOff, st', opsRest) →
      ∀ o ∈ opsRest, o ∈ remOps
  | none, h => by cases h
  | some (eaOff, newSpOff, isPre), h => by
      dsimp only at h
      split at h
      · cases h
      · cases hHalf : checkArm64MixedStpHalf cc localBaseOff rt1 rt2 eaOff (eaOff + 8) newSpOff isPre st remOps with
        | some res =>
            simp only [hHalf, Option.some.injEq] at h; subst h
            exact checkArm64MixedStpHalf_ops_sub hHalf
        | none =>
            simp only [hHalf] at h
            exact checkArm64MixedStpHalf_ops_sub h

private theorem checkArm64MixedStpSpill_ops_sub {cc : CallConv Arm64Loc} {localBaseOff : Int}
    {insn : Instr} {st st' : Arm64StepState} {savedEaOff : Int} {remOps opsRest : List Op}
    (h : checkArm64MixedStpSpill cc localBaseOff insn st remOps = some (savedEaOff, st', opsRest)) :
    ∀ o ∈ opsRest, o ∈ remOps := by
  unfold checkArm64MixedStpSpill at h
  split at h
  · cases h
  · cases insn with
    | stp w rt1 rt2 addr =>
        cases w with
        | W32 => simp at h
        | W64 => exact checkArm64MixedStpAddr_ops_sub _ h
    | _ => simp at h

private theorem checkArm64MixedLdpHalf_ops_sub {cc : CallConv Arm64Loc} {localBaseOff : Int}
    {rtSaved rtLocal : _root_.Arm64.Reg} {savedEaOff localEaOff newSpOff : Int} {isPost : Bool}
    {st st' : Arm64StepState} {savedEaOff' : Int} {remOps opsRest : List Op}
    (h : checkArm64MixedLdpHalf cc localBaseOff rtSaved rtLocal savedEaOff localEaOff newSpOff isPost st remOps =
      some (savedEaOff', st', opsRest)) : ∀ o ∈ opsRest, o ∈ remOps := by
  unfold checkArm64MixedLdpHalf at h
  cases hGpr : arm64GprLoc? rtSaved with
  | none => simp [hGpr] at h
  | some lSaved =>
      simp only [hGpr] at h
      split at h
      · cases h
      · cases hRel : reloadSingleReg cc rtSaved savedEaOff st with
        | none => simp [hRel] at h
        | some st1 =>
            simp only [hRel] at h
            generalize hPref : matchArm64OpsPrefix
              [.pure (.allocaAddr 0 (localEaOff - localBaseOff)) [], .load .w64 0] remOps = m at h
            cases m with
            | none => cases h
            | some opsR =>
                dsimp only at h
                generalize hWr : checkGprWriteUpdate cc st rtLocal
                  (if isPost then @LocMap.kill Arm64Loc arm64LocDecEq
                    (@LocMap.kill Arm64Loc arm64LocDecEq (LocMap.shift st1.locMap 2) lSaved) .sp
                   else @LocMap.kill Arm64Loc arm64LocDecEq (LocMap.shift st1.locMap 2) lSaved) 0 = wr at h
                cases wr with
                | none => cases h
                | some lm3 =>
                    simp only [Option.some.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨_, _, rfl⟩
                    exact matchArm64OpsPrefix_ops_sub hPref

private theorem checkArm64MixedLdpAddr_ops_sub {cc : CallConv Arm64Loc} {localBaseOff : Int}
    {rt1 rt2 : _root_.Arm64.Reg} {st st' : Arm64StepState} {savedEaOff : Int}
    {remOps opsRest : List Op} :
    ∀ (ai : Option (Int × Int × Bool)),
      (match ai with
      | none => none
      | some (eaOff, newSpOff, isPost) =>
          if isPost && @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap .sp then none
          else
            match checkArm64MixedLdpHalf cc localBaseOff rt1 rt2 eaOff (eaOff + 8) newSpOff isPost st remOps with
            | some res => some res
            | none => checkArm64MixedLdpHalf cc localBaseOff rt2 rt1 (eaOff + 8) eaOff newSpOff isPost st remOps) =
        some (savedEaOff, st', opsRest) →
      ∀ o ∈ opsRest, o ∈ remOps
  | none, h => by cases h
  | some (eaOff, newSpOff, isPost), h => by
      dsimp only at h
      split at h
      · cases h
      · cases hHalf : checkArm64MixedLdpHalf cc localBaseOff rt1 rt2 eaOff (eaOff + 8) newSpOff isPost st remOps with
        | some res =>
            simp only [hHalf, Option.some.injEq] at h; subst h
            exact checkArm64MixedLdpHalf_ops_sub hHalf
        | none =>
            simp only [hHalf] at h
            exact checkArm64MixedLdpHalf_ops_sub h

private theorem checkArm64MixedLdpReload_ops_sub {cc : CallConv Arm64Loc} {localBaseOff : Int}
    {insn : Instr} {st st' : Arm64StepState} {savedEaOff : Int} {remOps opsRest : List Op}
    (h : checkArm64MixedLdpReload cc localBaseOff insn st remOps = some (savedEaOff, st', opsRest)) :
    ∀ o ∈ opsRest, o ∈ remOps := by
  unfold checkArm64MixedLdpReload at h
  split at h
  · cases h
  · cases insn with
    | ldp w signed rt1 rt2 addr =>
        cases w with
        | W32 => simp at h
        | W64 =>
            cases signed with
            | true => simp at h
            | false =>
                dsimp only at h
                split at h
                · cases h
                · exact checkArm64MixedLdpAddr_ops_sub _ h
    | _ => simp at h

public section

theorem checkArm64AtomMixedStep_ops_sub {cc : CallConv Arm64Loc} {localBaseOff : Int}
    {insn : Instr} {st st' : Arm64StepState} {freeSlots fs' : List Int} {remOps opsRest : List Op}
    (h : checkArm64AtomMixedStep cc (some localBaseOff) insn st freeSlots remOps = some (st', fs', opsRest)) :
    ∀ o ∈ opsRest, o ∈ remOps := by
  unfold checkArm64AtomMixedStep at h
  cases hStp : checkArm64MixedStpSpill cc localBaseOff insn st remOps with
  | some p =>
      rcases p with ⟨savedEaOff, st1, ops1⟩
      simp only [Option.bind_some, hStp] at h
      cases hRem : removeSlot? savedEaOff freeSlots with
      | none => simp only [hRem] at h; cases h
      | some fs1 =>
          simp only [hRem, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, _, hOps⟩
          subst hOps
          exact checkArm64MixedStpSpill_ops_sub hStp
  | none =>
      simp only [Option.bind_some, hStp] at h
      cases hLdp : checkArm64MixedLdpReload cc localBaseOff insn st remOps with
      | none => simp only [hLdp] at h; cases h
      | some p =>
          rcases p with ⟨savedEaOff, st1, ops1⟩
          simp only [hLdp, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, _, hOps⟩
          subst hOps
          exact checkArm64MixedLdpReload_ops_sub hLdp

theorem checkArm64AtomMixedStep_step
    {exactPres : Bool} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {localBaseOff : Int} {pc : BitVec 64} {insn : Instr}
    {st st' : Arm64StepState} {freeSlots fs' : List Int} {remOps opsRest : List Op}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {rb0 : MachineRegs} {ab : AllocaId → BitVec 64}
    {fs : FrameState Arm64Loc} {env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} {F : SepProp} {k : List Val → SepProp} {cont : BitVec 64 → SepProp}
    (hSp0Al : rb0.sp.toNat % 16 = 0)
    (hAb0 : ab 0 = rb0.sp + intToBv64 localBaseOff)
    (hCompat : FsCompatOpt exactPres rb0 ab fs)
    (hCodeAt : ctx ⊢ arm64DecodedAt pc insn)
    (hMixChk : checkArm64AtomMixedStep cc (some localBaseOff) insn st freeSlots remOps = some (st', fs', opsRest))
    (hCont : ∀ (s' : _root_.Arm64.State) (env' : List Val) (tr' : List (AsmCore.Effect RegWidth)),
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        freeSlotsRes rb0.sp fs' ∗
        F ∗
        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
          opsRest env' k) ⊢
      WpAtEff (fun out _ => onExit out) (pc + 4#64) cont) :
    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      freeSlotsRes rb0.sp freeSlots ∗
      F ∗
      wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
        remOps env k) ⊢
    WpAtEff (fun out _ => onExit out) pc cont := by
  unfold checkArm64AtomMixedStep at hMixChk
  have hSpEntry : fs.entrySp = rb0.sp := fsCompatOpt_entrySp hCompat
  have hAbEq : fs.ab 0 = fs.entrySp + intToBv64 localBaseOff := by
    rw [fsCompatOpt_ab hCompat, hSpEntry, hAb0]
  have hSp0Al' : fs.entrySp.toNat % 16 = 0 := by rw [hSpEntry]; exact hSp0Al
  cases hMixStp : checkArm64MixedStpSpill cc localBaseOff insn st remOps with
  | some p =>
      rcases p with ⟨savedEaOff, st1, ops1⟩
      simp only [Option.bind_some, hMixStp] at hMixChk
      cases hRem1 : removeSlot? savedEaOff freeSlots with
      | none => simp only [hRem1] at hMixChk; cases hMixChk
      | some fs1 =>
          simp only [hRem1, Option.some.injEq, Prod.mk.injEq] at hMixChk
          rcases hMixChk with ⟨hStEq, hFsEq, hOpsEq⟩
          subst st1; subst fs1; subst ops1
          have hMixSound := checkArm64MixedStpSpill_soundOpt false .erased
            (effErased ∗ ctx) { tlsBase := tp } cc envCtx localBaseOff
            (fun out _ => onExit out) pc insn st st' savedEaOff
            remOps opsRest fs env tr s k hMixStp hAbEq hSp0Al'
          have hSlotSplit : freeSlotsRes rb0.sp freeSlots =
              (ptsToUninit (fs.entrySp + intToBv64 savedEaOff) 8 ∗ freeSlotsRes rb0.sp fs') := by
            rw [hSpEntry, removeSlot?_sound rb0.sp hRem1]
          have hToWr : ptsToUninit (fs.entrySp + intToBv64 savedEaOff) 8 ⊢
              wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 savedEaOff) 8 :=
            ptsToUninit_to_wpWritable _ _
          let FrameStep :=
            l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
            freeSlotsRes rb0.sp fs' ∗ F
          refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt false) (pc1 := pc + 4#64)
            (mid := (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val,
              ∃ₛ tr' : List (AsmCore.Effect RegWidth),
              L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                { fs with spOffset := st'.spOffset } st'.locMap st'.savedMap st'.retState env' tr' s' ∗
              wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                opsRest env' k) ∗ FrameStep) ?_ ?_
          · rw [hSlotSplit]
            refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_step_erased (useTpidr := false) hCodeAt)) ?_
            refine Entails.trans
              (Q := (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗ emp ∗
                L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                  { fs with spOffset := st.spOffset } st.locMap st.savedMap st.retState env tr s ∗
                ptsToUninit (fs.entrySp + intToBv64 savedEaOff) 8 ∗
                wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                  remOps env k) ∗ FrameStep)
              (by dsimp only [FrameStep, FrameState.withSpOffset]; sep_perm) ?_
            exact L0Machine.wpAtEffAt_frame (arm64L0MachineOpt false) FrameStep
              (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
                (sepConj_mono_right _ (sepConj_mono_right _
                  (sepConj_mono_right _ (sepConj_mono_left _ hToWr)))))) hMixSound)
          · simp only [sepExists_sepConj_left]
            apply sepExists_elim; intro s'
            apply sepExists_elim; intro env'
            apply sepExists_elim; intro tr'
            refine Entails.trans ?_ (by rw [arm64L0MachineOpt_wpAtEff_eq]; exact hCont s' env' tr')
            dsimp only [FrameStep, FrameState.withSpOffset]; sep_perm
  | none =>
      simp only [Option.bind_some, hMixStp] at hMixChk
      cases hMixLdp : checkArm64MixedLdpReload cc localBaseOff insn st remOps with
      | none => simp only [hMixLdp] at hMixChk; cases hMixChk
      | some p =>
          rcases p with ⟨savedEaOff, st1, ops1⟩
          simp only [hMixLdp, Option.some.injEq, Prod.mk.injEq] at hMixChk
          rcases hMixChk with ⟨hStEq, hFsEq, hOpsEq⟩
          subst st1; subst fs'; subst ops1
          have hMixSound := checkArm64MixedLdpReload_soundOpt false .erased
            (effErased ∗ ctx) { tlsBase := tp } cc envCtx localBaseOff
            (fun out _ => onExit out) pc insn st st' savedEaOff
            remOps opsRest fs env tr s k hMixLdp hAbEq hSp0Al' (fsCompatOpt_savedPreserved_ty hCompat)
          let FrameStep :=
            l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
            freeSlotsRes rb0.sp freeSlots ∗ F
          refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt false) (pc1 := pc + 4#64)
            (mid := (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val,
              ∃ₛ tr' : List (AsmCore.Effect RegWidth), ∃ₛ bsSaved : List (BitVec 8),
                ⌜bsSaved.length = 8⌝ ∗
                L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                  { fs with spOffset := st'.spOffset } st'.locMap st'.savedMap st'.retState env' tr' s' ∗
                ptsTo (fs.entrySp + intToBv64 savedEaOff) .full bsSaved ∗
                wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                  opsRest env' k) ∗ FrameStep) ?_ ?_
          · refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_step_erased (useTpidr := false) hCodeAt)) ?_
            refine Entails.trans
              (Q := (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗ emp ∗
                L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                  { fs with spOffset := st.spOffset } st.locMap st.savedMap st.retState env tr s ∗
                wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                  remOps env k) ∗ FrameStep)
              (by dsimp only [FrameStep, FrameState.withSpOffset]; sep_perm) ?_
            exact L0Machine.wpAtEffAt_frame (arm64L0MachineOpt false) FrameStep hMixSound
          · simp only [sepExists_sepConj_left]
            apply sepExists_elim; intro s'
            apply sepExists_elim; intro env'
            apply sepExists_elim; intro tr'
            apply sepExists_elim; intro bsSaved
            rw [sepConj_assoc]
            refine pure_sepConj_elim_left fun hlSaved => ?_
            refine L0Machine.wpAtEff_bupd_left (arm64L0MachineOpt false)
              (P' := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                  (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env' tr' s' ∗
                freeSlotsRes rb0.sp (savedEaOff :: freeSlots) ∗ F ∗
                wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                  opsRest env' k) ?_
              (by rw [arm64L0MachineOpt_wpAtEff_eq]; exact hCont s' env' tr')
            have hb1 : ptsTo (fs.entrySp + intToBv64 savedEaOff) .full bsSaved ⊢
                |==> ptsToUninit (rb0.sp + intToBv64 savedEaOff) 8 := by
              rw [hSpEntry, ← hlSaved]; exact ptsTo_uninit_of_full _ _
            simp only [freeSlotsRes]
            refine Entails.trans
              (Q := ptsTo (fs.entrySp + intToBv64 savedEaOff) .full bsSaved ∗
                (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                 L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                   (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap st'.retState env' tr' s' ∗
                 freeSlotsRes rb0.sp freeSlots ∗ F ∗
                 wpOps arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                   opsRest env' k))
              (by dsimp only [FrameStep, FrameState.withSpOffset]; sep_perm) ?_
            refine Entails.trans (sepConj_mono_left _ hb1) ?_
            refine Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))

theorem checkAtomNoTpidrBlockInsns_gotPair {atom : CodeAtom} {n' curOff : Nat}
    {rdBits : BitVec 32} {r1 : RelocSite}
    (hPair : relaxableGotPairAt atom curOff = some (rdBits, r1))
    (hNoTp : checkAtomNoTpidrBlockInsnsSlow atom (n' + 2) curOff = true) :
    checkAtomNoTpidrBlockInsnsSlow atom n' (curOff + 8) = true := by
  unfold relaxableGotPairAt at hPair
  cases hR0 : relocSiteAt atom.relocs curOff with
  | none => simp [hR0] at hPair
  | some r0 =>
    cases hR1 : relocSiteAt atom.relocs (curOff + 4) with
    | none => simp [hR0, hR1] at hPair
    | some r1' =>
      simp only [hR0, hR1] at hPair
      split at hPair
      · cases hPair
      · rename_i hNotBad
        have hK0 : r0.kind = .adrGotPage := by
          cases hEq : (r0.kind == .adrGotPage)
          · simp [bne, hEq] at hNotBad
          · exact beq_iff_eq.mp hEq
        split at hPair
        · rename_i hCond
          simp only [Bool.and_eq_true, beq_iff_eq] at hCond
          have hK1 : r1'.kind = .ld64GotLo12Nc := hCond.1.1.1.1.1.1.1
          unfold checkAtomNoTpidrBlockInsnsSlow at hNoTp
          simp only [hR0, hK0, beq_iff_eq, reduceCtorEq, ↓reduceIte] at hNoTp
          unfold checkAtomNoTpidrBlockInsnsSlow at hNoTp
          have hOff8 : curOff + 4 + 4 = curOff + 8 := by omega
          simpa only [hR1, hK1, beq_iff_eq, reduceCtorEq, ↓reduceIte, hOff8] using hNoTp
        · cases hPair

theorem checkAtomNoTpidrBlockInsns_tlsDesc {atom : CodeAtom} {n' curOff : Nat}
    {r0 : RelocSite}
    (hSeq : tlsDescSeqAt atom curOff = some r0)
    (hNoTp : checkAtomNoTpidrBlockInsnsSlow atom (n' + 4) curOff = true) :
    checkAtomNoTpidrBlockInsnsSlow atom n' (curOff + 16) = true := by
  unfold tlsDescSeqAt at hSeq
  cases hR0 : relocSiteAt atom.relocs curOff with
  | none => simp [hR0] at hSeq
  | some s0 =>
    cases hR1 : relocSiteAt atom.relocs (curOff + 4) with
    | none => simp [hR0, hR1] at hSeq
    | some s1 =>
      cases hR2 : relocSiteAt atom.relocs (curOff + 8) with
      | none => simp [hR0, hR1, hR2] at hSeq
      | some s2 =>
        cases hR3 : relocSiteAt atom.relocs (curOff + 12) with
        | none => simp [hR0, hR1, hR2, hR3] at hSeq
        | some s3 =>
          simp only [hR0, hR1, hR2, hR3] at hSeq
          split at hSeq
          · rename_i hCond
            simp only [Bool.and_eq_true, beq_iff_eq] at hCond
            rcases hCond with ⟨⟨⟨⟨⟨hk0, hk1⟩, hk2⟩, hk3⟩, _⟩, _⟩
            unfold checkAtomNoTpidrBlockInsnsSlow at hNoTp
            simp only [hR0, hk0, beq_iff_eq, reduceCtorEq, ↓reduceIte] at hNoTp
            unfold checkAtomNoTpidrBlockInsnsSlow at hNoTp
            simp only [hR1, hk1, beq_iff_eq, reduceCtorEq, ↓reduceIte] at hNoTp
            unfold checkAtomNoTpidrBlockInsnsSlow at hNoTp
            have h8 : curOff + 4 + 4 = curOff + 8 := by omega
            simp only [h8, hR2, hk2, beq_iff_eq, reduceCtorEq, ↓reduceIte] at hNoTp
            unfold checkAtomNoTpidrBlockInsnsSlow at hNoTp
            have h12 : curOff + 8 + 4 = curOff + 12 := by omega
            have h16 : curOff + 12 + 4 = curOff + 16 := by omega
            simpa only [h12, h16, hR3, hk3, beq_iff_eq, reduceCtorEq, ↓reduceIte] using hNoTp
          · cases hSeq

theorem checkAtomNoMrsTpidrBlockInsns_gotPair {atom : CodeAtom} {n' curOff : Nat}
    {rdBits : BitVec 32} {r1 : RelocSite}
    (hPair : relaxableGotPairAt atom curOff = some (rdBits, r1))
    (hNoTp : checkAtomNoMrsTpidrBlockInsnsSlow atom (n' + 2) curOff = true) :
    checkAtomNoMrsTpidrBlockInsnsSlow atom n' (curOff + 8) = true := by
  unfold relaxableGotPairAt at hPair
  cases hR0 : relocSiteAt atom.relocs curOff with
  | none => simp [hR0] at hPair
  | some r0 =>
    cases hR1 : relocSiteAt atom.relocs (curOff + 4) with
    | none => simp [hR0, hR1] at hPair
    | some r1' =>
      simp only [hR0, hR1] at hPair
      split at hPair
      · cases hPair
      · rename_i hNotBad
        have hK0 : r0.kind = .adrGotPage := by
          cases hEq : (r0.kind == .adrGotPage)
          · simp [bne, hEq] at hNotBad
          · exact beq_iff_eq.mp hEq
        split at hPair
        · rename_i hCond
          simp only [Bool.and_eq_true, beq_iff_eq] at hCond
          have hK1 : r1'.kind = .ld64GotLo12Nc := hCond.1.1.1.1.1.1.1
          unfold checkAtomNoMrsTpidrBlockInsnsSlow at hNoTp
          simp only [hR0, hK0, beq_iff_eq, reduceCtorEq, ↓reduceIte] at hNoTp
          unfold checkAtomNoMrsTpidrBlockInsnsSlow at hNoTp
          have hOff8 : curOff + 4 + 4 = curOff + 8 := by omega
          simpa only [hR1, hK1, beq_iff_eq, reduceCtorEq, ↓reduceIte, hOff8] using hNoTp
        · cases hPair

theorem checkAtomNoMrsTpidrBlockInsns_tlsDesc {atom : CodeAtom} {n' curOff : Nat}
    {r0 : RelocSite}
    (hSeq : tlsDescSeqAt atom curOff = some r0)
    (hNoTp : checkAtomNoMrsTpidrBlockInsnsSlow atom (n' + 4) curOff = true) :
    checkAtomNoMrsTpidrBlockInsnsSlow atom n' (curOff + 16) = true := by
  unfold tlsDescSeqAt at hSeq
  cases hR0 : relocSiteAt atom.relocs curOff with
  | none => simp [hR0] at hSeq
  | some s0 =>
    cases hR1 : relocSiteAt atom.relocs (curOff + 4) with
    | none => simp [hR0, hR1] at hSeq
    | some s1 =>
      cases hR2 : relocSiteAt atom.relocs (curOff + 8) with
      | none => simp [hR0, hR1, hR2] at hSeq
      | some s2 =>
        cases hR3 : relocSiteAt atom.relocs (curOff + 12) with
        | none => simp [hR0, hR1, hR2, hR3] at hSeq
        | some s3 =>
          simp only [hR0, hR1, hR2, hR3] at hSeq
          split at hSeq
          · rename_i hCond
            simp only [Bool.and_eq_true, beq_iff_eq] at hCond
            rcases hCond with ⟨⟨⟨⟨⟨hk0, hk1⟩, hk2⟩, hk3⟩, _⟩, _⟩
            unfold checkAtomNoMrsTpidrBlockInsnsSlow at hNoTp
            simp only [hR0, hk0, beq_iff_eq, reduceCtorEq, ↓reduceIte] at hNoTp
            unfold checkAtomNoMrsTpidrBlockInsnsSlow at hNoTp
            simp only [hR1, hk1, beq_iff_eq, reduceCtorEq, ↓reduceIte] at hNoTp
            unfold checkAtomNoMrsTpidrBlockInsnsSlow at hNoTp
            have h8 : curOff + 4 + 4 = curOff + 8 := by omega
            simp only [h8, hR2, hk2, beq_iff_eq, reduceCtorEq, ↓reduceIte] at hNoTp
            unfold checkAtomNoMrsTpidrBlockInsnsSlow at hNoTp
            have h12 : curOff + 8 + 4 = curOff + 12 := by omega
            have h16 : curOff + 12 + 4 = curOff + 16 := by omega
            simpa only [h12, h16, hR3, hk3, beq_iff_eq, reduceCtorEq, ↓reduceIte] using hNoTp
          · cases hSeq

end -- public section

private theorem checkAtomNoTpidrBlockInsns_noReloc_step {atom : CodeAtom} {n curOff : Nat}
    (hRel : relocSiteAt atom.relocs curOff = none)
    (hNoTp : checkAtomNoTpidrBlockInsnsSlow atom (n + 1) curOff = true) :
    checkAtomNoTpidrBlockInsnsSlow atom n (curOff + 4) = true := by
  unfold checkAtomNoTpidrBlockInsnsSlow at hNoTp
  simp only [hRel] at hNoTp
  split at hNoTp
  · cases hNoTp
  · cases hD : _root_.Arm64.decode (word32OfBytesLE atom.bytes curOff) with
    | none => simp [hD] at hNoTp
    | some insn =>
        simp only [hD, Bool.and_eq_true] at hNoTp
        exact hNoTp.2

public section

theorem checkAtomNoTpidrBlockInsns_drop5 {atom : CodeAtom} {n' curOff : Nat}
    (hR0 : relocSiteAt atom.relocs curOff = none)
    (hR1 : relocSiteAt atom.relocs (curOff + 4) = none)
    (hR2 : relocSiteAt atom.relocs (curOff + 8) = none)
    (hR3 : relocSiteAt atom.relocs (curOff + 12) = none)
    (hR4 : relocSiteAt atom.relocs (curOff + 16) = none)
    (hNoTp : checkAtomNoTpidrBlockInsnsSlow atom (n' + 5) curOff = true) :
    checkAtomNoTpidrBlockInsnsSlow atom n' (curOff + 20) = true := by
  have h1 := checkAtomNoTpidrBlockInsns_noReloc_step hR0 hNoTp
  have h2 := checkAtomNoTpidrBlockInsns_noReloc_step hR1 h1
  have h3 := checkAtomNoTpidrBlockInsns_noReloc_step (by simpa [Nat.add_assoc] using hR2) h2
  have h4 := checkAtomNoTpidrBlockInsns_noReloc_step (by simpa [Nat.add_assoc] using hR3) h3
  have h5 := checkAtomNoTpidrBlockInsns_noReloc_step (by simpa [Nat.add_assoc] using hR4) h4
  simpa [Nat.add_assoc] using h5

end -- public section

private theorem checkAtomNoMrsTpidrBlockInsns_noReloc_step {atom : CodeAtom} {n curOff : Nat}
    (hRel : relocSiteAt atom.relocs curOff = none)
    (hNoTp : checkAtomNoMrsTpidrBlockInsnsSlow atom (n + 1) curOff = true) :
    checkAtomNoMrsTpidrBlockInsnsSlow atom n (curOff + 4) = true := by
  unfold checkAtomNoMrsTpidrBlockInsnsSlow at hNoTp
  simp only [hRel] at hNoTp
  split at hNoTp
  · cases hNoTp
  · cases hD : _root_.Arm64.decode (word32OfBytesLE atom.bytes curOff) with
    | none => simp [hD] at hNoTp
    | some insn =>
        simp only [hD, Bool.and_eq_true] at hNoTp
        exact hNoTp.2

public section

theorem checkAtomNoMrsTpidrBlockInsns_drop5 {atom : CodeAtom} {n' curOff : Nat}
    (hR0 : relocSiteAt atom.relocs curOff = none)
    (hR1 : relocSiteAt atom.relocs (curOff + 4) = none)
    (hR2 : relocSiteAt atom.relocs (curOff + 8) = none)
    (hR3 : relocSiteAt atom.relocs (curOff + 12) = none)
    (hR4 : relocSiteAt atom.relocs (curOff + 16) = none)
    (hNoTp : checkAtomNoMrsTpidrBlockInsnsSlow atom (n' + 5) curOff = true) :
    checkAtomNoMrsTpidrBlockInsnsSlow atom n' (curOff + 20) = true := by
  have h1 := checkAtomNoMrsTpidrBlockInsns_noReloc_step hR0 hNoTp
  have h2 := checkAtomNoMrsTpidrBlockInsns_noReloc_step hR1 h1
  have h3 := checkAtomNoMrsTpidrBlockInsns_noReloc_step (by simpa [Nat.add_assoc] using hR2) h2
  have h4 := checkAtomNoMrsTpidrBlockInsns_noReloc_step (by simpa [Nat.add_assoc] using hR3) h3
  have h5 := checkAtomNoMrsTpidrBlockInsns_noReloc_step (by simpa [Nat.add_assoc] using hR4) h4
  simpa [Nat.add_assoc] using h5

theorem isLiveAtomOffset_of_block {hints : Arm64AtomHints} {bh : Arm64AtomBlockHint}
    (hMem : bh ∈ hints.blocks) (hNotDead : bh.dead = false)
    {o : Nat} (hLo : bh.off ≤ o) (hHi : o < bh.off + bh.insnsLen * 4) :
    isLiveAtomOffset hints o :=
  ⟨bh, hMem, hNotDead, hLo, hHi⟩

theorem fnUsesTlsBase_block_ops {fn : V4Fn} {blk : V4Block}
    (hNoTls : fnUsesTlsBase fn = false) (hMem : blk ∈ fn.blocks) :
    blk.ops.all (fun op => !opUsesTlsBase op) = true := by
  unfold fnUsesTlsBase at hNoTls
  have hNotAny : fn.blocks.any (fun b => b.ops.any opUsesTlsBase) = false := hNoTls
  rw [List.all_eq_true]
  intro op hop
  rw [Bool.not_eq_true']
  cases h : opUsesTlsBase op with
  | false => rfl
  | true =>
      have hAny : fn.blocks.any (fun b => b.ops.any opUsesTlsBase) = true :=
        List.any_eq_true.mpr ⟨blk, hMem, List.any_eq_true.mpr ⟨op, hop, h⟩⟩
      rw [hAny] at hNotAny; cases hNotAny

theorem fnUsesSyscall_block_ops {fn : V4Fn} {blk : V4Block}
    (hNoSvc : fnUsesSyscall fn = false) (hMem : blk ∈ fn.blocks) :
    blk.ops.all (fun op => !opUsesSyscall op) = true := by
  unfold fnUsesSyscall at hNoSvc
  have hNotAny : fn.blocks.any (fun b => b.ops.any opUsesSyscall) = false := hNoSvc
  rw [List.all_eq_true]
  intro op hop
  rw [Bool.not_eq_true']
  cases h : opUsesSyscall op with
  | false => rfl
  | true =>
      have hAny : fn.blocks.any (fun b => b.ops.any opUsesSyscall) = true :=
        List.any_eq_true.mpr ⟨blk, hMem, List.any_eq_true.mpr ⟨op, hop, h⟩⟩
      rw [hAny] at hNotAny; cases hNotAny

theorem checkArm64AtomD64Prologue_step
    {exactPres : Bool} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {pc : BitVec 64} {insn : Instr}
    {st st' : Arm64StepState} {freeSlots fs' : List Int}
    {d64Spills d64' : List (Arm64Loc × Int)}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {tp : BitVec 64} {rb0 : MachineRegs} {ab : AllocaId → BitVec 64}
    {fs : FrameState Arm64Loc} {env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} {F : SepProp} {cont : BitVec 64 → SepProp}
    (hSp0Al : rb0.sp.toNat % 16 = 0)
    (hCompat : FsCompatOpt exactPres rb0 ab fs)
    (hCodeAt : ctx ⊢ arm64DecodedAt pc insn)
    (hChk : checkArm64AtomD64Prologue insn st freeSlots d64Spills = some (st', fs', d64'))
    (hCont : ∀ (s' : _root_.Arm64.State) (tr' : List (AsmCore.Effect RegWidth)),
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env tr' s' ∗
        freeSlotsRes rb0.sp fs' ∗ d64SpillsRes fs d64' ∗ F) ⊢
      WpAtEff (fun out _ => onExit out) (pc + 4#64) cont) :
    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills ∗ F) ⊢
    WpAtEff (fun out _ => onExit out) pc cont := by
  have hSpEntry : fs.entrySp = rb0.sp := fsCompatOpt_entrySp hCompat
  unfold checkArm64AtomD64Prologue at hChk
  cases hProDStp : checkArm64PrologueStpSimdD64Spill insn st with
  | some p =>
      rcases p with ⟨l1, l2, eaOff, st1⟩
      simp only [hProDStp] at hChk
      split at hChk
      · rename_i hSpOff16
        have hSpOffMod : st.spOffset % 16 = 0 := of_decide_eq_true hSpOff16
        cases hRem1 : removeSlot? eaOff freeSlots with
        | none => simp only [hRem1] at hChk; cases hChk
        | some fs1 =>
            simp only [hRem1] at hChk
            cases hRem2 : removeSlot? (eaOff + 8) fs1 with
            | none => simp only [hRem2] at hChk; cases hChk
            | some fs2 =>
                simp only [hRem2, Option.some.injEq, Prod.mk.injEq] at hChk
                rcases hChk with ⟨rfl, rfl, rfl⟩
                refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _
                  (l1StepRelFalse_peek_sp tp cc fs st env tr s))) ?_
                refine Entails.trans (Q := ⌜s.sp = fs.entrySp + intToBv64 st.spOffset⌝ ∗ _)
                  (by sep_perm) (pure_sepConj_elim_left fun hSpEq => ?_)
                have hSpAl : (s.sp &&& 0xf#64) == 0#64 := by
                  rw [hSpEq, hSpEntry]; exact sp_aligned_of_offset hSp0Al hSpOffMod
                have hSlotSplit : freeSlotsRes rb0.sp freeSlots =
                    (ptsToUninit (fs.entrySp + intToBv64 eaOff) 8 ∗
                     ptsToUninit (fs.entrySp + intToBv64 (eaOff + 8)) 8 ∗
                     freeSlotsRes rb0.sp fs2) := by
                  rw [hSpEntry, removeSlot?_sound rb0.sp hRem1, removeSlot?_sound rb0.sp hRem2]
                let FrameStep := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                  freeSlotsRes rb0.sp fs2 ∗ d64SpillsRes fs d64Spills ∗ F
                have hLift := l1Step_zeroOp_false_lift (ctx := ctx) (cc := cc) (onExit := onExit)
                  (pc := pc) (insn := insn) (tp := tp) (fs := fs) (fs' := fs) (st := st) (st' := st1)
                  (env := env) (tr := tr) (s := s)
                  (ExtraPre := wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 eaOff) 8 ∗
                    wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 (eaOff + 8)) 8)
                  (ExtraPost := d64SpillRes fs l1 eaOff ∗ d64SpillRes fs l2 (eaOff + 8))
                  (fun tp0 tr0 s0 hSp0 => by
                    have hS0 := checkArm64PrologueStpSimdD64Spill_sound .erased
                      (effErased ∗ ctx) { tlsBase := tp0 } cc (fun out _ => onExit out)
                      pc insn st st1 l1 l2 eaOff fs env tr0 s0 hProDStp (by rw [hSp0]; exact hSpAl)
                    rw [arm64L0Machine_wpAtEffAt_eq] at hS0; dsimp only at hS0
                    refine Entails.trans (by sep_perm) (Entails.trans hS0 (wpAtEff_mono fun pc' => ?_))
                    refine pure_sepConj_elim_left fun hPc' => pure_sepConj_intro_left hPc' ?_
                    exact sepExists_mono fun s' => sepExists_mono fun tr' => by sep_perm)
                rw [hSlotSplit]
                refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_step_erased (useTpidr := false) hCodeAt)) ?_
                refine Entails.trans (Q := (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                    arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗
                    L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                      st.locMap st.savedMap st.retState env tr s ∗
                    (ptsToUninit (fs.entrySp + intToBv64 eaOff) 8 ∗
                     ptsToUninit (fs.entrySp + intToBv64 (eaOff + 8)) 8)) ∗ FrameStep)
                  (by dsimp only [FrameStep]; sep_perm) ?_
                refine Entails.trans (sepConj_mono_left FrameStep
                  (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
                    (sepConj_mono_right _ (sepConj_mono_right _
                      (sepConj_mono (ptsToUninit_to_wpWritable _ _) (ptsToUninit_to_wpWritable _ _))))))
                    hLift)) ?_
                refine Entails.trans (wpAtEff_frame FrameStep) (Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_)
                refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_)) wpAtEff_bind
                refine Entails.trans (sepConj_elim_right _ _) ?_
                rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hPcEq => ?_; subst hPcEq
                simp only [sepExists_sepConj_left]
                apply sepExists_elim; intro s'; apply sepExists_elim; intro tr'
                exact Entails.trans (by dsimp only [FrameStep, d64SpillsRes]; sep_perm) (hCont s' tr')
      · simp at hChk
  | none =>
      simp only [hProDStp] at hChk
      cases hProDStr : checkArm64PrologueStrSimdD64Spill insn st with
      | none => simp only [hProDStr] at hChk; cases hChk
      | some p =>
          rcases p with ⟨loc, eaOff, st1⟩
          simp only [hProDStr] at hChk
          split at hChk
          · rename_i hSpOff16
            have hSpOffMod : st.spOffset % 16 = 0 := of_decide_eq_true hSpOff16
            cases hRem1 : removeSlot? eaOff freeSlots with
            | none => simp only [hRem1] at hChk; cases hChk
            | some fs1 =>
                simp only [hRem1, Option.some.injEq, Prod.mk.injEq] at hChk
                rcases hChk with ⟨rfl, rfl, rfl⟩
                refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _
                  (l1StepRelFalse_peek_sp tp cc fs st env tr s))) ?_
                refine Entails.trans (Q := ⌜s.sp = fs.entrySp + intToBv64 st.spOffset⌝ ∗ _)
                  (by sep_perm) (pure_sepConj_elim_left fun hSpEq => ?_)
                have hSpAl : (s.sp &&& 0xf#64) == 0#64 := by
                  rw [hSpEq, hSpEntry]; exact sp_aligned_of_offset hSp0Al hSpOffMod
                have hSlotSplit : freeSlotsRes rb0.sp freeSlots =
                    (ptsToUninit (fs.entrySp + intToBv64 eaOff) 8 ∗ freeSlotsRes rb0.sp fs1) := by
                  rw [hSpEntry, removeSlot?_sound rb0.sp hRem1]
                let FrameStep := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                  freeSlotsRes rb0.sp fs1 ∗ d64SpillsRes fs d64Spills ∗ F
                have hLift := l1Step_zeroOp_false_lift (ctx := ctx) (cc := cc) (onExit := onExit)
                  (pc := pc) (insn := insn) (tp := tp) (fs := fs) (fs' := fs) (st := st) (st' := st1)
                  (env := env) (tr := tr) (s := s)
                  (ExtraPre := wpWritable arm64V4Arch.logic (fs.entrySp + intToBv64 eaOff) 8)
                  (ExtraPost := d64SpillRes fs loc eaOff)
                  (fun tp0 tr0 s0 hSp0 => by
                    have hS0 := checkArm64PrologueStrSimdD64Spill_sound .erased
                      (effErased ∗ ctx) { tlsBase := tp0 } cc (fun out _ => onExit out)
                      pc insn st st1 loc eaOff fs env tr0 s0 hProDStr (by rw [hSp0]; exact hSpAl)
                    rw [arm64L0Machine_wpAtEffAt_eq] at hS0; dsimp only at hS0
                    refine Entails.trans (by sep_perm) (Entails.trans hS0 (wpAtEff_mono fun pc' => ?_))
                    refine pure_sepConj_elim_left fun hPc' => pure_sepConj_intro_left hPc' ?_
                    exact sepExists_mono fun s' => sepExists_mono fun tr' => by sep_perm)
                rw [hSlotSplit]
                refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_step_erased (useTpidr := false) hCodeAt)) ?_
                refine Entails.trans (Q := (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                    arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗
                    L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                      st.locMap st.savedMap st.retState env tr s ∗
                    ptsToUninit (fs.entrySp + intToBv64 eaOff) 8) ∗ FrameStep)
                  (by dsimp only [FrameStep]; sep_perm) ?_
                refine Entails.trans (sepConj_mono_left FrameStep
                  (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
                    (sepConj_mono_right _ (sepConj_mono_right _ (ptsToUninit_to_wpWritable _ _)))))
                    hLift)) ?_
                refine Entails.trans (wpAtEff_frame FrameStep) (Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_)
                refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_)) wpAtEff_bind
                refine Entails.trans (sepConj_elim_right _ _) ?_
                rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hPcEq => ?_; subst hPcEq
                simp only [sepExists_sepConj_left]
                apply sepExists_elim; intro s'; apply sepExists_elim; intro tr'
                exact Entails.trans (by dsimp only [FrameStep, d64SpillsRes]; sep_perm) (hCont s' tr')
          · simp at hChk

theorem checkArm64AtomD64Epilogue_step
    {exactPres : Bool} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {pc : BitVec 64} {insn : Instr}
    {st st' : Arm64StepState} {freeSlots fs' : List Int}
    {d64Spills d64' : List (Arm64Loc × Int)}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {tp : BitVec 64} {rb0 : MachineRegs} {ab : AllocaId → BitVec 64}
    {fs : FrameState Arm64Loc} {env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} {F : SepProp} {cont : BitVec 64 → SepProp}
    (hSp0Al : rb0.sp.toNat % 16 = 0)
    (hCompat : FsCompatOpt exactPres rb0 ab fs)
    (hNoD64 : exactPres = true →
      match insn with
      | .ldrSimd .D64 vt _ => !arm64IsD8To15 vt = true
      | .ldpSimd .D64 vt1 vt2 _ => (!arm64IsD8To15 vt1 || !arm64IsD8To15 vt2) = true
      | _ => True)
    (hCodeAt : ctx ⊢ arm64DecodedAt pc insn)
    (hChk : checkArm64AtomD64Epilogue cc insn st freeSlots d64Spills = some (st', fs', d64'))
    (hCont : ∀ (fsNew : FrameState Arm64Loc) (s' : _root_.Arm64.State) (tr' : List (AsmCore.Effect RegWidth)),
      FsCompatOpt exactPres rb0 ab fsNew →
      fsNew.ab = fs.ab →
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fsNew.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env tr' s' ∗
        freeSlotsRes rb0.sp fs' ∗ d64SpillsRes fsNew d64' ∗ F) ⊢
      WpAtEff (fun out _ => onExit out) (pc + 4#64) cont) :
    (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
      L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills ∗ F) ⊢
    WpAtEff (fun out _ => onExit out) pc cont := by
  have hSpEntry : fs.entrySp = rb0.sp := fsCompatOpt_entrySp hCompat
  unfold checkArm64AtomD64Epilogue at hChk
  cases hEpiDLdp : checkArm64EpilogueLdpSimdD64Reload cc insn st with
  | some p =>
      rcases p with ⟨l1, l2, eaOff, st1⟩
      simp only [hEpiDLdp] at hChk
      split at hChk
      · rename_i hSpOff16
        have hSpOffMod : st.spOffset % 16 = 0 := of_decide_eq_true hSpOff16
        cases hRemD1 : removeD64Spill? l1 eaOff d64Spills with
        | none => simp only [hRemD1] at hChk; cases hChk
        | some d1 =>
            simp only [hRemD1] at hChk
            cases hRemD2 : removeD64Spill? l2 (eaOff + 8) d1 with
            | none => simp only [hRemD2] at hChk; cases hChk
            | some d2 =>
                simp only [hRemD2, Option.some.injEq, Prod.mk.injEq] at hChk
                rcases hChk with ⟨rfl, rfl, rfl⟩
                cases exactPres with
                | true =>
                    have hNoD := hNoD64 rfl
                    cases insn <;> simp [checkArm64EpilogueLdpSimdD64Reload] at hEpiDLdp
                    next sz vt1 vt2 addr =>
                    cases sz with
                    | D64 =>
                        cases hV1 : arm64IsD8To15 vt1 <;> cases hV2 : arm64IsD8To15 vt2 <;>
                          simp [hV1, hV2] at hNoD hEpiDLdp
                    | _ => cases hEpiDLdp
                | false =>
                    have hLocsTy : (∃ n1 : Fin 32, l1 = .v n1) ∧ (∃ n2 : Fin 32, l2 = .v n2) := by
                      cases insn <;> simp [checkArm64EpilogueLdpSimdD64Reload] at hEpiDLdp
                      next sz vt1 vt2 addr =>
                      cases sz with
                      | D64 =>
                          cases hV1 : arm64IsD8To15 vt1 with
                          | false => simp [hV1] at hEpiDLdp
                          | true =>
                              cases hV2 : arm64IsD8To15 vt2 with
                              | false => simp [hV1, hV2] at hEpiDLdp
                              | true =>
                                  simp only [hV1, hV2] at hEpiDLdp
                                  split at hEpiDLdp; · cases hEpiDLdp
                                  split at hEpiDLdp; · cases hEpiDLdp
                                  split at hEpiDLdp; · cases hEpiDLdp
                                  simp only [Option.some.injEq, Prod.mk.injEq] at hEpiDLdp
                                  rcases hEpiDLdp with ⟨rfl, rfl, _, _⟩
                                  exact ⟨⟨⟨vt1.toNat, vt1.isLt⟩, rfl⟩, ⟨⟨vt2.toNat, vt2.isLt⟩, rfl⟩⟩
                      | _ => cases hEpiDLdp
                    let fsNew := fsRestoreD64 (fsRestoreD64 fs l1) l2
                    have hCompatNew : FsCompatOpt false rb0 ab fsNew :=
                      fsCompat_fsRestoreD64 (fsCompat_fsRestoreD64 hCompat hLocsTy.1) hLocsTy.2
                    have hD64Split : d64SpillsRes fs d64Spills =
                        (d64SpillRes fs l1 eaOff ∗ d64SpillRes fs l2 (eaOff + 8) ∗ d64SpillsRes fsNew d2) := by
                      rw [removeD64Spill?_sound fs hRemD1, removeD64Spill?_sound fs hRemD2,
                          d64SpillsRes_fsRestoreD64, d64SpillsRes_fsRestoreD64]
                    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _
                      (l1StepRelFalse_peek_sp tp cc fs st env tr s))) ?_
                    refine Entails.trans (Q := ⌜s.sp = fs.entrySp + intToBv64 st.spOffset⌝ ∗ _)
                      (by sep_perm) (pure_sepConj_elim_left fun hSpEq => ?_)
                    have hSpAl : (s.sp &&& 0xf#64) == 0#64 := by
                      rw [hSpEq, hSpEntry]; exact sp_aligned_of_offset hSp0Al hSpOffMod
                    let FrameStep := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                      freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fsNew d2 ∗ F
                    have hLift := l1Step_zeroOp_false_lift (ctx := ctx) (cc := cc) (onExit := onExit)
                      (pc := pc) (insn := insn) (tp := tp) (fs := fs) (fs' := fsNew) (st := st) (st' := st1)
                      (env := env) (tr := tr) (s := s)
                      (ExtraPre := d64SpillRes fs l1 eaOff ∗ d64SpillRes fs l2 (eaOff + 8))
                      (ExtraPost := ∃ₛ bs1 bs2 : List (BitVec 8),
                        ⌜bs1.length = 8 ∧ bs2.length = 8⌝ ∗
                        ptsTo (fs.entrySp + intToBv64 eaOff) .full bs1 ∗
                        ptsTo (fs.entrySp + intToBv64 (eaOff + 8)) .full bs2)
                      (fun tp0 tr0 s0 hSp0 => by
                        have hS0 := checkArm64EpilogueLdpSimdD64Reload_sound .erased
                          (effErased ∗ ctx) { tlsBase := tp0 } cc (fun out _ => onExit out)
                          pc insn st st1 l1 l2 eaOff fs env tr0 s0 hEpiDLdp (by rw [hSp0]; exact hSpAl)
                        rw [arm64L0Machine_wpAtEffAt_eq] at hS0; dsimp only at hS0
                        refine Entails.trans (by sep_perm) (Entails.trans hS0 (wpAtEff_mono fun pc' => ?_))
                        refine pure_sepConj_elim_left fun hPc' => pure_sepConj_intro_left hPc' ?_
                        apply sepExists_elim; intro s'; apply sepExists_elim; intro tr'
                        apply sepExists_elim; intro bs1; apply sepExists_elim; intro bs2
                        refine pure_sepConj_elim_left fun hLens => ?_
                        refine Entails.trans ?_ (sepExists_intro _ s')
                        refine Entails.trans ?_ (sepExists_intro _ tr')
                        refine sepConj_mono_right _ (Entails.trans ?_ (sepExists_intro _ bs1))
                        refine Entails.trans ?_ (sepExists_intro _ bs2)
                        exact pure_sepConj_intro_left hLens Entails.rfl)
                    rw [hD64Split]
                    refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_step_erased (useTpidr := false) hCodeAt)) ?_
                    refine Entails.trans (Q := (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                        arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗
                        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                          st.locMap st.savedMap st.retState env tr s ∗
                        (d64SpillRes fs l1 eaOff ∗ d64SpillRes fs l2 (eaOff + 8))) ∗ FrameStep)
                      (by dsimp only [FrameStep]; sep_perm) ?_
                    refine Entails.trans (sepConj_mono_left FrameStep hLift) ?_
                    refine Entails.trans (wpAtEff_frame FrameStep) (Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_)
                    refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_)) wpAtEff_bind
                    refine Entails.trans (sepConj_elim_right _ _) ?_
                    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hPcEq => ?_; subst hPcEq
                    simp only [sepExists_sepConj_left]
                    apply sepExists_elim; intro s'; apply sepExists_elim; intro tr'
                    simp only [sepExists_sepConj_right, sepExists_sepConj_left]
                    apply sepExists_elim; intro bs1; apply sepExists_elim; intro bs2
                    refine Entails.trans (Q := ⌜bs1.length = 8 ∧ bs2.length = 8⌝ ∗ _)
                      (by sep_perm) (pure_sepConj_elim_left fun ⟨hl1, hl2⟩ => ?_)
                    refine L0Machine.wpAtEff_bupd_left (arm64L0MachineOpt false)
                      (P' := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fsNew.withSpOffset st1.spOffset)
                          st1.locMap st1.savedMap st1.retState env tr' s' ∗
                        freeSlotsRes rb0.sp (eaOff :: (eaOff + 8) :: freeSlots) ∗
                        d64SpillsRes fsNew d2 ∗ F) ?_
                      (by rw [arm64L0MachineOpt_wpAtEff_eq]; exact hCont fsNew s' tr' hCompatNew rfl)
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
                    simp only [freeSlotsRes]
                    refine Entails.trans (Q := (ptsTo (fs.entrySp + intToBv64 eaOff) .full bs1 ∗
                        ptsTo (fs.entrySp + intToBv64 (eaOff + 8)) .full bs2) ∗ _)
                      (by dsimp only [FrameStep]; sep_perm) ?_
                    exact Entails.trans (sepConj_mono_left _ hbPair)
                      (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm)))
      · simp at hChk
  | none =>
      simp only [hEpiDLdp] at hChk
      cases hEpiDLdr : checkArm64EpilogueLdrSimdD64Reload cc insn st with
      | none => simp only [hEpiDLdr] at hChk; cases hChk
      | some p =>
          rcases p with ⟨loc, eaOff, st1⟩
          simp only [hEpiDLdr] at hChk
          split at hChk
          · rename_i hSpOff16
            have hSpOffMod : st.spOffset % 16 = 0 := of_decide_eq_true hSpOff16
            cases hRemD1 : removeD64Spill? loc eaOff d64Spills with
            | none => simp only [hRemD1] at hChk; cases hChk
            | some d1 =>
                simp only [hRemD1, Option.some.injEq, Prod.mk.injEq] at hChk
                rcases hChk with ⟨rfl, rfl, rfl⟩
                cases exactPres with
                | true =>
                    have hNoD := hNoD64 rfl
                    cases insn <;> simp [checkArm64EpilogueLdrSimdD64Reload] at hEpiDLdr
                    next sz vt addr =>
                    cases sz with
                    | D64 =>
                        cases hV1 : arm64IsD8To15 vt <;> simp [hV1] at hNoD hEpiDLdr
                    | _ => cases hEpiDLdr
                | false =>
                    have hLocInfo : ∃ n1 : Fin 32, loc = .v n1 := by
                      cases insn <;> simp [checkArm64EpilogueLdrSimdD64Reload] at hEpiDLdr
                      next sz vt addr =>
                      cases sz with
                      | D64 =>
                          cases hV1 : arm64IsD8To15 vt with
                          | false => simp [hV1] at hEpiDLdr
                          | true =>
                              simp [hV1] at hEpiDLdr
                              split at hEpiDLdr; · cases hEpiDLdr
                              split at hEpiDLdr; · cases hEpiDLdr
                              simp only [Option.some.injEq, Prod.mk.injEq] at hEpiDLdr
                              rcases hEpiDLdr with ⟨rfl, _, _⟩
                              exact ⟨⟨vt.toNat, vt.isLt⟩, rfl⟩
                      | _ => cases hEpiDLdr
                    let fsNew := fsRestoreD64 fs loc
                    have hCompatNew : FsCompatOpt false rb0 ab fsNew :=
                      fsCompat_fsRestoreD64 hCompat hLocInfo
                    have hD64Split : d64SpillsRes fs d64Spills =
                        (d64SpillRes fs loc eaOff ∗ d64SpillsRes fsNew d1) := by
                      rw [removeD64Spill?_sound fs hRemD1, d64SpillsRes_fsRestoreD64]
                    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _
                      (l1StepRelFalse_peek_sp tp cc fs st env tr s))) ?_
                    refine Entails.trans (Q := ⌜s.sp = fs.entrySp + intToBv64 st.spOffset⌝ ∗ _)
                      (by sep_perm) (pure_sepConj_elim_left fun hSpEq => ?_)
                    have hSpAl : (s.sp &&& 0xf#64) == 0#64 := by
                      rw [hSpEq, hSpEntry]; exact sp_aligned_of_offset hSp0Al hSpOffMod
                    let FrameStep := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                      freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fsNew d1 ∗ F
                    have hLift := l1Step_zeroOp_false_lift (ctx := ctx) (cc := cc) (onExit := onExit)
                      (pc := pc) (insn := insn) (tp := tp) (fs := fs) (fs' := fsNew) (st := st) (st' := st1)
                      (env := env) (tr := tr) (s := s)
                      (ExtraPre := d64SpillRes fs loc eaOff)
                      (ExtraPost := ∃ₛ bs1 : List (BitVec 8),
                        ⌜bs1.length = 8⌝ ∗ ptsTo (fs.entrySp + intToBv64 eaOff) .full bs1)
                      (fun tp0 tr0 s0 hSp0 => by
                        have hS0 := checkArm64EpilogueLdrSimdD64Reload_sound .erased
                          (effErased ∗ ctx) { tlsBase := tp0 } cc (fun out _ => onExit out)
                          pc insn st st1 loc eaOff fs env tr0 s0 hEpiDLdr (by rw [hSp0]; exact hSpAl)
                        rw [arm64L0Machine_wpAtEffAt_eq] at hS0; dsimp only at hS0
                        refine Entails.trans (by sep_perm) (Entails.trans hS0 (wpAtEff_mono fun pc' => ?_))
                        refine pure_sepConj_elim_left fun hPc' => pure_sepConj_intro_left hPc' ?_
                        apply sepExists_elim; intro s'; apply sepExists_elim; intro tr'
                        apply sepExists_elim; intro bs1
                        refine pure_sepConj_elim_left fun hLen => ?_
                        refine Entails.trans ?_ (sepExists_intro _ s')
                        refine Entails.trans ?_ (sepExists_intro _ tr')
                        refine sepConj_mono_right _ (Entails.trans ?_ (sepExists_intro _ bs1))
                        exact pure_sepConj_intro_left hLen Entails.rfl)
                    rw [hD64Split]
                    refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_step_erased (useTpidr := false) hCodeAt)) ?_
                    refine Entails.trans (Q := (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                        arm64ModeCtx .erased ∗ arm64DecodedAt pc insn ∗
                        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
                          st.locMap st.savedMap st.retState env tr s ∗
                        d64SpillRes fs loc eaOff) ∗ FrameStep)
                      (by dsimp only [FrameStep]; sep_perm) ?_
                    refine Entails.trans (sepConj_mono_left FrameStep hLift) ?_
                    refine Entails.trans (wpAtEff_frame FrameStep) (Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_)
                    refine Entails.trans (sepConj_mono_right _ (sepForall_intro fun pc' => sepImp_intro ?_)) wpAtEff_bind
                    refine Entails.trans (sepConj_elim_right _ _) ?_
                    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hPcEq => ?_; subst hPcEq
                    simp only [sepExists_sepConj_left]
                    apply sepExists_elim; intro s'; apply sepExists_elim; intro tr'
                    simp only [sepExists_sepConj_right, sepExists_sepConj_left]
                    apply sepExists_elim; intro bs1
                    refine Entails.trans (Q := ⌜bs1.length = 8⌝ ∗ _)
                      (by sep_perm) (pure_sepConj_elim_left fun hl1 => ?_)
                    refine L0Machine.wpAtEff_bupd_left (arm64L0MachineOpt false)
                      (P' := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                        L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fsNew.withSpOffset st1.spOffset)
                          st1.locMap st1.savedMap st1.retState env tr' s' ∗
                        freeSlotsRes rb0.sp (eaOff :: freeSlots) ∗
                        d64SpillsRes fsNew d1 ∗ F) ?_
                      (by rw [arm64L0MachineOpt_wpAtEff_eq]; exact hCont fsNew s' tr' hCompatNew rfl)
                    have hb1 : ptsTo (fs.entrySp + intToBv64 eaOff) .full bs1 ⊢
                        |==> ptsToUninit (rb0.sp + intToBv64 eaOff) 8 := by
                      rw [hSpEntry, ← hl1]; exact ptsTo_uninit_of_full _ _
                    simp only [freeSlotsRes]
                    refine Entails.trans (Q := ptsTo (fs.entrySp + intToBv64 eaOff) .full bs1 ∗ _)
                      (by dsimp only [FrameStep]; sep_perm) ?_
                    exact Entails.trans (sepConj_mono_left _ hb1)
                      (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm)))
          · simp at hChk

theorem matchArm64SvcExitingOps_not_noSyscall {ops : List Op}
    {nrC : BitVec 64} {nrCmp nrCall : VarId} {sArgs : List VarId}
    (hM : matchArm64SvcExitingOps ops = some (nrC, nrCmp, nrCall, sArgs))
    (hNo : ops.all (fun o => !opUsesSyscall o) = true) : False := by
  rcases ops with _ | ⟨o1, _ | ⟨o2, _ | ⟨o3, _ | ⟨o4, _ | _⟩⟩⟩⟩ <;>
    try (dsimp only [matchArm64SvcExitingOps] at hM; cases hM)
  cases o4 with
  | syscall _ _ => simp [opUsesSyscall] at hNo
  | _ =>
    cases o1 <;> try (dsimp only [matchArm64SvcExitingOps] at hM; cases hM)
    rename_i p1 a1; cases p1 <;> try (dsimp only [matchArm64SvcExitingOps] at hM; cases hM)
    rename_i w1 _; cases w1 <;> try (dsimp only [matchArm64SvcExitingOps] at hM; cases hM)
    cases a1 <;> try (dsimp only [matchArm64SvcExitingOps] at hM; cases hM)
    cases o2 <;> try (dsimp only [matchArm64SvcExitingOps] at hM; cases hM)
    rename_i p2 a2; cases p2 <;> try (dsimp only [matchArm64SvcExitingOps] at hM; cases hM)
    rename_i c2 w2; cases c2 <;> cases w2 <;> try (dsimp only [matchArm64SvcExitingOps] at hM; cases hM)
    rcases a2 with _ | ⟨x2, _ | ⟨y2, t2⟩⟩ <;> try (dsimp only [matchArm64SvcExitingOps] at hM; cases hM)
    cases y2 <;> try (dsimp only [matchArm64SvcExitingOps] at hM; cases hM)
    cases t2 <;> try (dsimp only [matchArm64SvcExitingOps] at hM; cases hM)
    cases o3 <;> try (dsimp only [matchArm64SvcExitingOps] at hM; cases hM)
    rename_i a3; cases a3 <;> (dsimp only [matchArm64SvcExitingOps] at hM; cases hM)

theorem checkArm64AtomLdpD64Reload_isD8To15 {vt1 vt2 : VReg} {addr : AddrMode}
    {st st' : Arm64StepState} {freeSlots fs' : List Int}
    (h : checkArm64AtomLdpD64Reload (.ldpSimd .D64 vt1 vt2 addr) st freeSlots = some (st', fs')) :
    arm64IsD8To15 vt1 = true ∧ arm64IsD8To15 vt2 = true := by
  unfold checkArm64AtomLdpD64Reload at h
  cases addr <;> try (dsimp only at h; cases h)
  all_goals (
    rename_i rn _
    cases rn <;> try (dsimp only at h; cases h)
    dsimp only at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      exact ⟨hc.1.1.2, hc.1.2⟩
    · cases h)

end -- public section

end ProofLib.Arm64.V4
