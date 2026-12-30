/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.L1.Sim
public import ProofLib.Arm64.V4.Arm64L0Machine
public import ProofLib.Arm64.V4.Arm64RulesAlu
public import ProofLib.Arm64.V4.Arm64RulesFlags
public import ProofLib.Arm64.V4.Arm64RulesMem
public import ProofLib.Arm64.V4.Arm64RulesCtrl
public import ProofLib.Arm64.V4.Arm64RulesSimdMem

import ProofLib.Core.IPM.Dsl

/-!
# Unified AArch64 `L0 → L1` Instruction & Block Lowering Checker (`ProofLib.Arm64.V4.Arm64Rules`)

Combines the four semantic AArch64 rule modules into a unified, `decide +kernel`-reducible
instruction- and block-level lowering checker and proves `ProofLib.V4.L1.BlockSimOk` for both
`LeakModel.erased` and `LeakModel.traced`:

- `Arm64RulesAlu`: ALU, shifts, bitfields, move-wide, `MUL`/`MADD`/`MSUB`, `UDIV`/`SDIV`
  (emitting `.divOp` in traced mode), `NOP`/`HINT`/`BARRIER`, `MRS TPIDR_EL0` → `tlsBase`,
  and pure `Arm64Raw` islands (`.ditSafe`, `.leakInputs`, fail-closed `.varTime` in `.traced`).
- `Arm64RulesFlags`: exploded-flag ops (`ADDS`, `SUBS`, `CMP`, `CMN`, `ANDS`, `BICS`, `TST`,
  `ADC`/`ADCS`, `SBC`/`SBCS` with `boolNot` carry-polarity bridge, `CCMP`/`CCMN`) and
  branchless `CSEL`/`CSINC`/`CSINV`/`CSNEG`.
- `Arm64RulesMem`: scalar loads/stores, `LDP`/`STP`, `[sp + imm]` spill demotion (`allocaAddr`),
  multi-SP prologue/epilogue (`SUB`/`ADD SP, SP, #imm`), `LDXR` → `loadExcl`, `STXR` → `storeExcl`,
  `ADR`/`ADRP`, and fused 2-instruction `ADRP`+`ADD` → `symAddr`.
- `Arm64RulesCtrl`: `B`, `B.cond`, `CBZ`/`CBNZ`, `TBZ`/`TBNZ`, `RET`, `BRK`/`UDF` → `unreachable`,
  fallthrough `Term.br`, whitelisted `SVC #0` syscalls, and `BL`/`BLR`/tail-call rules.

- **Layer / Role**: AArch64 V4 L0 → L1 unified rules (`prooflib-arm64`, `Role::Proof`, `0 TCB`).
-/

open _root_.Arm64
open ProofLib.V4
open ProofLib.V4.L1
open AtomSep.IPM

public section

namespace ProofLib.Arm64.V4

/-! ## 1. Unified Single-Instruction Lowering Checker -/

/-- Zero-assumption proof of `Arm64SimdBitcastOk` from `Arm64Raw` + `Arm64RawSimd` for all 8
    `.ditSafe` scalar↔`v128` bitcast `RawId`s (`0x100..0x107`). -/
theorem arm64SimdBitcastOk_proof : Arm64SimdBitcastOk where
  fromTable sz r h := by
    cases sz <;> simp only [v128FromRawId?, Option.some.injEq, reduceCtorEq] at h <;>
      subst h <;> exact ⟨.pureDet, rfl⟩
  fromRel cfg sz w r v hw hr := by
    cases sz <;> simp only [simdScalarW?, v128FromRawId?, Option.some.injEq, reduceCtorEq] at hw hr <;>
      subst hw hr
    · exact (arm64RawRel_of_ge_0x100 cfg (by decide) _ _).mpr (arm64RawSimdRel_scalarToV128 .w8 v)
    · exact (arm64RawRel_of_ge_0x100 cfg (by decide) _ _).mpr (arm64RawSimdRel_scalarToV128 .w16 v)
    · exact (arm64RawRel_of_ge_0x100 cfg (by decide) _ _).mpr (arm64RawSimdRel_scalarToV128 .w32 v)
    · exact (arm64RawRel_of_ge_0x100 cfg (by decide) _ _).mpr (arm64RawSimdRel_scalarToV128 .w64 v)
  toTable sz w r hw hr := by
    cases sz <;> simp only [simdScalarW?, v128ToRawId?, Option.some.injEq, reduceCtorEq] at hw hr <;>
      subst hw hr <;> exact ⟨.pureDet, rfl⟩
  toRel cfg sz w r v hw hr := by
    cases sz <;> simp only [simdScalarW?, v128ToRawId?, Option.some.injEq, reduceCtorEq] at hw hr <;>
      subst hw hr
    · exact (arm64RawRel_of_ge_0x100 cfg (by decide) _ _).mpr (arm64RawSimdRel_v128ToScalar .w8 v)
    · exact (arm64RawRel_of_ge_0x100 cfg (by decide) _ _).mpr (arm64RawSimdRel_v128ToScalar .w16 v)
    · exact (arm64RawRel_of_ge_0x100 cfg (by decide) _ _).mpr (arm64RawSimdRel_v128ToScalar .w32 v)
    · exact (arm64RawRel_of_ge_0x100 cfg (by decide) _ _).mpr (arm64RawSimdRel_v128ToScalar .w64 v)

/-- Decidable single-instruction AArch64 → V4 L1 checker dispatching across ALU/islands,
    exploded-flag/branchless-select, scalar memory/SP-adjust/PC-relative rules, and
    SIMD single-register loads/stores (`B8`/`H16`/`S32`/`D64`/`Q128`). -/
@[expose] def checkArm64Insn (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st : Arm64StepState) (ops : List Op) :
    Option Arm64StepState :=
  match checkArm64AluInsn lm cc insn st ops with
  | some st' => some st'
  | none =>
      match checkArm64FlagsInsn lm cc insn st ops with
      | some st' => some st'
      | none =>
          match checkArm64MemInsn lm cc pc insn st ops with
          | some st' => some st'
          | none => checkArm64SimdMemInsn lm cc insn st ops

/-- Parameterized soundness of `checkArm64Insn` over `arm64L0MachineOpt useTpidr`. -/
theorem checkArm64Insn_soundOpt (useTpidr : Bool) (lm : LeakModel) [IsErasedLeakModel lm] (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc : BitVec 64) (insn : Instr) (st st' : Arm64StepState)
    (ops : List Op)
    (hChk : checkArm64Insn lm cc pc insn st ops = some st')
    (hNoTp : useTpidr = false → insnUsesTpidr insn = false)
    (hcpu : AtomSep.instrSupportedBy .baseline insn = false →
      ctx ⊢ AtomSep.cpuProp (fun c => AtomSep.instrSupportedBy c insn = true) := by
      intro h; cases h) :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) insn st st' ops := by
  unfold checkArm64Insn at hChk
  cases hAlu : checkArm64AluInsn lm cc insn st ops with
  | some st1 =>
      rw [hAlu] at hChk
      cases hChk
      exact checkArm64AluInsn_soundOpt useTpidr lm ctx cc pc insn st st' ops hAlu hNoTp hcpu
  | none =>
      rw [hAlu] at hChk
      cases hFlg : checkArm64FlagsInsn lm cc insn st ops with
      | some st2 =>
          rw [hFlg] at hChk
          cases hChk
          exact checkArm64FlagsInsn_soundOpt useTpidr lm ctx cc pc insn st st' ops hFlg
      | none =>
          rw [hFlg] at hChk
          cases hMem : checkArm64MemInsn lm cc pc insn st ops with
          | some st3 =>
              rw [hMem] at hChk
              cases hChk
              exact checkArm64MemInsn_soundOpt useTpidr lm ctx cc pc insn st st' ops hMem hcpu
          | none =>
              rw [hMem] at hChk
              exact checkArm64SimdMemInsn_soundOpt useTpidr lm ctx cc pc insn st st' ops
                arm64SimdBitcastOk_proof hChk

/-- Soundness of `checkArm64Insn`: every accepted instruction satisfies `Arm64InsnSimOk`. -/
theorem checkArm64Insn_sound (lm : LeakModel) [IsErasedLeakModel lm] (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64Insn lm cc pc insn st ops = some st')
    (hcpu : AtomSep.instrSupportedBy .baseline insn = false →
      ctx ⊢ AtomSep.cpuProp (fun c => AtomSep.instrSupportedBy c insn = true) := by
      intro h; cases h) :
    Arm64InsnSimOk lm ctx cc pc (pc + 4#64) insn st st' ops :=
  checkArm64Insn_soundOpt true lm ctx cc pc insn st st' ops hChk (fun h => by cases h) hcpu

/-! ## 2. Greedy Prefix Splitter for Instruction-to-Op-Slice Partitioning -/

/-- Find the shortest prefix `ops1` of `revPref.reverse ++ rest` accepted by `checkArm64Insn`,
    returning `(st', ops1, ops2)` with `ops1 ++ ops2 = revPref.reverse ++ rest`. -/
@[expose] def findArm64InsnSplitAux (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st : Arm64StepState)
    (revPref : List Op) : List Op → Option (Arm64StepState × List Op × List Op)
  | [] =>
      let pref := revPref.reverse
      match checkArm64Insn lm cc pc insn st pref with
      | some st' => some (st', pref, [])
      | none => none
  | op :: more =>
      let pref := revPref.reverse
      match checkArm64Insn lm cc pc insn st pref with
      | some st' => some (st', pref, op :: more)
      | none => findArm64InsnSplitAux lm cc pc insn st (op :: revPref) more

/-- Top-level prefix splitter for `checkArm64Insn`. -/
@[expose] def findArm64InsnSplit (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st : Arm64StepState) (ops : List Op) :
    Option (Arm64StepState × List Op × List Op) :=
  findArm64InsnSplitAux lm cc pc insn st [] ops

private theorem findArm64InsnSplitAux_sound (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st st' : Arm64StepState)
    (revPref rest ops1 ops2 : List Op)
    (h : findArm64InsnSplitAux lm cc pc insn st revPref rest = some (st', ops1, ops2)) :
    checkArm64Insn lm cc pc insn st ops1 = some st' ∧ ops1 ++ ops2 = revPref.reverse ++ rest := by
  induction rest generalizing revPref with
  | nil =>
      unfold findArm64InsnSplitAux at h
      dsimp only at h
      cases hChk : checkArm64Insn lm cc pc insn st revPref.reverse with
      | none => rw [hChk] at h; cases h
      | some st1 =>
          rw [hChk] at h
          cases h
          exact ⟨hChk, rfl⟩
  | cons op more ih =>
      unfold findArm64InsnSplitAux at h
      dsimp only at h
      cases hChk : checkArm64Insn lm cc pc insn st revPref.reverse with
      | some st1 =>
          rw [hChk] at h
          cases h
          exact ⟨hChk, rfl⟩
      | none =>
          rw [hChk] at h
          have ⟨h1, h2⟩ := ih (op :: revPref) h
          refine ⟨h1, ?_⟩
          rw [h2]
          simp [List.reverse_cons, List.append_assoc]

theorem findArm64InsnSplit_sound (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st st' : Arm64StepState) (ops ops1 ops2 : List Op)
    (h : findArm64InsnSplit lm cc pc insn st ops = some (st', ops1, ops2)) :
    checkArm64Insn lm cc pc insn st ops1 = some st' ∧ ops1 ++ ops2 = ops :=
  findArm64InsnSplitAux_sound lm cc pc insn st st' [] ops ops1 ops2 h

/-! ## 3. Basic-Block Lowering Checker & `BlockSimOk` Proof -/

/-- Decidable recursive block-body checker walking `(pc, insn)` pairs from `curPc` against
    `remOps` and `term`:
    - Supports fused 2-instruction `ADRP`+`ADD` → `symAddr` (4-op guarded slice);
    - Supports all single-instruction ALU / flags / CSEL / memory / SP-adjust / `LDXR` /
      `MRS TPIDR_EL0` / pure `Arm64Raw` island rules via `findArm64InsnSplit`;
    - Supports all block terminators (`B`, `B.cond`, `CBZ`/`CBNZ`, `TBZ`/`TBNZ`, `RET`,
      `BRK`/`UDF`, exiting `SVC #0`) via `checkArm64Term`;
    - Supports fallthrough blocks (`Term.br` with 0 trailing branch insns) via
      `checkArm64Fallthrough`. -/
@[expose] def checkArm64BlockPairs (lm : LeakModel) (cc : CallConv Arm64Loc)
    (mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (curPc : BitVec 64) (st : Arm64StepState) (remOps : List Op) (term : Term) :
    List (BitVec 64 × Instr) → Bool
  | [] =>
      checkArm64Fallthrough mcfg entryLocs blkSpOff blkSaved blkRetState curPc st remOps term
  | [(pc, insn)] =>
      if pc != curPc then false
      else if checkArm64Term cc mcfg entryLocs blkSpOff blkSaved blkRetState
          pc insn st remOps term then true
      else
        match findArm64InsnSplit lm cc pc insn st remOps with
        | none => false
        | some (st', _ops1, ops2) =>
            checkArm64Fallthrough mcfg entryLocs blkSpOff blkSaved blkRetState
              (pc + 4#64) st' ops2 term
  | (pc1, insn1) :: (pc2, insn2) :: rest =>
      if pc1 != curPc then false
      else
        match (if pc2 == pc1 + 4#64 then
                 checkArm64AdrpAddPair cc pc1 insn1 insn2 st (remOps.take 4)
               else none) with
        | some st' =>
            checkArm64BlockPairs lm cc mcfg entryLocs blkSpOff blkSaved blkRetState
              (pc1 + 8#64) st' (remOps.drop 4) term rest
        | none =>
            match findArm64InsnSplit lm cc pc1 insn1 st remOps with
            | none => false
            | some (st', _ops1, ops2) =>
                checkArm64BlockPairs lm cc mcfg entryLocs blkSpOff blkSaved blkRetState
                  (pc1 + 4#64) st' ops2 term ((pc2, insn2) :: rest)

/-- Decidable whole-block checker for a `(mb, blk)` pair in `mcfg`, verifying that:
    1. `mcfg.blocks[blkId]? == some mb` (so `arm64CfgCode mcfg` supplies `arm64BlockCode mb`),
    2. `mb.staticPcs.length == mb.insns.length`, and
    3. `checkArm64BlockPairs` accepts `(mb.staticPcs.zip mb.insns)` from the block's entry
       `Arm64StepState` (`entryLocs blkId`, `blkSpOff blkId`, `blkSaved blkId`,
       `blkRetState blkId`, `blkSpills blkId`). -/
@[expose] def checkArm64Block (lm : LeakModel) (cc : CallConv Arm64Loc)
    (mcfgCode mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (blkSpills : BlockId → List SpillSlotDesc)
    (blkId : BlockId) (mb : MachBlock Instr) (blk : V4Block) : Bool :=
  match mcfgCode.blocks[blkId]? with
  | none => false
  | some mbCode =>
      (mbCode.addr == mb.addr) &&
      (mbCode.staticPcs.length == mbCode.insns.length) &&
      checkArm64BlockPairs lm cc mcfg entryLocs blkSpOff blkSaved blkRetState
        mbCode.addr
        { locMap := entryLocs blkId
          spOffset := blkSpOff blkId
          savedMap := blkSaved blkId
          retState := blkRetState blkId
          spills := blkSpills blkId }
        blk.ops blk.term (mbCode.staticPcs.zip mbCode.insns)

/-- Helper resource folding decoded-instruction witnesses over a `(pc, insn)` list. -/
@[expose] def arm64PairsCode (ps : List (BitVec 64 × Instr)) : AtomSep.SepProp :=
  ps.foldr (fun p acc => arm64DecodedAt p.1 p.2 ∗ acc) AtomSep.emp

private theorem l1Ctx_dup_extract {lm : LeakModel} {ctx P : AtomSep.SepProp}
    (h : ctx ⊢ P) :
    l1Ctx arm64L0Machine lm ctx ⊢ (l1Ctx arm64L0Machine lm ctx ∗ P) := by
  dsimp only [l1Ctx]
  ipm enter as [hPers, hDit]
  have hDup : AtomSep.pers ctx ⊢ (AtomSep.pers ctx ∗ P) :=
    AtomSep.IPM.instIpmLogicAtomSep.entails_trans
      (AtomSep.IPM.IsPersistent.dup (L := AtomSep.IPM.instIpmLogicAtomSep)
        (hp := AtomSep.IPM.instIsPersistentPers (L := AtomSep.IPM.instIpmLogicAtomSep) ctx)
        (AtomSep.pers ctx))
      (AtomSep.IPM.instIpmLogicAtomSep.sepConj_mono
        (AtomSep.IPM.instIpmLogicAtomSep.entails_refl _)
        (AtomSep.IPM.instIpmLogicAtomSep.entails_trans
          (AtomSep.IPM.instIpmLogicAtomSep.pers_elim ctx) h))
  ipm have [hPers', hP] consuming hPers by hDup
  ipm frame!

private theorem arm64_sim_insn_append
    {lm : LeakModel} {ctx : AtomSep.SepProp} {cc : CallConv Arm64Loc}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fs : FrameState Arm64Loc}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {insn : Instr} {st st' : Arm64StepState}
    {ops1 ops2 : List Op} {env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} {k : List Val → AtomSep.SepProp}
    {cont : BitVec 64 → AtomSep.SepProp}
    (h1 : Arm64InsnSimOk lm ctx cc pc nextPc insn st st' ops1)
    (h2 : ∀ (s' : _root_.Arm64.State) (env' : List Val) (tr' : List (AsmCore.Effect RegWidth)),
      (l1Ctx arm64L0Machine lm ctx ∗
        L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops2 env' k) ⊢
      arm64L0Machine.wpAtEff onExit nextPc cont)
    (hMode : ctx ⊢ arm64ModeCtx lm)
    (hCode : ctx ⊢ arm64DecodedAt pc insn) :
    (l1Ctx arm64L0Machine lm ctx ∗
      L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit (ops1 ++ ops2) env k) ⊢
    arm64L0Machine.wpAtEff onExit pc cont := by
  refine sim_ops_append arm64L0Machine lm ctx envCtx cfg cc
    (fs.withSpOffset st.spOffset) (fs.withSpOffset st'.spOffset) rfl
    onExit pc nextPc st.locMap st'.locMap st.savedMap st'.savedMap st.retState st'.retState
    ops1 ops2 env tr s k cont ?_ h2
  have hStep :
      (l1Ctx arm64L0Machine lm ctx ∗
        arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
        L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st.spOffset)
          st.locMap st.savedMap st.retState env tr s ∗
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops1 env
          (fun env' => wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops2 env' k)) ⊢
      arm64L0Machine.wpAtEffAt onExit pc nextPc
        (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st'.spOffset)
            st'.locMap st'.savedMap st'.retState env' tr' s' ∗
          wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops2 env' k) :=
    h1 envCtx cfg fs onExit env tr s
      (fun env' => wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops2 env' k)
  dsimp only [FrameState.withSpOffset]
  ipm enter as [hCtx, hRel, hWp]
  ipm have [hCtx1, hM] consuming hCtx by l1Ctx_dup_extract hMode
  ipm have [hCtx2, hD] consuming hCtx1 by l1Ctx_dup_extract hCode
  ipm goal apply by hStep
  ipm frame!
  ipm goal exact hRel

private theorem arm64_sim_pair_append
    {lm : LeakModel} {ctx : AtomSep.SepProp} {cc : CallConv Arm64Loc}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fs : FrameState Arm64Loc}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc : BitVec 64} {insn1 insn2 : Instr} {st st' : Arm64StepState}
    {ops1 ops2 : List Op} {env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} {k : List Val → AtomSep.SepProp}
    {cont : BitVec 64 → AtomSep.SepProp}
    (h1 : checkArm64AdrpAddPair cc pc insn1 insn2 st ops1 = some st')
    (h2 : ∀ (s' : _root_.Arm64.State) (env' : List Val) (tr' : List (AsmCore.Effect RegWidth)),
      (l1Ctx arm64L0Machine lm ctx ∗
        L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops2 env' k) ⊢
      arm64L0Machine.wpAtEff onExit (pc + 8#64) cont)
    (hMode : ctx ⊢ arm64ModeCtx lm)
    (hCode1 : ctx ⊢ arm64DecodedAt pc insn1)
    (hCode2 : ctx ⊢ arm64DecodedAt (pc + 4#64) insn2) :
    (l1Ctx arm64L0Machine lm ctx ∗
      L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit (ops1 ++ ops2) env k) ⊢
    arm64L0Machine.wpAtEff onExit pc cont := by
  refine sim_ops_append arm64L0Machine lm ctx envCtx cfg cc
    (fs.withSpOffset st.spOffset) (fs.withSpOffset st'.spOffset) rfl
    onExit pc (pc + 8#64) st.locMap st'.locMap st.savedMap st'.savedMap st.retState st'.retState
    ops1 ops2 env tr s k cont ?_ h2
  have hStep := checkArm64AdrpAddPair_sound lm ctx cc pc insn1 insn2 st st' ops1 h1
    envCtx cfg fs onExit env tr s
    (fun env' => wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops2 env' k)
  dsimp only [FrameState.withSpOffset]
  ipm enter as [hCtx, hRel, hWp]
  ipm have [hCtx1, hM] consuming hCtx by l1Ctx_dup_extract hMode
  ipm have [hCtx2, hD1] consuming hCtx1 by l1Ctx_dup_extract hCode1
  ipm have [hCtx3, hD2] consuming hCtx2 by l1Ctx_dup_extract hCode2
  ipm goal apply by hStep
  ipm frame!
  ipm goal exact hRel

private theorem arm64PairsCode_head {p : BitVec 64 × Instr} {rest : List (BitVec 64 × Instr)} :
    arm64PairsCode (p :: rest) ⊢ arm64DecodedAt p.1 p.2 := by
  dsimp only [arm64PairsCode, List.foldr]
  ipm enter as [h, _]
  ipm goal exact h

private theorem arm64PairsCode_tail {p : BitVec 64 × Instr} {rest : List (BitVec 64 × Instr)} :
    arm64PairsCode (p :: rest) ⊢ arm64PairsCode rest := by
  dsimp only [arm64PairsCode, List.foldr]
  ipm enter as [_, h]
  ipm goal exact h

private theorem checkArm64BlockPairs_sound
    (lm : LeakModel) [IsErasedLeakModel lm] (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (blkId : BlockId) (term : Term)
    (hMode : ctx ⊢ arm64ModeCtx lm)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (post tailPost : List Val → AtomSep.SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (jump : BlockId → List Val → AtomSep.SepProp) (cont : BitVec 64 → AtomSep.SepProp)
    (hJump : ∀ (tgt : BlockId) (tgtArgs : List Val) (tgtMb : MachBlock Instr)
        (tr' : List (AsmCore.Effect RegWidth)) (s' : _root_.Arm64.State),
      tgt ∈ termTargets term →
      mcfg.blocks[tgt]? = some tgtMb →
      (l1Ctx arm64L0Machine lm ctx ∗
        L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset (blkSpOff tgt))
          (entryLocs tgt) (blkSaved tgt) (blkRetState tgt) tgtArgs.reverse tr' s' ∗
        jump tgt tgtArgs) ⊢
      arm64L0Machine.wpAtEff onExit tgtMb.addr cont)
    (hExit : ∀ pc', L1ExitRel arm64L0Machine lm cfg cc fs post tailPost pc' ⊢ cont pc') :
    ∀ (ps : List (BitVec 64 × Instr)) (curPc : BitVec 64) (st : Arm64StepState)
      (remOps : List Op) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
      (s : _root_.Arm64.State),
      (ctx ⊢ arm64PairsCode ps) →
      (∀ p ∈ ps, AtomSep.instrSupportedBy .baseline p.2 = false →
        ctx ⊢ AtomSep.cpuProp (fun c => AtomSep.instrSupportedBy c p.2 = true)) →
      checkArm64BlockPairs lm cc mcfg entryLocs blkSpOff blkSaved blkRetState
        curPc st remOps term ps = true →
      (l1Ctx arm64L0Machine lm ctx ∗
        L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st.spOffset)
          st.locMap st.savedMap st.retState env tr s ∗
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit remOps env fun env' =>
          wpTerm arm64V4Arch lm envCtx blkId jump post tailPost term env') ⊢
      arm64L0Machine.wpAtEff onExit curPc cont := by
  intro ps
  suffices hAll : ∀ (n : Nat) (ps : List (BitVec 64 × Instr)), ps.length ≤ n →
      ∀ (curPc : BitVec 64) (st : Arm64StepState)
        (remOps : List Op) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
        (s : _root_.Arm64.State),
        (ctx ⊢ arm64PairsCode ps) →
        (∀ p ∈ ps, AtomSep.instrSupportedBy .baseline p.2 = false →
          ctx ⊢ AtomSep.cpuProp (fun c => AtomSep.instrSupportedBy c p.2 = true)) →
        checkArm64BlockPairs lm cc mcfg entryLocs blkSpOff blkSaved blkRetState
          curPc st remOps term ps = true →
        (l1Ctx arm64L0Machine lm ctx ∗
          L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st.spOffset)
            st.locMap st.savedMap st.retState env tr s ∗
          wpOps arm64V4Arch lm envCtx cfg fs.ab onExit remOps env fun env' =>
            wpTerm arm64V4Arch lm envCtx blkId jump post tailPost term env') ⊢
        arm64L0Machine.wpAtEff onExit curPc cont from
    hAll ps.length ps (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
      intro ps hLe curPc st remOps env tr s _hCode _hCpu hChk
      cases ps with
      | nil =>
          simp only [checkArm64BlockPairs] at hChk
          exact checkArm64Fallthrough_sound lm ctx cc mcfg entryLocs blkSpOff blkSaved blkRetState
            blkId curPc st remOps term hChk envCtx cfg fs post tailPost onExit jump cont
            env tr s hJump
      | cons _ _ => simp at hLe
  | succ n ih =>
    intro ps hLe curPc st remOps env tr s hCode hCpu hChk
    match ps with
    | [] =>
        simp only [checkArm64BlockPairs] at hChk
        exact checkArm64Fallthrough_sound lm ctx cc mcfg entryLocs blkSpOff blkSaved blkRetState
          blkId curPc st remOps term hChk envCtx cfg fs post tailPost onExit jump cont
          env tr s hJump
    | [(pc, insn)] =>
        simp only [checkArm64BlockPairs] at hChk
        by_cases hPc : pc = curPc
        · subst hPc
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hChk
          by_cases hTerm : checkArm64Term cc mcfg entryLocs blkSpOff blkSaved blkRetState
              pc insn st remOps term = true
          · have hTermSim := checkArm64Term_sound lm ctx cc mcfg entryLocs blkSpOff blkSaved
              blkRetState blkId pc insn st remOps term hTerm
              envCtx cfg fs post tailPost onExit jump cont env tr s hJump hExit
            have hCodeHead : ctx ⊢ arm64DecodedAt pc insn :=
              AtomSep.IPM.instIpmLogicAtomSep.entails_trans hCode arm64PairsCode_head
            ipm enter as [hCtx, hRel, hWp]
            ipm have [hCtx1, hM] consuming hCtx by l1Ctx_dup_extract hMode
            ipm have [hCtx2, hD] consuming hCtx1 by l1Ctx_dup_extract hCodeHead
            ipm goal apply by hTermSim
            ipm frame!
          · simp only [hTerm, Bool.false_eq_true, ↓reduceIte] at hChk
            cases hSplit : findArm64InsnSplit lm cc pc insn st remOps with
            | none => rw [hSplit] at hChk; cases hChk
            | some r =>
                rcases r with ⟨st', ops1, ops2⟩
                rw [hSplit] at hChk
                have ⟨hInsn, hApp⟩ := findArm64InsnSplit_sound lm cc pc insn st st' remOps ops1 ops2 hSplit
                rw [← hApp]
                have hCodeHead : ctx ⊢ arm64DecodedAt pc insn :=
                  AtomSep.IPM.instIpmLogicAtomSep.entails_trans hCode arm64PairsCode_head
                exact arm64_sim_insn_append
                  (checkArm64Insn_sound lm ctx cc pc insn st st' ops1 hInsn
                    (hCpu (pc, insn) (List.mem_singleton.mpr rfl)))
                  (fun s' env' tr' =>
                    checkArm64Fallthrough_sound lm ctx cc mcfg entryLocs blkSpOff blkSaved
                      blkRetState blkId (pc + 4#64) st' ops2 term hChk
                      envCtx cfg fs post tailPost onExit jump cont env' tr' s' hJump)
                  hMode hCodeHead
        · have hNe : (pc != curPc) = true := bne_iff_ne.mpr hPc
          simp [hNe] at hChk
    | (pc1, insn1) :: (pc2, insn2) :: rest =>
        simp only [checkArm64BlockPairs] at hChk
        by_cases hPc : pc1 = curPc
        · subst hPc
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hChk
          have hCode1 : ctx ⊢ arm64DecodedAt pc1 insn1 :=
            AtomSep.IPM.instIpmLogicAtomSep.entails_trans hCode arm64PairsCode_head
          have hCodeTail1 : ctx ⊢ arm64PairsCode ((pc2, insn2) :: rest) :=
            AtomSep.IPM.instIpmLogicAtomSep.entails_trans hCode arm64PairsCode_tail
          cases hPair : (if pc2 == pc1 + 4#64 then
              checkArm64AdrpAddPair cc pc1 insn1 insn2 st (remOps.take 4) else none) with
          | some st' =>
              rw [hPair] at hChk
              have hPc2 : pc2 = pc1 + 4#64 := by
                by_cases h : pc2 == pc1 + 4#64
                · exact eq_of_beq h
                · simp [h] at hPair
              subst hPc2
              simp only [beq_self_eq_true, ↓reduceIte] at hPair
              have hCode2 : ctx ⊢ arm64DecodedAt (pc1 + 4#64) insn2 :=
                AtomSep.IPM.instIpmLogicAtomSep.entails_trans hCodeTail1 arm64PairsCode_head
              have hCodeTail2 : ctx ⊢ arm64PairsCode rest :=
                AtomSep.IPM.instIpmLogicAtomSep.entails_trans hCodeTail1 arm64PairsCode_tail
              have hApp : remOps.take 4 ++ remOps.drop 4 = remOps := List.take_append_drop 4 remOps
              rw [← hApp]
              exact arm64_sim_pair_append hPair
                (fun s' env' tr' =>
                  ih rest (by simp only [List.length_cons] at hLe; omega)
                    (pc1 + 8#64) st' (remOps.drop 4) env' tr' s' hCodeTail2
                    (fun p hp => hCpu p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))) hChk)
                hMode hCode1 hCode2
          | none =>
              rw [hPair] at hChk
              cases hSplit : findArm64InsnSplit lm cc pc1 insn1 st remOps with
              | none => rw [hSplit] at hChk; cases hChk
              | some r =>
                  rcases r with ⟨st', ops1, ops2⟩
                  rw [hSplit] at hChk
                  have ⟨hInsn, hApp⟩ :=
                    findArm64InsnSplit_sound lm cc pc1 insn1 st st' remOps ops1 ops2 hSplit
                  rw [← hApp]
                  exact arm64_sim_insn_append
                    (checkArm64Insn_sound lm ctx cc pc1 insn1 st st' ops1 hInsn
                      (hCpu (pc1, insn1) (List.mem_cons_self ..)))
                    (fun s' env' tr' =>
                      ih ((pc2, insn2) :: rest) (by simp only [List.length_cons] at hLe ⊢; omega)
                        (pc1 + 4#64) st' ops2 env' tr' s' hCodeTail1
                        (fun p hp => hCpu p (List.mem_cons_of_mem _ hp)) hChk)
                    hMode hCode1
        · have hNe : (pc1 != curPc) = true := bne_iff_ne.mpr hPc
          simp [hNe] at hChk

/-- True iff every instruction in `mb` is supported by CPU profile `c`. -/
@[expose] def arm64BlockSupportedBy (c : _root_.Arm64.CpuProfile) (mb : MachBlock Instr) : Bool :=
  mb.insns.all (AtomSep.instrSupportedBy c)

/-- True iff every instruction across all blocks of `mcfg` is supported by CPU profile `c`. -/
@[expose] def arm64CfgSupportedBy (c : _root_.Arm64.CpuProfile) (mcfg : MachCFG Instr) : Bool :=
  mcfg.blocks.all (arm64BlockSupportedBy c)

/-- Persistent decoded-CFG context extended with `AtomSep.cpuProp` guaranteeing every
    instruction in `mcfg` is supported by the executing CPU profile. -/
@[expose] def arm64CfgCtxCpu (lm : LeakModel) (mcfg : MachCFG Instr) : AtomSep.SepProp :=
  arm64CfgCtx lm mcfg ∗ AtomSep.cpuProp (fun c => arm64CfgSupportedBy c mcfg = true)

instance sepPersistent_arm64CfgCtxCpu (lm : LeakModel) (mcfg : MachCFG Instr) :
    AtomSep.SepPersistent (arm64CfgCtxCpu lm mcfg) := by
  unfold arm64CfgCtxCpu; infer_instance

private theorem arm64CfgSupportedBy_mem {c : _root_.Arm64.CpuProfile} {mcfg : MachCFG Instr}
    {blkId : BlockId} {mb : MachBlock Instr} {insn : Instr}
    (hCfg : arm64CfgSupportedBy c mcfg = true)
    (hMb : mcfg.blocks[blkId]? = some mb)
    (hInsn : insn ∈ mb.insns) :
    AtomSep.instrSupportedBy c insn = true := by
  have hMem : mb ∈ mcfg.blocks := List.mem_of_getElem? hMb
  have hBlk : arm64BlockSupportedBy c mb = true := (List.all_eq_true.mp hCfg) mb hMem
  exact (List.all_eq_true.mp hBlk) insn hInsn

/-- Context-generic block-simulation soundness theorem for `checkArm64Block`. -/
theorem checkArm64Block_sound_ctx (lm : LeakModel) [hErased : IsErasedLeakModel lm]
    (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (mcfgCode mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (blkSpills : BlockId → List SpillSlotDesc)
    (blkId : BlockId) (mb : MachBlock Instr) (blk : V4Block)
    (hMode : ctx ⊢ arm64ModeCtx lm)
    (hCodeCfg : ctx ⊢ arm64CfgCode mcfgCode)
    (hCpu : ∀ mbCode, mcfgCode.blocks[blkId]? = some mbCode → ∀ insn ∈ mbCode.insns,
      AtomSep.instrSupportedBy .baseline insn = false →
      ctx ⊢ AtomSep.cpuProp (fun c => AtomSep.instrSupportedBy c insn = true))
    (hChk : checkArm64Block lm cc mcfgCode mcfg entryLocs blkSpOff blkSaved blkRetState blkSpills
      blkId mb blk = true) :
    BlockSimOk arm64L0Machine lm ctx cc mcfg
      entryLocs blkSpOff blkSaved blkRetState blkId mb blk := by
  haveI : StaticLeakModel arm64V4Arch lm := by rw [hErased.eq_erased]; infer_instance
  unfold checkArm64Block at hChk
  cases hMb : mcfgCode.blocks[blkId]? with
  | none => rw [hMb] at hChk; cases hChk
  | some mbCode =>
      rw [hMb] at hChk
      simp only [Bool.and_eq_true, beq_iff_eq] at hChk
      rcases hChk with ⟨⟨hAddr, _hLen⟩, hPairs⟩
      intro envCtx cfg fs post tailPost onExit jump cont args tr s hJump hExit
      rw [← hAddr]
      refine sim_blockEntry arm64L0Machine lm ctx cfg cc
        (fs.withSpOffset (blkSpOff blkId)) (entryLocs blkId) (blkSaved blkId) (blkRetState blkId)
        args.reverse tr s blkId rfl
        (wpOps arm64V4Arch lm envCtx cfg fs.ab onExit blk.ops args.reverse fun env' =>
          wpTerm arm64V4Arch lm envCtx blkId jump post tailPost blk.term env')
        onExit mbCode.addr cont ?_
      have hCode : ctx ⊢ arm64PairsCode (mbCode.staticPcs.zip mbCode.insns) :=
        AtomSep.Entails.trans hCodeCfg (arm64CfgCode_extract_block hMb)
      exact checkArm64BlockPairs_sound lm ctx cc mcfg
        entryLocs blkSpOff blkSaved blkRetState blkId blk.term
        hMode envCtx cfg fs post tailPost onExit jump cont hJump hExit
        (mbCode.staticPcs.zip mbCode.insns) mbCode.addr
        { locMap := entryLocs blkId
          spOffset := blkSpOff blkId
          savedMap := blkSaved blkId
          retState := blkRetState blkId
          spills := blkSpills blkId }
        blk.ops args.reverse tr s hCode
        (fun p hp => hCpu mbCode hMb p.2 (List.of_mem_zip hp).2) hPairs

/-- Main block-simulation soundness theorem over `arm64CfgCtxCpu lm mcfgCode` (supports arbitrary
    CPU feature instructions covered by `arm64CfgSupportedBy`). -/
theorem checkArm64Block_sound_cpu (lm : LeakModel) [IsErasedLeakModel lm] (cc : CallConv Arm64Loc)
    (mcfgCode mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (blkSpills : BlockId → List SpillSlotDesc)
    (blkId : BlockId) (mb : MachBlock Instr) (blk : V4Block)
    (hChk : checkArm64Block lm cc mcfgCode mcfg entryLocs blkSpOff blkSaved blkRetState blkSpills
      blkId mb blk = true) :
    BlockSimOk arm64L0Machine lm (arm64CfgCtxCpu lm mcfgCode) cc mcfg
      entryLocs blkSpOff blkSaved blkRetState blkId mb blk :=
  checkArm64Block_sound_ctx lm (arm64CfgCtxCpu lm mcfgCode) cc mcfgCode mcfg
    entryLocs blkSpOff blkSaved blkRetState blkSpills blkId mb blk
    (AtomSep.Entails.trans (AtomSep.sepConj_elim_left _ _) (AtomSep.sepConj_elim_left _ _))
    (AtomSep.Entails.trans (AtomSep.sepConj_elim_left _ _) (AtomSep.sepConj_elim_right _ _))
    (fun _ hMb _ hInsn _ =>
      AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _)
        (AtomSep.cpuProp_mono fun _ hCfg => arm64CfgSupportedBy_mem hCfg hMb hInsn))
    hChk

/-- Main block-simulation soundness theorem: whenever `checkArm64Block` returns `true` for a
    baseline block `(blkId, mb, blk)` in `mcfg`, `BlockSimOk` holds over `arm64L0Machine` with
    context `arm64CfgCtx lm mcfg`. -/
theorem checkArm64Block_sound (lm : LeakModel) [IsErasedLeakModel lm] (cc : CallConv Arm64Loc)
    (mcfgCode mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (blkSpills : BlockId → List SpillSlotDesc)
    (blkId : BlockId) (mb : MachBlock Instr) (blk : V4Block)
    (hChk : checkArm64Block lm cc mcfgCode mcfg entryLocs blkSpOff blkSaved blkRetState blkSpills
      blkId mb blk = true)
    (hCpu : arm64CfgSupportedBy .baseline mcfgCode = true := by decide) :
    BlockSimOk arm64L0Machine lm (arm64CfgCtx lm mcfgCode) cc mcfg
      entryLocs blkSpOff blkSaved blkRetState blkId mb blk :=
  checkArm64Block_sound_ctx lm (arm64CfgCtx lm mcfgCode) cc mcfgCode mcfg
    entryLocs blkSpOff blkSaved blkRetState blkSpills blkId mb blk
    (AtomSep.sepConj_elim_left _ _)
    (AtomSep.sepConj_elim_right _ _)
    (fun _ hMb _ hInsn hFalse => by
      have hTrue := arm64CfgSupportedBy_mem hCpu hMb hInsn
      rw [hTrue] at hFalse; cases hFalse)
    hChk

/-! ## 4. Non-Exiting `SVC #0` Block Checker (`onExit = fun _ _ => False`) -/

/-- Single-instruction checker extending `checkArm64Insn` with non-exiting Linux syscalls
    (`SVC #0` → `[.syscall nrVar sysArgs]`) for subroutine verification (`onExit = False`). -/
@[expose] def checkArm64NoExitInsn (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st : Arm64StepState) (ops : List Op) :
    Option Arm64StepState :=
  match checkArm64Insn lm cc pc insn st ops with
  | some st' => some st'
  | none =>
      match insn with
      | .system isSgi imm16 =>
          if !isSgi && imm16 == 0#16 then
            match ops with
            | [op] =>
                match op with
                | .syscall nrVar sysArgs =>
                    let lm' := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) Arm64Loc.x0 0
                    let stNext : Arm64StepState := { st with locMap := lm' }
                    if checkArm64SvcNoExitInsn cc insn st stNext [.syscall nrVar sysArgs] then some stNext
                    else none
                | _ => none
            | _ => none
          else none
      | _ => none

theorem checkArm64NoExitInsn_sound (lm : LeakModel) [IsErasedLeakModel lm] (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64NoExitInsn lm cc pc insn st ops = some st')
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
    (k : List Val → AtomSep.SepProp)
    (hcpu : AtomSep.instrSupportedBy .baseline insn = false →
      ctx ⊢ AtomSep.cpuProp (fun c => AtomSep.instrSupportedBy c insn = true) := by
      intro h; cases h) :
    (l1Ctx arm64L0Machine lm ctx ∗
      arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState env tr s ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab (fun _ _ => False) ops env k) ⊢
    arm64L0Machine.wpAtEffAt (fun _ _ => False) pc (pc + 4#64)
      (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
        L1StepRel arm64L0Machine lm cfg cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState env' tr' s' ∗
        k env') := by
  unfold checkArm64NoExitInsn at hChk
  cases hBase : checkArm64Insn lm cc pc insn st ops with
  | some st1 =>
      rw [hBase] at hChk
      cases hChk
      exact checkArm64Insn_sound lm ctx cc pc insn st st' ops hBase hcpu
        envCtx cfg fs (fun _ _ => False) env tr s k
  | none =>
      rw [hBase] at hChk
      cases insn with
      | system isSgi imm16 =>
          cases isSgi with
          | true => cases hChk
          | false =>
              cases hImm : (imm16 == 0#16) with
              | false => simp only [hImm, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hChk; cases hChk
              | true =>
                  have hImm0 : imm16 = 0#16 := beq_iff_eq.mp hImm
                  subst hImm0
                  simp only [beq_self_eq_true, Bool.not_false, Bool.true_and, ↓reduceIte] at hChk
                  cases ops with
                  | nil => cases hChk
                  | cons op rest =>
                      cases rest with
                      | cons _ _ => cases hChk
                      | nil =>
                          cases op with
                          | syscall nrVar sysArgs =>
                              dsimp only at hChk
                              split at hChk
                              · rename_i hSvc
                                cases hChk
                                exact checkArm64SvcNoExitInsn_sound lm ctx cc pc
                                  (.system false 0#16) st _ [.syscall nrVar sysArgs] hSvc
                                  envCtx cfg fs env tr s k
                              · cases hChk
                          | _ => cases hChk
      | _ => cases hChk

/-! ## 5. Monitor-Tracked Instruction & Block Lowering (`BlockSimOkMon`) -/

/-- True iff a single V4 `Op` deterministically clears the exclusive monitor (`mon → none`)
    and coincides with `wpOp` on `k none`. -/
@[expose] def opClearsMon : Op → Bool
  | .store .. | .storeAtm .. | .rmwAtm .. | .casAtm .. => true
  | _ => false

/-- True iff every op in `ops` either preserves or clears the exclusive monitor, and at least one
    op clears it (so `wpOpsM` deterministically transitions any `mon` to `none`). -/
@[expose] def opsTransitionToNone (ops : List Op) : Bool :=
  ops.all (fun o => opPreservesMon o || opClearsMon o) && ops.any opClearsMon

private theorem arm64_wpOpsM_eq_wpOps_of_presOrClearsMon_none
    (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (ops : List Op) (env : List Val)
    (k : Option (BitVec 64 × Nat) → List Val → AtomSep.SepProp)
    (hAll : ∀ op ∈ ops, (opPreservesMon op || opClearsMon op) = true) :
    wpOpsM arm64V4Arch lm envCtx cfg ab onExit none ops env k =
      wpOps arm64V4Arch lm envCtx cfg ab onExit ops env (k none) := by
  induction ops generalizing env with
  | nil => rfl
  | cons op rest ih =>
      have hHead := hAll op (List.mem_cons_self ..)
      have hTail : ∀ o ∈ rest, (opPreservesMon o || opClearsMon o) = true :=
        fun o ho => hAll o (List.mem_cons_of_mem _ ho)
      dsimp only [wpOpsM, wpOps]
      have hRest : ∀ e', wpOpsM arm64V4Arch lm envCtx cfg ab onExit none rest e' k =
          wpOps arm64V4Arch lm envCtx cfg ab onExit rest e' (k none) := fun e' => ih e' hTail
      cases op <;> simp [opPreservesMon, opClearsMon] at hHead <;>
        dsimp only [wpOpM, wpOp] <;> simp only [hRest]

private theorem arm64_wpOpsM_eq_wpOps_of_transitionToNone
    (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (mon : Option (BitVec 64 × Nat)) (ops : List Op) (env : List Val)
    (k : Option (BitVec 64 × Nat) → List Val → AtomSep.SepProp)
    (hTrans : opsTransitionToNone ops = true) :
    wpOpsM arm64V4Arch lm envCtx cfg ab onExit mon ops env k =
      wpOps arm64V4Arch lm envCtx cfg ab onExit ops env (k none) := by
  unfold opsTransitionToNone at hTrans
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hTrans
  rcases hTrans with ⟨hAll, hAny⟩
  induction ops generalizing env with
  | nil => rcases hAny with ⟨_, hMem, _⟩; cases hMem
  | cons op rest ih =>
      have hHead := hAll op (List.mem_cons_self ..)
      have hTail : ∀ o ∈ rest, (opPreservesMon o || opClearsMon o) = true :=
        fun o ho => hAll o (List.mem_cons_of_mem _ ho)
      dsimp only [wpOpsM, wpOps]
      cases hC : opClearsMon op with
      | true =>
          have hRest : ∀ e', wpOpsM arm64V4Arch lm envCtx cfg ab onExit none rest e' k =
              wpOps arm64V4Arch lm envCtx cfg ab onExit rest e' (k none) :=
            fun e' => arm64_wpOpsM_eq_wpOps_of_presOrClearsMon_none lm envCtx cfg ab onExit rest e' k hTail
          cases op <;> simp [opClearsMon] at hC <;> dsimp only [wpOpM, wpOp] <;> simp only [hRest]
      | false =>
          have hP : opPreservesMon op = true := by simpa [hC] using hHead
          have hAnyRest : ∃ x ∈ rest, opClearsMon x = true := by
            rcases hAny with ⟨x, hx, hxc⟩
            rcases List.mem_cons.mp hx with rfl | hx'
            · rw [hC] at hxc; cases hxc
            · exact ⟨x, hx', hxc⟩
          have hRest : ∀ e', wpOpsM arm64V4Arch lm envCtx cfg ab onExit mon rest e' k =
              wpOps arm64V4Arch lm envCtx cfg ab onExit rest e' (k none) :=
            fun e' => ih e' hTail hAnyRest
          cases op <;> simp [opPreservesMon] at hP <;> dsimp only [wpOpM, wpOp] <;> simp only [hRest]

private theorem arm64InsnSimOkMonOpt_of_noneOpt_clearsMon
    {useTpidr : Bool} {lm : LeakModel} {ctx : AtomSep.SepProp} {cc : CallConv Arm64Loc}
    {pc nextPc : BitVec 64} {insn : Instr} {st st' : Arm64StepState} {ops : List Op}
    (hTrans : opsTransitionToNone ops = true)
    (hSim : Arm64InsnSimOkOpt useTpidr lm ctx cc pc nextPc insn st st' ops) :
    Arm64InsnSimOkMonOpt useTpidr lm ctx cc pc nextPc insn st st' ops := by
  intro envCtx cfg fs onExit mon env tr s k
  rw [arm64_wpOpsM_eq_wpOps_of_transitionToNone lm envCtx cfg fs.ab onExit mon ops env k hTrans]
  refine AtomSep.Entails.trans (show _ ⊢
    L1StepRelMon (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
      st.locMap st.savedMap st.retState mon env tr s ∗
    (l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗ arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
      wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env (k none)) by sep_perm) ?_
  refine l1StepRelMon_forget_wpAtEffAt (arm64L0MachineOpt useTpidr) lm cfg cc
    { fs with spOffset := st.spOffset } st.locMap st.savedMap st.retState mon env tr s ?_
  have hBase := hSim envCtx cfg fs onExit env tr s (k none)
  refine AtomSep.Entails.trans (by change (_ ∗ _) ⊢ _; sep_perm : _ ⊢
    l1Ctx (arm64L0MachineOpt useTpidr) lm ctx ∗ arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
    L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
      st.locMap st.savedMap st.retState env tr s ∗
    wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env (k none)) ?_
  refine AtomSep.Entails.trans hBase
    ((arm64L0MachineOpt useTpidr).wpAtEffAt_conseq (AtomSep.Entails.refl _) (AtomSep.Entails.refl _) ?_)
  refine AtomSep.sepExists_elim fun s' => AtomSep.sepExists_elim fun env' => AtomSep.sepExists_elim fun tr' => ?_
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ s')
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ none)
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ env')
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ tr')
  simp only [L1StepRelMon, L1StepRel, arm64L0MachineOpt]
  exact AtomSep.Entails.refl _

/-- True iff `insn` preserves the exclusive monitor state (`mon → mon`) under `checkArm64InsnMon`
    (excludes `CLREX`, `LDXR`, `STXR`, stores `STR`/`STP`/`STLR`, and LSE atomics `CAS`/`atomicRmw`). -/
@[expose] def arm64InsnIsMonPreserving : Instr → Bool
  | .barrier _ 2#3 | .ldxr .. | .stxr .. | .str .. | .stp .. | .ldarStlr _ false ..
  | .cas .. | .atomicRmw .. => false
  | _ => true

/-- Monitor-tracked single-instruction AArch64 → V4 L1 checker supporting `LDXR` (`mon → some (ea, sz)`),
    `STXR` (`mon = some (ea, sz) → none`), store/atomic ops (`mon → none`), and all
    monitor-preserving ALU/Flags/Mem instructions. -/
@[expose] def checkArm64InsnMon (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st : Arm64StepState) (ops : List Op) :
    Option Arm64StepState :=
  match insn with
  | .ldxr sz acq rn rt => checkLdxrInsn cc sz acq rn rt st ops
  | .stxr .. => checkArm64StxrInsn lm cc insn st ops
  | _ =>
      if arm64InsnIsMonPreserving insn && ops.all opPreservesMon then
        match checkArm64AluInsn lm cc insn st ops with
        | some st' => some st'
        | none =>
            match checkArm64FlagsInsn lm cc insn st ops with
            | some st' => some st'
            | none => checkArm64MemInsn lm cc pc insn st ops
      else if opsTransitionToNone ops then
        checkArm64MemInsn lm cc pc insn st ops
      else none

/-- Parameterized monitor-tracked soundness of `checkArm64InsnMon` over `arm64L0MachineOpt`. -/
theorem checkArm64InsnMon_soundOpt (useTpidr : Bool) (lm : LeakModel) [IsErasedLeakModel lm] (ctx : AtomSep.SepProp)
    (cc : CallConv Arm64Loc) (pc : BitVec 64) (insn : Instr) (st st' : Arm64StepState)
    (ops : List Op)
    (hChk : checkArm64InsnMon lm cc pc insn st ops = some st')
    (hNoTp : useTpidr = false → insnUsesTpidr insn = false)
    (hcpu : AtomSep.instrSupportedBy .baseline insn = false →
      ctx ⊢ AtomSep.cpuProp (fun c => AtomSep.instrSupportedBy c insn = true) := by
      intro h; cases h) :
    Arm64InsnSimOkMonOpt useTpidr lm ctx cc pc (pc + 4#64) insn st st' ops := by
  unfold checkArm64InsnMon at hChk
  split at hChk
  · rename_i sz acq rn rt
    exact checkLdxrInsn_soundMonOpt useTpidr lm ctx cc pc sz acq rn rt st st' ops hChk
  · rename_i sz rel rs rn rt
    exact checkArm64StxrInsn_eff_soundOpt useTpidr lm ctx cc pc (.stxr sz rel rs rn rt) st st' ops hChk
  · split at hChk
    · rename_i hCond
      simp only [Bool.and_eq_true] at hCond
      have hPres : ∀ op ∈ ops, opPreservesMon op = true := List.all_eq_true.mp hCond.2
      have hNotClrex : ∀ crm, insn ≠ Instr.barrier crm 2#3 := by
        intro crm hEq; rw [hEq] at hCond; simp [arm64InsnIsMonPreserving] at hCond
      have hNotStr : ∀ sz rt addr, insn ≠ Instr.str sz rt addr := by
        intro sz rt addr hEq; rw [hEq] at hCond; simp [arm64InsnIsMonPreserving] at hCond
      have hNotStp : ∀ w rt1 rt2 addr, insn ≠ Instr.stp w rt1 rt2 addr := by
        intro w rt1 rt2 addr hEq; rw [hEq] at hCond; simp [arm64InsnIsMonPreserving] at hCond
      have hNotStlr : ∀ sz rn rt, insn ≠ Instr.ldarStlr sz false rn rt := by
        intro sz rn rt hEq; rw [hEq] at hCond; simp [arm64InsnIsMonPreserving] at hCond
      have hNotCas : ∀ sz acq rel rs rn rt, insn ≠ Instr.cas sz acq rel rs rn rt := by
        intro sz acq rel rs rn rt hEq; rw [hEq] at hCond; simp [arm64InsnIsMonPreserving] at hCond
      have hNotRmw : ∀ op sz acq rel rs rn rt, insn ≠ Instr.atomicRmw op sz acq rel rs rn rt := by
        intro op sz acq rel rs rn rt hEq; rw [hEq] at hCond; simp [arm64InsnIsMonPreserving] at hCond
      have hNotLdxr : ∀ sz acq rn rt, insn ≠ Instr.ldxr sz acq rn rt := by
        intro sz acq rn rt hEq; rw [hEq] at hCond; simp [arm64InsnIsMonPreserving] at hCond
      refine arm64InsnSimOkMonOpt_of_atMonOpt hPres fun mon => ?_
      cases hAlu : checkArm64AluInsn lm cc insn st ops with
      | some st1 =>
          rw [hAlu] at hChk; cases hChk
          exact checkArm64AluInsn_soundAtMonOpt useTpidr mon lm ctx cc pc insn st st' ops hAlu hNoTp
            (fun _ => hNotClrex) hcpu
      | none =>
          rw [hAlu] at hChk
          cases hFlg : checkArm64FlagsInsn lm cc insn st ops with
          | some st2 =>
              rw [hFlg] at hChk; cases hChk
              exact checkArm64FlagsInsn_soundAtMonOpt useTpidr mon lm ctx cc pc insn st st' ops hFlg
          | none =>
              rw [hFlg] at hChk
              exact checkArm64MemInsn_soundAtMonOpt useTpidr mon lm ctx cc pc insn st st' ops hChk
                hNotLdxr (fun _ => ⟨hNotStr, hNotStp, hNotStlr, hNotCas, hNotRmw⟩) hcpu
    · split at hChk
      · rename_i hClear
        exact arm64InsnSimOkMonOpt_of_noneOpt_clearsMon hClear
          (checkArm64MemInsn_soundOpt useTpidr lm ctx cc pc insn st st' ops hChk hcpu)
      · cases hChk

/-- Monitor-tracked soundness of `checkArm64InsnMon` over `arm64L0Machine`. -/
theorem checkArm64InsnMon_sound (lm : LeakModel) [IsErasedLeakModel lm] (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64InsnMon lm cc pc insn st ops = some st')
    (hcpu : AtomSep.instrSupportedBy .baseline insn = false →
      ctx ⊢ AtomSep.cpuProp (fun c => AtomSep.instrSupportedBy c insn = true) := by
      intro h; cases h) :
    Arm64InsnSimOkMon lm ctx cc pc (pc + 4#64) insn st st' ops :=
  checkArm64InsnMon_soundOpt true lm ctx cc pc insn st st' ops hChk (fun h => by cases h) hcpu

/-- Greedy prefix splitter for `checkArm64InsnMon`. -/
@[expose] def findArm64InsnSplitMonAux (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st : Arm64StepState)
    (revPref : List Op) : List Op → Option (Arm64StepState × List Op × List Op)
  | [] =>
      let pref := revPref.reverse
      match checkArm64InsnMon lm cc pc insn st pref with
      | some st' => some (st', pref, [])
      | none => none
  | op :: more =>
      let pref := revPref.reverse
      match checkArm64InsnMon lm cc pc insn st pref with
      | some st' => some (st', pref, op :: more)
      | none => findArm64InsnSplitMonAux lm cc pc insn st (op :: revPref) more

/-- Top-level prefix splitter for `checkArm64InsnMon`. -/
@[expose] def findArm64InsnSplitMon (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st : Arm64StepState) (ops : List Op) :
    Option (Arm64StepState × List Op × List Op) :=
  findArm64InsnSplitMonAux lm cc pc insn st [] ops

private theorem findArm64InsnSplitMonAux_sound (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st st' : Arm64StepState)
    (revPref rest ops1 ops2 : List Op)
    (h : findArm64InsnSplitMonAux lm cc pc insn st revPref rest = some (st', ops1, ops2)) :
    checkArm64InsnMon lm cc pc insn st ops1 = some st' ∧ ops1 ++ ops2 = revPref.reverse ++ rest := by
  induction rest generalizing revPref with
  | nil =>
      unfold findArm64InsnSplitMonAux at h; dsimp only at h
      cases hChk : checkArm64InsnMon lm cc pc insn st revPref.reverse with
      | none => rw [hChk] at h; cases h
      | some st1 => rw [hChk] at h; cases h; exact ⟨hChk, rfl⟩
  | cons op more ih =>
      unfold findArm64InsnSplitMonAux at h; dsimp only at h
      cases hChk : checkArm64InsnMon lm cc pc insn st revPref.reverse with
      | some st1 => rw [hChk] at h; cases h; exact ⟨hChk, rfl⟩
      | none =>
          rw [hChk] at h
          have ⟨h1, h2⟩ := ih (op :: revPref) h
          exact ⟨h1, by rw [h2]; simp [List.reverse_cons, List.append_assoc]⟩

theorem findArm64InsnSplitMon_sound (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st st' : Arm64StepState) (ops ops1 ops2 : List Op)
    (h : findArm64InsnSplitMon lm cc pc insn st ops = some (st', ops1, ops2)) :
    checkArm64InsnMon lm cc pc insn st ops1 = some st' ∧ ops1 ++ ops2 = ops :=
  findArm64InsnSplitMonAux_sound lm cc pc insn st st' [] ops ops1 ops2 h

/-- Monitor-tracked recursive block-body checker walking `(pc, insn)` pairs against `remOps`
    and `term`, supporting `LDXR` (`mon → true`), `STXR` (`mon : true → false`), and all
    monitor-preserving ALU/Flags/Mem instructions and control-flow terminators. -/
@[expose] def checkArm64BlockPairsMon (lm : LeakModel) (cc : CallConv Arm64Loc)
    (mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (curPc : BitVec 64) (st : Arm64StepState) (remOps : List Op) (term : Term) :
    List (BitVec 64 × Instr) → Bool
  | [] =>
      checkArm64Fallthrough mcfg entryLocs blkSpOff blkSaved blkRetState curPc st remOps term
  | [(pc, insn)] =>
      if pc != curPc then false
      else if checkArm64Term cc mcfg entryLocs blkSpOff blkSaved blkRetState
          pc insn st remOps term then true
      else
        match findArm64InsnSplitMon lm cc pc insn st remOps with
        | none => false
        | some (st', _ops1, ops2) =>
            checkArm64Fallthrough mcfg entryLocs blkSpOff blkSaved blkRetState
              (pc + 4#64) st' ops2 term
  | (pc1, insn1) :: (pc2, insn2) :: rest =>
      if pc1 != curPc then false
      else
        match findArm64InsnSplitMon lm cc pc1 insn1 st remOps with
        | none => false
        | some (st', _ops1, ops2) =>
            checkArm64BlockPairsMon lm cc mcfg entryLocs blkSpOff blkSaved blkRetState
              (pc1 + 4#64) st' ops2 term ((pc2, insn2) :: rest)

/-- Monitor-tracked whole-block checker for `BlockSimOkMon`. -/
@[expose] def checkArm64BlockMon (lm : LeakModel) (cc : CallConv Arm64Loc)
    (mcfgCode mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (blkSpills : BlockId → List SpillSlotDesc)
    (blkId : BlockId) (mb : MachBlock Instr) (blk : V4Block) : Bool :=
  match mcfgCode.blocks[blkId]? with
  | none => false
  | some mbCode =>
      (mbCode.addr == mb.addr) &&
      (mbCode.staticPcs.length == mbCode.insns.length) &&
      checkArm64BlockPairsMon lm cc mcfg entryLocs blkSpOff blkSaved blkRetState
        mbCode.addr
        { locMap := entryLocs blkId
          spOffset := blkSpOff blkId
          savedMap := blkSaved blkId
          retState := blkRetState blkId
          spills := blkSpills blkId }
        blk.ops blk.term (mbCode.staticPcs.zip mbCode.insns)

private theorem arm64_sim_insn_append_mon
    {lm : LeakModel} {ctx : AtomSep.SepProp} {cc : CallConv Arm64Loc}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fs : FrameState Arm64Loc}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc nextPc : BitVec 64} {insn : Instr} {st st' : Arm64StepState}
    {ops1 ops2 : List Op} {mon : Option (BitVec 64 × Nat)} {env : List Val} {tr : List (AsmCore.Effect RegWidth)}
    {s : _root_.Arm64.State} {k : Option (BitVec 64 × Nat) → List Val → AtomSep.SepProp}
    {cont : BitVec 64 → AtomSep.SepProp}
    (h1 : Arm64InsnSimOkMon lm ctx cc pc nextPc insn st st' ops1)
    (h2 : ∀ (s' : _root_.Arm64.State) (mon' : Option (BitVec 64 × Nat)) (env' : List Val) (tr' : List (AsmCore.Effect RegWidth)),
      (l1Ctx arm64L0Machine lm ctx ∗
        L1StepRelMon arm64L0Machine lm cfg cc (fs.withSpOffset st'.spOffset)
          st'.locMap st'.savedMap st'.retState mon' env' tr' s' ∗
        wpOpsM arm64V4Arch lm envCtx cfg fs.ab onExit mon' ops2 env' k) ⊢
      arm64L0Machine.wpAtEff onExit nextPc cont)
    (hMode : ctx ⊢ arm64ModeCtx lm)
    (hCode : ctx ⊢ arm64DecodedAt pc insn) :
    (l1Ctx arm64L0Machine lm ctx ∗
      L1StepRelMon arm64L0Machine lm cfg cc (fs.withSpOffset st.spOffset)
        st.locMap st.savedMap st.retState mon env tr s ∗
      wpOpsM arm64V4Arch lm envCtx cfg fs.ab onExit mon (ops1 ++ ops2) env k) ⊢
    arm64L0Machine.wpAtEff onExit pc cont := by
  have hApp : wpOpsM arm64V4Arch lm envCtx cfg fs.ab onExit mon (ops1 ++ ops2) env k =
      wpOpsM arm64V4Arch lm envCtx cfg fs.ab onExit mon ops1 env (fun mon' env' =>
        wpOpsM arm64V4Arch lm envCtx cfg fs.ab onExit mon' ops2 env' k) :=
    wpOpsM_append arm64V4Arch lm envCtx cfg fs.ab onExit mon ops1 ops2 env k
  rw [hApp]
  have hStep := h1 envCtx cfg fs onExit mon env tr s
    (fun mon' env' => wpOpsM arm64V4Arch lm envCtx cfg fs.ab onExit mon' ops2 env' k)
  refine L0Machine.wpAtEffAt_bind arm64L0Machine (pc1 := nextPc)
    (mid := (∃ₛ s' : _root_.Arm64.State, ∃ₛ mon' : Option (BitVec 64 × Nat), ∃ₛ env' : List Val,
      ∃ₛ tr' : List (AsmCore.Effect RegWidth),
      L1StepRelMon arm64L0Machine lm cfg cc { fs with spOffset := st'.spOffset }
        st'.locMap st'.savedMap st'.retState mon' env' tr' s' ∗
      wpOpsM arm64V4Arch lm envCtx cfg fs.ab onExit mon' ops2 env' k) ∗
      l1Ctx arm64L0Machine lm ctx) ?_ ?_
  · dsimp only [FrameState.withSpOffset]
    have hFrame :
        ((l1Ctx arm64L0Machine lm ctx ∗
          arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
          L1StepRelMon arm64L0Machine lm cfg cc { fs with spOffset := st.spOffset }
            st.locMap st.savedMap st.retState mon env tr s ∗
          wpOpsM arm64V4Arch lm envCtx cfg fs.ab onExit mon ops1 env
            (fun mon' env' => wpOpsM arm64V4Arch lm envCtx cfg fs.ab onExit mon' ops2 env' k)) ∗
          l1Ctx arm64L0Machine lm ctx) ⊢
        arm64L0Machine.wpAtEffAt onExit pc nextPc
          ((∃ₛ s' : _root_.Arm64.State, ∃ₛ mon' : Option (BitVec 64 × Nat), ∃ₛ env' : List Val,
            ∃ₛ tr' : List (AsmCore.Effect RegWidth),
            L1StepRelMon arm64L0Machine lm cfg cc { fs with spOffset := st'.spOffset }
              st'.locMap st'.savedMap st'.retState mon' env' tr' s' ∗
            wpOpsM arm64V4Arch lm envCtx cfg fs.ab onExit mon' ops2 env' k) ∗
            l1Ctx arm64L0Machine lm ctx) :=
      L0Machine.wpAtEffAt_frame arm64L0Machine (l1Ctx arm64L0Machine lm ctx) hStep
    have hDupCtx : l1Ctx arm64L0Machine lm ctx ⊢ (l1Ctx arm64L0Machine lm ctx ∗ l1Ctx arm64L0Machine lm ctx) :=
      AtomSep.IPM.IsPersistent.dup (L := AtomSep.IPM.instIpmLogicAtomSep)
        (hp := ⟨l1Ctx_pers arm64L0Machine lm ctx⟩) (l1Ctx arm64L0Machine lm ctx)
    refine AtomSep.Entails.trans ?_ hFrame
    refine AtomSep.Entails.trans (AtomSep.sepConj_mono (l1Ctx_dup_extract hMode) (AtomSep.Entails.refl _)) ?_
    refine AtomSep.Entails.trans (AtomSep.sepConj_mono (AtomSep.sepConj_mono (l1Ctx_dup_extract hCode) (AtomSep.Entails.refl _)) (AtomSep.Entails.refl _)) ?_
    refine AtomSep.Entails.trans (AtomSep.sepConj_mono (AtomSep.sepConj_mono (AtomSep.sepConj_mono hDupCtx (AtomSep.Entails.refl _)) (AtomSep.Entails.refl _)) (AtomSep.Entails.refl _)) ?_
    exact AtomSep.Entails.of_eq (by sep_perm)
  · rw [AtomSep.sepExists_sepConj_left]
    refine AtomSep.sepExists_elim fun s' => ?_
    rw [AtomSep.sepExists_sepConj_left]
    refine AtomSep.sepExists_elim fun mon' => ?_
    rw [AtomSep.sepExists_sepConj_left]
    refine AtomSep.sepExists_elim fun env' => ?_
    rw [AtomSep.sepExists_sepConj_left]
    refine AtomSep.sepExists_elim fun tr' => ?_
    ipm enter as [[hRel', hWp'], hCtx]
    ipm goal apply by h2 s' mon' env' tr'
    dsimp only [FrameState.withSpOffset]
    ipm frame!

private theorem checkArm64BlockPairsMon_sound
    (lm : LeakModel) [IsErasedLeakModel lm] (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (blkId : BlockId) (term : Term)
    (hMode : ctx ⊢ arm64ModeCtx lm)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (post tailPost : List Val → AtomSep.SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (jump : Option (BitVec 64 × Nat) → BlockId → List Val → AtomSep.SepProp) (cont : BitVec 64 → AtomSep.SepProp)
    (hJump : ∀ (mon' : Option (BitVec 64 × Nat)) (tgt : BlockId) (tgtArgs : List Val) (tgtMb : MachBlock Instr)
        (tr' : List (AsmCore.Effect RegWidth)) (s' : _root_.Arm64.State),
      tgt ∈ termTargets term →
      mcfg.blocks[tgt]? = some tgtMb →
      (l1Ctx arm64L0Machine lm ctx ∗
        L1StepRelMon arm64L0Machine lm cfg cc (fs.withSpOffset (blkSpOff tgt))
          (entryLocs tgt) (blkSaved tgt) (blkRetState tgt) mon' tgtArgs.reverse tr' s' ∗
        jump mon' tgt tgtArgs) ⊢
      arm64L0Machine.wpAtEff onExit tgtMb.addr cont)
    (hExit : ∀ pc', L1ExitRel arm64L0Machine lm cfg cc fs post tailPost pc' ⊢ cont pc') :
    ∀ (ps : List (BitVec 64 × Instr)) (curPc : BitVec 64) (st : Arm64StepState)
      (remOps : List Op) (mon : Option (BitVec 64 × Nat)) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
      (s : _root_.Arm64.State),
      (ctx ⊢ arm64PairsCode ps) →
      (∀ p ∈ ps, AtomSep.instrSupportedBy .baseline p.2 = false →
        ctx ⊢ AtomSep.cpuProp (fun c => AtomSep.instrSupportedBy c p.2 = true)) →
      checkArm64BlockPairsMon lm cc mcfg entryLocs blkSpOff blkSaved blkRetState
        curPc st remOps term ps = true →
      (l1Ctx arm64L0Machine lm ctx ∗
        L1StepRelMon arm64L0Machine lm cfg cc (fs.withSpOffset st.spOffset)
          st.locMap st.savedMap st.retState mon env tr s ∗
        wpOpsM arm64V4Arch lm envCtx cfg fs.ab onExit mon remOps env fun mon' env' =>
          wpTermM arm64V4Arch lm envCtx blkId jump post tailPost mon' term env') ⊢
      arm64L0Machine.wpAtEff onExit curPc cont := by
  intro ps
  induction ps with
  | nil =>
      intro curPc st remOps mon env tr s _hCode _hCpu hChk
      simp only [checkArm64BlockPairsMon] at hChk
      exact checkArm64Fallthrough_soundMon lm ctx cc mcfg entryLocs blkSpOff blkSaved blkRetState
        blkId curPc st remOps term hChk envCtx cfg fs post tailPost onExit jump cont
        mon env tr s hJump
  | cons p1 rest ih =>
      rcases p1 with ⟨pc1, insn1⟩
      intro curPc st remOps mon env tr s hCode hCpu hChk
      cases rest with
      | nil =>
          simp only [checkArm64BlockPairsMon] at hChk
          by_cases hPc : pc1 = curPc
          · subst hPc
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hChk
            by_cases hTerm : checkArm64Term cc mcfg entryLocs blkSpOff blkSaved blkRetState
                pc1 insn1 st remOps term = true
            · have hTermSim := checkArm64Term_soundMon lm ctx cc mcfg entryLocs blkSpOff blkSaved
                blkRetState blkId pc1 insn1 st remOps term hTerm
                envCtx cfg fs post tailPost onExit jump cont mon env tr s hJump hExit
              have hCodeHead : ctx ⊢ arm64DecodedAt pc1 insn1 :=
                AtomSep.IPM.instIpmLogicAtomSep.entails_trans hCode arm64PairsCode_head
              ipm enter as [hCtx, hRel, hWp]
              ipm have [hCtx1, hM] consuming hCtx by l1Ctx_dup_extract hMode
              ipm have [hCtx2, hD] consuming hCtx1 by l1Ctx_dup_extract hCodeHead
              ipm goal apply by hTermSim
              ipm frame!
            · simp only [hTerm, Bool.false_eq_true, ↓reduceIte] at hChk
              cases hSplit : findArm64InsnSplitMon lm cc pc1 insn1 st remOps with
              | none => rw [hSplit] at hChk; cases hChk
              | some r =>
                  rcases r with ⟨st', ops1, ops2⟩
                  rw [hSplit] at hChk
                  have ⟨hInsn, hApp⟩ := findArm64InsnSplitMon_sound lm cc pc1 insn1 st st' remOps ops1 ops2 hSplit
                  rw [← hApp]
                  have hCodeHead : ctx ⊢ arm64DecodedAt pc1 insn1 :=
                    AtomSep.IPM.instIpmLogicAtomSep.entails_trans hCode arm64PairsCode_head
                  exact arm64_sim_insn_append_mon
                    (checkArm64InsnMon_sound lm ctx cc pc1 insn1 st st' ops1 hInsn
                      (hCpu (pc1, insn1) (List.mem_singleton.mpr rfl)))
                    (fun s' mon' env' tr' =>
                      checkArm64Fallthrough_soundMon lm ctx cc mcfg entryLocs blkSpOff blkSaved
                        blkRetState blkId (pc1 + 4#64) st' ops2 term hChk
                        envCtx cfg fs post tailPost onExit jump cont mon' env' tr' s' hJump)
                    hMode hCodeHead
          · have hNe : (pc1 != curPc) = true := bne_iff_ne.mpr hPc
            simp [hNe] at hChk
      | cons p2 more =>
          simp only [checkArm64BlockPairsMon] at hChk
          by_cases hPc : pc1 = curPc
          · subst hPc
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hChk
            have hCode1 : ctx ⊢ arm64DecodedAt pc1 insn1 :=
              AtomSep.IPM.instIpmLogicAtomSep.entails_trans hCode arm64PairsCode_head
            have hCodeTail1 : ctx ⊢ arm64PairsCode (p2 :: more) :=
              AtomSep.IPM.instIpmLogicAtomSep.entails_trans hCode arm64PairsCode_tail
            cases hSplit : findArm64InsnSplitMon lm cc pc1 insn1 st remOps with
            | none => rw [hSplit] at hChk; cases hChk
            | some r =>
                rcases r with ⟨st', ops1, ops2⟩
                rw [hSplit] at hChk
                have ⟨hInsn, hApp⟩ :=
                  findArm64InsnSplitMon_sound lm cc pc1 insn1 st st' remOps ops1 ops2 hSplit
                rw [← hApp]
                exact arm64_sim_insn_append_mon
                  (checkArm64InsnMon_sound lm ctx cc pc1 insn1 st st' ops1 hInsn
                    (hCpu (pc1, insn1) (List.mem_cons_self ..)))
                  (fun s' mon' env' tr' =>
                    ih (pc1 + 4#64) st' ops2 mon' env' tr' s' hCodeTail1
                      (fun p hp => hCpu p (List.mem_cons_of_mem _ hp)) hChk)
                  hMode hCode1
          · have hNe : (pc1 != curPc) = true := bne_iff_ne.mpr hPc
            simp [hNe] at hChk

/-- Context-generic monitor-tracked block-simulation soundness (`BlockSimOkMon`). -/
theorem checkArm64BlockMon_sound_ctx (lm : LeakModel) [hErased : IsErasedLeakModel lm]
    (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (mcfgCode mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (blkSpills : BlockId → List SpillSlotDesc)
    (blkId : BlockId) (mb : MachBlock Instr) (blk : V4Block)
    (hMode : ctx ⊢ arm64ModeCtx lm)
    (hCodeCfg : ctx ⊢ arm64CfgCode mcfgCode)
    (hCpu : ∀ mbCode, mcfgCode.blocks[blkId]? = some mbCode → ∀ insn ∈ mbCode.insns,
      AtomSep.instrSupportedBy .baseline insn = false →
      ctx ⊢ AtomSep.cpuProp (fun c => AtomSep.instrSupportedBy c insn = true))
    (hChk : checkArm64BlockMon lm cc mcfgCode mcfg entryLocs blkSpOff blkSaved blkRetState blkSpills
      blkId mb blk = true) :
    BlockSimOkMon arm64L0Machine lm ctx cc mcfg
      entryLocs blkSpOff blkSaved blkRetState blkId mb blk := by
  have hStatic : StaticLeakModel arm64V4Arch lm := by rw [hErased.eq_erased]; infer_instance
  unfold checkArm64BlockMon at hChk
  cases hMb : mcfgCode.blocks[blkId]? with
  | none => rw [hMb] at hChk; cases hChk
  | some mbCode =>
      rw [hMb] at hChk
      simp only [Bool.and_eq_true, beq_iff_eq] at hChk
      rcases hChk with ⟨⟨hAddr, _hLen⟩, hPairs⟩
      intro envCtx cfg fs post tailPost onExit jump cont mon args tr s hJump hExit
      rw [← hAddr, hStatic.stepLeak_eq]
      have hDropEmit :
          (l1Ctx arm64L0Machine lm ctx ∗
            L1StepRelMon arm64L0Machine lm cfg cc (fs.withSpOffset (blkSpOff blkId))
              (entryLocs blkId) (blkSaved blkId) (blkRetState blkId) mon args.reverse tr s ∗
            (arm64V4Arch.emitLeak lm (.blockEntry blkId) ∗
              wpOpsM arm64V4Arch lm envCtx cfg fs.ab onExit mon blk.ops args.reverse fun mon' env' =>
                wpTermM arm64V4Arch lm envCtx blkId jump post tailPost mon' blk.term env')) ⊢
          (l1Ctx arm64L0Machine lm ctx ∗
            L1StepRelMon arm64L0Machine lm cfg cc (fs.withSpOffset (blkSpOff blkId))
              (entryLocs blkId) (blkSaved blkId) (blkRetState blkId) mon args.reverse tr s ∗
            wpOpsM arm64V4Arch lm envCtx cfg fs.ab onExit mon blk.ops args.reverse fun mon' env' =>
              wpTermM arm64V4Arch lm envCtx blkId jump post tailPost mon' blk.term env') := by
        ipm enter as [hCtx, hRel, [_, hWp]]
        ipm frame!
      refine AtomSep.Entails.trans hDropEmit ?_
      have hCode : ctx ⊢ arm64PairsCode (mbCode.staticPcs.zip mbCode.insns) :=
        AtomSep.Entails.trans hCodeCfg (arm64CfgCode_extract_block hMb)
      exact checkArm64BlockPairsMon_sound lm ctx cc mcfg
        entryLocs blkSpOff blkSaved blkRetState blkId blk.term
        hMode envCtx cfg fs post tailPost onExit jump cont hJump hExit
        (mbCode.staticPcs.zip mbCode.insns) mbCode.addr
        { locMap := entryLocs blkId
          spOffset := blkSpOff blkId
          savedMap := blkSaved blkId
          retState := blkRetState blkId
          spills := blkSpills blkId }
        blk.ops mon args.reverse tr s hCode
        (fun p hp => hCpu mbCode hMb p.2 (List.of_mem_zip hp).2) hPairs

/-- Monitor-tracked block-simulation soundness (`BlockSimOkMon`) over `arm64CfgCtxCpu`. -/
theorem checkArm64BlockMon_sound_cpu (lm : LeakModel) [IsErasedLeakModel lm] (cc : CallConv Arm64Loc)
    (mcfgCode mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (blkSpills : BlockId → List SpillSlotDesc)
    (blkId : BlockId) (mb : MachBlock Instr) (blk : V4Block)
    (hChk : checkArm64BlockMon lm cc mcfgCode mcfg entryLocs blkSpOff blkSaved blkRetState blkSpills
      blkId mb blk = true) :
    BlockSimOkMon arm64L0Machine lm (arm64CfgCtxCpu lm mcfgCode) cc mcfg
      entryLocs blkSpOff blkSaved blkRetState blkId mb blk :=
  checkArm64BlockMon_sound_ctx lm (arm64CfgCtxCpu lm mcfgCode) cc mcfgCode mcfg
    entryLocs blkSpOff blkSaved blkRetState blkSpills blkId mb blk
    (AtomSep.Entails.trans (AtomSep.sepConj_elim_left _ _) (AtomSep.sepConj_elim_left _ _))
    (AtomSep.Entails.trans (AtomSep.sepConj_elim_left _ _) (AtomSep.sepConj_elim_right _ _))
    (fun _ hMb _ hInsn _ =>
      AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _)
        (AtomSep.cpuProp_mono fun _ hCfg => arm64CfgSupportedBy_mem hCfg hMb hInsn))
    hChk

/-- Monitor-tracked block-simulation soundness (`BlockSimOkMon`) for `checkArm64BlockMon`. -/
theorem checkArm64BlockMon_sound (lm : LeakModel) [IsErasedLeakModel lm] (cc : CallConv Arm64Loc)
    (mcfgCode mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (blkSpills : BlockId → List SpillSlotDesc)
    (blkId : BlockId) (mb : MachBlock Instr) (blk : V4Block)
    (hChk : checkArm64BlockMon lm cc mcfgCode mcfg entryLocs blkSpOff blkSaved blkRetState blkSpills
      blkId mb blk = true)
    (hCpu : arm64CfgSupportedBy .baseline mcfgCode = true := by decide) :
    BlockSimOkMon arm64L0Machine lm (arm64CfgCtx lm mcfgCode) cc mcfg
      entryLocs blkSpOff blkSaved blkRetState blkId mb blk :=
  checkArm64BlockMon_sound_ctx lm (arm64CfgCtx lm mcfgCode) cc mcfgCode mcfg
    entryLocs blkSpOff blkSaved blkRetState blkSpills blkId mb blk
    (AtomSep.sepConj_elim_left _ _)
    (AtomSep.sepConj_elim_right _ _)
    (fun _ hMb _ hInsn hFalse => by
      have hTrue := arm64CfgSupportedBy_mem hCpu hMb hInsn
      rw [hTrue] at hFalse; cases hFalse)
    hChk

/-! ## 6. Fast Exact-Length Single-Instruction Splitter (`findArm64InsnSplitFast`) -/

/-- Split off the first `n` ops of `ops` without `List.reverse` or `List.length`. -/
@[expose] def arm64SplitAtNat : Nat → List Op → Option (List Op × List Op)
  | 0, ops => some ([], ops)
  | _ + 1, [] => none
  | k + 1, op :: rest =>
      match arm64SplitAtNat k rest with
      | some (pref, tail) => some (op :: pref, tail)
      | none => none

/-- Run `chk` once on the unique prefix of `ops` of exact length `n`. -/
@[expose] def arm64SplitAtExact (chk : List Op → Option Arm64StepState) (n : Nat) (ops : List Op) :
    Option (Arm64StepState × List Op × List Op) :=
  match arm64SplitAtNat n ops with
  | some (pref, tail) =>
      match chk pref with
      | some st' => some (st', pref, tail)
      | none => none
  | none => none

/-- Single-classification fast check for a pure `Arm64Raw` island op: rejects non-`.isaRaw` ops
    in O(1) and evaluates `arm64RawClassify insn` once instead of twice. -/
@[expose] def arm64CheckIslandFast (lm : LeakModel) (cc : CallConv Arm64Loc)
    (insn : Instr) (st : Arm64StepState) (op : Op) : Option Arm64StepState :=
  letI : DecidableEq Arm64Loc := arm64LocDecEq
  match op with
  | .isaRaw r' argVars =>
      match arm64RawClassify insn with
      | some (r, inLocs, outLocs) =>
          if r == r' &&
              PreservedMap.disjointInReg st.savedMap outLocs &&
              retAddrDisjoint (some .x30) cc st.retState outLocs &&
              Arm64Loc.eligibleIslandLocs inLocs &&
              Arm64Loc.eligibleIslandLocs outLocs then
            match arm64RawTable r, resolveLocs st.locMap inLocs with
            | some (_eff, timing, retTys), some expectedArgs =>
                if argVars == expectedArgs && outLocs.length == retTys.length then
                  match lm, timing with
                  | .traced, .varTime => none
                  | _, _ => some { st with locMap := LocMap.pushLocs st.locMap outLocs }
                else none
            | _, _ => none
          else none
      | none => none
  | _ => none

/-- Direct 1-op splitter for pure `Arm64Raw` island instructions. -/
@[expose] def arm64SplitIslandFast (lm : LeakModel) (cc : CallConv Arm64Loc)
    (insn : Instr) (st : Arm64StepState) (ops : List Op) :
    Option (Arm64StepState × List Op × List Op) :=
  match ops with
  | op0 :: rest =>
      match arm64CheckIslandFast lm cc insn st op0 with
      | some st' => some (st', [op0], rest)
      | none => none
  | [] => none

/-- Direct O(1) splitter for `ADR` / `ADRP` (length 1 constant or length 4 guarded `symAddr`). -/
@[expose, noinline] def arm64SplitAdrInsn (cc : CallConv Arm64Loc) (pc : BitVec 64) (page : Bool)
    (rd : Reg) (offset : BitVec 64) (st : Arm64StepState) (ops : List Op) :
    Option (Arm64StepState × List Op × List Op) :=
  match ops with
  | [] => none
  | o0 :: rest =>
      match o0 with
      | .pure pop args =>
          match args with
          | [] =>
              match pop with
              | .const w c =>
                  match w with
                  | .w64 =>
                      let target : BitVec 64 := (if page then pc &&& 0xfffffffffffff000#64 else pc) + offset
                      if c == target then
                        match checkGprWriteUpdate cc st rd (LocMap.shift st.locMap 1) 0 with
                        | none => none
                        | some lm1 => some ({ st with locMap := lm1 }, [.pure (.const .w64 c) []], rest)
                      else none
                  | _ => none
              | .symAddr _ _ =>
                  match rest with
                  | o1 :: o2 :: o3 :: tail =>
                      match checkAdrInsn cc pc page rd offset st [o0, o1, o2, o3] with
                      | some st' => some (st', [o0, o1, o2, o3], tail)
                      | none => none
                  | _ => none
              | _ => none
          | _ => none
      | _ => none

@[expose] def arm64SplitAluReadLen (w : W) (r : Reg) : Nat :=
  if arm64IsZr r then 1 else match w with | .w64 => 0 | _ => 1

@[expose] def arm64SplitShiftLen (amt : Nat) : Nat := if amt == 0 then 0 else 2

@[expose] def arm64SplitAluExtendLen (dstW : W) (r : Reg) (ext : ExtendType) : Nat :=
  let srcW := extendSrcW ext dstW
  arm64SplitAluReadLen srcW r + (if arm64WEq srcW dstW then 0 else 1)

@[expose] def arm64SplitAluFinishLen : RegWidth → Nat | .W32 => 1 | .W64 => 0

@[expose] def arm64SplitAluLogicalLen (w : RegWidth) (op : LogicalOp) : Nat :=
  (match op with | .BIC | .ORN | .EON => 2 | _ => 1) + arm64SplitAluFinishLen w

@[expose] def arm64SplitBitfieldLen (w : RegWidth) (op : BitfieldOp) (rn : Reg) (immr imms : Nat) : Nat :=
  let iw := arm64RegWidthToW w; let N := iw.bits; let r := immr % N; let s := imms % N
  match op with
  | .BFM => 0
  | .UBFM =>
      arm64SplitAluReadLen iw rn +
        (if s + 1 == N then 2 else if r > s && s + 1 == r then 2
         else if s ≥ r then (if r == 0 then 2 else 4) else 4) + arm64SplitAluFinishLen w
  | .SBFM => arm64SplitAluReadLen iw rn + (if s + 1 == N then 2 else 4) + arm64SplitAluFinishLen w

@[expose] def arm64SplitBfmLen (w : RegWidth) (rd rn : Reg) (immr imms : Nat) : Nat :=
  let iw := arm64RegWidthToW w; let N := iw.bits; let r := immr % N; let s := imms % N
  arm64SplitAluReadLen iw rd + arm64SplitAluReadLen iw rn +
    (if s ≥ r then (if r == 0 then 1 else 3) else 1) + arm64SplitAluFinishLen w

@[expose] def arm64SplitExtrLen (w : RegWidth) (rn rm : Reg) (lsb : Nat) : Nat :=
  let iw := arm64RegWidthToW w; let k := lsb % iw.bits
  (if k == 0 then arm64SplitAluReadLen iw rm + 2
   else if rn == rm then arm64SplitAluReadLen iw rn + 2
   else arm64SplitAluReadLen iw rn + arm64SplitAluReadLen iw rm + 5) + arm64SplitAluFinishLen w

@[expose] def arm64SplitDataProc1Len (w : RegWidth) (op : DataProc1Op) (rn : Reg) : Nat :=
  let iw := arm64RegWidthToW w
  arm64SplitAluReadLen iw rn +
    (match op with | .REV32 => (match w with | .W32 => 1 | .W64 => 9) | .REV16 => 7 | _ => 1) +
    arm64SplitAluFinishLen w

@[expose] def arm64SplitFlagReadLen (w : W) (r : Reg) : Nat :=
  match arm64RegOrSpLoc? r with | none => 1 | some _ => if arm64WEq w .w64 then 0 else 1

@[expose] def arm64SplitFlagExtendLen (dstW : W) (rm : Reg) (ext : ExtendType) : Nat :=
  let srcW := extendSrcW ext dstW
  arm64SplitFlagReadLen srcW rm + (if arm64WEq srcW dstW then 0 else 1)

@[expose] def arm64SplitFlagWriteLen (w : W) (rd : Reg) : Nat :=
  match arm64GprLoc? rd with | some _ => if arm64WEq w .w64 then 0 else 1 | none => 0

@[expose] def arm64SplitCondOpsLen : AsmCore.CondCode → Nat
  | .EQ | .CS | .MI | .VS => 0
  | .NE | .CC | .PL | .VC | .LT | .AL | .NV => 1
  | .HI | .GE => 2
  | .LS => 3
  | .GT => 4
  | .LE => 5

@[expose] def arm64SplitAddSubCarryLen (w : W) (op : AddSubOp) (rd : Reg) : Nat :=
  (match op with | .ADD => 1 | .ADDS => 6 | .SUB => 2 | .SUBS => 8) + arm64SplitFlagWriteLen w rd

@[expose] def arm64SplitCondSelectLen (w : W) (op : CondSelectOp) (rd : Reg) : Nat :=
  (match op with | .CSEL => 1 | .CSINC => 3 | .CSINV | .CSNEG => 2) + arm64SplitFlagWriteLen w rd

@[expose] def arm64SplitMemRegLen : Reg → Nat | .xzr => 1 | _ => 0
@[expose] def arm64SplitMemSpLen : Reg → Nat | .sp => 5 | _ => 0
@[expose] def arm64SplitMemAlignLen : MemWidth → Nat | .B8 => 0 | _ => 5
@[expose] def arm64SplitMemExtendIdxLen (ext : ExtendType) (amount : Nat) : Nat :=
  (match ext with | .UXTX | .SXTX => 0 | _ => 2) + (if amount == 0 then 0 else 2)

@[expose] def arm64SplitLoadExtLen (w : RegWidth) (sz : MemWidth) (signed : Bool) : Nat :=
  match sz with
  | .X64 => match w with | .W64 => 0 | .W32 => 2
  | .W32 => 1
  | .H16 | .B8 => if signed then match w with | .W64 => 1 | .W32 => 2 else 1

/-- Exact address-prefix length consumed by `checkAddrOps` on any prefix of `ops`, or `none` when
    every prefix of `ops` is guaranteed to be rejected (e.g. SP-alloca ops when `spills = []`). -/
@[expose] def arm64SplitAddrPrefLen? (st : Arm64StepState) (addr : AddrMode) (ops : List Op) :
    Option Nat :=
  match addr with
  | .Offset base imm | .UnscaledOffset base imm =>
      match base, ops with
      | .sp, .pure (.allocaAddr _ _) [] :: _ => if st.spills.isEmpty then none else some 10
      | _, _ =>
          some (arm64SplitMemRegLen base + arm64SplitMemSpLen base + (if imm == 0#64 then 0 else 2))
  | .PreIndex base _ | .PostIndex base _ =>
      some (arm64SplitMemRegLen base + arm64SplitMemSpLen base + 2)
  | .RegOffset base index ext amount =>
      if amount < 64 then
        some (arm64SplitMemRegLen base + arm64SplitMemSpLen base + arm64SplitMemRegLen index +
          arm64SplitMemExtendIdxLen ext amount + 1)
      else none

@[expose] def arm64SplitSimdStructPostLen (postIdx : Bool) (rm : BitVec 5) : Nat :=
  if !postIdx then 0 else if rm == 31#5 then 2 else 1

/-- Fast splitter for GPR-destination ALU instructions with known exact op length `n`. -/
@[expose] def arm64SplitAluGprExact (lm : LeakModel) (cc : CallConv Arm64Loc)
    (insn : Instr) (rd : Reg) (st : Arm64StepState) (n : Nat) (ops : List Op) :
    Option (Arm64StepState × List Op × List Op) :=
  if arm64IsZr rd then some (st, [], ops)
  else match rd with
  | .sp => none
  | _ => arm64SplitAtExact (checkArm64AluInsn lm cc insn st) n ops

/-- Fast splitter for GPR-destination flag/select instructions with known exact op length `n`. -/
@[expose] def arm64SplitFlagGprExact (lm : LeakModel) (cc : CallConv Arm64Loc)
    (insn : Instr) (rd : Reg) (st : Arm64StepState) (n : Nat) (ops : List Op) :
    Option (Arm64StepState × List Op × List Op) :=
  match rd with
  | .sp => none
  | _ => arm64SplitAtExact (checkArm64FlagsInsn lm cc insn st) n ops

/-- Fast splitter for `checkAddrOps`-based memory instructions with known exact suffix length `tailLen`. -/
@[expose] def arm64SplitAddrExact (st : Arm64StepState) (addr : AddrMode)
    (chk : List Op → Option Arm64StepState) (tailLen : Nat) (ops : List Op) :
    Option (Arm64StepState × List Op × List Op) :=
  match arm64SplitAddrPrefLen? st addr ops with
  | none => none
  | some addrLen => arm64SplitAtExact chk (addrLen + tailLen) ops

@[expose, noinline] def arm64SplitAddSubImm (lm : LeakModel) (cc : CallConv Arm64Loc)
    (w : RegWidth) (op : AddSubOp) (rd rn : Reg) (imm12 : BitVec 12) (shift12 : Bool)
    (st : Arm64StepState) (ops : List Op) :
    Option (Arm64StepState × List Op × List Op) :=
  let insn := Instr.addSubImm w op rd rn imm12 shift12
  let iw := arm64RegWidthToW w
  match op with
  | .ADD | .SUB =>
      match w, rd, rn with
      | .W64, .sp, .sp =>
          match checkSpAdjustInsn op imm12 shift12 st [] with
          | some st' => some (st', [], ops)
          | none => none
      | _, _, _ =>
          if arm64IsZr rd then some (st, [], ops)
          else match rd with
          | .sp => none
          | _ =>
              let isAlloca : Bool := match ops with
                | .pure (.allocaAddr _ _) [] :: _ => true
                | _ => false
              if isAlloca then none
              else
                arm64SplitAtExact (checkArm64AluInsn lm cc insn st)
                  (arm64SplitAluReadLen iw rn + 2 + arm64SplitAluFinishLen w) ops
  | .ADDS | .SUBS =>
      arm64SplitFlagGprExact lm cc insn rd st
        (arm64SplitFlagReadLen iw rn + 7 + arm64SplitFlagWriteLen iw rd) ops

@[expose, noinline] def arm64SplitDataProc3 (lm : LeakModel) (cc : CallConv Arm64Loc)
    (w : RegWidth) (op : DataProc3Op) (rd rn rm ra : Reg)
    (st : Arm64StepState) (ops : List Op) :
    Option (Arm64StepState × List Op × List Op) :=
  let insn := Instr.dataProc3 w op rd rn rm ra
  match op with
  | .MADD | .MSUB =>
      let iw := arm64RegWidthToW w
      arm64SplitAluGprExact lm cc insn rd st
        (arm64SplitAluReadLen iw rn + arm64SplitAluReadLen iw rm +
          arm64SplitAluReadLen iw ra + 2 + arm64SplitAluFinishLen w) ops
  | .SMADDL | .SMSUBL | .UMADDL | .UMSUBL =>
      match w with
      | .W32 => none
      | .W64 =>
          arm64SplitAluGprExact lm cc insn rd st
            (arm64SplitAluReadLen .w32 rn + arm64SplitAluReadLen .w32 rm + 2 +
              arm64SplitAluReadLen .w64 ra + 2) ops
  | .SMULH | .UMULH =>
      match w with
      | .W32 => none
      | .W64 =>
          if arm64IsZr rd then some (st, [], ops)
          else match rd with
          | .sp => none
          | _ =>
              match ops with
              | op0@(.isaRaw _ _) :: rest =>
                  match arm64CheckIslandFast lm cc insn st op0 with
                  | some st' => some (st', [op0], rest)
                  | none => none
              | _ =>
                  arm64SplitAtExact (checkArm64AluInsn lm cc insn st)
                    (arm64SplitAluReadLen .w64 rn + arm64SplitAluReadLen .w64 rm + 1) ops

@[expose, noinline] def arm64SplitMoveWide (lm : LeakModel) (cc : CallConv Arm64Loc)
    (w : RegWidth) (op : MoveWideOp) (rd : Reg) (imm16 : BitVec 16) (hw : Nat)
    (st : Arm64StepState) (ops : List Op) :
    Option (Arm64StepState × List Op × List Op) :=
  let insn := Instr.moveWide w op rd imm16 hw
  if arm64IsZr rd then some (st, [], ops)
  else match rd with
  | .sp => none
  | _ =>
      let iw := arm64RegWidthToW w
      match op with
      | .MOVZ | .MOVN =>
          arm64SplitAtExact (checkArm64AluInsn lm cc insn st) (1 + arm64SplitAluFinishLen w) ops
      | .MOVK =>
          if decide (hw + 16 ≤ iw.bits) then
            arm64SplitAtExact (checkArm64AluInsn lm cc insn st)
              (arm64SplitAluReadLen iw rd + 2 + arm64SplitAluFinishLen w) ops
          else none

@[expose, noinline] def arm64SplitSimdImmShift (lm : LeakModel) (cc : CallConv Arm64Loc)
    (q op : Bool) (immh : BitVec 4) (immb : BitVec 3) (opc : BitVec 5) (rn rd : VReg)
    (st : Arm64StepState) (ops : List Op) :
    Option (Arm64StepState × List Op × List Op) :=
  let insn := Instr.simdImmShift q op immh immb opc rn rd
  match (if immh == 0#4 then arm64SimdModImmConst? lm q op immb opc rn else none) with
  | some val =>
      match ops with
      | op0 :: rest =>
          let dst : Arm64Loc := Arm64Loc.ofVReg rd
          if arm64OpEq op0 (.pure (.const128 val) []) &&
              !@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap dst &&
              @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [dst] then
            some ({ st with
              locMap := @LocMap.set Arm64Loc arm64LocDecEq
                (LocMap.shift st.locMap 1) dst 0 }, [op0], rest)
          else none
      | [] => none
  | none => arm64SplitIslandFast lm cc insn st ops

@[expose, noinline] def arm64SplitSimdInsDup (lm : LeakModel) (cc : CallConv Arm64Loc)
    (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4) (rn rd : VReg)
    (st : Arm64StepState) (ops : List Op) :
    Option (Arm64StepState × List Op × List Op) :=
  let insn := Instr.simdInsDup q op imm5 imm4 rn rd
  match simdInsDupKind? q op imm5 imm4 with
  | some .umov | some .smov =>
      if rd == 31#5 then some (st, [], ops)
      else arm64SplitIslandFast lm cc insn st ops
  | some .dupGpr =>
      if rn == 31#5 then
        arm64SplitAtExact (checkArm64SimdInsDupPure cc q op imm5 imm4 rn rd st) 1 ops
      else arm64SplitIslandFast lm cc insn st ops
  | some .insGpr =>
      if rn == 31#5 then
        arm64SplitAtExact (checkArm64SimdInsDupPure cc q op imm5 imm4 rn rd st) 2 ops
      else arm64SplitIslandFast lm cc insn st ops
  | some .insElem =>
      match ops with
      | op0 :: rest =>
          match checkArm64SimdInsDupPure cc q op imm5 imm4 rn rd st [op0] with
          | some st' => some (st', [op0], rest)
          | none =>
              match arm64CheckIslandFast lm cc insn st op0 with
              | some st' => some (st', [op0], rest)
              | none => none
      | [] => none
  | some .dupElem => arm64SplitIslandFast lm cc insn st ops
  | none => none

@[expose, noinline] def arm64SplitSimdLdStMulti (cc : CallConv Arm64Loc)
    (isLoad q : Bool) (size : BitVec 2) (selem : Nat)
    (rn : Reg) (postIdx : Bool) (rm vt : VReg)
    (st : Arm64StepState) (ops : List Op) :
    Option (Arm64StepState × List Op × List Op) :=
  if !(size == 3#2 && !q) && (selem == 2 || selem == 3 || selem == 4) then
    arm64SplitAtExact
      (fun pref =>
        match checkSimdLd4Insn cc isLoad q size selem rn postIdx vt st pref with
        | some st' => some st'
        | none => checkSimdLdStMultiGenInsn cc isLoad q size selem rn postIdx rm vt st pref)
      (selem * (if q then 1 else 2) + 2 * (selem - 1) + selem +
        arm64SplitSimdStructPostLen postIdx rm) ops
  else none

/-- Kernel-fast exact drop-in replacement for `findArm64InsnSplit`: dispatches once on `insn`,
    returns `none` in O(1) for unhandled instructions and SP-alloca fallthroughs, handles 0-op
    instructions and 1-op islands directly without prefix scanning, and computes the exact op-slice
    length for every remaining rule so only the single matching sub-checker is invoked once. -/
@[expose] def findArm64InsnSplitFast (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st : Arm64StepState) (ops : List Op) :
    Option (Arm64StepState × List Op × List Op) :=
  match insn with
  | .nop => some (st, [], ops)
  | .hint imm => if isPureNopHint imm then some (st, [], ops) else none
  | .prfm _ _ | .prfmLit _ _ =>
      match lm with
      | .erased => some (st, [], ops)
      | .traced => none
  | .barrier crm op2 =>
      if (op2 == 4#3 && (crm == 0xb#4 || crm == 0x3#4 || crm == 0xf#4)) || op2 == 6#3 then
        none
      else
        some (st, [], ops)
  | .sysReg isRead sysreg rt =>
      if isRead && sysreg == 0x5e82#15 then arm64SplitAluGprExact lm cc insn rt st 1 ops
      else none
  | .adr page rd offset => arm64SplitAdrInsn cc pc page rd offset st ops
  | .addSubImm w op rd rn imm12 shift12 =>
      arm64SplitAddSubImm lm cc w op rd rn imm12 shift12 st ops
  | .addSubShift w op rd rn rm _ amt =>
      let iw := arm64RegWidthToW w
      match op with
      | .ADD | .SUB =>
          arm64SplitAluGprExact lm cc insn rd st
            (arm64SplitAluReadLen iw rn + arm64SplitAluReadLen iw rm +
              arm64SplitShiftLen amt + 1 + arm64SplitAluFinishLen w) ops
      | .ADDS | .SUBS =>
          arm64SplitFlagGprExact lm cc insn rd st
            (arm64SplitFlagReadLen iw rn + arm64SplitFlagReadLen iw rm +
              arm64SplitShiftLen amt + 6 + arm64SplitFlagWriteLen iw rd) ops
  | .addSubExt w op rd rn rm ext amt =>
      let iw := arm64RegWidthToW w
      if !(decide (amt < iw.bits)) then none
      else match op with
      | .ADD | .SUB =>
          arm64SplitAluGprExact lm cc insn rd st
            (arm64SplitAluReadLen iw rn + arm64SplitAluExtendLen iw rm ext +
              arm64SplitShiftLen amt + 1 + arm64SplitAluFinishLen w) ops
      | .ADDS | .SUBS =>
          arm64SplitFlagGprExact lm cc insn rd st
            (arm64SplitFlagReadLen iw rn + arm64SplitFlagExtendLen iw rm ext +
              arm64SplitShiftLen amt + 6 + arm64SplitFlagWriteLen iw rd) ops
  | .logicalImm w op rd rn _ =>
      let iw := arm64RegWidthToW w
      match op with
      | .ANDS | .BICS =>
          arm64SplitFlagGprExact lm cc insn rd st
            (arm64SplitFlagReadLen iw rn + 6 + (if op == .BICS then 1 else 0) +
              arm64SplitFlagWriteLen iw rd) ops
      | _ =>
          arm64SplitAluGprExact lm cc insn rd st
            (arm64SplitAluReadLen iw rn + 1 + arm64SplitAluLogicalLen w op) ops
  | .logicalShift w op rd rn rm _ amt =>
      let iw := arm64RegWidthToW w
      match op with
      | .ANDS | .BICS =>
          arm64SplitFlagGprExact lm cc insn rd st
            (arm64SplitFlagReadLen iw rn + arm64SplitFlagReadLen iw rm +
              arm64SplitShiftLen amt + 5 + (if op == .BICS then 1 else 0) +
              arm64SplitFlagWriteLen iw rd) ops
      | _ =>
          arm64SplitAluGprExact lm cc insn rd st
            (arm64SplitAluReadLen iw rn + arm64SplitAluReadLen iw rm +
              arm64SplitShiftLen amt + arm64SplitAluLogicalLen w op) ops
  | .dataProc2 w _ rd rn rm =>
      let iw := arm64RegWidthToW w
      arm64SplitAluGprExact lm cc insn rd st
        (arm64SplitAluReadLen iw rn + arm64SplitAluReadLen iw rm + 1 + arm64SplitAluFinishLen w) ops
  | .dataProc3 w op rd rn rm ra =>
      arm64SplitDataProc3 lm cc w op rd rn rm ra st ops
  | .moveWide w op rd imm16 hw =>
      arm64SplitMoveWide lm cc w op rd imm16 hw st ops
  | .bitfield w op rd rn immr imms =>
      let n := match op with
        | .BFM => arm64SplitBfmLen w rd rn immr imms
        | _ => arm64SplitBitfieldLen w op rn immr imms
      arm64SplitAluGprExact lm cc insn rd st n ops
  | .extr w rd rn rm lsb =>
      arm64SplitAluGprExact lm cc insn rd st (arm64SplitExtrLen w rn rm lsb) ops
  | .dataProc1 w op rd rn =>
      if arm64IsZr rd then some (st, [], ops)
      else match rd, op with
      | .sp, _ | _, .CLS => none
      | _, _ =>
          arm64SplitAtExact (checkArm64AluInsn lm cc insn st)
            (arm64SplitDataProc1Len w op rn) ops
  | .addSubCarry w op rd rn rm =>
      let w' := arm64RegWidthToW w
      arm64SplitFlagGprExact lm cc insn rd st
        (arm64SplitFlagReadLen w' rn + arm64SplitFlagReadLen w' rm +
          arm64SplitAddSubCarryLen w' op rd) ops
  | .condCompareReg w _ rn rm _ cond =>
      let w' := arm64RegWidthToW w
      arm64SplitAtExact (checkArm64FlagsInsn lm cc insn st)
        (arm64SplitCondOpsLen cond + arm64SplitFlagReadLen w' rn +
          arm64SplitFlagReadLen w' rm + 14) ops
  | .condCompareImm w _ rn _ _ cond =>
      let w' := arm64RegWidthToW w
      arm64SplitAtExact (checkArm64FlagsInsn lm cc insn st)
        (arm64SplitCondOpsLen cond + arm64SplitFlagReadLen w' rn + 15) ops
  | .condSelect w op rd rn rm cond =>
      let w' := arm64RegWidthToW w
      arm64SplitFlagGprExact lm cc insn rd st
        (arm64SplitCondOpsLen cond + arm64SplitFlagReadLen w' rn +
          arm64SplitFlagReadLen w' rm + arm64SplitCondSelectLen w' op rd) ops
  | .fpCondSelect ftype _ cond _ _ =>
      match lm with
      | .traced => none
      | .erased =>
          if ftype == 0b00#2 || ftype == 0b01#2 then
            arm64SplitAtExact (checkArm64FlagsInsn .erased cc insn st)
              (arm64SplitCondOpsLen (CondCode.ofBits cond) + 3) ops
          else none
  | .ldr w sz signed rt addr =>
      arm64SplitAddrExact st addr (checkLdrInsn cc w sz signed rt addr st)
        (1 + arm64SplitLoadExtLen w sz signed) ops
  | .str sz rt addr =>
      arm64SplitAddrExact st addr (checkStrInsn cc sz rt addr st)
        (arm64SplitMemRegLen rt + (match sz with | .X64 => 0 | _ => 1) + 1) ops
  | .ldp w signed rt1 rt2 addr =>
      if !((w == .W32 && !signed) || (w == .W64 && signed)) then none
      else arm64SplitAddrExact st addr (checkLdp32Insn cc w signed rt1 rt2 addr st) 7 ops
  | .stp .W32 rt1 rt2 addr =>
      arm64SplitAddrExact st addr (checkStp32Insn cc rt1 rt2 addr st)
        (arm64SplitMemRegLen rt1 + arm64SplitMemRegLen rt2 + 6) ops
  | .ldxr sz acq rn rt =>
      arm64SplitAtExact (checkLdxrInsn cc sz acq rn rt st)
        (arm64SplitMemRegLen rn + arm64SplitMemSpLen rn + arm64SplitMemAlignLen sz + 1 +
          arm64SplitLoadExtLen (ldxrRegWidth sz) sz false) ops
  | .ldarStlr sz true rn rt =>
      arm64SplitAtExact (checkLdarInsn cc sz rn rt st)
        (arm64SplitMemRegLen rn + arm64SplitMemSpLen rn + arm64SplitMemAlignLen sz + 1 +
          arm64SplitLoadExtLen (ldxrRegWidth sz) sz false) ops
  | .ldarStlr sz false rn rt =>
      arm64SplitAtExact (checkStlrInsn sz rn rt st)
        (arm64SplitMemRegLen rn + arm64SplitMemSpLen rn + arm64SplitMemAlignLen sz +
          arm64SplitMemRegLen rt + (match sz with | .X64 => 0 | _ => 1) + 1) ops
  | .stxr .. =>
      -- `STXR`/`STLXR` is excluded from `checkArm64MemInsn` (handled only by monitor-tracked
      -- `checkArm64InsnMon` / `findArm64StxrInsnSplit`).
      none
  | .cas sz acq rel rs rn rt =>
      match lm with
      | .traced => none
      | .erased =>
          let t := match sz with | .X64 => 0 | _ => 1
          arm64SplitAtExact (checkCasInsn .erased cc sz acq rel rs rn rt st)
            (arm64SplitMemRegLen rn + arm64SplitMemSpLen rn + arm64SplitMemAlignLen sz +
              arm64SplitMemRegLen rs + t + arm64SplitMemRegLen rt + t + 1 +
              arm64SplitLoadExtLen (ldxrRegWidth sz) sz false) ops
  | .atomicRmw op sz acq rel rs rn rt =>
      match lm with
      | .traced => none
      | .erased =>
          arm64SplitAtExact (checkAtomicRmwInsn .erased cc op sz acq rel rs rn rt st)
            (arm64SplitMemRegLen rn + arm64SplitMemSpLen rn + arm64SplitMemAlignLen sz +
              arm64SplitMemRegLen rs + (match sz with | .X64 => 0 | _ => 1) +
              (if op == .CLR then 1 else 0) + 1 +
              arm64SplitLoadExtLen (ldxrRegWidth sz) sz false) ops
  | .ldrSimd sz vt addr =>
      arm64SplitAddrExact st addr (checkLdrSimdInsn cc sz vt addr st)
        (match sz with | .Q128 => 1 | _ => 2) ops
  | .strSimd sz vt addr =>
      arm64SplitAddrExact st addr (checkStrSimdInsn cc sz vt addr st)
        (match sz with | .Q128 => 1 | _ => 2) ops
  | .ldpSimd sz vt1 vt2 addr =>
      arm64SplitAddrExact st addr (checkLdpSimdInsn cc sz vt1 vt2 addr st)
        (match sz with | .Q128 => 4 | _ => 6) ops
  | .stpSimd sz vt1 vt2 addr =>
      arm64SplitAddrExact st addr (checkStpSimdInsn cc sz vt1 vt2 addr st)
        (match sz with | .Q128 => 4 | _ => 6) ops
  | .simdLd1r q size rn postIdx rm vt =>
      arm64SplitAtExact (checkSimdLd1rInsn cc q size rn postIdx rm vt st)
        (2 + arm64SplitSimdStructPostLen postIdx rm) ops
  | .simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt =>
      arm64SplitAtExact (checkSimdLdSt1SingleInsn cc isLoad q postIdx rm opcode sBit size rn vt st)
        (2 + arm64SplitSimdStructPostLen postIdx rm) ops
  | .st1SinglePost q rm opcode sBit size rn vt =>
      arm64SplitAtExact (checkSt1SinglePostInsn cc q rm opcode sBit size rn vt st)
        (2 + arm64SplitSimdStructPostLen true rm) ops
  | .simdLdSt1Multi isLoad q _ nregs rn postIdx rm vt =>
      if nregs == 1 || nregs == 2 || nregs == 3 || nregs == 4 then
        arm64SplitAtExact (checkSimdLdSt1MultiInsn cc isLoad q nregs rn postIdx rm vt st)
          (nregs * (if q then 1 else 2) + 2 * (nregs - 1) +
            arm64SplitSimdStructPostLen postIdx rm) ops
      else none
  | .simdLdStMulti isLoad q size selem rn postIdx rm vt =>
      arm64SplitSimdLdStMulti cc isLoad q size selem rn postIdx rm vt st ops
  | .simdImmShift q op immh immb opc rn rd =>
      arm64SplitSimdImmShift lm cc q op immh immb opc rn rd st ops
  | .simdInsDup q op imm5 imm4 rn rd =>
      arm64SplitSimdInsDup lm cc q op imm5 imm4 rn rd st ops
  | .fmovGprVec .. | .fpDataProc1 .. | .fpDataProc2 .. | .fpDataProc3 .. | .fpImm ..
  | .fpCompare .. | .fpCondCompare .. | .fpFixedConv ..
  | .simdFabdScalar .. | .simdIntToFpScalar .. | .simdFpToIntScalar ..
  | .simdThreeSame .. | .simdTwoRegMisc .. | .simdAcrossLanes .. | .simdPermute ..
  | .simdExt .. | .simdAddpScalar .. | .simdTbl .. | .simdDupScalar ..
  | .simdPmull .. | .simdThreeDiff ..
  | .aes .. | .cryptoSha2Reg .. | .cryptoSha3Reg .. | .cryptoSha512Reg2 .. | .cryptoSha512Reg3 .. =>
      arm64SplitIslandFast lm cc insn st ops
  | _ => none

/-! ### Core Exact-Length Equivalence Lemmas -/

private theorem arm64SplitAtNat_none_of_lt : ∀ (n : Nat) (ops : List Op),
    ops.length < n → arm64SplitAtNat n ops = none
  | 0, _, h => by omega
  | _ + 1, [], _ => rfl
  | k + 1, op :: rest, h => by
      simp only [List.length_cons] at h
      simp [arm64SplitAtNat, arm64SplitAtNat_none_of_lt k rest (by omega)]

private theorem arm64SplitAtNat_append : ∀ (pref tail : List Op),
    arm64SplitAtNat pref.length (pref ++ tail) = some (pref, tail)
  | [], tail => rfl
  | op :: pref, tail => by
      simp [arm64SplitAtNat, arm64SplitAtNat_append pref tail]

private theorem findSplitAux_of_noneOn (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st : Arm64StepState) (revPref rest : List Op)
    (hNone : ∀ pref tail, revPref.reverse ++ rest = pref ++ tail →
      revPref.length ≤ pref.length → checkArm64Insn lm cc pc insn st pref = none) :
    findArm64InsnSplitAux lm cc pc insn st revPref rest = none := by
  induction rest generalizing revPref with
  | nil =>
      simp only [findArm64InsnSplitAux]
      rw [hNone revPref.reverse [] (by simp) (by simp)]
  | cons op more ih =>
      simp only [findArm64InsnSplitAux]
      rw [hNone revPref.reverse (op :: more) rfl (by simp)]
      apply ih (op :: revPref)
      intro pref tail hApp hLe
      apply hNone pref tail
      · simpa [List.reverse_cons, List.append_assoc] using hApp
      · simp only [List.length_cons] at hLe; omega

private theorem findSplit_of_noneOn (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st : Arm64StepState) (ops : List Op)
    (hNone : ∀ pref tail, ops = pref ++ tail → checkArm64Insn lm cc pc insn st pref = none) :
    findArm64InsnSplit lm cc pc insn st ops = none :=
  findSplitAux_of_noneOn lm cc pc insn st [] ops (fun pref tail hApp _ => hNone pref tail hApp)

private theorem findSplit_of_none (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st : Arm64StepState) (ops : List Op)
    (hNone : ∀ pref, checkArm64Insn lm cc pc insn st pref = none) :
    findArm64InsnSplit lm cc pc insn st ops = none :=
  findSplit_of_noneOn lm cc pc insn st ops (fun pref _ _ => hNone pref)

private theorem findSplit_of_zero (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st st' : Arm64StepState) (ops : List Op)
    (hZero : checkArm64Insn lm cc pc insn st [] = some st') :
    findArm64InsnSplit lm cc pc insn st ops = some (st', [], ops) := by
  cases ops <;> simp [findArm64InsnSplit, findArm64InsnSplitAux, hZero]

private theorem findSplitAux_of_exactLenOn (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st : Arm64StepState)
    (chk : List Op → Option Arm64StepState) (n : Nat) (revPref rest : List Op)
    (hLe : revPref.length ≤ n)
    (hEq : ∀ pref tail, revPref.reverse ++ rest = pref ++ tail →
      checkArm64Insn lm cc pc insn st pref = chk pref)
    (hLen : ∀ pref tail st', revPref.reverse ++ rest = pref ++ tail →
      chk pref = some st' → pref.length = n) :
    findArm64InsnSplitAux lm cc pc insn st revPref rest =
      arm64SplitAtExact chk n (revPref.reverse ++ rest) := by
  induction rest generalizing revPref with
  | nil =>
      simp only [findArm64InsnSplitAux, List.append_nil, arm64SplitAtExact]
      rw [hEq revPref.reverse [] (by simp)]
      by_cases hE : revPref.length = n
      · have hRev : revPref.reverse.length = n := by simpa using hE
        have hSp : arm64SplitAtNat n revPref.reverse = some (revPref.reverse, []) := by
          simpa [hRev] using arm64SplitAtNat_append revPref.reverse []
        rw [hSp]
      · have hLt : revPref.reverse.length < n := by simp; omega
        rw [arm64SplitAtNat_none_of_lt n revPref.reverse hLt]
        cases hC : chk revPref.reverse with
        | none => rfl
        | some st' =>
            have := hLen revPref.reverse [] st' (by simp) hC
            omega
  | cons op more ih =>
      simp only [findArm64InsnSplitAux]
      rw [hEq revPref.reverse (op :: more) rfl]
      by_cases hE : revPref.length = n
      · have hRev : revPref.reverse.length = n := by simpa using hE
        have hSp : arm64SplitAtNat n (revPref.reverse ++ op :: more) =
            some (revPref.reverse, op :: more) := by
          simpa [hRev] using arm64SplitAtNat_append revPref.reverse (op :: more)
        cases hC : chk revPref.reverse with
        | some st' => simp [arm64SplitAtExact, hSp, hC]
        | none =>
            simp only [arm64SplitAtExact, hSp, hC]
            apply findSplitAux_of_noneOn
            intro pref tail hApp hGe
            have hApp' : revPref.reverse ++ op :: more = pref ++ tail := by
              simpa [List.reverse_cons, List.append_assoc] using hApp
            rw [hEq pref tail hApp']
            cases hCp : chk pref with
            | none => rfl
            | some st' =>
                have hPl := hLen pref tail st' hApp' hCp
                simp only [List.length_cons] at hGe; omega
      · have hNone : chk revPref.reverse = none := by
          cases hC : chk revPref.reverse with
          | none => rfl
          | some st' =>
              have := hLen revPref.reverse (op :: more) st' rfl hC
              simp at this; omega
        rw [hNone]
        have hRec := ih (op :: revPref) (by simp; omega)
          (fun pref tail hApp => hEq pref tail (by simpa [List.reverse_cons, List.append_assoc] using hApp))
          (fun pref tail st' hApp => hLen pref tail st' (by simpa [List.reverse_cons, List.append_assoc] using hApp))
        simpa [List.reverse_cons, List.append_assoc] using hRec

private theorem findSplit_of_exactLenOn (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st : Arm64StepState)
    (chk : List Op → Option Arm64StepState) (n : Nat) (ops : List Op)
    (hEq : ∀ pref tail, ops = pref ++ tail → checkArm64Insn lm cc pc insn st pref = chk pref)
    (hLen : ∀ pref tail st', ops = pref ++ tail → chk pref = some st' → pref.length = n) :
    findArm64InsnSplit lm cc pc insn st ops = arm64SplitAtExact chk n ops :=
  findSplitAux_of_exactLenOn lm cc pc insn st chk n [] ops (Nat.zero_le n) hEq hLen

private theorem arm64CheckIslandFast_eq (lm : LeakModel) (cc : CallConv Arm64Loc)
    (insn : Instr) (st : Arm64StepState) (op : Op) :
    arm64CheckIslandFast lm cc insn st op =
      match arm64RawClassify insn with
      | some (_, _, outLocs) =>
          if @PreservedMap.disjointInReg Arm64Loc arm64LocDecEq st.savedMap outLocs &&
              @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState outLocs then
            match checkArm64IslandOp lm insn st.locMap op with
            | some locMap' => some { st with locMap := locMap' }
            | none => none
          else none
      | none => none := by
  unfold arm64CheckIslandFast checkArm64IslandOp
  cases hCls : arm64RawClassify insn with
  | none => cases op <;> simp
  | some val =>
      rcases val with ⟨r, inLocs, outLocs⟩
      cases op <;> try (simp; done)
      rename_i r' argVars
      by_cases h1 : (r == r') = true <;>
        by_cases h2 : (@PreservedMap.disjointInReg Arm64Loc arm64LocDecEq st.savedMap outLocs) = true <;>
        by_cases h3 : (@retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState outLocs) = true <;>
        by_cases h4 : Arm64Loc.eligibleIslandLocs inLocs = true <;>
        by_cases h5 : Arm64Loc.eligibleIslandLocs outLocs = true <;>
        simp [h1, h2, h3, h4, h5]
      cases arm64RawTable r with
      | none => rfl
      | some p =>
          rcases p with ⟨eff, timing, retTys⟩
          cases @resolveLocs Arm64Loc arm64LocDecEq st.locMap inLocs with
          | none => rfl
          | some args =>
              dsimp only
              split
              · cases lm <;> cases timing <;> rfl
              · rfl

private theorem checkArm64AluIslandFallback_eq_fast (lm : LeakModel) (cc : CallConv Arm64Loc)
    (insn : Instr) (st : Arm64StepState) (pref : List Op) :
    checkArm64AluIslandFallback lm cc insn st pref =
      match pref with | [op] => arm64CheckIslandFast lm cc insn st op | _ => none := by
  cases pref with
  | nil => rfl
  | cons o0 r0 =>
      cases r0 with
      | nil => exact (arm64CheckIslandFast_eq lm cc insn st o0).symm
      | cons _ _ => rfl

private theorem findSplit_of_island (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st : Arm64StepState) (ops : List Op)
    (hEq : ∀ pref, checkArm64Insn lm cc pc insn st pref =
      match pref with | [op] => arm64CheckIslandFast lm cc insn st op | _ => none) :
    findArm64InsnSplit lm cc pc insn st ops = arm64SplitIslandFast lm cc insn st ops := by
  rw [findSplit_of_exactLenOn lm cc pc insn st
    (fun pref => match pref with | [op] => arm64CheckIslandFast lm cc insn st op | _ => none) 1 ops
    (fun pref _ _ => hEq pref)
    (fun pref _ st' _ hC => by cases pref with | nil => cases hC | cons a r => cases r with | nil => rfl | cons _ _ => cases hC)]
  cases ops <;> rfl

/-! ### Helper Exact-Length Lemmas (ALU, Flags, Mem, SimdMem, SimdStruct) -/

private theorem aluEmit_len (ops : List Op) (pop : CorePureOp) (args : List AluRef) :
    (aluEmit ops pop args).1.length = ops.length + 1 := by simp [aluEmit]

private theorem aluReadReg_len {w allowSp r lm ops ops' ref}
    (h : aluReadReg w allowSp r lm ops = some (ops', ref)) :
    ops'.length = ops.length + arm64SplitAluReadLen w r := by
  unfold aluReadReg arm64SplitAluReadLen at *
  dsimp only at h
  split at h
  · rename_i hZr; simp [hZr] at h ⊢; cases h; simp
  · rename_i hZr; simp only [hZr]
    cases hLoc : (if allowSp then arm64RegOrSpLoc? r else arm64GprLoc? r) with
    | none => rw [hLoc] at h; cases h
    | some loc =>
        rw [hLoc] at h; dsimp only at h
        cases hLk : @LocMap.lookup Arm64Loc arm64LocDecEq lm loc with
        | none => rw [hLk] at h; cases h
        | some v =>
            rw [hLk] at h; cases w <;> cases h <;> simp []

private theorem aluApplyShift_len (w ops val sh amt) :
    (aluApplyShift w ops val sh amt).1.length = ops.length + arm64SplitShiftLen amt := by
  unfold aluApplyShift arm64SplitShiftLen
  split <;> simp [aluEmit_len, Nat.add_assoc]

private theorem aluExtendReg_len {dstW r ext lm ops ops' ref}
    (h : aluExtendReg dstW r ext lm ops = some (ops', ref)) :
    ops'.length = ops.length + arm64SplitAluExtendLen dstW r ext := by
  unfold aluExtendReg arm64SplitAluExtendLen at *
  cases ext <;> dsimp only [extendSrcW] at h ⊢ <;>
    (cases hR : aluReadReg _ false r lm ops with
     | none => rw [hR] at h; cases h
     | some p =>
         rcases p with ⟨ops1, raw⟩; rw [hR] at h; dsimp only at h
         have h1 := aluReadReg_len hR
         split at h <;> (try split at h) <;> cases h <;>
           simp_all [Nat.add_assoc])

private theorem aluFinishGpr_len (w ops res) :
    (aluFinishGpr w ops res).length = ops.length + arm64SplitAluFinishLen w := by
  cases w <;> simp [aluFinishGpr, arm64SplitAluFinishLen, aluEmit]

private theorem aluLogicalCombine_len {w op ops lhs rhs exp}
    (h : aluLogicalCombine w op ops lhs rhs = some exp) :
    exp.length = ops.length + arm64SplitAluLogicalLen w op := by
  cases op <;> simp only [aluLogicalCombine, Option.some.injEq, reduceCtorEq] at h <;>
    subst h <;> simp [arm64SplitAluLogicalLen, aluFinishGpr_len, aluEmit_len, Nat.add_assoc]

private theorem aluBitfieldOps_len {w op rn immr imms lm exp}
    (h : aluBitfieldOps w op rn immr imms lm = some exp) :
    exp.length = arm64SplitBitfieldLen w op rn immr imms := by
  unfold aluBitfieldOps arm64SplitBitfieldLen at *
  dsimp only at h ⊢
  cases op with
  | BFM => cases h
  | UBFM =>
      cases hR : aluReadReg (arm64RegWidthToW w) false rn lm [] with
      | none => rw [hR] at h; cases h
      | some p =>
          rcases p with ⟨ops1, src⟩; rw [hR] at h; dsimp only at h
          have h1 := aluReadReg_len hR; simp only [List.length_nil, Nat.zero_add] at h1
          split at h
          · rename_i hc; cases h; simp [hc, aluFinishGpr_len, aluEmit_len, h1, Nat.add_assoc]
          · rename_i hc1; simp only [hc1]
            split at h
            · rename_i hc2; cases h; simp [hc2, aluFinishGpr_len, aluEmit_len, h1, Nat.add_assoc]
            · rename_i hc2; simp only [hc2]
              split at h
              · rename_i hc3; cases h; simp only [hc3, ite_true, aluFinishGpr_len, aluEmit_len]
                split <;> simp [aluEmit_len, h1] <;> omega
              · rename_i hc3; cases h; simp [hc3, aluFinishGpr_len, aluEmit_len, h1, Nat.add_assoc]
  | SBFM =>
      cases hR : aluReadReg (arm64RegWidthToW w) false rn lm [] with
      | none => rw [hR] at h; cases h
      | some p =>
          rcases p with ⟨ops1, src⟩; rw [hR] at h; dsimp only at h
          have h1 := aluReadReg_len hR; simp only [List.length_nil, Nat.zero_add] at h1
          split at h <;> (rename_i hc; cases h; simp [hc, aluFinishGpr_len, aluEmit_len, h1, Nat.add_assoc])

private theorem aluBfmOps_len {w rd rn immr imms lm exp}
    (h : aluBfmOps w rd rn immr imms lm = some exp) :
    exp.length = arm64SplitBfmLen w rd rn immr imms := by
  unfold aluBfmOps arm64SplitBfmLen at *
  dsimp only at h ⊢
  cases h1 : aluReadReg (arm64RegWidthToW w) false rd lm [] with
  | none => rw [h1] at h; cases h
  | some p1 =>
      rcases p1 with ⟨ops1, dst⟩; rw [h1] at h; dsimp only at h
      cases h2 : aluReadReg (arm64RegWidthToW w) false rn lm ops1 with
      | none => rw [h2] at h; cases h
      | some p2 =>
          rcases p2 with ⟨ops2, src⟩; rw [h2] at h; dsimp only at h
          have hl1 := aluReadReg_len h1; have hl2 := aluReadReg_len h2
          simp only [List.length_nil, Nat.zero_add] at hl1
          split at h
          · rename_i hc; cases h; simp only [hc, ite_true, aluFinishGpr_len, aluEmit_len]
            split <;> simp [aluEmit_len, hl2, hl1] <;> omega
          · rename_i hc; cases h; simp [hc, aluFinishGpr_len, aluEmit_len, hl2, hl1, Nat.add_assoc]

private theorem aluExtrOps_len {w rn rm lsb lm exp}
    (h : aluExtrOps w rn rm lsb lm = some exp) :
    exp.length = arm64SplitExtrLen w rn rm lsb := by
  unfold aluExtrOps arm64SplitExtrLen at *
  dsimp only at h ⊢
  split at h
  · rename_i hk; simp only [hk, ite_true]
    cases h1 : aluReadReg (arm64RegWidthToW w) false rm lm [] with
    | none => rw [h1] at h; cases h
    | some p =>
        rcases p with ⟨ops1, m⟩; rw [h1] at h; cases h
        have hl1 := aluReadReg_len h1; simp [aluFinishGpr_len, aluEmit_len, hl1, Nat.add_assoc]
  · rename_i hk; simp only [hk]
    split at h
    · rename_i heq; simp only [heq, ite_true]
      cases h1 : aluReadReg (arm64RegWidthToW w) false rn lm [] with
      | none => rw [h1] at h; cases h
      | some p =>
          rcases p with ⟨ops1, n⟩; rw [h1] at h; cases h
          have hl1 := aluReadReg_len h1; simp [aluFinishGpr_len, aluEmit_len, hl1, Nat.add_assoc]
    · rename_i heq; simp only [heq]
      cases h1 : aluReadReg (arm64RegWidthToW w) false rn lm [] with
      | none => rw [h1] at h; cases h
      | some p1 =>
          rcases p1 with ⟨ops1, n⟩; rw [h1] at h; dsimp only at h
          cases h2 : aluReadReg (arm64RegWidthToW w) false rm lm ops1 with
          | none => rw [h2] at h; cases h
          | some p2 =>
              rcases p2 with ⟨ops2, m⟩; rw [h2] at h; cases h
              have hl1 := aluReadReg_len h1; have hl2 := aluReadReg_len h2
              simp [aluFinishGpr_len, aluEmit_len, hl1, hl2, Nat.add_assoc]

private theorem aluDataProc1Ops_len {w op rn lm exp}
    (h : aluDataProc1Ops w op rn lm = some exp) :
    exp.length = arm64SplitDataProc1Len w op rn := by
  unfold aluDataProc1Ops arm64SplitDataProc1Len at *
  dsimp only at h ⊢
  cases h1 : aluReadReg (arm64RegWidthToW w) false rn lm [] with
  | none => rw [h1] at h; cases h
  | some p =>
      rcases p with ⟨ops1, v⟩; rw [h1] at h; dsimp only at h
      have hl1 := aluReadReg_len h1; simp only [List.length_nil, Nat.zero_add] at hl1
      cases op with
      | CLS => cases h
      | REV32 => cases w <;> (cases h; simp [aluFinishGpr_len, aluEmit_len, hl1, Nat.add_assoc])
      | _ => cases h; simp [aluFinishGpr_len, aluEmit_len, hl1, Nat.add_assoc]

private theorem arm64AluGprCheck_eq_some_len {cc rd st pref exp? st' n}
    (hZr : arm64IsZr rd = false)
    (hExp : ∀ exp, exp? = some exp → exp.length = n)
    (h : arm64AluGprCheck cc rd st pref exp? = some st') :
    pref.length = n := by
  unfold arm64AluGprCheck at h
  simp only [hZr, Bool.false_eq_true, ite_false] at h
  cases hG : arm64GprLoc? rd with
  | none => rw [hG] at h; cases h
  | some dst =>
      rw [hG] at h; dsimp only at h; split at h
      · cases exp? with
        | none => cases h
        | some exp =>
            dsimp only at h; split at h
            · rename_i hEq; rw [arm64OpsEq_iff] at hEq; rw [hEq]; exact hExp exp rfl
            · cases h
      · cases h

private theorem findSplit_of_aluGprExact (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (rd : Reg) (st : Arm64StepState)
    (exp? : Option (List Op)) (n : Nat) (ops : List Op)
    (hEq : ∀ pref, checkArm64Insn lm cc pc insn st pref = checkArm64AluInsn lm cc insn st pref)
    (hAlu : ∀ pref, checkArm64AluInsn lm cc insn st pref = arm64AluGprCheck cc rd st pref exp?)
    (hExp : ∀ exp, exp? = some exp → exp.length = n) :
    findArm64InsnSplit lm cc pc insn st ops = arm64SplitAluGprExact lm cc insn rd st n ops := by
  unfold arm64SplitAluGprExact
  by_cases hZr : arm64IsZr rd = true
  · simp only [hZr, ite_true]
    apply findSplit_of_zero
    rw [hEq [], hAlu []]; simp [arm64AluGprCheck, hZr, arm64OpsEq]
  · simp only [hZr]
    cases rd with
    | sp =>
        apply findSplit_of_none; intro pref
        rw [hEq pref, hAlu pref]; rfl
    | xzr => exact absurd rfl hZr
    | gpr idx =>
        apply findSplit_of_exactLenOn lm cc pc insn st (checkArm64AluInsn lm cc insn st) n ops
          (fun pref _ _ => hEq pref)
        intro pref _ st' _ hC
        rw [hAlu pref] at hC
        exact arm64AluGprCheck_eq_some_len (Bool.eq_false_iff.mpr hZr) hExp hC

private theorem flagEmit_push_len (e : FlagEmit) (pop : CorePureOp) (args : List FlagHandle) :
    (e.push pop args).1.opsRev.length = e.opsRev.length + 1 := rfl

private theorem emitReadReg_len {e m r w e' h}
    (he : emitReadReg e m r w = some (e', h)) :
    e'.opsRev.length = e.opsRev.length + arm64SplitFlagReadLen w r := by
  unfold emitReadReg arm64SplitFlagReadLen at *
  cases hLoc : arm64RegOrSpLoc? r with
  | none => rw [hLoc] at he; cases he; rfl
  | some loc =>
      rw [hLoc] at he; dsimp only at he
      cases hLk : @LocMap.lookup Arm64Loc arm64LocDecEq m loc with
      | none => rw [hLk] at he; cases he
      | some v => rw [hLk] at he; cases w <;> cases he <;> simp []

private theorem emitShift_len (e w val sh amt) :
    (emitShift e w val sh amt).1.opsRev.length = e.opsRev.length + arm64SplitShiftLen amt := by
  unfold emitShift arm64SplitShiftLen; split <;> simp [flagEmit_push_len, Nat.add_assoc]

private theorem emitExtend_len {e m rm ext dstW e' h}
    (he : emitExtend e m rm ext dstW = some (e', h)) :
    e'.opsRev.length = e.opsRev.length + arm64SplitFlagExtendLen dstW rm ext := by
  unfold emitExtend arm64SplitFlagExtendLen at *; dsimp only at he ⊢
  cases hR : emitReadReg e m rm (extendSrcW ext dstW) with
  | none => rw [hR] at he; cases he
  | some p =>
      rcases p with ⟨e1, raw⟩; rw [hR] at he; dsimp only at he
      have h1 := emitReadReg_len hR
      split at he <;> (try split at he) <;> cases he <;> simp_all [Nat.add_assoc]

private theorem emitWriteGpr_len {e rd w val e' u}
    (he : emitWriteGpr e rd w val = some (e', u)) :
    e'.opsRev.length = e.opsRev.length + arm64SplitFlagWriteLen w rd := by
  unfold emitWriteGpr arm64SplitFlagWriteLen at *; dsimp only at he
  cases hG : arm64GprLoc? rd with
  | some dst => rw [hG] at he; cases w <;> cases he <;> simp [flagEmit_push_len]
  | none => rw [hG] at he; dsimp only at he; split at he <;> cases he; simp

private theorem emitAddSubFlags_len {e w isSub rd lhs rhs e' u}
    (he : emitAddSubFlags e w isSub rd lhs rhs = some (e', u)) :
    e'.opsRev.length = e.opsRev.length + 6 + arm64SplitFlagWriteLen w rd := by
  unfold emitAddSubFlags at he; dsimp only at he
  cases isSub <;> simp only [Bool.false_eq_true, ite_true, ite_false] at he <;>
    (cases hW : emitWriteGpr _ rd w _ with
     | none => rw [hW] at he; cases he
     | some p =>
         rcases p with ⟨e2, g⟩; rw [hW] at he; cases he
         have h1 := emitWriteGpr_len hW
         simp only [emitNZFlags, flagEmit_push_len, h1]; omega)

private theorem emitLogicalFlags_len {e w inv rd lhs rhs e' u}
    (he : emitLogicalFlags e w inv rd lhs rhs = some (e', u)) :
    e'.opsRev.length = e.opsRev.length + 5 + (if inv then 1 else 0) + arm64SplitFlagWriteLen w rd := by
  unfold emitLogicalFlags at he; dsimp only at he
  cases inv <;> simp only [Bool.false_eq_true, ite_true, ite_false] at he ⊢ <;>
    (cases hW : emitWriteGpr _ rd w _ with
     | none => rw [hW] at he; cases he
     | some p =>
         rcases p with ⟨e3, g⟩; rw [hW] at he; cases he
         have h1 := emitWriteGpr_len hW
         simp only [emitNZFlags, flagEmit_push_len, h1]; omega)

private theorem emitAddSubCarry_len {e w op rd lhs rhs cIn e' u}
    (he : emitAddSubCarry e w op rd lhs rhs cIn = some (e', u)) :
    e'.opsRev.length = e.opsRev.length + arm64SplitAddSubCarryLen w op rd := by
  unfold emitAddSubCarry arm64SplitAddSubCarryLen at *
  cases op <;> simp only [AddSubOp.setsFlags, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ite_true, ite_false] at he ⊢ <;>
    (cases hW : emitWriteGpr _ rd w _ with
     | none => rw [hW] at he; cases he
     | some p =>
         rcases p with ⟨e2, g⟩; rw [hW] at he; cases he
         have h1 := emitWriteGpr_len hW
         simp only [emitNZFlags, flagEmit_push_len, h1]; omega)

private theorem emitCondCompareFlags_len (e w isSub cH lhs rhs nzcv) :
    (emitCondCompareFlags e w isSub cH lhs rhs nzcv).1.opsRev.length = e.opsRev.length + 14 := by
  unfold emitCondCompareFlags emitNZFlags; cases isSub <;> simp [flagEmit_push_len] <;> omega

private theorem emitCondSelect_len {e w op rd cH tV mV e' u}
    (he : emitCondSelect e w op rd cH tV mV = some (e', u)) :
    e'.opsRev.length = e.opsRev.length + arm64SplitCondSelectLen w op rd := by
  unfold emitCondSelect arm64SplitCondSelectLen at *; dsimp only at he
  have h1 := emitWriteGpr_len he
  cases op <;> simp only [flagEmit_push_len] at h1 ⊢ <;> omega

private theorem arm64CondOps_len {cond lm cOps v}
    (h : arm64CondOps cond lm = some (cOps, v)) :
    cOps.length = arm64SplitCondOpsLen cond := by
  cases cond <;> simp only [arm64CondOps, bind, Option.bind_eq_some_iff,
      Option.some.injEq, Prod.mk.injEq] at h <;>
    (try rcases h with ⟨rfl, _⟩) <;>
    (try rcases h with ⟨_, _, rfl, _⟩) <;>
    (try rcases h with ⟨_, _, _, _, rfl, _⟩) <;>
    (try rcases h with ⟨_, _, _, _, _, _, rfl, _⟩) <;>
    rfl

private theorem finishFlagRule_len {cc st pref prefixOps mBase e u st'}
    (h : finishFlagRule cc st pref prefixOps mBase e u = some st') :
    pref.length = prefixOps.length + e.opsRev.length := by
  unfold finishFlagRule at h; dsimp only at h
  split at h
  · rename_i hB; simp only [Bool.and_eq_true, arm64OpsEq_iff] at hB
    rw [hB.1.1]; simp
  · cases h

private theorem lookupRegOps_len {lm r bOps kb bv}
    (h : lookupRegOps lm r = some (bOps, kb, bv)) :
    bOps.length = arm64SplitMemRegLen r := by
  cases r with
  | xzr => cases h; rfl
  | sp =>
      unfold lookupRegOps at h; dsimp only [arm64RegOrSpLoc?] at h
      cases hL : @LocMap.lookup Arm64Loc arm64LocDecEq lm .sp with
      | none => rw [hL] at h; cases h
      | some v => rw [hL] at h; cases h; rfl
  | gpr idx =>
      unfold lookupRegOps at h
      cases hG : arm64RegOrSpLoc? (.gpr idx) with
      | none => rw [hG] at h; cases h
      | some loc =>
          rw [hG] at h; dsimp only at h
          cases hL : @LocMap.lookup Arm64Loc arm64LocDecEq lm loc with
          | none => rw [hL] at h; cases h
          | some v => rw [hL] at h; cases h; rfl

private theorem baseSpOps_len (r bv) : (baseSpOps r bv).1.length = arm64SplitMemSpLen r := by
  cases r <;> rfl

private theorem natAlignAssertOps_len (v sz) :
    (natAlignAssertOps v sz).length = arm64SplitMemAlignLen sz := by
  cases sz <;> rfl

private theorem extendIdxOps_len (v ext amt) :
    (extendIdxOps v ext amt).1.length = arm64SplitMemExtendIdxLen ext amt := by
  cases ext <;> unfold extendIdxOps arm64SplitMemExtendIdxLen <;> dsimp only <;> split <;> rfl

private theorem loadExtOps_len (w sz signed) :
    (loadExtOps w sz signed).length = arm64SplitLoadExtLen w sz signed := by
  cases sz <;> cases w <;> cases signed <;> rfl

private theorem matchOpsPrefix_len {ops pref k ea wb res}
    (h : matchOpsPrefix ops pref k ea wb = some res) :
    ops.length = pref.length + res.restOps.length := by
  unfold matchOpsPrefix at h; split at h
  · rename_i restTail hEq; cases h
    have hApp := (stripPrefixOps?_some_iff ops pref restTail).mp hEq
    rw [hApp, List.length_append]
  · cases h

private theorem matchOpsPrefix_append_none {ops p q k ea wb}
    (h : matchOpsPrefix ops p k ea wb = none) :
    ∀ k' ea' wb', matchOpsPrefix ops (p ++ q) k' ea' wb' = none := by
  intro k' ea' wb'
  unfold matchOpsPrefix at h ⊢
  split at h
  · cases h
  · rename_i hF; split
    · rename_i restTail hT
      have hApp := (stripPrefixOps?_some_iff ops (p ++ q) restTail).mp hT
      rw [List.append_assoc] at hApp
      have hSome := (stripPrefixOps?_some_iff ops p (q ++ restTail)).mpr hApp
      rw [hSome] at hF; cases hF
    · rfl

private theorem checkAddrOps_len (st : Arm64StepState) (addr : AddrMode) (accessW : MemW)
    (ops pref tail : List Op) (res : AddrCheckRes)
    (hPref : ops = pref ++ tail)
    (hAddr : checkAddrOps st addr accessW pref = some res) :
    ∃ n, arm64SplitAddrPrefLen? st addr ops = some n ∧ pref.length = n + res.restOps.length := by
  cases addr with
  | Offset base imm | UnscaledOffset base imm =>
      unfold checkAddrOps at hAddr; dsimp only at hAddr
      cases hB : lookupRegOps st.locMap base with
      | none => rw [hB] at hAddr; cases hAddr
      | some p =>
          rcases p with ⟨bOps, kb, bVar⟩; rw [hB] at hAddr
          have hbl := lookupRegOps_len hB
          cases base with
          | sp =>
              dsimp only at hAddr
              cases hSpill : checkSpillDemotePrefix st bVar imm accessW pref with
              | some r =>
                  rw [hSpill] at hAddr; cases hAddr
                  unfold checkSpillDemotePrefix at hSpill
                  cases pref with
                  | nil => cases hSpill
                  | cons o0 rest0 =>
                      cases o0 <;> try cases hSpill
                      rename_i pop args
                      cases pop <;> try cases hSpill
                      cases args <;> try cases hSpill
                      dsimp only at hSpill
                      split at hSpill
                      · rename_i hAny; split at hSpill
                        · rename_i restTail hEq; cases hSpill
                          have hApp := (stripPrefixOps?_some_iff rest0 _ restTail).mp hEq
                          have hNonEmpty : st.spills.isEmpty = false := by
                            cases hS : st.spills with
                            | nil => simp [hS] at hAny
                            | cons _ _ => rfl
                          refine ⟨10, ?_, ?_⟩
                          · simp [arm64SplitAddrPrefLen?, hPref, hNonEmpty]
                          · have hGe := congrArg List.length hApp
                            simp [spAlignAssertOps] at hGe ⊢; omega
                        · cases hSpill
                      · cases hSpill
              | none =>
                  rw [hSpill] at hAddr
                  have hNoAlloca : ∀ slot off rest, ops ≠ .pure (.allocaAddr slot off) [] :: rest := by
                    intro slot off rest hOps
                    have hBase : bOps = [] := by
                      cases bOps with | nil => rfl | cons _ _ => simp [arm64SplitMemRegLen] at hbl
                    have hHead : pref = [] ∨ ∃ r, pref = .pure (.allocaAddr slot off) [] :: r := by
                      cases pref with
                      | nil => left; rfl
                      | cons a r =>
                          right; rw [hPref] at hOps; injection hOps with hA _; exact ⟨r, by rw [hA]⟩
                    have hFail : ∀ m k e, matchOpsPrefix pref (spAlignAssertOps bVar ++ m) k e none = none := by
                      intro m k e; unfold matchOpsPrefix
                      rcases hHead with rfl | ⟨r, rfl⟩
                      · simp [spAlignAssertOps, stripPrefixOps?]
                      · simp [spAlignAssertOps, stripPrefixOps?, arm64OpEq, arm64CorePureOpEq]
                    simp only [baseSpOps, hBase, List.nil_append] at hAddr
                    split at hAddr
                    · have h1 := hFail [] (kb + 4) (bVar + 4); simp only [List.append_nil] at h1
                      rw [h1, hFail _ _ _] at hAddr; cases hAddr
                    · rw [hFail _ _ _] at hAddr; cases hAddr
                  have hPrefLen : arm64SplitAddrPrefLen? st (.Offset .sp imm) ops =
                      some (arm64SplitMemRegLen .sp + arm64SplitMemSpLen .sp + (if imm == 0#64 then 0 else 2)) ∧
                      arm64SplitAddrPrefLen? st (.UnscaledOffset .sp imm) ops =
                      some (arm64SplitMemRegLen .sp + arm64SplitMemSpLen .sp + (if imm == 0#64 then 0 else 2)) := by
                    cases ops with
                    | nil => simp [arm64SplitAddrPrefLen?]
                    | cons o0 r0 =>
                        cases o0 <;> try (simp [arm64SplitAddrPrefLen?]; done)
                        rename_i pop args; cases pop <;> try (simp [arm64SplitAddrPrefLen?]; done)
                        cases args <;> try (simp [arm64SplitAddrPrefLen?]; done)
                        exact absurd rfl (hNoAlloca _ _ r0)
                  refine ⟨_, by first | exact hPrefLen.1 | exact hPrefLen.2, ?_⟩
                  cases hZ : (imm == 0#64) with
                  | true =>
                      simp only [hZ, ite_true] at hAddr ⊢
                      cases hM : matchOpsPrefix pref (bOps ++ (baseSpOps .sp bVar).1) (kb + (baseSpOps .sp bVar).2.1) (baseSpOps .sp bVar).2.2 none with
                      | some r =>
                          rw [hM] at hAddr; cases hAddr
                          have hl := matchOpsPrefix_len hM
                          simp [hbl, baseSpOps_len] at hl; omega
                      | none =>
                          rw [hM, matchOpsPrefix_append_none hM] at hAddr; cases hAddr
                  | false =>
                      simp only [hZ, Bool.false_eq_true, ite_false] at hAddr ⊢
                      have hl := matchOpsPrefix_len hAddr
                      simp [hbl, baseSpOps_len] at hl; omega
          | gpr idx =>
              dsimp only at hAddr
              refine ⟨arm64SplitMemRegLen (.gpr idx) + arm64SplitMemSpLen (.gpr idx) + (if imm == 0#64 then 0 else 2),
                by cases ops <;> simp [arm64SplitAddrPrefLen?], ?_⟩
              cases hZ : (imm == 0#64) with
              | true =>
                  simp only [hZ, ite_true] at hAddr ⊢
                  cases hM : matchOpsPrefix pref (bOps ++ (baseSpOps (.gpr idx) bVar).1) _ _ none with
                  | some r =>
                      rw [hM] at hAddr; cases hAddr
                      have hl := matchOpsPrefix_len hM
                      simp [hbl, baseSpOps_len] at hl; omega
                  | none =>
                      rw [hM, matchOpsPrefix_append_none hM] at hAddr; cases hAddr
              | false =>
                  simp only [hZ, Bool.false_eq_true, ite_false] at hAddr ⊢
                  have hl := matchOpsPrefix_len hAddr
                  simp [hbl, baseSpOps_len] at hl; omega
          | xzr =>
              dsimp only at hAddr
              refine ⟨arm64SplitMemRegLen .xzr + arm64SplitMemSpLen .xzr + (if imm == 0#64 then 0 else 2),
                by cases ops <;> simp [arm64SplitAddrPrefLen?], ?_⟩
              cases hZ : (imm == 0#64) with
              | true =>
                  simp only [hZ, ite_true] at hAddr ⊢
                  cases hM : matchOpsPrefix pref (bOps ++ (baseSpOps .xzr bVar).1) _ _ none with
                  | some r =>
                      rw [hM] at hAddr; cases hAddr
                      have hl := matchOpsPrefix_len hM
                      simp [hbl, baseSpOps_len] at hl; omega
                  | none =>
                      rw [hM, matchOpsPrefix_append_none hM] at hAddr; cases hAddr
              | false =>
                  simp only [hZ, Bool.false_eq_true, ite_false] at hAddr ⊢
                  have hl := matchOpsPrefix_len hAddr
                  simp [hbl, baseSpOps_len] at hl; omega
  | PreIndex base imm =>
      unfold checkAddrOps at hAddr; dsimp only at hAddr
      cases hB : lookupRegOps st.locMap base with
      | none => rw [hB] at hAddr; cases hAddr
      | some p =>
          rcases p with ⟨bOps, kb, bVar⟩; rw [hB] at hAddr; dsimp only at hAddr
          have hbl := lookupRegOps_len hB; have hl := matchOpsPrefix_len hAddr
          refine ⟨_, rfl, ?_⟩; simp [hbl, baseSpOps_len] at hl; omega
  | PostIndex base imm =>
      unfold checkAddrOps at hAddr; dsimp only at hAddr
      cases hB : lookupRegOps st.locMap base with
      | none => rw [hB] at hAddr; cases hAddr
      | some p =>
          rcases p with ⟨bOps, kb, bVar⟩; rw [hB] at hAddr; dsimp only at hAddr
          have hbl := lookupRegOps_len hB; have hl := matchOpsPrefix_len hAddr
          refine ⟨_, rfl, ?_⟩; simp [hbl, baseSpOps_len] at hl; omega
  | RegOffset base index ext amount =>
      unfold checkAddrOps at hAddr; dsimp only at hAddr
      split at hAddr
      · cases hAddr
      · rename_i hLt
        have hLt' : amount < 64 := by simpa using hLt
        cases hB : lookupRegOps st.locMap base with
        | none => rw [hB] at hAddr; cases hAddr
        | some p1 =>
            cases hI : lookupRegOps st.locMap index with
            | none => rw [hB, hI] at hAddr; cases hAddr
            | some p2 =>
                rcases p1 with ⟨bOps, kb, bVar⟩; rcases p2 with ⟨iOps, ki, iVar0⟩
                rw [hB, hI] at hAddr; dsimp only at hAddr
                have hbl := lookupRegOps_len hB; have hil := lookupRegOps_len hI
                have hl := matchOpsPrefix_len hAddr
                refine ⟨arm64SplitMemRegLen base + arm64SplitMemSpLen base + arm64SplitMemRegLen index +
                  arm64SplitMemExtendIdxLen ext amount + 1, by simp [arm64SplitAddrPrefLen?, hLt'], ?_⟩
                simp [hbl, hil, baseSpOps_len, extendIdxOps_len] at hl; omega

private theorem findSplit_of_addrExact (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st : Arm64StepState) (addr : AddrMode)
    (accessW : MemW) (chk : List Op → Option Arm64StepState) (tailLen : Nat) (ops : List Op)
    (hEq : ∀ pref, checkArm64Insn lm cc pc insn st pref = chk pref)
    (hAddrTail : ∀ pref st', chk pref = some st' →
      ∃ res, checkAddrOps st addr accessW pref = some res ∧ res.restOps.length = tailLen) :
    findArm64InsnSplit lm cc pc insn st ops = arm64SplitAddrExact st addr chk tailLen ops := by
  unfold arm64SplitAddrExact
  cases hN : arm64SplitAddrPrefLen? st addr ops with
  | none =>
      apply findSplit_of_noneOn; intro pref tail hApp
      rw [hEq pref]
      cases hC : chk pref with
      | none => rfl
      | some st' =>
          rcases hAddrTail pref st' hC with ⟨res, hA, _⟩
          rcases checkAddrOps_len st addr accessW ops pref tail res hApp hA with ⟨n, hN', _⟩
          rw [hN] at hN'; cases hN'
  | some addrLen =>
      apply findSplit_of_exactLenOn lm cc pc insn st chk (addrLen + tailLen) ops
        (fun pref _ _ => hEq pref)
      intro pref tail st' hApp hC
      rcases hAddrTail pref st' hC with ⟨res, hA, hT⟩
      rcases checkAddrOps_len st addr accessW ops pref tail res hApp hA with ⟨n, hN', hPl⟩
      rw [hN] at hN'; cases hN'; omega

private theorem checkSimdStructPostIdx_len {cc st rnLoc eaVar postIdx rm tb pushed lm rest st'}
    (h : checkSimdStructPostIdx cc st rnLoc eaVar postIdx rm tb pushed lm rest = some st') :
    rest.length = arm64SplitSimdStructPostLen postIdx rm := by
  unfold checkSimdStructPostIdx arm64SplitSimdStructPostLen at *; dsimp only at h ⊢
  cases postIdx with
  | false =>
      simp only [Bool.not_false, ite_true] at h ⊢
      split at h
      · rename_i hE; simp at hE; simp [hE]
      · cases h
  | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h ⊢
      cases hRm : (rm == 31#5) with
      | true =>
          simp only [hRm, ite_true] at h ⊢
          split at h
          · rename_i hEq; rw [arm64OpsEq_iff] at hEq; simp [hEq]
          · cases h
      | false =>
          simp only [hRm, Bool.false_eq_true, ite_false] at h ⊢
          split at h
          · cases hLk : st.locMap.lookup _ with
            | none => rw [hLk] at h; cases h
            | some rmVar =>
                rw [hLk] at h; dsimp only at h
                split at h
                · rename_i hEq; rw [arm64OpsEq_iff] at hEq; simp [hEq]
                · cases h
          · cases h

private theorem stripSimdStructOpsPrefix_len {ops pref rest}
    (h : stripSimdStructOpsPrefix ops pref = some rest) :
    ops.length = pref.length + rest.length := by
  have hApp := (stripPrefixOps?_some_iff ops pref rest).mp h
  rw [hApp, List.length_append]

private theorem simdStructLookupVRegs_len : ∀ {lm vt n vs},
    simdStructLookupVRegs lm vt n = some vs → vs.length = n
  | _, _, 0, _, h => by cases h; rfl
  | lm, vt, k + 1, vs, h => by
      unfold simdStructLookupVRegs at h
      cases h1 : lm.lookup (Arm64Loc.ofVReg vt) <;>
        cases h2 : simdStructLookupVRegs lm (vt + 1#5) k <;>
        rw [h1, h2] at h <;> try cases h
      simp [simdStructLookupVRegs_len h2]

private theorem simdStructLoadNChunksOps_len (q ea n) (hn : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) :
    (simdStructLoadNChunksOps q ea n).1.length = n * (if q then 1 else 2) + 2 * (n - 1) := by
  rcases hn with rfl | rfl | rfl | rfl <;> cases q <;>
    simp [simdStructLoadNChunksOps, simdStructLoadChunkOps, simdStructChunkAddrOps]

private theorem simdStructStoreNChunksOps_len (q ea bp vs) (hn : vs.length = 1 ∨ vs.length = 2 ∨ vs.length = 3 ∨ vs.length = 4) :
    (simdStructStoreNChunksOps q ea bp vs).1.length = vs.length * (if q then 1 else 2) + 2 * (vs.length - 1) := by
  rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;> simp at hn <;> cases q <;>
    simp [simdStructStoreNChunksOps, simdStructStoreChunkOps, simdStructChunkAddrOps]

private theorem simdDeinterleaveOps_len (q sz selem cv) (h : selem = 2 ∨ selem = 3 ∨ selem = 4) :
    (simdDeinterleaveOps q sz selem cv).length = selem := by
  rcases h with rfl | rfl | rfl <;> rfl

private theorem simdInterleaveOps_len (q sz selem vv) (h : selem = 2 ∨ selem = 3 ∨ selem = 4) :
    (simdInterleaveOps q sz selem vv).1.length = selem ∧
      (simdInterleaveOps q sz selem vv).2.length = selem := by
  rcases h with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

private theorem findSplit_of_flagGprExact (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (rd : Reg) (st : Arm64StepState) (n : Nat) (ops : List Op)
    (hEq : ∀ pref, checkArm64Insn lm cc pc insn st pref = checkArm64FlagsInsn lm cc insn st pref)
    (hSp : rd = .sp → ∀ pref, checkArm64FlagsInsn lm cc insn st pref = none)
    (hLen : rd ≠ .sp → ∀ pref st', checkArm64FlagsInsn lm cc insn st pref = some st' → pref.length = n) :
    findArm64InsnSplit lm cc pc insn st ops = arm64SplitFlagGprExact lm cc insn rd st n ops := by
  unfold arm64SplitFlagGprExact
  cases rd with
  | sp => apply findSplit_of_none; intro pref; rw [hEq pref]; exact hSp rfl pref
  | gpr _ | xzr =>
      apply findSplit_of_exactLenOn lm cc pc insn st (checkArm64FlagsInsn lm cc insn st) n ops
        (fun pref _ _ => hEq pref)
      intro pref _ st' _ hC; exact hLen (by intro h; cases h) pref st' hC

private theorem checkAdrInsn_cases {cc pc page rd offset st pref st'}
    (h : checkAdrInsn cc pc page rd offset st pref = some st') :
    (∃ c, pref = [.pure (.const .w64 c) []]) ∨
    (∃ s a c, pref = [.pure (.symAddr s a) [], .pure (.const .w64 c) [],
      .pure (.cmp .eq .w64) [1, 0], .assert 0]) := by
  cases pref with
  | nil => cases h
  | cons o0 r0 =>
    cases o0 with
    | pure pop0 args0 =>
      cases pop0 with
      | const w0 c0 =>
        cases w0 <;> try cases h
        cases args0 <;> try cases h
        cases r0 with
        | nil => exact Or.inl ⟨c0, rfl⟩
        | cons _ _ => cases h
      | symAddr s0 a0 =>
        cases args0 <;> try cases h
        cases r0 with
        | nil => cases h
        | cons o1 r1 =>
          cases o1 with
          | pure pop1 args1 =>
            cases pop1 with
            | const w1 c1 =>
              cases w1 <;> try cases h
              cases args1 <;> try cases h
              cases r1 with
              | nil => cases h
              | cons o2 r2 =>
                cases o2 with
                | pure pop2 args2 =>
                  cases pop2 with
                  | cmp cmpOp w2 =>
                    cases cmpOp <;> try cases h
                    cases w2 <;> try cases h
                    cases args2 with
                    | nil => cases h
                    | cons v0 vr0 =>
                      cases v0 with
                      | zero => cases h
                      | succ v0' =>
                        cases v0' with
                        | succ _ => cases h
                        | zero =>
                          cases vr0 with
                          | nil => cases h
                          | cons v1 vr1 =>
                            cases v1 with
                            | succ _ => cases h
                            | zero =>
                              cases vr1 with
                              | cons _ _ => cases h
                              | nil =>
                                cases r2 with
                                | nil => cases h
                                | cons o3 r3 =>
                                  cases o3 with
                                  | assert v3 =>
                                    cases v3 with
                                    | succ _ => cases h
                                    | zero =>
                                      cases r3 with
                                      | nil => exact Or.inr ⟨s0, a0, c1, rfl⟩
                                      | cons _ _ => cases h
                                  | _ => cases h
                  | _ => cases h
                | _ => cases h
            | _ => cases h
          | _ => cases h
      | _ => cases h
    | _ => cases h

private theorem checkArm64Insn_eq_of_alu_only (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st : Arm64StepState) (pref : List Op)
    (hF : checkArm64FlagsInsn lm cc insn st pref = none)
    (hM : checkArm64MemInsn lm cc pc insn st pref = none)
    (hS : checkArm64SimdMemInsn lm cc insn st pref = none) :
    checkArm64Insn lm cc pc insn st pref = checkArm64AluInsn lm cc insn st pref := by
  unfold checkArm64Insn; rw [hF, hM, hS]; cases checkArm64AluInsn lm cc insn st pref <;> rfl

private theorem checkArm64Insn_eq_of_flags_only (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st : Arm64StepState) (pref : List Op)
    (hA : checkArm64AluInsn lm cc insn st pref = none)
    (hM : checkArm64MemInsn lm cc pc insn st pref = none)
    (hS : checkArm64SimdMemInsn lm cc insn st pref = none) :
    checkArm64Insn lm cc pc insn st pref = checkArm64FlagsInsn lm cc insn st pref := by
  unfold checkArm64Insn; rw [hA, hM, hS]; cases checkArm64FlagsInsn lm cc insn st pref <;> rfl

private theorem checkArm64Insn_eq_of_mem_only (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st : Arm64StepState) (pref : List Op)
    (hA : checkArm64AluInsn lm cc insn st pref = none)
    (hF : checkArm64FlagsInsn lm cc insn st pref = none)
    (hS : checkArm64SimdMemInsn lm cc insn st pref = none) :
    checkArm64Insn lm cc pc insn st pref = checkArm64MemInsn lm cc pc insn st pref := by
  unfold checkArm64Insn; rw [hA, hF, hS]; cases checkArm64MemInsn lm cc pc insn st pref <;> rfl

private theorem checkArm64Insn_eq_island_of_fallback (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st : Arm64StepState) (pref : List Op)
    (hA : checkArm64AluInsn lm cc insn st pref = checkArm64AluIslandFallback lm cc insn st pref)
    (hF : checkArm64FlagsInsn lm cc insn st pref = none)
    (hM : checkArm64MemInsn lm cc pc insn st pref = none)
    (hS : checkArm64SimdMemInsn lm cc insn st pref = none) :
    checkArm64Insn lm cc pc insn st pref =
      match (generalizing := false) pref with | [op] => arm64CheckIslandFast lm cc insn st op | _ => none := by
  rw [checkArm64Insn_eq_of_alu_only lm cc pc insn st pref hF hM hS, hA]
  exact checkArm64AluIslandFallback_eq_fast lm cc insn st pref

private theorem findSplitFast_eq_adr (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (page : Bool) (rd : Reg) (offset : BitVec 64)
    (st : Arm64StepState) (ops : List Op) :
    arm64SplitAdrInsn cc pc page rd offset st ops =
      findArm64InsnSplit lm cc pc (.adr page rd offset) st ops := by
  have hChk : ∀ pref, checkArm64Insn lm cc pc (.adr page rd offset) st pref =
      checkAdrInsn cc pc page rd offset st pref := fun pref => by
    have hA : checkArm64AluInsn lm cc (.adr page rd offset) st pref = none := by
      cases pref with | nil => rfl | cons _ r => cases r <;> rfl
    exact checkArm64Insn_eq_of_mem_only lm cc pc (.adr page rd offset) st pref hA rfl rfl
  cases ops with
  | nil =>
      symm; apply findSplit_of_noneOn; intro pref tail hApp
      rw [hChk pref]; cases pref with | nil => rfl | cons _ _ => cases hApp
  | cons o0 r0 =>
      by_cases hC : ∃ c, o0 = .pure (.const .w64 c) []
      · rcases hC with ⟨c0, rfl⟩
        symm
        rw [findSplit_of_exactLenOn lm cc pc (.adr page rd offset) st
          (checkAdrInsn cc pc page rd offset st) 1 _ (fun pref _ _ => hChk pref)]
        · change (match checkAdrInsn cc pc page rd offset st [Op.pure (.const .w64 c0) []] with
            | some st' => some (st', [Op.pure (.const .w64 c0) []], r0)
            | none => none) =
            (if c0 == (if page then pc &&& 0xfffffffffffff000#64 else pc) + offset then
              match checkGprWriteUpdate cc st rd (LocMap.shift st.locMap 1) 0 with
              | none => none
              | some lm1 => some ({ st with locMap := lm1 }, [Op.pure (.const .w64 c0) []], r0)
            else none)
          change (match (if c0 == (if page then pc &&& 0xfffffffffffff000#64 else pc) + offset then
              match checkGprWriteUpdate cc st rd (LocMap.shift st.locMap 1) 0 with
              | none => none
              | some lm1 => some { st with locMap := lm1 }
            else none) with | some st' => some (st', [Op.pure (.const .w64 c0) []], r0) | none => none) = _
          cases (c0 == (if page then pc &&& 0xfffffffffffff000#64 else pc) + offset) with
          | false => rfl
          | true => cases checkGprWriteUpdate cc st rd (st.locMap.shift 1) 0 <;> rfl
        · intro pref tail st' hApp hA
          rcases checkAdrInsn_cases hA with ⟨c, rfl⟩ | ⟨s, a, c, rfl⟩
          · rfl
          · cases hApp
      · by_cases hS : ∃ s a, o0 = .pure (.symAddr s a) []
        · rcases hS with ⟨s0, a0, rfl⟩
          symm
          rw [findSplit_of_exactLenOn lm cc pc (.adr page rd offset) st
            (checkAdrInsn cc pc page rd offset st) 4 _ (fun pref _ _ => hChk pref)]
          · rcases r0 with _ | ⟨o1, _ | ⟨o2, _ | ⟨o3, rest⟩⟩⟩ <;> rfl
          · intro pref tail st' hApp hA
            rcases checkAdrInsn_cases hA with ⟨c, rfl⟩ | ⟨s, a, c, rfl⟩
            · cases hApp
            · rfl
        · have h1 : ∀ c, o0 ≠ .pure (.const .w64 c) [] := fun c h => hC ⟨c, h⟩
          have h2 : ∀ s a, o0 ≠ .pure (.symAddr s a) [] := fun s a h => hS ⟨s, a, h⟩
          have hNone : findArm64InsnSplit lm cc pc (.adr page rd offset) st (o0 :: r0) = none := by
            apply findSplit_of_noneOn; intro pref tail hApp; rw [hChk pref]
            cases hA : checkAdrInsn cc pc page rd offset st pref with
            | none => rfl
            | some st' =>
                rcases checkAdrInsn_cases hA with ⟨c, rfl⟩ | ⟨s, a, c, rfl⟩
                · injection hApp with hEq _; exact absurd hEq (h1 c)
                · injection hApp with hEq _; exact absurd hEq (h2 s a)
          rw [hNone]
          unfold arm64SplitAdrInsn
          cases o0 <;> try rfl
          rename_i p args; cases args <;> try rfl
          cases p <;> try rfl
          · rename_i w c; cases w <;> first | rfl | exact absurd rfl (h1 c)
          · rename_i s a; exact absurd rfl (h2 s a)

private theorem findSplitFast_eq_addSubImm (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (w : RegWidth) (op : AddSubOp) (rd rn : Reg)
    (imm12 : BitVec 12) (shift12 : Bool) (st : Arm64StepState) (ops : List Op) :
    findArm64InsnSplitFast lm cc pc (.addSubImm w op rd rn imm12 shift12) st ops =
      findArm64InsnSplit lm cc pc (.addSubImm w op rd rn imm12 shift12) st ops := by
  symm
  have hOpCases : (op = .ADD ∨ op = .SUB) ∨ (op = .ADDS ∨ op = .SUBS) := by
    cases op <;> simp
  rcases hOpCases with hNonFlag | hFlag
  · by_cases hSpSp : w = .W64 ∧ rd = .sp ∧ rn = .sp
    · rcases hSpSp with ⟨rfl, rfl, rfl⟩
      have hChk : ∀ pref, checkArm64Insn lm cc pc (.addSubImm .W64 op .sp .sp imm12 shift12) st pref =
          checkSpAdjustInsn op imm12 shift12 st pref := by
        intro pref; rcases hNonFlag with rfl | rfl
        · unfold checkArm64Insn
          have h1 : checkArm64AluInsn lm cc (.addSubImm .W64 .ADD .sp .sp imm12 shift12) st pref = none := rfl
          have h2 : checkArm64FlagsInsn lm cc (.addSubImm .W64 .ADD .sp .sp imm12 shift12) st pref = none := rfl
          rw [h1, h2]; dsimp only [checkArm64MemInsn, checkArm64SimdMemInsn]
          cases checkSpAdjustInsn .ADD imm12 shift12 st pref <;> rfl
        · unfold checkArm64Insn
          have h1 : checkArm64AluInsn lm cc (.addSubImm .W64 .SUB .sp .sp imm12 shift12) st pref = none := rfl
          have h2 : checkArm64FlagsInsn lm cc (.addSubImm .W64 .SUB .sp .sp imm12 shift12) st pref = none := rfl
          rw [h1, h2]; dsimp only [checkArm64MemInsn, checkArm64SimdMemInsn]
          cases checkSpAdjustInsn .SUB imm12 shift12 st pref <;> rfl
      have hFast : findArm64InsnSplitFast lm cc pc (.addSubImm .W64 op .sp .sp imm12 shift12) st ops =
          (match checkSpAdjustInsn op imm12 shift12 st [] with
           | some st' => some (st', [], ops)
           | none => none) := by rcases hNonFlag with rfl | rfl <;> rfl
      rw [hFast]
      cases hSp : checkSpAdjustInsn op imm12 shift12 st [] with
      | some st' => apply findSplit_of_zero; rw [hChk []]; exact hSp
      | none =>
          apply findSplit_of_none; intro pref; rw [hChk pref]
          cases pref with | nil => exact hSp | cons _ _ => rfl
    · have hChk : ∀ pref, checkArm64Insn lm cc pc (.addSubImm w op rd rn imm12 shift12) st pref =
          checkArm64AluInsn lm cc (.addSubImm w op rd rn imm12 shift12) st pref := by
        intro pref; unfold checkArm64Insn
        cases hA : checkArm64AluInsn lm cc (.addSubImm w op rd rn imm12 shift12) st pref with
        | some st' => rfl
        | none =>
            have hF : checkArm64FlagsInsn lm cc (.addSubImm w op rd rn imm12 shift12) st pref = none := by
              rcases hNonFlag with rfl | rfl <;> rfl
            have hM : checkArm64MemInsn lm cc pc (.addSubImm w op rd rn imm12 shift12) st pref = none := by
              unfold checkArm64MemInsn; cases w <;> cases rd <;> cases rn <;>
                first | rfl | exact absurd ⟨rfl, rfl, rfl⟩ hSpSp
            rw [hF, hM]; rfl
      have hFastDef : findArm64InsnSplitFast lm cc pc (.addSubImm w op rd rn imm12 shift12) st ops =
          (if arm64IsZr rd then some (st, [], ops)
           else match rd with
           | .sp => none
           | _ =>
               let isAlloca : Bool := match ops with
                 | .pure (.allocaAddr _ _) [] :: _ => true
                 | _ => false
               if isAlloca then none
               else
                 arm64SplitAtExact (checkArm64AluInsn lm cc (.addSubImm w op rd rn imm12 shift12) st)
                   (arm64SplitAluReadLen (arm64RegWidthToW w) rn + 2 + arm64SplitAluFinishLen w) ops) := by
        change arm64SplitAddSubImm lm cc w op rd rn imm12 shift12 st ops = _
        rcases hNonFlag with rfl | rfl <;> (unfold arm64SplitAddSubImm; cases w <;> cases rd <;> cases rn <;> first | rfl | exact absurd ⟨rfl, rfl, rfl⟩ hSpSp)
      rw [hFastDef]
      let bop : BinOp := match op with | .ADD => .add | _ => .sub
      let expOpt : Option (List Op) :=
        match aluReadReg (arm64RegWidthToW w) true rn st.locMap [] with
        | none => none
        | some (b, lhs) =>
            let imm64 : BitVec 64 := if shift12 then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64
            let (b, rhs) := aluEmit b (.const (arm64RegWidthToW w) (imm64.truncate (arm64RegWidthToW w).bits)) []
            let (b, res) := aluEmit b (.bin bop (arm64RegWidthToW w)) [lhs, rhs]
            some (aluFinishGpr w b res)
      have hAlu : ∀ pref, checkArm64AluInsn lm cc (.addSubImm w op rd rn imm12 shift12) st pref =
          arm64AluGprCheck cc rd st pref expOpt := by
        intro pref; rcases hNonFlag with rfl | rfl <;> rfl
      by_cases hZr : arm64IsZr rd = true
      · simp only [hZr, ite_true]
        apply findSplit_of_zero
        rw [hChk [], hAlu []]; simp [arm64AluGprCheck, hZr, arm64OpsEq]
      · simp only [hZr]
        cases rd with
        | sp => apply findSplit_of_none; intro pref; rw [hChk pref, hAlu pref]; rfl
        | xzr => exact absurd rfl hZr
        | gpr idx =>
            have hExpLen : ∀ exp, expOpt = some exp →
                exp.length = arm64SplitAluReadLen (arm64RegWidthToW w) rn + 2 + arm64SplitAluFinishLen w ∧
                  ∀ slot off r, exp ≠ .pure (.allocaAddr slot off) [] :: r := by
              intro exp hE; dsimp only [expOpt] at hE
              cases hR : aluReadReg (arm64RegWidthToW w) true rn st.locMap [] with
              | none => rw [hR] at hE; cases hE
              | some p =>
                  rcases p with ⟨b, lhs⟩; rw [hR] at hE; dsimp only at hE; cases hE
                  have hl := aluReadReg_len hR
                  refine ⟨by simp [aluFinishGpr_len, aluEmit_len, hl, Nat.add_assoc], ?_⟩
                  intro slot off r hEq
                  unfold aluFinishGpr aluEmit at hEq
                  unfold aluReadReg at hR; dsimp only at hR
                  split at hR
                  · cases hR; cases w <;> simp [] at hEq
                  · cases hL : arm64RegOrSpLoc? rn with
                    | none => rw [hL] at hR; simp only [ite_true] at hR; cases hR
                    | some loc =>
                        rw [hL] at hR; simp only [ite_true] at hR
                        cases hLk : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap loc with
                        | none => rw [hLk] at hR; cases hR
                        | some v =>
                            rw [hLk] at hR; cases w <;> (cases hR; simp [] at hEq)
            cases ops with
            | cons o0 r0 =>
                cases o0 with
                | pure p0 a0 =>
                    cases p0 with
                    | allocaAddr slot off =>
                        cases a0 with
                        | nil =>
                            apply findSplit_of_noneOn; intro pref tail hApp
                            rw [hChk pref, hAlu pref]
                            cases hC : arm64AluGprCheck cc (.gpr idx) st pref expOpt with
                            | none => rfl
                            | some st' =>
                                unfold arm64AluGprCheck at hC
                                simp only [Bool.eq_false_iff.mpr hZr, Bool.false_eq_true, ite_false] at hC
                                cases hG : arm64GprLoc? (.gpr idx) with
                                | none => rw [hG] at hC; cases hC
                                | some dst =>
                                    rw [hG] at hC; dsimp only at hC; split at hC
                                    · cases hE : expOpt with
                                      | none => rw [hE] at hC; cases hC
                                      | some exp =>
                                          rw [hE] at hC; dsimp only at hC; split at hC
                                          · rename_i hEq; rw [arm64OpsEq_iff] at hEq
                                            have ⟨hl, hNo⟩ := hExpLen exp hE
                                            cases pref with
                                            | nil => simp [← hEq] at hl; omega
                                            | cons a r =>
                                                injection hApp with hA _; subst hA
                                                exact absurd hEq.symm (hNo slot off r)
                                          · cases hC
                                    · cases hC
                        | cons _ _ =>
                            apply findSplit_of_exactLenOn lm cc pc _ st (checkArm64AluInsn lm cc _ st) _ _
                              (fun pref _ _ => hChk pref)
                            intro pref _ st' _ hC; rw [hAlu pref] at hC
                            exact arm64AluGprCheck_eq_some_len (Bool.eq_false_iff.mpr hZr)
                              (fun exp hE => (hExpLen exp hE).1) hC
                    | _ =>
                        apply findSplit_of_exactLenOn lm cc pc _ st (checkArm64AluInsn lm cc _ st) _ _
                          (fun pref _ _ => hChk pref)
                        intro pref _ st' _ hC; rw [hAlu pref] at hC
                        exact arm64AluGprCheck_eq_some_len (Bool.eq_false_iff.mpr hZr)
                          (fun exp hE => (hExpLen exp hE).1) hC
                | _ =>
                    apply findSplit_of_exactLenOn lm cc pc _ st (checkArm64AluInsn lm cc _ st) _ _
                      (fun pref _ _ => hChk pref)
                    intro pref _ st' _ hC; rw [hAlu pref] at hC
                    exact arm64AluGprCheck_eq_some_len (Bool.eq_false_iff.mpr hZr)
                      (fun exp hE => (hExpLen exp hE).1) hC
            | nil =>
                apply findSplit_of_exactLenOn lm cc pc _ st (checkArm64AluInsn lm cc _ st) _ _
                  (fun pref _ _ => hChk pref)
                intro pref _ st' _ hC; rw [hAlu pref] at hC
                exact arm64AluGprCheck_eq_some_len (Bool.eq_false_iff.mpr hZr)
                  (fun exp hE => (hExpLen exp hE).1) hC
  · have hSet : op.setsFlags = true := by rcases hFlag with rfl | rfl <;> rfl
    have hSplitEq : findArm64InsnSplitFast lm cc pc (.addSubImm w op rd rn imm12 shift12) st ops =
        arm64SplitFlagGprExact lm cc (.addSubImm w op rd rn imm12 shift12) rd st
          (arm64SplitFlagReadLen (arm64RegWidthToW w) rn + 7 +
            arm64SplitFlagWriteLen (arm64RegWidthToW w) rd) ops := by
      rcases hFlag with rfl | rfl <;> rfl
    rw [hSplitEq]
    apply findSplit_of_flagGprExact
    · intro pref
      have hSpNone : checkSpAdjustInsn op imm12 shift12 st pref = none := by
        rcases hFlag with rfl | rfl <;> simp only [checkSpAdjustInsn, ite_self]
      rcases hFlag with rfl | rfl <;>
        (cases w <;> cases rd <;> cases rn <;>
          (refine checkArm64Insn_eq_of_flags_only lm cc pc _ st pref ?_ ?_ ?_ <;>
            first | rfl | exact hSpNone))
    · intro hRd pref; subst hRd
      change (if !op.setsFlags then none else
        match emitReadReg {} st.locMap rn (arm64RegWidthToW w) with
        | none => none
        | some (e1, lhs) =>
            let imm64 : BitVec 64 := if shift12 then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64
            let p2 := e1.push (.const (arm64RegWidthToW w) (imm64.truncate (arm64RegWidthToW w).bits)) []
            match emitAddSubFlags p2.1 (arm64RegWidthToW w) (op == .SUBS) .sp lhs p2.2 with
            | none => none
            | some (e3, updates) => finishFlagRule cc st pref [] st.locMap e3 updates) = none
      simp only [hSet, Bool.not_true, Bool.false_eq_true, ite_false]
      cases h1 : emitReadReg {} st.locMap rn (arm64RegWidthToW w) with
      | none => rfl
      | some p1 =>
          rcases p1 with ⟨e1, lhs⟩; dsimp only
          unfold emitAddSubFlags emitWriteGpr; rfl
    · intro _ pref st' hC
      change (if !op.setsFlags then none else
        match emitReadReg {} st.locMap rn (arm64RegWidthToW w) with
        | none => none
        | some (e1, lhs) =>
            let imm64 : BitVec 64 := if shift12 then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64
            let p2 := e1.push (.const (arm64RegWidthToW w) (imm64.truncate (arm64RegWidthToW w).bits)) []
            match emitAddSubFlags p2.1 (arm64RegWidthToW w) (op == .SUBS) rd lhs p2.2 with
            | none => none
            | some (e3, updates) => finishFlagRule cc st pref [] st.locMap e3 updates) = some st' at hC
      simp only [hSet, Bool.not_true, Bool.false_eq_true, ite_false] at hC
      cases h1 : emitReadReg {} st.locMap rn (arm64RegWidthToW w) with
      | none => rw [h1] at hC; cases hC
      | some p1 =>
          rcases p1 with ⟨e1, lhs⟩; rw [h1] at hC; dsimp only at hC
          split at hC
          · cases hC
          · rename_i e3 u h2
            have hf := finishFlagRule_len hC; have hl1 := emitReadReg_len h1
            have hl2 := emitAddSubFlags_len h2
            simp [flagEmit_push_len] at hf hl1 hl2; omega

private theorem findSplitFast_eq_simdImmShift (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (q op : Bool) (immh : BitVec 4) (immb : BitVec 3) (opc : BitVec 5)
    (rn rd : VReg) (st : Arm64StepState) (ops : List Op) :
    findArm64InsnSplitFast lm cc pc (.simdImmShift q op immh immb opc rn rd) st ops =
      findArm64InsnSplit lm cc pc (.simdImmShift q op immh immb opc rn rd) st ops := by
  have hChk : ∀ pref, checkArm64Insn lm cc pc (.simdImmShift q op immh immb opc rn rd) st pref =
      checkArm64AluSimdImmShift lm cc q op immh immb opc rn rd st pref := fun pref =>
    checkArm64Insn_eq_of_alu_only lm cc pc (.simdImmShift q op immh immb opc rn rd) st pref rfl rfl rfl
  change arm64SplitSimdImmShift lm cc q op immh immb opc rn rd st ops = _
  unfold arm64SplitSimdImmShift
  cases hC : (if immh == 0#4 then arm64SimdModImmConst? lm q op immb opc rn else none) with
  | none =>
      symm; apply findSplit_of_island; intro pref
      rw [hChk pref]; unfold checkArm64AluSimdImmShift; simp only [hC]
      exact checkArm64AluIslandFallback_eq_fast lm cc _ st pref
  | some val =>
      symm
      rw [findSplit_of_exactLenOn lm cc pc _ st (checkArm64AluSimdImmShift lm cc q op immh immb opc rn rd st) 1 ops
        (fun pref _ _ => hChk pref)]
      · cases ops with
        | nil => rfl
        | cons o0 rest =>
            simp only [arm64SplitAtExact, arm64SplitAtNat, checkArm64AluSimdImmShift, hC, arm64OpsEq, Bool.and_true]
            by_cases h1 : arm64OpEq o0 (.pure (.const128 val) []) = true <;>
              by_cases h2 : (!@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap (Arm64Loc.ofVReg rd) &&
                @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [Arm64Loc.ofVReg rd]) = true <;>
              simp [h1, h2]
      · intro pref _ st' _ hA
        unfold checkArm64AluSimdImmShift at hA; simp only [hC] at hA
        split at hA
        · split at hA
          · rename_i hEq; rw [arm64OpsEq_iff] at hEq; simp [hEq]
          · cases hA
        · cases hA

private theorem findSplitFast_eq_simdInsDup (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4)
    (rn rd : VReg) (st : Arm64StepState) (ops : List Op) :
    findArm64InsnSplitFast lm cc pc (.simdInsDup q op imm5 imm4 rn rd) st ops =
      findArm64InsnSplit lm cc pc (.simdInsDup q op imm5 imm4 rn rd) st ops := by
  have hChk : ∀ pref, checkArm64Insn lm cc pc (.simdInsDup q op imm5 imm4 rn rd) st pref =
      checkArm64AluSimdInsDup lm cc q op imm5 imm4 rn rd st pref := fun pref =>
    checkArm64Insn_eq_of_alu_only lm cc pc (.simdInsDup q op imm5 imm4 rn rd) st pref rfl rfl rfl
  change arm64SplitSimdInsDup lm cc q op imm5 imm4 rn rd st ops = _
  unfold arm64SplitSimdInsDup
  cases hK : simdInsDupKind? q op imm5 imm4 with
  | none =>
      symm; apply findSplit_of_none; intro pref
      rw [hChk pref]; unfold checkArm64AluSimdInsDup checkArm64SimdInsDupPure
      simp only [hK]
      unfold checkArm64AluIslandFallback
      cases pref with
      | nil => rfl
      | cons o0 r0 =>
          cases r0 with
          | nil =>
              have hRaw : arm64RawClassify (.simdInsDup q op imm5 imm4 rn rd) = none := by
                unfold arm64RawClassify arm64RawClassifyLegacy arm64RawSimdClassify; simp [hK]
              dsimp only; rw [hRaw]
          | cons _ _ => rfl
  | some k =>
      cases k with
      | umov | smov =>
          cases hRd : (rd == 31#5) with
          | true =>
              simp only [ite_true]; symm; apply findSplit_of_zero
              rw [hChk []]; unfold checkArm64AluSimdInsDup checkArm64SimdInsDupPure
              simp [hK, hRd]
          | false =>
              simp only [Bool.false_eq_true, ite_false]; symm; apply findSplit_of_island; intro pref
              rw [hChk pref]; unfold checkArm64AluSimdInsDup checkArm64SimdInsDupPure
              simp only [hK, hRd, Bool.false_eq_true, ite_false]
              exact checkArm64AluIslandFallback_eq_fast lm cc _ st pref
      | dupElem =>
          symm; apply findSplit_of_island; intro pref
          rw [hChk pref]; unfold checkArm64AluSimdInsDup checkArm64SimdInsDupPure
          simp only [hK]
          exact checkArm64AluIslandFallback_eq_fast lm cc _ st pref
      | dupGpr =>
          cases hRn : (rn == 31#5) with
          | true =>
              simp only [ite_true]; symm
              have hLt : ¬ rn.toNat < 31 := by
                have hEq : rn = 31#5 := by simpa using hRn
                subst hEq; decide
              have hAluPure : ∀ pref, checkArm64AluSimdInsDup lm cc q op imm5 imm4 rn rd st pref =
                  checkArm64SimdInsDupPure cc q op imm5 imm4 rn rd st pref := by
                intro pref; unfold checkArm64AluSimdInsDup
                cases checkArm64SimdInsDupPure cc q op imm5 imm4 rn rd st pref with
                | some _ => rfl
                | none =>
                    unfold checkArm64AluIslandFallback
                    cases pref with
                    | nil => rfl
                    | cons o0 r0 =>
                        cases r0 with
                        | nil =>
                            have hRaw : arm64RawClassify (.simdInsDup q op imm5 imm4 rn rd) = none := by
                              unfold arm64RawClassify arm64RawClassifyLegacy arm64RawSimdClassify; simp [hK, hLt]
                            dsimp only; rw [hRaw]
                        | cons _ _ => rfl
              apply findSplit_of_exactLenOn lm cc pc _ st
                (checkArm64SimdInsDupPure cc q op imm5 imm4 rn rd st) 1 ops
                (fun pref _ _ => by rw [hChk pref, hAluPure pref])
              intro pref _ st' _ hP
              unfold checkArm64SimdInsDupPure at hP; simp only [hK, hRn, ite_true] at hP
              split at hP
              · split at hP
                · rename_i hEq; rw [arm64OpsEq_iff] at hEq; simp [hEq]
                · cases hP
              · cases hP
          | false =>
              simp only [Bool.false_eq_true, ite_false]; symm; apply findSplit_of_island; intro pref
              rw [hChk pref]; unfold checkArm64AluSimdInsDup checkArm64SimdInsDupPure
              simp only [hK, hRn, Bool.false_eq_true, ite_false]
              exact checkArm64AluIslandFallback_eq_fast lm cc _ st pref
      | insGpr =>
          cases hRn : (rn == 31#5) with
          | true =>
              simp only [ite_true]; symm
              have hLt : ¬ rn.toNat < 31 := by
                have hEq : rn = 31#5 := by simpa using hRn
                subst hEq; decide
              have hAluPure : ∀ pref, checkArm64AluSimdInsDup lm cc q op imm5 imm4 rn rd st pref =
                  checkArm64SimdInsDupPure cc q op imm5 imm4 rn rd st pref := by
                intro pref; unfold checkArm64AluSimdInsDup
                cases checkArm64SimdInsDupPure cc q op imm5 imm4 rn rd st pref with
                | some _ => rfl
                | none =>
                    unfold checkArm64AluIslandFallback
                    cases pref with
                    | nil => rfl
                    | cons o0 r0 =>
                        cases r0 with
                        | nil =>
                            have hRaw : arm64RawClassify (.simdInsDup q op imm5 imm4 rn rd) = none := by
                              unfold arm64RawClassify arm64RawClassifyLegacy arm64RawSimdClassify; simp [hK, hLt]
                            dsimp only; rw [hRaw]
                        | cons _ _ => rfl
              apply findSplit_of_exactLenOn lm cc pc _ st
                (checkArm64SimdInsDupPure cc q op imm5 imm4 rn rd st) 2 ops
                (fun pref _ _ => by rw [hChk pref, hAluPure pref])
              intro pref _ st' _ hP
              unfold checkArm64SimdInsDupPure at hP; simp only [hK, hRn, ite_true] at hP
              split at hP
              · cases hLk : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap (Arm64Loc.ofVReg rd) with
                | none => rw [hLk] at hP; cases hP
                | some vdVar =>
                    rw [hLk] at hP; dsimp only at hP; split at hP
                    · rename_i hEq; rw [arm64OpsEq_iff] at hEq; simp [hEq]
                    · cases hP
              · cases hP
          | false =>
              simp only [Bool.false_eq_true, ite_false]; symm; apply findSplit_of_island; intro pref
              rw [hChk pref]; unfold checkArm64AluSimdInsDup checkArm64SimdInsDupPure
              simp only [hK, hRn, Bool.false_eq_true, ite_false]
              exact checkArm64AluIslandFallback_eq_fast lm cc _ st pref
      | insElem =>
          symm
          rw [findSplit_of_exactLenOn lm cc pc _ st (checkArm64AluSimdInsDup lm cc q op imm5 imm4 rn rd st) 1 ops
            (fun pref _ _ => hChk pref)]
          · cases ops with
            | nil => rfl
            | cons o0 rest =>
                simp only [arm64SplitAtExact, arm64SplitAtNat, checkArm64AluSimdInsDup]
                cases checkArm64SimdInsDupPure cc q op imm5 imm4 rn rd st [o0] with
                | some _ => rfl
                | none =>
                    rw [checkArm64AluIslandFallback_eq_fast]
          · intro pref _ st' _ hA
            unfold checkArm64AluSimdInsDup at hA
            cases hP : checkArm64SimdInsDupPure cc q op imm5 imm4 rn rd st pref with
            | some _ =>
                unfold checkArm64SimdInsDupPure at hP; simp only [hK] at hP
                split at hP
                · split at hP
                  · cases hL1 : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap (Arm64Loc.ofVReg rd) <;>
                      cases hL2 : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap (Arm64Loc.ofVReg rn) <;>
                      rw [hL1, hL2] at hP <;> try cases hP
                    dsimp only at hP; split at hP
                    · rename_i hEq; rw [arm64OpsEq_iff] at hEq; simp [hEq]
                    · cases hP
                  · cases hP
                · cases hP
            | none =>
                rw [hP] at hA; unfold checkArm64AluIslandFallback at hA
                cases pref with
                | nil => cases hA
                | cons o0 r0 => cases r0 with | nil => rfl | cons _ _ => cases hA

private theorem findSplitFast_eq_dataProc3 (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (w : RegWidth) (op : DataProc3Op) (rd rn rm ra : Reg)
    (st : Arm64StepState) (ops : List Op) :
    findArm64InsnSplitFast lm cc pc (.dataProc3 w op rd rn rm ra) st ops =
      findArm64InsnSplit lm cc pc (.dataProc3 w op rd rn rm ra) st ops := by
  have hChk : ∀ pref, checkArm64Insn lm cc pc (.dataProc3 w op rd rn rm ra) st pref =
      checkArm64AluInsn lm cc (.dataProc3 w op rd rn rm ra) st pref := by
    intro pref; unfold checkArm64Insn
    cases checkArm64AluInsn lm cc (.dataProc3 w op rd rn rm ra) st pref <;> rfl
  symm
  cases op with
  | MADD | MSUB =>
      apply findSplit_of_aluGprExact lm cc pc _ rd st _ _ ops hChk (fun _ => rfl)
      intro exp hE
      cases h1 : aluReadReg (arm64RegWidthToW w) false rn st.locMap [] with
      | none => rw [h1] at hE; cases hE
      | some p1 =>
          rcases p1 with ⟨b1, n1⟩; rw [h1] at hE; dsimp only at hE
          cases h2 : aluReadReg (arm64RegWidthToW w) false rm st.locMap b1 with
          | none => rw [h2] at hE; cases hE
          | some p2 =>
              rcases p2 with ⟨b2, m1⟩; rw [h2] at hE; dsimp only at hE
              cases h3 : aluReadReg (arm64RegWidthToW w) false ra st.locMap b2 with
              | none => rw [h3] at hE; cases hE
              | some p3 =>
                  rcases p3 with ⟨b3, a1⟩; rw [h3] at hE; cases hE
                  have hl1 := aluReadReg_len h1; have hl2 := aluReadReg_len h2; have hl3 := aluReadReg_len h3
                  simp [aluFinishGpr_len, aluEmit_len, hl1, hl2, hl3, Nat.add_assoc]
  | SMADDL | SMSUBL | UMADDL | UMSUBL =>
      cases w with
      | W32 => apply findSplit_of_none; intro pref; rw [hChk pref]; rfl
      | W64 =>
          apply findSplit_of_aluGprExact lm cc pc _ rd st _ _ ops hChk (fun _ => rfl)
          intro exp hE
          cases h1 : aluReadReg .w32 false rn st.locMap [] with
          | none => rw [h1] at hE; cases hE
          | some p1 =>
              rcases p1 with ⟨b1, n1⟩; rw [h1] at hE; dsimp only at hE
              cases h2 : aluReadReg .w32 false rm st.locMap b1 with
              | none => rw [h2] at hE; cases hE
              | some p2 =>
                  rcases p2 with ⟨b2, m1⟩; rw [h2] at hE; dsimp only at hE
                  cases h3 : aluReadReg .w64 false ra st.locMap (aluEmit (aluEmit b2 _ _).1 _ _).1 with
                  | none => rw [h3] at hE; cases hE
                  | some p3 =>
                      rcases p3 with ⟨b3, a1⟩; rw [h3] at hE; cases hE
                      have hl1 := aluReadReg_len h1; have hl2 := aluReadReg_len h2; have hl3 := aluReadReg_len h3
                      simp only [List.length_nil, Nat.zero_add, aluFinishGpr_len, aluEmit_len,
                        arm64SplitAluFinishLen] at hl1 hl2 hl3 ⊢
                      omega
  | SMULH | UMULH =>
      cases w with
      | W32 =>
          apply findSplit_of_none; intro pref; rw [hChk pref]
          cases pref with
          | nil => rfl
          | cons o0 r0 =>
              cases r0 with
              | nil => cases o0 <;> rfl
              | cons _ _ => cases o0 <;> rfl
      | W64 =>
          have hMulh (op' : DataProc3Op) (hOp' : op' = .SMULH ∨ op' = .UMULH) :
              findArm64InsnSplit lm cc pc (.dataProc3 .W64 op' rd rn rm ra) st ops =
                findArm64InsnSplitFast lm cc pc (.dataProc3 .W64 op' rd rn rm ra) st ops := by
            have hChkM : ∀ pref, checkArm64Insn lm cc pc (.dataProc3 .W64 op' rd rn rm ra) st pref =
                checkArm64AluDataProc3 lm cc .W64 op' rd rn rm ra st pref := fun pref =>
              checkArm64Insn_eq_of_alu_only lm cc pc (.dataProc3 .W64 op' rd rn rm ra) st pref rfl rfl rfl
            have hSplitEq : findArm64InsnSplitFast lm cc pc (.dataProc3 .W64 op' rd rn rm ra) st ops =
                (if arm64IsZr rd then some (st, [], ops)
                 else match rd with
                 | .sp => none
                 | _ =>
                     match ops with
                     | op0@(.isaRaw _ _) :: rest =>
                         match arm64CheckIslandFast lm cc (.dataProc3 .W64 op' rd rn rm ra) st op0 with
                         | some st' => some (st', [op0], rest)
                         | none => none
                     | _ =>
                         arm64SplitAtExact (checkArm64AluInsn lm cc (.dataProc3 .W64 op' rd rn rm ra) st)
                           (arm64SplitAluReadLen .w64 rn + arm64SplitAluReadLen .w64 rm + 1) ops) := by
              rcases hOp' with rfl | rfl <;> rfl
            rw [hSplitEq]
            have hAluNonIsl : ∀ pref, (∀ r' a', pref ≠ [.isaRaw r' a']) →
                checkArm64AluDataProc3 lm cc .W64 op' rd rn rm ra st pref =
                  arm64AluGprCheck cc rd st pref
                    (match aluReadReg .w64 false rn st.locMap [] with
                     | none => none
                     | some (b, n) =>
                         match aluReadReg .w64 false rm st.locMap b with
                         | none => none
                         | some (b, m) =>
                             let (b, res) := aluEmit b (.bin (if op' == .SMULH then .mulhS else .mulhU) .w64) [n, m]
                             some (aluFinishGpr .W64 b res)) := by
              rcases hOp' with rfl | rfl <;> intro pref hNo <;>
                (cases pref with
                 | nil => rfl
                 | cons o r =>
                     cases r with
                     | nil => cases o with | isaRaw r' a' => exact absurd rfl (hNo r' a') | _ => rfl
                     | cons _ _ => cases o <;> rfl)
            have hAluIsl : ∀ r' a',
                checkArm64AluDataProc3 lm cc .W64 op' rd rn rm ra st [.isaRaw r' a'] =
                  checkArm64AluIslandFallback lm cc (.dataProc3 .W64 op' rd rn rm ra) st [.isaRaw r' a'] := by
              rcases hOp' with rfl | rfl <;> intros <;> rfl
            by_cases hZr : arm64IsZr rd = true
            · simp only [hZr, ite_true]
              apply findSplit_of_zero; rw [hChkM [], hAluNonIsl [] (by intro _ _ h; cases h)]
              simp [arm64AluGprCheck, hZr, arm64OpsEq]
            · simp only [hZr]
              cases rd with
              | sp =>
                  apply findSplit_of_none; intro pref; rw [hChkM pref]
                  cases pref with
                  | nil => rw [hAluNonIsl [] (by intro _ _ h; cases h)]; rfl
                  | cons o0 r0 =>
                      cases r0 with
                      | nil =>
                          cases o0 with
                          | isaRaw r' a' => rw [hAluIsl]; rcases hOp' with rfl | rfl <;> rfl
                          | _ => rw [hAluNonIsl _ (by intro _ _ h; cases h)]; rfl
                      | cons _ _ => rw [hAluNonIsl _ (by intro _ _ h; cases h)]; rfl
              | xzr => exact absurd rfl hZr
              | gpr idx =>
                  have hExpSpec : ∀ (bop : BinOp) exp,
                      (match aluReadReg .w64 false rn st.locMap [] with
                       | none => none
                       | some (b, n) =>
                           match aluReadReg .w64 false rm st.locMap b with
                           | none => none
                           | some (b, m) =>
                               let (b, res) := aluEmit b (.bin bop .w64) [n, m]
                               some (aluFinishGpr .W64 b res)) = some exp →
                      exp.length = arm64SplitAluReadLen .w64 rn + arm64SplitAluReadLen .w64 rm + 1 ∧
                        ∀ r' a' rest, exp ≠ .isaRaw r' a' :: rest := by
                    intro bop exp hE
                    cases h1 : aluReadReg .w64 false rn st.locMap [] with
                    | none => rw [h1] at hE; cases hE
                    | some p1 =>
                        rcases p1 with ⟨b1, n1⟩; rw [h1] at hE; dsimp only at hE
                        cases h2 : aluReadReg .w64 false rm st.locMap b1 with
                        | none => rw [h2] at hE; cases hE
                        | some p2 =>
                            rcases p2 with ⟨b2, m1⟩; rw [h2] at hE; cases hE
                            have hl1 := aluReadReg_len h1; have hl2 := aluReadReg_len h2
                            refine ⟨by simp [aluFinishGpr_len, aluEmit_len, arm64SplitAluFinishLen, hl1, hl2], ?_⟩
                            intro r' a' rest hEq
                            unfold aluFinishGpr aluEmit at hEq
                            have hPure : ∀ l, (∀ o ∈ l, ∃ p a, o = Op.pure p a) →
                                ∀ args op0 r0, l ++ [Op.pure (.bin bop .w64) args] = op0 :: r0 → ∃ p a, op0 = Op.pure p a := by
                              intro l hp args op0 r0 heq
                              cases l with
                              | nil => cases heq; exact ⟨_, _, rfl⟩
                              | cons x xs => cases heq; exact hp op0 (by simp)
                            have hReadPure : ∀ r l1 l2 ref, (∀ o ∈ l1, ∃ p a, o = Op.pure p a) →
                                aluReadReg .w64 false r st.locMap l1 = some (l2, ref) →
                                ∀ o ∈ l2, ∃ p a, o = Op.pure p a := by
                              intro r l1 l2 ref hp hr
                              unfold aluReadReg at hr; dsimp only at hr
                              split at hr
                              · cases hr; intro o ho; simp [] at ho
                                rcases ho with ho | rfl; exact hp o ho; exact ⟨_, _, rfl⟩
                              · cases hL : arm64GprLoc? r with
                                | none => rw [hL] at hr; simp only [Bool.false_eq_true, ite_false] at hr; cases hr
                                | some loc =>
                                    rw [hL] at hr; simp only [Bool.false_eq_true, ite_false] at hr
                                    cases hLk : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap loc with
                                    | none => rw [hLk] at hr; cases hr
                                    | some v => rw [hLk] at hr; cases hr; exact hp
                            have hp1 := hReadPure rn [] b1 n1 (by simp) h1
                            have hp2 := hReadPure rm b1 b2 m1 hp1 h2
                            rcases hPure b2 hp2 _ _ _ hEq with ⟨_, _, hc⟩; cases hc
                  cases ops with
                  | cons o0 r0 =>
                      cases o0 with
                      | isaRaw r' a' =>
                          rw [findSplit_of_exactLenOn lm cc pc _ st
                            (fun pref => match pref with | [o] => arm64CheckIslandFast lm cc _ st o | _ => none) 1 _]
                          · rfl
                          · intro pref tail hApp; rw [hChkM pref]
                            cases pref with
                            | nil =>
                                rw [hAluNonIsl [] (by intro _ _ h; cases h)]
                                unfold arm64AluGprCheck
                                simp only [Bool.eq_false_iff.mpr hZr, Bool.false_eq_true, ite_false]
                                cases hG : arm64GprLoc? (.gpr idx) <;> try rfl
                                dsimp only; split <;> try rfl
                                split
                                · rfl
                                · rename_i exp hE
                                  have ⟨hl, _⟩ := hExpSpec _ exp hE
                                  have hNe : arm64OpsEq [] exp = false := by
                                    cases exp with | nil => simp at hl | cons _ _ => rfl
                                  simp [hNe]
                            | cons a r =>
                                injection hApp with hA _; subst hA
                                cases r with
                                | nil =>
                                    rw [hAluIsl]
                                    exact checkArm64AluIslandFallback_eq_fast lm cc _ st [.isaRaw r' a']
                                | cons b r2 =>
                                    rw [hAluNonIsl _ (by intro _ _ h; cases h)]
                                    unfold arm64AluGprCheck
                                    simp only [Bool.eq_false_iff.mpr hZr, Bool.false_eq_true, ite_false]
                                    cases hG : arm64GprLoc? (.gpr idx) <;> try rfl
                                    dsimp only; split <;> try rfl
                                    split
                                    · rfl
                                    · rename_i exp hE
                                      have ⟨_, hNo⟩ := hExpSpec _ exp hE
                                      have hNe : arm64OpsEq (.isaRaw r' a' :: b :: r2) exp = false := by
                                        cases hEq : arm64OpsEq (.isaRaw r' a' :: b :: r2) exp with
                                        | false => rfl
                                        | true => rw [arm64OpsEq_iff] at hEq; exact absurd hEq.symm (hNo r' a' (b :: r2))
                                      simp [hNe]
                          · intro pref _ st' _ hC
                            cases pref with | nil => cases hC | cons a r => cases r with | nil => rfl | cons _ _ => cases hC
                      | _ =>
                          apply findSplit_of_exactLenOn lm cc pc _ st (checkArm64AluInsn lm cc _ st) _ _
                            (fun pref _ _ => hChkM pref)
                          intro pref tail st' hApp hC
                          have hNotIsl : ∀ r' a', pref ≠ [.isaRaw r' a'] := by
                            intro r' a' hEq; subst hEq; cases hApp
                          change checkArm64AluDataProc3 lm cc .W64 op' (.gpr idx) rn rm ra st pref = some st' at hC
                          rw [hAluNonIsl pref hNotIsl] at hC
                          exact arm64AluGprCheck_eq_some_len (Bool.eq_false_iff.mpr hZr)
                            (fun exp hE => (hExpSpec _ exp hE).1) hC
                  | nil =>
                      simp only [Bool.false_eq_true, ite_false]
                      apply findSplit_of_exactLenOn lm cc pc _ st (checkArm64AluInsn lm cc _ st) _ []
                        (fun pref _ _ => hChkM pref)
                      intro pref tail st' hApp hC
                      have : pref = [] := by cases pref with | nil => rfl | cons _ _ => cases hApp
                      subst this
                      change checkArm64AluDataProc3 lm cc .W64 op' (.gpr idx) rn rm ra st [] = some st' at hC
                      rw [hAluNonIsl [] (by intro _ _ h; cases h)] at hC
                      exact arm64AluGprCheck_eq_some_len (Bool.eq_false_iff.mpr hZr)
                        (fun exp hE => (hExpSpec _ exp hE).1) hC
          first | exact hMulh .SMULH (Or.inl rfl) | exact hMulh .UMULH (Or.inr rfl)

private theorem findSplitFast_eq_fpCondSelect (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (ftype : BitVec 2) (rm : VReg) (cond : BitVec 4) (rn rd : VReg)
    (st : Arm64StepState) (ops : List Op) :
    findArm64InsnSplitFast lm cc pc (.fpCondSelect ftype rm cond rn rd) st ops =
      findArm64InsnSplit lm cc pc (.fpCondSelect ftype rm cond rn rd) st ops := by
  have hChk : ∀ pref, checkArm64Insn lm cc pc (.fpCondSelect ftype rm cond rn rd) st pref =
      checkArm64FlagsInsn lm cc (.fpCondSelect ftype rm cond rn rd) st pref := by
    intro pref; unfold checkArm64Insn
    have hA : checkArm64AluInsn lm cc (.fpCondSelect ftype rm cond rn rd) st pref = none := by
      cases pref with | nil => rfl | cons _ r => cases r <;> rfl
    rw [hA]; dsimp only
    cases checkArm64FlagsInsn lm cc (.fpCondSelect ftype rm cond rn rd) st pref <;> rfl
  symm
  cases lm with
  | traced => apply findSplit_of_none; intro pref; rw [hChk pref]; rfl
  | erased =>
      change _ = (if ftype == 0b00#2 || ftype == 0b01#2 then
        arm64SplitAtExact (checkArm64FlagsInsn .erased cc (.fpCondSelect ftype rm cond rn rd) st)
          (arm64SplitCondOpsLen (CondCode.ofBits cond) + 3) ops else none)
      cases hFt : (ftype == 0b00#2 || ftype == 0b01#2) with
      | false =>
          simp only [Bool.false_eq_true, ite_false]
          apply findSplit_of_none; intro pref; rw [hChk pref]
          have hB : fcselBitcastIds? ftype = none := by
            unfold fcselBitcastIds?
            simp only [Bool.or_eq_false_iff] at hFt
            simp [hFt.1, hFt.2]
          change (match fcselBitcastIds? ftype with
            | none => none
            | some (toScalarId, fromScalarId) =>
                match arm64CondOps (CondCode.ofBits cond) st.locMap with
                | none => none
                | some (cOps, condVar) =>
                    let m1 := LocMap.shift st.locMap cOps.length
                    match @LocMap.lookup Arm64Loc arm64LocDecEq m1 (Arm64Loc.ofVReg rn),
                          @LocMap.lookup Arm64Loc arm64LocDecEq m1 (Arm64Loc.ofVReg rm) with
                    | some rnVar, some rmVar =>
                        let dst := Arm64Loc.ofVReg rd
                        let expOps : List Op :=
                          cOps ++
                            [ Op.pure (.select .v128) [condVar, rnVar, rmVar]
                            , Op.isaRaw toScalarId [0]
                            , Op.isaRaw fromScalarId [0]
                            ]
                        if arm64OpsEq pref expOps &&
                            !@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap dst &&
                            @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [dst] then
                          some { st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift m1 3) dst 0 }
                        else if ftype == 0b01#2 then
                          let p1 := emitFpCondSelect64 {} rd (.base condVar) (.base rnVar) (.base rmVar)
                          finishFlagRule cc st pref cOps m1 p1.1 p1.2
                        else none
                    | _, _ => none) = none
          rw [hB]
      | true =>
          simp only [ite_true]
          apply findSplit_of_exactLenOn .erased cc pc _ st (checkArm64FlagsInsn .erased cc _ st) _ ops
            (fun pref _ _ => hChk pref)
          intro pref _ st' _ hC
          change (match fcselBitcastIds? ftype with
            | none => none
            | some (toScalarId, fromScalarId) =>
                match arm64CondOps (CondCode.ofBits cond) st.locMap with
                | none => none
                | some (cOps, condVar) =>
                    let m1 := LocMap.shift st.locMap cOps.length
                    match @LocMap.lookup Arm64Loc arm64LocDecEq m1 (Arm64Loc.ofVReg rn),
                          @LocMap.lookup Arm64Loc arm64LocDecEq m1 (Arm64Loc.ofVReg rm) with
                    | some rnVar, some rmVar =>
                        let dst := Arm64Loc.ofVReg rd
                        let expOps : List Op :=
                          cOps ++
                            [ Op.pure (.select .v128) [condVar, rnVar, rmVar]
                            , Op.isaRaw toScalarId [0]
                            , Op.isaRaw fromScalarId [0]
                            ]
                        if arm64OpsEq pref expOps &&
                            !@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap dst &&
                            @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [dst] then
                          some { st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift m1 3) dst 0 }
                        else if ftype == 0b01#2 then
                          let p1 := emitFpCondSelect64 {} rd (.base condVar) (.base rnVar) (.base rmVar)
                          finishFlagRule cc st pref cOps m1 p1.1 p1.2
                        else none
                    | _, _ => none) = some st' at hC
          cases hB : fcselBitcastIds? ftype with
          | none => rw [hB] at hC; cases hC
          | some pB =>
              rcases pB with ⟨toId, fromId⟩; rw [hB] at hC; dsimp only at hC
              cases hCond : arm64CondOps (CondCode.ofBits cond) st.locMap with
              | none => rw [hCond] at hC; cases hC
              | some pC =>
                  rcases pC with ⟨cOps, cVar⟩; rw [hCond] at hC; dsimp only at hC
                  have hcL := arm64CondOps_len hCond
                  cases h1 : @LocMap.lookup Arm64Loc arm64LocDecEq (st.locMap.shift cOps.length) (Arm64Loc.ofVReg rn) <;>
                    cases h2 : @LocMap.lookup Arm64Loc arm64LocDecEq (st.locMap.shift cOps.length) (Arm64Loc.ofVReg rm) <;>
                    rw [h1, h2] at hC <;> try cases hC
                  dsimp only at hC; split at hC
                  · rename_i hAll; simp only [Bool.and_eq_true, arm64OpsEq_iff] at hAll
                    rw [hAll.1.1]; simp [hcL]
                  · split at hC
                    · have hf := finishFlagRule_len hC
                      simp [emitFpCondSelect64, flagEmit_push_len, hcL] at hf; exact hf
                    · cases hC

private theorem findSplitFast_eq_simdLdStMulti (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (isLoad q : Bool) (size : BitVec 2) (selem : Nat)
    (rn : Reg) (postIdx : Bool) (rm vt : VReg) (st : Arm64StepState) (ops : List Op) :
    findArm64InsnSplitFast lm cc pc (.simdLdStMulti isLoad q size selem rn postIdx rm vt) st ops =
      findArm64InsnSplit lm cc pc (.simdLdStMulti isLoad q size selem rn postIdx rm vt) st ops := by
  have hChk : ∀ pref, checkArm64Insn lm cc pc (.simdLdStMulti isLoad q size selem rn postIdx rm vt) st pref =
      match checkSimdLd4Insn cc isLoad q size selem rn postIdx vt st pref with
      | some st' => some st'
      | none => checkSimdLdStMultiGenInsn cc isLoad q size selem rn postIdx rm vt st pref := by
    intro pref; unfold checkArm64Insn
    have hA : checkArm64AluInsn lm cc (.simdLdStMulti isLoad q size selem rn postIdx rm vt) st pref = none := by
      cases pref with | nil => rfl | cons _ r => cases r <;> rfl
    rw [hA]; rfl
  symm; change _ = arm64SplitSimdLdStMulti cc isLoad q size selem rn postIdx rm vt st ops
  unfold arm64SplitSimdLdStMulti
  cases hG : (!(size == 3#2 && !q) && (selem == 2 || selem == 3 || selem == 4)) with
  | false =>
      simp only [Bool.false_eq_true, ite_false]
      apply findSplit_of_none; intro pref; rw [hChk pref]
      have hLd4 : checkSimdLd4Insn cc isLoad q size selem rn postIdx vt st pref = none := by
        unfold checkSimdLd4Insn; split
        · rename_i hT; simp only [Bool.and_eq_true, beq_iff_eq] at hT
          rcases hT with ⟨⟨⟨⟨_, rfl⟩, rfl⟩, rfl⟩, _⟩; simp at hG
        · rfl
      rw [hLd4]; unfold checkSimdLdStMultiGenInsn
      cases rn with
      | sp | xzr => rfl
      | gpr idx =>
          dsimp only; split
          · simp only [hG, Bool.false_eq_true, ite_false]
          · rfl
  | true =>
      simp only [ite_true]
      have hSelem : selem = 2 ∨ selem = 3 ∨ selem = 4 := by
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hG
        rcases hG.2 with (rfl | rfl) | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      apply findSplit_of_exactLenOn lm cc pc _ st _ _ ops (fun pref _ _ => hChk pref)
      intro pref _ st' _ hC
      cases h4 : checkSimdLd4Insn cc isLoad q size selem rn postIdx vt st pref with
      | some _ =>
          unfold checkSimdLd4Insn at h4; split at h4
          · rename_i hT; simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hT
            rcases hT with ⟨⟨⟨⟨_, rfl⟩, rfl⟩, rfl⟩, rfl⟩
            cases hGr : arm64GprLoc? rn with
            | none => rw [hGr] at h4; cases h4
            | some rnLoc =>
                rw [hGr] at h4; dsimp only at h4
                cases hLk : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap rnLoc with
                | none => rw [hLk] at h4; cases h4
                | some ea =>
                    rw [hLk] at h4; dsimp only at h4; split at h4
                    · rename_i hEq; rw [arm64OpsEq_iff] at hEq; simp [hEq, arm64SplitSimdStructPostLen]
                    · cases h4
          · cases h4
      | none =>
          rw [h4] at hC; unfold checkSimdLdStMultiGenInsn at hC
          cases rn with
          | sp | xzr => cases hC
          | gpr idx =>
              dsimp only at hC; split at hC
              · cases hLk : st.locMap.lookup _ with
                | none => rw [hLk] at hC; cases hC
                | some ea =>
                    rw [hLk] at hC; dsimp only at hC; cases isLoad with
                    | true =>
                        simp only [ite_true] at hC
                        cases hSt : stripSimdStructOpsPrefix pref _ with
                        | none => rw [hSt] at hC; cases hC
                        | some rest =>
                            rw [hSt] at hC; dsimp only at hC
                            cases hW : simdStructWriteVRegs cc st vt _ _ with
                            | none => rw [hW] at hC; cases hC
                            | some lm1 =>
                                rw [hW] at hC
                                have hs := stripSimdStructOpsPrefix_len hSt
                                have hp := checkSimdStructPostIdx_len hC
                                simp [simdStructLoadNChunksOps_len q ea selem (Or.inr hSelem),
                                  simdDeinterleaveOps_len q size selem _ hSelem, hp] at hs; omega
                    | false =>
                        simp only [Bool.false_eq_true, ite_false] at hC
                        cases hV : simdStructLookupVRegs st.locMap vt selem with
                        | none => rw [hV] at hC; cases hC
                        | some vv =>
                            rw [hV] at hC; dsimp only at hC
                            cases hSt : stripSimdStructOpsPrefix pref _ with
                            | none => rw [hSt] at hC; cases hC
                            | some rest =>
                                rw [hSt] at hC
                                have hs := stripSimdStructOpsPrefix_len hSt
                                have hp := checkSimdStructPostIdx_len hC
                                have ⟨hi1, hi2⟩ := simdInterleaveOps_len q size selem vv hSelem
                                have hst := simdStructStoreNChunksOps_len q ea selem _ (by rw [hi2]; exact Or.inr hSelem)
                                rw [hi2] at hst
                                simp [hi1, hst, hp] at hs; omega
              · cases hC

/-- Exact drop-in equivalence between `findArm64InsnSplitFast` and `findArm64InsnSplit`. -/
theorem findArm64InsnSplitFast_eq (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st : Arm64StepState) (ops : List Op) :
    findArm64InsnSplitFast lm cc pc insn st ops = findArm64InsnSplit lm cc pc insn st ops := by
  cases insn with
  | nop =>
      symm; apply findSplit_of_zero; rfl
  | hint imm =>
      by_cases hNop : isPureNopHint imm = true
      · have hFast : findArm64InsnSplitFast lm cc pc (.hint imm) st ops = some (st, [], ops) := by
          change (if isPureNopHint imm then some (st, [], ops) else none) = _
          rw [hNop]; rfl
        rw [hFast]; symm; apply findSplit_of_zero
        unfold checkArm64Insn
        have hA : checkArm64AluInsn lm cc (.hint imm) st [] = some st := by
          change (if isPureNopHint imm && arm64OpsEq [] [] then some st else none) = some st
          rw [hNop]; rfl
        rw [hA]
      · have hNopF : isPureNopHint imm = false := Bool.eq_false_iff.mpr hNop
        have hFast : findArm64InsnSplitFast lm cc pc (.hint imm) st ops = none := by
          change (if isPureNopHint imm then some (st, [], ops) else none) = none
          rw [hNopF]; rfl
        rw [hFast]; symm; apply findSplit_of_none; intro pref
        have hA : checkArm64AluInsn lm cc (.hint imm) st pref = none := by
          change (if isPureNopHint imm && arm64OpsEq pref [] then some st else none) = none
          rw [hNopF]; rfl
        unfold checkArm64Insn; rw [hA]; rfl
  | prfm _ _ | prfmLit _ _ =>
      cases lm with
      | erased => symm; apply findSplit_of_zero; rfl
      | traced =>
          symm; apply findSplit_of_none; intro pref
          unfold checkArm64Insn; rfl
  | barrier crm op2 =>
      by_cases hbar : ((op2 == 4#3 && (crm == 0xb#4 || crm == 0x3#4 || crm == 0xf#4)) || op2 == 6#3) = true
      · have hFast : findArm64InsnSplitFast lm cc pc (.barrier crm op2) st ops = none := by
          change (if (op2 == 4#3 && (crm == 0xb#4 || crm == 0x3#4 || crm == 0xf#4)) || op2 == 6#3 then none else some (st, [], ops)) = none
          rw [hbar]; rfl
        rw [hFast]; symm; apply findSplit_of_none; intro pref
        have hA : checkArm64AluInsn lm cc (.barrier crm op2) st pref = none := by
          change (if (op2 == 4#3 && (crm == 0xb#4 || crm == 0x3#4 || crm == 0xf#4)) || op2 == 6#3 then none else if arm64OpsEq pref [] then some st else none) = none
          rw [hbar]; rfl
        unfold checkArm64Insn; rw [hA]; rfl
      · have hbarF : ((op2 == 4#3 && (crm == 0xb#4 || crm == 0x3#4 || crm == 0xf#4)) || op2 == 6#3) = false :=
          Bool.eq_false_iff.mpr hbar
        have hFast : findArm64InsnSplitFast lm cc pc (.barrier crm op2) st ops = some (st, [], ops) := by
          change (if (op2 == 4#3 && (crm == 0xb#4 || crm == 0x3#4 || crm == 0xf#4)) || op2 == 6#3 then none else some (st, [], ops)) = _
          rw [hbarF]; rfl
        rw [hFast]; symm; apply findSplit_of_zero
        unfold checkArm64Insn
        have hA : checkArm64AluInsn lm cc (.barrier crm op2) st [] = some st := by
          change (if (op2 == 4#3 && (crm == 0xb#4 || crm == 0x3#4 || crm == 0xf#4)) || op2 == 6#3 then none else if arm64OpsEq [] [] then some st else none) = some st
          rw [hbarF]; rfl
        rw [hA]
  | sysReg isRead sysreg rt =>
      cases isRead with
      | false =>
          symm; apply findSplit_of_none; intro pref
          cases pref with | nil => rfl | cons _ r => cases r <;> rfl
      | true =>
          by_cases hTp : sysreg = 0x5e82#15
          · subst hTp; symm
            change _ = (if true && (0x5e82#15 == 0x5e82#15) then arm64SplitAluGprExact lm cc (.sysReg true 0x5e82#15 rt) rt st 1 ops else none)
            simp only [beq_self_eq_true, Bool.and_self, ite_true]
            apply findSplit_of_aluGprExact lm cc pc _ rt st (some [.pure .tlsBase []]) 1 ops
            · intro pref; unfold checkArm64Insn
              cases checkArm64AluInsn lm cc (.sysReg true 0x5e82#15 rt) st pref <;> rfl
            · intro pref; rfl
            · intro exp hE; cases hE; rfl
          · have hBeq : (sysreg == 0x5e82#15) = false := beq_false_of_ne hTp
            have hFast : findArm64InsnSplitFast lm cc pc (.sysReg true sysreg rt) st ops = none := by
              change (if true && (sysreg == 0x5e82#15) then _ else none) = none
              rw [hBeq]; rfl
            rw [hFast]; symm; apply findSplit_of_none; intro pref
            have hA : checkArm64AluInsn lm cc (.sysReg true sysreg rt) st pref = none := by
              unfold checkArm64AluInsn
              cases pref with
              | nil => simp [hTp]
              | cons _ r => cases r <;> simp [hTp, arm64RawClassify, arm64RawClassifyLegacy, arm64RawSimdClassify]
            unfold checkArm64Insn; rw [hA]; rfl
  | adr page rd offset => exact findSplitFast_eq_adr lm cc pc page rd offset st ops
  | addSubImm w op rd rn imm12 shift12 =>
      exact findSplitFast_eq_addSubImm lm cc pc w op rd rn imm12 shift12 st ops
  | addSubShift w op rd rn rm sh amt =>
      symm; cases op with
      | ADD | SUB =>
          apply findSplit_of_aluGprExact lm cc pc _ rd st _ _ ops
          · intro pref; unfold checkArm64Insn
            cases checkArm64AluInsn lm cc (.addSubShift w _ rd rn rm sh amt) st pref <;> rfl
          · intro _; rfl
          · intro exp hE
            cases h1 : aluReadReg (arm64RegWidthToW w) false rn st.locMap [] with
            | none => rw [h1] at hE; cases hE
            | some p1 =>
                rcases p1 with ⟨b1, l1⟩; rw [h1] at hE; dsimp only at hE
                cases h2 : aluReadReg (arm64RegWidthToW w) false rm st.locMap b1 with
                | none => rw [h2] at hE; cases hE
                | some p2 =>
                    rcases p2 with ⟨b2, r1⟩; rw [h2] at hE; cases hE
                    have hl1 := aluReadReg_len h1; have hl2 := aluReadReg_len h2
                    simp [aluFinishGpr_len, aluEmit_len, aluApplyShift_len, hl1, hl2]
      | ADDS | SUBS =>
          have hFlagShift (op' : AddSubOp) (hO : op' = .ADDS ∨ op' = .SUBS) :
              findArm64InsnSplit lm cc pc (.addSubShift w op' rd rn rm sh amt) st ops =
                arm64SplitFlagGprExact lm cc (.addSubShift w op' rd rn rm sh amt) rd st
                  (arm64SplitFlagReadLen (arm64RegWidthToW w) rn +
                    arm64SplitFlagReadLen (arm64RegWidthToW w) rm +
                    arm64SplitShiftLen amt + 6 +
                    arm64SplitFlagWriteLen (arm64RegWidthToW w) rd) ops := by
            have hSet : op'.setsFlags = true := by rcases hO with rfl | rfl <;> rfl
            apply findSplit_of_flagGprExact
            · intro pref
              rcases hO with rfl | rfl <;>
                (refine checkArm64Insn_eq_of_flags_only lm cc pc _ st pref ?_ ?_ ?_ <;> rfl)
            · intro hRd pref; subst hRd
              change (if !op'.setsFlags then none else
                match emitReadReg {} st.locMap rn (arm64RegWidthToW w) with
                | none => none
                | some (e1, lhs) =>
                    match emitReadReg e1 st.locMap rm (arm64RegWidthToW w) with
                    | none => none
                    | some (e2, rhsRaw) =>
                        let p3 := emitShift e2 (arm64RegWidthToW w) rhsRaw sh amt
                        match emitAddSubFlags p3.1 (arm64RegWidthToW w) (op' == .SUBS) .sp lhs p3.2 with
                        | none => none
                        | some (e4, updates) => finishFlagRule cc st pref [] st.locMap e4 updates) = none
              simp only [hSet, Bool.not_true, Bool.false_eq_true, ite_false]
              cases emitReadReg {} st.locMap rn (arm64RegWidthToW w) with
              | none => rfl
              | some p1 =>
                  rcases p1 with ⟨e1, l1⟩; dsimp only
                  cases emitReadReg e1 st.locMap rm (arm64RegWidthToW w) with
                  | none => rfl
                  | some p2 =>
                      rcases p2 with ⟨e2, r1⟩; dsimp only
                      unfold emitAddSubFlags emitWriteGpr; rfl
            · intro _ pref st' hC
              change (if !op'.setsFlags then none else
                match emitReadReg {} st.locMap rn (arm64RegWidthToW w) with
                | none => none
                | some (e1, lhs) =>
                    match emitReadReg e1 st.locMap rm (arm64RegWidthToW w) with
                    | none => none
                    | some (e2, rhsRaw) =>
                        let p3 := emitShift e2 (arm64RegWidthToW w) rhsRaw sh amt
                        match emitAddSubFlags p3.1 (arm64RegWidthToW w) (op' == .SUBS) rd lhs p3.2 with
                        | none => none
                        | some (e4, updates) => finishFlagRule cc st pref [] st.locMap e4 updates) = some st' at hC
              simp only [hSet, Bool.not_true, Bool.false_eq_true, ite_false] at hC
              cases h1 : emitReadReg {} st.locMap rn (arm64RegWidthToW w) with
              | none => rw [h1] at hC; cases hC
              | some p1 =>
                  rcases p1 with ⟨e1, l1⟩; rw [h1] at hC; dsimp only at hC
                  cases h2 : emitReadReg e1 st.locMap rm (arm64RegWidthToW w) with
                  | none => rw [h2] at hC; cases hC
                  | some p2 =>
                      rcases p2 with ⟨e2, r1⟩; rw [h2] at hC; dsimp only at hC
                      split at hC
                      · cases hC
                      · rename_i e4 u h3
                        have hf := finishFlagRule_len hC; have hl1 := emitReadReg_len h1
                        have hl2 := emitReadReg_len h2; have hl3 := emitAddSubFlags_len h3
                        simp [emitShift_len] at hf hl1 hl2 hl3; omega
          first | exact hFlagShift .ADDS (Or.inl rfl) | exact hFlagShift .SUBS (Or.inr rfl)
  | addSubExt w op rd rn rm ext amt =>
      symm
      change _ = (let iw := arm64RegWidthToW w
        if !(decide (amt < iw.bits)) then none
        else match op with
        | .ADD | .SUB =>
            arm64SplitAluGprExact lm cc (.addSubExt w op rd rn rm ext amt) rd st
              (arm64SplitAluReadLen iw rn + arm64SplitAluExtendLen iw rm ext +
                arm64SplitShiftLen amt + 1 + arm64SplitAluFinishLen w) ops
        | .ADDS | .SUBS =>
            arm64SplitFlagGprExact lm cc (.addSubExt w op rd rn rm ext amt) rd st
              (arm64SplitFlagReadLen iw rn + arm64SplitFlagExtendLen iw rm ext +
                arm64SplitShiftLen amt + 6 + arm64SplitFlagWriteLen iw rd) ops)
      dsimp only
      cases hAmt : decide (amt < (arm64RegWidthToW w).bits) with
      | false =>
          simp only [Bool.not_false, ite_true]
          apply findSplit_of_none; intro pref
          unfold checkArm64Insn
          have hA : checkArm64AluInsn lm cc (.addSubExt w op rd rn rm ext amt) st pref = none := by
            change checkArm64AluAddSubExt cc w op rd rn rm ext amt st pref = none
            unfold checkArm64AluAddSubExt; cases op <;> simp [hAmt]
          have hF : checkArm64FlagsInsn lm cc (.addSubExt w op rd rn rm ext amt) st pref = none := by
            change (if !op.setsFlags then none else if !(decide (amt < (arm64RegWidthToW w).bits)) then none else _) = none
            cases op <;> simp [AddSubOp.setsFlags, hAmt]
          rw [hA, hF]; rfl
      | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ite_false]
          cases op with
          | ADD | SUB =>
              have hExtAlu (op' : AddSubOp) (bop : BinOp)
                  (hBop : (match op' with | .ADD => some .add | .SUB => some .sub | _ => none) = some bop)
                  (hNoFlags : op'.setsFlags = false) :
                  findArm64InsnSplit lm cc pc (.addSubExt w op' rd rn rm ext amt) st ops =
                    arm64SplitAluGprExact lm cc (.addSubExt w op' rd rn rm ext amt) rd st
                      (arm64SplitAluReadLen (arm64RegWidthToW w) rn +
                        arm64SplitAluExtendLen (arm64RegWidthToW w) rm ext +
                        arm64SplitShiftLen amt + 1 + arm64SplitAluFinishLen w) ops := by
                apply findSplit_of_aluGprExact lm cc pc _ rd st
                  (match aluReadReg (arm64RegWidthToW w) true rn st.locMap [] with
                   | none => none
                   | some (b, lhs) =>
                       match aluExtendReg (arm64RegWidthToW w) rm ext st.locMap b with
                       | none => none
                       | some (b, extV) =>
                           let (b, rhs) := aluApplyShift (arm64RegWidthToW w) b extV .LSL amt
                           let (b, res) := aluEmit b (.bin bop (arm64RegWidthToW w)) [lhs, rhs]
                           some (aluFinishGpr w b res)) _ ops
                · intro pref
                  refine checkArm64Insn_eq_of_alu_only lm cc pc _ st pref ?_ rfl rfl
                  change (if !op'.setsFlags then none else _) = none
                  simp only [hNoFlags, Bool.not_false, ite_true]
                · intro pref
                  change checkArm64AluAddSubExt cc w op' rd rn rm ext amt st pref = _
                  unfold checkArm64AluAddSubExt
                  cases op' with
                  | ADD => cases hBop; simp only [hAmt, ite_true]; rfl
                  | SUB => cases hBop; simp only [hAmt, ite_true]; rfl
                  | ADDS | SUBS => cases hBop
                · intro exp hE
                  cases h1 : aluReadReg (arm64RegWidthToW w) true rn st.locMap [] with
                  | none => rw [h1] at hE; cases hE
                  | some p1 =>
                      rcases p1 with ⟨b1, l1⟩; rw [h1] at hE; dsimp only at hE
                      cases h2 : aluExtendReg (arm64RegWidthToW w) rm ext st.locMap b1 with
                      | none => rw [h2] at hE; cases hE
                      | some p2 =>
                          rcases p2 with ⟨b2, e1⟩; rw [h2] at hE; cases hE
                          have hl1 := aluReadReg_len h1; have hl2 := aluExtendReg_len h2
                          simp [aluFinishGpr_len, aluEmit_len, aluApplyShift_len, hl1, hl2]
              first | exact hExtAlu .ADD .add rfl rfl | exact hExtAlu .SUB .sub rfl rfl
          | ADDS | SUBS =>
              have hExtFlag (op' : AddSubOp) (hO : op' = .ADDS ∨ op' = .SUBS) :
                  findArm64InsnSplit lm cc pc (.addSubExt w op' rd rn rm ext amt) st ops =
                    arm64SplitFlagGprExact lm cc (.addSubExt w op' rd rn rm ext amt) rd st
                      (arm64SplitFlagReadLen (arm64RegWidthToW w) rn +
                        arm64SplitFlagExtendLen (arm64RegWidthToW w) rm ext +
                        arm64SplitShiftLen amt + 6 +
                        arm64SplitFlagWriteLen (arm64RegWidthToW w) rd) ops := by
                have hSet : op'.setsFlags = true := by rcases hO with rfl | rfl <;> rfl
                apply findSplit_of_flagGprExact
                · intro pref
                  rcases hO with rfl | rfl <;>
                    (refine checkArm64Insn_eq_of_flags_only lm cc pc _ st pref ?_ ?_ ?_ <;> rfl)
                · intro hRd pref; subst hRd
                  change (if !op'.setsFlags then none else if !(decide (amt < (arm64RegWidthToW w).bits)) then none else
                    match emitReadReg {} st.locMap rn (arm64RegWidthToW w) with
                    | none => none
                    | some (e1, lhs) =>
                        match emitExtend e1 st.locMap rm ext (arm64RegWidthToW w) with
                        | none => none
                        | some (e2, rhsExt) =>
                            let p3 := emitShift e2 (arm64RegWidthToW w) rhsExt .LSL amt
                            match emitAddSubFlags p3.1 (arm64RegWidthToW w) (op' == .SUBS) .sp lhs p3.2 with
                            | none => none
                            | some (e4, updates) => finishFlagRule cc st pref [] st.locMap e4 updates) = none
                  simp only [hSet, hAmt, Bool.not_true, Bool.false_eq_true, ite_false]
                  cases emitReadReg {} st.locMap rn (arm64RegWidthToW w) with
                  | none => rfl
                  | some p1 =>
                      rcases p1 with ⟨e1, l1⟩; dsimp only
                      cases emitExtend e1 st.locMap rm ext (arm64RegWidthToW w) with
                      | none => rfl
                      | some p2 =>
                          rcases p2 with ⟨e2, r1⟩; dsimp only
                          unfold emitAddSubFlags emitWriteGpr; rfl
                · intro _ pref st' hC
                  change (if !op'.setsFlags then none else if !(decide (amt < (arm64RegWidthToW w).bits)) then none else
                    match emitReadReg {} st.locMap rn (arm64RegWidthToW w) with
                    | none => none
                    | some (e1, lhs) =>
                        match emitExtend e1 st.locMap rm ext (arm64RegWidthToW w) with
                        | none => none
                        | some (e2, rhsExt) =>
                            let p3 := emitShift e2 (arm64RegWidthToW w) rhsExt .LSL amt
                            match emitAddSubFlags p3.1 (arm64RegWidthToW w) (op' == .SUBS) rd lhs p3.2 with
                            | none => none
                            | some (e4, updates) => finishFlagRule cc st pref [] st.locMap e4 updates) = some st' at hC
                  simp only [hSet, hAmt, Bool.not_true, Bool.false_eq_true, ite_false] at hC
                  cases h1 : emitReadReg {} st.locMap rn (arm64RegWidthToW w) with
                  | none => rw [h1] at hC; cases hC
                  | some p1 =>
                      rcases p1 with ⟨e1, l1⟩; rw [h1] at hC; dsimp only at hC
                      cases h2 : emitExtend e1 st.locMap rm ext (arm64RegWidthToW w) with
                      | none => rw [h2] at hC; cases hC
                      | some p2 =>
                          rcases p2 with ⟨e2, r1⟩; rw [h2] at hC; dsimp only at hC
                          split at hC
                          · cases hC
                          · rename_i e4 u h3
                            have hf := finishFlagRule_len hC; have hl1 := emitReadReg_len h1
                            have hl2 := emitExtend_len h2; have hl3 := emitAddSubFlags_len h3
                            simp [emitShift_len] at hf hl1 hl2 hl3; omega
              first | exact hExtFlag .ADDS (Or.inl rfl) | exact hExtFlag .SUBS (Or.inr rfl)
  | logicalImm w op rd rn mask =>
      symm; cases op with
      | ANDS | BICS =>
          have hLogImmFlag (op' : LogicalOp) (hO : op' = .ANDS ∨ op' = .BICS) :
              findArm64InsnSplit lm cc pc (.logicalImm w op' rd rn mask) st ops =
                arm64SplitFlagGprExact lm cc (.logicalImm w op' rd rn mask) rd st
                  (arm64SplitFlagReadLen (arm64RegWidthToW w) rn + 6 + (if op' == .BICS then 1 else 0) +
                    arm64SplitFlagWriteLen (arm64RegWidthToW w) rd) ops := by
            have hFlagsEq : ∀ rd' pref',
                checkArm64FlagsInsn lm cc (.logicalImm w op' rd' rn mask) st pref' =
                  (match emitReadReg {} st.locMap rn (arm64RegWidthToW w) with
                   | none => none
                   | some (e1, lhs) =>
                       let p2 := e1.push (.const (arm64RegWidthToW w) (mask.truncate (arm64RegWidthToW w).bits)) []
                       match emitLogicalFlags p2.1 (arm64RegWidthToW w) (op' == .BICS) rd' lhs p2.2 with
                       | none => none
                       | some (e3, updates) => finishFlagRule cc st pref' [] st.locMap e3 updates) := by
              rcases hO with rfl | rfl <;> intro _ _ <;> rfl
            apply findSplit_of_flagGprExact
            · intro pref
              rcases hO with rfl | rfl <;>
                (refine checkArm64Insn_eq_of_flags_only lm cc pc _ st pref ?_ ?_ ?_ <;> rfl)
            · intro hRd pref; subst hRd
              rw [hFlagsEq]
              cases emitReadReg {} st.locMap rn (arm64RegWidthToW w) with
              | none => rfl
              | some p1 =>
                  rcases p1 with ⟨e1, l1⟩; dsimp only
                  unfold emitLogicalFlags emitWriteGpr; rfl
            · intro _ pref st' hC
              rw [hFlagsEq] at hC
              cases h1 : emitReadReg {} st.locMap rn (arm64RegWidthToW w) with
              | none => rw [h1] at hC; cases hC
              | some p1 =>
                  rcases p1 with ⟨e1, l1⟩; rw [h1] at hC; dsimp only at hC
                  split at hC
                  · cases hC
                  · rename_i e3 u h2
                    have hf := finishFlagRule_len hC; have hl1 := emitReadReg_len h1
                    have hl2 := emitLogicalFlags_len h2
                    simp [flagEmit_push_len] at hf hl1 hl2; omega
          first | exact hLogImmFlag .ANDS (Or.inl rfl) | exact hLogImmFlag .BICS (Or.inr rfl)
      | AND | BIC | ORR | ORN | EOR | EON =>
          apply findSplit_of_aluGprExact lm cc pc _ rd st _ _ ops
          · intro pref; unfold checkArm64Insn
            cases checkArm64AluInsn lm cc (.logicalImm w _ rd rn mask) st pref <;> rfl
          · intro _; rfl
          · intro exp hE
            cases h1 : aluReadReg (arm64RegWidthToW w) false rn st.locMap [] with
            | none => rw [h1] at hE; cases hE
            | some p1 =>
                rcases p1 with ⟨b1, l1⟩; rw [h1] at hE; dsimp only at hE
                have hl1 := aluReadReg_len h1; have hl2 := aluLogicalCombine_len hE
                simp [aluEmit_len] at hl1 hl2; omega
  | logicalShift w op rd rn rm sh amt =>
      symm; cases op with
      | ANDS | BICS =>
          have hLogShFlag (op' : LogicalOp) (hO : op' = .ANDS ∨ op' = .BICS) :
              findArm64InsnSplit lm cc pc (.logicalShift w op' rd rn rm sh amt) st ops =
                arm64SplitFlagGprExact lm cc (.logicalShift w op' rd rn rm sh amt) rd st
                  (arm64SplitFlagReadLen (arm64RegWidthToW w) rn +
                    arm64SplitFlagReadLen (arm64RegWidthToW w) rm +
                    arm64SplitShiftLen amt + 5 + (if op' == .BICS then 1 else 0) +
                    arm64SplitFlagWriteLen (arm64RegWidthToW w) rd) ops := by
            have hFlagsEq : ∀ rd' pref',
                checkArm64FlagsInsn lm cc (.logicalShift w op' rd' rn rm sh amt) st pref' =
                  (match emitReadReg {} st.locMap rn (arm64RegWidthToW w) with
                   | none => none
                   | some (e1, lhs) =>
                       match emitReadReg e1 st.locMap rm (arm64RegWidthToW w) with
                       | none => none
                       | some (e2, rhsRaw) =>
                           let p3 := emitShift e2 (arm64RegWidthToW w) rhsRaw sh amt
                           match emitLogicalFlags p3.1 (arm64RegWidthToW w) (op' == .BICS) rd' lhs p3.2 with
                           | none => none
                           | some (e4, updates) => finishFlagRule cc st pref' [] st.locMap e4 updates) := by
              rcases hO with rfl | rfl <;> intro _ _ <;> rfl
            apply findSplit_of_flagGprExact
            · intro pref
              rcases hO with rfl | rfl <;>
                (refine checkArm64Insn_eq_of_flags_only lm cc pc _ st pref ?_ ?_ ?_ <;> rfl)
            · intro hRd pref; subst hRd
              rw [hFlagsEq]
              cases emitReadReg {} st.locMap rn (arm64RegWidthToW w) with
              | none => rfl
              | some p1 =>
                  rcases p1 with ⟨e1, l1⟩; dsimp only
                  cases emitReadReg e1 st.locMap rm (arm64RegWidthToW w) with
                  | none => rfl
                  | some p2 =>
                      rcases p2 with ⟨e2, r1⟩; dsimp only
                      unfold emitLogicalFlags emitWriteGpr; rfl
            · intro _ pref st' hC
              rw [hFlagsEq] at hC
              cases h1 : emitReadReg {} st.locMap rn (arm64RegWidthToW w) with
              | none => rw [h1] at hC; cases hC
              | some p1 =>
                  rcases p1 with ⟨e1, l1⟩; rw [h1] at hC; dsimp only at hC
                  cases h2 : emitReadReg e1 st.locMap rm (arm64RegWidthToW w) with
                  | none => rw [h2] at hC; cases hC
                  | some p2 =>
                      rcases p2 with ⟨e2, r1⟩; rw [h2] at hC; dsimp only at hC
                      split at hC
                      · cases hC
                      · rename_i e4 u h3
                        have hf := finishFlagRule_len hC; have hl1 := emitReadReg_len h1
                        have hl2 := emitReadReg_len h2; have hl3 := emitLogicalFlags_len h3
                        simp [emitShift_len] at hf hl1 hl2 hl3; omega
          first | exact hLogShFlag .ANDS (Or.inl rfl) | exact hLogShFlag .BICS (Or.inr rfl)
      | AND | BIC | ORR | ORN | EOR | EON =>
          apply findSplit_of_aluGprExact lm cc pc _ rd st _ _ ops
          · intro pref; unfold checkArm64Insn
            cases checkArm64AluInsn lm cc (.logicalShift w _ rd rn rm sh amt) st pref <;> rfl
          · intro _; rfl
          · intro exp hE
            cases h1 : aluReadReg (arm64RegWidthToW w) false rn st.locMap [] with
            | none => rw [h1] at hE; cases hE
            | some p1 =>
                rcases p1 with ⟨b1, l1⟩; rw [h1] at hE; dsimp only at hE
                cases h2 : aluReadReg (arm64RegWidthToW w) false rm st.locMap b1 with
                | none => rw [h2] at hE; cases hE
                | some p2 =>
                    rcases p2 with ⟨b2, r1⟩; rw [h2] at hE; dsimp only at hE
                    have hl1 := aluReadReg_len h1; have hl2 := aluReadReg_len h2
                    have hl3 := aluLogicalCombine_len hE
                    simp [aluApplyShift_len] at hl1 hl2 hl3; omega
  | dataProc2 w op rd rn rm =>
      symm
      apply findSplit_of_aluGprExact lm cc pc _ rd st _ _ ops
      · intro pref; unfold checkArm64Insn
        cases checkArm64AluInsn lm cc (.dataProc2 w op rd rn rm) st pref <;> rfl
      · intro _; rfl
      · intro exp hE
        cases h1 : aluReadReg (arm64RegWidthToW w) false rn st.locMap [] with
        | none => rw [h1] at hE; cases hE
        | some p1 =>
            rcases p1 with ⟨b1, l1⟩; rw [h1] at hE; dsimp only at hE
            cases h2 : aluReadReg (arm64RegWidthToW w) false rm st.locMap b1 with
            | none => rw [h2] at hE; cases hE
            | some p2 =>
                rcases p2 with ⟨b2, r1⟩; rw [h2] at hE; cases hE
                have hl1 := aluReadReg_len h1; have hl2 := aluReadReg_len h2
                simp [aluFinishGpr_len, aluEmit_len, hl1, hl2]
  | dataProc3 w op rd rn rm ra => exact findSplitFast_eq_dataProc3 lm cc pc w op rd rn rm ra st ops
  | moveWide w op rd imm16 hw =>
      symm
      change _ = arm64SplitMoveWide lm cc w op rd imm16 hw st ops
      unfold arm64SplitMoveWide
      have hChk : ∀ pref, checkArm64Insn lm cc pc (.moveWide w op rd imm16 hw) st pref =
          checkArm64AluMoveWide cc w op rd imm16 hw st pref := fun pref =>
        checkArm64Insn_eq_of_alu_only lm cc pc (.moveWide w op rd imm16 hw) st pref rfl rfl rfl
      by_cases hZr : arm64IsZr rd = true
      · simp only [hZr, ite_true]; apply findSplit_of_zero
        rw [hChk []]; simp [checkArm64AluMoveWide, arm64AluGprCheck, hZr, arm64OpsEq]
      · simp only [hZr]
        cases rd with
        | sp => apply findSplit_of_none; intro pref; rw [hChk pref]; rfl
        | xzr => exact absurd rfl hZr
        | gpr idx =>
            cases op with
            | MOVZ =>
                apply findSplit_of_exactLenOn lm cc pc _ st (checkArm64AluInsn lm cc _ st) _ ops
                  (fun pref _ _ => hChk pref)
                intro pref _ st' _ hC
                have hAlu : checkArm64AluInsn lm cc (.moveWide w .MOVZ (.gpr idx) imm16 hw) st pref =
                    arm64AluGprCheck cc (.gpr idx) st pref
                      (some (aluFinishGpr w (aluEmit [] (.const (arm64RegWidthToW w) (((imm16.zeroExtend 64) <<< hw).truncate (arm64RegWidthToW w).bits)) []).1
                        (aluEmit [] (.const (arm64RegWidthToW w) (((imm16.zeroExtend 64) <<< hw).truncate (arm64RegWidthToW w).bits)) []).2)) := rfl
                rw [hAlu] at hC
                exact arm64AluGprCheck_eq_some_len (Bool.eq_false_iff.mpr hZr)
                  (fun exp hE => by cases hE; simp [aluFinishGpr_len, aluEmit_len]) hC
            | MOVN =>
                apply findSplit_of_exactLenOn lm cc pc _ st (checkArm64AluInsn lm cc _ st) _ ops
                  (fun pref _ _ => hChk pref)
                intro pref _ st' _ hC
                have hAlu : checkArm64AluInsn lm cc (.moveWide w .MOVN (.gpr idx) imm16 hw) st pref =
                    arm64AluGprCheck cc (.gpr idx) st pref
                      (some (aluFinishGpr w (aluEmit [] (.const (arm64RegWidthToW w) ((~~~((imm16.zeroExtend 64) <<< hw)).truncate (arm64RegWidthToW w).bits)) []).1
                        (aluEmit [] (.const (arm64RegWidthToW w) ((~~~((imm16.zeroExtend 64) <<< hw)).truncate (arm64RegWidthToW w).bits)) []).2)) := rfl
                rw [hAlu] at hC
                exact arm64AluGprCheck_eq_some_len (Bool.eq_false_iff.mpr hZr)
                  (fun exp hE => by cases hE; simp [aluFinishGpr_len, aluEmit_len]) hC
            | MOVK =>
                cases hHw : decide (hw + 16 ≤ (arm64RegWidthToW w).bits) with
                | false =>
                    simp only [Bool.false_eq_true, ite_false]
                    apply findSplit_of_none; intro pref; rw [hChk pref]
                    unfold checkArm64AluMoveWide arm64AluGprCheck
                    simp only [Bool.eq_false_iff.mpr hZr, Bool.false_eq_true, ite_false, hHw]
                    cases arm64GprLoc? (.gpr idx) <;> try rfl
                    dsimp only; split <;> rfl
                | true =>
                    simp only [ite_true]
                    apply findSplit_of_exactLenOn lm cc pc _ st (checkArm64AluInsn lm cc _ st) _ ops
                      (fun pref _ _ => hChk pref)
                    intro pref _ st' _ hC
                    have hAlu : checkArm64AluInsn lm cc (.moveWide w .MOVK (.gpr idx) imm16 hw) st pref =
                        arm64AluGprCheck cc (.gpr idx) st pref _ := rfl
                    rw [hAlu] at hC
                    refine arm64AluGprCheck_eq_some_len (Bool.eq_false_iff.mpr hZr) ?_ hC
                    intro exp hE; simp only [hHw, ite_true] at hE
                    cases h1 : aluReadReg (arm64RegWidthToW w) false (.gpr idx) st.locMap [] with
                    | none => rw [h1] at hE; cases hE
                    | some p1 =>
                        rcases p1 with ⟨b1, base⟩; rw [h1] at hE; cases hE
                        have hl1 := aluReadReg_len h1
                        simp [aluFinishGpr_len, aluEmit_len, hl1]
  | bitfield w op rd rn immr imms =>
      symm
      apply findSplit_of_aluGprExact lm cc pc _ rd st _ _ ops
      · intro pref; unfold checkArm64Insn
        cases checkArm64AluInsn lm cc (.bitfield w op rd rn immr imms) st pref <;> rfl
      · intro _; rfl
      · intro exp hE; cases op with
        | BFM => exact aluBfmOps_len hE
        | UBFM | SBFM => exact aluBitfieldOps_len hE
  | extr w rd rn rm lsb =>
      symm
      apply findSplit_of_aluGprExact lm cc pc _ rd st _ _ ops
      · intro pref; unfold checkArm64Insn
        cases checkArm64AluInsn lm cc (.extr w rd rn rm lsb) st pref <;> rfl
      · intro _; rfl
      · intro exp hE; exact aluExtrOps_len hE
  | dataProc1 w op rd rn =>
      symm
      change _ = (if arm64IsZr rd then some (st, [], ops)
        else match rd, op with
        | .sp, _ | _, .CLS => none
        | _, _ => arm64SplitAtExact (checkArm64AluInsn lm cc (.dataProc1 w op rd rn) st) (arm64SplitDataProc1Len w op rn) ops)
      have hChk : ∀ pref, checkArm64Insn lm cc pc (.dataProc1 w op rd rn) st pref =
          arm64AluGprCheck cc rd st pref (aluDataProc1Ops w op rn st.locMap) := fun pref =>
        checkArm64Insn_eq_of_alu_only lm cc pc (.dataProc1 w op rd rn) st pref rfl rfl rfl
      by_cases hZr : arm64IsZr rd = true
      · simp only [hZr, ite_true]; apply findSplit_of_zero
        rw [hChk []]; simp [arm64AluGprCheck, hZr, arm64OpsEq]
      · simp only [hZr]
        cases rd with
        | sp => apply findSplit_of_none; intro pref; rw [hChk pref]; rfl
        | xzr => exact absurd rfl hZr
        | gpr idx =>
            cases op with
            | CLS =>
                apply findSplit_of_none; intro pref; rw [hChk pref]
                unfold arm64AluGprCheck
                simp only [Bool.eq_false_iff.mpr hZr, Bool.false_eq_true, ite_false]
                have hNone : aluDataProc1Ops w .CLS rn st.locMap = none := by
                  unfold aluDataProc1Ops; dsimp only
                  cases aluReadReg (arm64RegWidthToW w) false rn st.locMap [] with
                  | none => rfl
                  | some p => rcases p with ⟨b, r⟩; rfl
                rw [hNone]; cases arm64GprLoc? (.gpr idx) <;> try rfl
                dsimp only; split <;> rfl
            | RBIT | REV16 | REV32 | REV | CLZ =>
                apply findSplit_of_exactLenOn lm cc pc _ st (checkArm64AluInsn lm cc _ st) _ ops
                  (fun pref _ _ => hChk pref)
                intro pref _ st' _ hC
                exact arm64AluGprCheck_eq_some_len (Bool.eq_false_iff.mpr hZr)
                  (fun exp hE => aluDataProc1Ops_len hE) hC
  | addSubCarry w op rd rn rm =>
      symm; apply findSplit_of_flagGprExact
      · intro pref; unfold checkArm64Insn
        have hA : checkArm64AluInsn lm cc (.addSubCarry w op rd rn rm) st pref = none := by
          cases pref with | nil => rfl | cons _ r => cases r <;> rfl
        rw [hA]; dsimp only
        cases checkArm64FlagsInsn lm cc (.addSubCarry w op rd rn rm) st pref <;> rfl
      · intro hRd pref; subst hRd
        change (match emitReadReg {} st.locMap rn (arm64RegWidthToW w) with
          | none => none
          | some (e1, lhs) =>
              match emitReadReg e1 st.locMap rm (arm64RegWidthToW w) with
              | none => none
              | some (e2, rhs) =>
                  match @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap .flagC with
                  | none => none
                  | some cVar =>
                      match emitAddSubCarry e2 (arm64RegWidthToW w) op .sp lhs rhs (.base cVar) with
                      | none => none
                      | some (e3, updates) => finishFlagRule cc st pref [] st.locMap e3 updates) = none
        cases emitReadReg {} st.locMap rn (arm64RegWidthToW w) with
        | none => rfl
        | some p1 =>
            rcases p1 with ⟨e1, l1⟩; dsimp only
            cases emitReadReg e1 st.locMap rm (arm64RegWidthToW w) with
            | none => rfl
            | some p2 =>
                rcases p2 with ⟨e2, r1⟩; dsimp only
                cases @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap .flagC with
                | none => rfl
                | some cVar =>
                    dsimp only
                    have : emitAddSubCarry e2 (arm64RegWidthToW w) op .sp l1 r1 (.base cVar) = none := by
                      unfold emitAddSubCarry emitWriteGpr; cases op <;> rfl
                    rw [this]
      · intro _ pref st' hC
        change (match emitReadReg {} st.locMap rn (arm64RegWidthToW w) with
          | none => none
          | some (e1, lhs) =>
              match emitReadReg e1 st.locMap rm (arm64RegWidthToW w) with
              | none => none
              | some (e2, rhs) =>
                  match @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap .flagC with
                  | none => none
                  | some cVar =>
                      match emitAddSubCarry e2 (arm64RegWidthToW w) op rd lhs rhs (.base cVar) with
                      | none => none
                      | some (e3, updates) => finishFlagRule cc st pref [] st.locMap e3 updates) = some st' at hC
        cases h1 : emitReadReg {} st.locMap rn (arm64RegWidthToW w) with
        | none => rw [h1] at hC; cases hC
        | some p1 =>
            rcases p1 with ⟨e1, l1⟩; rw [h1] at hC; dsimp only at hC
            cases h2 : emitReadReg e1 st.locMap rm (arm64RegWidthToW w) with
            | none => rw [h2] at hC; cases hC
            | some p2 =>
                rcases p2 with ⟨e2, r1⟩; rw [h2] at hC; dsimp only at hC
                cases hF : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap .flagC with
                | none => rw [hF] at hC; cases hC
                | some cVar =>
                    rw [hF] at hC; dsimp only at hC
                    cases h3 : emitAddSubCarry e2 (arm64RegWidthToW w) op rd l1 r1 (.base cVar) with
                    | none => rw [h3] at hC; cases hC
                    | some p3 =>
                        rcases p3 with ⟨e3, u⟩; rw [h3] at hC
                        have hf := finishFlagRule_len hC; have hl1 := emitReadReg_len h1
                        have hl2 := emitReadReg_len h2; have hl3 := emitAddSubCarry_len h3
                        simp at hf hl1 hl2 hl3; omega
  | condCompareReg w isSub rn rm nzcv cond =>
      symm
      apply findSplit_of_exactLenOn lm cc pc _ st (checkArm64FlagsInsn lm cc _ st) _ ops
      · intro pref _ _; unfold checkArm64Insn
        have hA : checkArm64AluInsn lm cc (.condCompareReg w isSub rn rm nzcv cond) st pref = none := by
          cases pref with | nil => rfl | cons _ r => cases r <;> rfl
        rw [hA]; dsimp only
        cases checkArm64FlagsInsn lm cc (.condCompareReg w isSub rn rm nzcv cond) st pref <;> rfl
      · intro pref _ st' _ hC
        change (match arm64CondOps cond st.locMap with
          | none => none
          | some (cOps, condVar) =>
              let m1 := LocMap.shift st.locMap cOps.length
              match emitReadReg {} m1 rn (arm64RegWidthToW w) with
              | none => none
              | some (e1, lhs) =>
                  match emitReadReg e1 m1 rm (arm64RegWidthToW w) with
                  | none => none
                  | some (e2, rhs) =>
                      let p3 := emitCondCompareFlags e2 (arm64RegWidthToW w) isSub (.base condVar) lhs rhs nzcv
                      finishFlagRule cc st pref cOps m1 p3.1 p3.2) = some st' at hC
        cases h0 : arm64CondOps cond st.locMap with
        | none => rw [h0] at hC; cases hC
        | some p0 =>
            rcases p0 with ⟨cOps, cVar⟩; rw [h0] at hC; dsimp only at hC
            cases h1 : emitReadReg {} (st.locMap.shift cOps.length) rn (arm64RegWidthToW w) with
            | none => rw [h1] at hC; cases hC
            | some p1 =>
                rcases p1 with ⟨e1, l1⟩; rw [h1] at hC; dsimp only at hC
                cases h2 : emitReadReg e1 (st.locMap.shift cOps.length) rm (arm64RegWidthToW w) with
                | none => rw [h2] at hC; cases hC
                | some p2 =>
                    rcases p2 with ⟨e2, r1⟩; rw [h2] at hC; dsimp only at hC
                    have hf := finishFlagRule_len hC; have hl0 := arm64CondOps_len h0
                    have hl1 := emitReadReg_len h1; have hl2 := emitReadReg_len h2
                    simp [emitCondCompareFlags_len] at hf hl1 hl2; omega
  | condCompareImm w isSub rn imm5 nzcv cond =>
      symm
      apply findSplit_of_exactLenOn lm cc pc _ st (checkArm64FlagsInsn lm cc _ st) _ ops
      · intro pref _ _; unfold checkArm64Insn
        have hA : checkArm64AluInsn lm cc (.condCompareImm w isSub rn imm5 nzcv cond) st pref = none := by
          cases pref with | nil => rfl | cons _ r => cases r <;> rfl
        rw [hA]; dsimp only
        cases checkArm64FlagsInsn lm cc (.condCompareImm w isSub rn imm5 nzcv cond) st pref <;> rfl
      · intro pref _ st' _ hC
        change (match arm64CondOps cond st.locMap with
          | none => none
          | some (cOps, condVar) =>
              let m1 := LocMap.shift st.locMap cOps.length
              match emitReadReg {} m1 rn (arm64RegWidthToW w) with
              | none => none
              | some (e1, lhs) =>
                  let p2 := e1.push (.const (arm64RegWidthToW w) (imm5.zeroExtend (arm64RegWidthToW w).bits)) []
                  let p3 := emitCondCompareFlags p2.1 (arm64RegWidthToW w) isSub (.base condVar) lhs p2.2 nzcv
                  finishFlagRule cc st pref cOps m1 p3.1 p3.2) = some st' at hC
        cases h0 : arm64CondOps cond st.locMap with
        | none => rw [h0] at hC; cases hC
        | some p0 =>
            rcases p0 with ⟨cOps, cVar⟩; rw [h0] at hC; dsimp only at hC
            cases h1 : emitReadReg {} (st.locMap.shift cOps.length) rn (arm64RegWidthToW w) with
            | none => rw [h1] at hC; cases hC
            | some p1 =>
                rcases p1 with ⟨e1, l1⟩; rw [h1] at hC; dsimp only at hC
                have hf := finishFlagRule_len hC; have hl0 := arm64CondOps_len h0
                have hl1 := emitReadReg_len h1
                simp [emitCondCompareFlags_len, flagEmit_push_len] at hf hl1; omega
  | condSelect w op rd rn rm cond =>
      symm; apply findSplit_of_flagGprExact
      · intro pref; unfold checkArm64Insn
        have hA : checkArm64AluInsn lm cc (.condSelect w op rd rn rm cond) st pref = none := by
          cases pref with | nil => rfl | cons _ r => cases r <;> rfl
        rw [hA]; dsimp only
        cases checkArm64FlagsInsn lm cc (.condSelect w op rd rn rm cond) st pref <;> rfl
      · intro hRd pref; subst hRd
        change (match arm64CondOps cond st.locMap with
          | none => none
          | some (cOps, condVar) =>
              let m1 := LocMap.shift st.locMap cOps.length
              match emitReadReg {} m1 rn (arm64RegWidthToW w) with
              | none => none
              | some (e1, tVal) =>
                  match emitReadReg e1 m1 rm (arm64RegWidthToW w) with
                  | none => none
                  | some (e2, mVal) =>
                      match emitCondSelect e2 (arm64RegWidthToW w) op .sp (.base condVar) tVal mVal with
                      | none => none
                      | some (e3, updates) => finishFlagRule cc st pref cOps m1 e3 updates) = none
        cases arm64CondOps cond st.locMap with
        | none => rfl
        | some p0 =>
            rcases p0 with ⟨cOps, cVar⟩; dsimp only
            cases emitReadReg {} (st.locMap.shift cOps.length) rn (arm64RegWidthToW w) with
            | none => rfl
            | some p1 =>
                rcases p1 with ⟨e1, t1⟩; dsimp only
                cases emitReadReg e1 (st.locMap.shift cOps.length) rm (arm64RegWidthToW w) with
                | none => rfl
                | some p2 =>
                    rcases p2 with ⟨e2, m1⟩; dsimp only
                    have : emitCondSelect e2 (arm64RegWidthToW w) op .sp (.base cVar) t1 m1 = none := by
                      unfold emitCondSelect emitWriteGpr; rfl
                    rw [this]
      · intro _ pref st' hC
        change (match arm64CondOps cond st.locMap with
          | none => none
          | some (cOps, condVar) =>
              let m1 := LocMap.shift st.locMap cOps.length
              match emitReadReg {} m1 rn (arm64RegWidthToW w) with
              | none => none
              | some (e1, tVal) =>
                  match emitReadReg e1 m1 rm (arm64RegWidthToW w) with
                  | none => none
                  | some (e2, mVal) =>
                      match emitCondSelect e2 (arm64RegWidthToW w) op rd (.base condVar) tVal mVal with
                      | none => none
                      | some (e3, updates) => finishFlagRule cc st pref cOps m1 e3 updates) = some st' at hC
        cases h0 : arm64CondOps cond st.locMap with
        | none => rw [h0] at hC; cases hC
        | some p0 =>
            rcases p0 with ⟨cOps, cVar⟩; rw [h0] at hC; dsimp only at hC
            cases h1 : emitReadReg {} (st.locMap.shift cOps.length) rn (arm64RegWidthToW w) with
            | none => rw [h1] at hC; cases hC
            | some p1 =>
                rcases p1 with ⟨e1, t1⟩; rw [h1] at hC; dsimp only at hC
                cases h2 : emitReadReg e1 (st.locMap.shift cOps.length) rm (arm64RegWidthToW w) with
                | none => rw [h2] at hC; cases hC
                | some p2 =>
                    rcases p2 with ⟨e2, m1⟩; rw [h2] at hC; dsimp only at hC
                    cases h3 : emitCondSelect e2 (arm64RegWidthToW w) op rd (.base cVar) t1 m1 with
                    | none => rw [h3] at hC; cases hC
                    | some p3 =>
                        rcases p3 with ⟨e3, u⟩; rw [h3] at hC
                        have hf := finishFlagRule_len hC; have hl0 := arm64CondOps_len h0
                        have hl1 := emitReadReg_len h1; have hl2 := emitReadReg_len h2
                        have hl3 := emitCondSelect_len h3
                        simp at hf hl1 hl2 hl3; omega
  | fpCondSelect ftype rm cond rn rd =>
      exact findSplitFast_eq_fpCondSelect lm cc pc ftype rm cond rn rd st ops
  | ldr w sz signed rt addr =>
      symm
      apply findSplit_of_addrExact lm cc pc _ st addr (arm64MemWidthToMemW sz) _ _ ops
      · intro pref
        have hA : checkArm64AluInsn lm cc (.ldr w sz signed rt addr) st pref = none := by
          cases pref with | nil => rfl | cons _ r => cases r <;> rfl
        exact checkArm64Insn_eq_of_mem_only lm cc pc (.ldr w sz signed rt addr) st pref hA rfl rfl
      · intro pref st' hC; unfold checkLdrInsn at hC
        cases hA : checkAddrOps st addr (arm64MemWidthToMemW sz) pref with
        | none => rw [hA] at hC; cases hC
        | some res =>
            rw [hA] at hC; dsimp only at hC; split at hC
            · rename_i hEq; rw [arm64OpsEq_iff] at hEq
              exact ⟨res, rfl, by simp [hEq, loadExtOps_len]; omega⟩
            · cases hC
  | str sz rt addr =>
      symm
      apply findSplit_of_addrExact lm cc pc _ st addr (arm64MemWidthToMemW sz) _ _ ops
      · intro pref
        have hA : checkArm64AluInsn lm cc (.str sz rt addr) st pref = none := by
          cases pref with | nil => rfl | cons _ r => cases r <;> rfl
        exact checkArm64Insn_eq_of_mem_only lm cc pc (.str sz rt addr) st pref hA rfl rfl
      · intro pref st' hC; unfold checkStrInsn at hC
        cases hA : checkAddrOps st addr (arm64MemWidthToMemW sz) pref with
        | none => rw [hA] at hC; cases hC
        | some res =>
            rw [hA] at hC; dsimp only at hC
            cases hV : lookupRegOps (st.locMap.shift res.pushed) rt with
            | none => rw [hV] at hC; cases hC
            | some pv =>
                rcases pv with ⟨vOps, kv, vVar⟩; rw [hV] at hC; dsimp only at hC
                split at hC
                · rename_i hEq; rw [arm64OpsEq_iff] at hEq
                  have hvl := lookupRegOps_len hV
                  refine ⟨res, rfl, ?_⟩; cases sz <;> simp [hEq, strTruncInfo, hvl]
                · cases hC
  | ldp w signed rt1 rt2 addr =>
      symm
      change _ = (if !((w == .W32 && !signed) || (w == .W64 && signed)) then none
        else arm64SplitAddrExact st addr (checkLdp32Insn cc w signed rt1 rt2 addr st) 7 ops)
      have hChk : ∀ pref, checkArm64Insn lm cc pc (.ldp w signed rt1 rt2 addr) st pref =
          checkLdp32Insn cc w signed rt1 rt2 addr st pref := by
        intro pref
        have hA : checkArm64AluInsn lm cc (.ldp w signed rt1 rt2 addr) st pref = none := by
          cases pref with | nil => rfl | cons _ r => cases r <;> rfl
        exact checkArm64Insn_eq_of_mem_only lm cc pc (.ldp w signed rt1 rt2 addr) st pref hA rfl rfl
      cases hG : ((w == .W32 && !signed) || (w == .W64 && signed)) with
      | false =>
          simp only [Bool.not_false, ite_true]
          apply findSplit_of_none; intro pref; rw [hChk pref]
          unfold checkLdp32Insn; simp [hG]
      | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ite_false]
          apply findSplit_of_addrExact lm cc pc _ st addr .w64 _ 7 ops hChk
          intro pref st' hC; unfold checkLdp32Insn at hC
          simp only [hG, Bool.not_true, Bool.false_eq_true, ite_false] at hC
          cases hA : checkAddrOps st addr .w64 pref with
          | none => rw [hA] at hC; cases hC
          | some res =>
              rw [hA] at hC; dsimp only at hC; cases signed <;> simp only [ite_true, Bool.false_eq_true, ite_false] at hC <;>
                (split at hC
                 · rename_i hEq; rw [arm64OpsEq_iff] at hEq; exact ⟨res, rfl, by simp [hEq]⟩
                 · cases hC)
  | stp w rt1 rt2 addr =>
      symm; cases w with
      | W64 =>
          apply findSplit_of_none; intro pref
          cases pref with | nil => rfl | cons _ r => cases r <;> rfl
      | W32 =>
          apply findSplit_of_addrExact lm cc pc _ st addr .w64 _ _ ops
          · intro pref
            have hA : checkArm64AluInsn lm cc (.stp .W32 rt1 rt2 addr) st pref = none := by
              cases pref with | nil => rfl | cons _ r => cases r <;> rfl
            exact checkArm64Insn_eq_of_mem_only lm cc pc (.stp .W32 rt1 rt2 addr) st pref hA rfl rfl
          · intro pref st' hC; unfold checkStp32Insn at hC
            cases hA : checkAddrOps st addr .w64 pref with
            | none => rw [hA] at hC; cases hC
            | some res =>
                rw [hA] at hC; dsimp only at hC
                cases h1 : lookupRegOps (st.locMap.shift res.pushed) rt1 with
                | none => rw [h1] at hC; cases hC
                | some p1 =>
                    rcases p1 with ⟨v1, k1, vv1⟩; rw [h1] at hC; dsimp only at hC
                    cases h2 : lookupRegOps (st.locMap.shift (res.pushed + k1)) rt2 with
                    | none => rw [h2] at hC; cases hC
                    | some p2 =>
                        rcases p2 with ⟨v2, k2, vv2⟩; rw [h2] at hC; dsimp only at hC
                        split at hC
                        · rename_i hEq; rw [arm64OpsEq_iff] at hEq
                          exact ⟨res, rfl, by simp [hEq, lookupRegOps_len h1, lookupRegOps_len h2, Nat.add_assoc]⟩
                        · cases hC
  | ldxr sz acq rn rt =>
      symm
      apply findSplit_of_exactLenOn lm cc pc _ st (checkLdxrInsn cc sz acq rn rt st) _ ops
      · intro pref _ _
        have hA : checkArm64AluInsn lm cc (.ldxr sz acq rn rt) st pref = none := by
          cases pref with | nil => rfl | cons _ r => cases r <;> rfl
        exact checkArm64Insn_eq_of_mem_only lm cc pc (.ldxr sz acq rn rt) st pref hA rfl rfl
      · intro pref _ st' _ hC; unfold checkLdxrInsn at hC
        cases hB : lookupRegOps st.locMap rn with
        | none => rw [hB] at hC; cases hC
        | some pB =>
            rcases pB with ⟨bOps, kb, bVar⟩; rw [hB] at hC; dsimp only at hC
            cases acq <;> simp only [ite_true, Bool.false_eq_true, ite_false] at hC <;>
              (split at hC
               · rename_i hEq; rw [arm64OpsEq_iff] at hEq
                 simp [hEq, lookupRegOps_len hB, baseSpOps_len, natAlignAssertOps_len, loadExtOps_len]; omega
               · cases hC)
  | ldarStlr sz isLoad rn rt =>
      symm; cases isLoad with
      | true =>
          apply findSplit_of_exactLenOn lm cc pc _ st (checkLdarInsn cc sz rn rt st) _ ops
          · intro pref _ _
            have hA : checkArm64AluInsn lm cc (.ldarStlr sz true rn rt) st pref = none := by
              cases pref with | nil => rfl | cons _ r => cases r <;> rfl
            exact checkArm64Insn_eq_of_mem_only lm cc pc (.ldarStlr sz true rn rt) st pref hA rfl rfl
          · intro pref _ st' _ hC; unfold checkLdarInsn at hC
            cases hB : lookupRegOps st.locMap rn with
            | none => rw [hB] at hC; cases hC
            | some pB =>
                rcases pB with ⟨bOps, kb, bVar⟩; rw [hB] at hC; dsimp only at hC
                split at hC
                · rename_i hEq; rw [arm64OpsEq_iff] at hEq
                  simp [hEq, lookupRegOps_len hB, baseSpOps_len, natAlignAssertOps_len, loadExtOps_len]; omega
                · cases hC
      | false =>
          apply findSplit_of_exactLenOn lm cc pc _ st (checkStlrInsn sz rn rt st) _ ops
          · intro pref _ _
            have hA : checkArm64AluInsn lm cc (.ldarStlr sz false rn rt) st pref = none := by
              cases pref with | nil => rfl | cons _ r => cases r <;> rfl
            exact checkArm64Insn_eq_of_mem_only lm cc pc (.ldarStlr sz false rn rt) st pref hA rfl rfl
          · intro pref _ st' _ hC; unfold checkStlrInsn at hC
            cases hB : lookupRegOps st.locMap rn with
            | none => rw [hB] at hC; cases hC
            | some pB =>
                rcases pB with ⟨bOps, kb, bVar⟩; rw [hB] at hC; dsimp only at hC
                cases hV : lookupRegOps _ rt with
                | none => rw [hV] at hC; cases hC
                | some pV =>
                    rcases pV with ⟨vOps, kv, vVar⟩; rw [hV] at hC; dsimp only at hC
                    split at hC
                    · rename_i hEq; rw [arm64OpsEq_iff] at hEq
                      cases sz <;> simp [hEq, strTruncInfo, lookupRegOps_len hB, lookupRegOps_len hV,
                        baseSpOps_len, natAlignAssertOps_len] <;> omega
                    · cases hC
  | stxr _ _ _ _ _ =>
      symm; apply findSplit_of_none; intro pref
      cases pref with | nil => rfl | cons _ r => cases r <;> rfl
  | cas sz acq rel rs rn rt =>
      symm; cases lm with
      | traced =>
          apply findSplit_of_none; intro pref
          cases pref with | nil => rfl | cons _ r => cases r <;> rfl
      | erased =>
          apply findSplit_of_exactLenOn .erased cc pc _ st (checkCasInsn .erased cc sz acq rel rs rn rt st) _ ops
          · intro pref _ _
            have hA : checkArm64AluInsn .erased cc (.cas sz acq rel rs rn rt) st pref = none := by
              cases pref with | nil => rfl | cons _ r => cases r <;> rfl
            exact checkArm64Insn_eq_of_mem_only .erased cc pc (.cas sz acq rel rs rn rt) st pref hA rfl rfl
          · intro pref _ st' _ hC; unfold checkCasInsn at hC; dsimp only at hC
            cases hB : lookupRegOps st.locMap rn with
            | none => rw [hB] at hC; cases hC
            | some pB =>
                rcases pB with ⟨bOps, kb, bVar⟩; rw [hB] at hC; dsimp only at hC
                cases hE : lookupRegOps _ rs with
                | none => rw [hE] at hC; cases hC
                | some pE =>
                    rcases pE with ⟨eOps, ke, eVar⟩; rw [hE] at hC; dsimp only at hC
                    cases hD : lookupRegOps _ rt with
                    | none => rw [hD] at hC; cases hC
                    | some pD =>
                        rcases pD with ⟨dOps, kd, dVar⟩; rw [hD] at hC; dsimp only at hC
                        cases acq <;> cases rel <;> simp only [ite_true, Bool.false_eq_true, ite_false] at hC <;>
                          (split at hC
                           · rename_i hEq; rw [arm64OpsEq_iff] at hEq
                             cases sz <;> simp [hEq, strTruncInfo, lookupRegOps_len hB, lookupRegOps_len hE,
                               lookupRegOps_len hD, baseSpOps_len, natAlignAssertOps_len, loadExtOps_len] <;> omega
                           · cases hC)
  | atomicRmw op sz acq rel rs rn rt =>
      symm; cases lm with
      | traced =>
          apply findSplit_of_none; intro pref
          cases pref with | nil => rfl | cons _ r => cases r <;> rfl
      | erased =>
          apply findSplit_of_exactLenOn .erased cc pc _ st
            (checkAtomicRmwInsn .erased cc op sz acq rel rs rn rt st) _ ops
          · intro pref _ _
            have hA : checkArm64AluInsn .erased cc (.atomicRmw op sz acq rel rs rn rt) st pref = none := by
              cases pref with | nil => rfl | cons _ r => cases r <;> rfl
            exact checkArm64Insn_eq_of_mem_only .erased cc pc (.atomicRmw op sz acq rel rs rn rt) st pref hA rfl rfl
          · intro pref _ st' _ hC; unfold checkAtomicRmwInsn at hC; dsimp only at hC
            cases hB : lookupRegOps st.locMap rn with
            | none => rw [hB] at hC; cases hC
            | some pB =>
                rcases pB with ⟨bOps, kb, bVar⟩; rw [hB] at hC; dsimp only at hC
                cases hV : lookupRegOps _ rs with
                | none => rw [hV] at hC; cases hC
                | some pV =>
                    rcases pV with ⟨vOps, kv, vVar⟩; rw [hV] at hC; dsimp only at hC
                    cases hClr : (op == .CLR) <;>
                      simp only [hClr, ite_true, Bool.false_eq_true, ite_false] at hC <;>
                      (split at hC
                       · rename_i hEq; rw [arm64OpsEq_iff] at hEq
                         cases sz <;> simp [hEq, strTruncInfo, lookupRegOps_len hB,
                           lookupRegOps_len hV, baseSpOps_len, natAlignAssertOps_len, loadExtOps_len] <;> omega
                       · cases hC)
  | ldrSimd sz vt addr =>
      symm
      apply findSplit_of_addrExact lm cc pc _ st addr (simdMemW sz) _ _ ops
      · intro pref; unfold checkArm64Insn
        have hA : checkArm64AluInsn lm cc (.ldrSimd sz vt addr) st pref = none := by
          cases pref with | nil => rfl | cons _ r => cases r <;> rfl
        rw [hA]; rfl
      · intro pref st' hC; unfold checkLdrSimdInsn at hC; dsimp only at hC
        cases hA : checkAddrOps st addr (simdMemW sz) pref with
        | none => rw [hA] at hC; cases hC
        | some res =>
            rw [hA] at hC; dsimp only at hC
            cases sz <;> simp only [v128FromRawId?] at hC <;> (split at hC <;> try cases hC) <;>
              (rename_i hEq; rw [arm64OpsEq_iff] at hEq; exact ⟨res, rfl, by simp [hEq]⟩)
  | strSimd sz vt addr =>
      symm
      apply findSplit_of_addrExact lm cc pc _ st addr (simdMemW sz) _ _ ops
      · intro pref; unfold checkArm64Insn
        have hA : checkArm64AluInsn lm cc (.strSimd sz vt addr) st pref = none := by
          cases pref with | nil => rfl | cons _ r => cases r <;> rfl
        rw [hA]; rfl
      · intro pref st' hC; unfold checkStrSimdInsn at hC; dsimp only at hC
        cases hA : checkAddrOps st addr (simdMemW sz) pref with
        | none => rw [hA] at hC; cases hC
        | some res =>
            rw [hA] at hC; dsimp only at hC
            cases hLk : @LocMap.lookup Arm64Loc arm64LocDecEq (st.locMap.shift res.pushed) (Arm64Loc.ofVReg vt) with
            | none => rw [hLk] at hC; cases hC
            | some vVar =>
                rw [hLk] at hC; dsimp only at hC
                cases sz <;> simp only [v128ToRawId?] at hC <;> (split at hC <;> try cases hC) <;>
                  (rename_i hEq; rw [arm64OpsEq_iff] at hEq; exact ⟨res, rfl, by simp [hEq]⟩)
  | ldpSimd sz vt1 vt2 addr =>
      symm
      apply findSplit_of_addrExact lm cc pc _ st addr (simdMemW sz) _ _ ops
      · intro pref; unfold checkArm64Insn
        have hA : checkArm64AluInsn lm cc (.ldpSimd sz vt1 vt2 addr) st pref = none := by
          cases pref with | nil => rfl | cons _ r => cases r <;> rfl
        rw [hA]; rfl
      · intro pref st' hC; unfold checkLdpSimdInsn at hC; dsimp only at hC
        cases hA : checkAddrOps st addr (simdMemW sz) pref with
        | none => rw [hA] at hC; cases hC
        | some res =>
            rw [hA] at hC; dsimp only at hC
            cases sz with
            | Q128 =>
                simp only [v128FromRawId?] at hC; split at hC
                · rename_i hEq; rw [arm64OpsEq_iff] at hEq; exact ⟨res, rfl, by simp [hEq]⟩
                · cases hC
            | B8 | H16 | S32 | D64 =>
                simp only [v128FromRawId?] at hC
                split at hC
                · cases hC
                · rename_i hV
                  split at hV
                  · rename_i hEq; rw [arm64OpsEq_iff] at hEq; exact ⟨res, rfl, by simp [hEq]⟩
                  · split at hV
                    · rename_i hEq; rw [arm64OpsEq_iff] at hEq; exact ⟨res, rfl, by simp [hEq]⟩
                    · cases hV
  | stpSimd sz vt1 vt2 addr =>
      symm
      apply findSplit_of_addrExact lm cc pc _ st addr (simdMemW sz) _ _ ops
      · intro pref; unfold checkArm64Insn
        have hA : checkArm64AluInsn lm cc (.stpSimd sz vt1 vt2 addr) st pref = none := by
          cases pref with | nil => rfl | cons _ r => cases r <;> rfl
        rw [hA]; rfl
      · intro pref st' hC; unfold checkStpSimdInsn at hC; dsimp only at hC
        cases hA : checkAddrOps st addr (simdMemW sz) pref with
        | none => rw [hA] at hC; cases hC
        | some res =>
            rw [hA] at hC; dsimp only at hC
            cases h1 : @LocMap.lookup Arm64Loc arm64LocDecEq (st.locMap.shift res.pushed) (Arm64Loc.ofVReg vt1) <;>
              cases h2 : @LocMap.lookup Arm64Loc arm64LocDecEq (st.locMap.shift res.pushed) (Arm64Loc.ofVReg vt2) <;>
              rw [h1, h2] at hC <;> try cases hC
            dsimp only at hC
            cases sz with
            | Q128 =>
                simp only [v128ToRawId?] at hC; split at hC
                · rename_i hEq; rw [arm64OpsEq_iff] at hEq; exact ⟨res, rfl, by simp [hEq]⟩
                · cases hC
            | B8 | H16 | S32 | D64 =>
                simp only [v128ToRawId?] at hC; split at hC
                · rename_i hOr; simp only [Bool.or_eq_true, arm64OpsEq_iff] at hOr
                  rcases hOr with hEq | hEq <;> exact ⟨res, rfl, by simp [hEq]⟩
                · cases hC
  | simdLd1r q size rn postIdx rm vt =>
      symm
      apply findSplit_of_exactLenOn lm cc pc _ st (checkSimdLd1rInsn cc q size rn postIdx rm vt st) _ ops
      · intro pref _ _; unfold checkArm64Insn
        have hA : checkArm64AluInsn lm cc (.simdLd1r q size rn postIdx rm vt) st pref = none := by
          cases pref with | nil => rfl | cons _ r => cases r <;> rfl
        rw [hA]; rfl
      · intro pref _ st' _ hC; unfold checkSimdLd1rInsn at hC
        cases rn with
        | sp | xzr => cases hC
        | gpr idx =>
            dsimp only at hC; split at hC
            · cases hLk : st.locMap.lookup _ with
              | none => rw [hLk] at hC; cases hC
              | some ea =>
                  rw [hLk] at hC; dsimp only at hC
                  rcases pref with _ | ⟨o0, _ | ⟨o1, rest⟩⟩ <;> try cases hC
                  dsimp only at hC; split at hC
                  · cases hW : simdStructVRegWrite cc st vt (st.locMap.shift 2) 0 with
                    | none => rw [hW] at hC; cases hC
                    | some lm1 =>
                        rw [hW] at hC; have hp := checkSimdStructPostIdx_len hC; simp [hp]; omega
                  · cases hC
            · cases hC
  | simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt =>
      symm
      apply findSplit_of_exactLenOn lm cc pc _ st
        (checkSimdLdSt1SingleInsn cc isLoad q postIdx rm opcode sBit size rn vt st) _ ops
      · intro pref _ _; unfold checkArm64Insn
        have hA : checkArm64AluInsn lm cc (.simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt) st pref = none := by
          cases pref with | nil => rfl | cons _ r => cases r <;> rfl
        rw [hA]; rfl
      · intro pref _ st' _ hC; unfold checkSimdLdSt1SingleInsn at hC
        cases rn with
        | sp | xzr => cases hC
        | gpr idx =>
            cases hP : simdLdSt1SingleParams? q opcode sBit size with
            | none => rw [hP] at hC; cases hC
            | some pp =>
                rcases pp with ⟨w, idx0⟩; rw [hP] at hC; dsimp only at hC; split at hC
                · cases hL1 : st.locMap.lookup _ <;> cases hL2 : st.locMap.lookup (Arm64Loc.ofVReg vt) <;>
                    rw [hL1, hL2] at hC <;> try cases hC
                  dsimp only at hC; cases isLoad with
                  | true =>
                      simp only [ite_true] at hC
                      rcases pref with _ | ⟨o0, _ | ⟨o1, rest⟩⟩ <;> try cases hC
                      dsimp only at hC; split at hC
                      · cases hW : simdStructVRegWrite cc st vt (st.locMap.shift 2) 0 with
                        | none => rw [hW] at hC; cases hC
                        | some lm1 => rw [hW] at hC; have hp := checkSimdStructPostIdx_len hC; simp [hp]; omega
                      · cases hC
                  | false =>
                      simp only [Bool.false_eq_true, ite_false] at hC
                      rcases pref with _ | ⟨o0, _ | ⟨o1, rest⟩⟩ <;> try cases hC
                      dsimp only at hC; split at hC
                      · have hp := checkSimdStructPostIdx_len hC; simp [hp]; omega
                      · cases hC
                · cases hC
  | st1SinglePost q rm opcode sBit size rn vt =>
      symm
      apply findSplit_of_exactLenOn lm cc pc _ st
        (checkSt1SinglePostInsn cc q rm opcode sBit size rn vt st) _ ops
      · intro pref _ _; unfold checkArm64Insn
        have hA : checkArm64AluInsn lm cc (.st1SinglePost q rm opcode sBit size rn vt) st pref = none := by
          cases pref with | nil => rfl | cons _ r => cases r <;> rfl
        rw [hA]; rfl
      · intro pref _ st' _ hC; unfold checkSt1SinglePostInsn checkSimdLdSt1SingleInsn at hC
        cases rn with
        | sp | xzr => cases hC
        | gpr idx =>
            cases hP : simdLdSt1SingleParams? q opcode sBit size with
            | none => rw [hP] at hC; cases hC
            | some pp =>
                rcases pp with ⟨w, idx0⟩; rw [hP] at hC; dsimp only at hC; split at hC
                · cases hL1 : st.locMap.lookup _ <;> cases hL2 : st.locMap.lookup (Arm64Loc.ofVReg vt) <;>
                    rw [hL1, hL2] at hC <;> try cases hC
                  simp only [Bool.false_eq_true, ite_false] at hC
                  rcases pref with _ | ⟨o0, _ | ⟨o1, rest⟩⟩ <;> try cases hC
                  dsimp only at hC; split at hC
                  · have hp := checkSimdStructPostIdx_len hC; simp [hp]; omega
                  · cases hC
                · cases hC
  | simdLdSt1Multi isLoad q size nregs rn postIdx rm vt =>
      symm
      change _ = (if nregs == 1 || nregs == 2 || nregs == 3 || nregs == 4 then
        arm64SplitAtExact (checkSimdLdSt1MultiInsn cc isLoad q nregs rn postIdx rm vt st)
          (nregs * (if q then 1 else 2) + 2 * (nregs - 1) +
            arm64SplitSimdStructPostLen postIdx rm) ops else none)
      have hChk : ∀ pref, checkArm64Insn lm cc pc (.simdLdSt1Multi isLoad q size nregs rn postIdx rm vt) st pref =
          checkSimdLdSt1MultiInsn cc isLoad q nregs rn postIdx rm vt st pref := by
        intro pref; unfold checkArm64Insn
        have hA : checkArm64AluInsn lm cc (.simdLdSt1Multi isLoad q size nregs rn postIdx rm vt) st pref = none := by
          cases pref with | nil => rfl | cons _ r => cases r <;> rfl
        rw [hA]; rfl
      cases hG : (nregs == 1 || nregs == 2 || nregs == 3 || nregs == 4) with
      | false =>
          simp only [Bool.false_eq_true, ite_false]
          apply findSplit_of_none; intro pref; rw [hChk pref]
          unfold checkSimdLdSt1MultiInsn; cases rn with
          | sp | xzr => rfl
          | gpr idx =>
              dsimp only; split
              · simp [hG]
              · rfl
      | true =>
          simp only [ite_true]
          have hN : nregs = 1 ∨ nregs = 2 ∨ nregs = 3 ∨ nregs = 4 := by
            simp only [Bool.or_eq_true, beq_iff_eq] at hG
            rcases hG with ((rfl | rfl) | rfl) | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
          apply findSplit_of_exactLenOn lm cc pc _ st _ _ ops (fun pref _ _ => hChk pref)
          intro pref _ st' _ hC; unfold checkSimdLdSt1MultiInsn at hC
          cases rn with
          | sp | xzr => cases hC
          | gpr idx =>
              dsimp only at hC; split at hC
              · cases hLk : st.locMap.lookup _ with
                | none => rw [hLk] at hC; cases hC
                | some ea =>
                    rw [hLk] at hC; dsimp only at hC; cases isLoad with
                    | true =>
                        simp only [ite_true] at hC
                        cases hSt : stripSimdStructOpsPrefix pref _ with
                        | none => rw [hSt] at hC; cases hC
                        | some rest =>
                            rw [hSt] at hC; dsimp only at hC
                            cases hW : simdStructWriteVRegs cc st vt _ _ with
                            | none => rw [hW] at hC; cases hC
                            | some lm1 =>
                                rw [hW] at hC
                                have hs := stripSimdStructOpsPrefix_len hSt
                                have hp := checkSimdStructPostIdx_len hC
                                simp [simdStructLoadNChunksOps_len q ea nregs hN, hp] at hs; omega
                    | false =>
                        simp only [Bool.false_eq_true, ite_false] at hC
                        cases hV : simdStructLookupVRegs st.locMap vt nregs with
                        | none => rw [hV] at hC; cases hC
                        | some vv =>
                            rw [hV] at hC; dsimp only at hC
                            cases hSt : stripSimdStructOpsPrefix pref _ with
                            | none => rw [hSt] at hC; cases hC
                            | some rest =>
                                rw [hSt] at hC
                                have hs := stripSimdStructOpsPrefix_len hSt
                                have hp := checkSimdStructPostIdx_len hC
                                have hvl := simdStructLookupVRegs_len hV
                                have hst := simdStructStoreNChunksOps_len q ea 0 vv (by rw [hvl]; exact hN)
                                rw [hvl] at hst; simp [hst, hp] at hs; omega
              · cases hC
  | simdLdStMulti isLoad q size selem rn postIdx rm vt =>
      exact findSplitFast_eq_simdLdStMulti lm cc pc isLoad q size selem rn postIdx rm vt st ops
  | simdImmShift q op immh immb opc rn rd =>
      exact findSplitFast_eq_simdImmShift lm cc pc q op immh immb opc rn rd st ops
  | simdInsDup q op imm5 imm4 rn rd =>
      exact findSplitFast_eq_simdInsDup lm cc pc q op imm5 imm4 rn rd st ops
  | _ =>
      first
      | (symm; apply findSplit_of_none; intro pref
         cases pref with | nil => rfl | cons _ r => cases r <;> rfl)
      | (symm; apply findSplit_of_island; intro pref
         refine checkArm64Insn_eq_island_of_fallback lm cc pc _ st pref ?_ ?_ ?_ ?_ <;> rfl)

end ProofLib.Arm64.V4

end
