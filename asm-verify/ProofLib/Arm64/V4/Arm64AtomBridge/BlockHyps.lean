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
# `Arm64AtomBridge.BlockHyps`

Internal `BlockInsnsGoal`, `BlockInsnsSlowProp`, `BlockInsnsHyps`, and call-unwind reclaim helper.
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

abbrev BlockInsnsGoal
    (tpidrMode : Option Dfrac) (svcNoTpidr : Bool)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints)
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (envCtx : Arm64EnvCtx) (tp : BitVec 64) (rb0 : MachineRegs) (cap : Nat)
    (blkId : BlockId) (term : Term)
    (post tailPost : List Val → SepProp)
    (jump : BlockId → List Val → SepProp) (cont : BitVec 64 → SepProp)
    (curOff : Nat) (st : Arm64StepState) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int)) (remOps : List Op)
    (fs : FrameState Arm64Loc) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
    (s : _root_.Arm64.State) : Prop :=
  (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
    L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
      st.locMap st.savedMap st.retState env tr s ∗
    (StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
      frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks) ∗
    freeSlotsRes rb0.sp freeSlots ∗
    d64SpillsRes fs d64Spills ∗
    tpidrOpt tpidrMode tp ∗
    wpOps (arm64V4ArchOpt svcNoTpidr) .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
      remOps env (fun env' =>
        wpTerm (arm64V4ArchOpt svcNoTpidr) .erased envCtx blkId jump post tailPost term env')) ⊢
  WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 curOff) cont

abbrev BlockInsnsSlowPropAt (offPred : Nat → Prop)
    (tpidrMode : Option Dfrac) (exactPres : Bool) (svcNoTpidr : Bool) (trackSlots : Bool)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn)
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (envCtx : Arm64EnvCtx) (tp : BitVec 64) (rb0 : MachineRegs) (cap : Nat)
    (ab : AllocaId → BitVec 64) (blkId : BlockId) (blkOps : List Op) (term : Term)
    (post tailPost : List Val → SepProp)
    (jump : BlockId → List Val → SepProp) (cont : BitVec 64 → SepProp)
    (count : Nat) : Prop :=
  ∀ (curOff : Nat) (st : Arm64StepState) (freeSlots : List Int)
    (d64Spills : List (Arm64Loc × Int)) (remOps : List Op)
    (fs : FrameState Arm64Loc) (env : List Val) (tr : List (AsmCore.Effect RegWidth))
    (s : _root_.Arm64.State),
    FsCompatOpt exactPres rb0 ab fs →
    SlotPermInv trackSlots hints st.savedMap st.retState freeSlots d64Spills →
    (∀ o ∈ remOps, o ∈ blkOps) →
    (∀ i < count, isLiveAtomOffset hints (curOff + i * 4)) →
    (exactPres = true → ∀ i < count, (relocSiteAt atom.relocs (curOff + i * 4)).isNone = true →
      match _root_.Arm64.decode (word32OfBytesLE atom.bytes (curOff + i * 4)) with
      | some (.ldrSimd .D64 vt _) => !arm64IsD8To15 vt = true
      | some (.ldpSimd .D64 vt1 vt2 _) => (!arm64IsD8To15 vt1 || !arm64IsD8To15 vt2) = true
      | _ => True) →
    checkArm64AtomBlockInsnsSlow atom ccTable cc hints (mcfgOfBase 0#64 fn.entry hints.blocks)
      (frameChunksInitSlots hints.frameBaseOff hints.chunks) term
      count curOff st freeSlots d64Spills remOps = true →
    (tpidrMode = none →
      checkAtomNoMrsTpidrBlockInsnsSlow atom count curOff = true ∨
      remOps.all (fun op => !opUsesTlsBase op) = true) →
    (svcNoTpidr = true ∨
      tpidrMode = some .discarded ∨
      (tpidrMode = none ∧ checkAtomNoTpidrBlockInsnsSlow atom count curOff = true) ∨
      remOps.all (fun op => !opUsesSyscall op) = true) →
    (hOff : offPred curOff := by first | trivial | omega) →
    BlockInsnsGoal tpidrMode svcNoTpidr atom pl ctx cc hints onExit envCtx tp rb0 cap blkId term
      post tailPost jump cont curOff st freeSlots d64Spills remOps fs env tr s

/-- Any instruction accepted by `checkArm64StxrInsn` emits an `Op.storeExcl` op. -/
theorem checkArm64StxrInsn_hasStoreExcl {lm : LeakModel} {cc : CallConv Arm64Loc}
    {insn : Instr} {st st' : Arm64StepState} {ops : List Op}
    (h : checkArm64StxrInsn lm cc insn st ops = some st') :
    ∃ o ∈ ops, opHasStoreExcl o = true := by
  cases insn with
  | stxr sz rel rs rn rt =>
      dsimp only [checkArm64StxrInsn] at h
      rcases hB : lookupRegOps st.locMap rn with _ | ⟨bOps, kb, bVar⟩
      · rw [hB] at h; cases h
      · rw [hB] at h; dsimp only at h
        cases hV : lookupRegOps
            (LocMap.shift st.locMap (kb + (baseSpOps rn bVar).2.1 + natAlignAssertPushed sz)) rt with
        | none => rw [hV] at h; cases h
        | some p =>
            rcases p with ⟨vOps, kv, vVar⟩
            rw [hV] at h; dsimp only at h
            cases hEq : arm64OpsEq ops _
            · rw [hEq] at h; simp at h
            · have hOps := (arm64OpsEq_iff _ _).mp hEq
              rw [hOps]
              let spInfo := baseSpOps rn bVar
              let ka := natAlignAssertPushed sz
              let ti := strTruncInfo sz (spInfo.2.2 + ka) vVar kv
              exact ⟨.storeExcl (arm64MemWidthToMemW sz) (if rel then .release else .relaxed)
                ti.2.2.2 ti.2.2.1, by simp [spInfo, ka, ti], rfl⟩
  | _ => simp [checkArm64StxrInsn] at h

theorem opsHaveStoreExcl_false_mem :
    ∀ {ops : List Op}, opsHaveStoreExcl ops = false → ∀ o ∈ ops, opHasStoreExcl o = false
  | [], _, _, ho => by cases ho
  | op :: rest, hB, o, ho => by
      simp only [opsHaveStoreExcl, Bool.or_eq_false_iff] at hB
      rcases List.mem_cons.mp ho with rfl | hMem
      · exact hB.1
      · exact opsHaveStoreExcl_false_mem hB.2 o hMem

theorem blkNoStoreExcl_of_fnHasNoStoreExcl {fn : V4Fn} {blk : V4Block}
    (hFn : fnHasNoStoreExcl fn = true) (hBlk : blk ∈ fn.blocks) :
    ∀ o ∈ blk.ops, opHasStoreExcl o = false := by
  have hB : opsHaveStoreExcl blk.ops = false := by
    have h1 := List.all_eq_true.mp hFn blk hBlk
    simpa using h1
  exact opsHaveStoreExcl_false_mem hB

abbrev BlockInsnsSlowProp := BlockInsnsSlowPropAt (fun _ => True)

structure BlockInsnsHyps
    (tpidrMode : Option Dfrac) (exactPres : Bool) (outerFlavor : AbiFlavor) (trackSlots : Bool)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn)
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (onUnwind : BitVec 64 → SepProp)
    (envCtx : Arm64EnvCtx) (tp : BitVec 64) (rb0 : MachineRegs) (cap maxCalleeStack : Nat)
    (calleeStack tailAllocStack : Arm64AtomCalleeDesc → Nat)
    (indCalleeStack : Arm64IndCallDesc → Nat)
    (indCalleeExtStack tailAllocIndStack : Arm64IndCalleeDesc → Nat)
    (ab : AllocaId → BitVec 64) (blkId : BlockId) (blkOps : List Op) (term : Term)
    (post tailPost : List Val → SepProp)
    (jump : BlockId → List Val → SepProp) (cont : BitVec 64 → SepProp) : Prop where
  hBlkMem : ∃ b ∈ fn.blocks, b.ops = blkOps ∧ b.term = term
  hAlignAtom : Nat.max atom.align 4 % 4 = 0
  hFrameMod : hints.frameSize % 16 = 0
  hSp0Al : rb0.sp.toNat % 16 = 0
  hRedSp : hints.frameSize + hints.redZoneBytes ≤ rb0.sp.toNat
  hGoOuter : hints.goFpRedZone = true → outerFlavor = .goInternal
  hAb0 : ab 0 = rb0.sp + intToBv64 (frameChunksLocalBaseOffAt hints.frameBaseOff hints.chunks)
  hCap : hints.frameSize + maxCalleeStack ≤ cap
  hStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.maxCalleeStack → calleeStack d ≤ maxCalleeStack
  hTailStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      calleeStack d ≤ hints.frameSize + maxCalleeStack
  hTailAllocStackLe : ∀ d ∈ hints.tailAllocCallees, tailAllocStack d ≤ hints.frameSize + maxCalleeStack
  hIndStackLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.maxCalleeStack →
      indCalleeStack d ≤ maxCalleeStack
  hTailIndStackLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      indCalleeStack d ≤ hints.frameSize + maxCalleeStack
  hIndExtStackLe : ∀ d ∈ hints.indCalleesExt, indCalleeExtStack d ≤ maxCalleeStack
  hIndExtTailStackLe : ∀ d ∈ hints.indCalleesExt, indCalleeExtStack d ≤ hints.frameSize + maxCalleeStack
  hTailAllocIndStackLe : ∀ d ∈ hints.tailAllocIndCallees,
      tailAllocIndStack d ≤ hints.frameSize + maxCalleeStack
  hPres : exactPres = false → PreservedSubFor outerFlavor cc
  hExact : exactPres = true →
      hints.callees = [] ∧ hints.indCalls = [] ∧ hints.indCallees = [] ∧
      hints.tailAllocCallees = [] ∧ hints.indCalleesExt = [] ∧ hints.tailAllocIndCallees = [] ∧
      atomHasNoD64Spill atom hints = true
  hChunksAlloc : checkFrameChunksAllocasAux 0 hints.chunks fn.allocas = true
  hReclaim : (StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
        allocaRes fn.allocas ab ∗
        frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks ∗
        freeSlotsRes rb0.sp (frameChunksInitSlots hints.frameBaseOff hints.chunks)) =
      StackBelow (hints.stackEntryBase rb0.sp) cap
  hTopSplit : hints.goFpRedZone = false →
      let topBytes := frameChunksTopNonAllocaBytes hints.chunks
      topBytes ≤ rb0.sp.toNat ∧ topBytes ≤ 2 ^ 64 ∧
      ∃ R : SepProp,
        (frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks ∗
          freeSlotsRes rb0.sp (frameChunksInitSlots hints.frameBaseOff hints.chunks)) =
        (R ∗ ptsToUninit (rb0.sp - BitVec.ofNat 64 topBytes) topBytes)
  hCode : ctx ⊢ CodeAtomLoaded atom pl
  hVen : exactPres = false → ctx ⊢ AtomLiveVeneersLoaded atom hints pl
  hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend
  hSyms : ∀ desc ∈ hints.syms, envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend
  hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target)
  hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target)
  hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64
  hCalls : hints.goFpRedZone = false →
      ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      (∃ b ∈ fn.blocks, ∃ argVars, Op.call desc.sym desc.ccId argVars ∈ b.ops) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
        (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpecAtSp sig (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec))
  hGoCalls : hints.goFpRedZone = true →
      ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (spec : V4CallSpec SepProp),
      (∃ b ∈ fn.blocks, ∃ argVars, Op.call desc.sym desc.ccId argVars ∈ b.ops) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      desc.flavor = .goInternal →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      GoAbiCallOk onExit (pl.resolveTarget desc.target desc.addend) ctx
        (V4CallSpec.toAbiSpecAtSp calleeCc (calleeStack desc) (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec)
  hIndCalls : hints.goFpRedZone = false →
      ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
          targetPc
          (if desc.isTail then V4CallSpec.toCallSpec sig spec
           else V4CallSpec.toCallSpecAtSp sig (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec))
  hGoIndCalls : hints.goFpRedZone = true →
      ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      desc.flavor = .goInternal →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ indStack : Nat,
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        GoAbiCallOk onExit targetPc ctx
          (V4CallSpec.toAbiSpecAtSp calleeCc indStack (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec)
  hCallsInd : hints.goFpRedZone = false →
      ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
        fnPtr (V4CallSpec.toCallSpec sig spec)
  hGoCallsInd : hints.goFpRedZone = true →
      ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      desc.flavor = .goInternal →
      envCtx.callsInd fnPtr desc.ccId spec →
      GoAbiCallOk onExit fnPtr ctx
        (V4CallSpec.toAbiSpecAtSp calleeCc (indCalleeStack desc) (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec)
  hCallsIndExt : hints.goFpRedZone = false →
      ∀ (desc : Arm64IndCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalleesExt →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeExtStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
        fnPtr (V4CallSpec.toCallSpec sig spec)
  hGoCallsIndExt : hints.goFpRedZone = true →
      ∀ (desc : Arm64IndCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalleesExt →
      ccTable.lookup desc.ccId = some calleeCc →
      desc.flavor = .goInternal →
      envCtx.callsInd fnPtr desc.ccId spec →
      GoAbiCallOk onExit fnPtr ctx
        (V4CallSpec.toAbiSpecAtSp calleeCc (indCalleeExtStack desc) (rb0.sp - BitVec.ofNat 64 hints.frameSize) spec)
  hTailAllocIndCalls : hints.goFpRedZone = false →
      ∀ (desc : Arm64IndCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.tailAllocIndCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (tailAllocIndStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ∃ realSpec : V4CallSpec SepProp,
        (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ realSpec.pre args)) ∧
        (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
        (ctx ⊢ AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, onUnwind⟩ fnPtr (V4CallSpec.toCallSpec sig realSpec))
  hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16)
  hTailStackNoAlloc : hints.goFpRedZone = false →
      hints.chunks.any (fun | .localAlloca _ _ => true | _ => false) = false →
      ((StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
        frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks) ∗
        freeSlotsRes rb0.sp (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)) =
      StackBelow rb0.sp cap
  hTailPostNoAlloc : exactPres = false → hints.goFpRedZone = false → ∀ (pc' : BitVec 64) (rb2 : MachineRegs),
      hints.chunks.any (fun | .localAlloca _ _ => true | _ => false) = false →
      pc' = rb0.x30 → CalleeSavedPreservedFor outerFlavor rb0 rb2 →
      (regsOwn rb2 ∗ StackBelow rb0.sp cap ∗
        tailPost (readCallConvRets cc rb2) ∗ tpidrOpt tpidrMode tp) ⊢ cont pc'
  hTailPostAlloc : exactPres = false → hints.goFpRedZone = false → ∀ (pc' : BitVec 64) (rb2 : MachineRegs),
      hints.tailAllocIndCallees ≠ [] →
      pc' = rb0.x30 → CalleeSavedPreservedFor outerFlavor rb0 rb2 →
      (regsOwn rb2 ∗ StackBelow rb0.sp cap ∗
        tailPost (readCallConvRets cc rb2) ∗ tpidrOpt tpidrMode tp) ⊢ cont pc'
  hTailMode : exactPres = false →
      ((hints.goFpRedZone = false →
        (frameChunksNoLocalAllocas hints.chunks = true ∨
         atom.relocs.all (fun r => r.kind != .jump26) = true ∨
         (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
         d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
           calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks))) ∧
       (hints.goFpRedZone = true → frameChunksNoLocalAllocas hints.chunks = false →
        ∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
          d.stackNeed = 0 → calleeStack d = 0) ∧
       (∀ d ∈ hints.tailAllocCallees, False) ∧
       (hints.goFpRedZone = false →
        ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
          (sig : CallSig) (spec : V4CallSpec SepProp),
        (∃ argVars, term = .tailCall desc.sym desc.ccId argVars) →
        desc ∈ hints.callees →
        ccTable.lookup desc.ccId = some calleeCc →
        callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
        envCtx.calls desc.sym desc.ccId spec →
        pl.isUndefWeakTarget desc.target = false ∧
        (ctx ⊢ AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
          (pl.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig spec))) ∧
       (hints.goFpRedZone = true →
        ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
          (spec : V4CallSpec SepProp),
        (∃ argVars, term = .tailCall desc.sym desc.ccId argVars) →
        desc ∈ hints.callees →
        ccTable.lookup desc.ccId = some calleeCc →
        desc.flavor = .goInternal →
        envCtx.calls desc.sym desc.ccId spec →
        pl.isUndefWeakTarget desc.target = false ∧
        GoAbiCallOk onExit (pl.resolveTarget desc.target desc.addend) ctx
          (V4CallSpec.toAbiSpec calleeCc (calleeStack desc) spec)) ∧
       (∀ (pc' : BitVec 64) (rb' : MachineRegs),
        pc' = rb0.x30 → CalleeSavedPreservedFor outerFlavor rb0 rb' →
        (regsOwn rb' ∗
          StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
          frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks ∗
          freeSlotsRes rb0.sp (frameChunksInitSlots hints.frameBaseOff hints.chunks) ∗
          tailPost (readCallConvRets cc rb') ∗
          tpidrOpt tpidrMode tp) ⊢ cont pc')) ∨
      (hints.goFpRedZone = false ∧
       (∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
          (sig : CallSig) (spec : V4CallSpec SepProp),
        hints.tailAllocCallees.isEmpty = true →
        (∃ argVars, term = .tailCall desc.sym desc.ccId argVars) →
        desc ∈ hints.callees →
        ccTable.lookup desc.ccId = some calleeCc →
        callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
        envCtx.calls desc.sym desc.ccId spec →
        ∃ realSpec : V4CallSpec SepProp,
          (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ realSpec.pre args)) ∧
          (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
          pl.isUndefWeakTarget desc.target = false ∧
          (ctx ⊢ AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, onUnwind⟩ (pl.resolveTarget desc.target desc.addend)
            (V4CallSpec.toCallSpec sig realSpec))) ∧
       (∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
          (sig : CallSig) (spec : V4CallSpec SepProp),
        (∃ argVars, term = .tailCall desc.sym desc.ccId argVars) →
        desc ∈ hints.tailAllocCallees →
        ccTable.lookup desc.ccId = some calleeCc →
        callConvToCallSig? calleeCc (tailAllocStack desc) desc.flavor = some sig →
        envCtx.calls desc.sym desc.ccId spec →
        ∃ realSpec : V4CallSpec SepProp,
          (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ realSpec.pre args)) ∧
          (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
          pl.isUndefWeakTarget desc.target = false ∧
          (ctx ⊢ AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, onUnwind⟩ (pl.resolveTarget desc.target desc.addend)
            (V4CallSpec.toCallSpec sig realSpec))) ∧
       (∀ (pc' : BitVec 64) (rb2 : MachineRegs),
        pc' = rb0.x30 → CalleeSavedPreservedFor outerFlavor rb0 rb2 →
        (regsOwn rb2 ∗ StackBelow rb0.sp cap ∗
          tailPost (readCallConvRets cc rb2) ∗ tpidrOpt tpidrMode tp) ⊢ cont pc'))
  hExit : ∀ (fs : FrameState Arm64Loc) (pc' : BitVec 64),
      FsCompatOpt exactPres rb0 ab fs →
      (L1ExitRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc fs post (fun _ => ⌜False⌝) pc' ∗
        (StackBelow (hints.stackRemBase rb0.sp) (cap - hints.frameSize) ∗
          frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks) ∗
        freeSlotsRes rb0.sp (frameChunksInitSlots hints.frameBaseOff hints.chunks) ∗
        tpidrOpt tpidrMode tp) ⊢
      cont pc'
  hNoSlot : trackSlots = true → cc.callerReturnSlot = false
  hContBupd : trackSlots = true → ∀ pc', (|==> cont pc') ⊢ cont pc'
  hUnwindExit : trackSlots = true → ∀ pc',
      (StackBelow (hints.stackEntryBase rb0.sp) cap ∗ onUnwind pc' ∗ tpidrOpt tpidrMode tp) ⊢ cont pc'
  hUnwindFalse : trackSlots = false → ∀ pc', onUnwind pc' ⊢ ⌜False⌝
  hCpu : hints.reqCpu ≠ .baseline →
      ctx ⊢ AtomSep.cpuProp (fun c => AtomSep.cpuProfileSupports hints.reqCpu c = true) :=
    by exact fun h => absurd rfl h

theorem blockInsns_callUnwind_reclaim
    {tpidrMode : Option Dfrac} {exactPres : Bool} {outerFlavor : AbiFlavor} {trackSlots : Bool}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp}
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
    (H : BlockInsnsHyps tpidrMode exactPres outerFlavor trackSlots atom pl ctx ccTable cc hints fn
      onExit onUnwind envCtx tp rb0 cap maxCalleeStack calleeStack tailAllocStack
      indCalleeStack indCalleeExtStack tailAllocIndStack ab blkId blkOps term post tailPost jump cont)
    {st : Arm64StepState} {freeSlots : List Int} {d64Spills : List (Arm64Loc × Int)}
    {fs : FrameState Arm64Loc} {s : _root_.Arm64.State}
    (hCompat : FsCompatOpt exactPres rb0 ab fs)
    (hSlots : SlotPermInv trackSlots hints st.savedMap st.retState freeSlots d64Spills)
    (hNG : hints.goFpRedZone = false) (pc' : BitVec 64) :
    (StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
      v4CallUnwind fn.allocas ab onUnwind pc' ∗
      PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s ∗
      retAddrRes (arm64L0MachineOpt false) cc (fs.withSpOffset st.spOffset) st.retState s ∗
      arm64TpidrOwnOpt false tp ∗
      (frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks ∗
        freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp)) ⊢
    cont pc' := by
  rw [v4CallUnwind_eq]
  cases trackSlots with
  | false =>
      have hF := H.hUnwindFalse rfl pc'
      refine Entails.trans (Q := onUnwind pc' ∗ _) (by sep_perm) ?_
      exact Entails.trans (sepConj_mono_left _ hF) (pure_sepConj_elim_left False.elim)
  | true =>
      have hNoRet := H.hNoSlot rfl
      have hPerm := hSlots rfl
      have hEntrySp : fs.entrySp = rb0.sp := fsCompatOpt_entrySp hCompat
      have hRecSlots := occupiedSlots_reclaim (useTpidr := false) (cc := cc)
        (fs := fs) (spOff := st.spOffset) (s := s) hNoRet hPerm
      rw [hEntrySp] at hRecSlots
      refine Entails.trans ?_ (H.hContBupd rfl pc')
      refine Entails.trans
        (Q := (PreservedMap.interp (arm64L0MachineOpt false) (fs.withSpOffset st.spOffset) st.savedMap s ∗
            retAddrRes (arm64L0MachineOpt false) cc (fs.withSpOffset st.spOffset) st.retState s ∗
            freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills) ∗
          (StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
            allocaRes fn.allocas ab ∗
            frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks ∗
            onUnwind pc' ∗ tpidrOpt tpidrMode tp))
        (by simp only [arm64TpidrOwnOpt]; sep_perm) ?_
      refine Entails.trans (sepConj_mono_left _ hRecSlots) ?_
      refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
      have hEntryBase : hints.stackEntryBase rb0.sp = rb0.sp := by
        simp [Arm64AtomHints.stackEntryBase, hNG]
      have hRec : (StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
          allocaRes fn.allocas ab ∗
          frameChunksPadRes rb0.sp hints.frameBaseOff hints.chunks ∗
          freeSlotsRes rb0.sp (frameChunksInitSlots hints.frameBaseOff hints.chunks)) =
          StackBelow rb0.sp cap := by
        simpa [Arm64AtomHints.stackRemBase, hEntryBase] using H.hReclaim
      have hU := H.hUnwindExit rfl pc'
      rw [hEntryBase] at hU
      refine Entails.trans ?_ hU
      rw [← hRec]; sep_perm

theorem blockInsns_nextPc (base : BitVec 64) (curOff d : Nat) :
    (base + BitVec.ofNat 64 curOff) + BitVec.ofNat 64 d = base + BitVec.ofNat 64 (curOff + d) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]

theorem blockInsns_liveShift {hints : Arm64AtomHints} {curOff m k n : Nat}
    (hkm : m + k ≤ n) (hLive : ∀ i < n, isLiveAtomOffset hints (curOff + i * 4)) :
    ∀ i < m, isLiveAtomOffset hints (curOff + k * 4 + i * 4) := fun i hi => by
  have hEq : curOff + k * 4 + i * 4 = curOff + (i + k) * 4 := by omega
  rw [hEq]; exact hLive (i + k) (by omega)

theorem blockInsns_noD64Shift {atom : CodeAtom} {exactPres : Bool} {curOff m k n : Nat}
    (hkm : m + k ≤ n)
    (hNoD64 : exactPres = true → ∀ i < n, (relocSiteAt atom.relocs (curOff + i * 4)).isNone = true →
      match _root_.Arm64.decode (word32OfBytesLE atom.bytes (curOff + i * 4)) with
      | some (.ldrSimd .D64 vt _) => !arm64IsD8To15 vt = true
      | some (.ldpSimd .D64 vt1 vt2 _) => (!arm64IsD8To15 vt1 || !arm64IsD8To15 vt2) = true
      | _ => True) :
    exactPres = true → ∀ i < m, (relocSiteAt atom.relocs (curOff + k * 4 + i * 4)).isNone = true →
      match _root_.Arm64.decode (word32OfBytesLE atom.bytes (curOff + k * 4 + i * 4)) with
      | some (.ldrSimd .D64 vt _) => !arm64IsD8To15 vt = true
      | some (.ldpSimd .D64 vt1 vt2 _) => (!arm64IsD8To15 vt1 || !arm64IsD8To15 vt2) = true
      | _ => True := fun hEx i hi => by
  have hEq : curOff + k * 4 + i * 4 = curOff + (i + k) * 4 := by omega
  rw [hEq]; exact hNoD64 hEx (i + k) (by omega)

private theorem cacheLineSize_eq_of_beq {a b : AsmCore.CacheLineSize} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem sveVl_eq_of_beq {a b : _root_.Arm64.SveVl} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem cpuProfile_eq_of_beq {a b : _root_.Arm64.CpuProfile} (h : (a == b) = true) : a = b := by
  change _root_.Arm64.instBEqCpuProfile.beq a b = true at h
  cases a; cases b
  simp only [_root_.Arm64.instBEqCpuProfile.beq, Bool.and_eq_true] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25⟩
  have h1' := cacheLineSize_eq_of_beq h1
  have h2' := cacheLineSize_eq_of_beq h2
  have h25' := sveVl_eq_of_beq h25
  simp only [beq_iff_eq] at h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24
  subst_vars; rfl

end -- public section

end ProofLib.Arm64.V4
