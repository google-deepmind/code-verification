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
public import ProofLib.Arm64.V4.Arm64AtomBridge.BlockSound

import ProofLib.Arm64.BV.Decode
import ProofLib.Core.V4.L1.Prologue
import ProofLib.Core.V4.WP.Algebra
import ProofLib.Arm64.Effects.Hoare
import ProofLib.Core.IPM.Dsl
import ProofLib.Arm64.Logic.World
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.V4.Arm64AtomBridge.FastBlockEq
import ProofLib.Arm64.V4.Arm64AtomBridge.StepBase
import ProofLib.Arm64.V4.Arm64AtomBridge.BlockHyps
import ProofLib.Arm64.V4.Arm64AtomBridge.StepCalls
import ProofLib.Arm64.V4.Arm64AtomBridge.StepD64Mixed
import ProofLib.Arm64.V4.Arm64AtomBridge.StepReloc
import ProofLib.Arm64.V4.Arm64AtomBridge.StepTailStandalone

/-!
# `Arm64AtomBridge.MonLlsc`

Monitor-tracked LL/SC (`wpFnTermM`) cyclic soundness predicates, backward-dataflow monitor
checkers (`opsNeedMon`, `blockNeedsMon*`, `checkArm64AtomLlscBlocks`), and whole-atom soundness
bridges for AArch64 atoms containing `STXR`/`STLXR`.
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

/-! ### Monitor-Tracked LL/SC (`wpFnTermM`) Soundness Predicates & Atom Bridge -/

/-- Monitor-tracked cyclic total-correctness soundness certificate (`wpFnTermM`) with an
    explicit alloca-layout predicate `abPred` and `tpidrOwn .discarded tp` ownership. -/
@[expose] def Arm64AbiLowerSoundTermMonTpidrWith (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (entry : BitVec 64) (ctx : SepProp)
    (envCtx : Arm64EnvCtx) (cc : CallConv Arm64Loc) (stackNeed : Nat) (flavor : AbiFlavor)
    (abPred : (AllocaId → BitVec 64) → Prop) (fn : V4Fn) : Prop :=
  ∀ (tp : BitVec 64) (rb : MachineRegs)
    (cap : Nat) (post tailPost : List Val → SepProp),
    rb.sp.toNat % 16 = 0 → stackNeed ≤ cap →
    ∃ ab : AllocaId → BitVec 64,
      abPred ab ∧
      Reaches onExit entry
        ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (allocaRes fn.allocas ab -∗
            uninitBupd arm64V4Arch.logic
              (wpFnTermM arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
                (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                (fun out _ => onExit out) (readCallConvArgs cc rb)))) ∗
          tpidrOwn .discarded tp)
        (fun pc' => (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∗
          tpidrOwn .discarded tp)

/-- Monitor-tracked cyclic total-correctness soundness certificate (`wpFnTermM`) with
    `tpidrOwn .discarded tp` ownership. -/
@[expose] def Arm64AbiLowerSoundTermMonTpidr (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (entry : BitVec 64) (ctx : SepProp)
    (envCtx : Arm64EnvCtx) (cc : CallConv Arm64Loc) (stackNeed : Nat) (flavor : AbiFlavor)
    (fn : V4Fn) : Prop :=
  ∀ (tp : BitVec 64) (rb : MachineRegs)
    (cap : Nat) (post tailPost : List Val → SepProp),
    rb.sp.toNat % 16 = 0 → stackNeed ≤ cap →
    ∃ ab : AllocaId → BitVec 64,
      Reaches onExit entry
        ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (allocaRes fn.allocas ab -∗
            uninitBupd arm64V4Arch.logic
              (wpFnTermM arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
                (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                (fun out _ => onExit out) (readCallConvArgs cc rb)))) ∗
          tpidrOwn .discarded tp)
        (fun pc' => (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∗
          tpidrOwn .discarded tp)

/-- Forget the pure alloca-layout predicate from `Arm64AbiLowerSoundTermMonTpidrWith`. -/
theorem Arm64AbiLowerSoundTermMonTpidrWith.forget
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (h : Arm64AbiLowerSoundTermMonTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn) :
    Arm64AbiLowerSoundTermMonTpidr onExit entry ctx envCtx cc stackNeed flavor fn := by
  intro tp rb cap post tailPost hsp hcap
  obtain ⟨ab, _, hReach⟩ := h tp rb cap post tailPost hsp hcap
  exact ⟨ab, hReach⟩

/-- Monitor-tracked cyclic total-correctness soundness certificate (`wpFnTermM`) with an
    explicit alloca-layout predicate `abPred` and ZERO `tpidrOwn` ownership obligations. -/
@[expose] def Arm64AbiLowerSoundTermMonNoTpidrWith (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (entry : BitVec 64) (ctx : SepProp)
    (envCtx : Arm64EnvCtx) (cc : CallConv Arm64Loc) (stackNeed : Nat) (flavor : AbiFlavor)
    (abPred : (AllocaId → BitVec 64) → Prop) (fn : V4Fn) : Prop :=
  ∀ (tp : BitVec 64) (rb : MachineRegs)
    (cap : Nat) (post tailPost : List Val → SepProp),
    rb.sp.toNat % 16 = 0 → stackNeed ≤ cap →
    ∃ ab : AllocaId → BitVec 64,
      abPred ab ∧
      Reaches onExit entry
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (allocaRes fn.allocas ab -∗
            uninitBupd arm64V4Arch.logic
              (wpFnTermM arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
                (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                (fun out _ => onExit out) (readCallConvArgs cc rb))))
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb')))

/-- Monitor-tracked cyclic total-correctness soundness certificate (`wpFnTermM`) with
    ZERO `tpidrOwn` ownership obligations. -/
@[expose] def Arm64AbiLowerSoundTermMonNoTpidr (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (entry : BitVec 64) (ctx : SepProp)
    (envCtx : Arm64EnvCtx) (cc : CallConv Arm64Loc) (stackNeed : Nat) (flavor : AbiFlavor)
    (fn : V4Fn) : Prop :=
  ∀ (tp : BitVec 64) (rb : MachineRegs)
    (cap : Nat) (post tailPost : List Val → SepProp),
    rb.sp.toNat % 16 = 0 → stackNeed ≤ cap →
    ∃ ab : AllocaId → BitVec 64,
      Reaches onExit entry
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (allocaRes fn.allocas ab -∗
            uninitBupd arm64V4Arch.logic
              (wpFnTermM arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
                (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                (fun out _ => onExit out) (readCallConvArgs cc rb))))
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb')))

/-- Forget the pure alloca-layout predicate from `Arm64AbiLowerSoundTermMonNoTpidrWith`. -/
theorem Arm64AbiLowerSoundTermMonNoTpidrWith.forget
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (h : Arm64AbiLowerSoundTermMonNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn) :
    Arm64AbiLowerSoundTermMonNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn := by
  intro tp rb cap post tailPost hsp hcap
  obtain ⟨ab, _, hReach⟩ := h tp rb cap post tailPost hsp hcap
  exact ⟨ab, hReach⟩

/-- Upgrade `Arm64AbiLowerSoundTermMonNoTpidrWith` to `Arm64AbiLowerSoundTermMonTpidrWith`
    by framing `tpidrOwn .discarded tp`. -/
theorem Arm64AbiLowerSoundTermMonNoTpidrWith.to_tpidr
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (h : Arm64AbiLowerSoundTermMonNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn) :
    Arm64AbiLowerSoundTermMonTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn := by
  intro tp rb cap post tailPost hsp hcap
  obtain ⟨ab, hPred, hReach⟩ := h tp rb cap post tailPost hsp hcap
  exact ⟨ab, hPred, Reaches.frame (tpidrOwn .discarded tp) hReach⟩

/-- Upgrade `Arm64AbiLowerSoundTermMonNoTpidr` to `Arm64AbiLowerSoundTermMonTpidr`. -/
theorem Arm64AbiLowerSoundTermMonNoTpidr.to_tpidr
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn}
    (h : Arm64AbiLowerSoundTermMonNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn) :
    Arm64AbiLowerSoundTermMonTpidr onExit entry ctx envCtx cc stackNeed flavor fn := by
  intro tp rb cap post tailPost hsp hcap
  obtain ⟨ab, hReach⟩ := h tp rb cap post tailPost hsp hcap
  exact ⟨ab, Reaches.frame (tpidrOwn .discarded tp) hReach⟩

/-- Whether executing `ops` followed by a terminator requiring `afterNeeds` depends on
    the incoming exclusive-monitor bit `mon`. -/
@[expose] def opsNeedMon : List Op → Bool → Bool
  | [], afterNeeds => afterNeeds
  | op :: rest, afterNeeds =>
      match op with
      | .storeExcl _ _ _ _ => true
      | .loadExcl _ _ _ | .store _ _ _ | .storeAtm _ _ _ _ | .rmwAtm _ _ _ _ _ | .casAtm _ _ _ _ _ _
      | .call _ _ _ | .callInd _ _ _ | .syscall _ _ => false
      | _ => opsNeedMon rest afterNeeds

/-- One backward-dataflow iteration updating per-block monitor-requirement booleans. -/
@[expose] def blockNeedsMonStep (blocks : List V4Block) (needs : List Bool) : List Bool :=
  blocks.map fun blk =>
    opsNeedMon blk.ops ((termTargets blk.term).any fun tgt => needs[tgt]?.getD false)

/-- Iterated backward-dataflow fixpoint computing which blocks require an incoming armed monitor. -/
@[expose] def blockNeedsMonListAux (blocks : List V4Block) : Nat → List Bool → List Bool
  | 0, cur => cur
  | fuel + 1, cur =>
      let next := blockNeedsMonStep blocks cur
      if next == cur then cur else blockNeedsMonListAux blocks fuel next

/-- Per-block `Bool` list recording whether block `b` requires the incoming monitor bit. -/
@[expose] def blockNeedsMonList (fn : V4Fn) : List Bool :=
  blockNeedsMonListAux fn.blocks fn.blocks.length (List.replicate fn.blocks.length false)

/-- Lookup whether block `b` requires the incoming monitor bit to be preserved. -/
@[expose] def blockNeedsMon (fn : V4Fn) (b : BlockId) : Bool :=
  (blockNeedsMonList fn)[b]?.getD false

/-- Decidable check that `blockNeedsMon fn` is a backward post-fixpoint. -/
@[expose] def blockNeedsMonFixOk (fn : V4Fn) : Bool :=
  (fn.blocks.zipIdx 0).all fun (blk, b) =>
    if blockNeedsMon fn b then true
    else !opsNeedMon blk.ops ((termTargets blk.term).any (blockNeedsMon fn))

/-- Whether block `blk` can be lowered through the non-LL/SC block soundness theorem
    (no `storeExcl` in `blk.ops` and no successor requiring an armed monitor). -/
@[expose] def blockIsPlainMon (fn : V4Fn) (blk : V4Block) : Bool :=
  !opsHaveStoreExcl blk.ops && !(termTargets blk.term).any (blockNeedsMon fn)

/-- Decidable monitor-tracked block-body checker for LL/SC basic blocks. -/
@[expose] def checkArm64AtomBlockInsnsMon (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (mcfg0 : MachCFG Instr) (initFreeSlots : List Int)
    (term : Term) (freeSlots : List Int) (d64Spills : List (Arm64Loc × Int)) :
    Nat → Nat → Arm64StepState → List Op → Bool
  | 0, curOff, st, remOps =>
      checkArm64Fallthrough mcfg0
        (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD [])
        (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0)
        (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD [])
        (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg)
        (BitVec.ofNat 64 curOff) st remOps term &&
      checkTermFreeSlots hints.blocks initFreeSlots freeSlots term &&
      checkTermD64Spills hints.blocks d64Spills term
  | n + 1, curOff, st, remOps =>
      if !(relocSiteAt atom.relocs curOff).isNone then false
      else if !(decide (curOff % 4 = 0 ∧ curOff + 4 ≤ atom.bytes.length)) then false
      else
        match _root_.Arm64.decode (word32OfBytesLE atom.bytes curOff) with
        | none => false
        | some insn =>
            if (insn == .system false 0#16) || insnUsesTpidr insn then false
            else if n == 0 &&
                checkArm64Term cc mcfg0
                  (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD [])
                  (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0)
                  (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD [])
                  (fun b => (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg)
                  (BitVec.ofNat 64 curOff) insn st remOps term &&
                checkTermFreeSlots hints.blocks initFreeSlots freeSlots term &&
                checkTermD64Spills hints.blocks d64Spills term then
              true
            else if !insnPcIrrel insn || !AtomSep.instrSupportedBy hints.reqCpu insn then
              false
            else
              match findArm64InsnSplitMon .erased cc 0#64 insn st remOps with
              | none => false
              | some (st', _, ops2) =>
                  checkArm64AtomBlockInsnsMon atom cc hints mcfg0 initFreeSlots term
                    freeSlots d64Spills n (curOff + 4) st' ops2

/-- Check every non-plain (LL/SC) block in `(hints.blocks, fn.blocks)` under monitor tracking. -/
@[expose] def checkArm64AtomLlscBlocksAux (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (mcfg0 : MachCFG Instr)
    (initFreeSlots : List Int) : List Arm64AtomBlockHint → List V4Block → Bool
  | [], [] => true
  | h :: hs, blk :: bs =>
      (if blockIsPlainMon fn blk || h.dead then true
       else
         !h.stop &&
         let st0 : Arm64StepState :=
           { locMap := h.entryLocs, spOffset := h.spOff, savedMap := h.saved,
             retState := h.retState, spills := hints.spills }
         match checkArm64AtomUndefLocs cc h.undefLocs st0 blk.ops with
         | none => false
         | some (st1, ops1) =>
             checkArm64AtomBlockInsnsMon atom cc hints mcfg0 initFreeSlots blk.term
               h.freeSlots h.d64Spills h.insnsLen h.off st1 ops1) &&
      checkArm64AtomLlscBlocksAux atom cc hints fn mcfg0 initFreeSlots hs bs
  | _, _ => false

/-- Top-level decidable monitor-tracking checker for all LL/SC blocks of `fn` in `atom`. -/
@[expose] def checkArm64AtomLlscBlocks (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) : Bool :=
  match ccTable.lookup fn.cc with
  | none => false
  | some cc =>
      blockNeedsMonFixOk fn &&
      checkArm64AtomLlscBlocksAux atom cc hints fn
        (mcfgOfBase 0#64 fn.entry hints.blocks)
        (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
        hints.blocks fn.blocks

/-- Single-block checker for LL/SC-capable atoms: dead blocks require `ops = []` and `unreachable`,
    plain blocks (`blockIsPlainMon fn blk = true`) delegate to `checkArm64AtomBlock`, and LL/SC
    blocks delegate to monitor-tracked `checkArm64AtomBlockInsnsMon`. -/
@[expose] def checkArm64AtomLlscBlock (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (fn : V4Fn)
    (mcfg0 : MachCFG Instr) (initFreeSlots : List Int)
    (h : Arm64AtomBlockHint) (blk : V4Block) : Bool :=
  if h.dead then
    !h.stop && blk.ops.isEmpty && (match blk.term with | .unreachable => true | _ => false)
  else if blockIsPlainMon fn blk then
    checkArm64AtomBlock atom ccTable cc hints mcfg0 initFreeSlots h blk
  else
    !h.stop &&
    let st0 : Arm64StepState :=
      { locMap := h.entryLocs, spOffset := h.spOff, savedMap := h.saved,
        retState := h.retState, spills := hints.spills }
    match checkArm64AtomUndefLocs cc h.undefLocs st0 blk.ops with
    | none => false
    | some (st1, ops1) =>
        checkArm64AtomBlockInsnsMon atom cc hints mcfg0 initFreeSlots blk.term
          h.freeSlots h.d64Spills h.insnsLen h.off st1 ops1

/-- Zip-check all blocks `(h, blk)` of an LL/SC-capable atom via `checkArm64AtomLlscBlock`. -/
@[expose] def checkArm64AtomLlscAllBlocksAux (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (fn : V4Fn)
    (mcfg0 : MachCFG Instr) (initFreeSlots : List Int) :
    List Arm64AtomBlockHint → List V4Block → Bool
  | [], [] => true
  | h :: hs, blk :: bs =>
      checkArm64AtomLlscBlock atom ccTable cc hints fn mcfg0 initFreeSlots h blk &&
      checkArm64AtomLlscAllBlocksAux atom ccTable cc hints fn mcfg0 initFreeSlots hs bs
  | _, _ => false

/-- Sharded block-range checker for LL/SC-capable atoms over `[start, start + count)`. -/
@[expose] def checkArm64AtomLlscBlocksSlice (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (fn : V4Fn)
    (start count : Nat) : Bool :=
  checkArm64AtomLlscAllBlocksAux atom ccTable cc hints fn
    (mcfgOfBase 0#64 fn.entry hints.blocks)
    (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
    ((hints.blocks.drop start).take count)
    ((fn.blocks.drop start).take count)

/-- Whole-atom `decide +kernel`-reducible Cert 1 checker for LL/SC-capable `CodeAtom`s
    (atoms containing `STXR`/`STLXR`), allowing non-baseline `hints.reqCpu`. -/
@[expose] def checkArm64AtomLlscCpu (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) : Bool :=
  match ccTable.lookup fn.cc with
  | none => false
  | some cc =>
      let initFreeSlots := frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks
      let mcfg0 := mcfgOfBase 0#64 fn.entry hints.blocks
      checkArm64AtomHeaderForCpu atom cc hints fn &&
      blockNeedsMonFixOk fn &&
      checkArm64AtomLlscAllBlocksAux atom ccTable cc hints fn mcfg0 initFreeSlots hints.blocks fn.blocks

/-- Whole-atom `decide +kernel`-reducible Cert 1 checker for LL/SC-capable `CodeAtom`s
    (atoms containing `STXR`/`STLXR`). -/
@[expose] def checkArm64AtomLlsc (atom : CodeAtom) (ccTable : CallConvTable Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) : Bool :=
  match ccTable.lookup fn.cc with
  | none => false
  | some cc =>
      let initFreeSlots := frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks
      let mcfg0 := mcfgOfBase 0#64 fn.entry hints.blocks
      checkArm64AtomHeaderFor atom cc hints fn &&
      blockNeedsMonFixOk fn &&
      checkArm64AtomLlscAllBlocksAux atom ccTable cc hints fn mcfg0 initFreeSlots hints.blocks fn.blocks

theorem checkArm64AtomLlscAllBlocksAux_length_eq (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (mcfg0 : MachCFG Instr) (initFreeSlots : List Int) :
    ∀ (hs : List Arm64AtomBlockHint) (bs : List V4Block),
      checkArm64AtomLlscAllBlocksAux atom ccTable cc hints fn mcfg0 initFreeSlots hs bs = true →
      hs.length = bs.length
  | [], [], _ => rfl
  | _ :: hs, _ :: bs, h => by
      simp only [checkArm64AtomLlscAllBlocksAux, Bool.and_eq_true] at h
      simpa using congrArg Nat.succ
        (checkArm64AtomLlscAllBlocksAux_length_eq atom ccTable cc hints fn mcfg0 initFreeSlots hs bs h.2)
  | [], _ :: _, h => by simp [checkArm64AtomLlscAllBlocksAux] at h
  | _ :: _, [], h => by simp [checkArm64AtomLlscAllBlocksAux] at h

theorem checkArm64AtomLlscAllBlocksAux_append_true (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (mcfg0 : MachCFG Instr) (initFreeSlots : List Int)
    {hs1 hs2 : List Arm64AtomBlockHint} {bs1 bs2 : List V4Block}
    (h1 : checkArm64AtomLlscAllBlocksAux atom ccTable cc hints fn mcfg0 initFreeSlots hs1 bs1 = true)
    (h2 : checkArm64AtomLlscAllBlocksAux atom ccTable cc hints fn mcfg0 initFreeSlots hs2 bs2 = true) :
    checkArm64AtomLlscAllBlocksAux atom ccTable cc hints fn mcfg0 initFreeSlots (hs1 ++ hs2) (bs1 ++ bs2) = true := by
  induction hs1 generalizing bs1 with
  | nil =>
      cases bs1 with
      | nil => exact h2
      | cons _ _ => simp [checkArm64AtomLlscAllBlocksAux] at h1
  | cons h hs ih =>
      cases bs1 with
      | nil => simp [checkArm64AtomLlscAllBlocksAux] at h1
      | cons b bs =>
          simp only [List.cons_append, checkArm64AtomLlscAllBlocksAux, Bool.and_eq_true] at h1 ⊢
          exact ⟨h1.1, ih h1.2⟩

theorem checkArm64AtomLlscBlocksSlice_append (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (start m n : Nat)
    (h1 : checkArm64AtomLlscBlocksSlice atom ccTable cc hints fn start m = true)
    (h2 : checkArm64AtomLlscBlocksSlice atom ccTable cc hints fn (start + m) n = true) :
    checkArm64AtomLlscBlocksSlice atom ccTable cc hints fn start (m + n) = true := by
  have hTakeDrop : ∀ {α : Type} (xs : List α),
      (xs.drop start).take (m + n) = (xs.drop start).take m ++ (xs.drop (start + m)).take n := by
    intro α xs
    rw [List.take_add, List.drop_drop, Nat.add_comm]
  unfold checkArm64AtomLlscBlocksSlice at h1 h2 ⊢
  rw [hTakeDrop hints.blocks, hTakeDrop fn.blocks]
  exact checkArm64AtomLlscAllBlocksAux_append_true atom ccTable cc hints fn
    (mcfgOfBase 0#64 fn.entry hints.blocks)
    (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks) h1 h2

theorem checkArm64AtomLlsc_of_headerFor_and_blocksAux (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hHdr : checkArm64AtomHeaderFor atom cc hints fn = true)
    (hFix : blockNeedsMonFixOk fn = true)
    (hBlks : checkArm64AtomLlscAllBlocksAux atom ccTable cc hints fn
      (mcfgOfBase 0#64 fn.entry hints.blocks)
      (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
      hints.blocks fn.blocks = true) :
    checkArm64AtomLlsc atom ccTable hints fn = true := by
  simp only [checkArm64AtomLlsc, hcc, hHdr, hFix, hBlks, Bool.and_self]

theorem checkArm64AtomLlscCpu_of_headerFor_and_blocksAux (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hHdr : checkArm64AtomHeaderForCpu atom cc hints fn = true)
    (hFix : blockNeedsMonFixOk fn = true)
    (hBlks : checkArm64AtomLlscAllBlocksAux atom ccTable cc hints fn
      (mcfgOfBase 0#64 fn.entry hints.blocks)
      (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
      hints.blocks fn.blocks = true) :
    checkArm64AtomLlscCpu atom ccTable hints fn = true := by
  simp only [checkArm64AtomLlscCpu, hcc, hHdr, hFix, hBlks, Bool.and_self]

theorem checkArm64AtomLlscCpu_of_header_and_blocks (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hHdr : checkArm64AtomHeaderCpu atom ccTable hints fn = true)
    (hFix : blockNeedsMonFixOk fn = true)
    (hBlks : checkArm64AtomLlscBlocksSlice atom ccTable cc hints fn 0 hints.blocks.length = true) :
    checkArm64AtomLlscCpu atom ccTable hints fn = true := by
  unfold checkArm64AtomHeaderCpu at hHdr
  rw [hcc] at hHdr
  have hLen : hints.blocks.length = fn.blocks.length := by
    have h := hHdr
    unfold checkArm64AtomHeaderForCpu at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.2
  unfold checkArm64AtomLlscBlocksSlice at hBlks
  rw [List.drop_zero, List.drop_zero, List.take_length, hLen, List.take_length] at hBlks
  exact checkArm64AtomLlscCpu_of_headerFor_and_blocksAux atom ccTable cc hints fn hcc hHdr hFix hBlks

theorem checkArm64AtomLlsc_of_header_and_blocks (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hHdr : checkArm64AtomHeader atom ccTable hints fn = true)
    (hFix : blockNeedsMonFixOk fn = true)
    (hBlks : checkArm64AtomLlscBlocksSlice atom ccTable cc hints fn 0 hints.blocks.length = true) :
    checkArm64AtomLlsc atom ccTable hints fn = true := by
  unfold checkArm64AtomHeader at hHdr
  rw [hcc] at hHdr
  have hLen : hints.blocks.length = fn.blocks.length := by
    have h := hHdr
    unfold checkArm64AtomHeaderFor at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.2
  unfold checkArm64AtomLlscBlocksSlice at hBlks
  rw [List.drop_zero, List.drop_zero, List.take_length, hLen, List.take_length] at hBlks
  exact checkArm64AtomLlsc_of_headerFor_and_blocksAux atom ccTable cc hints fn hcc hHdr hFix hBlks

/-! ### Static Exclusive-Monitor Dominance Checker (`fnStaticMonOk`) -/

/-- Shift a static monitor specification `Option (VarId × MemW)` across `delta` pushed SSA values. -/
@[expose] def shiftMonSpec (delta : Nat) : Option (VarId × MemW) → Option (VarId × MemW)
  | none => none
  | some (v, w) => some (v + delta, w)

/-- Evaluate a static monitor specification `Option (VarId × MemW)` in an SSA environment `env`. -/
@[expose] def evalMonSpec (spec : Option (VarId × MemW)) (env : List Val) :
    Option (BitVec 64 × Nat) :=
  spec.map fun (v, w) => ((envGet env v).as64, w.bytes)

/-- Forward-propagate a static exclusive-monitor specification `mon : Option (VarId × MemW)` across
    `ops`, verifying that every `Op.storeExcl w _ addr _` executes with `mon = some (addr, w)`. -/
@[expose] def opsStaticMonCheck (mon : Option (VarId × MemW)) :
    List Op → Option (Option (VarId × MemW))
  | [] => some mon
  | op :: rest =>
      match op with
      | .loadExcl w _ addr => opsStaticMonCheck (some (addr + 1, w)) rest
      | .storeExcl w _ addr _ =>
          match mon with
          | some (v, w') => if v == addr && w' == w then opsStaticMonCheck none rest else none
          | none => none
      | .store _ _ _ | .storeAtm _ _ _ _ | .rmwAtm _ _ _ _ _ | .casAtm _ _ _ _ _ _
      | .call _ _ _ | .callInd _ _ _ | .syscall _ _ | .isaRaw _ _ =>
          opsStaticMonCheck none rest
      | .assert _ => opsStaticMonCheck mon rest
      | .pure _ _ | .undef _ | .load _ _ | .loadAtm _ _ _ =>
          opsStaticMonCheck (shiftMonSpec 1 mon) rest

/-- Outgoing CFG edges `(targetBlock, jumpArgs)` of a V4 block terminator. -/
@[expose] def termEdges : Term → List (BlockId × List VarId)
  | .br tgt args => [(tgt, args)]
  | .condBr _ t tArgs e eArgs => [(t, tArgs), (e, eArgs)]
  | .switch _ arms defTgt => arms ++ defTgt.toList
  | .ret _ | .tailCall _ _ _ | .tailCallInd _ _ _ | .unreachable => []

/-- Check that an outgoing edge `(tgt, jumpArgs)` exiting with `monEnd` satisfies `entryMon tgt`. -/
@[expose] def edgeMonOk (entryMon : BlockId → Option (VarId × MemW))
    (monEnd : Option (VarId × MemW)) (tgt : BlockId) (jumpArgs : List VarId) : Bool :=
  match entryMon tgt with
  | none => true
  | some (idx, w) =>
      match monEnd, jumpArgs.reverse[idx]? with
      | some (vEnd, wEnd), some vSrc => vSrc == vEnd && wEnd == w
      | _, _ => false

/-- Infer a block's direct required incoming monitor specification `(paramIdx, w)` by finding the
    first unarmed `Op.storeExcl` before any `Op.loadExcl` or monitor-clearing operation. -/
@[expose] def inferBlockEntryMonAux (pushes : Nat) : List Op → Option (VarId × MemW)
  | [] => none
  | op :: rest =>
      match op with
      | .storeExcl w _ addr _ => if pushes ≤ addr then some (addr - pushes, w) else none
      | .loadExcl _ _ _ | .store _ _ _ | .storeAtm _ _ _ _ | .rmwAtm _ _ _ _ _ | .casAtm _ _ _ _ _ _
      | .call _ _ _ | .callInd _ _ _ | .syscall _ _ | .isaRaw _ _ => none
      | .assert _ => inferBlockEntryMonAux pushes rest
      | .pure _ _ | .undef _ | .load _ _ | .loadAtm _ _ _ =>
          inferBlockEntryMonAux (pushes + 1) rest

/-- Count how many SSA values are pushed by a monitor-preserving op sequence, returning `none` if
    any op arms or clears the exclusive monitor. -/
@[expose] def opsMonPreservingPushes (pushes : Nat) : List Op → Option Nat
  | [] => some pushes
  | op :: rest =>
      match op with
      | .assert _ => opsMonPreservingPushes pushes rest
      | .pure _ _ | .undef _ | .load _ _ | .loadAtm _ _ _ =>
          opsMonPreservingPushes (pushes + 1) rest
      | _ => none

/-- One backward-propagation step extending `cur` across monitor-preserving intermediate blocks. -/
@[expose] def inferEntryMonStep (blocks : List V4Block)
    (cur : List (Option (VarId × MemW))) : List (Option (VarId × MemW)) :=
  (blocks.zipIdx 0).map fun (blk, b) =>
    match cur[b]?.join with
    | some vw => some vw
    | none =>
        match opsMonPreservingPushes 0 blk.ops with
        | none => none
        | some pushes =>
            (termEdges blk.term).findSome? fun (tgt, args) =>
              match cur[tgt]?.join with
              | none => none
              | some (idx, w) =>
                  match args.reverse[idx]? with
                  | some vSrc => if pushes ≤ vSrc then some (vSrc - pushes, w) else none
                  | none => none

/-- Iterated backward-propagation fixpoint for multi-block LL/SC monitor-entry inference. -/
@[expose] def inferEntryMonListAux (blocks : List V4Block) :
    Nat → List (Option (VarId × MemW)) → List (Option (VarId × MemW))
  | 0, cur => cur
  | fuel + 1, cur =>
      let next := inferEntryMonStep blocks cur
      if next == cur then cur else inferEntryMonListAux blocks fuel next

/-- Per-block inferred entry monitor specification list for `fn` (handling arbitrary-depth
    multi-block LL/SC paths). -/
@[expose] def inferEntryMonList (fn : V4Fn) : List (Option (VarId × MemW)) :=
  let init := fn.blocks.map fun blk => inferBlockEntryMonAux 0 blk.ops
  inferEntryMonListAux fn.blocks fn.blocks.length init

/-- Lookup the inferred static entry monitor specification for block `b` of `fn`. -/
@[expose] def inferEntryMon (fn : V4Fn) (b : BlockId) : Option (VarId × MemW) :=
  (inferEntryMonList fn)[b]?.join

/-- Per-block static monitor verification against a block-entry monitor assignment `entryMon`. -/
@[expose] def fnStaticMonOkAux (entryMon : BlockId → Option (VarId × MemW)) :
    BlockId → List V4Block → Bool
  | _, [] => true
  | idx, blk :: rest =>
      match opsStaticMonCheck (entryMon idx) blk.ops with
      | none => false
      | some monEnd =>
          ((termEdges blk.term).all fun (tgt, args) => edgeMonOk entryMon monEnd tgt args) &&
          fnStaticMonOkAux entryMon (idx + 1) rest

/-- Decidable whole-function static monitor certificate: `fn.entry` requires no incoming monitor,
    every `Op.storeExcl` executes with `mon = some (addr, w)`, and every CFG edge preserves the
    target block's required monitor `(addr, w)`. -/
@[expose] def fnStaticMonOk (fn : V4Fn) (entryMon : BlockId → Option (VarId × MemW)) : Bool :=
  (entryMon fn.entry).isNone && fnStaticMonOkAux entryMon 0 fn.blocks

end -- public section

private theorem arm64TyEq_sound {a b : Ty} (h : arm64TyEq a b = true) : a = b := by
  cases a <;> cases b <;> simp [arm64TyEq] at h ⊢
  rename_i w1 w2
  cases w1 <;> cases w2 <;> simp at h ⊢

private theorem checkArm64InsnMon_pcIrrel (lm : LeakModel) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st : Arm64StepState) (ops : List Op)
    (hIrrel : insnPcIrrel insn = true) :
    checkArm64InsnMon lm cc 0#64 insn st ops = checkArm64InsnMon lm cc pc insn st ops := by
  have hMemIrrel : checkArm64MemInsn lm cc 0#64 insn st ops = checkArm64MemInsn lm cc pc insn st ops := by
    cases insn with
    | adr _ _ _ => simp [insnPcIrrel] at hIrrel
    | stp w _ _ _ => cases w <;> rfl
    | addSubImm w _ rd rn _ _ => cases w <;> cases rd <;> cases rn <;> rfl
    | ldarStlr _ isLoad _ _ => cases isLoad <;> rfl
    | _ => rfl
  unfold checkArm64InsnMon
  split
  · rfl
  · rfl
  · split
    · cases checkArm64AluInsn lm cc insn st ops with
      | some _ => rfl
      | none =>
          cases checkArm64FlagsInsn lm cc insn st ops with
          | some _ => rfl
          | none => exact hMemIrrel
    · split
      · exact hMemIrrel
      · rfl

private theorem arm64_wpOpM_frame_l (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (R : SepProp) (mon : Option (BitVec 64 × Nat)) (op : Op) (env : List Val)
    (k : Option (BitVec 64 × Nat) → List Val → SepProp) :
    (R ∗ wpOpM arm64V4Arch .erased envCtx cfg ab onExit mon op env k) ⊢
      wpOpM arm64V4Arch .erased envCtx cfg ab onExit mon op env (fun m' env' => R ∗ k m' env') := by
  have hSys := fun R0 nr0 args0 k0 =>
    arm64WpSyscall_frame .erased cfg onExit R0 nr0 args0 k0
  cases op with
  | storeExcl w ord addr val =>
      simp only [wpOpM, v4_sepConj, v4_pure]
      refine Entails.trans (Q := ⌜mon = some ((envGet env addr).as64, w.bytes)⌝ ∗
        (R ∗ wpOp arm64V4Arch .erased envCtx cfg ab onExit
          (.storeExcl w ord addr val) env (fun env' => k none env'))) (by sep_perm) ?_
      exact sepConj_mono_right _ (wpOp_frame_l arm64V4Arch .erased envCtx cfg ab onExit hSys R
        (.storeExcl w ord addr val) env (fun env' => k none env'))
  | loadExcl w ord addr =>
      simp only [wpOpM]
      exact wpOp_frame_l arm64V4Arch .erased envCtx cfg ab onExit hSys R
        (.loadAtm w ord addr) env (fun env' => k (some ((envGet env addr).as64, w.bytes)) env')
  | store _ _ _ | storeAtm _ _ _ _ | rmwAtm _ _ _ _ _ | casAtm _ _ _ _ _ _
  | call _ _ _ | callInd _ _ _ | syscall _ _ =>
      simp only [wpOpM]
      exact wpOp_frame_l arm64V4Arch .erased envCtx cfg ab onExit hSys R _ env (fun env' => k none env')
  | pure _ _ | undef _ | assert _ | load _ _ | loadAtm _ _ _ | isaRaw _ _ =>
      simp only [wpOpM]
      exact wpOp_frame_l arm64V4Arch .erased envCtx cfg ab onExit hSys R _ env (fun env' => k mon env')

private theorem arm64_wpOpsM_frame_l (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (R : SepProp) :
    ∀ (ops : List Op) (mon : Option (BitVec 64 × Nat)) (env : List Val)
      (k : Option (BitVec 64 × Nat) → List Val → SepProp),
    (R ∗ wpOpsM arm64V4Arch .erased envCtx cfg ab onExit mon ops env k) ⊢
      wpOpsM arm64V4Arch .erased envCtx cfg ab onExit mon ops env (fun m' env' => R ∗ k m' env')
  | [], _, _, _ => Entails.rfl
  | op :: rest, mon, env, k => by
      simp only [wpOpsM]
      exact Entails.trans
        (arm64_wpOpM_frame_l envCtx cfg ab onExit R mon op env _)
        (wpOpM_mono arm64V4Arch .erased envCtx cfg ab (fun _ _ h => h) mon op env fun m' env' =>
          arm64_wpOpsM_frame_l envCtx cfg ab onExit R rest m' env' k)

private theorem arm64_wpOpsM_eq_wpOps_of_noStoreExcl (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop) :
    ∀ (ops : List Op) (mon : Option (BitVec 64 × Nat)) (env : List Val) (k : List Val → SepProp),
      (∀ o ∈ ops, opHasStoreExcl o = false) →
      wpOpsM arm64V4Arch .erased envCtx cfg ab onExit mon ops env (fun _ env' => k env') =
        wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env k
  | [], _, _, _, _ => rfl
  | op :: rest, mon, env, k, hNo => by
      have hOp := hNo op (List.mem_cons_self ..)
      have hRest : ∀ o ∈ rest, opHasStoreExcl o = false := fun o ho =>
        hNo o (List.mem_cons_of_mem _ ho)
      cases op with
      | storeExcl _ _ _ _ => simp [opHasStoreExcl] at hOp
      | loadExcl w ord addr =>
          simp only [wpOpsM, wpOpM, wpOps, wpOp]
          congr 1; congr 1; funext dq; congr 1; funext bs; congr 1; congr 1; congr 1
          exact arm64_wpOpsM_eq_wpOps_of_noStoreExcl envCtx cfg ab onExit rest
            (some ((envGet env addr).as64, w.bytes)) (Val.decodeLE w bs :: env) k hRest
      | store _ _ _ | storeAtm _ _ _ _ | rmwAtm _ _ _ _ _ | casAtm _ _ _ _ _ _
      | call _ _ _ | callInd _ _ _ | syscall _ _ =>
          simp only [wpOpsM, wpOpM, wpOps]
          congr 1; funext env'
          exact arm64_wpOpsM_eq_wpOps_of_noStoreExcl envCtx cfg ab onExit rest none env' k hRest
      | pure _ _ | undef _ | assert _ | load _ _ | loadAtm _ _ _ | isaRaw _ _ =>
          simp only [wpOpsM, wpOpM, wpOps]
          congr 1; funext env'
          exact arm64_wpOpsM_eq_wpOps_of_noStoreExcl envCtx cfg ab onExit rest mon env' k hRest

private theorem arm64_wpTerm_congr_jump (envCtx : Arm64EnvCtx) (blkId : BlockId)
    {jump1 jump2 : BlockId → List Val → SepProp}
    (post tailPost : List Val → SepProp) (term : Term) (env : List Val)
    (hEq : ∀ tgt ∈ termTargets term, jump1 tgt = jump2 tgt) :
    wpTerm arm64V4Arch .erased envCtx blkId jump1 post tailPost term env =
      wpTerm arm64V4Arch .erased envCtx blkId jump2 post tailPost term env := by
  cases term with
  | br tgt args =>
      simp only [wpTerm, hEq tgt (by simp [termTargets])]
  | condBr cond tTgt tArgs fTgt fArgs =>
      simp only [wpTerm,
        hEq tTgt (by simp [termTargets]),
        hEq fTgt (by simp [termTargets])]
  | switch scrut arms defTgt =>
      simp only [wpTerm]
      cases hArm : arms[(envGet env scrut).asNat]? with
      | some p =>
          rcases p with ⟨tgt, args⟩
          have hMem : tgt ∈ termTargets (.switch scrut arms defTgt) := by
            simp only [termTargets, List.mem_append, List.mem_map]
            exact Or.inl ⟨(tgt, args), List.mem_of_getElem? hArm, rfl⟩
          simp only [hEq tgt hMem]
      | none =>
          cases defTgt with
          | none => rfl
          | some p =>
              rcases p with ⟨tgt, args⟩
              have hMem : tgt ∈ termTargets (.switch scrut arms (some (tgt, args))) := by
                simp [termTargets]
              simp only [hEq tgt hMem]
  | ret _ | tailCall _ _ _ | tailCallInd _ _ _ | unreachable => rfl

private theorem arm64_wpOpsM_mon_irrel_of_not_opsNeedMon (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (afterNeeds : Bool) (k : Option (BitVec 64 × Nat) → List Val → SepProp)
    (hk : afterNeeds = false → ∀ m e, k m e = k none e) :
    ∀ (ops : List Op) (m : Option (BitVec 64 × Nat)) (env : List Val),
      opsNeedMon ops afterNeeds = false →
      wpOpsM arm64V4Arch .erased envCtx cfg ab onExit m ops env k =
        wpOpsM arm64V4Arch .erased envCtx cfg ab onExit none ops env k
  | [], m, env, hNeed => by
      simp only [opsNeedMon] at hNeed
      exact hk hNeed m env
  | op :: rest, m, env, hNeed => by
      cases op with
      | storeExcl _ _ _ _ => simp [opsNeedMon] at hNeed
      | loadExcl _ _ _ | store _ _ _ | storeAtm _ _ _ _ | rmwAtm _ _ _ _ _ | casAtm _ _ _ _ _ _
      | call _ _ _ | callInd _ _ _ | syscall _ _ =>
          simp only [wpOpsM, wpOpM]
      | pure _ _ | undef _ | assert _ | load _ _ | loadAtm _ _ _ | isaRaw _ _ =>
          simp only [opsNeedMon] at hNeed
          simp only [wpOpsM, wpOpM]
          congr 1; funext env'
          exact arm64_wpOpsM_mon_irrel_of_not_opsNeedMon envCtx cfg ab onExit afterNeeds k hk
            rest m env' hNeed

private theorem blockNeedsMonFixOk_getElem? {fn : V4Fn} {b : BlockId} {blk : V4Block}
    (hFix : blockNeedsMonFixOk fn = true) (hBlk : fn.blocks[b]? = some blk)
    (hFalse : blockNeedsMon fn b = false) :
    opsNeedMon blk.ops ((termTargets blk.term).any (blockNeedsMon fn)) = false := by
  unfold blockNeedsMonFixOk at hFix
  have hMem : (blk, b) ∈ fn.blocks.zipIdx 0 :=
    List.mem_iff_getElem?.mpr ⟨b, by rw [List.getElem?_zipIdx, hBlk]; simp⟩
  have hAll := List.all_eq_true.mp hFix (blk, b) hMem
  simpa [hFalse] using hAll

private theorem checkArm64AtomLlscAllBlocksAux_getElem? (atom : CodeAtom)
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (mcfg0 : MachCFG Instr) (initFreeSlots : List Int) :
    ∀ (hs : List Arm64AtomBlockHint) (bs : List V4Block),
      checkArm64AtomLlscAllBlocksAux atom ccTable cc hints fn mcfg0 initFreeSlots hs bs = true →
      ∀ (i : Nat) (h : Arm64AtomBlockHint) (blk : V4Block),
        hs[i]? = some h → bs[i]? = some blk →
        checkArm64AtomLlscBlock atom ccTable cc hints fn mcfg0 initFreeSlots h blk = true
  | [], [], _, _, _, _, hH, _ => by simp at hH
  | _ :: _, [], hAll, _, _, _, _, _ => by simp [checkArm64AtomLlscAllBlocksAux] at hAll
  | [], _ :: _, hAll, _, _, _, _, _ => by simp [checkArm64AtomLlscAllBlocksAux] at hAll
  | h :: hs, blk :: bs, hAll, i, h0, blk0, hH, hB => by
      simp only [checkArm64AtomLlscAllBlocksAux, Bool.and_eq_true] at hAll
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hH hB
          subst hH; subst hB; exact hAll.1
      | succ j =>
          simp only [List.getElem?_cons_succ] at hH hB
          exact checkArm64AtomLlscAllBlocksAux_getElem? atom ccTable cc hints fn mcfg0 initFreeSlots
            hs bs hAll.2 j h0 blk0 hH hB

private theorem checkArm64AtomLlscBlocksAux_getElem? (atom : CodeAtom) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (mcfg0 : MachCFG Instr) (initFreeSlots : List Int) :
    ∀ (hs : List Arm64AtomBlockHint) (bs : List V4Block),
      checkArm64AtomLlscBlocksAux atom cc hints fn mcfg0 initFreeSlots hs bs = true →
      ∀ (i : Nat) (h : Arm64AtomBlockHint) (blk : V4Block),
        hs[i]? = some h → bs[i]? = some blk →
        (if blockIsPlainMon fn blk || h.dead then true
         else
           !h.stop &&
           let st0 : Arm64StepState :=
             { locMap := h.entryLocs, spOffset := h.spOff, savedMap := h.saved,
               retState := h.retState, spills := hints.spills }
           match checkArm64AtomUndefLocs cc h.undefLocs st0 blk.ops with
           | none => false
           | some (st1, ops1) =>
               checkArm64AtomBlockInsnsMon atom cc hints mcfg0 initFreeSlots blk.term
                 h.freeSlots h.d64Spills h.insnsLen h.off st1 ops1) = true
  | [], [], _, i, _, _, hh, _ => by simp at hh
  | _ :: _, [], hAll, _, _, _, _, _ => by simp [checkArm64AtomLlscBlocksAux] at hAll
  | [], _ :: _, hAll, _, _, _, _, _ => by simp [checkArm64AtomLlscBlocksAux] at hAll
  | h0 :: hs, b0 :: bs, hAll, i, h, blk, hh, hb => by
      simp only [checkArm64AtomLlscBlocksAux, Bool.and_eq_true] at hAll
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hh hb
          subst hh; subst hb
          exact hAll.1
      | succ i' =>
          simp only [List.getElem?_cons_succ] at hh hb
          exact checkArm64AtomLlscBlocksAux_getElem? atom cc hints fn mcfg0 initFreeSlots
            hs bs hAll.2 i' h blk hh hb

private theorem checkArm64AtomUndefLocs_soundMon
    (cc : CallConv Arm64Loc) (ctx : SepProp)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (k : Option (BitVec 64 × Nat) → List Val → SepProp) (F Q : SepProp) :
    ∀ (ls : List Arm64Loc) (st st' : Arm64StepState) (ops ops' : List Op)
      (mon : Option (BitVec 64 × Nat)) (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State),
      checkArm64AtomUndefLocs cc ls st ops = some (st', ops') →
      (∀ env',
        (l1Ctx (arm64L0MachineOpt false) .erased ctx ∗
          L1StepRelMon (arm64L0MachineOpt false) .erased cfg cc (fs.withSpOffset st'.spOffset)
            st'.locMap st'.savedMap st'.retState mon env' tr s ∗
          F ∗
          wpOpsM arm64V4Arch .erased envCtx cfg fs.ab onExit mon ops' env' k) ⊢ Q) →
      (l1Ctx (arm64L0MachineOpt false) .erased ctx ∗
        L1StepRelMon (arm64L0MachineOpt false) .erased cfg cc (fs.withSpOffset st.spOffset)
          st.locMap st.savedMap st.retState mon env tr s ∗
        F ∗
        wpOpsM arm64V4Arch .erased envCtx cfg fs.ab onExit mon ops env k) ⊢ Q := by
  intro ls
  induction ls with
  | nil =>
      intro st st' ops ops' mon env tr s hChk hCont
      simp only [checkArm64AtomUndefLocs, Option.some.injEq, Prod.mk.injEq] at hChk
      rcases hChk with ⟨rfl, rfl⟩
      exact hCont env
  | cons l rest ih =>
      intro st st' ops ops' mon env tr s hChk hCont
      cases ops with
      | nil => simp [checkArm64AtomUndefLocs] at hChk
      | cons op remOps =>
          cases op with
          | undef ty =>
              simp only [checkArm64AtomUndefLocs] at hChk
              split at hChk
              · rename_i hCond
                simp only [Bool.and_eq_true] at hCond
                have hTy : (arm64L0MachineOpt false).locTy l = ty := (arm64TyEq_sound hCond.1).symm
                let st1 : Arm64StepState :=
                  { st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) l 0 }
                simp only [wpOpsM, wpOpM, wpOp, v4_sepForallT, v4_sepImp, v4_pure]
                have hValTy : (Arm64Loc.readLoc s l).ty = ty := by
                  rw [← hTy]; exact (arm64L0MachineOpt false).readLoc_ty s l
                have hElim :
                    (∀ₛ v : Val, ⌜v.ty = ty⌝ -∗
                      wpOpsM arm64V4Arch .erased envCtx cfg fs.ab onExit mon remOps (v :: env) k) ⊢
                    wpOpsM arm64V4Arch .erased envCtx cfg fs.ab onExit mon remOps
                      (Arm64Loc.readLoc s l :: env) k :=
                  Entails.trans (sepForall_elim _ (Arm64Loc.readLoc s l))
                    (sepImp_elim_pure hValTy)
                refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
                  (sepConj_mono_right _ hElim))) ?_
                have hStepRel :
                    L1StepRelMon (arm64L0MachineOpt false) .erased cfg cc (fs.withSpOffset st.spOffset)
                      st.locMap st.savedMap st.retState mon env tr s ⊢
                    L1StepRelMon (arm64L0MachineOpt false) .erased cfg cc (fs.withSpOffset st1.spOffset)
                      st1.locMap st1.savedMap st1.retState mon (Arm64Loc.readLoc s l :: env) tr s := by
                  simp only [L1StepRelMon, v4_sepConj, v4_pure]
                  refine pure_sepConj_elim_left fun ⟨hMatch, hSp, hTls⟩ => ?_
                  refine pure_sepConj_intro_left ⟨?_, hSp, hTls⟩ Entails.rfl
                  change @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                    (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) l 0)
                    (Arm64Loc.readLoc s l :: env) s
                  intro l' v' hLk
                  by_cases hEq : l' = l
                  · subst hEq
                    rw [@LocMap.lookup_set_self Arm64Loc arm64LocDecEq] at hLk
                    cases hLk; rfl
                  · rw [@LocMap.lookup_set_ne Arm64Loc arm64LocDecEq _ l l' 0 hEq] at hLk
                    exact @LocMap.envMatches_shift_one _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                      st.locMap env (Arm64Loc.readLoc s l) s hMatch l' v' hLk
                refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hStepRel)) ?_
                exact ih st1 st' remOps ops' mon (Arm64Loc.readLoc s l :: env) tr s hChk hCont
              · cases hChk
          | _ => simp [checkArm64AtomUndefLocs] at hChk

private theorem checkArm64Term_false_of_nonBranchRet (cc : CallConv Arm64Loc) (mcfg : MachCFG Instr)
    (entryLocs : BlockId → LocMap Arm64Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap Arm64Loc) (blkRetState : BlockId → SavedLocState)
    (pc : BitVec 64) (insn : Instr) (st : Arm64StepState) (ops : List Op) (term : Term)
    (hTerm : match term with | .switch _ _ _ | .tailCall _ _ _ | .tailCallInd _ _ _ => True | _ => False) :
    checkArm64Term cc mcfg entryLocs blkSpOff blkSaved blkRetState pc insn st ops term = false := by
  cases term with
  | br _ _ | condBr _ _ _ _ _ | ret _ | unreachable => cases hTerm
  | switch _ _ _ | tailCall _ _ _ | tailCallInd _ _ _ =>
      unfold checkArm64Term; split <;> first | rfl | contradiction

private theorem checkArm64AtomBlockInsnsMon_sound
    (tpidrMode : Option Dfrac)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (cc : CallConv Arm64Loc) (hints : Arm64AtomHints) (fn : V4Fn)
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (envCtx : Arm64EnvCtx) (tp : BitVec 64) (rb0 : MachineRegs) (cap : Nat)
    (blkId : BlockId) (term : Term)
    (post tailPost : List Val → SepProp)
    (jump : Option (BitVec 64 × Nat) → BlockId → List Val → SepProp)
    (cont : BitVec 64 → SepProp)
    (hAlignAtom : Nat.max atom.align 4 % 4 = 0)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hCpu : hints.reqCpu ≠ .baseline →
      ctx ⊢ AtomSep.cpuProp (fun c => AtomSep.cpuProfileSupports hints.reqCpu c = true))
    (freeSlots : List Int) (d64Spills : List (Arm64Loc × Int)) (fs : FrameState Arm64Loc)
    (hJump : ∀ (mon' : Option (BitVec 64 × Nat)) (tgt : BlockId) (tgtArgs : List Val) (tgtBh : Arm64AtomBlockHint)
        (tr' : List (AsmCore.Effect RegWidth)) (s' : _root_.Arm64.State),
      tgt ∈ termTargets term →
      hints.blocks[tgt]? = some tgtBh →
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRelMon (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset tgtBh.spOff)
          tgtBh.entryLocs tgtBh.saved tgtBh.retState mon' tgtArgs.reverse tr' s' ∗
        (StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
          frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks) ∗
        freeSlotsRes rb0.sp tgtBh.freeSlots ∗
        d64SpillsRes fs tgtBh.d64Spills ∗
        tpidrOpt tpidrMode tp ∗
        jump mon' tgt tgtArgs) ⊢
      WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 tgtBh.off) cont)
    (hExit : ∀ (pc' : BitVec 64),
      (L1ExitRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc fs post (fun _ => ⌜False⌝) pc' ∗
        (StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
          frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks) ∗
        freeSlotsRes rb0.sp (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks) ∗
        tpidrOpt tpidrMode tp) ⊢
      cont pc') :
    ∀ (count curOff : Nat) (st : Arm64StepState) (remOps : List Op)
      (mon : Option (BitVec 64 × Nat)) (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State),
      checkArm64AtomBlockInsnsMon atom cc hints (mcfgOfBase 0#64 fn.entry hints.blocks)
        (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks) term
        freeSlots d64Spills count curOff st remOps = true →
      (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
        L1StepRelMon (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
          st.locMap st.savedMap st.retState mon env tr s ∗
        (StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
          frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks) ∗
        freeSlotsRes rb0.sp freeSlots ∗
        d64SpillsRes fs d64Spills ∗
        tpidrOpt tpidrMode tp ∗
        wpOpsM arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
          mon remOps env (fun mon' env' =>
            wpTermM arm64V4Arch .erased envCtx blkId jump post tailPost mon' term env')) ⊢
      WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 curOff) cont := by
  let base := pl.atomAddr atom.id
  let mcfg := mcfgOfBase base fn.entry hints.blocks
  let entryLocs : BlockId → LocMap Arm64Loc := fun b =>
    (hints.blocks[b]?.map Arm64AtomBlockHint.entryLocs).getD []
  let blkSpOff : BlockId → Int := fun b =>
    (hints.blocks[b]?.map Arm64AtomBlockHint.spOff).getD 0
  let blkSaved : BlockId → PreservedMap Arm64Loc := fun b =>
    (hints.blocks[b]?.map Arm64AtomBlockHint.saved).getD []
  let blkRetState : BlockId → SavedLocState := fun b =>
    (hints.blocks[b]?.map Arm64AtomBlockHint.retState).getD .inReg
  let StackRem := StackBelow (rb0.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
    frameChunksPadRes rb0.sp (-(hints.frameSize : Int)) hints.chunks
  let R := StackRem ∗ freeSlotsRes rb0.sp freeSlots ∗ d64SpillsRes fs d64Spills ∗ tpidrOpt tpidrMode tp
  intro count
  induction count with
  | zero =>
      intro curOff st remOps mon env tr s hChk
      simp only [checkArm64AtomBlockInsnsMon, Bool.and_eq_true] at hChk
      rcases hChk with ⟨⟨hFall0, hTermFs⟩, hTermD64⟩
      have hFall := checkArm64Fallthrough_shiftBase base fn.entry hints.blocks
        entryLocs blkSpOff blkSaved blkRetState (BitVec.ofNat 64 curOff) st remOps term hFall0
      have hFrameWp :
          (R ∗ wpOpsM arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
            mon remOps env (fun mon' env' =>
              wpTermM arm64V4Arch .erased envCtx blkId jump post tailPost mon' term env')) ⊢
          wpOpsM arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
            mon remOps env (fun mon' env' =>
              wpTermM arm64V4Arch .erased envCtx blkId
                (fun m' b vs => R ∗ jump m' b vs) (fun vs => R ∗ post vs) (fun vs => R ∗ tailPost vs)
                mon' term env') :=
        Entails.trans
          (arm64_wpOpsM_frame_l envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out) R remOps mon env _)
          (wpOpsM_mono arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun _ _ h => h) mon remOps env
            fun mon' env' => wpTerm_frame_l arm64V4Arch .erased envCtx blkId (jump mon') post tailPost R term env')
      have hSim := checkArm64Fallthrough_soundMonOpt false .erased (effErased ∗ ctx) cc mcfg
        entryLocs blkSpOff blkSaved blkRetState blkId (base + BitVec.ofNat 64 curOff)
        st remOps term hFall envCtx { tlsBase := tp } fs
        (fun vs => R ∗ post vs) (fun vs => R ∗ tailPost vs)
        (fun out _ => onExit out) (fun m' b vs => R ∗ jump m' b vs) cont mon env tr s
        (fun mon' tgt tgtArgs tgtMb tr' s' hMem hMb => by
          rw [mcfgOfBase_getElem?, Option.map_eq_some_iff] at hMb
          rcases hMb with ⟨bh, hBh, rfl⟩
          have hPerm := permSlots_sound rb0.sp (checkTermFreeSlots_jump hTermFs hMem hBh)
          have hPermD := permD64Spills_sound fs (checkTermD64Spills_jump hTermD64 hMem hBh)
          have hEntryEq : entryLocs tgt = bh.entryLocs := by simp [entryLocs, hBh]
          have hSpEq : blkSpOff tgt = bh.spOff := by simp [blkSpOff, hBh]
          have hSavEq : blkSaved tgt = bh.saved := by simp [blkSaved, hBh]
          have hRetEq : blkRetState tgt = bh.retState := by simp [blkRetState, hBh]
          rw [hEntryEq, hSpEq, hSavEq, hRetEq]
          simp only []
          refine Entails.trans ?_ (hJump mon' tgt tgtArgs bh tr' s' hMem hBh)
          dsimp only [R, StackRem]; rw [hPerm, hPermD]; sep_perm)
      simp only [arm64L0MachineOpt_wpAtEff_eq] at hSim
      refine Entails.trans ?_ hSim
      refine Entails.trans
        (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
          L1StepRelMon (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset st.spOffset)
            st.locMap st.savedMap st.retState mon env tr s ∗
          (R ∗ wpOpsM arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
            mon remOps env (fun mon' env' =>
              wpTermM arm64V4Arch .erased envCtx blkId jump post tailPost mon' term env')))
        (by dsimp only [R, StackRem]; sep_perm) ?_
      exact sepConj_mono_right _ (sepConj_mono_right _ hFrameWp)
  | succ n ih =>
      intro curOff st remOps mon env tr s hChk
      unfold checkArm64AtomBlockInsnsMon at hChk
      cases hRel : relocSiteAt atom.relocs curOff with
      | some _ => simp only [hRel, Option.isNone_some, Bool.not_false, ↓reduceIte] at hChk; cases hChk
      | none =>
          simp only [hRel, Option.isNone_none, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hChk
          by_cases hBounds : curOff % 4 = 0 ∧ curOff + 4 ≤ atom.bytes.length
          · rcases hBounds with ⟨hOffAl, hOffBound⟩
            have hBoundsT : decide (curOff % 4 = 0 ∧ curOff + 4 ≤ atom.bytes.length) = true :=
              decide_eq_true ⟨hOffAl, hOffBound⟩
            simp only [hBoundsT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hChk
            cases hDec : _root_.Arm64.decode (word32OfBytesLE atom.bytes curOff) with
            | none => simp only [hDec] at hChk; cases hChk
            | some insn =>
                simp only [hDec] at hChk
                by_cases hBad : ((insn == .system false 0#16) || insnUsesTpidr insn) = true
                · simp only [hBad, ↓reduceIte] at hChk; cases hChk
                · have hBadF : ((insn == .system false 0#16) || insnUsesTpidr insn) = false :=
                    Bool.eq_false_iff.mpr hBad
                  simp only [hBadF, Bool.false_eq_true, ↓reduceIte] at hChk
                  have hNoSvc : insn = .system false 0#16 →
                      word32OfBytesLE atom.bytes curOff = AtomSep.svc0InstrWord := by
                    intro hEq; subst hEq; simp at hBadF
                  have hNoTp : insnUsesTpidr insn = false := by
                    cases hTp : insnUsesTpidr insn with
                    | false => rfl
                    | true => simp [hTp] at hBadF
                  have hCodeAt : ctx ⊢ arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn :=
                    Entails.trans hCode
                      (codeAtomLoaded_decoded_noReloc hOffAl hOffBound hRel hAlignAtom hDec hNoSvc)
                  by_cases hIsTerm : (n == 0 &&
                      checkArm64Term cc (mcfgOfBase 0#64 fn.entry hints.blocks)
                        entryLocs blkSpOff blkSaved blkRetState
                        (BitVec.ofNat 64 curOff) insn st remOps term &&
                      checkTermFreeSlots hints.blocks (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
                        freeSlots term &&
                      checkTermD64Spills hints.blocks d64Spills term) = true
                  · simp only [Bool.and_eq_true, beq_iff_eq] at hIsTerm
                    rcases hIsTerm with ⟨⟨⟨_, hTerm0⟩, hTermFs⟩, hTermD64⟩
                    have hTerm := checkArm64Term_shiftBase base fn.entry hints.blocks cc
                      entryLocs blkSpOff blkSaved blkRetState (BitVec.ofNat 64 curOff)
                      insn st remOps term hTerm0
                    have hFrameWp :
                        (R ∗ wpOpsM arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                          mon remOps env (fun mon' env' =>
                            wpTermM arm64V4Arch .erased envCtx blkId jump post tailPost mon' term env')) ⊢
                        wpOpsM arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                          mon remOps env (fun mon' env' =>
                            wpTermM arm64V4Arch .erased envCtx blkId
                              (fun m' b vs => R ∗ jump m' b vs) (fun vs => R ∗ post vs)
                              (fun vs => R ∗ tailPost vs) mon' term env') :=
                      Entails.trans
                        (arm64_wpOpsM_frame_l envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out) R remOps mon env _)
                        (wpOpsM_mono arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun _ _ h => h) mon remOps env
                          fun mon' env' => wpTerm_frame_l arm64V4Arch .erased envCtx blkId (jump mon') post tailPost R term env')
                    have hJump' : ∀ (mon' : Option (BitVec 64 × Nat)) (tgt : BlockId) (tgtArgs : List Val) (tgtMb : MachBlock Instr)
                        (tr' : List (AsmCore.Effect RegWidth)) (s' : _root_.Arm64.State),
                        tgt ∈ termTargets term → mcfg.blocks[tgt]? = some tgtMb →
                        (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                          L1StepRelMon (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                            (fs.withSpOffset (blkSpOff tgt)) (entryLocs tgt) (blkSaved tgt) (blkRetState tgt)
                            mon' tgtArgs.reverse tr' s' ∗
                          (R ∗ jump mon' tgt tgtArgs)) ⊢
                        (arm64L0MachineOpt false).wpAtEff (fun out _ => onExit out) tgtMb.addr cont := by
                      intro mon' tgt tgtArgs tgtMb tr' s' hMem hMb
                      rw [mcfgOfBase_getElem?, Option.map_eq_some_iff] at hMb
                      rcases hMb with ⟨bh, hBh, rfl⟩
                      have hPerm := permSlots_sound rb0.sp (checkTermFreeSlots_jump hTermFs hMem hBh)
                      have hPermD := permD64Spills_sound fs (checkTermD64Spills_jump hTermD64 hMem hBh)
                      have hEntryEq : entryLocs tgt = bh.entryLocs := by simp [entryLocs, hBh]
                      have hSpEq : blkSpOff tgt = bh.spOff := by simp [blkSpOff, hBh]
                      have hSavEq : blkSaved tgt = bh.saved := by simp [blkSaved, hBh]
                      have hRetEq : blkRetState tgt = bh.retState := by simp [blkRetState, hBh]
                      rw [hEntryEq, hSpEq, hSavEq, hRetEq]
                      refine Entails.trans ?_ (hJump mon' tgt tgtArgs bh tr' s' hMem hBh)
                      dsimp only [R, StackRem]; rw [hPerm, hPermD]; sep_perm
                    have hStepTerm :
                        (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                          arm64ModeCtx .erased ∗ arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗
                          L1StepRelMon (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                            (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState mon env tr s ∗
                          wpOpsM arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                            mon remOps env (fun mon' env' =>
                              wpTermM arm64V4Arch .erased envCtx blkId
                                (fun m' b vs => R ∗ jump m' b vs) (fun vs => R ∗ post vs)
                                (fun vs => R ∗ tailPost vs) mon' term env')) ⊢
                        WpAtEff (fun out _ => onExit out) (base + BitVec.ofNat 64 curOff) cont := by
                      cases term with
                      | ret retVars =>
                          have hPerm := permSlots_sound rb0.sp (checkTermFreeSlots_ret hTermFs)
                          have hD64Nil : d64Spills = [] := checkTermD64Spills_ret hTermD64
                          have hS := checkArm64Term_soundMonOpt false .erased (effErased ∗ ctx) cc mcfg
                            entryLocs blkSpOff blkSaved blkRetState blkId (base + BitVec.ofNat 64 curOff)
                            insn st remOps (.ret retVars) hTerm (fun _ => hNoTp) envCtx { tlsBase := tp } fs
                            (fun vs => R ∗ post vs) (fun _ => ⌜False⌝)
                            (fun out _ => onExit out) (fun m' b vs => R ∗ jump m' b vs) cont mon env tr s
                            hJump' (fun pc' => by
                              have hExt : L1ExitRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc fs
                                  (fun vs => R ∗ post vs) (fun _ => ⌜False⌝) pc' ⊢
                                  (R ∗ L1ExitRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc fs
                                    post (fun _ => ⌜False⌝) pc') := by
                                simp only [L1ExitRel, L1TailRel, v4_sepOr]
                                exact sepOr_elim
                                  (Entails.trans (l1RetRel_extract_frame (useTpidr := false))
                                    (sepConj_mono_right _ (sepOr_intro_left _ _)))
                                  (l1RetRel_false_elim (useTpidr := false))
                              refine Entails.trans hExt ?_
                              refine Entails.trans ?_ (hExit pc')
                              dsimp only [R, StackRem]; rw [hPerm, hD64Nil]; simp only [d64SpillsRes]; sep_perm)
                          rw [← arm64L0MachineOpt_wpAtEff_eq false]
                          exact hS
                      | br tgt args =>
                          have hS := checkArm64Term_soundMonOpt false .erased (effErased ∗ ctx) cc mcfg
                            entryLocs blkSpOff blkSaved blkRetState blkId (base + BitVec.ofNat 64 curOff)
                            insn st remOps (.br tgt args) hTerm (fun _ => hNoTp) envCtx { tlsBase := tp } fs
                            (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
                            (fun out _ => onExit out) (fun m' b vs => R ∗ jump m' b vs) cont mon env tr s
                            hJump' (fun _ => l1ExitRel_false_elim (useTpidr := false))
                          rw [← arm64L0MachineOpt_wpAtEff_eq false]
                          exact hS
                      | condBr c t1 a1 t2 a2 =>
                          have hS := checkArm64Term_soundMonOpt false .erased (effErased ∗ ctx) cc mcfg
                            entryLocs blkSpOff blkSaved blkRetState blkId (base + BitVec.ofNat 64 curOff)
                            insn st remOps (.condBr c t1 a1 t2 a2) hTerm (fun _ => hNoTp) envCtx { tlsBase := tp } fs
                            (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
                            (fun out _ => onExit out) (fun m' b vs => R ∗ jump m' b vs) cont mon env tr s
                            hJump' (fun _ => l1ExitRel_false_elim (useTpidr := false))
                          rw [← arm64L0MachineOpt_wpAtEff_eq false]
                          exact hS
                      | switch scrut arms defTgt =>
                          have hF := checkArm64Term_false_of_nonBranchRet cc (mcfgOfBase 0#64 fn.entry hints.blocks)
                            entryLocs blkSpOff blkSaved blkRetState (BitVec.ofNat 64 curOff)
                            insn st remOps (.switch scrut arms defTgt) trivial
                          rw [hF] at hTerm0; cases hTerm0
                      | tailCall sym ccId args =>
                          have hF := checkArm64Term_false_of_nonBranchRet cc (mcfgOfBase 0#64 fn.entry hints.blocks)
                            entryLocs blkSpOff blkSaved blkRetState (BitVec.ofNat 64 curOff)
                            insn st remOps (.tailCall sym ccId args) trivial
                          rw [hF] at hTerm0; cases hTerm0
                      | tailCallInd fnPtr ccId args =>
                          have hF := checkArm64Term_false_of_nonBranchRet cc (mcfgOfBase 0#64 fn.entry hints.blocks)
                            entryLocs blkSpOff blkSaved blkRetState (BitVec.ofNat 64 curOff)
                            insn st remOps (.tailCallInd fnPtr ccId args) trivial
                          rw [hF] at hTerm0; cases hTerm0
                      | unreachable =>
                          have hS := checkArm64Term_soundMonOpt false .erased (effErased ∗ ctx) cc mcfg
                            entryLocs blkSpOff blkSaved blkRetState blkId (base + BitVec.ofNat 64 curOff)
                            insn st remOps .unreachable hTerm (fun _ => hNoTp) envCtx { tlsBase := tp } fs
                            (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
                            (fun out _ => onExit out) (fun m' b vs => R ∗ jump m' b vs) cont mon env tr s
                            hJump' (fun _ => l1ExitRel_false_elim (useTpidr := false))
                          rw [← arm64L0MachineOpt_wpAtEff_eq false]
                          exact hS
                    refine Entails.trans (sepConj_mono_left _ (l1Ctx_dup_step_erased (useTpidr := false) hCodeAt)) ?_
                    refine Entails.trans
                      (Q := l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                        arm64ModeCtx .erased ∗ arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗
                        L1StepRelMon (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                          (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState mon env tr s ∗
                        (R ∗ wpOpsM arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                          mon remOps env (fun mon' env' =>
                            wpTermM arm64V4Arch .erased envCtx blkId jump post tailPost mon' term env')))
                      (by dsimp only [R, StackRem]; sep_perm) ?_
                    exact Entails.trans
                      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                        (sepConj_mono_right _ hFrameWp)))) hStepTerm
                  · have hIsTermF : (n == 0 &&
                        checkArm64Term cc (mcfgOfBase 0#64 fn.entry hints.blocks)
                          entryLocs blkSpOff blkSaved blkRetState
                          (BitVec.ofNat 64 curOff) insn st remOps term &&
                        checkTermFreeSlots hints.blocks (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
                          freeSlots term &&
                        checkTermD64Spills hints.blocks d64Spills term) = false :=
                      Bool.eq_false_iff.mpr hIsTerm
                    simp only [entryLocs, blkSpOff, blkSaved, blkRetState] at hIsTermF
                    simp only [hIsTermF, Bool.false_eq_true, ↓reduceIte] at hChk
                    by_cases hIrr : insnPcIrrel insn = true
                    · by_cases hReqF : AtomSep.instrSupportedBy hints.reqCpu insn = false
                      · simp only [hReqF, Bool.not_false, Bool.or_true, ↓reduceIte] at hChk; cases hChk
                      have hReq : AtomSep.instrSupportedBy hints.reqCpu insn = true := by
                        cases h : AtomSep.instrSupportedBy hints.reqCpu insn
                        · exact absurd h hReqF
                        · rfl
                      simp only [hIrr, hReq, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hChk
                      cases hSplit : findArm64InsnSplitMon .erased cc 0#64 insn st remOps with
                      | none => simp only [hSplit] at hChk; cases hChk
                      | some res =>
                          rcases res with ⟨st', ops1, ops2⟩
                          simp only [hSplit] at hChk
                          obtain ⟨hInsn0, hApp⟩ :=
                            findArm64InsnSplitMon_sound .erased cc 0#64 insn st st' remOps ops1 ops2 hSplit
                          have hInsnPc : checkArm64InsnMon .erased cc (base + BitVec.ofNat 64 curOff)
                              insn st ops1 = some st' := by
                            rw [← checkArm64InsnMon_pcIrrel .erased cc (base + BitVec.ofNat 64 curOff)
                              insn st ops1 hIrr]
                            exact hInsn0
                          have hSimInsn := checkArm64InsnMon_soundOpt false .erased (effErased ∗ ctx) cc
                            (base + BitVec.ofNat 64 curOff) insn st st' ops1 hInsnPc (fun _ => hNoTp)
                            (fun hBaseF => by
                              have hNe : hints.reqCpu ≠ .baseline := fun hEq => by
                                rw [hEq] at hReq; rw [hBaseF] at hReq; cases hReq
                              exact Entails.trans (sepConj_elim_right _ _)
                                (Entails.trans (hCpu hNe)
                                  (AtomSep.cpuProp_mono (fun c hc =>
                                    AtomSep.instrSupportedBy_of_cpuProfileSupports hc hReq))))
                            envCtx { tlsBase := tp } fs (fun out _ => onExit out) mon env tr s
                            (fun mon' env' =>
                              wpOpsM arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab (fun out _ => onExit out)
                                mon' ops2 env' (fun mon'' env'' =>
                                  wpTermM arm64V4Arch .erased envCtx blkId jump post tailPost mon'' term env''))
                          let FrameStep :=
                            l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗ R
                          have hNextPc : base + BitVec.ofNat 64 curOff + 4#64 =
                              base + BitVec.ofNat 64 (curOff + 4) := by
                            rw [BitVec.add_assoc]; congr 1; bv_omega
                          rw [← arm64L0MachineOpt_wpAtEff_eq false]
                          refine L0Machine.wpAtEffAt_bind (arm64L0MachineOpt false)
                            (pc1 := base + BitVec.ofNat 64 curOff + 4#64)
                            (mid := (∃ₛ s' : _root_.Arm64.State, ∃ₛ mon' : Option (BitVec 64 × Nat), ∃ₛ env' : List Val,
                              ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                              L1StepRelMon (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                                (fs.withSpOffset st'.spOffset) st'.locMap st'.savedMap
                                st'.retState mon' env' tr' s' ∗
                              wpOpsM arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                (fun out _ => onExit out) mon' ops2 env' (fun mon'' env'' =>
                                  wpTermM arm64V4Arch .erased envCtx blkId jump post tailPost mon'' term env'')) ∗
                              FrameStep) ?_ ?_
                          · have hWpApp := wpOpsM_append arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                              (fun out _ => onExit out) mon ops1 ops2 env (fun mon'' env'' =>
                                wpTermM arm64V4Arch .erased envCtx blkId jump post tailPost mon'' term env'')
                            rw [← hApp, hWpApp]
                            refine Entails.trans (sepConj_mono_left _
                              (l1Ctx_dup_step_erased (useTpidr := false) hCodeAt)) ?_
                            refine Entails.trans
                              (Q := (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                                arm64ModeCtx .erased ∗ arm64DecodedAt (base + BitVec.ofNat 64 curOff) insn ∗
                                L1StepRelMon (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                                  (fs.withSpOffset st.spOffset) st.locMap st.savedMap st.retState mon env tr s ∗
                                wpOpsM arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                  (fun out _ => onExit out) mon ops1 env (fun mon' env' =>
                                    wpOpsM arm64V4Arch .erased envCtx { tlsBase := tp } fs.ab
                                      (fun out _ => onExit out) mon' ops2 env' (fun mon'' env'' =>
                                        wpTermM arm64V4Arch .erased envCtx blkId jump post tailPost mon'' term env''))) ∗
                                FrameStep)
                              (by dsimp only [FrameStep, R, StackRem]; sep_perm) ?_
                            exact L0Machine.wpAtEffAt_frame (arm64L0MachineOpt false) FrameStep hSimInsn
                          · rw [hNextPc]; simp only [sepExists_sepConj_left]
                            apply sepExists_elim; intro s'; apply sepExists_elim; intro mon'
                            apply sepExists_elim; intro env'; apply sepExists_elim; intro tr'
                            refine Entails.trans ?_
                              (by rw [arm64L0MachineOpt_wpAtEff_eq]
                                  exact ih (curOff + 4) st' ops2 mon' env' tr' s' hChk)
                            dsimp only [FrameStep, R, StackRem]; sep_perm
                    · have hIrrF : insnPcIrrel insn = false := Bool.eq_false_iff.mpr hIrr
                      simp only [hIrrF, Bool.not_false, Bool.true_or, ↓reduceIte] at hChk; cases hChk
          · have hBoundsF : decide (curOff % 4 = 0 ∧ curOff + 4 ≤ atom.bytes.length) = false :=
              decide_eq_false hBounds
            simp only [hBoundsF, Bool.not_false, ↓reduceIte] at hChk; cases hChk

private def monMask (m : Option (BitVec 64 × Nat)) (need : Bool) : Option (BitVec 64 × Nat) :=
  if need then m else none

private theorem arm64_l1StepRelMon_none_eq
    (cfg : Arm64CallCfg) (cc : CallConv Arm64Loc) (fs : FrameState Arm64Loc)
    (locMap : LocMap Arm64Loc) (savedMap : PreservedMap Arm64Loc) (retState : SavedLocState)
    (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State) :
    L1StepRelMon (arm64L0MachineOpt false) .erased cfg cc fs locMap savedMap retState none env tr s =
      L1StepRel (arm64L0MachineOpt false) .erased cfg cc fs locMap savedMap retState env tr s :=
  l1StepRelMon_none_eq (arm64L0MachineOpt false) .erased cfg cc fs locMap savedMap retState env tr s

private theorem arm64AtomBridge_abiLowerSoundTermMonOptCoreCpu
    (tpidrMode : Option Dfrac)
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat)
    (calleeStack : Arm64AtomCalleeDesc → Nat)
    (indCalleeStack : Arm64IndCallDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64AtomLlscCpu atom ccTable hints fn = true)
    (hCpu : hints.reqCpu ≠ .baseline →
      ctx ⊢ AtomSep.cpuProp (fun c => AtomSep.cpuProfileSupports hints.reqCpu c = true))
    (hNoTp : tpidrMode = none → checkAtomNoMrsTpidr atom hints = true ∨ fnUsesTlsBase fn = false)
    (hNoSvc : tpidrMode = some .discarded ∨
      (tpidrMode = none ∧ checkAtomNoTpidr atom hints = true) ∨
      fnUsesSyscall fn = false)
    (hStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.maxCalleeStack → calleeStack d ≤ maxCalleeStack)
    (hTailStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      calleeStack d ≤ hints.frameSize + maxCalleeStack)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False)
    (hIndStackLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.maxCalleeStack →
      indCalleeStack d ≤ maxCalleeStack)
    (hTailIndStackLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      indCalleeStack d ≤ hints.frameSize + maxCalleeStack)
    (hIndExtEmpty : ∀ d ∈ hints.indCalleesExt, False)
    (hNoTailInd : hints.tailAllocIndCallees = [])
    (hTailTop :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true ∨
      (∀ d ∈ hints.callees, d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks))
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend)
    (hSyms : ∀ (desc : Arm64AtomSymDesc), desc ∈ hints.syms →
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend)
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)))
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec))
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16))
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target))
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target))
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64) :
    ∀ (tp : BitVec 64) (rb : MachineRegs)
      (cap : Nat) (post tailPost : List Val → SepProp),
      rb.sp.toNat % 16 = 0 → hints.frameSize + maxCalleeStack ≤ cap →
      ∃ ab : AllocaId → BitVec 64,
        FrameChunksAbLayout hints.frameSize hints.chunks ab ∧
        Reaches onExit (pl.atomAddr atom.id)
          ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
            (allocaRes fn.allocas ab -∗
              uninitBupd arm64V4Arch.logic
                (wpFnTermM arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
                  (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                  (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                  (fun out _ => onExit out) (readCallConvArgs cc rb)))) ∗
           tpidrOpt tpidrMode tp)
          (fun pc' => (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp cap ∗
            (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∗
           tpidrOpt tpidrMode tp) := by
  unfold checkArm64AtomLlscCpu checkArm64AtomHeaderForCpu at hChk
  rw [hcc] at hChk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at hChk
  rcases hChk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hNotGo, hAlignAtom⟩, hFrameMod⟩, hFrameBytes⟩, hFrameBound⟩, hChunksAlloc⟩,
    _hSpillsChk⟩, hNoSlot⟩, hStackAl16⟩, hNodup⟩, hLenEq⟩, hEntryChk⟩, hFixOk⟩, hAllBlocksChk⟩
  have hBaseOffEq : hints.frameBaseOff = -(hints.frameSize : Int) := by
    simp [Arm64AtomHints.frameBaseOff, hNotGo]
  have hRedBytesEq : hints.redZoneBytes = 0 := by
    simp [Arm64AtomHints.redZoneBytes, hNotGo]
  have hEntryBaseEq : ∀ sp, hints.stackEntryBase sp = sp := fun sp => by
    simp [Arm64AtomHints.stackEntryBase, hNotGo]
  have hRemBaseEq : ∀ sp, hints.stackRemBase sp = sp - BitVec.ofNat 64 hints.frameSize := fun sp => by
    simp [Arm64AtomHints.stackRemBase, Arm64AtomHints.stackEntryBase, hNotGo]
  cases hEntryH : hints.blocks[fn.entry]? with
  | none => rw [hEntryH] at hEntryChk; simp at hEntryChk
  | some eh =>
    rw [hEntryH] at hEntryChk
    cases hEntryB : fn.blocks[fn.entry]? with
    | none => rw [hEntryB] at hEntryChk; simp at hEntryChk
    | some eb =>
      rw [hEntryB] at hEntryChk
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hEntryChk
      rcases hEntryChk with ⟨⟨⟨⟨⟨⟨⟨⟨hEhNotDead, hEhOff0⟩, hEbParamsLen⟩, hEhLocsEq⟩, hEhSp0⟩,
        hEhSavedEq⟩, hEhRetEq⟩, hEhFsPerm⟩, hEhD64Empty⟩
      have hEhLocs : eh.entryLocs = @LocMap.ofParams Arm64Loc arm64LocDecEq cc.argLocs :=
        arm64LocMapEq_sound' hEhLocsEq
      have hEhSaved : eh.saved = @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc :=
        arm64SavedMapEq_sound' hEhSavedEq
      have hEhRet : eh.retState = .inReg := by
        cases h : eh.retState <;> simp [h, SavedLocState.beq] at hEhRetEq; rfl
      have hEhD64Nil : eh.d64Spills = [] := List.isEmpty_iff.mp hEhD64Empty
      intro tp rb cap post tailPost hSpAl hCap
      by_cases hSpLt : rb.sp.toNat < hints.frameSize + maxCalleeStack
      · refine ⟨frameChunksAb 0xfffffffffffffff0#64 hints.frameSize hints.chunks,
          ⟨0xfffffffffffffff0#64, by decide, rfl⟩, ?_⟩
        rw [reaches_iff_reachesEff_erased]
        apply reachesEff_of_wpAtEff
        refine Entails.trans (Q := StackBelow rb.sp cap ∗ _) (by sep_perm) ?_
        refine Entails.trans (sepConj_mono_left _ (stackBelow_alloc hCap)) ?_
        refine Entails.trans (Q := ⌜hints.frameSize + maxCalleeStack ≤ rb.sp.toNat⌝ ∗ _) (by sep_perm)
          (pure_sepConj_elim_left fun hLe => by omega)
      let ab : AllocaId → BitVec 64 := frameChunksAb rb.sp hints.frameSize hints.chunks
      refine ⟨ab, ⟨rb.sp, hSpAl, rfl⟩, ?_⟩
      rw [reaches_iff_reachesEff_erased]
      apply reachesEff_of_wpAtEff
      have hFrameLeCap : hints.frameSize ≤ cap := by omega
      let PadRes := frameChunksPadRes rb.sp (-(hints.frameSize : Int)) hints.chunks
      let StackRem := StackBelow (rb.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗ PadRes
      let initFreeSlots := frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks
      refine Entails.trans (Q := StackBelow rb.sp cap ∗ _) (by sep_perm) ?_
      refine Entails.trans (sepConj_mono_left _ (stackBelow_alloc hFrameLeCap)) ?_
      refine Entails.trans (Q := ⌜hints.frameSize ≤ rb.sp.toNat⌝ ∗ _) (by sep_perm)
        (pure_sepConj_elim_left fun hFrameLeSp => ?_)
      have hTopBytesLe : frameChunksTopNonAllocaBytes hints.chunks ≤ hints.frameSize :=
        hFrameBytes ▸ frameChunksTopNonAllocaBytes_le hints.chunks
      have hTopSplit :
          let topBytes := frameChunksTopNonAllocaBytes hints.chunks
          topBytes ≤ rb.sp.toNat ∧ topBytes ≤ 2 ^ 64 ∧
          ∃ R : SepProp,
            (frameChunksPadRes rb.sp (-(hints.frameSize : Int)) hints.chunks ∗
              freeSlotsRes rb.sp (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)) =
            (R ∗ ptsToUninit (rb.sp - BitVec.ofNat 64 topBytes) topBytes) :=
        ⟨by omega, by omega,
          frameChunks_split_topNonAlloca rb.sp hints.chunks (-(hints.frameSize : Int))
            (by omega) (by omega)⟩
      have hCarve : ptsToUninit (rb.sp - BitVec.ofNat 64 hints.frameSize) hints.frameSize =
          (allocaRes fn.allocas ab ∗ PadRes ∗ freeSlotsRes rb.sp initFreeSlots) :=
        carve_frameChunks_eq (entrySp := rb.sp) hFrameBytes hFrameBound hChunksAlloc hFrameLeSp
      have hReclaim : (StackBelow (rb.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
          allocaRes fn.allocas ab ∗ PadRes ∗ freeSlotsRes rb.sp initFreeSlots) =
          StackBelow rb.sp cap := by
        have hRearr : (StackBelow (rb.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
            allocaRes fn.allocas ab ∗ PadRes ∗ freeSlotsRes rb.sp initFreeSlots) =
            (StackBelow (rb.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
              (allocaRes fn.allocas ab ∗ PadRes ∗ freeSlotsRes rb.sp initFreeSlots)) :=
          Entails.antisymm (by sep_perm) (by sep_perm)
        rw [hRearr, ← hCarve]
        have hCapEq : cap - hints.frameSize + hints.frameSize = cap := by omega
        simpa [hCapEq] using stackBelow_free_uninit (rem := cap - hints.frameSize) hFrameLeSp
      rw [hCarve]
      let retTarget : BitVec 64 → SepProp := fun pc' =>
        (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∗
        tpidrOpt tpidrMode tp
      let innerTarget : BitVec 64 → SepProp := fun pc' => |==> retTarget pc'
      let Φ : Option (BitVec 64 × Nat) → BlockId → List Val → SepProp := fun mon b vs =>
        ∀ₛ bh : Arm64AtomBlockHint, ∀ₛ fs : FrameState Arm64Loc,
        ∀ₛ tr : List (AsmCore.Effect RegWidth), ∀ₛ s : _root_.Arm64.State,
          ⌜hints.blocks[b]? = some bh ∧ FsCompatOpt false rb ab fs⌝ -∗
          l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) -∗
          L1StepRelMon (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset bh.spOff)
            bh.entryLocs bh.saved bh.retState (monMask mon (blockNeedsMon fn b)) vs.reverse tr s -∗
          StackRem -∗
          freeSlotsRes rb.sp bh.freeSlots -∗
          d64SpillsRes fs bh.d64Spills -∗
          tpidrOpt tpidrMode tp -∗
          WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 bh.off) innerTarget
      have hExitArm : ∀ (fs' : FrameState Arm64Loc) (pc' : BitVec 64),
          FsCompatOpt false rb ab fs' →
          (L1ExitRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc fs'
            (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets)) (fun _ => ⌜False⌝) pc' ∗
            StackRem ∗ freeSlotsRes rb.sp initFreeSlots ∗ tpidrOpt tpidrMode tp) ⊢
          innerTarget pc' := by
        intro fs' pc' hCompat'
        have hStackBack : (StackRem ∗ freeSlotsRes rb.sp initFreeSlots ∗ allocaRes fn.allocas ab) =
            StackBelow rb.sp cap := by
          have hRearr : (StackRem ∗ freeSlotsRes rb.sp initFreeSlots ∗ allocaRes fn.allocas ab) =
              (StackBelow (rb.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                (allocaRes fn.allocas ab ∗ PadRes ∗ freeSlotsRes rb.sp initFreeSlots)) := by
            dsimp only [StackRem, PadRes]; exact Entails.antisymm (by sep_perm) (by sep_perm)
          rw [hRearr, ← hCarve]
          have hCapEq : cap - hints.frameSize + hints.frameSize = cap := by omega
          simpa [hCapEq] using stackBelow_free_uninit (rem := cap - hints.frameSize) hFrameLeSp
        simp only [L1ExitRel, L1TailRel, v4_sepOr]
        refine Entails.trans (Entails.of_eq (sepOr_sepConj_left _ _ _)) ?_
        refine sepOr_elim ?_
          (Entails.trans (sepConj_mono_left _ (l1RetRel_false_elim (useTpidr := false) (Q := ⌜False⌝)))
            (pure_sepConj_elim_left False.elim))
        simp only [L1RetRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn,
          v4_tlsBase, v4_sepConj, v4_pure, v4_emp, v4_sepExistsT, hNoSlot, Bool.false_eq_true, ↓reduceIte]
        simp only [sepExists_sepConj_left]
        apply sepExists_elim; intro sRet
        apply sepExists_elim; intro retVals
        apply sepExists_elim; intro trRet
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun hEx => ?_
        rcases hEx with ⟨hPcRet, hRetsRet, hPresRet, hSpRet, _hTlsRet⟩
        let rb' := MachineRegs.ofState sRet
        have hPresRel : CalleeSavedPreserved rb rb' := by
          refine calleeSavedPreserved_of_fsCompat hCompat' hPres ?_ ?_
          · intro l hl hneSp
            exact (Arm64Loc.readMachineRegs_ofState sRet l).trans (hPresRet l hl hneSp)
          · exact hSpRet
        have hRetsEq : retVals = readCallConvRets cc rb' := by
          rw [← hRetsRet, readCallConvRets]
          apply List.map_congr_left; intro l _
          exact (Arm64Loc.readMachineRegs_ofState sRet l).symm
        have hStateRet : arm64StateOwnOpt false sRet = regsOwn rb' := by
          simp [arm64StateOwnOpt, arm64TpidrOwnOpt, rb']
        rw [hStateRet, hRetsEq]
        dsimp only [innerTarget, retTarget]
        refine Entails.trans
          (Q := (|==> (allocaRes fn.allocas ab ∗ post (readCallConvRets cc rb'))) ∗
            ((regsOwn rb' ∗ StackRem ∗ freeSlotsRes rb.sp initFreeSlots) ∗ tpidrOpt tpidrMode tp))
          (by change ((regsOwn rb' ∗ emp ∗ emp ∗
                |==> (allocaRes fn.allocas ab ∗ post (readCallConvRets cc rb'))) ∗
                StackRem ∗ freeSlotsRes rb.sp initFreeSlots ∗ tpidrOpt tpidrMode tp) ⊢ _; sep_perm)
          (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
        refine Entails.trans
          (Q := (regsOwn rb' ∗ (StackRem ∗ freeSlotsRes rb.sp initFreeSlots ∗
            allocaRes fn.allocas ab) ∗ post (readCallConvRets cc rb')) ∗ tpidrOpt tpidrMode tp)
          (by sep_perm) (sepConj_mono_left _ ?_)
        rw [hStackBack]
        refine pure_sepConj_intro_left (hPcRet.trans (fsCompatOpt_retAddr hCompat')) ?_
        refine Entails.trans ?_ (sepExists_intro _ rb')
        refine pure_sepConj_intro_left hPresRel ?_
        exact sepConj_mono_right _ (sepConj_mono_right _ (sepOr_intro_left _ _))
      have hJumpPhi : ∀ (mon' : Option (BitVec 64 × Nat)) (tgt : BlockId) (tgtArgs : List Val) (tgtBh : Arm64AtomBlockHint)
          (fs' : FrameState Arm64Loc) (tr' : List (AsmCore.Effect RegWidth)) (s' : _root_.Arm64.State),
          hints.blocks[tgt]? = some tgtBh → FsCompatOpt false rb ab fs' →
          (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
            L1StepRelMon (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs'.withSpOffset tgtBh.spOff)
              tgtBh.entryLocs tgtBh.saved tgtBh.retState mon' tgtArgs.reverse tr' s' ∗
            StackRem ∗ freeSlotsRes rb.sp tgtBh.freeSlots ∗
            d64SpillsRes fs' tgtBh.d64Spills ∗ tpidrOpt tpidrMode tp ∗
            Φ mon' tgt tgtArgs) ⊢
          WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 tgtBh.off) innerTarget := by
        intro mon' tgt tgtArgs tgtBh fs' tr' s' hTgtBh hCompat'
        let W := ⌜hints.blocks[tgt]? = some tgtBh ∧ FsCompatOpt false rb ab fs'⌝ -∗
          l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) -∗
          L1StepRelMon (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs'.withSpOffset tgtBh.spOff)
            tgtBh.entryLocs tgtBh.saved tgtBh.retState (monMask mon' (blockNeedsMon fn tgt)) tgtArgs.reverse tr' s' -∗
          StackRem -∗
          freeSlotsRes rb.sp tgtBh.freeSlots -∗
          d64SpillsRes fs' tgtBh.d64Spills -∗
          tpidrOpt tpidrMode tp -∗
          WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 tgtBh.off) innerTarget
        have hElim : Φ mon' tgt tgtArgs ⊢ W :=
          Entails.trans (sepForall_elim _ tgtBh)
            (Entails.trans (sepForall_elim _ fs')
              (Entails.trans (sepForall_elim _ tr') (sepForall_elim _ s')))
        have hDischarge :
            (W ∗
              l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
              L1StepRelMon (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs'.withSpOffset tgtBh.spOff)
                tgtBh.entryLocs tgtBh.saved tgtBh.retState (monMask mon' (blockNeedsMon fn tgt)) tgtArgs.reverse tr' s' ∗
              StackRem ∗ freeSlotsRes rb.sp tgtBh.freeSlots ∗
              d64SpillsRes fs' tgtBh.d64Spills ∗ tpidrOpt tpidrMode tp) ⊢
            WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 tgtBh.off) innerTarget := by
          dsimp only [W]
          have hMP : ∀ {A B C : SepProp}, ((A -∗ B) ∗ A ∗ C) ⊢ (B ∗ C) := fun {A B C} =>
            Entails.trans (Entails.of_eq (sepConj_assoc _ _ _).symm) (sepConj_mono_left C (sepImp_mp A B))
          refine Entails.trans (sepConj_mono_left _ (sepImp_elim_pure ⟨hTgtBh, hCompat'⟩)) ?_
          refine Entails.trans hMP (Entails.trans hMP (Entails.trans hMP
            (Entails.trans hMP (Entails.trans hMP (sepImp_mp _ _)))))
        cases hNeed : blockNeedsMon fn tgt with
        | true =>
            refine Entails.trans ?_ hDischarge
            refine Entails.trans (Q := Φ mon' tgt tgtArgs ∗ _) (by dsimp only [StackRem, monMask]; simp only [hNeed, ↓reduceIte]; sep_perm)
              (sepConj_mono_left _ hElim)
        | false =>
            refine Entails.trans (Q :=
              L1StepRelMon (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs'.withSpOffset tgtBh.spOff)
                tgtBh.entryLocs tgtBh.saved tgtBh.retState mon' tgtArgs.reverse tr' s' ∗
              (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
                StackRem ∗ freeSlotsRes rb.sp tgtBh.freeSlots ∗
                d64SpillsRes fs' tgtBh.d64Spills ∗ tpidrOpt tpidrMode tp ∗
                Φ mon' tgt tgtArgs)) (by dsimp only [StackRem]; sep_perm) ?_
            rw [← arm64L0MachineOpt_wpAtEff_eq false]
            refine l1StepRelMon_forget_wpAtEff (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
              (fs'.withSpOffset tgtBh.spOff) tgtBh.entryLocs tgtBh.saved tgtBh.retState mon' tgtArgs.reverse tr' s' ?_
            rw [arm64L0MachineOpt_wpAtEff_eq]
            refine Entails.trans ?_ hDischarge
            refine Entails.trans (Q := Φ mon' tgt tgtArgs ∗ _)
              (by dsimp only [StackRem, monMask]; simp only [hNeed, Bool.false_eq_true, ↓reduceIte]
                  rw [arm64_l1StepRelMon_none_eq]; change (_ ∗ _) ⊢ _; sep_perm)
              (sepConj_mono_left _ hElim)
      have hIndStep : ∀ (m : Option (BitVec 64 × Nat)) (b : BlockId) (vs : List Val),
          wpBlockStepM arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
            (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
            (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
            (fun out _ => onExit out) Φ m b vs ⊢ Φ m b vs := by
        intro m b vs
        refine sepForall_intro fun bh => sepForall_intro fun fs =>
          sepForall_intro fun tr => sepForall_intro fun s =>
          sepImp_intro (pure_sepConj_elim_right fun ⟨hBh, hCompat⟩ =>
          sepImp_intro (sepImp_intro (sepImp_intro (sepImp_intro (sepImp_intro (sepImp_intro ?_))))))
        unfold wpBlockStepM
        cases hBlk : fn.blocks[b]? with
        | none =>
            simp only [v4_pure]
            exact Entails.trans (Q := ⌜False⌝ ∗ _) (by sep_perm) (pure_sepConj_elim_left False.elim)
        | some blk =>
            simp only [arm64V4Arch_emitLeak_erased, v4_sepConj, emp_sepConj]
            have hBlkOk := checkArm64AtomLlscAllBlocksAux_getElem? atom ccTable cc hints fn
              (mcfgOfBase 0#64 fn.entry hints.blocks) initFreeSlots hints.blocks fn.blocks
              hAllBlocksChk b bh blk hBh hBlk
            have hBlkMem : blk ∈ fn.blocks := List.mem_of_getElem? hBlk
            have hBhMem : bh ∈ hints.blocks := List.mem_of_getElem? hBh
            unfold checkArm64AtomLlscBlock at hBlkOk
            cases hDead : bh.dead with
            | true =>
                rw [hDead] at hBlkOk
                simp only [↓reduceIte, Bool.and_eq_true, List.isEmpty_iff] at hBlkOk
                rcases hBlkOk with ⟨⟨_, hOpsNil⟩, hTermUnr⟩
                cases hT : blk.term <;> simp [hT] at hTermUnr
                rw [hOpsNil]
                simp only [wpOpsM, wpTermM, wpTerm, v4_pure]
                exact Entails.trans (Q := ⌜False⌝ ∗ _) (by sep_perm) (pure_sepConj_elim_left False.elim)
            | false =>
                rw [hDead] at hBlkOk
                simp only [Bool.false_eq_true, ↓reduceIte] at hBlkOk
                let stInit : Arm64StepState :=
                  { locMap := bh.entryLocs, spOffset := bh.spOff, savedMap := bh.saved,
                    retState := bh.retState, spills := hints.spills }
                have hAbFs : fs.ab = ab := fsCompatOpt_ab hCompat
                cases hPlain : blockIsPlainMon fn blk with
                | true =>
                    -- Non-LL/SC block: delegate directly to `checkArm64AtomBlockInsns_sound`!
                    rw [hPlain] at hBlkOk
                    simp only [↓reduceIte] at hBlkOk
                    unfold checkArm64AtomBlock at hBlkOk
                    rw [hDead] at hBlkOk
                    simp only [Bool.false_eq_true, ↓reduceIte] at hBlkOk
                    cases hStop : bh.stop with
                    | true => rw [hStop] at hBlkOk; simp at hBlkOk
                    | false =>
                    rw [hStop] at hBlkOk
                    simp only [Bool.false_eq_true, ↓reduceIte] at hBlkOk
                    cases hUndef : checkArm64AtomUndefLocs cc bh.undefLocs stInit blk.ops with
                    | none => rw [hUndef] at hBlkOk; simp at hBlkOk
                    | some uRes =>
                    rcases uRes with ⟨st1, ops1⟩
                    rw [hUndef] at hBlkOk; simp only [] at hBlkOk
                    unfold blockIsPlainMon at hPlain
                    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hPlain
                    rcases hPlain with ⟨hNoStxrOps, hNoNeedSucc⟩
                    have hBlkNoStxr : ∀ o ∈ blk.ops, opHasStoreExcl o = false :=
                      opsHaveStoreExcl_false_mem hNoStxrOps
                    have hTermEq : ∀ mon' env',
                        wpTermM arm64V4Arch .erased envCtx b Φ
                          (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                          (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                          mon' blk.term env' =
                        wpTerm arm64V4Arch .erased envCtx b (Φ none)
                          (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                          (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                          blk.term env' := by
                      intro mon' env'
                      apply arm64_wpTerm_congr_jump
                      intro tgt hTgt
                      have hTgtF : blockNeedsMon fn tgt = false := by
                        cases hN : blockNeedsMon fn tgt with
                        | false => rfl
                        | true =>
                            exfalso
                            have hAny : (termTargets blk.term).any (blockNeedsMon fn) = true :=
                              List.any_eq_true.mpr ⟨tgt, hTgt, hN⟩
                            rw [hNoNeedSucc] at hAny; cases hAny
                      funext args
                      simp only [Φ, monMask, hTgtF, Bool.false_eq_true, ↓reduceIte]
                    have hWpEq :
                        wpOpsM arm64V4Arch .erased envCtx { tlsBase := tp } ab (fun out _ => onExit out)
                          m blk.ops vs.reverse (fun mon' env' =>
                            wpTermM arm64V4Arch .erased envCtx b Φ
                              (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                              (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                              mon' blk.term env') =
                        wpOps arm64V4Arch .erased envCtx { tlsBase := tp } ab (fun out _ => onExit out)
                          blk.ops vs.reverse (fun env' =>
                            wpTerm arm64V4Arch .erased envCtx b (Φ none)
                              (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                              (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                              blk.term env') := by
                      have h1 : (fun mon' env' =>
                          wpTermM arm64V4Arch .erased envCtx b Φ
                            (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                            (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                            mon' blk.term env') =
                          (fun _ env' =>
                            wpTerm arm64V4Arch .erased envCtx b (Φ none)
                              (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                              (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                              blk.term env') := by
                        funext mon' env'; exact hTermEq mon' env'
                      rw [h1]
                      exact arm64_wpOpsM_eq_wpOps_of_noStoreExcl envCtx { tlsBase := tp } ab
                        (fun out _ => onExit out) blk.ops m vs.reverse _ hBlkNoStxr
                    rw [hWpEq]
                    refine Entails.trans (Q := L1StepRelMon (arm64L0MachineOpt false) .erased
                      { tlsBase := tp } cc (fs.withSpOffset bh.spOff) bh.entryLocs bh.saved bh.retState
                      (monMask m (blockNeedsMon fn b)) vs.reverse tr s ∗ _) (by sep_perm) ?_
                    rw [← arm64L0MachineOpt_wpAtEff_eq false]
                    refine l1StepRelMon_forget_wpAtEff (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
                      (fs.withSpOffset bh.spOff) bh.entryLocs bh.saved bh.retState
                      (monMask m (blockNeedsMon fn b)) vs.reverse tr s ?_
                    rw [arm64L0MachineOpt_wpAtEff_eq]
                    change (_ ∗ _) ⊢ _
                    have hOps1Sub := checkArm64AtomUndefLocs_ops_sub cc bh.undefLocs stInit st1 blk.ops ops1 hUndef
                    have hLiveBlk : ∀ i < bh.insnsLen, isLiveAtomOffset hints (bh.off + i * 4) := fun i hi =>
                      isLiveAtomOffset_of_block hBhMem hDead (Nat.le_add_right _ _) (by omega)
                    have hBlkNoTp : tpidrMode = none →
                        checkAtomNoMrsTpidrBlockInsns atom bh.insnsLen bh.off = true ∨
                        ops1.all (fun o => !opUsesTlsBase o) = true := fun hF => by
                      rcases hNoTp hF with hAll | hNoTlsFn
                      · left
                        unfold checkAtomNoMrsTpidr at hAll
                        have h1 := List.all_eq_true.mp hAll bh hBhMem
                        simpa only [hDead, Bool.false_eq_true, ↓reduceIte] using h1
                      · right
                        have hBlkAll := fnUsesTlsBase_block_ops hNoTlsFn hBlkMem
                        exact List.all_eq_true.mpr fun o ho => List.all_eq_true.mp hBlkAll o (hOps1Sub o ho)
                    have hBlkNoSvc : (false : Bool) = true ∨ tpidrMode = some .discarded ∨
                        (tpidrMode = none ∧ checkAtomNoTpidrBlockInsns atom bh.insnsLen bh.off = true) ∨
                        ops1.all (fun o => !opUsesSyscall o) = true := by
                      rcases hNoSvc with h | ⟨hN, hAll⟩ | hNoSvcFn
                      · exact Or.inr (Or.inl h)
                      · refine Or.inr (Or.inr (Or.inl ⟨hN, ?_⟩))
                        unfold checkAtomNoTpidr at hAll
                        have h1 := List.all_eq_true.mp hAll bh hBhMem
                        simpa only [hDead, Bool.false_eq_true, ↓reduceIte] using h1
                      · right; right; right
                        have hBlkAll := fnUsesSyscall_block_ops hNoSvcFn hBlkMem
                        exact List.all_eq_true.mpr fun o ho => List.all_eq_true.mp hBlkAll o (hOps1Sub o ho)
                    let FrameBlk := StackRem ∗ freeSlotsRes rb.sp bh.freeSlots ∗
                      d64SpillsRes fs bh.d64Spills ∗ tpidrOpt tpidrMode tp
                    have hBlockSim := checkArm64AtomBlockInsns_sound (tpidrMode := tpidrMode)
                      (exactPres := false) (svcNoTpidr := false) (outerFlavor := .sysv) (trackSlots := false)
                      (atom := atom) (pl := pl) (ctx := ctx) (ccTable := ccTable) (cc := cc)
                      (hints := hints) (fn := fn) (onExit := onExit) (onUnwind := fun _ => ⌜False⌝) (envCtx := envCtx) (tp := tp)
                      (rb0 := rb) (cap := cap) (maxCalleeStack := maxCalleeStack)
                      (calleeStack := calleeStack) (tailAllocStack := calleeStack)
                      (indCalleeStack := indCalleeStack)
                      (indCalleeExtStack := fun d => d.stackNeed) (tailAllocIndStack := fun d => d.stackNeed)
                      (ab := ab) (blkId := b) (blkOps := blk.ops) (term := blk.term)
                      (post := fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                      (tailPost := fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                      (jump := Φ none) (cont := innerTarget)
                      ⟨blk, hBlkMem, rfl, rfl⟩
                      hAlignAtom hFrameMod hSpAl (by rw [hRedBytesEq]; omega)
                      (fun h => Bool.noConfusion (hNotGo.symm.trans h))
                      (by rw [hBaseOffEq]; rfl) hCap hStackLe hTailStackLe
                      (fun d hd => False.elim (hNoTailAlloc d hd))
                      hIndStackLe hTailIndStackLe
                      (fun d hd => False.elim (hIndExtEmpty d hd))
                      (fun d hd => False.elim (hIndExtEmpty d hd))
                      (fun d hd => by rw [hNoTailInd] at hd; cases hd)
                      (fun _ => hPres) (fun h => by cases h) hChunksAlloc
                      (by rw [hRemBaseEq, hBaseOffEq, hEntryBaseEq]; exact hReclaim)
                      (fun _ => by rw [hBaseOffEq]; exact hTopSplit) hCode
                      (fun _ => hVen)
                      hDataRefs hSyms hGotRefs hGotPairs hTlsDescRefs
                      (fun _ desc calleeCc sig spec _ hd hCc hSig hCall =>
                        let h := hCalls desc calleeCc sig spec hd hCc hSig hCall
                        ⟨h.1, Entails.trans h.2 (Entails.trans FnSpecAt.toCallSpecAtSp_of_toCallSpec
                          (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩)))⟩)
                      (fun h => Bool.noConfusion (hNotGo.symm.trans h))
                      (fun _ desc calleeCc targetPc spec hd hCc hCall =>
                        let ⟨s, sig, h1, h2, hf⟩ := hIndCalls desc calleeCc targetPc spec hd hCc hCall
                        ⟨s, sig, h1, h2, Entails.trans (Entails.trans hf (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩)))
                          UnwindFnSpecAt.toCallSpec_ind_of_toCallSpec⟩)
                      (fun h => Bool.noConfusion (hNotGo.symm.trans h))
                      (fun _ desc calleeCc sig fnPtr spec hd hCc hSig hCall =>
                        Entails.trans (hCallsInd desc calleeCc sig fnPtr spec hd hCc hSig hCall)
                          (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩)))
                      (fun h => Bool.noConfusion (hNotGo.symm.trans h))
                      (fun _ d _ _ _ _ hd => False.elim (hIndExtEmpty d hd))
                      (fun h => Bool.noConfusion (hNotGo.symm.trans h))
                      (fun _ d _ _ _ _ hd => by rw [hNoTailInd] at hd; cases hd)
                      hJumpTablesExt
                      (fun _ hNoAlloc => by
                        have hAlNil : fn.allocas = [] := allocas_nil_of_noLocalAlloca hChunksAlloc hNoAlloc
                        have hAlEmp : allocaRes fn.allocas ab = emp := by rw [hAlNil]; rfl
                        have hRecl := hReclaim; rw [hAlEmp] at hRecl
                        calc ((StackBelow (rb.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                                frameChunksPadRes rb.sp (-(hints.frameSize : Int)) hints.chunks) ∗
                                freeSlotsRes rb.sp (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks))
                            = (StackBelow (rb.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                                emp ∗ frameChunksPadRes rb.sp (-(hints.frameSize : Int)) hints.chunks ∗
                                freeSlotsRes rb.sp (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)) :=
                              Entails.antisymm (by sep_perm) (by sep_perm)
                          _ = StackBelow rb.sp cap := hRecl)
                      (fun _ _ pc' rb2 hNoAlloc hPc' hCs => by
                        dsimp only [innerTarget, retTarget]
                        have hAlNil : fn.allocas = [] := allocas_nil_of_noLocalAlloca hChunksAlloc hNoAlloc
                        have hAlEmp : allocaRes fn.allocas ab = emp := by rw [hAlNil]; rfl
                        refine Entails.trans
                          (Q := (|==> (allocaRes fn.allocas ab ∗ tailPost (readCallConvRets cc rb2))) ∗
                            (regsOwn rb2 ∗ StackBelow rb.sp cap ∗ tpidrOpt tpidrMode tp))
                          (by sep_perm) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
                        rw [hAlEmp]
                        refine Entails.trans
                          (Q := (regsOwn rb2 ∗ StackBelow rb.sp cap ∗ tailPost (readCallConvRets cc rb2)) ∗
                            tpidrOpt tpidrMode tp) (by sep_perm) (sepConj_mono_left _ ?_)
                        refine pure_sepConj_intro_left hPc' (Entails.trans ?_ (sepExists_intro _ rb2))
                        refine pure_sepConj_intro_left hCs ?_
                        exact sepConj_mono_right _ (sepConj_mono_right _ (sepOr_intro_right _ _)))
                      (fun _ _ _ _ hNonEmpty => absurd hNoTailInd hNonEmpty)
                      (fun _ => Or.inl ⟨fun _ => hTailTop.imp id (fun h => h.imp id (fun h d hd _ hst => h d hd hst)),
                        fun h => Bool.noConfusion (hNotGo.symm.trans h),
                        hNoTailAlloc,
                        fun _ desc calleeCc sig spec _ hd hCc hSig hCall =>
                          let h := hCalls desc calleeCc sig spec hd hCc hSig hCall
                          ⟨h.1, Entails.trans h.2 (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩))⟩,
                        fun h => Bool.noConfusion (hNotGo.symm.trans h),
                        fun pc' rb' hPc' hCs => by
                          rw [hRemBaseEq, hBaseOffEq]
                          dsimp only [innerTarget, retTarget]
                          refine Entails.trans
                            (Q := (|==> (allocaRes fn.allocas ab ∗ tailPost (readCallConvRets cc rb'))) ∗
                              (regsOwn rb' ∗
                                StackBelow (rb.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                                frameChunksPadRes rb.sp (-(hints.frameSize : Int)) hints.chunks ∗
                                freeSlotsRes rb.sp (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks) ∗
                                tpidrOpt tpidrMode tp))
                            (by sep_perm) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
                          refine Entails.trans
                            (Q := (regsOwn rb' ∗
                                (StackBelow (rb.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                                  allocaRes fn.allocas ab ∗
                                  frameChunksPadRes rb.sp (-(hints.frameSize : Int)) hints.chunks ∗
                                  freeSlotsRes rb.sp (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)) ∗
                                tailPost (readCallConvRets cc rb')) ∗ tpidrOpt tpidrMode tp)
                            (by sep_perm) (sepConj_mono_left _ ?_)
                          rw [hReclaim]
                          refine pure_sepConj_intro_left hPc' (Entails.trans ?_ (sepExists_intro _ rb'))
                          refine pure_sepConj_intro_left hCs ?_
                          exact sepConj_mono_right _ (sepConj_mono_right _ (sepOr_intro_right _ _))⟩)
                      (fun tgt tgtArgs tgtBh fs' tr' s' _ hTgtBh hCompat' _ => by
                        rw [hRemBaseEq, hBaseOffEq]
                        exact hJumpPhi none tgt tgtArgs tgtBh fs' tr' s' hTgtBh hCompat')
                      (fun fs' pc' hCompat' => by
                        rw [hRemBaseEq, hBaseOffEq]
                        exact hExitArm fs' pc' hCompat')
                      (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun _ _ => Entails.refl _) hCpu
                      bh.insnsLen bh.off st1 bh.freeSlots bh.d64Spills ops1 fs
                    have hUndefSound := checkArm64AtomUndefLocs_sound (useTpidr := false) (svcNoTpidr := false)
                      cc (effErased ∗ ctx) envCtx { tlsBase := tp } fs (fun out _ => onExit out)
                      (fun env' => wpTerm arm64V4Arch .erased envCtx b (Φ none)
                        (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                        (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets)) blk.term env')
                      FrameBlk
                      (WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 bh.off) innerTarget)
                      bh.undefLocs stInit st1 blk.ops ops1 vs.reverse tr s hUndef
                      (fun env1 => by
                        have hBS := hBlockSim env1 tr s hCompat (fun h => by cases h) hOps1Sub hLiveBlk (fun h => by cases h)
                          (by rw [hBaseOffEq]; exact hBlkOk) hBlkNoTp hBlkNoSvc
                        rw [hRemBaseEq, hBaseOffEq] at hBS
                        exact Entails.trans (by dsimp only [FrameBlk, StackRem]; sep_perm) hBS)
                    rw [hAbFs] at hUndefSound
                    exact Entails.trans (by dsimp only [FrameBlk, StackRem, stInit]; sep_perm) hUndefSound
                | false =>
                    -- LL/SC block: step via `checkArm64AtomBlockInsnsMon_sound`!
                    rw [hPlain] at hBlkOk
                    simp only [Bool.false_eq_true, ↓reduceIte] at hBlkOk
                    cases hStop : bh.stop with
                    | true => rw [hStop] at hBlkOk; simp at hBlkOk
                    | false =>
                    rw [hStop] at hBlkOk
                    simp only [Bool.not_false, Bool.true_and] at hBlkOk
                    cases hUndef : checkArm64AtomUndefLocs cc bh.undefLocs stInit blk.ops with
                    | none => rw [hUndef] at hBlkOk; simp at hBlkOk
                    | some uRes =>
                    rcases uRes with ⟨st1, ops1⟩
                    rw [hUndef] at hBlkOk; simp only [] at hBlkOk
                    have hLlscBlk : checkArm64AtomBlockInsnsMon atom cc hints
                        (mcfgOfBase 0#64 fn.entry hints.blocks) initFreeSlots blk.term
                        bh.freeSlots bh.d64Spills bh.insnsLen bh.off st1 ops1 = true := hBlkOk
                    let monIn : Option (BitVec 64 × Nat) := monMask m (blockNeedsMon fn b)
                    have hWpMonIn :
                        wpOpsM arm64V4Arch .erased envCtx { tlsBase := tp } ab (fun out _ => onExit out)
                          m blk.ops vs.reverse (fun mon' env' =>
                            wpTermM arm64V4Arch .erased envCtx b Φ
                              (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                              (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                              mon' blk.term env') =
                        wpOpsM arm64V4Arch .erased envCtx { tlsBase := tp } ab (fun out _ => onExit out)
                          monIn blk.ops vs.reverse (fun mon' env' =>
                            wpTermM arm64V4Arch .erased envCtx b Φ
                              (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                              (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                              mon' blk.term env') := by
                      cases hNeed : blockNeedsMon fn b with
                      | true => simp only [monIn, monMask, hNeed, ↓reduceIte]
                      | false =>
                          simp only [monIn, monMask, hNeed, Bool.false_eq_true, ↓reduceIte]
                          have hOpsNeedF := blockNeedsMonFixOk_getElem? hFixOk hBlk hNeed
                          exact arm64_wpOpsM_mon_irrel_of_not_opsNeedMon envCtx { tlsBase := tp } ab
                            (fun out _ => onExit out) ((termTargets blk.term).any (blockNeedsMon fn)) _
                            (fun hAllF m' env' => by
                              apply arm64_wpTerm_congr_jump
                              intro tgt hTgt
                              have hTgtF : blockNeedsMon fn tgt = false := by
                                cases hN : blockNeedsMon fn tgt with
                                | false => rfl
                                | true =>
                                    exfalso
                                    have hAny : (termTargets blk.term).any (blockNeedsMon fn) = true :=
                                      List.any_eq_true.mpr ⟨tgt, hTgt, hN⟩
                                    rw [hAllF] at hAny; cases hAny
                              funext args; simp only [Φ, monMask, hTgtF, Bool.false_eq_true, ↓reduceIte])
                            blk.ops m vs.reverse hOpsNeedF
                    rw [hWpMonIn]
                    let FrameBlk := StackRem ∗ freeSlotsRes rb.sp bh.freeSlots ∗
                      d64SpillsRes fs bh.d64Spills ∗ tpidrOpt tpidrMode tp
                    have hMonSim := checkArm64AtomBlockInsnsMon_sound tpidrMode atom pl ctx cc hints fn
                      onExit envCtx tp rb cap b blk.term
                      (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                      (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                      Φ innerTarget hAlignAtom hCode hCpu
                      bh.freeSlots bh.d64Spills fs
                      (fun mon' tgt tgtArgs tgtBh tr' s' _ hTgtBh =>
                        hJumpPhi mon' tgt tgtArgs tgtBh fs tr' s' hTgtBh hCompat)
                      (fun pc' => hExitArm fs pc' hCompat)
                      bh.insnsLen bh.off st1 ops1 monIn
                    have hUndefMon := checkArm64AtomUndefLocs_soundMon cc (effErased ∗ ctx) envCtx
                      { tlsBase := tp } fs (fun out _ => onExit out)
                      (fun mon' env' => wpTermM arm64V4Arch .erased envCtx b Φ
                        (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                        (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                        mon' blk.term env')
                      FrameBlk
                      (WpAtEff (fun out _ => onExit out) (pl.atomAddr atom.id + BitVec.ofNat 64 bh.off) innerTarget)
                      bh.undefLocs stInit st1 blk.ops ops1 monIn vs.reverse tr s hUndef
                      (fun env1 => Entails.trans (by dsimp only [FrameBlk, StackRem]; sep_perm)
                        (hMonSim env1 tr s hLlscBlk))
                    rw [hAbFs] at hUndefMon
                    exact Entails.trans (by dsimp only [FrameBlk, StackRem, stInit, monIn]; sep_perm) hUndefMon
      -- Instantiate `wpBlockTermM_ind` at `(none, fn.entry)`
      have hWpInd := wpBlockTermM_ind arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
        (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
        (fun out _ => onExit out) Φ hIndStep none fn.entry (readCallConvArgs cc rb)
      let s0 : _root_.Arm64.State := arm64ApplyRegs rb { (default : _root_.Arm64.State) with tpidrEl0 := tp }
      let fs0 : FrameState Arm64Loc :=
        { entrySp := rb.sp, spOffset := 0, ab := ab, retAddr := rb.x30,
          savedPreserved := Arm64Loc.readMachineRegs rb }
      have hRb0Eq : MachineRegs.ofState s0 = rb := arm64ApplyRegs_ofState _ _
      have hS0Read : ∀ l : Arm64Loc, Arm64Loc.readLoc s0 l = Arm64Loc.readMachineRegs rb l := by
        intro l; rw [← Arm64Loc.readMachineRegs_ofState s0, hRb0Eq]
      have hS0Sp : s0.sp = rb.sp := by
        have := congrArg MachineRegs.sp hRb0Eq; simpa [MachineRegs.ofState] using this
      have hS0Tls : s0.tpidrEl0 = tp := by simp [s0, arm64ApplyRegs_tpidr]
      have hEntryMatch : @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
          eh.entryLocs (readCallConvArgs cc rb).reverse s0 := by
        rw [hEhLocs]
        have hNodup' : cc.argLocs.Nodup := arm64LocsNodup_sound cc.argLocs hNodup
        have hMapEq : cc.argLocs.map (Arm64Loc.readLoc s0) = readCallConvArgs cc rb := by
          apply List.map_congr_left; intro l _; exact hS0Read l
        exact @LocMap.envMatches_ofParams _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
          cc.argLocs (readCallConvArgs cc rb) s0 hNodup' hMapEq
      have hEntrySaved : (emp : SepProp) ⊢ PreservedMap.interp (arm64L0MachineOpt false) fs0 eh.saved s0 := by
        rw [hEhSaved]
        exact PreservedMap.of_preservedMatch (arm64L0MachineOpt false) cc fs0 s0 (fun l _ _ => hS0Read l)
      have hEntryRet : (emp : SepProp) ⊢ retAddrRes (arm64L0MachineOpt false) cc fs0 eh.retState s0 := by
        rw [hEhRet]
        simp only [retAddrRes, l0_readLoc, l0_lrLoc, v4_pure, hNoSlot, Bool.false_eq_true, ↓reduceIte]
        have hX30 : Arm64Loc.readLoc s0 .x30 = .int .w64 rb.x30 := by rw [hS0Read]; rfl
        exact pure_intro hX30
      have hEntryStepRel : regsOwn rb ⊢
          L1StepRelMon (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs0.withSpOffset eh.spOff)
            eh.entryLocs eh.saved eh.retState none (readCallConvArgs cc rb).reverse [] s0 := by
        change regsOwn rb ⊢ L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc
          (fs0.withSpOffset eh.spOff) eh.entryLocs eh.saved eh.retState (readCallConvArgs cc rb).reverse [] s0
        have hFs0Eq : fs0.withSpOffset eh.spOff = fs0 := by simp [FrameState.withSpOffset, hEhSp0, fs0]
        rw [hFs0Eq]
        simp only [L1StepRel, l0_readLoc, l0_readSp, l0_readTls, l0_stateOwn, v4_tlsBase, v4_sepConj, v4_pure]
        refine pure_sepConj_intro_left ⟨hEntryMatch, ?_, hS0Tls⟩ ?_
        · simp only [FrameState.currentSp, fs0, intToBv64]; rw [hS0Sp]; bv_omega
        · have hState0 : arm64StateOwnOpt false s0 = regsOwn rb := by
            simp [arm64StateOwnOpt, arm64TpidrOwnOpt, hRb0Eq]
          rw [hState0]
          refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
            (sepConj_mono_right _ (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
              (sepConj_mono (Entails.of_eq rfl) (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
                (sepConj_mono hEntrySaved hEntryRet)))))
      have hL1Ctx : (effErased ∗ ctx) ⊢ l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) := by
        simp only [l1Ctx, arm64L0MachineOpt_ditCtx_erased, v4_sepConj, v4_pers]
        exact Entails.trans (SepPersistent.persistent (P := effErased ∗ ctx))
          (Entails.of_eq (sepConj_emp _).symm)
      have hEhFsEq : freeSlotsRes rb.sp initFreeSlots = freeSlotsRes rb.sp eh.freeSlots :=
        (permSlots_sound rb.sp hEhFsPerm).symm
      have hEhD64Eq : d64SpillsRes fs0 eh.d64Spills = emp := by rw [hEhD64Nil]; rfl
      have hAddr0 : pl.atomAddr atom.id + BitVec.ofNat 64 eh.off = pl.atomAddr atom.id := by
        rw [hEhOff0]; bv_omega
      refine Entails.trans ?_ wpAtEff_bupd_post
      refine Entails.trans
        (Q := (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctx) ∗
          L1StepRelMon (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs0.withSpOffset eh.spOff)
            eh.entryLocs eh.saved eh.retState none (readCallConvArgs cc rb).reverse [] s0 ∗
          StackRem ∗
          freeSlotsRes rb.sp eh.freeSlots ∗
          d64SpillsRes fs0 eh.d64Spills ∗
          tpidrOpt tpidrMode tp) ∗
          uninitBupd arm64V4Arch.logic (Φ none fn.entry (readCallConvArgs cc rb)))
        ?_ ?_
      · refine Entails.trans
          (Q := ((effErased ∗ ctx) ∗ regsOwn rb ∗
            StackRem ∗ freeSlotsRes rb.sp initFreeSlots ∗ emp ∗ tpidrOpt tpidrMode tp) ∗
            ((allocaRes fn.allocas ab -∗
              uninitBupd arm64V4Arch.logic
                (wpFnTermM arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
                  (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                  (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                  (fun out _ => onExit out) (readCallConvArgs cc rb))) ∗
             allocaRes fn.allocas ab))
          (by dsimp only [StackRem, PadRes, initFreeSlots, ab]; sep_perm) ?_
        rw [hEhD64Eq]
        refine sepConj_mono
          (sepConj_mono hL1Ctx (sepConj_mono hEntryStepRel
            (sepConj_mono Entails.rfl (sepConj_mono (Entails.of_eq hEhFsEq)
              (sepConj_mono Entails.rfl Entails.rfl)))))
          (Entails.trans (sepImp_mp _ _) (uninitBupd_mono arm64V4Arch.logic hWpInd))
      · rw [← hAddr0]
        refine wpAtEff_uninitBupd_elim ?_
        exact Entails.trans (by sep_perm)
          (hJumpPhi none fn.entry (readCallConvArgs cc rb) eh fs0 [] s0 hEntryH
            (fsCompatOpt_entry false rb ab))

private theorem arm64AtomBridge_abiLowerSoundTermMonOptCore
    (tpidrMode : Option Dfrac)
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat)
    (calleeStack : Arm64AtomCalleeDesc → Nat)
    (indCalleeStack : Arm64IndCallDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64AtomLlsc atom ccTable hints fn = true)
    (hNoTp : tpidrMode = none → checkAtomNoMrsTpidr atom hints = true ∨ fnUsesTlsBase fn = false)
    (hNoSvc : tpidrMode = some .discarded ∨
      (tpidrMode = none ∧ checkAtomNoTpidr atom hints = true) ∨
      fnUsesSyscall fn = false)
    (hStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.maxCalleeStack → calleeStack d ≤ maxCalleeStack)
    (hTailStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      calleeStack d ≤ hints.frameSize + maxCalleeStack)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False)
    (hIndStackLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.maxCalleeStack →
      indCalleeStack d ≤ maxCalleeStack)
    (hTailIndStackLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      indCalleeStack d ≤ hints.frameSize + maxCalleeStack)
    (hIndExtEmpty : ∀ d ∈ hints.indCalleesExt, False)
    (hNoTailInd : hints.tailAllocIndCallees = [])
    (hTailTop :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true ∨
      (∀ d ∈ hints.callees, d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks))
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend)
    (hSyms : ∀ (desc : Arm64AtomSymDesc), desc ∈ hints.syms →
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend)
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)))
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec))
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16))
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target))
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target))
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64) :
    ∀ (tp : BitVec 64) (rb : MachineRegs)
      (cap : Nat) (post tailPost : List Val → SepProp),
      rb.sp.toNat % 16 = 0 → hints.frameSize + maxCalleeStack ≤ cap →
      ∃ ab : AllocaId → BitVec 64,
        FrameChunksAbLayout hints.frameSize hints.chunks ab ∧
        Reaches onExit (pl.atomAddr atom.id)
          ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
            (allocaRes fn.allocas ab -∗
              uninitBupd arm64V4Arch.logic
                (wpFnTermM arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
                  (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                  (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                  (fun out _ => onExit out) (readCallConvArgs cc rb)))) ∗
           tpidrOpt tpidrMode tp)
          (fun pc' => (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp cap ∗
            (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∗
           tpidrOpt tpidrMode tp) := by
  have hUnpack : hints.reqCpu = .baseline ∧ checkArm64AtomLlscCpu atom ccTable hints fn = true := by
    unfold checkArm64AtomLlsc at hChk
    unfold checkArm64AtomLlscCpu
    rw [hcc] at hChk ⊢
    simp only [Bool.and_eq_true, checkArm64AtomHeaderFor_iff_cpu] at hChk ⊢
    exact ⟨cpuProfile_eq_of_beq hChk.1.1.1, ⟨⟨hChk.1.1.2, hChk.1.2⟩, hChk.2⟩⟩
  exact arm64AtomBridge_abiLowerSoundTermMonOptCoreCpu tpidrMode onExit atom pl ctx ccTable cc hints fn
    envCtx maxCalleeStack calleeStack indCalleeStack hcc hPres hCode hVen hUnpack.2
    (fun hNe => absurd hUnpack.1 hNe) hNoTp hNoSvc hStackLe hTailStackLe hNoTailAlloc
    hIndStackLe hTailIndStackLe hIndExtEmpty hNoTailInd hTailTop hCalls hDataRefs hSyms
    hIndCalls hCallsInd hJumpTablesExt hGotRefs hGotPairs hTlsDescRefs

public section

/-- Placement-generic monitor-tracked (`wpFnTermM`) `TpidrWith` Cert 1 soundness theorem for
    LL/SC functions (atoms containing `STXR`/`STLXR`). -/
theorem arm64AtomBridge_abiLowerSoundTermMonTpidrWith
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64AtomLlsc atom ccTable hints fn = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
      first | (intro _ _ _ _ h1; cases h1) | (intro _ _ _ _ _ _ h3; cases h3))
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hTailTop :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true ∨
      (∀ d ∈ hints.callees, d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks) := by
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide)))
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCallees, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hIndExtEmpty : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ h; cases h)
    {MonCompat : Prop}
    (hMonOk : MonCompat := by exact trivial) :
    Arm64AbiLowerSoundTermMonTpidrWith onExit (pl.atomAddr atom.id)
      ctx envCtx cc (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn := by
  let _ := hMonOk
  have hCore := arm64AtomBridge_abiLowerSoundTermMonOptCore (some .discarded) onExit atom pl ctx
    ccTable cc hints fn envCtx maxCalleeStack calleeStack indCalleeStack hcc hPres hCode
    (Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded) hChk
    (by intro h; cases h) (Or.inl rfl)
    (fun d hd _ => hStackLe d hd)
    (fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
    hNoTailAlloc
    (fun d hd _ => hIndStackLe d hd)
    (fun d hd _ => Nat.le_trans (hIndStackLe d hd) (Nat.le_add_left _ _))
    hIndExtEmpty hNoTailInd hTailTop hCalls hDataRefs hSyms hIndCalls hCallsInd
    hJumpTablesExt hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hLay, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  exact ⟨ab, hLay, hReach⟩

/-- Placement-generic monitor-tracked (`wpFnTermM`) `Tpidr` Cert 1 soundness theorem for
    LL/SC functions. -/
theorem arm64AtomBridge_abiLowerSoundTermMonTpidr
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64AtomLlsc atom ccTable hints fn = true)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + hints.maxCalleeStack else hints.maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
      first | (intro _ _ _ _ h1; cases h1) | (intro _ _ _ _ _ _ h3; cases h3))
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hIndExtEmpty : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ h; cases h)
    {MonCompat : Prop}
    (hMonOk : MonCompat := by exact trivial) :
    Arm64AbiLowerSoundTermMonTpidr onExit (pl.atomAddr atom.id)
      ctx envCtx cc (hints.frameSize + hints.maxCalleeStack) .sysv fn := by
  let _ := hMonOk
  have hCore := arm64AtomBridge_abiLowerSoundTermMonOptCore (some .discarded) onExit atom pl ctx
    ccTable cc hints fn envCtx hints.maxCalleeStack Arm64AtomCalleeDesc.stackNeed Arm64IndCallDesc.stackNeed
    hcc hPres hCode (Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded) hChk
    (by intro h; cases h) (Or.inl rfl)
    (fun _ _ h => h) (fun _ _ h => h) hNoTailAlloc
    (fun _ _ h => h) (fun _ _ h => h) hIndExtEmpty hNoTailInd
    (Or.inr (Or.inr (fun _ _ h => h)))
    hCalls hDataRefs hSyms hIndCalls hCallsInd hJumpTablesExt hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, _, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  exact ⟨ab, hReach⟩

/-- Placement-generic monitor-tracked (`wpFnTermM`) `NoTpidrWith` Cert 1 soundness theorem for
    LL/SC functions with ZERO `tpidrOwn` obligations. -/
theorem arm64AtomBridge_abiLowerSoundTermMonNoTpidrWith
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64AtomLlsc atom ccTable hints fn = true)
    (hNoTp : checkAtomNoTpidr atom hints = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
      first | (intro _ _ _ _ h1; cases h1) | (intro _ _ _ _ _ _ h3; cases h3))
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hTailTop :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true ∨
      (∀ d ∈ hints.callees, d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks) := by
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide)))
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCallees, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hIndExtEmpty : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ h; cases h)
    {MonCompat : Prop}
    (hMonOk : MonCompat := by exact trivial) :
    Arm64AbiLowerSoundTermMonNoTpidrWith onExit (pl.atomAddr atom.id)
      ctx envCtx cc (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn := by
  let _ := hMonOk
  have hNoMrs : checkAtomNoMrsTpidr atom hints = true := checkAtomNoMrsTpidr_of_checkAtomNoTpidr atom hints hNoTp
  have hCore := arm64AtomBridge_abiLowerSoundTermMonOptCore none onExit atom pl ctx
    ccTable cc hints fn envCtx maxCalleeStack calleeStack indCalleeStack hcc hPres hCode
    (Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded) hChk
    (fun _ => Or.inl hNoMrs) (Or.inr (Or.inl ⟨rfl, hNoTp⟩))
    (fun d hd _ => hStackLe d hd)
    (fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
    hNoTailAlloc
    (fun d hd _ => hIndStackLe d hd)
    (fun d hd _ => Nat.le_trans (hIndStackLe d hd) (Nat.le_add_left _ _))
    hIndExtEmpty hNoTailInd hTailTop hCalls hDataRefs hSyms hIndCalls hCallsInd
    hJumpTablesExt hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hLay, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  refine ⟨ab, hLay, ?_⟩
  simp only [tpidrOpt] at hReach
  exact Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach

/-- Placement-generic monitor-tracked (`wpFnTermM`) `NoTpidrWith_noTls` Cert 1 soundness theorem
    for LL/SC functions that use neither `Op.tlsBase` nor `Op.syscall` (no atom-byte re-scan). -/
theorem arm64AtomBridge_abiLowerSoundTermMonNoTpidrWith_noTls
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64AtomLlsc atom ccTable hints fn = true)
    (hNoTls : fnUsesTlsBase fn = false := by decide)
    (hNoSvc : fnUsesSyscall fn = false := by decide)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
      first | (intro _ _ _ _ h1; cases h1) | (intro _ _ _ _ _ _ h3; cases h3))
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hTailTop :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true ∨
      (∀ d ∈ hints.callees, d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks) := by
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide)))
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCallees, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hIndExtEmpty : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ h; cases h)
    {MonCompat : Prop}
    (hMonOk : MonCompat := by exact trivial) :
    Arm64AbiLowerSoundTermMonNoTpidrWith onExit (pl.atomAddr atom.id)
      ctx envCtx cc (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn := by
  let _ := hMonOk
  have hCore := arm64AtomBridge_abiLowerSoundTermMonOptCore none onExit atom pl ctx
    ccTable cc hints fn envCtx maxCalleeStack calleeStack indCalleeStack hcc hPres hCode
    (Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded) hChk
    (fun _ => Or.inr hNoTls) (Or.inr (Or.inr hNoSvc))
    (fun d hd _ => hStackLe d hd)
    (fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
    hNoTailAlloc
    (fun d hd _ => hIndStackLe d hd)
    (fun d hd _ => Nat.le_trans (hIndStackLe d hd) (Nat.le_add_left _ _))
    hIndExtEmpty hNoTailInd hTailTop hCalls hDataRefs hSyms hIndCalls hCallsInd
    hJumpTablesExt hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hLay, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  refine ⟨ab, hLay, ?_⟩
  simp only [tpidrOpt] at hReach
  exact Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach

/-- Placement-generic monitor-tracked (`wpFnTermM`) `NoTpidr_noTls` Cert 1 soundness theorem
    for LL/SC functions that use neither `Op.tlsBase` nor `Op.syscall`. -/
theorem arm64AtomBridge_abiLowerSoundTermMonNoTpidr_noTls
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64AtomLlsc atom ccTable hints fn = true)
    (hNoTls : fnUsesTlsBase fn = false := by decide)
    (hNoSvc : fnUsesSyscall fn = false := by decide)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + hints.maxCalleeStack else hints.maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
      first | (intro _ _ _ _ h1; cases h1) | (intro _ _ _ _ _ _ h3; cases h3))
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hIndExtEmpty : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ h; cases h)
    {MonCompat : Prop}
    (hMonOk : MonCompat := by exact trivial) :
    Arm64AbiLowerSoundTermMonNoTpidr onExit (pl.atomAddr atom.id)
      ctx envCtx cc (hints.frameSize + hints.maxCalleeStack) .sysv fn := by
  let _ := hMonOk
  have hCore := arm64AtomBridge_abiLowerSoundTermMonOptCore none onExit atom pl ctx
    ccTable cc hints fn envCtx hints.maxCalleeStack Arm64AtomCalleeDesc.stackNeed Arm64IndCallDesc.stackNeed
    hcc hPres hCode (Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded) hChk
    (fun _ => Or.inr hNoTls) (Or.inr (Or.inr hNoSvc))
    (fun _ _ h => h) (fun _ _ h => h) hNoTailAlloc
    (fun _ _ h => h) (fun _ _ h => h) hIndExtEmpty hNoTailInd
    (Or.inr (Or.inr (fun _ _ h => h)))
    hCalls hDataRefs hSyms hIndCalls hCallsInd hJumpTablesExt hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, _, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  simp only [tpidrOpt] at hReach
  exact ⟨ab, Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach⟩

/-- Placement-generic monitor-tracked (`wpFnTermM`) `NoTpidr` Cert 1 soundness theorem for
    LL/SC functions with ZERO `tpidrOwn` obligations. -/
theorem arm64AtomBridge_abiLowerSoundTermMonNoTpidr
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64AtomLlsc atom ccTable hints fn = true)
    (hNoTp : checkAtomNoTpidr atom hints = true)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + hints.maxCalleeStack else hints.maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
      first | (intro _ _ _ _ h1; cases h1) | (intro _ _ _ _ _ _ h3; cases h3))
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hIndExtEmpty : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ h; cases h) :
    Arm64AbiLowerSoundTermMonNoTpidr onExit (pl.atomAddr atom.id)
      ctx envCtx cc (hints.frameSize + hints.maxCalleeStack) .sysv fn := by
  have hNoMrs : checkAtomNoMrsTpidr atom hints = true := checkAtomNoMrsTpidr_of_checkAtomNoTpidr atom hints hNoTp
  have hCore := arm64AtomBridge_abiLowerSoundTermMonOptCore none onExit atom pl ctx
    ccTable cc hints fn envCtx hints.maxCalleeStack Arm64AtomCalleeDesc.stackNeed Arm64IndCallDesc.stackNeed
    hcc hPres hCode (Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded) hChk
    (fun _ => Or.inl hNoMrs) (Or.inr (Or.inl ⟨rfl, hNoTp⟩))
    (fun _ _ h => h) (fun _ _ h => h) hNoTailAlloc
    (fun _ _ h => h) (fun _ _ h => h) hIndExtEmpty hNoTailInd
    (Or.inr (Or.inr (fun _ _ h => h)))
    hCalls hDataRefs hSyms hIndCalls hCallsInd hJumpTablesExt hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, _, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  simp only [tpidrOpt] at hReach
  exact ⟨ab, Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach⟩

/-- Placement-generic monitor-tracked (`wpFnTermM`) `NoTpidrWith` Cert 1 soundness theorem with
    live-only veneers (`AtomLiveVeneersLoaded`). -/
theorem arm64AtomBridge_abiLowerSoundTermMonNoTpidrWith_liveVeneers
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64AtomLlsc atom ccTable hints fn = true)
    (hNoTp : checkAtomNoTpidr atom hints = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
      first | (intro _ _ _ _ h1; cases h1) | (intro _ _ _ _ _ _ h3; cases h3))
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hTailTop :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true ∨
      (∀ d ∈ hints.callees, d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks) := by
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide)))
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCallees, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hIndExtEmpty : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ h; cases h) :
    Arm64AbiLowerSoundTermMonNoTpidrWith onExit (pl.atomAddr atom.id)
      ctx envCtx cc (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn := by
  have hNoMrs : checkAtomNoMrsTpidr atom hints = true := checkAtomNoMrsTpidr_of_checkAtomNoTpidr atom hints hNoTp
  have hCore := arm64AtomBridge_abiLowerSoundTermMonOptCore none onExit atom pl ctx
    ccTable cc hints fn envCtx maxCalleeStack calleeStack indCalleeStack hcc hPres hCode
    hVen hChk (fun _ => Or.inl hNoMrs) (Or.inr (Or.inl ⟨rfl, hNoTp⟩))
    (fun d hd _ => hStackLe d hd)
    (fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
    hNoTailAlloc
    (fun d hd _ => hIndStackLe d hd)
    (fun d hd _ => Nat.le_trans (hIndStackLe d hd) (Nat.le_add_left _ _))
    hIndExtEmpty hNoTailInd hTailTop hCalls hDataRefs hSyms hIndCalls hCallsInd
    hJumpTablesExt hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hLay, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  refine ⟨ab, hLay, ?_⟩
  simp only [tpidrOpt] at hReach
  exact Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach

/-- Placement-generic monitor-tracked (`wpFnTermM`) `TpidrWith` Cert 1 soundness theorem with
    live-only veneers (`AtomLiveVeneersLoaded`). -/
theorem arm64AtomBridge_abiLowerSoundTermMonTpidrWith_liveVeneers
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64AtomLlsc atom ccTable hints fn = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
      first | (intro _ _ _ _ h1; cases h1) | (intro _ _ _ _ _ _ h3; cases h3))
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hTailTop :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true ∨
      (∀ d ∈ hints.callees, d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks) := by
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide)))
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCallees, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hIndExtEmpty : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ h; cases h) :
    Arm64AbiLowerSoundTermMonTpidrWith onExit (pl.atomAddr atom.id)
      ctx envCtx cc (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn := by
  have hCore := arm64AtomBridge_abiLowerSoundTermMonOptCore (some .discarded) onExit atom pl ctx
    ccTable cc hints fn envCtx maxCalleeStack calleeStack indCalleeStack hcc hPres hCode
    hVen hChk (by intro h; cases h) (Or.inl rfl)
    (fun d hd _ => hStackLe d hd)
    (fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
    hNoTailAlloc
    (fun d hd _ => hIndStackLe d hd)
    (fun d hd _ => Nat.le_trans (hIndStackLe d hd) (Nat.le_add_left _ _))
    hIndExtEmpty hNoTailInd hTailTop hCalls hDataRefs hSyms hIndCalls hCallsInd
    hJumpTablesExt hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hLay, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  exact ⟨ab, hLay, hReach⟩

end -- public section

private theorem fnStaticMonOkAux_getElem? {entryMon : BlockId → Option (VarId × MemW)} :
    ∀ (start : BlockId) (bs : List V4Block) (i : Nat) (blk : V4Block),
      fnStaticMonOkAux entryMon start bs = true →
      bs[i]? = some blk →
      ∃ monEnd : Option (VarId × MemW),
        opsStaticMonCheck (entryMon (start + i)) blk.ops = some monEnd ∧
        ∀ tgt args, (tgt, args) ∈ termEdges blk.term →
          edgeMonOk entryMon monEnd tgt args = true := by
  intro start bs
  induction bs generalizing start with
  | nil => intro i blk _ h; simp at h
  | cons b rest ih =>
      intro i blk hOk hGet
      simp only [fnStaticMonOkAux] at hOk
      cases hOps : opsStaticMonCheck (entryMon start) b.ops with
      | none => simp [hOps] at hOk
      | some monEnd =>
          simp only [hOps, Bool.and_eq_true, List.all_eq_true] at hOk
          cases i with
          | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hGet
              subst hGet
              exact ⟨monEnd, by simpa using hOps, fun tgt args hMem => hOk.1 (tgt, args) hMem⟩
          | succ j =>
              simp only [List.getElem?_cons_succ] at hGet
              have hRec := ih (start + 1) j blk hOk.2 hGet
              simpa [Nat.add_assoc, Nat.add_comm 1 j] using hRec

private theorem evalMonSpec_shift_cons (spec : Option (VarId × MemW)) (v : Val) (env : List Val) :
    evalMonSpec (shiftMonSpec 1 spec) (v :: env) = evalMonSpec spec env := by
  cases spec with
  | none => rfl
  | some vw => rfl

private theorem evalMonSpec_edge_of_ok {entryMon : BlockId → Option (VarId × MemW)}
    {monEnd : Option (VarId × MemW)} {tgt : BlockId} {jumpArgs : List VarId}
    {env : List Val} {mon' : Option (BitVec 64 × Nat)}
    (hEdge : edgeMonOk entryMon monEnd tgt jumpArgs = true)
    (hEnd : ∀ p, evalMonSpec monEnd env = some p → mon' = some p) :
    ∀ p, evalMonSpec (entryMon tgt) (envGetList env jumpArgs).reverse = some p → mon' = some p := by
  intro p hp
  cases hE : entryMon tgt with
  | none => simp [evalMonSpec, hE] at hp
  | some vw =>
      rcases vw with ⟨idx, w⟩
      simp only [edgeMonOk, hE] at hEdge
      cases hEndSpec : monEnd with
      | none => simp [hEndSpec] at hEdge
      | some vwEnd =>
          rcases vwEnd with ⟨vEnd, wEnd⟩
          cases hArg : jumpArgs.reverse[idx]? with
          | none => simp [hEndSpec, hArg] at hEdge
          | some vSrc =>
              simp only [hEndSpec, hArg, Bool.and_eq_true, beq_iff_eq] at hEdge
              rcases hEdge with ⟨rfl, rfl⟩
              have hGet : envGet (envGetList env jumpArgs).reverse idx = envGet env vSrc := by
                simp only [envGet, envGetList, ← List.map_reverse, List.getD_eq_getElem?_getD,
                  List.getElem?_map, hArg, Option.map_some, Option.getD_some]
              simp only [evalMonSpec, hE, hGet, Option.map_some, Option.some.injEq] at hp
              exact hEnd p (by simp [evalMonSpec, hEndSpec, ← hp])

private theorem wpOp_mono_cons_pure_mon {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pop : CorePureOp} {args : List VarId} {env : List Val} {k1 k2 : List Val → SepProp}
    (hk : ∀ v, k1 (v :: env) ⊢ k2 (v :: env)) :
    wpOp arm64V4Arch .erased envCtx cfg ab onExit (.pure pop args) env k1 ⊢
      wpOp arm64V4Arch .erased envCtx cfg ab onExit (.pure pop args) env k2 := by
  simp only [wpOp]
  cases pop with
  | bin bop w =>
      dsimp only
      split
      · exact sepConj_mono_right _ (hk _)
      · exact hk _
  | _ => exact hk _

private theorem wpOp_mono_cons_undef_mon {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {ty : Ty} {env : List Val} {k1 k2 : List Val → SepProp}
    (hk : ∀ v, k1 (v :: env) ⊢ k2 (v :: env)) :
    wpOp arm64V4Arch .erased envCtx cfg ab onExit (.undef ty) env k1 ⊢
      wpOp arm64V4Arch .erased envCtx cfg ab onExit (.undef ty) env k2 := by
  let L := arm64V4Arch.logic
  letI : AtomSep.IPM.IpmLogic SepProp := L
  simp only [wpOp]
  exact L.sepForallT_intro fun v =>
    L.entails_trans (L.sepForallT_elim _ v) (AtomSep.IPM.IpmLogic.sepImp_mono (L.entails_refl _) (hk v))

private theorem sepExistsT_mono_mon {α : Type} {Φ Ψ : α → SepProp}
    (h : ∀ x, arm64V4Arch.logic.Entails (Φ x) (Ψ x)) :
    arm64V4Arch.logic.Entails (arm64V4Arch.logic.sepExistsT Φ) (arm64V4Arch.logic.sepExistsT Ψ) :=
  arm64V4Arch.logic.sepExistsT_elim fun x =>
    arm64V4Arch.logic.entails_trans (h x) (arm64V4Arch.logic.sepExistsT_intro Ψ x)

private theorem wpOp_mono_cons_load_mon {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {w : MemW} {addr : VarId} {env : List Val} {k1 k2 : List Val → SepProp}
    (hk : ∀ v, k1 (v :: env) ⊢ k2 (v :: env)) :
    wpOp arm64V4Arch .erased envCtx cfg ab onExit (.load w addr) env k1 ⊢
      wpOp arm64V4Arch .erased envCtx cfg ab onExit (.load w addr) env k2 := by
  let L := arm64V4Arch.logic
  letI : AtomSep.IPM.IpmLogic SepProp := L
  simp only [wpOp]
  refine AtomSep.IPM.IpmLogic.sepConj_mono_right _ (uninitBupd_mono L (L.sepOr_elim ?_ ?_))
  · refine L.entails_trans ?_ (L.sepOr_intro_left _ _)
    exact sepExistsT_mono_mon fun _ => sepExistsT_mono_mon fun _ =>
      AtomSep.IPM.IpmLogic.sepConj_mono_right _
        (AtomSep.IPM.IpmLogic.sepConj_mono_right _
          (AtomSep.IPM.IpmLogic.sepImp_mono (L.entails_refl _) (hk _)))
  · refine L.entails_trans ?_ (L.sepOr_intro_right _ _)
    exact AtomSep.IPM.IpmLogic.sepConj_mono_right _ (L.sepForallT_intro fun bs =>
      L.entails_trans (L.sepForallT_elim _ bs)
        (AtomSep.IPM.IpmLogic.sepImp_mono (L.entails_refl _)
          (AtomSep.IPM.IpmLogic.sepImp_mono (L.entails_refl _) (hk _))))

private theorem wpOp_mono_cons_loadAtm_mon {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {w : MemW} {ord : AtomOrd} {addr : VarId} {env : List Val} {k1 k2 : List Val → SepProp}
    (hk : ∀ v, k1 (v :: env) ⊢ k2 (v :: env)) :
    wpOp arm64V4Arch .erased envCtx cfg ab onExit (.loadAtm w ord addr) env k1 ⊢
      wpOp arm64V4Arch .erased envCtx cfg ab onExit (.loadAtm w ord addr) env k2 := by
  let L := arm64V4Arch.logic
  letI : AtomSep.IPM.IpmLogic SepProp := L
  simp only [wpOp]
  exact AtomSep.IPM.IpmLogic.sepConj_mono_right _ (sepExistsT_mono_mon fun _ =>
    sepExistsT_mono_mon fun _ =>
      AtomSep.IPM.IpmLogic.sepConj_mono_right _
        (AtomSep.IPM.IpmLogic.sepConj_mono_right _
          (AtomSep.IPM.IpmLogic.sepImp_mono (L.entails_refl _) (hk _))))

private theorem wpOp_mono_cons_loadExcl_mon {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {w : MemW} {ord : AtomOrd} {addr : VarId} {env : List Val} {k1 k2 : List Val → SepProp}
    (hk : ∀ v, k1 (v :: env) ⊢ k2 (v :: env)) :
    wpOp arm64V4Arch .erased envCtx cfg ab onExit (.loadExcl w ord addr) env k1 ⊢
      wpOp arm64V4Arch .erased envCtx cfg ab onExit (.loadAtm w ord addr) env k2 := by
  let L := arm64V4Arch.logic
  letI : AtomSep.IPM.IpmLogic SepProp := L
  simp only [wpOp]
  exact AtomSep.IPM.IpmLogic.sepConj_mono_right _ (sepExistsT_mono_mon fun _ =>
    sepExistsT_mono_mon fun _ =>
      AtomSep.IPM.IpmLogic.sepConj_mono_right _
        (AtomSep.IPM.IpmLogic.sepConj_mono_right _
          (AtomSep.IPM.IpmLogic.sepImp_mono (L.entails_refl _) (hk _))))

private theorem wpOps_to_wpOpsM_of_staticMon {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {monSpec monEnd : Option (VarId × MemW)} {mon : Option (BitVec 64 × Nat)}
    {ops : List Op} {env : List Val}
    {k : List Val → SepProp} {kM : Option (BitVec 64 × Nat) → List Val → SepProp}
    (hMon : ∀ p, evalMonSpec monSpec env = some p → mon = some p)
    (hChk : opsStaticMonCheck monSpec ops = some monEnd)
    (hk : ∀ env' mon', (∀ p, evalMonSpec monEnd env' = some p → mon' = some p) →
      k env' ⊢ kM mon' env') :
    wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env k ⊢
      wpOpsM arm64V4Arch .erased envCtx cfg ab onExit mon ops env kM := by
  have hExit : ∀ o tr, onExit o tr → onExit o tr := fun _ _ h => h
  induction ops generalizing monSpec mon env with
  | nil =>
      simp only [opsStaticMonCheck, Option.some.injEq] at hChk
      subst hChk
      exact hk env mon hMon
  | cons op rest ih =>
      cases op with
      | loadExcl w ord addr =>
          simp only [opsStaticMonCheck] at hChk
          simp only [wpOps, wpOpsM, wpOpM]
          exact wpOp_mono_cons_loadExcl_mon fun v =>
            ih (monSpec := some (addr + 1, w)) (mon := some ((envGet env addr).as64, w.bytes))
              (env := v :: env) (fun _ hp => by simpa [evalMonSpec] using hp) hChk
      | storeExcl w ord addr val =>
          simp only [opsStaticMonCheck] at hChk
          cases monSpec with
          | none => simp at hChk
          | some vw =>
              rcases vw with ⟨v, w'⟩
              simp only [Bool.and_eq_true, beq_iff_eq] at hChk
              split at hChk
              · rename_i hEq
                rcases hEq with ⟨hv, hw⟩
                subst hv; subst hw
                have hMonEq : mon = some ((envGet env v).as64, w'.bytes) :=
                  hMon _ (by simp [evalMonSpec])
                change wpOp arm64V4Arch .erased envCtx cfg ab onExit (.storeExcl w' ord v val) env _ ⊢
                  (⌜mon = some ((envGet env v).as64, w'.bytes)⌝ ∗
                    wpOp arm64V4Arch .erased envCtx cfg ab onExit (.storeExcl w' ord v val) env _)
                exact pure_sepConj_intro_left hMonEq
                  (wpOp_mono arm64V4Arch .erased envCtx cfg ab hExit (.storeExcl w' ord v val) env
                    (fun env' => ih (monSpec := none) (mon := none) (env := env')
                      (fun _ hp => by simp [evalMonSpec] at hp) hChk))
              · simp at hChk
      | assert cond =>
          simp only [opsStaticMonCheck] at hChk
          simp only [wpOps, wpOpsM, wpOpM, wpOp]
          exact sepConj_mono_right _ (ih hMon hChk)
      | pure pop args =>
          simp only [opsStaticMonCheck] at hChk
          exact wpOp_mono_cons_pure_mon fun v =>
            ih (monSpec := shiftMonSpec 1 monSpec) (mon := mon) (env := v :: env)
              (fun p hp => hMon p (by rwa [evalMonSpec_shift_cons] at hp)) hChk
      | undef ty =>
          simp only [opsStaticMonCheck] at hChk
          exact wpOp_mono_cons_undef_mon fun v =>
            ih (monSpec := shiftMonSpec 1 monSpec) (mon := mon) (env := v :: env)
              (fun p hp => hMon p (by rwa [evalMonSpec_shift_cons] at hp)) hChk
      | load w addr =>
          simp only [opsStaticMonCheck] at hChk
          exact wpOp_mono_cons_load_mon fun v =>
            ih (monSpec := shiftMonSpec 1 monSpec) (mon := mon) (env := v :: env)
              (fun p hp => hMon p (by rwa [evalMonSpec_shift_cons] at hp)) hChk
      | loadAtm w ord addr =>
          simp only [opsStaticMonCheck] at hChk
          exact wpOp_mono_cons_loadAtm_mon fun v =>
            ih (monSpec := shiftMonSpec 1 monSpec) (mon := mon) (env := v :: env)
              (fun p hp => hMon p (by rwa [evalMonSpec_shift_cons] at hp)) hChk
      | store w addr val =>
          simp only [opsStaticMonCheck] at hChk
          exact wpOp_mono arm64V4Arch .erased envCtx cfg ab hExit (.store w addr val) env
            (fun env' => ih (monSpec := none) (mon := none) (env := env')
              (fun _ hp => by simp [evalMonSpec] at hp) hChk)
      | storeAtm w ord addr val =>
          simp only [opsStaticMonCheck] at hChk
          exact wpOp_mono arm64V4Arch .erased envCtx cfg ab hExit (.storeAtm w ord addr val) env
            (fun env' => ih (monSpec := none) (mon := none) (env := env')
              (fun _ hp => by simp [evalMonSpec] at hp) hChk)
      | rmwAtm rop w ord addr val =>
          simp only [opsStaticMonCheck] at hChk
          exact wpOp_mono arm64V4Arch .erased envCtx cfg ab hExit (.rmwAtm rop w ord addr val) env
            (fun env' => ih (monSpec := none) (mon := none) (env := env')
              (fun _ hp => by simp [evalMonSpec] at hp) hChk)
      | casAtm w os of_ addr expected desired =>
          simp only [opsStaticMonCheck] at hChk
          exact wpOp_mono arm64V4Arch .erased envCtx cfg ab hExit (.casAtm w os of_ addr expected desired) env
            (fun env' => ih (monSpec := none) (mon := none) (env := env')
              (fun _ hp => by simp [evalMonSpec] at hp) hChk)
      | call sym cc args =>
          simp only [opsStaticMonCheck] at hChk
          exact wpOp_mono arm64V4Arch .erased envCtx cfg ab hExit (.call sym cc args) env
            (fun env' => ih (monSpec := none) (mon := none) (env := env')
              (fun _ hp => by simp [evalMonSpec] at hp) hChk)
      | callInd target cc args =>
          simp only [opsStaticMonCheck] at hChk
          exact wpOp_mono arm64V4Arch .erased envCtx cfg ab hExit (.callInd target cc args) env
            (fun env' => ih (monSpec := none) (mon := none) (env := env')
              (fun _ hp => by simp [evalMonSpec] at hp) hChk)
      | syscall nr args =>
          simp only [opsStaticMonCheck] at hChk
          exact wpOp_mono arm64V4Arch .erased envCtx cfg ab hExit (.syscall nr args) env
            (fun env' => ih (monSpec := none) (mon := none) (env := env')
              (fun _ hp => by simp [evalMonSpec] at hp) hChk)
      | isaRaw id args =>
          simp only [opsStaticMonCheck] at hChk
          exact wpOp_mono arm64V4Arch .erased envCtx cfg ab hExit (.isaRaw id args) env
            (fun env' => ih (monSpec := none) (mon := mon) (env := env')
              (fun _ hp => by simp [evalMonSpec] at hp) hChk)

private theorem wpTerm_mono_edges_mon {envCtx : Arm64EnvCtx} {blkId : BlockId}
    {jump1 jump2 : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {t : Term} {env : List Val}
    (hJump : ∀ tgt args, (tgt, args) ∈ termEdges t →
      jump1 tgt (envGetList env args) ⊢ jump2 tgt (envGetList env args)) :
    wpTerm arm64V4Arch .erased envCtx blkId jump1 post tailPost t env ⊢
      wpTerm arm64V4Arch .erased envCtx blkId jump2 post tailPost t env := by
  cases t with
  | br tgt args =>
      exact hJump tgt args (by simp [termEdges])
  | condBr cond thenBlk thenArgs elseBlk elseArgs =>
      simp only [wpTerm]
      refine sepConj_mono_right _ ?_
      split
      · exact hJump thenBlk thenArgs (by simp [termEdges])
      · exact hJump elseBlk elseArgs (by simp [termEdges])
  | switch scrut arms defTgt =>
      simp only [wpTerm]
      cases hArm : arms[(envGet env scrut).asNat]? with
      | some p =>
          rcases p with ⟨tgt, args⟩
          refine sepConj_mono_right _ (hJump tgt args ?_)
          simp only [termEdges, List.mem_append]
          exact Or.inl (List.mem_of_getElem? hArm)
      | none =>
          cases defTgt with
          | none => exact Entails.refl _
          | some p =>
              rcases p with ⟨tgt, args⟩
              refine sepConj_mono_right _ (hJump tgt args ?_)
              simp [termEdges]
  | ret _ | tailCall _ _ _ | tailCallInd _ _ _ | unreachable =>
      exact Entails.refl _

public section

/-- Lift total-correctness `wpFnTerm` to monitor-tracked `wpFnTermM` whenever `fnStaticMonOk`
    certifies that every `Op.storeExcl` is statically dominated by a matching `Op.loadExcl`. -/
theorem wpFnTerm_to_wpFnTermM_of_staticMon {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {fn : V4Fn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {entryMon : BlockId → Option (VarId × MemW)}
    (hMon : fnStaticMonOk fn entryMon = true) (entryArgs : List Val) :
    wpFnTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit entryArgs ⊢
      wpFnTermM arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit entryArgs := by
  simp only [fnStaticMonOk, Bool.and_eq_true, Option.isNone_iff_eq_none] at hMon
  have hInd : wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit fn.entry entryArgs ⊢
      wpBlockTermM arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit
        (evalMonSpec (entryMon fn.entry) entryArgs.reverse) fn.entry entryArgs := by
    refine wpBlockTerm_ind arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit
      (fun b vs => wpBlockTermM arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit
        (evalMonSpec (entryMon b) vs.reverse) b vs)
      ?_ fn.entry entryArgs
    intro b vs
    refine Entails.trans ?_
      (wpBlockTermM_unfold arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit
        (evalMonSpec (entryMon b) vs.reverse) b vs)
    simp only [wpBlockStep, wpBlockStepM]
    cases hBlk : fn.blocks[b]? with
    | none => exact Entails.refl _
    | some blk =>
        obtain ⟨monEnd, hOps, hEdges⟩ := fnStaticMonOkAux_getElem? 0 fn.blocks b blk hMon.2 hBlk
        simp only [Nat.zero_add] at hOps
        refine sepConj_mono_right _ ?_
        exact wpOps_to_wpOpsM_of_staticMon (fun _ hp => hp) hOps fun env' mon' hEnd =>
          wpTerm_mono_edges_mon fun tgt args' hMem =>
            wpBlockTermM_mon_mono arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit
              (evalMonSpec_edge_of_ok (hEdges tgt args' hMem) hEnd) tgt (envGetList env' args')
  rw [hMon.1] at hInd
  exact hInd

/-- Convert a monitor-tracked `Arm64AbiLowerSoundTermMonNoTpidrWith` certificate into a standard
    `Arm64AbiLowerSoundTermNoTpidrWith` certificate for any statically well-monitored LL/SC
    function (`fnStaticMonOk fn entryMon = true`). -/
theorem arm64AbiLowerSoundTermNoTpidrWith_of_mon
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (entryMon : BlockId → Option (VarId × MemW))
    (hMon : fnStaticMonOk fn entryMon = true)
    (hLower : Arm64AbiLowerSoundTermMonNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn := by
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hAb, hReach⟩ := hLower tp rb cap post tailPost hSpAl hCap
  refine ⟨ab, hAb, Reaches.mono_pre ?_ hReach⟩
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepImp_mono (Entails.refl _)
      (uninitBupd_mono arm64V4Arch.logic (wpFnTerm_to_wpFnTermM_of_staticMon hMon _)))))

/-- Convert a monitor-tracked `Arm64AbiLowerSoundTermMonNoTpidr` certificate into a standard
    `Arm64AbiLowerSoundTermNoTpidr` certificate for any statically well-monitored LL/SC
    function (`fnStaticMonOk fn entryMon = true`). -/
theorem arm64AbiLowerSoundTermNoTpidr_of_mon
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn}
    (entryMon : BlockId → Option (VarId × MemW))
    (hMon : fnStaticMonOk fn entryMon = true)
    (hLower : Arm64AbiLowerSoundTermMonNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn) :
    Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn := by
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hReach⟩ := hLower tp rb cap post tailPost hSpAl hCap
  refine ⟨ab, Reaches.mono_pre ?_ hReach⟩
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepImp_mono (Entails.refl _)
      (uninitBupd_mono arm64V4Arch.logic (wpFnTerm_to_wpFnTermM_of_staticMon hMon _)))))

/-- Convert a monitor-tracked `Arm64AbiLowerSoundTermMonTpidrWith` certificate into a standard
    `Arm64AbiLowerSoundTermTpidrWith` certificate for any statically well-monitored LL/SC
    function (`fnStaticMonOk fn entryMon = true`). -/
theorem arm64AbiLowerSoundTermTpidrWith_of_mon
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (entryMon : BlockId → Option (VarId × MemW))
    (hMon : fnStaticMonOk fn entryMon = true)
    (hLower : Arm64AbiLowerSoundTermMonTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn) :
    Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn := by
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hAb, hReach⟩ := hLower tp rb cap post tailPost hSpAl hCap
  refine ⟨ab, hAb, Reaches.mono_pre ?_ hReach⟩
  exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepImp_mono (Entails.refl _)
      (uninitBupd_mono arm64V4Arch.logic (wpFnTerm_to_wpFnTermM_of_staticMon hMon _))))))

/-- Convert a monitor-tracked `Arm64AbiLowerSoundTermMonTpidr` certificate into a standard
    `Arm64AbiLowerSoundTermTpidr` certificate for any statically well-monitored LL/SC
    function (`fnStaticMonOk fn entryMon = true`). -/
theorem arm64AbiLowerSoundTermTpidr_of_mon
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn}
    (entryMon : BlockId → Option (VarId × MemW))
    (hMon : fnStaticMonOk fn entryMon = true)
    (hLower : Arm64AbiLowerSoundTermMonTpidr onExit entry ctx envCtx cc stackNeed flavor fn) :
    Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn := by
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hReach⟩ := hLower tp rb cap post tailPost hSpAl hCap
  refine ⟨ab, Reaches.mono_pre ?_ hReach⟩
  exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepImp_mono (Entails.refl _)
      (uninitBupd_mono arm64V4Arch.logic (wpFnTerm_to_wpFnTermM_of_staticMon hMon _))))))

/-- CPU-profile-generalized variant of `arm64AtomBridge_abiLowerSoundTermMonNoTpidrWith`
    supporting non-baseline `hints.reqCpu` backed by `hCpu`. -/
theorem arm64AtomBridge_abiLowerSoundTermMonNoTpidrWith_cpu
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64AtomLlscCpu atom ccTable hints fn = true)
    (hCpu : ctx ⊢ AtomSep.cpuProp (fun c => AtomSep.cpuProfileSupports hints.reqCpu c = true))
    (hNoTp : checkAtomNoTpidr atom hints = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
      first | (intro _ _ _ _ h1; cases h1) | (intro _ _ _ _ _ _ h3; cases h3))
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hTailTop :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true ∨
      (∀ d ∈ hints.callees, d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks) := by
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide)))
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCallees, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hIndExtEmpty : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ h; cases h)
    {MonCompat : Prop}
    (hMonOk : MonCompat := by exact trivial) :
    Arm64AbiLowerSoundTermMonNoTpidrWith onExit (pl.atomAddr atom.id)
      ctx envCtx cc (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn := by
  let _ := hMonOk
  have hNoMrs : checkAtomNoMrsTpidr atom hints = true := checkAtomNoMrsTpidr_of_checkAtomNoTpidr atom hints hNoTp
  have hCore := arm64AtomBridge_abiLowerSoundTermMonOptCoreCpu none onExit atom pl ctx
    ccTable cc hints fn envCtx maxCalleeStack calleeStack indCalleeStack hcc hPres hCode
    (Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded) hChk (fun _ => hCpu)
    (fun _ => Or.inl hNoMrs) (Or.inr (Or.inl ⟨rfl, hNoTp⟩))
    (fun d hd _ => hStackLe d hd)
    (fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
    hNoTailAlloc
    (fun d hd _ => hIndStackLe d hd)
    (fun d hd _ => Nat.le_trans (hIndStackLe d hd) (Nat.le_add_left _ _))
    hIndExtEmpty hNoTailInd hTailTop hCalls hDataRefs hSyms hIndCalls hCallsInd
    hJumpTablesExt hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hLay, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  refine ⟨ab, hLay, ?_⟩
  simp only [tpidrOpt] at hReach
  exact Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach

/-- CPU-profile-generalized variant of `arm64AtomBridge_abiLowerSoundTermMonTpidrWith`
    supporting non-baseline `hints.reqCpu` backed by `hCpu`. -/
theorem arm64AtomBridge_abiLowerSoundTermMonTpidrWith_cpu
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64AtomLlscCpu atom ccTable hints fn = true)
    (hCpu : ctx ⊢ AtomSep.cpuProp (fun c => AtomSep.cpuProfileSupports hints.reqCpu c = true))
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
      first | (intro _ _ _ _ h1; cases h1) | (intro _ _ _ _ _ _ h3; cases h3))
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hTailTop :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true ∨
      (∀ d ∈ hints.callees, d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks) := by
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide)))
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCallees, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hIndExtEmpty : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJumpTablesExt : ∀ (d : Arm64JumpTableDesc), d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo (envCtx.symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ h; cases h)
    {MonCompat : Prop}
    (hMonOk : MonCompat := by exact trivial) :
    Arm64AbiLowerSoundTermMonTpidrWith onExit (pl.atomAddr atom.id)
      ctx envCtx cc (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn := by
  let _ := hMonOk
  have hCore := arm64AtomBridge_abiLowerSoundTermMonOptCoreCpu (some .discarded) onExit atom pl ctx
    ccTable cc hints fn envCtx maxCalleeStack calleeStack indCalleeStack hcc hPres hCode
    (Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded) hChk (fun _ => hCpu)
    (by intro h; cases h) (Or.inl rfl)
    (fun d hd _ => hStackLe d hd)
    (fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
    hNoTailAlloc
    (fun d hd _ => hIndStackLe d hd)
    (fun d hd _ => Nat.le_trans (hIndStackLe d hd) (Nat.le_add_left _ _))
    hIndExtEmpty hNoTailInd hTailTop hCalls hDataRefs hSyms hIndCalls hCallsInd
    hJumpTablesExt hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hLay, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  refine ⟨ab, hLay, ?_⟩
  simp only [tpidrOpt] at hReach
  exact Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach

end -- public section

end ProofLib.Arm64.V4
