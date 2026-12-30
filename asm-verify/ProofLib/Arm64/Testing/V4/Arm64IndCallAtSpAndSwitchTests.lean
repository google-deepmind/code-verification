/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.V5
import ProofLib.Arm64.V4.Arm64AtomBridge
meta import ProofLib.Arm64.V4.Arm64AtomBridge

/-!
# SysV `hIndCalls` `toCallSpecAtSp` & Switch-Segment Regression Tests

Focused regression tests for:
1. **SysV indirect `BLR` with outgoing stack arguments (`V4CallSpec.toCallSpecAtSp`)**:
   - Real AArch64 `CodeAtom` storing an outgoing stack argument at `[sp + 0 .. sp + 8)` before
     executing `blr x3`.
   - Kernel-checked `checkArm64Atom` and `checkArm64AtomCpu`.
   - End-to-end `AbiCallOk` via `arm64AtomBridge_abiLowerSoundTermNoTpidrAtSpInd`,
     `arm64AtomBridge_abiLowerSoundTermNoTpidrAtSpInd_cpu`,
     `arm64AtomBridge_abiLowerSoundTermNoTpidrWithSpInd`, and
     `arm64AtomBridge_abiLowerSoundTermTpidrAtSpInd`.
   - Backward-compatibility check for `arm64AtomBridge_abiLowerSoundTermNoTpidrAtSp` with
     register-only `V4CallSpec.toCallSpec` on `hIndCalls`.
2. **Switch-headed split-segment fallback (`checkArm64SegmentNoNonStopExitAux` +
   `arm64AtomBridge_entry_to_stop_reaches`)**:
   - Real AArch64 jump-table atom (`ADR` + `LDRB` + `ADD` + `BR` -> `Term.switch`) with `stop = true`
     arm targets.
   - Positive `checkArm64SegmentNoNonStopExitAux = true`, `checkArm64AtomSegment = true`, and
     end-to-end `arm64AtomBridge_entry_to_stop_reaches`.
   - Negative check rejecting a non-stop, non-dead `.ret` block.
3. **Standard axioms only** (`#print axioms` guarded by `#guard_msgs`).
-/

set_option autoImplicit false

open AsmCore.Process (ProcessOutcome)
open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open ProofLib.V4
open ProofLib.V4.L1
open ProofLib.Arm64.V4
open ProofLib.Arm64.V5

namespace ProofLib.Arm64.Testing.V4.Arm64IndCallAtSpAndSwitchTests

private def wordsToBytesLE (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap AsmCore.leBytes32

/-! ## 1. SysV Indirect `BLR` With Outgoing Stack Arguments (`toCallSpecAtSp`) -/

private def cc4In1Out : CallConv Arm64Loc := aapcs64CallConv 4 1 0 0 false
private def cc2In1Out : CallConv Arm64Loc := aapcs64CallConv 2 1 0 0 false

private def indStackCcTable : CallConvTable Arm64Loc :=
  arm64CallConvTableOf [(0, cc4In1Out), (1, cc2In1Out)]

/-- Synthetic AArch64 caller storing `x2` to `[sp + 0 .. sp + 8)` and making a SysV indirect call
    `blr x3` (`x0, x1` in registers + 1 outgoing `u64` stack argument at `[sp + 0 .. sp + 8)`). -/
private def indStackCallerAtom : CodeAtom :=
  { id := ⟨"widget_ind_stack_caller", 0⟩
    debugName := "widget_ind_stack_caller"
    align := 4
    bytes := wordsToBytesLE
      [ 0xd10083ff#32, -- 0:  sub sp, sp, #32
        0xa9017bfd#32, -- 4:  stp x29, x30, [sp, #16]
        0xf90003e2#32, -- 8:  str x2, [sp, #0]
        0xd63f0060#32, -- 12: blr x3
        0xa9417bfd#32, -- 16: ldp x29, x30, [sp, #16]
        0x910083ff#32, -- 20: add sp, sp, #32
        0xd65f03c0#32  -- 24: ret
      ]
    relocs := [] }

private def indStackHints : Arm64AtomHints :=
  { frameSize := 32
    maxCalleeStack := 32
    chunks := [.localAlloca 0 16, .saved, .saved]
    spills := []
    callees := []
    indCalls :=
      [ { offset := 12
          ccId := 1
          stackNeed := 32
          isTail := false
          flavor := .sysv } ]
    blocks :=
      [ { off := 0
          insnsLen := 7
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq cc4In1Out.argLocs
          spOff := 0
          saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc4In1Out
          retState := .inReg
          freeSlots := [-16, -8]
          dead := false } ]
    dataRefs := [] }

/-- Lifted V4 IR for `indStackCallerAtom`:
    entry params `[x0, x1, x2, x3]` sit at de Bruijn indices `x0=3, x1=2, x2=1, x3=0`. -/
private def indStackFn : V4Fn :=
  { cc := 0
    entry := 0
    allocas := [{ size := 16, align := 8 }]
    blocks :=
      [ { params := List.replicate 4 (.int .w64)
          ops :=
            [ .pure (.allocaAddr 0 0) []   -- env len 5: 0 = ab 0; x0=4, x1=3, x2=2, x3=1
            , .store .w64 0 2              -- store x2 at [ab 0 + 0]
            , .callInd 1 1 [4, 3]          -- blr x3 (x0, x1); env len 6: 0 = ret
            ]
          term := .ret [0] } ] }

theorem indStackCaller_atom_ok :
    checkArm64Atom indStackCallerAtom indStackCcTable indStackHints indStackFn = true := by
  decide +kernel

theorem indStackCaller_atom_cpu_ok :
    checkArm64AtomCpu indStackCallerAtom indStackCcTable indStackHints indStackFn = true := by
  decide +kernel

/-- Indirect callee `CallSpec` with `sig := (CallSig.c 2 1 32 .sysv).withSp`:
    reads `x0, x1` plus 1 outgoing `u64` stack argument at `[rb.sp .. rb.sp + 8)` and returns
    `x0 + x1 + s0` while preserving `[rb.sp .. rb.sp + 8)`. -/
private def indStackCalleeCallSpec (s0 : BitVec 64) : CallSpec where
  sig := (CallSig.c 2 1 32 .sysv).withSp
  pre args := ptsTo (CallSpec.a64 args 2) .full (AsmCore.leBytes64 s0)
  post args rets :=
    ⌜CallSpec.a64 rets 0 = CallSpec.a64 args 0 + CallSpec.a64 args 1 + s0⌝ ∗
    ptsTo (CallSpec.a64 args 2) .full (AsmCore.leBytes64 s0)

private def indStackEnvCtx (fnPtr : BitVec 64) (ab : AllocaId → BitVec 64) : Arm64EnvCtx :=
  { symAddr := fun _ => 0#64
    calls := fun _ _ _ => False
    callsInd := fun tgt cId sp =>
      tgt = fnPtr ∧ cId = 1 ∧
      ∃ s0 : BitVec 64,
        sp = V4CallSpec.ofCallSpecExactWithSp 1 2 1
          (frameChunksCallerSp indStackHints.frameSize indStackHints.chunks ab)
          (indStackCalleeCallSpec s0)
    callConvs := indStackCcTable }

/-- End-to-end `AbiCallOk` via `arm64AtomBridge_abiLowerSoundTermNoTpidrAtSpInd`:
    links a SysV `BLR` site whose indirect callee reads `[rb.sp .. rb.sp + 8)` via `toCallSpecAtSp`. -/
theorem indStackCaller_noTpidrAtSpInd_abiCallOk
    (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (fnPtr : BitVec 64)
    (hCode : ctx ⊢ CodeAtomLoaded indStackCallerAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded indStackCallerAtom pl)
    (hCallee : ∀ s0 : BitVec 64,
      ctx ⊢ FnSpecAt onExit fnPtr (indStackCalleeCallSpec s0)) :
    AbiCallOk onExit (pl.atomAddr indStackCallerAtom.id) ctx
      { stackNeed := 64
        pre := fun rb => ⌜rb.x3 = fnPtr⌝
        post := fun rb rb' => ⌜rb'.x0 = rb.x0 + rb.x1 + rb.x2⌝ }
      .sysv := by
  let stackOf : SymId → Nat := fun _ => 0
  let callerSpOf : (AllocaId → BitVec 64) → BitVec 64 :=
    frameChunksCallerSp indStackHints.frameSize indStackHints.chunks
  have hExtSound : ∀ sp0 ab,
      FrameChunksAbLayoutAt sp0 indStackHints.frameSize indStackHints.chunks ab →
      Arm64ExtSoundAtSp onExit ctx (indStackEnvCtx fnPtr ab) stackOf (callerSpOf ab) .sysv :=
    fun _ _ _ _ _ _ _ _ h => False.elim h
  have hLower :
      Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp onExit (pl.atomAddr indStackCallerAtom.id) ctx
        (fun ab => machEnvCtxAtSp onExit ctx (indStackEnvCtx fnPtr ab) stackOf (callerSpOf ab) .sysv)
        cc4In1Out 64 .sysv
        (fun sp0 ab => FrameChunksAbLayoutAt sp0 indStackHints.frameSize indStackHints.chunks ab)
        indStackFn := by
    refine arm64AtomBridge_abiLowerSoundTermNoTpidrAtSpInd onExit indStackCallerAtom pl ctx
      indStackCcTable cc4In1Out indStackHints indStackFn
      (fun ab => machEnvCtxAtSp onExit ctx (indStackEnvCtx fnPtr ab) stackOf (callerSpOf ab) .sysv)
      32 (fun _ => 32) rfl (fun _ hl => hl) hCode hVen indStackCaller_atom_ok
      (by intro _ h; cases h) (by intro _ _ _ _ _ _ _ h; cases h)
      (hIndStackLe := by intro d hd; simp [indStackHints] at hd; subst hd; decide)
      (hIndCalls := ?_)
    intro ab desc calleeCc targetPc spec _ hDesc hCc hCall
    simp only [indStackHints, List.mem_singleton] at hDesc
    subst hDesc
    rcases hCall with ⟨rfl, _, s0, rfl⟩
    have hCcEq : calleeCc = cc2In1Out := by
      have : some cc2In1Out = some calleeCc := hCc
      exact (Option.some.inj this).symm
    subst hCcEq
    refine ⟨CallSig.c 2 1 32 .sysv, rfl, ?_⟩
    exact fnSpecAt_toCallSpecAtSp_ofCallSpecExactWithSp rfl (Nat.le_refl 32) (hCallee s0)
  let callerSpec : BitVec 64 → V4CallSpec SepProp := fun _ =>
    { cc := 0
      pre := fun args =>
        match args with
        | [.int .w64 _, .int .w64 _, .int .w64 _, .int .w64 x3] => ⌜x3 = fnPtr⌝
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 _], [.int .w64 r0] =>
            ⌜r0 = x0 + x1 + x2⌝
        | _, _ => ⌜False⌝ }
  have hAbi := abiCallOk_of_wpFnTerm_noTpidrAtSp (spec := callerSpec) hExtSound hLower
    (fun _sp0 args ab _hLay => by
      dsimp only [callerSpec]
      split
      · rename_i x0 x1 x2 x3
        refine Entails.trans
          (Q := ⌜x3 = fnPtr⌝ ∗ Core.V5.midAllocaRes arm64V4Arch.logic indStackFn.allocas ab)
          (by sep_perm) (pure_sepConj_elim_left fun hFnEq => ?_)
        subst hFnEq
        have hSpAb : callerSpOf ab = ab 0 :=
          frameChunksCallerSp_eq_ab0 (frameSize := 32) (chunks := indStackHints.chunks) rfl
        prog_enter
        prog_alloca_split (ab 0) into [8, 8]
        prog_steps
        have hIndMem : (indStackEnvCtx x3 ab).callsInd x3 1
            (V4CallSpec.ofCallSpecExactWithSp 1 2 1 (callerSpOf ab) (indStackCalleeCallSpec x2)) :=
          ⟨rfl, rfl, x2, rfl⟩
        rw [← hSpAb]
        change ptsTo (callerSpOf ab) .full (AsmCore.leBytes64 x2) ∗ _ ⊢ _
        prog_ind_call! hIndMem => r0
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun hEq => ?_
        have hEq' : r0 = x0 + x1 + x2 := hEq
        rw [hSpAb]
        change ptsTo (ab 0) .full (AsmCore.leBytes64 x2) ∗ _ ⊢ _
        prog_steps
        prog_reclaim
        change _ ⊢ ⌜r0 = x0 + x1 + x2⌝
        exact pure_intro hEq'
      · exact pure_sepConj_elim_left False.elim)
  refine AbiCallOk.conseq (Nat.le_refl 64) ?_ ?_ hAbi
  · intro rb; exact Entails.rfl
  · intro rb rb'; exact Entails.rfl

/-- CPU-profile-generalized `arm64AtomBridge_abiLowerSoundTermNoTpidrAtSpInd_cpu` check. -/
theorem indStackCaller_noTpidrAtSpInd_cpu_lower
    (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (fnPtr : BitVec 64)
    (hCode : ctx ⊢ CodeAtomLoaded indStackCallerAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded indStackCallerAtom pl)
    (hCpu : ctx ⊢ AtomSep.cpuProp (fun c => AtomSep.cpuProfileSupports indStackHints.reqCpu c = true))
    (hCallee : ∀ s0 : BitVec 64,
      ctx ⊢ FnSpecAt onExit fnPtr (indStackCalleeCallSpec s0)) :
    Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp onExit (pl.atomAddr indStackCallerAtom.id) ctx
      (indStackEnvCtx fnPtr) cc4In1Out 64 .sysv
      (fun sp0 ab => FrameChunksAbLayoutAt sp0 indStackHints.frameSize indStackHints.chunks ab)
      indStackFn := by
  refine arm64AtomBridge_abiLowerSoundTermNoTpidrAtSpInd_cpu onExit indStackCallerAtom pl ctx
    indStackCcTable cc4In1Out indStackHints indStackFn (indStackEnvCtx fnPtr)
    32 (fun _ => 32) rfl (fun _ hl => hl) hCode hVen indStackCaller_atom_cpu_ok hCpu
    (by intro _ h; cases h) (by intro _ _ _ _ _ _ _ h; cases h)
    (hIndStackLe := by intro d hd; simp [indStackHints] at hd; subst hd; decide)
    (hIndCalls := ?_)
  intro ab desc calleeCc targetPc spec _ hDesc hCc hCall
  simp only [indStackHints, List.mem_singleton] at hDesc
  subst hDesc
  rcases hCall with ⟨rfl, _, s0, rfl⟩
  have hCcEq : calleeCc = cc2In1Out := by
    have : some cc2In1Out = some calleeCc := hCc
    exact (Option.some.inj this).symm
  subst hCcEq
  exact ⟨CallSig.c 2 1 32 .sysv, rfl,
    fnSpecAt_toCallSpecAtSp_ofCallSpecExactWithSp rfl (Nat.le_refl 32) (hCallee s0)⟩

/-- Entry-`sp`-free `arm64AtomBridge_abiLowerSoundTermNoTpidrWithSpInd` check. -/
theorem indStackCaller_noTpidrWithSpInd_lower
    (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (fnPtr : BitVec 64)
    (hCode : ctx ⊢ CodeAtomLoaded indStackCallerAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded indStackCallerAtom pl)
    (hCallee : ∀ s0 : BitVec 64,
      ctx ⊢ FnSpecAt onExit fnPtr (indStackCalleeCallSpec s0)) :
    Arm64AbiLowerSoundTermNoTpidrWithTailAlloca onExit (pl.atomAddr indStackCallerAtom.id) ctx
      (indStackEnvCtx fnPtr) cc4In1Out 64 .sysv
      (FrameChunksAbLayout indStackHints.frameSize indStackHints.chunks) indStackFn := by
  refine arm64AtomBridge_abiLowerSoundTermNoTpidrWithSpInd onExit indStackCallerAtom pl ctx
    indStackCcTable cc4In1Out indStackHints indStackFn (indStackEnvCtx fnPtr)
    32 (fun _ => 32) rfl (fun _ hl => hl) hCode hVen indStackCaller_atom_ok
    (by intro _ h; cases h) (by intro _ _ _ _ _ _ _ h; cases h)
    (hIndStackLe := by intro d hd; simp [indStackHints] at hd; subst hd; decide)
    (hIndCalls := ?_)
  intro ab desc calleeCc targetPc spec _ hDesc hCc hCall
  simp only [indStackHints, List.mem_singleton] at hDesc
  subst hDesc
  rcases hCall with ⟨rfl, _, s0, rfl⟩
  have hCcEq : calleeCc = cc2In1Out := by
    have : some cc2In1Out = some calleeCc := hCc
    exact (Option.some.inj this).symm
  subst hCcEq
  exact ⟨CallSig.c 2 1 32 .sysv, rfl,
    fnSpecAt_toCallSpecAtSp_ofCallSpecExactWithSp rfl (Nat.le_refl 32) (hCallee s0)⟩

/-- `Tpidr` sibling `arm64AtomBridge_abiLowerSoundTermTpidrAtSpInd` check. -/
theorem indStackCaller_tpidrAtSpInd_lower
    (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (fnPtr : BitVec 64)
    (hCode : ctx ⊢ CodeAtomLoaded indStackCallerAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded indStackCallerAtom pl)
    (hCallee : ∀ s0 : BitVec 64,
      ctx ⊢ FnSpecAt onExit fnPtr (indStackCalleeCallSpec s0)) :
    Arm64AbiLowerSoundTermTpidrWithTailAllocaAtSp onExit (pl.atomAddr indStackCallerAtom.id) ctx
      (indStackEnvCtx fnPtr) cc4In1Out 64 .sysv
      (fun sp0 ab => FrameChunksAbLayoutAt sp0 indStackHints.frameSize indStackHints.chunks ab)
      indStackFn := by
  refine arm64AtomBridge_abiLowerSoundTermTpidrAtSpInd onExit indStackCallerAtom pl ctx
    indStackCcTable cc4In1Out indStackHints indStackFn (indStackEnvCtx fnPtr)
    32 (fun _ => 32) rfl (fun _ hl => hl) hCode hVen indStackCaller_atom_ok
    (by intro _ h; cases h) (by intro _ _ _ _ _ _ _ h; cases h)
    (hIndStackLe := by intro d hd; simp [indStackHints] at hd; subst hd; decide)
    (hIndCalls := ?_)
  intro ab desc calleeCc targetPc spec _ hDesc hCc hCall
  simp only [indStackHints, List.mem_singleton] at hDesc
  subst hDesc
  rcases hCall with ⟨rfl, _, s0, rfl⟩
  have hCcEq : calleeCc = cc2In1Out := by
    have : some cc2In1Out = some calleeCc := hCc
    exact (Option.some.inj this).symm
  subst hCcEq
  exact ⟨CallSig.c 2 1 32 .sysv, rfl,
    fnSpecAt_toCallSpecAtSp_ofCallSpecExactWithSp rfl (Nat.le_refl 32) (hCallee s0)⟩

/-- Backward-compatibility canary: existing `arm64AtomBridge_abiLowerSoundTermNoTpidrAtSp`
    continues to accept register-only `V4CallSpec.toCallSpec sig spec` on `hIndCalls`. -/
theorem indStackCaller_noTpidrAtSp_compat_lower
    (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded indStackCallerAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded indStackCallerAtom pl)
    (hInd : ∀ ab targetPc spec,
      (envCtx ab).callsInd targetPc 1 spec →
      ctx ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec (CallSig.c 2 1 32 .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp onExit (pl.atomAddr indStackCallerAtom.id) ctx
      envCtx cc4In1Out 64 .sysv
      (fun sp0 ab => FrameChunksAbLayoutAt sp0 indStackHints.frameSize indStackHints.chunks ab)
      indStackFn := by
  refine arm64AtomBridge_abiLowerSoundTermNoTpidrAtSp onExit indStackCallerAtom pl ctx
    indStackCcTable cc4In1Out indStackHints indStackFn envCtx
    32 (fun _ => 32) rfl (fun _ hl => hl) hCode hVen indStackCaller_atom_ok
    (by intro _ h; cases h) (by intro _ _ _ _ _ _ _ h; cases h)
    (hIndStackLe := by intro d hd; simp [indStackHints] at hd; subst hd; decide)
    (hIndCalls := ?_)
  intro ab desc calleeCc targetPc spec _ hDesc hCc hCall
  simp only [indStackHints, List.mem_singleton] at hDesc
  subst hDesc
  have hCcEq : calleeCc = cc2In1Out := by
    have : some cc2In1Out = some calleeCc := hCc
    exact (Option.some.inj this).symm
  subst hCcEq
  exact ⟨CallSig.c 2 1 32 .sysv, rfl, hInd ab targetPc spec hCall⟩

/-! ## 2. Switch-Headed Segment Support (`checkArm64SegmentNoNonStopExitAux`) -/

private def switchSegAtom : CodeAtom :=
  { id := ⟨"widget_sw_seg", 0⟩
    debugName := "widget_switch_segment"
    align := 4
    bytes := wordsToBytesLE
      [ 0x1000008a#32, -- 0x00: adr x10, #0x10
        0x3860682b#32, -- 0x04: ldrb w11, [x1, x0]
        0x8b0b094a#32, -- 0x08: add x10, x10, x11, lsl #2
        0xd61f0140#32, -- 0x0c: br x10
        0xd2800020#32, -- 0x10: mov x0, #1
        0xd65f03c0#32, -- 0x14: ret
        0xd2800040#32, -- 0x18: mov x0, #2
        0xd65f03c0#32  -- 0x1c: ret
      ]
    relocs := [] }

private def allSaved2 : PreservedMap Arm64Loc :=
  @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc2In1Out

private def switchSegHints : Arm64AtomHints :=
  { frameSize := 0
    maxCalleeStack := 0
    chunks := []
    spills := []
    callees := []
    blocks :=
      [ { off := 0
          insnsLen := 4
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq cc2In1Out.argLocs
          spOff := 0
          saved := allSaved2
          retState := .inReg
          freeSlots := []
          dead := false
          stop := false },
        { off := 16
          insnsLen := 0
          entryLocs := []
          spOff := 0
          saved := allSaved2
          retState := .inReg
          freeSlots := []
          dead := false
          stop := true },
        { off := 24
          insnsLen := 0
          entryLocs := []
          spOff := 0
          saved := allSaved2
          retState := .inReg
          freeSlots := []
          dead := false
          stop := true } ]
    dataRefs :=
      [ { sym := 0
          target := .atom switchSegAtom.id 0
          addend := 0
          symAddend := 0 } ]
    jumpTables :=
      [ { off := 12
          selfSym := 0
          shift := 0
          scrutLoc := .x0
          armOffsets := [16, 24]
          defOffset? := none
          isStride := false } ] }

private def switchSegFn : V4Fn :=
  { cc := 1
    entry := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64, .int .w64]
          ops :=
            [ .pure (.symAddr 0 16) [],
              .pure (.bin .add .w64) [1, 2],
              .load .w8 0,
              .pure (.zext .w8 .w64) [0],
              .pure (.const .w64 2#64) [],
              .pure (.bin .shl .w64) [1, 0],
              .pure (.bin .add .w64) [5, 0],
              .pure (.symAddr 0 16) [],
              .pure (.const .w64 1#64) [],
              .pure (.cmp .eq .w64) [10, 0],
              .pure (.symAddr 0 24) [],
              .pure (.select (.int .w64)) [1, 0, 3],
              .pure (.cmp .eq .w64) [5, 0],
              .assert 0 ]
          term := .switch 14 [(1, []), (2, [])] none },
        { params := []
          ops := []
          term := .ret [] },
        { params := []
          ops := []
          term := .ret [] } ] }

theorem switchSeg_noNonStopExit_ok :
    checkArm64SegmentNoNonStopExitAux switchSegHints.blocks switchSegFn.blocks = true := by
  decide +kernel

theorem switchSeg_segment_ok :
    checkArm64AtomSegment switchSegAtom indStackCcTable switchSegHints switchSegFn = true := by
  decide +kernel

/-- Negative check: a non-stop, non-dead block ending in `.ret` is still rejected by
    `checkArm64SegmentNoNonStopExitAux`. -/
theorem switchSeg_nonStopRet_rejected :
    checkArm64SegmentNoNonStopExitAux
      (switchSegHints.blocks.map fun b => { b with stop := false })
      switchSegFn.blocks = false := by
  decide +kernel

/-- End-to-end `arm64AtomBridge_entry_to_stop_reaches` for a switch-headed segment whose entry
    block terminates in `Term.switch` and lands on `stop = true` arm blocks. -/
theorem switchSeg_entry_to_stop_reaches
    (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (tp : BitVec 64) (rb : MachineRegs) (cap : Nat) (post : List Val → SepProp)
    (hCode : ctx ⊢ CodeAtomLoaded switchSegAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded switchSegAtom pl)
    (hSpAl : rb.sp.toNat % 16 = 0) :
    let envCtx : Arm64EnvCtx :=
      { symAddr := fun _ => pl.atomAddr switchSegAtom.id
        calls := fun _ _ _ => False
        callsInd := fun _ _ _ => False
        callConvs := indStackCcTable }
    let ab : AllocaId → BitVec 64 := frameChunksAb rb.sp switchSegHints.frameSize switchSegHints.chunks
    let StackRem := StackBelow (rb.sp - BitVec.ofNat 64 switchSegHints.frameSize)
        (cap - switchSegHints.frameSize) ∗
      frameChunksPadRes rb.sp (-(switchSegHints.frameSize : Int)) switchSegHints.chunks
    Reaches onExit (pl.atomAddr switchSegAtom.id)
      ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (allocaRes switchSegFn.allocas ab -∗
          wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } switchSegFn ab
            post (fun _ => ⌜False⌝) (fun out _ => onExit out) (readCallConvArgs cc2In1Out rb))) ∗
       tpidrOwn .discarded tp)
      (fun pc' =>
        (∃ₛ (b : BlockId) (bh : Arm64AtomBlockHint) (blk : V4Block) (retVars : List VarId)
            (fs : FrameState Arm64Loc) (rb' : MachineRegs) (vs : List Val),
          ⌜pc' = pl.atomAddr switchSegAtom.id + BitVec.ofNat 64 bh.off ∧
           switchSegHints.blocks[b]? = some bh ∧ switchSegFn.blocks[b]? = some blk ∧
           bh.stop = true ∧ blk.term = .ret retVars ∧
           switchSegHints.frameSize ≤ rb.sp.toNat ∧
           FsCompat rb ab fs ∧
           rb'.sp = (fs.withSpOffset bh.spOff).currentSp ∧
           @LocMap.EnvMatches _ Arm64Loc arm64LocDecEq Arm64Loc.readLoc
             bh.entryLocs vs.reverse (arm64StateOfRegs rb' 0#64)⌝ ∗
          regsOwn rb' ∗
          PreservedMap.interp arm64L0Machine (fs.withSpOffset bh.spOff) bh.saved (arm64StateOfRegs rb' 0#64) ∗
          retAddrRes arm64L0Machine cc2In1Out (fs.withSpOffset bh.spOff) bh.retState (arm64StateOfRegs rb' 0#64) ∗
          StackRem ∗
          freeSlotsRes rb.sp bh.freeSlots ∗
          post (envGetList vs.reverse retVars)) ∗
        tpidrOwn .discarded tp) := by
  refine arm64AtomBridge_entry_to_stop_reaches onExit switchSegAtom pl ctx
    indStackCcTable cc2In1Out switchSegHints switchSegFn
    { symAddr := fun _ => pl.atomAddr switchSegAtom.id
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False
      callConvs := indStackCcTable }
    tp rb cap post rfl (fun _ hl => hl) (by decide) hCode hVen
    switchSeg_segment_ok switchSeg_noNonStopExit_ok
    ⟨switchSegHints.blocks[0], switchSegFn.blocks[0], rfl, rfl, rfl, by decide, rfl, by decide, rfl, by decide⟩
    hSpAl (Nat.zero_le cap)
    (by intro _ _ _ _ h; cases h)
    (hDataRefs := by
      intro d hd
      simp only [switchSegHints, List.mem_singleton] at hd
      subst hd
      simp [LinkPlacement.resolveTarget])

/-! ## 3. Standard Axioms Guard -/

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64IndCallAtSpAndSwitchTests.0.ProofLib.Arm64.Testing.V4.Arm64IndCallAtSpAndSwitchTests.indStackCaller_noTpidrAtSpInd_abiCallOk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms indStackCaller_noTpidrAtSpInd_abiCallOk

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64IndCallAtSpAndSwitchTests.0.ProofLib.Arm64.Testing.V4.Arm64IndCallAtSpAndSwitchTests.switchSeg_entry_to_stop_reaches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms switchSeg_entry_to_stop_reaches

end ProofLib.Arm64.Testing.V4.Arm64IndCallAtSpAndSwitchTests
