/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.V5
import ProofLib.Arm64.V4.Arm64AtomSynth
meta import ProofLib.Arm64.V4.Arm64AtomBridge
meta import ProofLib.Arm64.V4.Arm64AtomSynth

/-!
# ProofLib V4/V5 Outgoing Stack-Argument Regression Tests (`Arm64OutgoingStackArgsTests`)

End-to-end regression tests for linking V4/V5 callers that store outgoing stack arguments into
`[sp + 0 .. sp + 48)` (6 `u64` stack arguments) and call a callee whose `FnSpecAt` reads
`ptsTo rb.sp .full stackArgsBytes` via `RegLoc.sp` / `CallSig.withSp`:

1. **GPR + 6 outgoing stack arguments (`CallSig.c 2 1 ... |>.withSp`)**:
   - Real AArch64 `CodeAtom` (`sub sp, sp, #64`; `stp x29, x30, [sp, #48]`; six `str` stores to
     `[sp + 0 .. sp + 48)`; `bl widget_stack_callee`; `ldp x29, x30, [sp, #48]`; `add sp, sp, #64`;
     `ret`).
   - Kernel-checked `checkArm64Atom ... = true := by decide +kernel`.
   - End-to-end `AbiCallOk` and `FnSpecAt` proofs via ProofLib V5 (`prog_enter`, `prog_alloca_split`,
     `prog_steps`, `prog_ext_call!`, `prog_reclaim`, `abiCallOk_of_wpFnTerm_noTpidrWithSp`,
     `fnSpecAt_of_wpFnTerm_noTpidrWithSp`) and `arm64AtomBridge_abiLowerSoundTermNoTpidrWithSp`.
2. **`sret` (`x8`) + 6 outgoing stack arguments (`(CallSig.sret 2 ...).withSp`)**:
   - Real AArch64 `CodeAtom` forwarding `x8` (sret pointer), `x0`, `x1`, and 6 outgoing `u64` stack
     arguments at `[sp + 0 .. sp + 48)` to an `aapcs64Sret 2` callee via
     `V4CallSpec.ofCallSpecSretWithSp` and `arm64ExtSoundAtSp_withCall_sretWithSp`.
3. **V1 `AbiCallOk` round-trip lifting**: `FnSpecAt.ofAbiCallOk_{withSp,sret_withSp}`.
4. **Negative `#guard_msgs` test**: `prog_ext_call!` rejects a call missing the outgoing stack-arg
   buffer from LHS.
5. **Incoming caller stack arguments (`FrameChunksAbLayoutAt rb.sp`, `ab 0 + frameSize + off`)**:
   - Real AArch64 `CodeAtom` with a 32-byte frame loading 2 incoming `u64` stack arguments at
     `[rb.sp + 0 .. rb.sp + 16)` (`ab 0 + 32`, `ab 0 + 40`), proved via
     `arm64AtomBridge_abiLowerSoundTermNoTpidrAtSp`, `FrameChunksAbLayoutAt.ab0_add_frameSize_eq_sp0`,
     `FrameChunksAbLayoutAt.ab0_add_eq_sp0_add`, and `abiCallOk_of_wpFnTerm_noTpidrAtSp`.
6. **Standard axioms only** (`#print axioms` guarded by `#guard_msgs`).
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

namespace ProofLib.Arm64.Testing.V4.Arm64OutgoingStackArgsTests

private def wordsToBytesLE (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap AsmCore.leBytes32

private def stackArgsBytes (s0 s1 s2 s3 s4 s5 : BitVec 64) : List (BitVec 8) :=
  AsmCore.leBytes64 s0 ++ AsmCore.leBytes64 s1 ++ AsmCore.leBytes64 s2 ++
  AsmCore.leBytes64 s3 ++ AsmCore.leBytes64 s4 ++ AsmCore.leBytes64 s5

private theorem stackArgsBytes_eq_ptsTo (base s0 s1 s2 s3 s4 s5 : BitVec 64) :
    ptsTo base .full (stackArgsBytes s0 s1 s2 s3 s4 s5) =
      (ptsTo base .full (AsmCore.leBytes64 s0) ∗
       ptsTo (base + 8#64) .full (AsmCore.leBytes64 s1) ∗
       ptsTo (base + 16#64) .full (AsmCore.leBytes64 s2) ∗
       ptsTo (base + 24#64) .full (AsmCore.leBytes64 s3) ∗
       ptsTo (base + 32#64) .full (AsmCore.leBytes64 s4) ∗
       ptsTo (base + 40#64) .full (AsmCore.leBytes64 s5)) := by
  have hL : ∀ w : BitVec 64, (AsmCore.leBytes64 w).length = 8 := fun _ => rfl
  have hB : ∀ (a b : List (BitVec 8)), a.length ≤ 48 → b.length = 8 → a.length + b.length ≤ 2 ^ 64 := by
    intro _ _ ha hb; omega
  simp only [stackArgsBytes]
  rw [ptsTo_append (by simp [hL]), ptsTo_append (by simp [hL]), ptsTo_append (by simp [hL]),
      ptsTo_append (by simp [hL]), ptsTo_append (by simp [hL])]
  simp only [List.length_append, hL]
  have h16 : base + BitVec.ofNat 64 (8 + 8) = base + 16#64 := rfl
  have h24 : base + BitVec.ofNat 64 (8 + 8 + 8) = base + 24#64 := rfl
  have h32 : base + BitVec.ofNat 64 (8 + 8 + 8 + 8) = base + 32#64 := rfl
  have h40 : base + BitVec.ofNat 64 (8 + 8 + 8 + 8 + 8) = base + 40#64 := rfl
  rw [show BitVec.ofNat 64 8 = 8#64 from rfl, h16, h24, h32, h40]
  sep_perm

/-! ## 1. GPR Caller Storing 6 Outgoing Stack Args to `[sp + 0 .. sp + 48)` -/

private def cc8In1Out : CallConv Arm64Loc := aapcs64CallConv 8 1 0 0 false
private def cc2In1Out : CallConv Arm64Loc := aapcs64CallConv 2 1 0 0 false
private def ccSret8In : CallConv Arm64Loc := aapcs64Sret 8
private def ccSret2In : CallConv Arm64Loc := aapcs64Sret 2

private def outStackCcTable : CallConvTable Arm64Loc :=
  arm64CallConvTableOf [(0, cc8In1Out), (1, cc2In1Out), (2, ccSret8In), (3, ccSret2In)]

/-- Synthetic AArch64 caller:
    - Allocates 64-byte frame (`sub sp, sp, #64`) and saves `x29, x30` at `[sp, #48]`.
    - Stores `x2..x7` into the 6 outgoing stack argument slots `[sp + 0 .. sp + 48)`.
    - Calls `widget_stack_callee` (`x0, x1` in registers + 6 stack args at `[sp .. sp + 48)`).
    - Restores `x29, x30`, tears down the 64-byte frame, and returns `x0`. -/
private def outStackCallerAtom : CodeAtom :=
  { id := ⟨"widget_out_stack_caller", 0⟩
    debugName := "widget_out_stack_caller"
    align := 4
    bytes := wordsToBytesLE
      [ 0xd10103ff#32, -- 0:  sub sp, sp, #64
        0xa9037bfd#32, -- 4:  stp x29, x30, [sp, #48]
        0xf90003e2#32, -- 8:  str x2, [sp, #0]
        0xf90007e3#32, -- 12: str x3, [sp, #8]
        0xf9000be4#32, -- 16: str x4, [sp, #16]
        0xf9000fe5#32, -- 20: str x5, [sp, #24]
        0xf90013e6#32, -- 24: str x6, [sp, #32]
        0xf90017e7#32, -- 28: str x7, [sp, #40]
        0x94000000#32, -- 32: bl widget_stack_callee (.call26 at offset 32)
        0xa9437bfd#32, -- 36: ldp x29, x30, [sp, #48]
        0x910103ff#32, -- 40: add sp, sp, #64
        0xd65f03c0#32  -- 44: ret
      ]
    relocs :=
      [ { offset := 32
          kind := .call26
          target := .sym "widget_stack_callee" false
          addend := 0 } ] }

private def outStackHints : Arm64AtomHints :=
  { frameSize := 64
    maxCalleeStack := 32
    chunks := [.localAlloca 0 48, .saved, .saved]
    spills := []
    callees :=
      [ { sym := 0
          target := .sym "widget_stack_callee" false
          addend := 0
          ccId := 1
          stackNeed := 32
          flavor := .sysv } ]
    blocks :=
      [ { off := 0
          insnsLen := 12
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq cc8In1Out.argLocs
          spOff := 0
          saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc8In1Out
          retState := .inReg
          freeSlots := [-16, -8]
          dead := false } ]
    dataRefs := [] }

/-- Lifted V4 IR for `outStackCallerAtom`:
    entry params `[x0, x1, x2, x3, x4, x5, x6, x7]` sit at de Bruijn indices
    `x0=7, x1=6, x2=5, x3=4, x4=3, x5=2, x6=1, x7=0` on block entry. -/
private def outStackFn : V4Fn :=
  { cc := 0
    entry := 0
    allocas := [{ size := 48, align := 8 }]
    blocks :=
      [ { params := List.replicate 8 (.int .w64)
          ops :=
            [ .pure (.allocaAddr 0 0) []     -- env len 9:  ab 0 + 0; x2=6
            , .store .w64 0 6
            , .pure (.allocaAddr 0 8) []     -- env len 10: ab 0 + 8; x3=6
            , .store .w64 0 6
            , .pure (.allocaAddr 0 16) []    -- env len 11: ab 0 + 16; x4=6
            , .store .w64 0 6
            , .pure (.allocaAddr 0 24) []    -- env len 12: ab 0 + 24; x5=6
            , .store .w64 0 6
            , .pure (.allocaAddr 0 32) []    -- env len 13: ab 0 + 32; x6=6
            , .store .w64 0 6
            , .pure (.allocaAddr 0 40) []    -- env len 14: ab 0 + 40; x7=6
            , .store .w64 0 6
            , .call 0 1 [13, 12]             -- call sym=0 cc=1 (x0, x1); env len 15
            ]
          term := .ret [0] } ] }

theorem outStackCaller_atom_ok :
    checkArm64Atom outStackCallerAtom outStackCcTable outStackHints outStackFn = true := by
  decide +kernel

/-- Callee `CallSpec` with `sig := (CallSig.c 2 1 32 .sysv).withSp`:
    reads `x0, x1` plus 6 outgoing stack arguments at `[rb.sp .. rb.sp + 48)` via
    `ptsTo (CallSpec.a64 args 2) .full (stackArgsBytes s0 s1 s2 s3 s4 s5)` and returns
    the sum of all 8 arguments while preserving the 48-byte stack-arg buffer. -/
private def widgetStackCalleeExactCallSpec
    (s0 s1 s2 s3 s4 s5 : BitVec 64) : CallSpec where
  sig := (CallSig.c 2 1 32 .sysv).withSp
  pre args :=
    ptsTo (CallSpec.a64 args 2) .full (stackArgsBytes s0 s1 s2 s3 s4 s5)
  post args rets :=
    ⌜CallSpec.a64 rets 0 =
      CallSpec.a64 args 0 + CallSpec.a64 args 1 + s0 + s1 + s2 + s3 + s4 + s5⌝ ∗
    ptsTo (CallSpec.a64 args 2) .full (stackArgsBytes s0 s1 s2 s3 s4 s5)

/-- End-to-end `AbiCallOk` proof for `outStackCallerAtom` calling `widget_stack_callee`
    whose `FnSpecAt` reads `ptsTo rb.sp .full (stackArgsBytes s0..s5)`. -/
theorem outStackCaller_abiCallOk
    (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded outStackCallerAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded outStackCallerAtom pl)
    (hStrong : pl.isUndefWeakTarget (.sym "widget_stack_callee" false) = false)
    (hCallee : ∀ s0 s1 s2 s3 s4 s5 : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym "widget_stack_callee" false) 0)
        (widgetStackCalleeExactCallSpec s0 s1 s2 s3 s4 s5)) :
    AbiCallOk onExit (pl.atomAddr outStackCallerAtom.id) ctx
      { stackNeed := 96
        pre := fun _ => emp
        post := fun rb rb' =>
          ⌜rb'.x0 = rb.x0 + rb.x1 + rb.x2 + rb.x3 + rb.x4 + rb.x5 + rb.x6 + rb.x7⌝ }
      .sysv := by
  let symAddr : SymId → BitVec 64 := fun _ => pl.resolveTarget (.sym "widget_stack_callee" false) 0
  let stackOf : SymId → Nat := fun _ => 32
  let callerSpOf : (AllocaId → BitVec 64) → BitVec 64 :=
    frameChunksCallerSp outStackHints.frameSize outStackHints.chunks
  let extFn : (AllocaId → BitVec 64) → Arm64EnvCtx := fun ab =>
    { symAddr := symAddr
      calls := fun s cId sp =>
        s = 0 ∧ cId = 1 ∧
        ∃ s0 s1 s2 s3 s4 s5 : BitVec 64,
          sp = V4CallSpec.ofCallSpecExactWithSp 1 2 1 (callerSpOf ab)
            (widgetStackCalleeExactCallSpec s0 s1 s2 s3 s4 s5)
      callsInd := fun _ _ _ => False
      callConvs := outStackCcTable }
  have hExtSound : ∀ ab,
      FrameChunksAbLayout outStackHints.frameSize outStackHints.chunks ab →
      Arm64ExtSoundAtSp onExit ctx (extFn ab) stackOf (callerSpOf ab) .sysv := by
    intro ab _ s cId c sig sp hCall hLk hSig
    rcases hCall with ⟨rfl, rfl, s0, s1, s2, s3, s4, s5, rfl⟩
    have hCcEq : c = cc2In1Out := by
      have : some cc2In1Out = some c := hLk
      exact (Option.some.inj this).symm
    subst hCcEq
    have hSigEq : sig = CallSig.c 2 1 32 .sysv := by
      have h0 : callConvToCallSig? cc2In1Out 32 .sysv = some (CallSig.c 2 1 32 .sysv) := rfl
      rw [h0] at hSig; exact (Option.some.inj hSig).symm
    subst hSigEq
    exact fnSpecAt_toCallSpecAtSp_ofCallSpecExactWithSp rfl (Nat.le_refl 32)
      (hCallee s0 s1 s2 s3 s4 s5)
  have hLower :
      Arm64AbiLowerSoundTermNoTpidrWithTailAlloca onExit (pl.atomAddr outStackCallerAtom.id) ctx
        (fun ab => machEnvCtxAtSp onExit ctx (extFn ab) stackOf (callerSpOf ab) .sysv)
        cc8In1Out 96 .sysv
        (FrameChunksAbLayout outStackHints.frameSize outStackHints.chunks) outStackFn := by
    refine arm64AtomBridge_abiLowerSoundTermNoTpidrWithSp onExit outStackCallerAtom pl ctx
      outStackCcTable cc8In1Out outStackHints outStackFn
      (fun ab => machEnvCtxAtSp onExit ctx (extFn ab) stackOf (callerSpOf ab) .sysv)
      32 (fun _ => 32) rfl (fun _ hl => hl) hCode hVen outStackCaller_atom_ok
      (fun _ _ => Nat.le_refl 32) ?_
    intro ab desc calleeCc sig spec _ _ hDesc hCc hSig hCall
    simp only [outStackHints, List.mem_singleton] at hDesc
    subst hDesc
    exact ⟨hStrong, machEnvCtxAtSp_fnSpecAt hCc hSig hCall⟩
  let callerSpec : V4CallSpec SepProp :=
    { cc := 0
      pre := fun args =>
        match args with
        | [.int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _,
           .int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _] => emp
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3,
           .int .w64 x4, .int .w64 x5, .int .w64 x6, .int .w64 x7], [.int .w64 r0] =>
            ⌜r0 = x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7⌝
        | _, _ => ⌜False⌝ }
  have hAbi := abiCallOk_of_wpFnTerm_noTpidrWithSp (spec := callerSpec) hExtSound hLower
    (fun args ab _ => by
      dsimp only [callerSpec]
      split
      · rename_i x0 x1 x2 x3 x4 x5 x6 x7
        have hSpAb : callerSpOf ab = ab 0 :=
          frameChunksCallerSp_eq_ab0 (frameSize := 64) (chunks := outStackHints.chunks) rfl
        prog_enter
        prog_alloca_split (ab 0) into [8, 8, 8, 8, 8, 8]
        prog_steps
        have hCallMem : (extFn ab).calls 0 1
            (V4CallSpec.ofCallSpecExactWithSp 1 2 1 (callerSpOf ab)
              (widgetStackCalleeExactCallSpec x2 x3 x4 x5 x6 x7)) :=
          ⟨rfl, rfl, x2, x3, x4, x5, x6, x7, rfl⟩
        have hPack :
            (ptsTo (ab 0) .full (AsmCore.leBytes64 x2) ∗
             ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 x3) ∗
             ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 x4) ∗
             ptsTo (ab 0 + 24#64) .full (AsmCore.leBytes64 x5) ∗
             ptsTo (ab 0 + 32#64) .full (AsmCore.leBytes64 x6) ∗
             ptsTo (ab 0 + 40#64) .full (AsmCore.leBytes64 x7)) ⊢
            ptsTo (callerSpOf ab) .full (stackArgsBytes x2 x3 x4 x5 x6 x7) := by
          rw [hSpAb, stackArgsBytes_eq_ptsTo]; exact Entails.rfl
        refine Entails.trans
          (Q := ptsTo (callerSpOf ab) .full (stackArgsBytes x2 x3 x4 x5 x6 x7) ∗
                ⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ emp)
          (Entails.trans (by sep_perm) (sepConj_mono_left _ hPack)) ?_
        prog_ext_call! hCallMem => r0
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun hEq => ?_
        have hEq' : r0 = x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 := hEq
        change ptsTo (callerSpOf ab) .full (stackArgsBytes x2 x3 x4 x5 x6 x7) ∗ _ ⊢ _
        prog_steps
        rw [hSpAb, stackArgsBytes_eq_ptsTo]
        prog_reclaim
        change _ ⊢ ⌜r0 = x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7⌝
        exact pure_intro hEq'
      · exact pure_sepConj_elim_left False.elim)
  refine AbiCallOk.conseq (Nat.le_refl 96) ?_ ?_ hAbi
  · intro rb; exact Entails.rfl
  · intro rb rb'; exact Entails.rfl

/-! ## 2. `sret` (`x8`) + 6 Outgoing Stack Args (`(CallSig.sret 2 ...).withSp`) -/

/-- Synthetic AArch64 `sret` caller forwarding `x8` (sret buffer), `x0`, `x1`, and storing
    `x2..x7` to `[sp + 0 .. sp + 48)` before calling an `aapcs64Sret 2` callee. -/
private def outStackSretCallerAtom : CodeAtom :=
  { outStackCallerAtom with
    id := ⟨"widget_out_stack_sret_caller", 0⟩
    debugName := "widget_out_stack_sret_caller"
    relocs :=
      [ { offset := 32
          kind := .call26
          target := .sym "widget_sret_stack_callee" false
          addend := 0 } ] }

private def outStackSretHints : Arm64AtomHints :=
  { outStackHints with
    callees :=
      [ { sym := 0
          target := .sym "widget_sret_stack_callee" false
          addend := 0
          ccId := 3
          stackNeed := 32
          flavor := .sysv } ]
    blocks :=
      [ { off := 0
          insnsLen := 12
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq ccSret8In.argLocs
          spOff := 0
          saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp ccSret8In
          retState := .inReg
          freeSlots := [-16, -8]
          dead := false } ] }

private def outStackSretFn : V4Fn :=
  { cc := 2
    entry := 0
    allocas := [{ size := 48, align := 8 }]
    blocks :=
      [ { params := List.replicate 9 (.int .w64)
          ops :=
            [ .pure (.allocaAddr 0 0) []     -- env len 10: x0=9, x1=8, x2=7, ..., x7=2, x8=1
            , .store .w64 0 7
            , .pure (.allocaAddr 0 8) []     -- env len 11: x3=7
            , .store .w64 0 7
            , .pure (.allocaAddr 0 16) []    -- env len 12: x4=7
            , .store .w64 0 7
            , .pure (.allocaAddr 0 24) []    -- env len 13: x5=7
            , .store .w64 0 7
            , .pure (.allocaAddr 0 32) []    -- env len 14: x6=7
            , .store .w64 0 7
            , .pure (.allocaAddr 0 40) []    -- env len 15: x7=7
            , .store .w64 0 7
            , .call 0 3 [14, 13, 6]          -- call sym=0 cc=3 (x0, x1, x8)
            ]
          term := .ret [] } ] }

theorem outStackSretCaller_atom_ok :
    checkArm64Atom outStackSretCallerAtom outStackCcTable outStackSretHints outStackSretFn = true := by
  decide +kernel

/-- Callee `CallSpec` with `sig := (CallSig.sret 2 32 .sysv).withSp` (`[x8, x0, x1, sp]`):
    writes the sum of all 8 arguments into `[x8]` while reading `[rb.sp .. rb.sp + 48)`. -/
private def widgetSretStackCalleeCallSpec
    (s0 s1 s2 s3 s4 s5 : BitVec 64) : CallSpec where
  sig := (CallSig.sret 2 32 .sysv).withSp
  pre args :=
    ptsToUninit (CallSpec.a64 args 0) 8 ∗
    ptsTo (CallSpec.a64 args 3) .full (stackArgsBytes s0 s1 s2 s3 s4 s5)
  post args _ :=
    ptsToU64 (CallSpec.a64 args 0) .full
      (CallSpec.a64 args 1 + CallSpec.a64 args 2 + s0 + s1 + s2 + s3 + s4 + s5) ∗
    ptsTo (CallSpec.a64 args 3) .full (stackArgsBytes s0 s1 s2 s3 s4 s5)

/-- End-to-end `AbiCallOk` proof for an `sret` caller linking a `(CallSig.sret 2 32 .sysv).withSp`
    callee via `arm64ExtSoundAtSp_withCall_sretWithSp` and `V4CallSpec.ofCallSpecSretWithSp`. -/
theorem outStackSretCaller_abiCallOk
    (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded outStackSretCallerAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded outStackSretCallerAtom pl)
    (hStrong : pl.isUndefWeakTarget (.sym "widget_sret_stack_callee" false) = false)
    (hCallee : ∀ s0 s1 s2 s3 s4 s5 : BitVec 64,
      ctx ⊢ FnSpecAt onExit (pl.resolveTarget (.sym "widget_sret_stack_callee" false) 0)
        (widgetSretStackCalleeCallSpec s0 s1 s2 s3 s4 s5)) :
    AbiCallOk onExit (pl.atomAddr outStackSretCallerAtom.id) ctx
      { stackNeed := 96
        pre := fun rb => ptsToUninit rb.x8 8
        post := fun rb _ =>
          ptsToU64 rb.x8 .full
            (rb.x0 + rb.x1 + rb.x2 + rb.x3 + rb.x4 + rb.x5 + rb.x6 + rb.x7) }
      .sysv := by
  let symAddr : SymId → BitVec 64 := fun _ => pl.resolveTarget (.sym "widget_sret_stack_callee" false) 0
  let stackOf : SymId → Nat := fun _ => 32
  let callerSpOf : (AllocaId → BitVec 64) → BitVec 64 :=
    frameChunksCallerSp outStackSretHints.frameSize outStackSretHints.chunks
  let extFn : (AllocaId → BitVec 64) → Arm64EnvCtx := fun ab =>
    { symAddr := symAddr
      calls := fun s cId sp =>
        s = 0 ∧ cId = 3 ∧
        ∃ s0 s1 s2 s3 s4 s5 : BitVec 64,
          sp = V4CallSpec.ofCallSpecSretWithSp 3 2 (callerSpOf ab)
            (widgetSretStackCalleeCallSpec s0 s1 s2 s3 s4 s5)
      callsInd := fun _ _ _ => False
      callConvs := outStackCcTable }
  have hExtSound : ∀ ab,
      FrameChunksAbLayout outStackSretHints.frameSize outStackSretHints.chunks ab →
      Arm64ExtSoundAtSp onExit ctx (extFn ab) stackOf (callerSpOf ab) .sysv := by
    intro ab _ s cId c sig sp hCall hLk hSig
    rcases hCall with ⟨rfl, rfl, s0, s1, s2, s3, s4, s5, rfl⟩
    have hCcEq : c = ccSret2In := by
      have : some ccSret2In = some c := hLk
      exact (Option.some.inj this).symm
    subst hCcEq
    have hSigEq : sig = aapcs64SretCallSig 2 32 .sysv := by
      have h0 : callConvToCallSig? ccSret2In 32 .sysv = some (aapcs64SretCallSig 2 32 .sysv) := rfl
      rw [h0] at hSig; exact (Option.some.inj hSig).symm
    subst hSigEq
    exact fnSpecAt_toCallSpecAtSp_ofCallSpecSretWithSp rfl (Nat.le_refl 32)
      (hCallee s0 s1 s2 s3 s4 s5)
  have hLower :
      Arm64AbiLowerSoundTermNoTpidrWithTailAlloca onExit (pl.atomAddr outStackSretCallerAtom.id) ctx
        (fun ab => machEnvCtxAtSp onExit ctx (extFn ab) stackOf (callerSpOf ab) .sysv)
        ccSret8In 96 .sysv
        (FrameChunksAbLayout outStackSretHints.frameSize outStackSretHints.chunks) outStackSretFn := by
    refine arm64AtomBridge_abiLowerSoundTermNoTpidrWithSp onExit outStackSretCallerAtom pl ctx
      outStackCcTable ccSret8In outStackSretHints outStackSretFn
      (fun ab => machEnvCtxAtSp onExit ctx (extFn ab) stackOf (callerSpOf ab) .sysv)
      32 (fun _ => 32) rfl (fun _ hl => hl) hCode hVen outStackSretCaller_atom_ok
      (fun _ _ => Nat.le_refl 32) ?_
    intro ab desc calleeCc sig spec _ _ hDesc hCc hSig hCall
    simp only [outStackSretHints, List.mem_singleton] at hDesc
    subst hDesc
    exact ⟨hStrong, machEnvCtxAtSp_fnSpecAt hCc hSig hCall⟩
  let callerSpec : V4CallSpec SepProp :=
    { cc := 2
      pre := fun args =>
        match args with
        | [.int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _,
           .int .w64 _, .int .w64 _, .int .w64 _, .int .w64 _, .int .w64 sretPtr] =>
            ptsToUninit sretPtr 8
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3,
           .int .w64 x4, .int .w64 x5, .int .w64 x6, .int .w64 x7, .int .w64 sretPtr], [] =>
            ptsToU64 sretPtr .full (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7)
        | _, _ => ⌜False⌝ }
  have hAbi := abiCallOk_of_wpFnTerm_noTpidrWithSp (spec := callerSpec) hExtSound hLower
    (fun args ab _ => by
      dsimp only [callerSpec]
      split
      · rename_i x0 x1 x2 x3 x4 x5 x6 x7 sretPtr
        have hSpAb : callerSpOf ab = ab 0 :=
          frameChunksCallerSp_eq_ab0 (frameSize := 64) (chunks := outStackSretHints.chunks) rfl
        prog_enter
        prog_alloca_split (ab 0) into [8, 8, 8, 8, 8, 8]
        prog_steps
        have hCallMem : (extFn ab).calls 0 3
            (V4CallSpec.ofCallSpecSretWithSp 3 2 (callerSpOf ab)
              (widgetSretStackCalleeCallSpec x2 x3 x4 x5 x6 x7)) :=
          ⟨rfl, rfl, x2, x3, x4, x5, x6, x7, rfl⟩
        have hPack :
            (ptsTo (ab 0) .full (AsmCore.leBytes64 x2) ∗
             ptsTo (ab 0 + 8#64) .full (AsmCore.leBytes64 x3) ∗
             ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes64 x4) ∗
             ptsTo (ab 0 + 24#64) .full (AsmCore.leBytes64 x5) ∗
             ptsTo (ab 0 + 32#64) .full (AsmCore.leBytes64 x6) ∗
             ptsTo (ab 0 + 40#64) .full (AsmCore.leBytes64 x7)) ⊢
            ptsTo (callerSpOf ab) .full (stackArgsBytes x2 x3 x4 x5 x6 x7) := by
          rw [hSpAb, stackArgsBytes_eq_ptsTo]; exact Entails.rfl
        refine Entails.trans
          (Q := ptsToUninit sretPtr 8 ∗
                ptsTo (callerSpOf ab) .full (stackArgsBytes x2 x3 x4 x5 x6 x7) ∗
                ⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗ emp)
          (Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_left _ hPack))) ?_
        prog_ext_call! hCallMem => _
        change (ptsToU64 sretPtr .full (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7) ∗
          ptsTo (callerSpOf ab) .full (stackArgsBytes x2 x3 x4 x5 x6 x7)) ∗ _ ⊢ _
        prog_steps
        rw [hSpAb, stackArgsBytes_eq_ptsTo]
        prog_reclaim
        change _ ⊢ ptsToU64 sretPtr .full (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7)
        sep_perm
      · exact pure_sepConj_elim_left False.elim)
  refine AbiCallOk.conseq (Nat.le_refl 96) ?_ ?_ hAbi
  · intro rb; exact Entails.rfl
  · intro rb rb'; exact Entails.rfl

/-! ## 3. Lifting V1 `AbiCallOk` (`ptsTo rb.sp .full stackArgsBytes`) Directly into `FnSpecAt` -/

/-- Round-trip composition: a callee specified directly as a V1 `AbiCallOk` reading
    `ptsTo rb.sp .full (stackArgsBytes s0..s5)` lifts via `FnSpecAt.ofAbiCallOk_withSp` and links
    directly into `outStackCaller_abiCallOk`. -/
theorem outStackCaller_fromAbiCallOk
    (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded outStackCallerAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded outStackCallerAtom pl)
    (hStrong : pl.isUndefWeakTarget (.sym "widget_stack_callee" false) = false)
    (hCalleeAbi : ∀ s0 s1 s2 s3 s4 s5 : BitVec 64,
      AbiCallOk onExit (pl.resolveTarget (.sym "widget_stack_callee" false) 0) ctx
        { stackNeed := 32
          pre := fun rb => ptsTo rb.sp .full (stackArgsBytes s0 s1 s2 s3 s4 s5)
          post := fun rb rb' =>
            ⌜rb'.x0 = rb.x0 + rb.x1 + s0 + s1 + s2 + s3 + s4 + s5⌝ ∗
            ptsTo rb.sp .full (stackArgsBytes s0 s1 s2 s3 s4 s5) }
        .sysv) :
    AbiCallOk onExit (pl.atomAddr outStackCallerAtom.id) ctx
      { stackNeed := 96
        pre := fun _ => emp
        post := fun rb rb' =>
          ⌜rb'.x0 = rb.x0 + rb.x1 + rb.x2 + rb.x3 + rb.x4 + rb.x5 + rb.x6 + rb.x7⌝ }
      .sysv :=
  outStackCaller_abiCallOk onExit pl ctx hCode hVen hStrong fun s0 s1 s2 s3 s4 s5 => by
    have hFn := FnSpecAt.ofAbiCallOk_withSp (nArgs := 2) (nRets := 1) (stackNeed := 32)
      (Nat.le_refl 32)
      (fun _ sp => ptsTo sp .full (stackArgsBytes s0 s1 s2 s3 s4 s5))
      (fun xs sp rs =>
        ⌜rs.getD 0 0#64 = xs.getD 0 0#64 + xs.getD 1 0#64 + s0 + s1 + s2 + s3 + s4 + s5⌝ ∗
        ptsTo sp .full (stackArgsBytes s0 s1 s2 s3 s4 s5))
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hCalleeAbi s0 s1 s2 s3 s4 s5)
    exact Entails.trans hFn (fnSpecAt_mono
      (fun _ => Entails.rfl)
      (fun args rets => by
        dsimp only [widgetStackCalleeExactCallSpec, CallSpec.a64, CallSpec.listGetD]
        have h0 : ((args.take 2).map AbiVal.as64).getD 0 0#64 =
            (CallSpec.listGetD args 0 (.gpr 0#64)).as64 := by cases args <;> rfl
        have h1 : ((args.take 2).map AbiVal.as64).getD 1 0#64 =
            (CallSpec.listGetD args 1 (.gpr 0#64)).as64 := by
          cases args with | nil => rfl | cons _ tl => cases tl <;> rfl
        have hr : (rets.map AbiVal.as64).getD 0 0#64 =
            (CallSpec.listGetD rets 0 (.gpr 0#64)).as64 := by cases rets <;> rfl
        simp only [h0, h1, hr]; exact Entails.rfl))

/-- Round-trip composition for `sret`: a callee specified as a V1 `AbiCallOk` reading both `rb.x8`
    and `ptsTo rb.sp .full (stackArgsBytes s0..s5)` lifts via `FnSpecAt.ofAbiCallOk_sret_withSp`
    and links directly into `outStackSretCaller_abiCallOk`. -/
theorem outStackSretCaller_fromAbiCallOk
    (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded outStackSretCallerAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded outStackSretCallerAtom pl)
    (hStrong : pl.isUndefWeakTarget (.sym "widget_sret_stack_callee" false) = false)
    (hCalleeAbi : ∀ s0 s1 s2 s3 s4 s5 : BitVec 64,
      AbiCallOk onExit (pl.resolveTarget (.sym "widget_sret_stack_callee" false) 0) ctx
        { stackNeed := 32
          pre := fun rb =>
            ptsToUninit rb.x8 8 ∗ ptsTo rb.sp .full (stackArgsBytes s0 s1 s2 s3 s4 s5)
          post := fun rb _ =>
            ptsToU64 rb.x8 .full (rb.x0 + rb.x1 + s0 + s1 + s2 + s3 + s4 + s5) ∗
            ptsTo rb.sp .full (stackArgsBytes s0 s1 s2 s3 s4 s5) }
        .sysv) :
    AbiCallOk onExit (pl.atomAddr outStackSretCallerAtom.id) ctx
      { stackNeed := 96
        pre := fun rb => ptsToUninit rb.x8 8
        post := fun rb _ =>
          ptsToU64 rb.x8 .full (rb.x0 + rb.x1 + rb.x2 + rb.x3 + rb.x4 + rb.x5 + rb.x6 + rb.x7) }
      .sysv :=
  outStackSretCaller_abiCallOk onExit pl ctx hCode hVen hStrong fun s0 s1 s2 s3 s4 s5 => by
    have hFn := FnSpecAt.ofAbiCallOk_sret_withSp (nArgs := 2) (stackNeed := 32)
      (Nat.le_refl 32)
      (fun sretPtr _ sp =>
        ptsToUninit sretPtr 8 ∗ ptsTo sp .full (stackArgsBytes s0 s1 s2 s3 s4 s5))
      (fun sretPtr xs sp =>
        ptsToU64 sretPtr .full (xs.getD 0 0#64 + xs.getD 1 0#64 + s0 + s1 + s2 + s3 + s4 + s5) ∗
        ptsTo sp .full (stackArgsBytes s0 s1 s2 s3 s4 s5))
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hCalleeAbi s0 s1 s2 s3 s4 s5)
    exact Entails.trans hFn (fnSpecAt_mono
      (fun _ => Entails.rfl)
      (fun args _ => by
        dsimp only [widgetSretStackCalleeCallSpec, CallSpec.a64, CallSpec.listGetD]
        have h0 : (((args.drop 1).take 2).map AbiVal.as64).getD 0 0#64 =
            (CallSpec.listGetD args 1 (.gpr 0#64)).as64 := by
          cases args with | nil => rfl | cons _ tl => cases tl <;> rfl
        have h1 : (((args.drop 1).take 2).map AbiVal.as64).getD 1 0#64 =
            (CallSpec.listGetD args 2 (.gpr 0#64)).as64 := by
          cases args with
          | nil => rfl
          | cons _ tl => cases tl with | nil => rfl | cons _ tl2 => cases tl2 <;> rfl
        simp only [h0, h1]; exact Entails.rfl))

/-! ## 4. Negative `#guard_msgs` Test for Missing Stack-Arg Buffer in `prog_ext_call!` -/

/-- error: prog_ext_call!: could not automatically pull callee precondition
  (V4CallSpec.ofCallSpecExactWithSp 1 2 1 (ab 0) (widgetStackCalleeExactCallSpec x2 x3 x4 x5 x6 x7)).pre
  [Val.int W.w64 x0, Val.int W.w64 x1]
from LHS
  emp
(pass explicit `with F` for `hCallMem` instead) -/
#guard_msgs in
example (onExit : ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 64)
    (ext : Arm64EnvCtx)
    (hCallMem : ext.calls 0 1
      (V4CallSpec.ofCallSpecExactWithSp 1 2 1 (ab 0)
        (widgetStackCalleeExactCallSpec x2 x3 x4 x5 x6 x7))) :
    emp ⊢
      wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased ProofLib.Core.V5.MidProg.empty ext
        { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased ext { tlsBase := 0#64 } ab (fun o _ => onExit o)
        [.call 0 1 [1, 0]] [.int .w64 x1, .int .w64 x0] (fun _ => emp) := by
  prog_ext_call! hCallMem => r0

/-! ## 5. Incoming Caller Stack Arguments (`FrameChunksAbLayoutAt rb.sp`, `ab 0 + frameSize + off`) -/

/-- Synthetic AArch64 callee with a 32-byte frame (`sub sp, sp, #32`) reading 2 incoming `u64`
    caller stack arguments at `[rb.sp + 0 .. rb.sp + 16)` (addressed post-prologue as `[sp, #32]`
    and `[sp, #40]`, lifted as `ab 0 + 32` and `ab 0 + 40`), returning `x0 + x1 + s0 + s1`. -/
private def inStackCalleeAtom : CodeAtom :=
  { id := ⟨"widget_in_stack_callee", 0⟩
    debugName := "widget_in_stack_callee"
    align := 4
    bytes := wordsToBytesLE
      [ 0xd10083ff#32, -- 0:  sub sp, sp, #32
        0xa9017bfd#32, -- 4:  stp x29, x30, [sp, #16]
        0xf94013e2#32, -- 8:  ldr x2, [sp, #32]  (caller [rb.sp + 0])
        0xf94017e3#32, -- 12: ldr x3, [sp, #40]  (caller [rb.sp + 8])
        0x8b010000#32, -- 16: add x0, x0, x1
        0x8b020000#32, -- 20: add x0, x0, x2
        0x8b030000#32, -- 24: add x0, x0, x3
        0xa9417bfd#32, -- 28: ldp x29, x30, [sp, #16]
        0x910083ff#32, -- 32: add sp, sp, #32
        0xd65f03c0#32  -- 36: ret
      ]
    relocs := [] }

private def inStackHints : Arm64AtomHints :=
  { frameSize := 32
    maxCalleeStack := 0
    chunks := [.localAlloca 0 16, .saved, .saved]
    spills := []
    callees := []
    blocks :=
      [ { off := 0
          insnsLen := 10
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq cc2In1Out.argLocs
          spOff := 0
          saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc2In1Out
          retState := .inReg
          freeSlots := [-16, -8]
          dead := false } ]
    dataRefs := [] }

/-- Lifted V4 IR for `inStackCalleeAtom`: entry params `[x0, x1]` (`x0=1, x1=0`). -/
private def inStackFn : V4Fn :=
  { cc := 1
    allocas := [{ size := 16, align := 8 }]
    entry := 0
    blocks :=
      [ { params := [.int .w64, .int .w64]
          ops :=
            [ .pure (.allocaAddr 0 32) [],   -- env 0: ab 0 + 32 = rb.sp + 0
              .load .w64 0,                  -- env 0: s0
              .pure (.allocaAddr 0 40) [],   -- env 0: ab 0 + 40 = rb.sp + 8
              .load .w64 0,                  -- env 0: s1 (s0 at 2, x1 at 4, x0 at 5)
              .pure (.bin .add .w64) [5, 4], -- env 0: x0 + x1 (s1 at 1, s0 at 3)
              .pure (.bin .add .w64) [0, 3], -- env 0: x0 + x1 + s0 (s1 at 2)
              .pure (.bin .add .w64) [0, 2]  -- env 0: x0 + x1 + s0 + s1
            ]
          term := .ret [0] } ] }

private theorem inStackCallee_atom_ok :
    checkArm64Atom inStackCalleeAtom outStackCcTable inStackHints inStackFn = true := by
  decide +kernel

/-- End-to-end `FnSpecAt` proof for `inStackCalleeAtom` reading incoming caller stack arguments at
    `[rb.sp + 0 .. rb.sp + 16)` via `arm64AtomBridge_abiLowerSoundTermNoTpidrAtSp`,
    `FrameChunksAbLayoutAt.ab0_add_frameSize_eq_sp0`, `FrameChunksAbLayoutAt.ab0_add_eq_sp0_add`,
    and `fnSpecAt_of_wpFnTerm_noTpidrAtSp`. -/
theorem inStackCallee_fnSpecAt
    (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded inStackCalleeAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded inStackCalleeAtom pl)
    (s0 s1 : BitVec 64) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr inStackCalleeAtom.id)
      { sig := (CallSig.c 2 1 32 .sysv).withSp
        pre := fun args =>
          ptsTo (CallSpec.a64 args 2) .full (AsmCore.leBytes64 s0) ∗
          ptsTo (CallSpec.a64 args 2 + 8#64) .full (AsmCore.leBytes64 s1)
        post := fun args rets =>
          ⌜CallSpec.a64 rets 0 = CallSpec.a64 args 0 + CallSpec.a64 args 1 + s0 + s1⌝ ∗
          ptsTo (CallSpec.a64 args 2) .full (AsmCore.leBytes64 s0) ∗
          ptsTo (CallSpec.a64 args 2 + 8#64) .full (AsmCore.leBytes64 s1) } := by
  let ext : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) outStackCcTable
  let stackOf : SymId → Nat := fun _ => 0
  let callerSpOf := frameChunksCallerSp 32 inStackHints.chunks
  have hExtSound : ∀ sp0 ab,
      FrameChunksAbLayoutAt sp0 inStackHints.frameSize inStackHints.chunks ab →
      Arm64ExtSoundAtSp onExit ctx ext stackOf (callerSpOf ab) .sysv :=
    fun _ ab _ => arm64ExtSoundAtSp_empty _ _ _ (callerSpOf ab)
  have hLower :
      Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp onExit (pl.atomAddr inStackCalleeAtom.id) ctx
        (fun ab => machEnvCtxAtSp onExit ctx ext stackOf (callerSpOf ab) .sysv)
        cc2In1Out 32 .sysv
        (fun sp0 ab => FrameChunksAbLayoutAt sp0 inStackHints.frameSize inStackHints.chunks ab)
        inStackFn :=
    arm64AtomBridge_abiLowerSoundTermNoTpidrAtSp onExit inStackCalleeAtom pl ctx
      outStackCcTable cc2In1Out inStackHints inStackFn
      (fun ab => machEnvCtxAtSp onExit ctx ext stackOf (callerSpOf ab) .sysv)
      0 (fun _ => 0) rfl (fun _ hl => hl) hCode hVen inStackCallee_atom_ok
      (fun _ h => by cases h) (fun _ _ _ _ _ _ _ h => by cases h)
  let calleeSpec : BitVec 64 → V4CallSpec SepProp := fun sp0 =>
    { cc := 1
      pre := fun args =>
        match args with
        | [.int .w64 _, .int .w64 _] =>
            ptsTo sp0 .full (AsmCore.leBytes64 s0) ∗
            ptsTo (sp0 + 8#64) .full (AsmCore.leBytes64 s1)
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | [.int .w64 x0, .int .w64 x1], [.int .w64 r0] =>
            ⌜r0 = x0 + x1 + s0 + s1⌝ ∗
            ptsTo sp0 .full (AsmCore.leBytes64 s0) ∗
            ptsTo (sp0 + 8#64) .full (AsmCore.leBytes64 s1)
        | _, _ => ⌜False⌝ }
  have hAbi := abiCallOk_of_wpFnTerm_noTpidrAtSp (spec := calleeSpec) hExtSound hLower
    (fun sp0 args ab hLay => by
      dsimp only [calleeSpec]
      split
      · rename_i x0 x1
        have hAddr0 : ab 0 + 32#64 = sp0 := hLay.ab0_add_frameSize_eq_sp0
        have hAddr8 : ab 0 + 40#64 = sp0 + 8#64 := hLay.ab0_add_eq_sp0_add 8
        prog_enter
        prog_steps
        refine Entails.trans ?_ (bupd_intro _)
        change _ ⊢ Core.V5.midAllocaRes arm64V4Arch.logic inStackFn.allocas ab ∗
          (⌜x0 + x1 + s0 + s1 = x0 + x1 + s0 + s1⌝ ∗
           ptsTo sp0 .full (AsmCore.leBytes64 s0) ∗
           ptsTo (sp0 + 8#64) .full (AsmCore.leBytes64 s1))
        refine Entails.trans (by sep_perm)
          (sepConj_mono_right _ (pure_sepConj_intro_left rfl (Entails.rfl)))
      · exact pure_sepConj_elim_left False.elim)
  have hFn := FnSpecAt.ofAbiCallOk_withSp (nArgs := 2) (nRets := 1) (stackNeed := 32)
    (Nat.le_refl 32)
    (fun _ sp0 =>
      ptsTo sp0 .full (AsmCore.leBytes64 s0) ∗
      ptsTo (sp0 + 8#64) .full (AsmCore.leBytes64 s1))
    (fun xs sp0 rs =>
      ⌜rs.getD 0 0#64 = xs.getD 0 0#64 + xs.getD 1 0#64 + s0 + s1⌝ ∗
      ptsTo sp0 .full (AsmCore.leBytes64 s0) ∗
      ptsTo (sp0 + 8#64) .full (AsmCore.leBytes64 s1))
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hAbi
  refine Entails.trans hFn (fnSpecAt_mono (fun _ => Entails.rfl) fun args rets => ?_)
  dsimp only [CallSpec.a64, CallSpec.listGetD]
  have h0 : ((args.take 2).map AbiVal.as64).getD 0 0#64 =
      (CallSpec.listGetD args 0 (.gpr 0#64)).as64 := by cases args <;> rfl
  have h1 : ((args.take 2).map AbiVal.as64).getD 1 0#64 =
      (CallSpec.listGetD args 1 (.gpr 0#64)).as64 := by
    cases args with | nil => rfl | cons _ tl => cases tl <;> rfl
  have hr : (rets.map AbiVal.as64).getD 0 0#64 =
      (CallSpec.listGetD rets 0 (.gpr 0#64)).as64 := by cases rets <;> rfl
  simp only [h0, h1, hr]; exact Entails.rfl

/-! ## 6. Kernel Axiom Audit -/

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64OutgoingStackArgsTests.0.ProofLib.Arm64.Testing.V4.Arm64OutgoingStackArgsTests.inStackCallee_fnSpecAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms inStackCallee_fnSpecAt

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64OutgoingStackArgsTests.0.ProofLib.Arm64.Testing.V4.Arm64OutgoingStackArgsTests.outStackCaller_abiCallOk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms outStackCaller_abiCallOk

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64OutgoingStackArgsTests.0.ProofLib.Arm64.Testing.V4.Arm64OutgoingStackArgsTests.outStackSretCaller_abiCallOk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms outStackSretCaller_abiCallOk

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64OutgoingStackArgsTests.0.ProofLib.Arm64.Testing.V4.Arm64OutgoingStackArgsTests.outStackCaller_fromAbiCallOk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms outStackCaller_fromAbiCallOk

/-- info: '_private.ProofLib.Arm64.Testing.V4.Arm64OutgoingStackArgsTests.0.ProofLib.Arm64.Testing.V4.Arm64OutgoingStackArgsTests.outStackSretCaller_fromAbiCallOk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms outStackSretCaller_fromAbiCallOk

end ProofLib.Arm64.Testing.V4.Arm64OutgoingStackArgsTests
