/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.ABI.V2.Unwind
import ProofLib.Arm64.VDec.V2
import ProofLib.Arm64.V4.Arm64AtomBridgeUnwind
import ProofLib.Arm64.V4.Arm64AtomSynth
meta import ProofLib.Arm64.V4.Arm64AtomBridge
meta import ProofLib.Arm64.V4.Arm64AtomSynth

/-!
# Unwind-Aware `UnwindFnSpecAt` Regression Tests (`ProofLib.Testing.UnwindFnSpecTests`)

End-to-end kernel-checked regression suite covering dual-exit unwind contracts across `ABI/V2`,
`VDec/V2`, and `Arm64/V4`:
1. `ABI/V2/Unwind` core laws: persistence, `unwindFnSpecAt_iff_unwindAbiCallOk`,
   `UnwindAbiCallOk.of_exact_stack`, `UnwindFnSpecAt.of_fnSpecAt`,
   `UnwindFnSpecAt.of_unwind_only`, `UnwindFnSpecAt.frame`, `UnwindFnSpecAt.mono_unwind_bupd`,
   `veneerLoaded_unwindFnSpecAt`, and `atomVeneersLoaded_unwindCallTargetAddend`.
2. VDec V2 `arm64UnwindV2Arch`, `wpBlockUnwind_sound`, and `liftFn_sound_unwind_decompiled` on
   real AArch64 `CodeAtom`s without allocas (direct `BL` wrapper + conditional `CBZ` with
   indirect `BLR` to an unwind-only error handler).
3. VDec V2 `liftFn_sound_unwind_decompiled` with a real 16-byte local stack alloca (`fn.allocas = [16]`),
   framing the live initialized slot across a potentially unwinding callee and reclaiming it into
   `StackBelow rb.sp cap` on both normal return and unwind.
4. ProofLib V4 `lowerSoundUnwindWith` (total-correctness direct-call atom) and
   `lowerSoundPartialUnwindWith` (partial-correctness retry loop atom) consuming unchanged
   `checkArm64Atom` and `checkArm64AtomPartialProgress` certificates.
5. End-to-end V2 ↔ V4 composition across a `setjmp`/`longjmp` unwind boundary, preserving the
   outer caller's stack frame `R_caller`, reclaimed `StackBelow rb_caller.sp cap`, and heap
   resource `H_heap` on both normal return and non-local unwind.

- **Layer / Role**: Untrusted regression test suite (`ProofLib:Testing`, `Role::Test`, `0 TCB`).
-/

set_option autoImplicit false

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink

namespace ProofLib.Testing.UnwindFnSpecTests

/-! ## 1. `ABI/V2/Unwind` Core Laws -/

section CoreLaws

/-- `UnwindFnSpecAt` and `UnwindSymFnSpec` are persistent separation-logic propositions. -/
private example (env : UnwindEnv) (entry : BitVec 64) (spec : CallSpec) :
    SepPersistent (UnwindFnSpecAt env entry spec) :=
  inferInstance

private example (env : UnwindEnv) (pl : LinkPlacement) (name : String) (spec : CallSpec) :
    SepPersistent (UnwindSymFnSpec env pl name spec) :=
  inferInstance

/-- Bijection between persistent `UnwindFnSpecAt` and relational `UnwindAbiCallOk`. -/
private theorem test_bijection {env : UnwindEnv} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {spec : CallSpec} :
    (ctx ⊢ UnwindFnSpecAt env entry spec) ↔
      UnwindAbiCallOk env.onExit env.onUnwind entry ctx spec.toAbiSpec spec.sig.flavor :=
  unwindFnSpecAt_iff_unwindAbiCallOk

/-- `UnwindAbiCallOk.of_exact_stack` lifts an exact-stack proof at `spec.stackNeed` to arbitrary
    `cap ≥ spec.stackNeed` (re-gluing the unused lower stack slice on BOTH return and unwind). -/
private theorem test_of_exact_stack {env : UnwindEnv} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {spec : CallSpec}
    (hexact : ∀ rb : MachineRegs, rb.sp.toNat % 16 = 0 →
      Reaches env.onExit entry
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp spec.sig.stackNeed ∗ spec.pre (spec.sig.readArgs rb))
        (fun pc' =>
          (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor spec.sig.flavor rb rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp spec.sig.stackNeed ∗
            spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb'))
          ∨ₛ
          (StackBelow rb.sp spec.sig.stackNeed ∗ env.onUnwind pc'))) :
    ctx ⊢ UnwindFnSpecAt env entry spec :=
  unwindFnSpecAt_of_unwindAbiCallOk (UnwindAbiCallOk.of_exact_stack hexact)

/-- Coercing a standard normal-returning `FnSpecAt` into `UnwindFnSpecAt` for any `onUnwind`. -/
private theorem test_of_fnSpecAt {env : UnwindEnv} {entry : BitVec 64} {spec : CallSpec} :
    FnSpecAt env.onExit entry spec ⊢ UnwindFnSpecAt env entry spec :=
  UnwindFnSpecAt.of_fnSpecAt

/-- Constructing a `longjmp`-style unwind-only `UnwindFnSpecAt` whose normal-return postcondition
    is `⌜False⌝` and which always exits to `StackBelow rb.sp cap ∗ env.onUnwind pc'`. -/
@[reducible] private def longjmpSpec (stackNeed : Nat) (preRes : BitVec 64 → SepProp) : CallSpec :=
  .fn1 (stackNeed := stackNeed)
    (pre := fun x => preRes x)
    (post := fun _ _ => ⌜False⌝)

private theorem test_of_unwind_only {onExit : ProcessOutcome → Prop}
    {jbPc : BitVec 64} {rbSj : MachineRegs} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    (hJump : ∀ (rb : MachineRegs) (cap : Nat),
      rb.sp.toNat % 16 = 0 → 16 ≤ cap →
      Reaches onExit entry
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ emp)
        (fun pc' => StackBelow rb.sp cap ∗ (⌜pc' = jbPc⌝ ∗ regsOwn rbSj))) :
    ctx ⊢ UnwindFnSpecAt ⟨onExit, fun pc' => ⌜pc' = jbPc⌝ ∗ regsOwn rbSj⟩
      entry (longjmpSpec 16 (fun _ => emp)) :=
  UnwindFnSpecAt.of_unwind_only hJump

/-- Framing a caller's stack slot `ptsTo slot .full bs` and heap state `H_heap` onto an unwinding
    callee via `UnwindFnSpecAt.frame`, then converting the initialized stack slot to uninitialized
    bytes (`ptsToUninit slot bs.length`) on the unwind arm via `UnwindFnSpecAt.mono_unwind_bupd`. -/
private theorem test_frame_and_mono_unwind_bupd {env : UnwindEnv} {entry : BitVec 64}
    (spec : CallSpec) (slot : BitVec 64) (bs : List (BitVec 8)) (H_heap : SepProp) :
    UnwindFnSpecAt env entry spec ⊢
      UnwindFnSpecAt
        { env with onUnwind := fun pc' => env.onUnwind pc' ∗ (ptsToUninit slot bs.length ∗ H_heap) }
        entry (spec.frame (ptsTo slot .full bs ∗ H_heap)) := by
  refine Entails.trans (UnwindFnSpecAt.frame spec (ptsTo slot .full bs ∗ H_heap)) ?_
  refine UnwindFnSpecAt.mono_unwind_bupd fun pc' => ?_
  have hSlot : (ptsTo slot .full bs ∗ H_heap) ⊢ |==> (ptsToUninit slot bs.length ∗ H_heap) :=
    Entails.trans (sepConj_mono_left H_heap (ptsTo_uninit_of_full slot bs)) (bupd_frame_r _ _)
  exact Entails.trans (sepConj_mono_right (env.onUnwind pc') hSlot) (bupd_frame_l _ _)

/-- Veneer transport for `UnwindFnSpecAt` (both raw `VeneerLoaded` and `AtomVeneersLoaded`). -/
private theorem test_veneer_transport {env : UnwindEnv} {v tgt : BitVec 64} {spec : CallSpec} :
    (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v tgt ∗ UnwindFnSpecAt env tgt spec) ⊢
      UnwindFnSpecAt env v spec :=
  veneerLoaded_unwindFnSpecAt

private def veneerTestAtom : CodeAtom := {
  id := ⟨"unwind_veneer_test", 0⟩
  debugName := "unwind_veneer_caller"
  align := 4
  bytes := leBytes32 0x94000000#32
  relocs := [{ offset := 0, kind := .call26, target := .sym "widget_callee" false, addend := 0 }]
}

private theorem test_atomVeneers_unwindCallTargetAddend {env : UnwindEnv} {pl : LinkPlacement}
    {spec : CallSpec} :
    (AtomVeneersLoaded veneerTestAtom pl ∗ UnwindFnSpecAt env (pl.symAddr "widget_callee") spec) ⊢
      UnwindFnSpecAt env
        (pl.callTargetAddend veneerTestAtom.id 0 (.sym "widget_callee" false) 0) spec := by
  have hmem :
      ({ offset := 0, kind := .call26, target := .sym "widget_callee" false, addend := 0 } : RelocSite) ∈
        veneerTestAtom.relocs := by
    simp [veneerTestAtom]
  have hres : pl.resolveTarget (.sym "widget_callee" false) 0 = pl.symAddr "widget_callee" := by
    simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  rw [← hres]
  exact atomVeneersLoaded_unwindCallTargetAddend hmem (Or.inl rfl)

end CoreLaws

/-! ## 2. VDec V2 `arm64UnwindV2Arch` + `wpBlockUnwind_sound` + `liftFn_sound_unwind` (No Allocas) -/

section VDecV2NoAlloca

open VDec.IR VDec.Lift VDec.V2

private def allCalleeSymLocs : List (Loc × SymVal) :=
  CalleeReg.all.map (fun c => (.gpr c.toIdx, .savedCallee c))

/-- Real AArch64 `CodeAtom`:
    `stp x29, x30, [sp, #-16]!; bl widget_callee; add x0, x0, #1; ldp x29, x30, [sp], #16; ret`. -/
private def v2DirectCallerAtom : CodeAtom := {
  id := ⟨"unwind_v2", 0⟩
  debugName := "v2_direct_caller"
  align := 4
  bytes :=
    leBytes32 0xa9bf7bfd#32 ++ -- 0x00: stp x29, x30, [sp, #-16]!
    leBytes32 0x94000000#32 ++ -- 0x04: bl widget_callee (.call26)
    leBytes32 0x91000400#32 ++ -- 0x08: add x0, x0, #1
    leBytes32 0xa8c17bfd#32 ++ -- 0x0c: ldp x29, x30, [sp], #16
    leBytes32 0xd65f03c0#32    -- 0x10: ret
  relocs := [{ offset := 4, kind := .call26, target := .sym "widget_callee" false, addend := 0 }]
}

private def v2DirectCallerCfg : FnMachCFG := {
  entry := 0
  symSigs := [(.sym "widget_callee" false, 1, 1)]
  blocks := [{
    startOff := 0
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (BitVec.ofInt 64 (-16))) },
      { inst := .bl 0#64, reloc := .call26 0 (.sym "widget_callee" false) 1 1 },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 1#12 false },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 16#64) }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def v2DirectCallerHints : FnHints := {
  layout := { frameSize := 16, maxCalleeStack := 48, regions := [.slot 0 0 8, .slot 1 8 8] }
  blockIns := [{ spOff := 0, symLocs := allCalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64)] }]
  retRegs := [(.gpr 0#5, .i64)]
}

private def v2DirectCallerIR : IRFn := {
  name := ""
  entry := 0
  params := [.i64]
  retTys := [.i64]
  allocas := []
  blocks := [{
    params := [.i64]
    ops := [
      .call 0 [0] 1,
      .pure (.const64 1#64) [],
      .pure .add64 [1, 0]
    ]
    term := .ret [0]
  }]
}

private theorem v2DirectCaller_decompiled :
    checkFnDecompiled v2DirectCallerAtom v2DirectCallerCfg v2DirectCallerHints v2DirectCallerIR .sysv =
      true := by
  decide +kernel

/-- Specification for `widget_callee`: adds `delta` on normal return (or unwinds via `env`). -/
private def addDeltaSpec (stackNeed : Nat) (delta : BitVec 64) : CallSpec :=
  .fn1 (stackNeed := stackNeed)
    (pre := fun _ => emp)
    (post := fun x r => ⌜r = x + delta⌝)

@[reducible] private def v2DirectCallerSpec (delta : BitVec 64) : CallSpec :=
  .fn1 (stackNeed := 64)
    (pre := fun _ => emp)
    (post := fun x r => ⌜r = x + (delta + 1#64)⌝)

/-- Direct `FnV2OkUnwind` proof for `v2DirectCallerIR` using V2 tactics
    (`v2_start`, `wp_steps`, `wp_call`, `wp_ret`). -/
private theorem v2DirectCaller_fnV2Ok {env : UnwindEnv} {pl : LinkPlacement}
    (delta : BitVec 64) :
    FnV2OkUnwind env
      (CallCfg.ofFn pl v2DirectCallerCfg v2DirectCallerHints 48 .sysv)
      (CodeAtomLoaded v2DirectCallerAtom pl ∗ AtomVeneersLoaded v2DirectCallerAtom pl ∗
        UnwindFnSpecAt env (pl.symAddr "widget_callee") (addDeltaSpec 48 delta))
      v2DirectCallerIR (v2DirectCallerSpec delta) := by
  v2_start as [#hcode [#hven #hcallee]]
  wp_steps
  wp_call (addDeltaSpec 48 delta)
  ipm frame!
  dsimp only [addDeltaSpec, CallSpec.fn1]
  ipm frame!
  ipm intro r0, pure hret
  subst hret
  wp_steps
  wp_ret
  bv_omega

/-- Direct regression check of `wpBlockUnwind_sound` translating `wpBlockUnwind` into
    `VDec.IR.IRReaches` over `v2UnwindCalleeEnv`. -/
private theorem v2DirectCaller_wpBlockUnwind_sound {env : UnwindEnv} {pl : LinkPlacement}
    (ab : AllocaId → BitVec 64) (x delta : BitVec 64) :
    let cfg := CallCfg.ofFn pl v2DirectCallerCfg v2DirectCallerHints 48 .sysv
    let ctx := CodeAtomLoaded v2DirectCallerAtom pl ∗ AtomVeneersLoaded v2DirectCallerAtom pl ∗
      UnwindFnSpecAt env (pl.symAddr "widget_callee") (addDeltaSpec 48 delta)
    VDec.IR.IRReaches v2DirectCallerIR (v2UnwindCalleeEnv env cfg) ab
      (fun rv =>
        if v2DirectCallerIR.allocas.isEmpty then
          if cfg.validRets rv then
            ((v2DirectCallerSpec delta).post (abiValsOfVals [.i64 x]) (abiValsOfVals rv) ∗
              allocasUninit ab v2DirectCallerIR.allocas 0)
          else ∃ₛ R : SepProp, R
        else
          ((v2DirectCallerSpec delta).post (abiValsOfVals [.i64 x]) (abiValsOfVals rv) ∗
            allocasUninit ab v2DirectCallerIR.allocas 0))
      0 [.i64 x]
      (ctx ∗ ((v2DirectCallerSpec delta).pre (abiValsOfVals [.i64 x]) ∗
        allocasUninit ab v2DirectCallerIR.allocas 0))
      (fun rv =>
        if cfg.validRets rv then
          (v2DirectCallerSpec delta).post (abiValsOfVals [.i64 x]) (abiValsOfVals rv)
        else ∃ₛ R : SepProp, R) := by
  refine wpBlockUnwind_sound ?_
  exact v2DirectCaller_fnV2Ok delta ab [.i64 x] (by simp [AllocaBaseBoundsOk, v2DirectCallerIR])
    ⟨trivial, trivial⟩

/-- Lifting `v2DirectCallerAtom` via `liftFn_sound_unwind_decompiled` to persistent
    `UnwindFnSpecAt`. -/
private theorem v2DirectCaller_unwind_ok {env : UnwindEnv} {pl : LinkPlacement}
    (delta : BitVec 64) :
    (CodeAtomLoaded v2DirectCallerAtom pl ∗ AtomVeneersLoaded v2DirectCallerAtom pl ∗
      UnwindFnSpecAt env (pl.symAddr "widget_callee") (addDeltaSpec 48 delta)) ⊢
      UnwindFnSpecAt env (pl.atomAddr v2DirectCallerAtom.id) (v2DirectCallerSpec delta) := by
  refine liftFn_sound_unwind_decompiled v2DirectCallerAtom v2DirectCallerCfg v2DirectCallerHints
    v2DirectCallerIR (v2DirectCallerSpec delta)
    (sepConj_elim_left _ _)
    (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
    v2DirectCaller_decompiled
    (v2DirectCaller_fnV2Ok delta)

/-- Real AArch64 `CodeAtom` with a conditional branch (`cbz x0, err`) where the error branch calls
    an unwinding `longjmp`-style error handler indirectly via `blr x1`, and the non-zero branch
    returns `x0 + 1` normally:
    ```
    0x00: stp x29, x30, [sp, #-16]!
    0x04: cbz x0, #0x14
    0x08: add x0, x0, #1
    0x0c: ldp x29, x30, [sp], #16
    0x10: ret
    0x14: blr x1
    0x18: ldp x29, x30, [sp], #16
    0x1c: ret
    ``` -/
private def v2BranchBlrAtom : CodeAtom := {
  id := ⟨"unwind_v2", 1⟩
  debugName := "v2_branch_blr_err"
  align := 4
  bytes :=
    leBytes32 0xa9bf7bfd#32 ++ -- 0x00: stp x29, x30, [sp, #-16]!
    leBytes32 0xb4000080#32 ++ -- 0x04: cbz x0, #+16 (to 0x14)
    leBytes32 0x91000400#32 ++ -- 0x08: add x0, x0, #1
    leBytes32 0xa8c17bfd#32 ++ -- 0x0c: ldp x29, x30, [sp], #16
    leBytes32 0xd65f03c0#32 ++ -- 0x10: ret
    leBytes32 0xd63f0020#32 ++ -- 0x14: blr x1
    leBytes32 0xa8c17bfd#32 ++ -- 0x18: ldp x29, x30, [sp], #16
    leBytes32 0xd65f03c0#32    -- 0x1c: ret
  relocs := []
}

private def v2BranchBlrCfg : FnMachCFG := {
  entry := 0
  blocks := [
    { startOff := 0
      insts := [
        { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (BitVec.ofInt 64 (-16))) }
      ]
      term := some { inst := .cbz .W64 false (.gpr 0#5) 16#64 } },
    { startOff := 8
      insts := [
        { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 1#12 false },
        { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 16#64) }
      ]
      term := some { inst := .ret (.gpr 30#5) } },
    { startOff := 20
      insts := [
        { inst := .blr (.gpr 1#5), reloc := .blr 1 1 },
        { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 16#64) }
      ]
      term := some { inst := .ret (.gpr 30#5) } }
  ]
}

private def savedFrameSymLocs16 : List (Loc × SymVal) :=
  (.gpr 29#5, .savedCallee .x29) :: (.gpr 30#5, .savedCallee .x30) ::
  (.slot 0, .savedCallee .x29) :: (.slot 1, .savedCallee .x30) ::
  (CalleeReg.all.filter (fun c => c != .x29 && c != .x30)).map (fun c => (.gpr c.toIdx, .savedCallee c))

private def v2BranchBlrHints : FnHints := {
  layout := { frameSize := 16, maxCalleeStack := 32, regions := [.slot 0 0 8, .slot 1 8 8] }
  blockIns := [
    { spOff := 0, symLocs := allCalleeSymLocs,
      ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)] },
    { spOff := -16, symLocs := savedFrameSymLocs16,
      ssaLocs := [(.gpr 0#5, .i64)] },
    { spOff := -16, symLocs := savedFrameSymLocs16,
      ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64)] }
  ]
  retRegs := [(.gpr 0#5, .i64)]
}

private def v2BranchBlrIR : IRFn := {
  name := ""
  entry := 0
  params := [.i64, .i64]
  retTys := [.i64]
  allocas := []
  blocks := [
    -- b0(x0, x1): env = [x1, x0]; cbz x0 -> b2(x0, x1) else b1(x0)
    { params := [.i64, .i64]
      ops := []
      term := .condBr (.eqZero64 1) 2 [1, 0] 1 [1] },
    -- b1(x0): return x0 + 1
    { params := [.i64]
      ops := [
        .pure (.const64 1#64) [],
        .pure .add64 [1, 0]
      ]
      term := .ret [0] },
    -- b2(x0, x1): blr x1(x0); return x0 (unreachable on normal return if errHandler unwinds)
    { params := [.i64, .i64]
      ops := [.callIndirect 0 [1] 1]
      term := .ret [0] }
  ]
}

private theorem v2BranchBlr_decompiled :
    checkFnDecompiled v2BranchBlrAtom v2BranchBlrCfg v2BranchBlrHints v2BranchBlrIR .sysv = true := by
  decide +kernel

@[reducible] private def errHandlerSpec : CallSpec :=
  longjmpSpec 32 (fun _ => emp)

@[reducible] private def v2BranchBlrSpec (env : UnwindEnv) : CallSpec :=
  .fn2 (stackNeed := 48)
    (pre := fun _x fp => UnwindFnSpecAt env fp errHandlerSpec)
    (post := fun x _fp r => ⌜x ≠ 0#64 ∧ r = x + 1#64⌝)

/-- Lifting `v2BranchBlrAtom` via `liftFn_sound_unwind_decompiled_noRelocs`:
    if `x0 = 0`, invokes the unwinding `errHandler` via `BLR x1` (closing the dead normal-return
    continuation from `⌜False⌝`); if `x0 ≠ 0`, returns `x0 + 1` normally. -/
private theorem v2BranchBlr_unwind_ok {env : UnwindEnv} {pl : LinkPlacement} :
    CodeAtomLoaded v2BranchBlrAtom pl ⊢
      UnwindFnSpecAt env (pl.atomAddr v2BranchBlrAtom.id) (v2BranchBlrSpec env) := by
  refine liftFn_sound_unwind_decompiled_noRelocs v2BranchBlrAtom v2BranchBlrCfg v2BranchBlrHints
    v2BranchBlrIR (v2BranchBlrSpec env) Entails.rfl v2BranchBlr_decompiled ?_
  v2_start as [#hcode #herr]
  wp_steps
  wp_branch
  · intro _hZero
    wp_steps
    wp_call errHandlerSpec
    dsimp only [errHandlerSpec, longjmpSpec, CallSpec.fn1]
    ipm frame!
    ipm intro r0, pure hFalse
    exact False.elim hFalse
  · intro hNeZero
    have hxNe : a0 ≠ 0#64 := by
      intro hEq
      subst hEq
      simp at hNeZero
    wp_steps
    wp_ret

end VDecV2NoAlloca

/-! ## 3. VDec V2 `liftFn_sound_unwind` WITH Local Stack Alloca (`fn.allocas = [16]`) -/

section VDecV2WithAlloca

open VDec.IR VDec.Lift VDec.V2

/-- Real AArch64 `CodeAtom` allocating a 16-byte local stack slot, storing `x0` into `[sp, #16]`,
    calling a potentially unwinding `widget_callee`, reloading `[sp, #16]` into `x1`, adding
    `x0 + x1`, and tearing down its 32-byte frame:
    ```
    0x00: stp x29, x30, [sp, #-32]!
    0x04: str x0, [sp, #16]
    0x08: bl  widget_callee
    0x0c: ldr x1, [sp, #16]
    0x10: add x0, x0, x1
    0x14: ldp x29, x30, [sp], #32
    0x18: ret
    ``` -/
private def v2AllocaCallerAtom : CodeAtom := {
  id := ⟨"unwind_v2", 2⟩
  debugName := "v2_alloca_caller"
  align := 4
  bytes :=
    leBytes32 0xa9be7bfd#32 ++ -- 0x00: stp x29, x30, [sp, #-32]!
    leBytes32 0xf9000be0#32 ++ -- 0x04: str x0, [sp, #16]
    leBytes32 0x94000000#32 ++ -- 0x08: bl widget_callee (.call26)
    leBytes32 0xf9400be1#32 ++ -- 0x0c: ldr x1, [sp, #16]
    leBytes32 0x8b010000#32 ++ -- 0x10: add x0, x0, x1
    leBytes32 0xa8c27bfd#32 ++ -- 0x14: ldp x29, x30, [sp], #32
    leBytes32 0xd65f03c0#32    -- 0x18: ret
  relocs := [{ offset := 8, kind := .call26, target := .sym "widget_callee" false, addend := 0 }]
}

private def v2AllocaCallerCfg : FnMachCFG := {
  entry := 0
  symSigs := [(.sym "widget_callee" false, 1, 1)]
  blocks := [{
    startOff := 0
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (BitVec.ofInt 64 (-32))) },
      { inst := .str .X64 (.gpr 0#5) (.Offset .sp 16#64) },
      { inst := .bl 0#64, reloc := .call26 0 (.sym "widget_callee" false) 1 1 },
      { inst := .ldr .W64 .X64 false (.gpr 1#5) (.Offset .sp 16#64) },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 32#64) }
    ]
    term := some { inst := .ret (.gpr 30#5) }
  }]
}

private def v2AllocaCallerHints : FnHints := {
  layout := {
    frameSize := 32
    maxCalleeStack := 32
    regions := [.slot 0 0 8, .slot 1 8 8, .alloca 0 16 16]
  }
  blockIns := [{ spOff := 0, symLocs := allCalleeSymLocs, ssaLocs := [(.gpr 0#5, .i64)] }]
  retRegs := [(.gpr 0#5, .i64)]
}

private def v2AllocaCallerIR : IRFn := {
  name := ""
  entry := 0
  params := [.i64]
  retTys := [.i64]
  allocas := [16]
  blocks := [{
    params := [.i64]
    ops := [
      .pure (.allocaAddr 0 0) [],
      .store .X64 0 1,
      .call 0 [1] 1,
      .pure (.allocaAddr 0 0) [],
      .load .X64 false true 0,
      .pure .add64 [2, 0]
    ]
    term := .ret [0]
  }]
}

private theorem v2AllocaCaller_decompiled :
    checkFnDecompiled v2AllocaCallerAtom v2AllocaCallerCfg v2AllocaCallerHints
      v2AllocaCallerIR .sysv = true := by
  decide +kernel

/-- Helper reclaiming `[base, base+8)` (initialized) + `[base+8, base+16)` (uninitialized) back
    into `allocasUninit ab [16] 0` on the unwind arm. -/
private theorem reclaim_alloca16_bupd (ab : AllocaId → BitVec 64) (x : BitVec 64) :
    (ptsTo (ab 0) .full (AsmCore.leBytes64 x) ∗ ptsToUninit (ab 0 + 8#64) 8) ⊢
      |==> allocasUninit ab [16] 0 := by
  have hlen : (AsmCore.leBytes64 x).length = 8 := by simp [AsmCore.leBytes64]
  have hfull : ptsTo (ab 0) .full (AsmCore.leBytes64 x) ⊢ |==> ptsToUninit (ab 0) 8 := by
    rw [← hlen]
    exact ptsTo_uninit_of_full (ab 0) (AsmCore.leBytes64 x)
  have h1 :
      (ptsTo (ab 0) .full (AsmCore.leBytes64 x) ∗ ptsToUninit (ab 0 + 8#64) 8) ⊢
        |==> (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8) :=
    Entails.trans (sepConj_mono_left _ hfull) (bupd_frame_r _ _)
  refine Entails.trans h1 (bupd_mono ?_)
  have hmerge :
      (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8) ⊢ ptsToUninit (ab 0) 16 := by
    have h := ptsToUninitG_coalesce_entails (L := instIpmLogicAtomSep) (addr1 := ab 0)
      (addr2 := ab 0 + 8#64) (m := 8) (n := 8) rfl
    exact h
  simpa [allocasUninit, sepConj_emp] using hmerge

/-- Frame a caller's initialized 16-byte alloca onto an unwinding `calleeSpec`, adapting its
    `UnwindEnv` from `env` to `{ env with onUnwind := fun pc' => ptsToUninit (ab 0) 16 ∗ env.onUnwind pc' }`
    via `UnwindFnSpecAt.frame` + `UnwindFnSpecAt.mono_unwind_bupd`. -/
private theorem adapt_callee_for_alloca16 {env : UnwindEnv} {entry : BitVec 64}
    (ab : AllocaId → BitVec 64) (x : BitVec 64) (calleeSpec : CallSpec) :
    UnwindFnSpecAt env entry calleeSpec ⊢
      UnwindFnSpecAt { env with onUnwind := fun pc' => ptsToUninit (ab 0) 16 ∗ env.onUnwind pc' } entry
        (calleeSpec.frame (ptsTo (ab 0) .full (AsmCore.leBytes64 x) ∗ ptsToUninit (ab 0 + 8#64) 8)) := by
  refine Entails.trans
    (UnwindFnSpecAt.frame calleeSpec
      (ptsTo (ab 0) .full (AsmCore.leBytes64 x) ∗ ptsToUninit (ab 0 + 8#64) 8)) ?_
  refine UnwindFnSpecAt.mono_unwind_bupd fun pc' => ?_
  have hrec : (ptsTo (ab 0) .full (AsmCore.leBytes64 x) ∗ ptsToUninit (ab 0 + 8#64) 8) ⊢
      |==> ptsToUninit (ab 0) 16 := by
    simpa [allocasUninit, sepConj_emp] using reclaim_alloca16_bupd ab x
  have h := Entails.trans (sepConj_mono_right (env.onUnwind pc') hrec) (bupd_frame_l _ _)
  exact Entails.trans h (bupd_mono (Entails.of_eq (sepConj_comm _ _)))

@[reducible] private def v2AllocaCallerSpec (delta : BitVec 64) : CallSpec :=
  .fn1 (stackNeed := 64)
    (pre := fun _ => emp)
    (post := fun x r => ⌜r = (x + delta) + x⌝)

/-- End-to-end VDec V2 unwind proof with a live 16-byte local stack alloca:
    `liftFn_sound_unwind_decompiled` reclaims the full 32-byte frame into `StackBelow rb.sp cap`
    on both normal return and unwind. -/
private theorem v2AllocaCaller_unwind_ok {env : UnwindEnv} {pl : LinkPlacement}
    (delta : BitVec 64) :
    (CodeAtomLoaded v2AllocaCallerAtom pl ∗ AtomVeneersLoaded v2AllocaCallerAtom pl ∗
      UnwindFnSpecAt env (pl.symAddr "widget_callee") (addDeltaSpec 32 delta)) ⊢
      UnwindFnSpecAt env (pl.atomAddr v2AllocaCallerAtom.id) (v2AllocaCallerSpec delta) := by
  refine liftFn_sound_unwind_decompiled v2AllocaCallerAtom v2AllocaCallerCfg v2AllocaCallerHints
    v2AllocaCallerIR (v2AllocaCallerSpec delta)
    (sepConj_elim_left _ _)
    (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
    v2AllocaCaller_decompiled ?_
  v2_start as [[#hcode [#hven #hcallee]] halloca]
  wp_steps
  -- Adapt `hcallee` by framing our live 16-byte alloca and converting it back to `allocasUninit`
  -- on the unwind arm.
  let slotFrame : SepProp :=
    ptsTo (allocaBase 0) .full (AsmCore.leBytes64 a0) ∗ ptsToUninit (allocaBase 0 + 8#64) 8
  have hAdapt := adapt_callee_for_alloca16 (env := env) (entry := pl.symAddr "widget_callee")
    allocaBase a0 (addDeltaSpec 32 delta)
  ipm have pers hcalleeFramed consuming hcallee by hAdapt
  wp_call ((addDeltaSpec 32 delta).frame slotFrame)
  ipm frame!
  dsimp only [CallSpec.frame, addDeltaSpec, CallSpec.fn1, slotFrame]
  ipm frame!
  ipm intro r0, [pure hret, [hslot, htail]]
  subst hret
  wp_steps
  ipm update hu0 by ptsTo_uninit_of_full (allocaBase 0) (AsmCore.leBytes64 a0)
  wp_ret
  simp only [AsmCore.leBytes64, List.length_cons, List.length_nil, Nat.reduceAdd]
  ipm have hall := combine [hu0, htail]
  ipm frame

end VDecV2WithAlloca

/-! ## 4. ProofLib V4 `lowerSoundUnwindWith` & `lowerSoundPartialUnwindWith` -/

section V4Unwind

open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.Arm64.V4

private def wordsToBytesLE (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap AsmCore.leBytes32

private def cc1In1Out : CallConv Arm64Loc := aapcs64CallConv 1 1 0 0 false
private def cc0In1Out : CallConv Arm64Loc := aapcs64CallConv 0 1 0 0 false

private def testCcTable : CallConvTable Arm64Loc :=
  arm64CallConvTableOf [(0, cc1In1Out), (1, cc0In1Out)]

private def savedInReg (cc : CallConv Arm64Loc) : PreservedMap Arm64Loc :=
  @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp cc

private def setSaved (m : PreservedMap Arm64Loc) (loc : Arm64Loc) (st : SavedLocState) :
    PreservedMap Arm64Loc :=
  m.map fun (l, s) => if l == loc then (l, st) else (l, s)

private theorem v4_sepConj (P Q : SepProp) : arm64V4Arch.logic.sepConj P Q = (P ∗ Q) := rfl
private theorem v4_emp : arm64V4Arch.logic.emp = emp := rfl
private theorem v4_pure (φ : Prop) : arm64V4Arch.logic.pure φ = ⌜φ⌝ := rfl
private theorem v4_sepImp (P Q : SepProp) : arm64V4Arch.logic.sepImp P Q = (P -∗ Q) := rfl
private theorem v4_sepExists {α : Type} (Φ : α → SepProp) :
    arm64V4Arch.logic.sepExistsT Φ = sepExists Φ := rfl
private theorem v4_sepForall {α : Type} (Φ : α → SepProp) :
    arm64V4Arch.logic.sepForallT Φ = sepForall Φ := rfl
private theorem v4_emitLeak (ev : LeakEvent) :
    arm64V4Arch.emitLeak .erased ev = emp := rfl
private theorem v4_hasCall (env : Arm64EnvCtx) (sym : ProofLib.V4.SymId) (cc : CallConvId)
    (s : V4CallSpec SepProp) :
    arm64V4Arch.hasCall env sym cc s = env.calls sym cc s := rfl

/-! ### 4a. Total-Correctness V4 Atom (`lowerSoundUnwindWith`) -/

/-- Real AArch64 `CodeAtom` for V4 total-correctness unwind lowering:
    `stp x29, x30, [sp, #-16]!; bl widget_leaf; add x0, x0, #1; ldp x29, x30, [sp], #16; ret`. -/
private def v4WorkerAtom : CodeAtom :=
  { id := ⟨"unwind_v4", 0⟩
    debugName := "v4_worker"
    align := 4
    bytes := wordsToBytesLE
      [ 0xa9bf7bfd#32, -- 0x00: stp x29, x30, [sp, #-16]!
        0x94000000#32, -- 0x04: bl widget_leaf (.call26)
        0x91000400#32, -- 0x08: add x0, x0, #1
        0xa8c17bfd#32, -- 0x0c: ldp x29, x30, [sp], #16
        0xd65f03c0#32  -- 0x10: ret
      ]
    relocs :=
      [ { offset := 4
          kind := .call26
          target := .sym "widget_leaf" false
          addend := 0 } ] }

private def v4WorkerSynthCfg : Arm64AtomSynthConfig :=
  { fnCc := 0
    frameSize := 16
    maxCalleeStack := 32
    chunks := [.saved, .saved]
    callees :=
      [ { sym := 0
          target := .sym "widget_leaf" false
          addend := 0
          ccId := 0
          stackNeed := 32
          flavor := .sysv } ] }

private def v4WorkerHints : Arm64AtomHints :=
  { frameSize := 16
    maxCalleeStack := 32
    chunks := [.saved, .saved]
    spills := []
    callees :=
      [ { sym := 0
          target := .sym "widget_leaf" false
          addend := 0
          ccId := 0
          stackNeed := 32
          flavor := .sysv } ]
    blocks :=
      [ { off := 0
          insnsLen := 5
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq cc1In1Out.argLocs
          spOff := 0
          saved := savedInReg cc1In1Out
          retState := .inReg
          freeSlots := [-16, -8]
          dead := false } ]
    dataRefs := [] }

private def v4WorkerFn : V4Fn :=
  { cc := 0
    entry := 0
    allocas := []
    blocks :=
      [ { params := [.int .w64]
          ops :=
            [ .call 0 0 [0],
              .pure (.const .w64 1#64) [],
              .pure (.bin .add .w64) [1, 0] ]
          term := .ret [0] } ] }

#guard match synthArm64Atom v4WorkerAtom testCcTable v4WorkerSynthCfg with
  | .ok (h, fn) => h == v4WorkerHints && fn == v4WorkerFn
  | .error _ => false

/-- Unmodified Cert 1 checks for `v4WorkerAtom`. -/
private theorem v4Worker_check_ok :
    checkArm64Atom v4WorkerAtom testCcTable v4WorkerHints v4WorkerFn = true := by
  decide +kernel

private theorem v4Worker_checkNoTpidr_ok :
    checkAtomNoTpidr v4WorkerAtom v4WorkerHints = true := by
  decide +kernel

private def v4AddDeltaSpec (delta : BitVec 64) : V4CallSpec SepProp :=
  { cc := 0
    pre := fun args => ∃ₛ x : BitVec 64, ⌜args = [.int .w64 x]⌝
    post := fun args rets => ∃ₛ x : BitVec 64, ⌜args = [.int .w64 x] ∧ rets = [.int .w64 (x + delta)]⌝ }

private theorem cc1In1Out_toCallSig (n : Nat) :
    callConvToCallSig? cc1In1Out n .sysv = some (CallSig.c 1 1 n) :=
  rfl

/-- Equivalence between `V4CallSpec.toCallSpec (CallSig.c 1 1 n) (v4AddDeltaSpec d)` and the
    V2 `addDeltaSpec n d` contract (used for V2 ↔ V4 composition). -/
private theorem v4AddDeltaSpec_to_v2 {env : UnwindEnv} {entry : BitVec 64}
    (n : Nat) (delta : BitVec 64) :
    UnwindFnSpecAt env entry (V4CallSpec.toCallSpec (CallSig.c 1 1 n) (v4AddDeltaSpec delta)) ⊢
      UnwindFnSpecAt env entry (addDeltaSpec n delta) := by
  refine unwindFnSpecAt_of_unwindAbiCallOk_conseq (hstack := Nat.le_refl _) (hpre := ?_) (hpost := ?_)
    (unwindAbiCallOk_of_unwindFnSpecAt
      (spec := V4CallSpec.toCallSpec (CallSig.c 1 1 n) (v4AddDeltaSpec delta)) Entails.rfl)
  · intro rb
    have hRead : (CallSig.c 1 1 n).readArgs rb = [.gpr rb.x0] := rfl
    change (addDeltaSpec n delta).pre ((CallSig.c 1 1 n).readArgs rb) ⊢
      (V4CallSpec.toCallSpec (CallSig.c 1 1 n) (v4AddDeltaSpec delta)).pre ((CallSig.c 1 1 n).readArgs rb)
    rw [hRead]
    dsimp only [addDeltaSpec, CallSpec.fn1, V4CallSpec.toCallSpec, v4AddDeltaSpec,
      abiValToValExact, List.map]
    exact Entails.trans (pure_intro rfl)
      (sepExists_intro (fun x => ⌜[ProofLib.V4.Val.int .w64 rb.x0] = [ProofLib.V4.Val.int .w64 x]⌝) rb.x0)
  · intro rb rb' _
    have hReadArgs : (CallSig.c 1 1 n).readArgs rb = [.gpr rb.x0] := rfl
    have hReadRets : (CallSig.c 1 1 n).readRets rb' = [.gpr rb'.x0] := rfl
    change (V4CallSpec.toCallSpec (CallSig.c 1 1 n) (v4AddDeltaSpec delta)).post
      ((CallSig.c 1 1 n).readArgs rb) ((CallSig.c 1 1 n).readRets rb') ⊢
      (addDeltaSpec n delta).post ((CallSig.c 1 1 n).readArgs rb) ((CallSig.c 1 1 n).readRets rb')
    rw [hReadArgs, hReadRets]
    dsimp only [V4CallSpec.toCallSpec, v4AddDeltaSpec, addDeltaSpec, CallSpec.fn1,
      CallSpec.a64, CallSpec.listGetD, abiValToValExact, List.map]
    refine sepExists_elim fun x => pure_elim fun ⟨hx, hr⟩ => ?_
    simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, and_true, true_and] at hx hr
    subst hx
    exact pure_intro (eq_of_heq hr)

/-- End-to-end V4 total-correctness unwind lowering via `lowerSoundUnwindWith` +
    `unwindFnSpecAt_of_abiLowerSoundTermUnwindNoTpidrWith`. -/
private theorem v4Worker_unwind_ok
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (delta : BitVec 64)
    (hCode : ctx ⊢ CodeAtomLoaded v4WorkerAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded v4WorkerAtom pl)
    (hNotWeak : pl.isUndefWeakTarget (.sym "widget_leaf" false) = false)
    (hLeaf : ctx ⊢
      UnwindFnSpecAt ⟨onExit, onUnwind⟩ (pl.resolveTarget (.sym "widget_leaf" false) 0)
        (V4CallSpec.toCallSpec (CallSig.c 1 1 32) (v4AddDeltaSpec delta))) :
    ctx ⊢ UnwindFnSpecAt ⟨onExit, onUnwind⟩ (pl.atomAddr v4WorkerAtom.id)
      (V4CallSpec.toCallSpec (CallSig.c 1 1 48) (v4AddDeltaSpec (delta + 1#64))) := by
  let envCtx : Arm64EnvCtx :=
    { calls := fun sym ccId spec => sym = 0 ∧ ccId = 0 ∧ spec = v4AddDeltaSpec delta
      callsInd := fun _ _ _ => False
      symAddr := fun _ => 0#64 }
  have hCc : testCcTable.lookup v4WorkerFn.cc = some cc1In1Out := rfl
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc1In1Out.preservedLocs := fun _ hl => hl
  have hLower := lowerSoundUnwindWith onExit onUnwind v4WorkerAtom pl ctx
    testCcTable cc1In1Out v4WorkerHints v4WorkerFn envCtx 32 (fun _ => 32)
    hCc hPres hCode hVen v4Worker_check_ok v4Worker_checkNoTpidr_ok
    (fun _ _ => Nat.le_refl _)
    (fun ab desc calleeCc sig spec _ hMem hCalleeCc hSig hCall => by
      simp only [v4WorkerHints, List.mem_singleton] at hMem
      subst hMem
      have hCcEq : calleeCc = cc1In1Out := by
        have hLk : testCcTable.lookup 0 = some cc1In1Out := rfl
        rw [hLk] at hCalleeCc
        exact Option.some.inj hCalleeCc.symm
      subst hCcEq
      rw [cc1In1Out_toCallSig 32] at hSig
      injection hSig with hSigEq
      subst hSigEq
      rcases hCall with ⟨_, _, rfl⟩
      exact ⟨hNotWeak, hLeaf⟩)
  refine unwindFnSpecAt_of_abiLowerSoundTermUnwindNoTpidrWith (cc1In1Out_toCallSig 48) hLower ?_
  intro args ab _
  dsimp only [v4AddDeltaSpec, allocaRes, v4WorkerFn, allocaResAux]
  rw [sepConj_emp]
  refine sepExists_elim fun x => pure_elim fun hArgs => ?_
  subst hArgs
  dsimp only [wpFnTerm]
  refine Entails.trans ?_ (wpBlockTerm_unfold arm64V4Arch .erased envCtx { tlsBase := 0#64 }
    v4WorkerFn ab _ _ _ 0 [.int .w64 x])
  have hBlk0 : v4WorkerFn.blocks[0]? =
      some { params := [.int .w64],
             ops := [.call 0 0 [0], .pure (.const .w64 1#64) [], .pure (.bin .add .w64) [1, 0]],
             term := .ret [0] } := rfl
  dsimp only [ProofLib.V4.wpBlockStep]
  rw [hBlk0]
  simp only [v4_sepConj, v4_emitLeak, v4_sepExists, v4_pure, v4_sepForall, v4_sepImp,
    v4_hasCall, emp_sepConj, wpOps, wpOp, envCtx, envGetList, envGet, argAt, List.getD,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.getElem?_cons_zero,
    Option.getD_some, List.map]
  refine Entails.trans ?_ (sepExists_intro _ (v4AddDeltaSpec delta))
  refine pure_sepConj_intro_left (by simp) ?_
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ x))
  refine pure_sepConj_intro_left rfl ?_
  refine sepForall_intro fun rets => sepImp_intro ?_
  rw [emp_sepConj]
  refine sepExists_elim fun x' => pure_elim fun ⟨hxEq, hRets⟩ => ?_
  have hxEq' : x = x' := by simpa using hxEq
  subst hxEq'
  subst hRets
  simp only [evalCorePureOp, evalBinOp, envGetList, envGet, argAt, List.getD,
    List.reverse_cons, List.reverse_nil, List.cons_append, List.nil_append,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    List.map, Val.asInt, wpTerm, ↓reduceDIte]
  refine Entails.trans ?_ (bupd_intro _)
  refine Entails.trans ?_ (sepExists_intro _ x)
  exact pure_intro ⟨rfl, by rw [BitVec.add_assoc]⟩

/-! ### 4b. Partial-Correctness V4 Loop Atom (`lowerSoundPartialUnwindWith`) -/

/-- Real AArch64 `CodeAtom` executing an unbounded retry loop over a potentially unwinding direct
    `.call26` callee:
    `stp x29, x30, [sp, #-16]!; loop: bl widget_rng; cbz x0, loop; ldp x29, x30, [sp], #16; ret`. -/
private def v4RetryAtom : CodeAtom :=
  { id := ⟨"unwind_v4", 1⟩
    debugName := "v4_retry_unwind"
    align := 4
    bytes := wordsToBytesLE
      [ 0xa9bf7bfd#32, -- 0x00: stp x29, x30, [sp, #-16]!
        0x94000000#32, -- 0x04: bl widget_rng (.call26)
        0xb4ffffe0#32, -- 0x08: cbz x0, #-4 (self-loop to 0x04)
        0xa8c17bfd#32, -- 0x0c: ldp x29, x30, [sp], #16
        0xd65f03c0#32  -- 0x10: ret
      ]
    relocs :=
      [ { offset := 4
          kind := .call26
          target := .sym "widget_rng" false
          addend := 0 } ] }

private def v4RetrySavedFrame : PreservedMap Arm64Loc :=
  setSaved (savedInReg cc0In1Out) (.x 29) (.spilled (-16) .w64)

private def v4RetryHints : Arm64AtomHints :=
  { frameSize := 16
    maxCalleeStack := 32
    chunks := [.saved, .saved]
    spills := []
    callees :=
      [ { sym := 0
          target := .sym "widget_rng" false
          addend := 0
          ccId := 1
          stackNeed := 0
          flavor := .sysv } ]
    blocks :=
      [ { off := 0
          insnsLen := 1
          entryLocs := []
          spOff := 0
          saved := savedInReg cc0In1Out
          retState := .inReg
          freeSlots := [-16, -8]
          dead := false },
        { off := 4
          insnsLen := 2
          entryLocs := []
          spOff := -16
          saved := v4RetrySavedFrame
          retState := .spilled (-8) .w64
          freeSlots := []
          dead := false },
        { off := 12
          insnsLen := 2
          entryLocs := [(.x 0, 0)]
          spOff := -16
          saved := v4RetrySavedFrame
          retState := .spilled (-8) .w64
          freeSlots := []
          dead := false } ]
    dataRefs := [] }

private def v4RetryFn : V4Fn :=
  { cc := 1
    entry := 0
    allocas := []
    blocks :=
      [ { params := []
          ops := []
          term := .br 1 [] },
        { params := []
          ops :=
            [ .call 0 1 [],
              .pure (.const .w64 0#64) [],
              .pure (.cmp .eq .w64) [1, 0] ]
          term := .condBr 0 1 [] 2 [2] },
        { params := [.int .w64]
          ops := []
          term := .ret [0] } ] }

private theorem v4Retry_check_ok :
    checkArm64Atom v4RetryAtom testCcTable v4RetryHints v4RetryFn = true := by
  decide +kernel

private theorem v4Retry_checkNoTpidr_ok :
    checkAtomNoTpidr v4RetryAtom v4RetryHints = true := by
  decide +kernel

private theorem v4Retry_checkProgress_ok :
    checkArm64AtomPartialProgress v4RetryHints v4RetryFn = true := by
  decide +kernel

private def v4RngSpec : V4CallSpec SepProp :=
  { cc := 1
    pre := fun args => ⌜args = []⌝
    post := fun _ rets => ∃ₛ v : BitVec 64, ⌜rets = [.int .w64 v]⌝ }

private def v4NonzeroRetSpec : V4CallSpec SepProp :=
  { cc := 1
    pre := fun args => ⌜args = []⌝
    post := fun _ rets => ∃ₛ v : BitVec 64, ⌜rets = [.int .w64 v] ∧ v ≠ 0#64⌝ }

/-- End-to-end V4 partial-correctness unwind lowering of an unbounded retry loop via
    `lowerSoundPartialUnwindWith` + `unwindFnSpecAt_of_abiLowerSoundPartialUnwindNoTpidrWith`. -/
private theorem v4Retry_unwind_partial_ok
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (rngStack : Nat) (rngSig retrySig : CallSig)
    (hRngSig : callConvToCallSig? cc0In1Out rngStack .sysv = some rngSig)
    (hRetrySig : callConvToCallSig? cc0In1Out (16 + rngStack) .sysv = some retrySig)
    (hCode : ctx ⊢ CodeAtomLoaded v4RetryAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded v4RetryAtom pl)
    (hNotWeak : pl.isUndefWeakTarget (.sym "widget_rng" false) = false)
    (hRng : (stopAllowed (partialStop onExit) ∗ ctx) ⊢
      UnwindFnSpecAt ⟨onExit, onUnwind⟩ (pl.resolveTarget (.sym "widget_rng" false) 0)
        (V4CallSpec.toCallSpec rngSig v4RngSpec)) :
    (stopAllowed (partialStop onExit) ∗ ctx) ⊢
      UnwindFnSpecAt ⟨onExit, onUnwind⟩ (pl.atomAddr v4RetryAtom.id)
        (V4CallSpec.toCallSpec retrySig v4NonzeroRetSpec) := by
  let envCtx : Arm64EnvCtx :=
    { calls := fun sym ccId spec => sym = 0 ∧ ccId = 1 ∧ spec = v4RngSpec
      callsInd := fun _ _ _ => False
      symAddr := fun _ => 0#64 }
  have hCc : testCcTable.lookup v4RetryFn.cc = some cc0In1Out := rfl
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc0In1Out.preservedLocs := fun _ hl => hl
  have hLower := lowerSoundPartialUnwindWith onExit onUnwind v4RetryAtom pl ctx
    testCcTable cc0In1Out v4RetryHints v4RetryFn envCtx
    rngStack (fun _ => rngStack) hCc hPres hCode hVen
    v4Retry_check_ok v4Retry_checkNoTpidr_ok
    (fun _ _ => Nat.le_refl _)
    (fun _ desc calleeCc sig spec _ hMem hCalleeCc hSig hCall => by
      simp only [v4RetryHints, List.mem_singleton] at hMem
      subst hMem
      have hCcEq : calleeCc = cc0In1Out := by
        have hLk : testCcTable.lookup 1 = some cc0In1Out := rfl
        rw [hLk] at hCalleeCc
        exact Option.some.inj hCalleeCc.symm
      subst hCcEq
      rw [hRngSig] at hSig
      injection hSig with hSigEq
      subst hSigEq
      rcases hCall with ⟨_, _, rfl⟩
      exact ⟨hNotWeak, hRng⟩)
    (hProg := v4Retry_checkProgress_ok)
  refine unwindFnSpecAt_of_abiLowerSoundPartialUnwindNoTpidrWith hRetrySig hLower ?_
  intro args ab _
  refine Entails.trans (sepConj_elim_right _ _) ?_
  refine Entails.trans (sepConj_elim_left _ _) ?_
  dsimp only [v4NonzeroRetSpec]
  refine pure_elim fun hArgs => ?_
  subst hArgs
  dsimp only [wpFnPartial]
  refine Entails.trans ?_ (wpBlockPartial_fold arm64V4Arch .erased envCtx { tlsBase := 0#64 }
    v4RetryFn ab _ _ _ 0 [])
  have hBlk0 : v4RetryFn.blocks[0]? = some { params := [], ops := [], term := .br 1 [] } := rfl
  dsimp only [ProofLib.V4.wpBlockStep]
  rw [hBlk0]
  simp only [v4_sepConj, v4_emitLeak, emp_sepConj, wpOps, wpTerm, envGetList, List.map]
  refine Entails.trans (pure_intro rfl)
    (wpBlockPartial_loop arm64V4Arch .erased envCtx { tlsBase := 0#64 } v4RetryFn ab _ _ _
      1 (fun vs => ⌜vs = []⌝) ?_ [])
  intro jump hInvToJump _ hStepToJump vs
  refine pure_elim fun hVs => ?_
  subst hVs
  have hBlk1 : v4RetryFn.blocks[1]? =
      some { params := [],
             ops := [.call 0 1 [], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0]],
             term := .condBr 0 1 [] 2 [2] } := rfl
  dsimp only [ProofLib.V4.wpBlockStep]
  rw [hBlk1]
  simp only [v4_sepConj, v4_emitLeak, v4_sepExists, v4_pure, v4_sepForall, v4_sepImp,
    v4_hasCall, emp_sepConj, wpOps, wpOp, envCtx, envGetList, List.map]
  refine Entails.trans ?_ (sepExists_intro _ v4RngSpec)
  refine pure_sepConj_intro_left (by simp) ?_
  dsimp only [v4RngSpec]
  refine pure_sepConj_intro_left rfl ?_
  refine sepForall_intro fun rets => sepImp_intro ?_
  rw [emp_sepConj]
  refine sepExists_elim fun v => pure_elim fun hRets => ?_
  subst hRets
  simp only [evalCorePureOp, evalCmpPred, envGetList, envGet, argAt, List.getD,
    List.reverse_cons, List.reverse_nil, List.cons_append, List.nil_append,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    List.map, Val.asInt, Val.asBool, wpTerm, v4_sepConj, v4_emitLeak, emp_sepConj, ↓reduceDIte]
  by_cases hZero : v = 0#64
  · subst hZero
    simp only [beq_self_eq_true, ↓reduceIte]
    exact Entails.trans (pure_intro rfl) (hInvToJump [])
  · have hBeq : (v == 0#64) = false := beq_eq_false_iff_ne.mpr hZero
    simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans ?_ (hStepToJump 2 [.int .w64 v])
    have hBlk2 : v4RetryFn.blocks[2]? =
        some { params := [.int .w64], ops := [], term := .ret [0] } := rfl
    dsimp only [ProofLib.V4.wpBlockStep]
    rw [hBlk2]
    simp only [v4_sepConj, v4_emitLeak, emp_sepConj, wpOps, wpTerm, envGetList, envGet,
      List.getD, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.getElem?_cons_zero, Option.getD_some,
      List.map, allocaRes, v4RetryFn, allocaResAux]
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (sepExists_intro _ v)
    exact pure_intro ⟨rfl, hZero⟩

end V4Unwind

/-! ## 5. End-to-End V2 ↔ V4 Composition Across a `setjmp`/`longjmp` Unwind Boundary -/

section EndToEndV2V4Composition

open ProofLib.V4 ProofLib.Arm64.V4

/-- Full end-to-end V2 ↔ V4 composition across a `setjmp`/`longjmp` unwind boundary:
    - Outer V2-verified caller (`v2DirectCallerAtom`, `liftFn_sound_unwind_decompiled`) calls
      `"widget_callee"` (= `v4WorkerAtom`), adds `1`, and returns.
    - Inner V4-verified callee (`v4WorkerAtom`, `lowerSoundUnwindWith` → `UnwindFnSpecAt`) calls
      `"widget_leaf"`, adds `1`, and returns.
    - `"widget_leaf"` either returns `x + 10` normally OR unwinds via `longjmp` to `jb.x30`
      restoring `regsOwn rb_sj`.
    - An outer `setjmp`-caller frames its own stack frame `R_caller` and heap resource `H_heap`
      via `UnwindFnSpecAt.frame`, proving:
      1. On normal return: `pc' = rb_caller.x30`, `rb'.x0 = rb_caller.x0 + 12#64`, and
         `StackBelow rb_caller.sp cap ∗ R_caller ∗ H_heap` is intact.
      2. On `longjmp` unwind: `pc' = jb.x30`, `regsOwn rb_sj` is restored, and
         `StackBelow rb_caller.sp cap ∗ R_caller ∗ H_heap` is 100% preserved. -/
private theorem e2e_v2_calls_v4_across_setjmp_longjmp
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (jb rb_sj rb_caller : MachineRegs) (cap : Nat)
    (R_caller H_heap : SepProp)
    (hSp : rb_caller.sp.toNat % 16 = 0)
    (hCap : 64 ≤ cap)
    (hV2Code : ctx ⊢ CodeAtomLoaded v2DirectCallerAtom pl)
    (hV2Ven : ctx ⊢ AtomVeneersLoaded v2DirectCallerAtom pl)
    (hV4Code : ctx ⊢ CodeAtomLoaded v4WorkerAtom pl)
    (hV4Ven : ctx ⊢ AtomVeneersLoaded v4WorkerAtom pl)
    (hLinkV4 : pl.symAddr "widget_callee" = pl.atomAddr v4WorkerAtom.id)
    (hLeafNotWeak : pl.isUndefWeakTarget (.sym "widget_leaf" false) = false)
    (hLeaf : ctx ⊢
      UnwindFnSpecAt ⟨onExit, fun pc' => ⌜pc' = jb.x30⌝ ∗ regsOwn rb_sj⟩
        (pl.resolveTarget (.sym "widget_leaf" false) 0)
        (V4CallSpec.toCallSpec (CallSig.c 1 1 32) (v4AddDeltaSpec 10#64))) :
    Reaches onExit (pl.atomAddr v2DirectCallerAtom.id)
      (ctx ∗ regsOwn rb_caller ∗ StackBelow rb_caller.sp cap ∗ (R_caller ∗ H_heap))
      (fun pc' =>
        (⌜pc' = rb_caller.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb_caller rb' ∧
            rb'.x0 = rb_caller.x0 + 12#64⌝ ∗
            regsOwn rb' ∗ StackBelow rb_caller.sp cap ∗ R_caller ∗ H_heap)
        ∨ₛ
        (⌜pc' = jb.x30⌝ ∗ regsOwn rb_sj ∗ StackBelow rb_caller.sp cap ∗ R_caller ∗ H_heap)) := by
  let envSj : UnwindEnv := ⟨onExit, fun pc' => ⌜pc' = jb.x30⌝ ∗ regsOwn rb_sj⟩
  -- Step 1: Lower V4 callee `v4WorkerAtom` into `UnwindFnSpecAt` (returns `x + 11` or unwinds).
  have hV4Raw : ctx ⊢
      UnwindFnSpecAt envSj (pl.atomAddr v4WorkerAtom.id)
        (V4CallSpec.toCallSpec (CallSig.c 1 1 48) (v4AddDeltaSpec (10#64 + 1#64))) :=
    v4Worker_unwind_ok 10#64 hV4Code hV4Ven hLeafNotWeak hLeaf
  -- Step 2: Adapt the V4 `UnwindFnSpecAt` into the V2 `addDeltaSpec 48 11#64` contract at
  -- `pl.symAddr "widget_callee"`.
  have hV4AtSym : ctx ⊢
      UnwindFnSpecAt envSj (pl.symAddr "widget_callee") (addDeltaSpec 48 (10#64 + 1#64)) := by
    rw [hLinkV4]
    exact Entails.trans hV4Raw (v4AddDeltaSpec_to_v2 48 (10#64 + 1#64))
  -- Step 3: Compose with V2 caller `v2DirectCallerAtom` (`liftFn_sound_unwind_decompiled`).
  have hV2Ctx : ctx ⊢
      (CodeAtomLoaded v2DirectCallerAtom pl ∗ AtomVeneersLoaded v2DirectCallerAtom pl ∗
        UnwindFnSpecAt envSj (pl.symAddr "widget_callee") (addDeltaSpec 48 (10#64 + 1#64))) := by
    ipm enter as pers hctx
    ipm have pers hc consuming hctx by hV2Code
    ipm have pers hv consuming hctx by hV2Ven
    ipm have pers h4 consuming hctx by hV4AtSym
    ipm frame!
  have hV2 : ctx ⊢
      UnwindFnSpecAt envSj (pl.atomAddr v2DirectCallerAtom.id)
        (v2DirectCallerSpec (10#64 + 1#64)) :=
    Entails.trans hV2Ctx (v2DirectCaller_unwind_ok (10#64 + 1#64))
  -- Step 4: Frame the outer `setjmp`-caller's stack frame `R_caller` and heap resource `H_heap`.
  have hFramed : ctx ⊢
      UnwindFnSpecAt
        { envSj with onUnwind := fun pc' => envSj.onUnwind pc' ∗ (R_caller ∗ H_heap) }
        (pl.atomAddr v2DirectCallerAtom.id)
        ((v2DirectCallerSpec (10#64 + 1#64)).frame (R_caller ∗ H_heap)) :=
    Entails.trans hV2 (UnwindFnSpecAt.frame _ (R_caller ∗ H_heap))
  -- Step 5: Eliminate into `Reaches` and tidy normal-return + unwind postconditions.
  have hAbi := unwindAbiCallOk_of_unwindFnSpecAt hFramed rb_caller cap hSp hCap
  have hPreEq :
      (ctx ∗ regsOwn rb_caller ∗ StackBelow rb_caller.sp cap ∗
        ((v2DirectCallerSpec (10#64 + 1#64)).frame (R_caller ∗ H_heap)).toAbiSpec.pre rb_caller) =
      (ctx ∗ regsOwn rb_caller ∗ StackBelow rb_caller.sp cap ∗ (R_caller ∗ H_heap)) := by
    simp only [CallSpec.toAbiSpec, CallSpec.frame, v2DirectCallerSpec, CallSpec.fn1, CallSig.c,
      CallSig.readArgs, emp_sepConj]
  rw [hPreEq] at hAbi
  refine Reaches.mono_post ?_ hAbi
  intro pc'
  refine sepOr_elim ?_ ?_
  · refine Entails.trans ?_ (sepOr_intro_left _ _)
    refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
    simp only [CallSpec.toAbiSpec, CallSpec.frame, v2DirectCallerSpec, CallSpec.fn1, CallSig.c,
      CallSig.readArgs, CallSig.readRets]
    refine pure_sepConj_elim_left fun hPres => ?_
    have h12 : (10#64 + 1#64 : BitVec 64) + 1#64 = 12#64 := by decide
    rw [h12]
    refine Entails.trans (Entails.of_eq (by sep_perm :
      (regsOwn rb' ∗ StackBelow rb_caller.sp cap ∗ (⌜rb'.x0 = rb_caller.x0 + 12#64⌝ ∗ (R_caller ∗ H_heap))) =
      (⌜rb'.x0 = rb_caller.x0 + 12#64⌝ ∗ (regsOwn rb' ∗ StackBelow rb_caller.sp cap ∗ R_caller ∗ H_heap)))) ?_
    refine pure_sepConj_elim_left fun hRet => ?_
    exact pure_sepConj_intro_left ⟨hPres, hRet⟩ Entails.rfl
  · refine Entails.trans ?_ (sepOr_intro_right _ _)
    dsimp only [envSj]
    exact Entails.of_eq (by sep_perm)

/-- Corollary: when the inner leaf is a pure `longjmp` constructed via
    `UnwindFnSpecAt.of_unwind_only`, the V2 → V4 → `longjmp` stack preserves the outer
    `setjmp`-caller's stack frame `R_caller`, reclaimed `StackBelow rb_caller.sp cap`, and
    heap state `H_heap` at `jb.x30` with `regsOwn rb_sj`. -/
private theorem e2e_v2_calls_v4_of_unwind_only
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (jb rb_sj rb_caller : MachineRegs) (cap : Nat)
    (R_caller H_heap : SepProp)
    (hSp : rb_caller.sp.toNat % 16 = 0)
    (hCap : 64 ≤ cap)
    (hV2Code : ctx ⊢ CodeAtomLoaded v2DirectCallerAtom pl)
    (hV2Ven : ctx ⊢ AtomVeneersLoaded v2DirectCallerAtom pl)
    (hV4Code : ctx ⊢ CodeAtomLoaded v4WorkerAtom pl)
    (hV4Ven : ctx ⊢ AtomVeneersLoaded v4WorkerAtom pl)
    (hLinkV4 : pl.symAddr "widget_callee" = pl.atomAddr v4WorkerAtom.id)
    (hLeafNotWeak : pl.isUndefWeakTarget (.sym "widget_leaf" false) = false)
    (hLongjmp : ∀ (rb : MachineRegs) (capLeaf : Nat),
      rb.sp.toNat % 16 = 0 → 32 ≤ capLeaf →
      Reaches onExit (pl.resolveTarget (.sym "widget_leaf" false) 0)
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp capLeaf ∗
          (V4CallSpec.toCallSpec (CallSig.c 1 1 32) (v4AddDeltaSpec 10#64)).pre
            ((CallSig.c 1 1 32).readArgs rb))
        (fun pc' => StackBelow rb.sp capLeaf ∗ (⌜pc' = jb.x30⌝ ∗ regsOwn rb_sj))) :
    Reaches onExit (pl.atomAddr v2DirectCallerAtom.id)
      (ctx ∗ regsOwn rb_caller ∗ StackBelow rb_caller.sp cap ∗ (R_caller ∗ H_heap))
      (fun pc' =>
        (⌜pc' = rb_caller.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb_caller rb' ∧
            rb'.x0 = rb_caller.x0 + 12#64⌝ ∗
            regsOwn rb' ∗ StackBelow rb_caller.sp cap ∗ R_caller ∗ H_heap)
        ∨ₛ
        (⌜pc' = jb.x30⌝ ∗ regsOwn rb_sj ∗ StackBelow rb_caller.sp cap ∗ R_caller ∗ H_heap)) :=
  e2e_v2_calls_v4_across_setjmp_longjmp jb rb_sj rb_caller cap R_caller H_heap hSp hCap
    hV2Code hV2Ven hV4Code hV4Ven hLinkV4 hLeafNotWeak
    (UnwindFnSpecAt.of_unwind_only hLongjmp)

end EndToEndV2V4Composition

/-! ## 6. Bare `wpBlockUnwind` `v2_start` Dispatch & Negative `#guard_msgs` Tactic Tests -/

section TacticDispatchAndNegativeTests

open VDec.IR VDec.Lift VDec.V2

/-- Positive test: invoking `v2_start` directly on a bare `P ⊢ wpBlockUnwind ...` entailment
    selects `arm64UnwindV2ArchOps` (not `arm64V2ArchOps`), unfolds `unwindEnvWithAllocas` /
    `unwindWithAllocas`, and lets `wp_call` match `UnwindFnSpecAt` without a type mismatch. -/
private theorem test_bare_wpBlockUnwind_v2_start_and_wp_call
    (env : UnwindEnv) (calleeAddr x : BitVec 64) (ab : AllocaId → BitVec 64) :
    let cfg : CallCfg := {
      symAddr := fun _ => calleeAddr
      symSig? := fun _ => some (1, 1)
      maxCalleeStack := 32
      retCount := 1
    }
    let ir : IRFn := {
      entry := 0
      params := [.i64]
      retTys := [.i64]
      allocas := []
      blocks := [{
        params := [.i64]
        ops := [.call 0 [0] 1]
        term := .ret [0]
      }]
    }
    UnwindFnSpecAt env calleeAddr (addDeltaSpec 32 1#64) ⊢
      wpBlockUnwind (unwindEnvWithAllocas [] ab env) cfg ir ab
        (fun rv => ⌜rv = [.i64 (x + 1#64)]⌝) 0 [.i64 x] := by
  intro cfg ir
  v2_start as #hcal
  wp_block
  wp_call (addDeltaSpec 32 1#64)
  ipm frame!
  dsimp only [addDeltaSpec, CallSpec.fn1]
  ipm frame!
  ipm intro r0, pure hret
  subst hret
  wp_ret

-- Negative test: `wp_call` on `wpBlockUnwind` fails cleanly when the required
-- `UnwindFnSpecAt` hypothesis is missing from the context.
/-- error: wp_call: no matching `FnSpecAt` found for `cfg.symAddr 0`; pass `wp_call <spec>` -/
#guard_msgs in
private example (env : UnwindEnv) (calleeAddr x : BitVec 64) (ab : AllocaId → BitVec 64) :
    let cfg : CallCfg := {
      symAddr := fun _ => calleeAddr
      symSig? := fun _ => some (1, 1)
      maxCalleeStack := 32
      retCount := 1
    }
    let ir : IRFn := {
      entry := 0
      params := [.i64]
      retTys := [.i64]
      allocas := []
      blocks := [{
        params := [.i64]
        ops := [.call 0 [0] 1]
        term := .ret [0]
      }]
    }
    emp ⊢ wpBlockUnwind env cfg ir ab (fun rv => ⌜rv = [.i64 (x + 1#64)]⌝) 0 [.i64 x] := by
  intro cfg ir
  v2_start
  wp_block
  wp_call

-- Negative test: `wp_call` on `wpBlockUnwind` rejects a standard non-unwind `FnSpecAt`
-- hypothesis when an `UnwindFnSpecAt` is required (must coerce explicitly via
-- `UnwindFnSpecAt.of_fnSpecAt`).
/-- error: wp_call: no matching `FnSpecAt` found for `cfg.symAddr 0`; pass `wp_call <spec>` -/
#guard_msgs in
private example (env : UnwindEnv) (calleeAddr x : BitVec 64) (ab : AllocaId → BitVec 64) :
    let cfg : CallCfg := {
      symAddr := fun _ => calleeAddr
      symSig? := fun _ => some (1, 1)
      maxCalleeStack := 32
      retCount := 1
    }
    let ir : IRFn := {
      entry := 0
      params := [.i64]
      retTys := [.i64]
      allocas := []
      blocks := [{
        params := [.i64]
        ops := [.call 0 [0] 1]
        term := .ret [0]
      }]
    }
    FnSpecAt env.onExit calleeAddr (addDeltaSpec 32 1#64) ⊢
      wpBlockUnwind env cfg ir ab (fun rv => ⌜rv = [.i64 (x + 1#64)]⌝) 0 [.i64 x] := by
  intro cfg ir
  v2_start as #hcal
  wp_block
  wp_call

-- Negative test: `v2_start` rejects an unsupported non-`FnV2Ok`/non-entailment goal cleanly.
/--
error: iStart: goal is not an `EnvsEntails`, `Entails` (`⊢`), or `Reaches` judgment:
P
-/
#guard_msgs in
private example (P : Prop) : P := by
  v2_start

end TacticDispatchAndNegativeTests

end ProofLib.Testing.UnwindFnSpecTests
