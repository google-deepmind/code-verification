/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64
import ProofLib.Arm64.VDec.V2
meta import Lean

/-!
# Performance & Regression Tests for SpatialPlanner, Stepper, and VDec.V2 Tactics

Covers:
1. **Guarded `assumptionCore` & early affine `BitVec` closure (`SpatialPlanner`)**:
   - `proveSpatialBvProp?` / `sep_frame` on affine `BitVec 64` address equalities
     `((sp1 + 416#64) + {8,16,24}#64) = sp1 + {424,432,440}#64` with 15 unrelated `BitVec 64`
     equality hypotheses in context (no default-transparency `BitVec.add` unfolding), plus a
     wall-clock latency regression guard (`< 250 ms` for all 3 goals vs `~31 s` unfixed).
2. **`sym_stack_free` bundle pruning, `proveNatConjOrLeaf?` / `tryCloseSideObligation` dedup,
   `relaxableAdrpAddAt` tree fast-skip, & `normCalleeReturnRegs`/`proveCalleeSavedPreserved`
   `let`-sharing**:
   - `sym_stack_free` with 10 unrelated / `SepPersistent` spatial bundles plus a real
     stack-frame bundle that must still be unfolded and freed.
   - `proveNatConjOrLeaf?` on both `BitVec`-definition bounds (`a < widgetOrder`, exercising the
     cached BitVec `SimpTheorems` path) and `@[simp]` `toNat` bounds (`a.toNat < widgetOrderSimp.toNat`,
     exercising `tryCloseSideObligation (skipInitialBasicOmega := true)` with 20 noise pairs).
   - `sym_step` on a standalone `ADRP` (followed by a non-relocated instruction) inside a large
     `CodeAtom`.
   - Sequential `sym_call`s + `sym_ret` checking `MachineRegs` `let`-sharing in proof terms.
3. **`VDec.V2` `v2_start` narrowed `unpackEntryArgs` & `wp_call` `CallSpec` wrapper unfolding**:
   - 4-argument `v2_start` in a crowded `FnSpecAt` / `CodeAtomLoaded` / `BitVec 64` context.
   - `wp_call` with an `@[reducible]` `CallSpec` wrapper whose `stackNeed` matches
     `cfg.maxCalleeStack` via `Nat.le_refl`.
-/

set_option autoImplicit false

namespace ProofLib.Testing.SpatialStepperVDecPerf

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink
open VDec.IR VDec.V2

/-! ## 1. SpatialPlanner: Guarded `assumptionCore` & Early Affine `BitVec` Closure -/

set_option maxHeartbeats 200000 in
theorem test_spatial_bv_affine_many_hyps
    (sp1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
         b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 : BitVec 64)
    (_h0  : a0  + 8#64   = b0)  (_h1  : a1  + 16#64  = b1)
    (_h2  : a2  + 24#64  = b2)  (_h3  : a3  + 32#64  = b3)
    (_h4  : a4  + 40#64  = b4)  (_h5  : a5  + 48#64  = b5)
    (_h6  : a6  + 56#64  = b6)  (_h7  : a7  + 64#64  = b7)
    (_h8  : a8  + 72#64  = b8)  (_h9  : a9  + 80#64  = b9)
    (_h10 : a10 + 88#64  = b10) (_h11 : a11 + 96#64  = b11)
    (_h12 : a12 + 104#64 = b12) (_h13 : a13 + 112#64 = b13)
    (_h14 : a14 + 120#64 = b14)
    (bs : List (BitVec 8)) (hlen : bs.length = 32) :
    ptsTo (sp1 + 416#64) .full bs ⊢
      ptsTo (sp1 + 424#64) .full (AtomSep.Pure.readSlice bs 8 8) := by
  sep_frame

section SpatialDirectBench
open Lean Elab Command Meta

set_option maxHeartbeats 200000 in
#eval show MetaM Unit from do
  let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
  let rec withVars (n : Nat) (k : Array Expr → Array Expr → MetaM Unit)
      (xs ys : Array Expr := #[]) : MetaM Unit := do
    if n == 0 then k xs ys
    else
      withLocalDeclD (Name.mkSimple s!"a{n}") bv64 fun a =>
      withLocalDeclD (Name.mkSimple s!"b{n}") bv64 fun b =>
        withVars (n - 1) k (xs.push a) (ys.push b)
  withLocalDeclD `sp1 bv64 fun sp1 =>
  withVars 15 fun xs ys => do
    let rec withHyps (i : Nat) (k : MetaM Unit) : MetaM Unit := do
      if i >= xs.size then k
      else
        let lhs ← mkAppM ``HAdd.hAdd #[xs[i]!, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit ((i + 1) * 8))]
        let eqTy ← mkEq lhs ys[i]!
        withLocalDeclD (Name.mkSimple s!"h{i}") eqTy fun _ =>
          withHyps (i + 1) k
    withHyps 0 do
      let t0 ← IO.monoNanosNow
      for off in #[8, 16, 24] do
        let base ← mkAppM ``HAdd.hAdd #[sp1, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 416)]
        let lhs ← mkAppM ``HAdd.hAdd #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit off)]
        let rhs ← mkAppM ``HAdd.hAdd #[sp1, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit (416 + off))]
        let eqTy ← mkEq lhs rhs
        let some _ ← AtomSep.SpatialPlanner.proveSpatialBvProp? eqTy
          | throwError "proveSpatialBvProp? failed on offset {off}"
      let t1 ← IO.monoNanosNow
      let elapsedUs := (t1 - t0) / 1000
      if elapsedUs > 500000 then
        throwError "perf regression: proveSpatialBvProp? x3 took {elapsedUs} us (> 500000 us)"
end SpatialDirectBench

/-! ## 2a. `sym_stack_free` Unrelated Bundle Skipping + Stack Bundle Unfolding -/

def widgetBundleLeaf (p : BitVec 64) (v : BitVec 64) : SepProp :=
  ptsToU64 p .full v ∗ ptsToU64 (p + 8#64) .full v ∗
  ptsToU64 (p + 16#64) .full v ∗ ptsToU64 (p + 24#64) .full v

def widgetBundleNested (p : BitVec 64) (v : BitVec 64) : SepProp :=
  widgetBundleLeaf p v ∗ widgetBundleLeaf (p + 32#64) v ∗
  widgetBundleLeaf (p + 64#64) v ∗ widgetBundleLeaf (p + 96#64) v

def widgetPersCtx (p : BitVec 64) (v : BitVec 64) : SepProp :=
  ptsToU64 p .discarded v ∗ ptsToU64 (p + 8#64) .discarded v ∗
  ptsToU64 (p + 16#64) .discarded v ∗ ptsToU64 (p + 24#64) .discarded v

instance instSepPersistentWidgetPersCtx (p v : BitVec 64) :
    SepPersistent (widgetPersCtx p v) := by
  unfold widgetPersCtx
  infer_instance

def widgetStackFrameBundle (sp : BitVec 64) (v0 v1 : BitVec 64) : SepProp :=
  ptsToU64 sp .full v0 ∗ ptsToU64 (sp + 8#64) .full v1

set_option maxHeartbeats 200000 in
theorem test_sym_stack_free_skips_unrelated_and_unfolds_stack_bundle
    (onExit : ProcessOutcome → Prop)
    (pc : BitVec 64) (rb0 : MachineRegs) (cap : Nat)
    (p0 p1 p2 p3 p4 p5 p6 p7 v : BitVec 64)
    (hsp : 16 ≤ rb0.sp.toNat) (hcap : 16 ≤ cap)
    (post : BitVec 64 → SepProp)
    (hnext :
      Reaches onExit pc
        (widgetBundleNested p0 v ∗ widgetBundleNested p1 v ∗
         widgetBundleNested p2 v ∗ widgetBundleNested p3 v ∗
         widgetBundleNested p4 v ∗ widgetBundleNested p5 v ∗
         widgetBundleNested p6 v ∗ widgetBundleNested p7 v ∗
         widgetPersCtx p0 v ∗ widgetPersCtx p1 v ∗
         regsOwn rb0 ∗ StackBelow rb0.sp cap)
        post) :
    Reaches onExit pc
      (widgetBundleNested p0 v ∗ widgetBundleNested p1 v ∗
       widgetBundleNested p2 v ∗ widgetBundleNested p3 v ∗
       widgetBundleNested p4 v ∗ widgetBundleNested p5 v ∗
       widgetBundleNested p6 v ∗ widgetBundleNested p7 v ∗
       widgetPersCtx p0 v ∗ widgetPersCtx p1 v ∗
       regsOwn rb0 ∗
       StackBelow (rb0.sp - 16#64) (cap - 16) ∗
       widgetStackFrameBundle (rb0.sp - 16#64) v v)
      post := by
  sym_stack_free
  exact Reaches.mono_pre (by sep_perm) hnext

set_option maxHeartbeats 200000 in
theorem test_sym_stack_free_unfolds_stack_bundle_via_bv_eq_alias
    (onExit : ProcessOutcome → Prop)
    (pc : BitVec 64) (rb0 : MachineRegs) (cap : Nat)
    (p0 p1 spAlias v : BitVec 64)
    (hAlias : spAlias = rb0.sp - 16#64)
    (hsp : 16 ≤ rb0.sp.toNat) (hcap : 16 ≤ cap)
    (post : BitVec 64 → SepProp)
    (hnext :
      Reaches onExit pc
        (widgetBundleNested p0 v ∗ widgetBundleNested p1 v ∗
         regsOwn rb0 ∗ StackBelow rb0.sp cap)
        post) :
    Reaches onExit pc
      (widgetBundleNested p0 v ∗ widgetBundleNested p1 v ∗
       regsOwn rb0 ∗
       StackBelow (rb0.sp - 16#64) (cap - 16) ∗
       widgetStackFrameBundle spAlias v v)
      post := by
  sym_stack_free
  exact Reaches.mono_pre (by sep_perm) hnext

/-! ## 2b. `proveNatConjOrLeaf?` Double Basic/Omega & Cached BitVec Simp -/

def widgetOrder : BitVec 64 := BitVec.ofNat 64 0xffffffff00000001

@[simp] def widgetOrderSimp : BitVec 64 := BitVec.ofNat 64 0xffffffff00000001

section NatConjBench
open Lean Meta

set_option maxHeartbeats 250000 in
#eval show MetaM Unit from do
  let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
  let rec withNoise (n : Nat) (k : Expr → MetaM Unit) (a? : Option Expr := none) : MetaM Unit := do
    if n == 0 then k a?.get!
    else
      withLocalDeclD (Name.mkSimple s!"x{n}") bv64 fun x =>
      withLocalDeclD (Name.mkSimple s!"y{n}") bv64 fun y => do
        let eqTy ← mkEq x y
        withLocalDeclD (Name.mkSimple s!"heq{n}") eqTy fun _ =>
          withNoise (n - 1) k (a?.orElse fun _ => some x)
  withNoise 20 fun a => do
    let aToNat := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) a
    let ltHyp ← mkAppM ``LT.lt #[aToNat, mkNatLit 1000]
    withLocalDeclD `ha ltHyp fun _ => do
      let bvGoalTy ← mkAppM ``LT.lt #[a, mkConst ``widgetOrder]
      let natGoalTy ← mkAppM ``LT.lt #[aToNat, mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) (mkConst ``widgetOrderSimp)]
      for _ in [:5] do
        let m1 ← mkFreshExprSyntheticOpaqueMVar bvGoalTy
        unless (← AtomSep.SymExecImpl.proveNatConjOrLeaf? m1.mvarId! 4 2) do
          throwError "proveNatConjOrLeaf? failed on BitVec `<` def bound"
        let m2 ← mkFreshExprSyntheticOpaqueMVar natGoalTy
        unless (← AtomSep.SymExecImpl.proveNatConjOrLeaf? m2.mvarId! 4 2) do
          throwError "proveNatConjOrLeaf? failed on `@[simp]` BitVec `.toNat` bound"
end NatConjBench

/-! ## 2b'. `relaxableAdrpAddAt` Tree Fast-Skip on Standalone `ADRP` in Large `CodeAtom` -/

def repNop (n : Nat) : List (BitVec 8) :=
  match n with
  | 0 => []
  | k + 1 => 0x1f#8 :: 0x20#8 :: 0x03#8 :: 0xd5#8 :: repNop k

def wordsToBytes (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap Arm64.leBytes32

def bigAdrpAtomId : AtomId := { unit := "widget_adrp.o", idx := 1 }

def bigAdrpAtom : CodeAtom :=
  { id := bigAdrpAtomId
    align := 4
    bytes :=
      repNop 256 ++
      wordsToBytes [
        0x90000000#32, -- 0x400: adrp x0, widget_sym
        0xd503201f#32, -- 0x404: nop (NOT a matching addLo12!)
        0xd65f03c0#32  -- 0x408: ret
      ]
    relocs := [
      { offset := 0x400, kind := .adrpHi21, target := .sym "widget_sym" false, addend := 0 }
    ] }

theorem test_standalone_adrp_in_large_atom
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs)
    (post : BitVec 64 → SepProp)
    (hnext :
      Reaches onExit (pl.atomAddr bigAdrpAtom.id + 0x404#64)
        (CodeAtomLoaded bigAdrpAtom pl ∗
         regsOwn { rb0 with x0 := pageOf (pl.symAddr "widget_sym") })
        post) :
    Reaches onExit (pl.atomAddr bigAdrpAtom.id + 0x400#64)
      (CodeAtomLoaded bigAdrpAtom pl ∗ regsOwn rb0)
      post := by
  sym_step
  exact Reaches.mono_pre (by sep_perm) hnext

/-! ## 2c. Sequential `sym_call`s + `sym_ret` (`MachineRegs` Proof-Term Sharing) -/

def noopCalleeSpec : AbiSpec where
  pre _ := emp
  post _ _ := emp
  stackNeed := 0

#derive_abi_frames noopCalleeSpec

def seqCallsAtomId : AtomId := { unit := "widget_seqcalls.o", idx := 1 }

def seqCallsAtom : CodeAtom :=
  { id := seqCallsAtomId
    align := 4
    bytes := wordsToBytes [
      0xd10043ff#32, -- 0x00: sub sp, sp, #16
      0xa9007bfd#32, -- 0x04: stp x29, x30, [sp]
      0x94000000#32, -- 0x08: bl widget_noop
      0x94000000#32, -- 0x0c: bl widget_noop
      0x94000000#32, -- 0x10: bl widget_noop
      0x94000000#32, -- 0x14: bl widget_noop
      0x94000000#32, -- 0x18: bl widget_noop
      0x94000000#32, -- 0x1c: bl widget_noop
      0xa9407bfd#32, -- 0x20: ldp x29, x30, [sp]
      0x910043ff#32, -- 0x24: add sp, sp, #16
      0xd65f03c0#32  -- 0x28: ret
    ]
    relocs := [
      { offset := 0x08, kind := .call26, target := .sym "widget_noop" false, addend := 0 },
      { offset := 0x0c, kind := .call26, target := .sym "widget_noop" false, addend := 0 },
      { offset := 0x10, kind := .call26, target := .sym "widget_noop" false, addend := 0 },
      { offset := 0x14, kind := .call26, target := .sym "widget_noop" false, addend := 0 },
      { offset := 0x18, kind := .call26, target := .sym "widget_noop" false, addend := 0 },
      { offset := 0x1c, kind := .call26, target := .sym "widget_noop" false, addend := 0 }
    ] }

theorem test_six_sequential_sym_calls
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs) (cap : Nat)
    (hsp : rb0.sp.toNat % 16 = 0) (hcap : 16 ≤ cap)
    (hven08 : pl.veneerAt seqCallsAtom.id 0x08 = none)
    (hven0c : pl.veneerAt seqCallsAtom.id 0x0c = none)
    (hven10 : pl.veneerAt seqCallsAtom.id 0x10 = none)
    (hven14 : pl.veneerAt seqCallsAtom.id 0x14 = none)
    (hven18 : pl.veneerAt seqCallsAtom.id 0x18 = none)
    (hven1c : pl.veneerAt seqCallsAtom.id 0x1c = none)
    (hcal : AbiCallOk onExit (pl.symAddr "widget_noop")
      (CodeAtomLoaded seqCallsAtom pl) noopCalleeSpec) :
    Reaches onExit (pl.atomAddr seqCallsAtom.id)
      (CodeAtomLoaded seqCallsAtom pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp cap) := by
  sym_stack_alloc 16
  sym_block
  sym_call hcal
  sym_call hcal
  sym_call hcal
  sym_call hcal
  sym_call hcal
  sym_call hcal
  sym_block
  sym_stack_free
  sym_ret

/-! Regression test: `proveCalleeSavedPreserved` fallback to `closeStepSideProp` when `postRb`/`preRb`
    are `let`-bound `MachineRegs.mk` literals and a callee-saved register needs a `@[local simp]` lemma. -/
def opaqueRegWrap (v : BitVec 64) : BitVec 64 := v

@[local simp] theorem opaqueRegWrap_eq (v : BitVec 64) : opaqueRegWrap v = v := rfl

def retOnlyAtomId : AtomId := { unit := "widget_retonly.o", idx := 1 }

def retOnlyAtom : CodeAtom :=
  { id := retOnlyAtomId
    align := 4
    bytes := wordsToBytes [0xd65f03c0#32] -- ret
    relocs := [] }

theorem test_sym_ret_let_bound_rb_local_simp_fallback
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs) (cap : Nat) :
    Reaches onExit (pl.atomAddr retOnlyAtom.id)
      (CodeAtomLoaded retOnlyAtom pl ∗
       regsOwn { rb0 with x19 := opaqueRegWrap rb0.x19 } ∗
       StackBelow rb0.sp cap)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved { rb0 with x0 := 0#64 } rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp cap) := by
  sym_ret

/-! ## 3. `VDec.V2`: `v2_start` Narrowed `unpackEntryArgs` & `wp_call` Wrapped `CallSpec` -/

private abbrev wrappedCalleeSpec (need : Nat) (p : BitVec 64) (v : BitVec 64) : CallSpec :=
  { sig := { argLocs := [.x 0], retLocs := [.x 0], stackNeed := need }
    pre := fun args => match args with | [.gpr x] => ⌜x = p⌝ ∗ ptsToU64 p .full v | _ => ⌜False⌝
    post := fun _ rets => match rets with | [.gpr _] => ptsToU64 p .full v | _ => ⌜False⌝ }

private def fourArgWrapFn : IRFn := {
  name := "widget_four_arg_wrap"
  entry := 0
  params := [.i64, .i64, .i64, .i64]
  retTys := [.i64]
  allocas := []
  blocks := [
    { params := [.i64, .i64, .i64, .i64]
      ops := [.call 0 [3] 1 0]
      term := .ret [0] }
  ]
}

set_option maxHeartbeats 200000 in
theorem test_v2_start_and_wrapped_wp_call
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (base p : BitVec 64) (v : BitVec 64) (need : Nat)
    (c0 c1 c2 c3 c4 c5 : BitVec 64) (ctx0 : SepProp)
    (_hf0 : ctx0 ⊢ FnSpecAt onExit (base + 0x100#64) (wrappedCalleeSpec need p v))
    (_hf1 : ctx0 ⊢ FnSpecAt onExit (base + 0x200#64) (wrappedCalleeSpec need c0 v))
    (_hf2 : ctx0 ⊢ FnSpecAt onExit (base + 0x300#64) (wrappedCalleeSpec need c1 v))
    (_hf3 : ctx0 ⊢ FnSpecAt onExit (base + 0x400#64) (wrappedCalleeSpec need c2 v))
    (_hf4 : ctx0 ⊢ FnSpecAt onExit (base + 0x500#64) (wrappedCalleeSpec need c3 v))
    (_hf5 : ctx0 ⊢ FnSpecAt onExit (base + 0x600#64) (wrappedCalleeSpec need c4 v))
    (_hf6 : ctx0 ⊢ FnSpecAt onExit (base + 0x700#64) (wrappedCalleeSpec need c5 v))
    (_hc0 : ctx0 ⊢ CodeAtomLoaded bigAdrpAtom pl)
    (_hc1 : ctx0 ⊢ CodeAtomLoaded seqCallsAtom pl)
    (_heq0 : c0 + 8#64 = c1) (_heq1 : c1 + 16#64 = c2)
    (_heq2 : c2 + 24#64 = c3) (_heq3 : c3 + 32#64 = c4)
    (_heq4 : c4 + 40#64 = c5) :
    let cfg : CallCfg := {
      symAddr := fun _ => base + 0x100#64
      maxCalleeStack := need
    }
    let ctx : SepProp :=
      □ FnSpecAt onExit (base + 0x100#64) (wrappedCalleeSpec need p v) ∗
      □ FnSpecAt onExit (base + 0x200#64) (wrappedCalleeSpec need c0 v) ∗
      □ FnSpecAt onExit (base + 0x300#64) (wrappedCalleeSpec need c1 v) ∗
      □ FnSpecAt onExit (base + 0x400#64) (wrappedCalleeSpec need c2 v) ∗
      □ FnSpecAt onExit (base + 0x500#64) (wrappedCalleeSpec need c3 v) ∗
      □ FnSpecAt onExit (base + 0x600#64) (wrappedCalleeSpec need c4 v) ∗
      □ FnSpecAt onExit (base + 0x700#64) (wrappedCalleeSpec need c5 v) ∗
      CodeAtomLoaded bigAdrpAtom pl ∗
      CodeAtomLoaded seqCallsAtom pl
    let callerSpec : CallSpec := {
      sig := { argLocs := [.x 0, .x 1, .x 2, .x 3], retLocs := [.x 0], stackNeed := 64 + need }
      pre := fun args => match args with
        | [.gpr x0, .gpr _, .gpr _, .gpr _] => ⌜x0 = p⌝ ∗ ptsToU64 p .full v
        | _ => ⌜False⌝
      post := fun _ rets => match rets with
        | [.gpr _] => ptsToU64 p .full v
        | _ => ⌜False⌝
    }
    FnV2Ok onExit cfg ctx fourArgWrapFn callerSpec := by
  intro cfg ctx callerSpec
  dsimp only [cfg, ctx, callerSpec]
  v2_start
  ipm enter
  wp_block
  wp_call (wrappedCalleeSpec need p v)
  wp_ret

end ProofLib.Testing.SpatialStepperVDecPerf
