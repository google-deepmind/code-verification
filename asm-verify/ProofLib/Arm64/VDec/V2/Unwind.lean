/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import ProofLib.Arm64.ABI.V2.Unwind
public import ProofLib.Arm64.VDec.V2.WP
public import ProofLib.Arm64.VDec.V2.Sound
public import ProofLib.Arm64.VDec.V2.Tactics
public import ProofLib.Arm64.VDec.Lift.FnUnwindSound
public meta import ProofLib.Arm64.IPM
public meta import ProofLib.Arm64.VDec.V2.WP
public meta import ProofLib.Core.VDec.V2.TacticsGeneric
public meta import ProofLib.Arm64.VDec.V2.Tactics
import ProofLib.Core.VDec.V2.SoundGeneric
import ProofLib.Arm64.Sep.Tactics

/-!
# VDec V2 Dual-Exit Unwind Soundness & Tactic Registration (`VDec.V2.Unwind`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Design**:
  - Instantiates `V2Arch SepProp` as `arm64UnwindV2Arch` with `EnvCtx := AtomSep.ABI.V2.UnwindEnv`
    and `FnSpecAt := AtomSep.ABI.V2.UnwindFnSpecAt`, reusing `wpOpG`/`wpOpsG`/`wpTermG`/`wpBlockG`,
    `wpBlockG_soundW`, and `VDec.V2.TacticsGeneric` verbatim.
  - Defines `unwindWithAllocas` so non-tail callees in functions with local allocas carry
    `allocasUninit ab allocas 0 ∗ env.onUnwind pc'` on unwind (reducing definitionally to
    `env.onUnwind` when `allocas = []`), allowing `VDec.Lift.FnUnwindSound` to remerge the
    caller's frame and free the caller's stack on unwind.
  - Registers `arm64UnwindV2ArchOps` via `registerV2ArchOps` and overloads `v2_start` so
    `v2_start` / `wp_steps` / `wp_call` / `wp_tail_call` / `wp_branch` / `wp_switch` /
    `wp_nat_loop` / `wp_ret` work natively on `FnV2OkUnwind*` and `wpBlockUnwind` goals.
  - Exports `liftFn_sound_unwind` and decompiler wrappers concluding
    `ctx ⊢ UnwindFnSpecAt env (pl.atomAddr atom.id) spec`.
-/

public section

set_option autoImplicit false

namespace VDec.V2

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open VDec.IR VDec.Lift

/-! ## 1. Unwind `V2Arch`, `wp*Unwind` Abbreviations, & `FnV2OkUnwind` -/

/-- AArch64 dual-exit unwind `V2Arch` instance backed by `UnwindEnv` and `UnwindFnSpecAt`. -/
@[expose, reducible] def arm64UnwindV2Arch : V2Arch SepProp where
  logic             := instIpmLogicAtomSep
  EnvCtx            := AtomSep.ABI.V2.UnwindEnv
  CallSig           := CallSig
  CallCfg           := CallCfg
  FnSpecAt          := AtomSep.ABI.V2.UnwindFnSpecAt
  symAddr           := CallCfg.symAddr
  retCount          := CallCfg.retCount
  vretCount         := CallCfg.vretCount
  sigRetCount       := fun sig => sig.retLocs.length
  symRetCount       := CallCfg.symRetCount
  symSimdSig        := CallCfg.symSimdSig
  checkCall         := fun cfg sym? nIrArgs retCount sig isSret nSimdArgs nSimdRets =>
    cfg.checkCall sym? nIrArgs retCount sig isSret nSimdArgs nSimdRets
  checkTailCall     := fun cfg sym nIrArgs retCount sig nSimdArgs nSimdRets =>
    cfg.checkTailCall sym nIrArgs retCount sig nSimdArgs nSimdRets
  checkCall_to_tail := fun _ _ _ _ _ _ _ h => CallCfg.checkTailCall_of_checkCall h
  argsMatchSig      := ArgsMatchSig
  allocaBaseOk      := AllocaBaseBoundsOk
  allocasUninit     := allocasUninit
  exclFuel          := AtomSep.exclFuel
  ptsTo_to_uninit   := AtomSep.ptsTo_uninit_of_full

/-- AArch64 unwind `wpOp` specialization of `wpOpG`. -/
abbrev wpOpUnwind (env : UnwindEnv) (cfg : CallCfg)
    (allocaBase : AllocaId → BitVec 64) (op : Op) (irEnv : List Val)
    (k : List Val → SepProp) : SepProp :=
  wpOpG arm64UnwindV2Arch env cfg allocaBase op irEnv k

/-- AArch64 unwind `wpOps` specialization of `wpOpsG`. -/
abbrev wpOpsUnwind (env : UnwindEnv) (cfg : CallCfg)
    (allocaBase : AllocaId → BitVec 64) (ops : List Op) (irEnv : List Val)
    (k : List Val → SepProp) : SepProp :=
  wpOpsG arm64UnwindV2Arch env cfg allocaBase ops irEnv k

/-- AArch64 unwind `wpTerm` specialization of `wpTermG`. -/
abbrev wpTermUnwind (env : UnwindEnv) (cfg : CallCfg)
    (onJump : BlockId → List Val → SepProp)
    (onRet : List Val → SepProp)
    (t : Term) (irEnv : List Val)
    (allocas : List Nat := [])
    (allocaBase : AllocaId → BitVec 64 := fun _ => 0#64)
    (onTailRet : List Val → SepProp := onRet) : SepProp :=
  wpTermG arm64UnwindV2Arch env cfg onJump onRet t irEnv allocas allocaBase onTailRet

/-- AArch64 unwind `wpBlock` specialization of `wpBlockG`. -/
abbrev wpBlockUnwind (env : UnwindEnv) (cfg : CallCfg)
    (fn : IRFn) (allocaBase : AllocaId → BitVec 64)
    (post : List Val → SepProp) (bid : BlockId) (args : List Val)
    (tailPost : List Val → SepProp := post) : SepProp :=
  wpBlockG arm64UnwindV2Arch env cfg fn allocaBase post bid args tailPost

/-- Unwind postcondition threaded through callees inside a function with local `allocas`:
    reduces definitionally to `onUnwind` when `allocas = []`, and bundles the caller's
    `allocasUninit` so the lifter's frame-remerge step can reclaim the caller's stack frame. -/
@[expose, reducible] def unwindWithAllocas (allocas : List Nat)
    (ab : AllocaId → BitVec 64) (onUnwind : BitVec 64 → SepProp) : BitVec 64 → SepProp :=
  match allocas with
  | [] => onUnwind
  | _ :: _ => fun pc' => allocasUninit ab allocas 0 ∗ onUnwind pc'

/-- Unwind environment threaded through callees inside a function with local `allocas`:
    reduces syntactically to `env` when `allocas = []`, and updates `env.onUnwind` via
    `unwindWithAllocas` otherwise. -/
@[expose, reducible] def unwindEnvWithAllocas (allocas : List Nat)
    (ab : AllocaId → BitVec 64) (env : UnwindEnv) : UnwindEnv :=
  match allocas with
  | [] => env
  | _ :: _ => { env with onUnwind := unwindWithAllocas allocas ab env.onUnwind }

private theorem unwindEnvWithAllocas_onExit (allocas : List Nat)
    (ab : AllocaId → BitVec 64) (env : UnwindEnv) :
    (unwindEnvWithAllocas allocas ab env).onExit = env.onExit := by
  cases allocas <;> rfl

/-- Parameterized AArch64 whole-function dual-exit unwind V2 correctness predicate with an
    explicit alloca-base invariant `allocaInv`.

    **Tail-call note when `fn.allocas ≠ []`:** `wpBlockUnwind` threads
    `unwindEnvWithAllocas fn.allocas allocaBase env` uniformly through `V2Arch.FnSpecAt`.
    - When `fn.allocas = []`, `unwindEnvWithAllocas` reduces definitionally to `env`, so direct
      calls, indirect calls, `callNoRet`, and both direct and indirect tail calls all use `env`.
    - When `fn.allocas ≠ []`, non-tail calls (`BL`, `BLR`, `callNoRet`) reclaim local allocas via
      `UnwindFnSpecAt.frame` + `UnwindFnSpecAt.mono_unwind_bupd` (`ptsTo_uninit_of_full`), and
      non-unwinding tail calls coerce cleanly via `UnwindFnSpecAt.of_fnSpecAt`. However, unwinding
      `.tailCall`/`.tailCallIndirect` terminators cannot be discharged under `FnV2OkUnwindWith`
      when `fn.allocas ≠ []` because `wpTermBodyG` consumes `allocasUninit` before tail-calling
      while `V2Arch` shares one `FnSpecAt` hook; for that case, use
      `VDec.Lift.liftFnAtom_unwind_sound_tail_gotAt_sp_on` (separate `callUnwind`/`tailUnwind`
      in `CalleeAbiEnvUnwindTailSpOn`) or ProofLib V4 `lowerSoundUnwindWith`. -/
@[expose] def FnV2OkUnwindWith (allocaInv : (AllocaId → BitVec 64) → Prop)
    (env : UnwindEnv) (cfg : CallCfg)
    (ctx : SepProp) (fn : IRFn) (spec : CallSpec) : Prop :=
  ∀ (allocaBase : AllocaId → BitVec 64) (args : List Val),
    allocaInv allocaBase →
    ArgsMatchSig spec.sig args →
    (ctx ∗ (spec.pre (abiValsOfVals args) ∗ allocasUninit allocaBase fn.allocas 0)) ⊢
      wpBlockUnwind (unwindEnvWithAllocas fn.allocas allocaBase env)
        cfg fn allocaBase
        (fun retVals => spec.post (abiValsOfVals args) (abiValsOfVals retVals) ∗
          allocasUninit allocaBase fn.allocas 0)
        fn.entry args
        (tailPost := fun rv => spec.post (abiValsOfVals args) (abiValsOfVals rv))

/-- Whole-function AArch64 unwind V2 correctness assuming `AllocaBaseBoundsMod16Ok`. -/
abbrev FnV2OkUnwindMod16 (allocaOffs : List Nat) (env : UnwindEnv) (cfg : CallCfg)
    (ctx : SepProp) (fn : IRFn) (spec : CallSpec) : Prop :=
  FnV2OkUnwindWith (AllocaBaseBoundsMod16Ok fn.allocas allocaOffs) env cfg ctx fn spec

/-- Whole-function AArch64 unwind V2 correctness assuming `AllocaBaseBoundsOk`. -/
@[expose] def FnV2OkUnwind (env : UnwindEnv) (cfg : CallCfg)
    (ctx : SepProp) (fn : IRFn) (spec : CallSpec) : Prop :=
  FnV2OkUnwindWith (AllocaBaseBoundsOk fn.allocas) env cfg ctx fn spec

/-! ## 2. `V2WorldBridge`, Unwind `CalleeEnv`, & `wpBlockUnwind_sound` -/

/-- `V2WorldBridge` linking `arm64UnwindV2Arch` to `arm64VDecWorld`. -/
instance instV2WorldBridgeArm64Unwind : V2WorldBridge arm64VDecWorld arm64UnwindV2Arch where
  entails_eq       := rfl
  emp_eq           := rfl
  pure_eq          := rfl
  sepConj_eq       := rfl
  sepExists_eq     := fun _ => rfl
  bupd_eq          := rfl
  ptsTo_eq         := rfl
  ptsToUninit_eq   := rfl
  exclFuel_eq      := rfl
  allocasUninit_eq := fun ab allocas idx => (allocasUninitW_arm64_eq ab allocas idx).symm

/-- Canonical `IRCallSpec` wrapper for a direct unwind V2 `CallSpec` at `target`. -/
@[expose] def v2UnwindIrSpec (env : UnwindEnv) (target : BitVec 64)
    (spec : CallSpec) (vargCount vretCount : Nat := 0) : IRCallSpec where
  pre argVals := UnwindFnSpecAt env target spec ∗ spec.pre (abiValsOfVals argVals)
  post argVals retVals := spec.post (abiValsOfVals argVals) (abiValsOfVals retVals)
  vargCount := vargCount
  vretCount := vretCount

/-- Canonical `IRCallSpec` wrapper for an indirect unwind V2 `CallSpec` at `target`. -/
@[expose] def v2UnwindIrSpecAddr (env : UnwindEnv) (target : BitVec 64)
    (acIr rc : Nat) (spec : CallSpec) (isSret : Bool := false)
    (vac vrc : Nat := 0) : IRCallSpec where
  pre argVals :=
    ⌜argVals.length = acIr ∧ callVArgsValid acIr vac argVals⌝ ∗
    UnwindFnSpecAt env target spec ∗ spec.pre (abiValsOfVals argVals)
  post argVals retVals := v2CallPostAddr spec acIr rc argVals retVals vac vrc
  isSret := isSret
  vargCount := vac
  vretCount := vrc

/-- Universal unwind V2 `CalleeEnv` backed by `UnwindFnSpecAt` in the caller's state. -/
@[expose] def v2UnwindCalleeEnv (env : UnwindEnv) (cfg : CallCfg) : CalleeEnv where
  symAddr := cfg.symAddr
  hasCall symId irSpec :=
    ∃ (spec : CallSpec) (argCount retCount : Nat),
      (match cfg.symSig? symId with | some p => p = (argCount, retCount) | none => True) ∧
      spec.sig.fitsCall (cfg.sretSyms.contains symId) argCount retCount
        cfg.maxCalleeStack cfg.flavor (cfg.symSimdSig symId).1 (cfg.symSimdSig symId).2 = true ∧
      irSpec = v2UnwindIrSpec env (cfg.symAddr symId) spec
        (cfg.symSimdSig symId).1 (cfg.symSimdSig symId).2
  hasCallAddr target irSpec :=
    ∃ (spec : CallSpec) (isSret : Bool) (nGprArgs retCount vargCount vretCount : Nat),
      spec.sig.fitsCall isSret nGprArgs retCount cfg.maxCalleeStack cfg.flavor
        vargCount vretCount = true ∧
      irSpec = v2UnwindIrSpecAddr env target
        ((if isSret then nGprArgs + 1 else nGprArgs) + vargCount) retCount spec
        isSret vargCount vretCount
  hasTailCall symId irSpec :=
    ∃ (spec : CallSpec) (argCount retCount : Nat),
      (match cfg.symSig? symId with | some p => p = (argCount, retCount) | none => True) ∧
      spec.sig.fitsCall (cfg.sretSyms.contains symId) argCount retCount
        (max cfg.maxCalleeStack cfg.maxTailStack) cfg.flavor
        (cfg.symSimdSig symId).1 (cfg.symSimdSig symId).2 = true ∧
      irSpec = v2UnwindIrSpec env (cfg.symAddr symId) spec
        (cfg.symSimdSig symId).1 (cfg.symSimdSig symId).2
  hasCall_to_tail := fun symId irSpec ⟨spec, ac, rc, hsig, hfits, hir⟩ => by
    refine ⟨spec, ac, rc, hsig, ?_, hir⟩
    unfold CallSig.fitsCall at hfits ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfits ⊢
    exact ⟨⟨hfits.1.1, Nat.le_trans hfits.1.2 (Nat.le_max_left _ _)⟩, hfits.2⟩

private theorem checkCall_hasCall_unwind {env : UnwindEnv} {cfg : CallCfg}
    {sym : SymId} {nIrArgs retCount vretCount : Nat} {spec : CallSpec}
    (hchk : cfg.checkCall (some sym) nIrArgs retCount spec.sig false
      (cfg.symSimdSig sym).1 vretCount = true) :
    (v2UnwindCalleeEnv env cfg).hasCall sym
      (v2UnwindIrSpec env (cfg.symAddr sym) spec (cfg.symSimdSig sym).1 vretCount) := by
  unfold CallCfg.checkCall at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨_, _⟩, hvretEq⟩, hsymSig⟩, hfits⟩
  let sretOff := if cfg.sretSyms.contains sym then 1 else 0
  let nGprArgs := nIrArgs - sretOff - (cfg.symSimdSig sym).1
  refine ⟨spec, nGprArgs, retCount, ?_, hfits, ?_⟩
  · cases hss : cfg.symSig? sym with
    | none => trivial
    | some p =>
      simp only [symSigMatches, hss, Bool.and_eq_true, beq_iff_eq] at hsymSig
      exact Prod.ext hsymSig.1 hsymSig.2
  · simp [hvretEq]

private theorem checkTailCall_hasTailCall_unwind {env : UnwindEnv} {cfg : CallCfg}
    {sym : SymId} {nIrArgs retCount vretCount : Nat} {spec : CallSpec}
    (hchk : cfg.checkTailCall sym nIrArgs retCount spec.sig (cfg.symSimdSig sym).1 vretCount = true) :
    (v2UnwindCalleeEnv env cfg).hasTailCall sym
      (v2UnwindIrSpec env (cfg.symAddr sym) spec (cfg.symSimdSig sym).1 vretCount) := by
  unfold CallCfg.checkTailCall at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨_, _⟩, hvretEq⟩, hsymSig⟩, hfits⟩
  let sretOff := if cfg.sretSyms.contains sym then 1 else 0
  let nGprArgs := nIrArgs - sretOff - (cfg.symSimdSig sym).1
  refine ⟨spec, nGprArgs, retCount, ?_, hfits, ?_⟩
  · cases hss : cfg.symSig? sym with
    | none => trivial
    | some p =>
      simp only [symSigMatches, hss, Bool.and_eq_true, beq_iff_eq] at hsymSig
      exact Prod.ext hsymSig.1 hsymSig.2
  · simp [hvretEq]

private theorem checkCall_hasCallAddr_unwind {env : UnwindEnv} {cfg : CallCfg}
    {target : BitVec 64} {nIrArgs retCount vargCount vretCount : Nat}
    {spec : CallSpec} {isSret : Bool}
    (hchk : cfg.checkCall none nIrArgs retCount spec.sig isSret vargCount vretCount = true) :
    (v2UnwindCalleeEnv env cfg).hasCallAddr target
      (v2UnwindIrSpecAddr env target nIrArgs retCount spec isSret vargCount vretCount) := by
  unfold CallCfg.checkCall at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨hle, hfits⟩
  let sretOff := if isSret then 1 else 0
  let nGprArgs := nIrArgs - sretOff - vargCount
  refine ⟨spec, isSret, nGprArgs, retCount, vargCount, vretCount, hfits, ?_⟩
  have hlen : (if isSret then nGprArgs + 1 else nGprArgs) + vargCount = nIrArgs := by
    cases isSret <;> simp only [sretOff, nGprArgs, ↓reduceIte, Bool.false_eq_true] at hle ⊢ <;> omega
  rw [hlen]

private theorem v2UnwindCalleeEnvG_to_arm64 {env : UnwindEnv} {cfg : CallCfg} :
    (∀ sym s, (v2CalleeEnvG arm64UnwindV2Arch env cfg).hasCall sym s →
      (v2UnwindCalleeEnv env cfg).toW.hasCall sym s) ∧
    (∀ tgt s, (v2CalleeEnvG arm64UnwindV2Arch env cfg).hasCallAddr tgt s →
      (v2UnwindCalleeEnv env cfg).toW.hasCallAddr tgt s) ∧
    (∀ sym s, (v2CalleeEnvG arm64UnwindV2Arch env cfg).hasTailCall sym s →
      (v2UnwindCalleeEnv env cfg).toW.hasTailCall sym s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro sym s ⟨spec, nIrArgs, retCount, vretCount, hchk, hs⟩
    subst hs
    exact checkCall_hasCall_unwind (env := env) (cfg := cfg) (sym := sym)
      (nIrArgs := nIrArgs) (retCount := retCount) (vretCount := vretCount) (spec := spec) hchk
  · intro tgt s ⟨spec, isSret, nIrArgs, retCount, vargCount, vretCount, hchk, hs⟩
    subst hs
    exact checkCall_hasCallAddr_unwind (env := env) (cfg := cfg) (target := tgt)
      (nIrArgs := nIrArgs) (retCount := retCount) (vargCount := vargCount)
      (vretCount := vretCount) (spec := spec) (isSret := isSret) hchk
  · intro sym s ⟨spec, nIrArgs, retCount, vretCount, hchk, hs⟩
    subst hs
    exact checkTailCall_hasTailCall_unwind (env := env) (cfg := cfg) (sym := sym)
      (nIrArgs := nIrArgs) (retCount := retCount) (vretCount := vretCount) (spec := spec) hchk

/-- Lift any unwind V2 `wpOpsUnwind` derivation into `VDec.IR.wpOps` for any structurally-closed
    continuation `K`. -/
theorem wpOpsUnwind_sound {env : UnwindEnv} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {ops : List Op} {irEnv : List Val} {P : SepProp}
    {K : List Val → SepProp → Prop}
    {K2 : List Val → SepProp}
    (hconseq : ∀ {env' A B}, (A ⊢ B) → K env' B → K env' A)
    (hbupd : ∀ {env' A}, K env' A → K env' (|==> A))
    (hpure : ∀ {env'} {φ : Prop} {A}, (φ → K env' A) → K env' (⌜φ⌝ ∗ A))
    (hex : ∀ {env'} {f : SepProp → SepProp}, (∀ x, K env' (f x)) → K env' (∃ₛ x, f x))
    (huninit : ∀ (env' : List Val) (addr : BitVec 64) (len : Nat) (R : SepProp),
      (∀ bs : List (BitVec 8), bs.length = len → K env' (ptsTo addr .full bs ∗ R)) →
      K env' (ptsToUninit addr len ∗ R))
    (hcont : ∀ env' P', (P' ⊢ K2 env') → K env' P')
    (hwp : P ⊢ wpOpsUnwind env cfg allocaBase ops irEnv K2) :
    VDec.IR.wpOps (v2UnwindCalleeEnv env cfg) allocaBase ops irEnv P K := by
  have hw := wpOpsG_soundW (W := arm64VDecWorld) (A := arm64UnwindV2Arch) (envCtx := env) (cfg := cfg) (K := K)
    hconseq hbupd hpure hex (fun env' addr len R h => huninit env' addr len R h) hcont hwp
  have hmono := wpOpsW_mono_callees (c1 := v2CalleeEnvG (W := arm64VDecWorld) arm64UnwindV2Arch env cfg)
    (c2 := (v2UnwindCalleeEnv env cfg).toW) rfl
    v2UnwindCalleeEnvG_to_arm64.1 v2UnwindCalleeEnvG_to_arm64.2.1 hw
  exact wpOps_of_W hmono

/-- Lift any unwind V2 `wpBlockUnwind` derivation directly into `VDec.IR.IRReaches`. -/
theorem wpBlockUnwind_sound {env : UnwindEnv} {cfg : CallCfg}
    {fn : IRFn} {allocaBase : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp} {bid : BlockId} {args : List Val} {P : SepProp}
    (h : P ⊢ wpBlockUnwind env cfg fn allocaBase post bid args tailPost) :
    VDec.IR.IRReaches fn (v2UnwindCalleeEnv env cfg) allocaBase
      (fun rv => if fn.allocas.isEmpty then (if cfg.validRets rv then post rv else ∃ₛ R : SepProp, R) else post rv)
      bid args P
      (fun rv => if cfg.validRets rv then tailPost rv else ∃ₛ R : SepProp, R) := by
  have hw := wpBlockG_soundW (W := arm64VDecWorld) (A := arm64UnwindV2Arch) (envCtx := env) (cfg := cfg) h
  have hmono := irReachesCoreW_mono_callees (c1 := v2CalleeEnvG (W := arm64VDecWorld) arm64UnwindV2Arch env cfg)
    (c2 := (v2UnwindCalleeEnv env cfg).toW) rfl
    v2UnwindCalleeEnvG_to_arm64.1 v2UnwindCalleeEnvG_to_arm64.2.1 v2UnwindCalleeEnvG_to_arm64.2.2 hw
  exact irReaches_of_W hmono

/-! ## 3. Universal Unwind Callee & Entry/Exit ABI Bridges -/

private theorem valsMatchCallArgs_eq_read' {rb : MachineRegs} {n : Nat} {vs : List Val}
    (hle : n ≤ 8) (h : valsMatchCallArgs rb 0 n vs) :
    abiValsOfVals vs = (RegLoc.gprs n).map (RegLoc.read rb) := by
  have aux : ∀ (i m : Nat) (ws : List Val), i + m ≤ 8 → valsMatchCallArgs rb i m ws →
      abiValsOfVals ws = (((List.finRange 8).drop i).take m).map (fun j => RegLoc.read rb (.x j)) := by
    intro i m
    induction m generalizing i with
    | zero => intro ws _ hw; cases ws <;> simp [valsMatchCallArgs] at hw ⊢
    | succ m ih =>
      intro ws him hw
      rcases ws with _ | ⟨w0, ws'⟩
      · cases hw
      · cases w0 with
        | i32 _ | v128 _ | flags _ => cases hw
        | i64 v0 =>
          rcases hw with ⟨hv0, hrest⟩
          have hi8 : i < 8 := by omega
          have hdrop : (List.finRange 8).drop i = ⟨i, hi8⟩ :: (List.finRange 8).drop (i + 1) := by
            have h0 := List.drop_eq_getElem_cons (l := List.finRange 8) (i := i) (by simp [hi8])
            simpa [List.getElem_finRange] using h0
          rw [hdrop, List.take_succ_cons, List.map_cons, abiValsOfVals_cons, abiValOfVal]
          have hreg : rb.readReg64 (.gpr (BitVec.ofNat 5 i)) = readGpr8 rb ⟨i, hi8⟩ := by
            match i, hi8 with
            | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
          rw [← hv0, hreg]
          exact congrArg (fun xs => AbiVal.gpr (readGpr8 rb ⟨i, hi8⟩) :: xs)
            (ih (i + 1) ws' (by omega) hrest)
  simpa [RegLoc.gprs, Function.comp_def] using aux 0 n vs (by simpa using hle) h

private theorem valsMatchCallArgsBy_eq_read' {isSret : Bool} {rb : MachineRegs}
    {argCount : Nat} {vs : List Val}
    (hle : argCount ≤ 8) (h : valsMatchCallArgsBy isSret rb argCount vs) :
    abiValsOfVals vs =
      (if isSret then .sret :: RegLoc.gprs argCount else RegLoc.gprs argCount).map (RegLoc.read rb) := by
  cases isSret with
  | false =>
    simp only [valsMatchCallArgsBy, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact valsMatchCallArgs_eq_read' hle h
  | true =>
    simp only [valsMatchCallArgsBy, ↓reduceIte, valsMatchCallArgsSret] at h ⊢
    rcases h with ⟨rest, rfl, hrest⟩
    simp only [abiValOfVal, List.map_cons, RegLoc.read]
    congr 1; exact valsMatchCallArgs_eq_read' hle hrest

private theorem valsMatchCallVArgs_eq_read' {rb : MachineRegs} {n : Nat} {vs : List Val}
    (hle : n ≤ 8) (h : valsMatchCallVArgs rb 0 n vs) :
    abiValsOfVals vs = (RegLoc.simds n).map (RegLoc.read rb) := by
  have aux : ∀ (i m : Nat) (ws : List Val), i + m ≤ 8 → valsMatchCallVArgs rb i m ws →
      abiValsOfVals ws = (((List.finRange 8).drop i).take m).map (fun j => RegLoc.read rb (.v j)) := by
    intro i m
    induction m generalizing i with
    | zero => intro ws _ hw; cases ws <;> simp [valsMatchCallVArgs] at hw ⊢
    | succ m ih =>
      intro ws him hw
      rcases ws with _ | ⟨w0, ws'⟩
      · cases hw
      · cases w0 with
        | i32 _ | i64 _ | flags _ => cases hw
        | v128 q0 =>
          rcases hw with ⟨hq0, hrest⟩
          have hi8 : i < 8 := by omega
          have hdrop : (List.finRange 8).drop i = ⟨i, hi8⟩ :: (List.finRange 8).drop (i + 1) := by
            have h0 := List.drop_eq_getElem_cons (l := List.finRange 8) (i := i) (by simp [hi8])
            simpa [List.getElem_finRange] using h0
          rw [hdrop, List.take_succ_cons, List.map_cons, abiValsOfVals_cons, abiValOfVal]
          have hreg : rb.readVReg128 (BitVec.ofNat 5 i) = readSimd8 rb ⟨i, hi8⟩ := by
            match i, hi8 with
            | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
          rw [← hq0, hreg]
          exact congrArg (fun xs => AbiVal.simd (readSimd8 rb ⟨i, hi8⟩) :: xs)
            (ih (i + 1) ws' (by omega) hrest)
  simpa [RegLoc.simds, Function.comp_def] using aux 0 n vs (by simpa using hle) h

private theorem valsMatchCallArgsAll_eq_read' {isSret : Bool} {rb : MachineRegs}
    {argCount vargCount : Nat} {vs : List Val}
    (hleG : argCount ≤ 8) (hleV : vargCount ≤ 8)
    (h : valsMatchCallArgsAll isSret rb argCount vargCount vs) :
    abiValsOfVals vs =
      ((if isSret then .sret :: RegLoc.gprs argCount else RegLoc.gprs argCount) ++
        RegLoc.simds vargCount).map (RegLoc.read rb) := by
  cases vargCount with
  | zero =>
    have hsim0 : RegLoc.simds 0 = [] := rfl
    rw [hsim0, List.append_nil]; exact valsMatchCallArgsBy_eq_read' hleG h
  | succ vac' =>
    rcases h with ⟨gprVals, vVals, rfl, hgpr, hvec⟩
    simp only [abiValsOfVals, List.map_append]
    rw [← show abiValsOfVals gprVals = gprVals.map abiValOfVal from rfl,
        ← show abiValsOfVals vVals = vVals.map abiValOfVal from rfl,
        valsMatchCallArgsBy_eq_read' hleG hgpr, valsMatchCallVArgs_eq_read' hleV hvec]

private theorem readCallRetVals_eq_read' {rb' : MachineRegs} {retCount : Nat}
    (hle : retCount ≤ 2) :
    abiValsOfVals (readCallRetVals rb' retCount) = (RegLoc.gprs retCount).map (RegLoc.read rb') := by
  match retCount, hle with
  | 0, _ | 1, _ | 2, _ => rfl

private theorem readCallVRetValsAux_eq_read' {rb' : MachineRegs} :
    ∀ (i m : Nat), i + m ≤ 8 →
      abiValsOfVals (readCallVRetValsAux rb' i m) =
        (((List.finRange 8).drop i).take m).map (fun j => RegLoc.read rb' (.v j))
  | _, 0, _ => by simp [readCallVRetValsAux]
  | i, m + 1, him => by
    have hi8 : i < 8 := by omega
    have hdrop : (List.finRange 8).drop i = ⟨i, hi8⟩ :: (List.finRange 8).drop (i + 1) := by
      have h0 := List.drop_eq_getElem_cons (l := List.finRange 8) (i := i) (by simp [hi8])
      simpa [List.getElem_finRange] using h0
    rw [hdrop, List.take_succ_cons, List.map_cons, readCallVRetValsAux, abiValsOfVals_cons, abiValOfVal]
    have hreg : rb'.readVReg128 (BitVec.ofNat 5 i) = readSimd8 rb' ⟨i, hi8⟩ := by
      match i, hi8 with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    rw [hreg]
    exact congrArg (fun xs => AbiVal.simd (readSimd8 rb' ⟨i, hi8⟩) :: xs)
      (readCallVRetValsAux_eq_read' (i + 1) m (by omega))

private theorem readCallRetValsAll_eq_read' {rb' : MachineRegs} {retCount vretCount : Nat}
    (hleG : retCount ≤ 2) (hleV : vretCount ≤ 8) :
    abiValsOfVals (readCallRetValsAll rb' retCount vretCount) =
      (RegLoc.gprs retCount ++ RegLoc.simds vretCount).map (RegLoc.read rb') := by
  cases vretCount with
  | zero =>
    have hsim0 : RegLoc.simds 0 = [] := rfl
    rw [hsim0, List.append_nil]; exact readCallRetVals_eq_read' hleG
  | succ vrc' =>
    simp only [readCallRetValsAll, abiValsOfVals, List.map_append]
    rw [← show abiValsOfVals (readCallRetVals rb' retCount) = (readCallRetVals rb' retCount).map abiValOfVal from rfl,
        ← show abiValsOfVals (readCallVRetValsAux rb' 0 (vrc' + 1)) = (readCallVRetValsAux rb' 0 (vrc' + 1)).map abiValOfVal from rfl,
        readCallRetVals_eq_read' hleG]
    congr 1
    simpa [RegLoc.simds, Function.comp_def] using
      readCallVRetValsAux_eq_read' (rb' := rb') 0 (vrc' + 1) (by simpa using hleV)

private theorem unwindFnSpecAt_conseq_target {env : UnwindEnv}
    {pl : LinkPlacement} {atom : CodeAtom} {r : RelocSite} {ctx : SepProp} [SepPersistent ctx]
    {targetAddr : BitVec 64} {spec : CallSpec}
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hmem : r ∈ atom.relocs) (hkind : r.kind = .call26 ∨ r.kind = .jump26)
    (htgt : targetAddr = pl.resolveTarget r.target r.addend) :
    UnwindAbiCallOk env.onExit env.onUnwind (pl.callTargetAddend atom.id r.offset r.target r.addend) ctx
      { stackNeed := spec.sig.stackNeed
        pre  := fun rb => UnwindFnSpecAt env targetAddr spec ∗ spec.pre (spec.sig.readArgs rb)
        post := fun rb rb' => spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb') }
      spec.sig.flavor := by
  have hbase := unwindAbiCallOk_self_unwindFnSpecAt env
    (pl.callTargetAddend atom.id r.offset r.target r.addend) ctx spec
  intro rb cap hsp hcap
  refine Reaches.mono_pre ?_ (hbase rb cap hsp hcap)
  have hctx_dup : ctx ⊢ (ctx ∗ AtomVeneersLoaded atom pl) := by
    have hp : ctx ⊢ □ ctx := Entails.of_eq (pers_eq_self ctx).symm
    have hdup : ctx ⊢ (ctx ∗ ctx) := by
      refine Entails.trans hp (Entails.trans (Entails.of_eq (pers_dup_box _)) ?_)
      exact sepConj_mono (Entails.of_eq (pers_eq_self ctx)) (Entails.of_eq (pers_eq_self ctx))
    exact Entails.trans hdup (sepConj_mono_right _ hven)
  have hstep1 :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (UnwindFnSpecAt env targetAddr spec ∗ spec.pre (spec.sig.readArgs rb))) ⊢
      ((ctx ∗ AtomVeneersLoaded atom pl) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (UnwindFnSpecAt env targetAddr spec ∗ spec.pre (spec.sig.readArgs rb))) :=
    sepConj_mono_left _ hctx_dup
  refine Entails.trans hstep1 ?_
  have hrearr1 :
      ((ctx ∗ AtomVeneersLoaded atom pl) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (UnwindFnSpecAt env targetAddr spec ∗ spec.pre (spec.sig.readArgs rb))) =
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ((AtomVeneersLoaded atom pl ∗ UnwindFnSpecAt env targetAddr spec) ∗
          spec.pre (spec.sig.readArgs rb))) := by sep_perm
  rw [hrearr1, htgt]
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_left _ (atomVeneersLoaded_unwindCallTargetAddend hmem hkind))))

private theorem fitsCall_unpack' {sig : CallSig} {isSret : Bool}
    {argCount retCount maxStack : Nat} {flavor : AbiFlavor}
    {vargCount vretCount : Nat}
    (h : sig.fitsCall isSret argCount retCount maxStack flavor vargCount vretCount = true) :
    argCount ≤ 8 ∧ vargCount ≤ 8 ∧ retCount ≤ 2 ∧ vretCount ≤ 8 ∧
    sig.argLocs =
      (if isSret then .sret :: RegLoc.gprs argCount else RegLoc.gprs argCount) ++
        RegLoc.simds vargCount ∧
    sig.retLocs = RegLoc.gprs retCount ++ RegLoc.simds vretCount ∧
    sig.stackNeed ≤ maxStack ∧
    sig.flavor = flavor := by
  unfold CallSig.fitsCall at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
  have hflav : sig.flavor = flavor :=
    ((by intro a b h; cases a <;> cases b <;> first | rfl | cases h) :
      ∀ a b : AbiFlavor, (a == b) = true → a = b) sig.flavor flavor h8
  exact ⟨h1, h2, h3, h4, h5, h6, h7, hflav⟩

/-- Prove `CalleeAbiEnvUnwindTailSpOn` unconditionally for `v2UnwindCalleeEnv` when `ctx` carries
    `AtomVeneersLoaded atom pl` and `m.symSigs` contains no undefined weak targets. -/
theorem v2UnwindCalleeEnv_calleeAbiEnvUnwindTailSpOn {env : UnwindEnv}
    {atom : CodeAtom} {m : FnMachCFG} {hints : FnHints} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mcs : Nat} {flavor : AbiFlavor}
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hweak : ∀ p ∈ m.symSigs, pl.isUndefWeakTarget p.1 = false) :
    ∀ (sp0 : BitVec 64),
      CalleeAbiEnvUnwindTailSpOn env.onExit env.onUnwind env.onUnwind atom pl ctx mcs
        (hints.layout.frameSize + mcs)
        (sp0 - BitVec.ofNat 64 hints.layout.frameSize) sp0
        m.symSigs (v2UnwindCalleeEnv env (CallCfg.ofFn pl m hints mcs flavor))
        (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs := by
  intro sp0
  let cfg := CallCfg.ofFn pl m hints mcs flavor
  refine {
    call26_ok := ?_
    jump26_ok := ?_
    symAddr_ok := ?_
    selfCall_ok := ?_
    selfTailCall_ok := ?_
  }
  · intro off symId sigTarget target addend argCount retCount irSpec
      _ hhas hsig heff hva hr _ _
    rcases hr with ⟨r, hreloc, hrkind, hradd, hrtgt⟩
    rcases hhas with ⟨spec, ac, rc, hcfgSig, hfits, hirEq⟩
    have hcfgSome : cfg.symSig? symId = some (argCount, retCount) := by
      simp [cfg, CallCfg.ofFn, symSigOfSigs, hsig]
    rw [hcfgSome] at hcfgSig; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcfgSig
    obtain ⟨hleA, hleVA, hleR, hleVR, hargLocs, hretLocs, hstack, hflav⟩ := fitsCall_unpack' hfits
    have hrel_pair := relocSiteAt_some hreloc
    have hmem : r ∈ atom.relocs := hrel_pair.1
    have hroff : r.offset = off := hrel_pair.2
    have htgtAddr : cfg.symAddr symId = pl.resolveTarget r.target r.addend := by
      simp only [cfg, CallCfg.ofFn, symAddrOfSigs, hsig]
      rw [← heff, hrtgt, hradd, ← resolveTarget_eq_targetBase_effectiveCallTarget pl hva]
    have hndef_sig : pl.isUndefWeakTarget sigTarget = false := hweak _ (List.mem_of_getElem? hsig)
    refine ⟨?_, ?_⟩
    · cases target with
      | atom _ _ => rfl
      | sym _ _ => simp only [effectiveCallTarget] at heff; rw [heff]; exact hndef_sig
    · refine ⟨{
        stackNeed := spec.sig.stackNeed
        pre  := fun rb => UnwindFnSpecAt env (cfg.symAddr symId) spec ∗ spec.pre (spec.sig.readArgs rb)
        post := fun rb rb' => spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb') },
        ⟨fun rb w => by simp, fun rb rb' w => by simp⟩,
        by simpa [cfg, CallCfg.ofFn, Nat.max_eq_right (Nat.le_add_left mcs hints.layout.frameSize)] using hstack,
        ?_, ?_, ?_⟩
      · have hok := unwindFnSpecAt_conseq_target (env := env) (spec := spec)
          hven hmem (Or.inl hrkind) htgtAddr
        rw [hflav, hrtgt, hradd, hroff] at hok; exact hok
      · intro rb argVals _ hvm
        rw [hirEq, v2UnwindIrSpec]; dsimp only
        have heqArgs := valsMatchCallArgsAll_eq_read' hleA hleVA hvm
        have hrArgs : spec.sig.readArgs rb =
            ((if m.sretSyms.contains symId then .sret :: RegLoc.gprs argCount else RegLoc.gprs argCount) ++
              RegLoc.simds (symSimdSigOf m.symSimdSigs symId).1).map (RegLoc.read rb) := by
          simp [CallSig.readArgs, hargLocs, CallCfg.ofFn]
        dsimp only [CallCfg.ofFn] at heqArgs ⊢; rw [heqArgs, ← hrArgs]; exact Entails.rfl
      · intro rb rb' argVals _ hvm _
        rw [hirEq, v2UnwindIrSpec]; dsimp only
        have heqArgs := valsMatchCallArgsAll_eq_read' hleA hleVA hvm
        have hrArgs : spec.sig.readArgs rb =
            ((if m.sretSyms.contains symId then .sret :: RegLoc.gprs argCount else RegLoc.gprs argCount) ++
              RegLoc.simds (symSimdSigOf m.symSimdSigs symId).1).map (RegLoc.read rb) := by
          simp [CallSig.readArgs, hargLocs, CallCfg.ofFn]
        have heqRets := readCallRetValsAll_eq_read' (rb' := rb') hleR hleVR
        have hrRets : spec.sig.readRets rb' =
            (RegLoc.gprs retCount ++ RegLoc.simds (symSimdSigOf m.symSimdSigs symId).2).map (RegLoc.read rb') := by
          simp [CallSig.readRets, hretLocs, CallCfg.ofFn]
        dsimp only [CallCfg.ofFn] at heqArgs heqRets ⊢
        rw [heqArgs, ← hrArgs, heqRets, ← hrRets]; exact Entails.rfl
  · intro off symId sigTarget target addend argCount retCount irSpec
      _ hhas hsig heff hva hr _ _
    rcases hr with ⟨r, hreloc, hrkind, hradd, hrtgt⟩
    rcases hhas with ⟨spec, ac, rc, hcfgSig, hfits, hirEq⟩
    have hcfgSome : cfg.symSig? symId = some (argCount, retCount) := by
      simp [cfg, CallCfg.ofFn, symSigOfSigs, hsig]
    rw [hcfgSome] at hcfgSig; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcfgSig
    obtain ⟨hleA, hleVA, hleR, hleVR, hargLocs, hretLocs, hstack, hflav⟩ := fitsCall_unpack' hfits
    have hrel_pair := relocSiteAt_some hreloc
    have hmem : r ∈ atom.relocs := hrel_pair.1
    have hroff : r.offset = off := hrel_pair.2
    have htgtAddr : cfg.symAddr symId = pl.resolveTarget r.target r.addend := by
      simp only [cfg, CallCfg.ofFn, symAddrOfSigs, hsig]
      rw [← heff, hrtgt, hradd, ← resolveTarget_eq_targetBase_effectiveCallTarget pl hva]
    have hndef_sig : pl.isUndefWeakTarget sigTarget = false := hweak _ (List.mem_of_getElem? hsig)
    refine ⟨?_, ?_⟩
    · cases target with
      | atom _ _ => rfl
      | sym _ _ => simp only [effectiveCallTarget] at heff; rw [heff]; exact hndef_sig
    · refine ⟨{
        stackNeed := spec.sig.stackNeed
        pre  := fun rb => UnwindFnSpecAt env (cfg.symAddr symId) spec ∗ spec.pre (spec.sig.readArgs rb)
        post := fun rb rb' => spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb') },
        ⟨fun rb w => by simp, fun rb rb' w => by simp⟩,
        by simpa [cfg, CallCfg.ofFn, Nat.max_eq_right (Nat.le_add_left mcs hints.layout.frameSize)] using hstack,
        ?_, ?_, ?_⟩
      · have hok := unwindFnSpecAt_conseq_target (env := env) (spec := spec)
          hven hmem (Or.inr hrkind) htgtAddr
        rw [hflav, hrtgt, hradd, hroff] at hok; exact hok
      · intro rb argVals _ hvm
        rw [hirEq, v2UnwindIrSpec]; dsimp only
        have heqArgs := valsMatchCallArgsAll_eq_read' hleA hleVA hvm
        have hrArgs : spec.sig.readArgs rb =
            ((if m.sretSyms.contains symId then .sret :: RegLoc.gprs argCount else RegLoc.gprs argCount) ++
              RegLoc.simds (symSimdSigOf m.symSimdSigs symId).1).map (RegLoc.read rb) := by
          simp [CallSig.readArgs, hargLocs, CallCfg.ofFn]
        dsimp only [CallCfg.ofFn] at heqArgs ⊢; rw [heqArgs, ← hrArgs]; exact Entails.rfl
      · intro rb rb' argVals _ hvm _
        rw [hirEq, v2UnwindIrSpec]; dsimp only
        have heqArgs := valsMatchCallArgsAll_eq_read' hleA hleVA hvm
        have hrArgs : spec.sig.readArgs rb =
            ((if m.sretSyms.contains symId then .sret :: RegLoc.gprs argCount else RegLoc.gprs argCount) ++
              RegLoc.simds (symSimdSigOf m.symSimdSigs symId).1).map (RegLoc.read rb) := by
          simp [CallSig.readArgs, hargLocs, CallCfg.ofFn]
        have heqRets := readCallRetValsAll_eq_read' (rb' := rb') hleR hleVR
        have hrRets : spec.sig.readRets rb' =
            (RegLoc.gprs retCount ++ RegLoc.simds (symSimdSigOf m.symSimdSigs symId).2).map (RegLoc.read rb') := by
          simp [CallSig.readRets, hretLocs, CallCfg.ofFn]
        dsimp only [CallCfg.ofFn] at heqArgs heqRets ⊢
        rw [heqArgs, ← hrArgs, heqRets, ← hrRets]; exact Entails.rfl
  · intro symId target _ _ hsig
    simp [v2UnwindCalleeEnv, CallCfg.ofFn, symAddrOfSigs, hsig]
  · intro off symId argCount retCount irSpec hhas hsig _ _ _ _ _ _
    rcases hhas with ⟨spec, ac, rc, hcfgSig, hfits, hirEq⟩
    have hcfgSome : cfg.symSig? symId = some (argCount, retCount) := by
      simp [cfg, CallCfg.ofFn, symSigOfSigs, hsig]
    rw [hcfgSome] at hcfgSig; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcfgSig
    obtain ⟨hleA, hleVA, hleR, hleVR, hargLocs, hretLocs, hstack, hflav⟩ := fitsCall_unpack' hfits
    have htgtAddr : cfg.symAddr symId = pl.atomAddr atom.id := by
      simp [cfg, CallCfg.ofFn, symAddrOfSigs, hsig, LinkPlacement.targetBase]
    refine ⟨{
      stackNeed := spec.sig.stackNeed
      pre  := fun rb => UnwindFnSpecAt env (pl.atomAddr atom.id) spec ∗ spec.pre (spec.sig.readArgs rb)
      post := fun rb rb' => spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb') },
      ⟨fun rb w => by simp, fun rb rb' w => by simp⟩,
      by simpa [cfg, CallCfg.ofFn, Nat.max_eq_right (Nat.le_add_left mcs hints.layout.frameSize)] using hstack,
      ?_, ?_, ?_⟩
    · have hok := unwindAbiCallOk_self_unwindFnSpecAt env (pl.atomAddr atom.id) ctx spec
      rw [hflav] at hok; exact hok
    · intro rb argVals _ hvm
      rw [hirEq, v2UnwindIrSpec, htgtAddr]; dsimp only
      have heqArgs := valsMatchCallArgsAll_eq_read' hleA hleVA hvm
      have hrArgs : spec.sig.readArgs rb =
          ((if m.sretSyms.contains symId then .sret :: RegLoc.gprs argCount else RegLoc.gprs argCount) ++
            RegLoc.simds (symSimdSigOf m.symSimdSigs symId).1).map (RegLoc.read rb) := by
        simp [CallSig.readArgs, hargLocs, CallCfg.ofFn]
      dsimp only [CallCfg.ofFn] at heqArgs ⊢; rw [heqArgs, ← hrArgs]; exact Entails.rfl
    · intro rb rb' argVals _ hvm _
      rw [hirEq, v2UnwindIrSpec, htgtAddr]; dsimp only
      have heqArgs := valsMatchCallArgsAll_eq_read' hleA hleVA hvm
      have hrArgs : spec.sig.readArgs rb =
          ((if m.sretSyms.contains symId then .sret :: RegLoc.gprs argCount else RegLoc.gprs argCount) ++
            RegLoc.simds (symSimdSigOf m.symSimdSigs symId).1).map (RegLoc.read rb) := by
        simp [CallSig.readArgs, hargLocs, CallCfg.ofFn]
      have heqRets := readCallRetValsAll_eq_read' (rb' := rb') hleR hleVR
      have hrRets : spec.sig.readRets rb' =
          (RegLoc.gprs retCount ++ RegLoc.simds (symSimdSigOf m.symSimdSigs symId).2).map (RegLoc.read rb') := by
        simp [CallSig.readRets, hretLocs, CallCfg.ofFn]
      dsimp only [CallCfg.ofFn] at heqArgs heqRets ⊢
      rw [heqArgs, ← hrArgs, heqRets, ← hrRets]; exact Entails.rfl
  · intro off symId argCount retCount irSpec hhas hsig _ _ _
    rcases hhas with ⟨spec, ac, rc, hcfgSig, hfits, hirEq⟩
    have hcfgSome : cfg.symSig? symId = some (argCount, retCount) := by
      simp [cfg, CallCfg.ofFn, symSigOfSigs, hsig]
    rw [hcfgSome] at hcfgSig; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcfgSig
    obtain ⟨hleA, hleVA, hleR, hleVR, hargLocs, hretLocs, hstack, hflav⟩ := fitsCall_unpack' hfits
    have htgtAddr : cfg.symAddr symId = pl.atomAddr atom.id := by
      simp [cfg, CallCfg.ofFn, symAddrOfSigs, hsig, LinkPlacement.targetBase]
    refine ⟨{
      stackNeed := spec.sig.stackNeed
      pre  := fun rb => UnwindFnSpecAt env (pl.atomAddr atom.id) spec ∗ spec.pre (spec.sig.readArgs rb)
      post := fun rb rb' => spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb') },
      ⟨fun rb w => by simp, fun rb rb' w => by simp⟩,
      by simpa [cfg, CallCfg.ofFn, Nat.max_eq_right (Nat.le_add_left mcs hints.layout.frameSize)] using hstack,
      ?_, ?_, ?_⟩
    · have hok := unwindAbiCallOk_self_unwindFnSpecAt env (pl.atomAddr atom.id) ctx spec
      rw [hflav] at hok; exact hok
    · intro rb argVals _ hvm
      rw [hirEq, v2UnwindIrSpec, htgtAddr]; dsimp only
      have heqArgs := valsMatchCallArgsAll_eq_read' hleA hleVA hvm
      have hrArgs : spec.sig.readArgs rb =
          ((if m.sretSyms.contains symId then .sret :: RegLoc.gprs argCount else RegLoc.gprs argCount) ++
            RegLoc.simds (symSimdSigOf m.symSimdSigs symId).1).map (RegLoc.read rb) := by
        simp [CallSig.readArgs, hargLocs, CallCfg.ofFn]
      dsimp only [CallCfg.ofFn] at heqArgs ⊢; rw [heqArgs, ← hrArgs]; exact Entails.rfl
    · intro rb rb' argVals _ hvm _
      rw [hirEq, v2UnwindIrSpec, htgtAddr]; dsimp only
      have heqArgs := valsMatchCallArgsAll_eq_read' hleA hleVA hvm
      have hrArgs : spec.sig.readArgs rb =
          ((if m.sretSyms.contains symId then .sret :: RegLoc.gprs argCount else RegLoc.gprs argCount) ++
            RegLoc.simds (symSimdSigOf m.symSimdSigs symId).1).map (RegLoc.read rb) := by
        simp [CallSig.readArgs, hargLocs, CallCfg.ofFn]
      have heqRets := readCallRetValsAll_eq_read' (rb' := rb') hleR hleVR
      have hrRets : spec.sig.readRets rb' =
          (RegLoc.gprs retCount ++ RegLoc.simds (symSimdSigOf m.symSimdSigs symId).2).map (RegLoc.read rb') := by
        simp [CallSig.readRets, hretLocs, CallCfg.ofFn]
      dsimp only [CallCfg.ofFn] at heqArgs heqRets ⊢
      rw [heqArgs, ← hrArgs, heqRets, ← hrRets]; exact Entails.rfl

private theorem valsMatchCallArgs_length' {rb : MachineRegs} :
    ∀ {i n : Nat} {vs : List Val}, valsMatchCallArgs rb i n vs → vs.length = n
  | _, 0, [], _ => rfl
  | _, 0, _ :: _, h => False.elim h
  | _, _ + 1, [], h => False.elim h
  | _, n + 1, .i64 _ :: _, h => congrArg Nat.succ (valsMatchCallArgs_length' (n := n) h.2)
  | _, _ + 1, .i32 _ :: _, h | _, _ + 1, .v128 _ :: _, h | _, _ + 1, .flags _ :: _, h => False.elim h

private theorem valsMatchCallArgs_all_i64' {rb : MachineRegs} :
    ∀ {i n : Nat} {vs : List Val}, valsMatchCallArgs rb i n vs →
      ∀ v ∈ vs, ∃ x : BitVec 64, v = .i64 x
  | _, 0, [], _, _, hv => by cases hv
  | _, 0, _ :: _, h, _, _ => False.elim h
  | _, _ + 1, [], h, _, _ => False.elim h
  | _, n + 1, .i64 x :: _, h, v, hv => by
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hmem
    · exact ⟨x, rfl⟩
    · exact valsMatchCallArgs_all_i64' (n := n) h.2 v hmem
  | _, _ + 1, .i32 _ :: _, h, _, _ | _, _ + 1, .v128 _ :: _, h, _, _
  | _, _ + 1, .flags _ :: _, h, _, _ => False.elim h

private theorem valsMatchCallVArgs_length' {rb : MachineRegs} :
    ∀ {i n : Nat} {vs : List Val}, valsMatchCallVArgs rb i n vs → vs.length = n
  | _, 0, [], _ => rfl
  | _, 0, _ :: _, h => False.elim h
  | _, _ + 1, [], h => False.elim h
  | _, n + 1, .v128 _ :: _, h => congrArg Nat.succ (valsMatchCallVArgs_length' (n := n) h.2)
  | _, _ + 1, .i32 _ :: _, h | _, _ + 1, .i64 _ :: _, h | _, _ + 1, .flags _ :: _, h => False.elim h

private theorem valsMatchCallVArgs_all_v128' {rb : MachineRegs} :
    ∀ {i n : Nat} {vs : List Val}, valsMatchCallVArgs rb i n vs →
      ∀ v ∈ vs, ∃ q : BitVec 128, v = .v128 q
  | _, 0, [], _, _, hv => by cases hv
  | _, 0, _ :: _, h, _, _ => False.elim h
  | _, _ + 1, [], h, _, _ => False.elim h
  | _, n + 1, .v128 q :: _, h, v, hv => by
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hmem
    · exact ⟨q, rfl⟩
    · exact valsMatchCallVArgs_all_v128' (n := n) h.2 v hmem
  | _, _ + 1, .i32 _ :: _, h, _, _ | _, _ + 1, .i64 _ :: _, h, _, _
  | _, _ + 1, .flags _ :: _, h, _, _ => False.elim h

private theorem valsMatchCallArgsBy_length' {isSret : Bool} {rb : MachineRegs}
    {n : Nat} {vs : List Val} (h : valsMatchCallArgsBy isSret rb n vs) :
    vs.length = if isSret then n + 1 else n := by
  cases isSret with
  | false => exact valsMatchCallArgs_length' h
  | true => rcases h with ⟨_, rfl, hrest⟩; simp [valsMatchCallArgs_length' hrest]

private theorem valsMatchCallArgsBy_all_i64' {isSret : Bool} {rb : MachineRegs}
    {n : Nat} {vs : List Val} (h : valsMatchCallArgsBy isSret rb n vs) :
    ∀ v ∈ vs, ∃ x : BitVec 64, v = .i64 x := by
  cases isSret with
  | false => exact valsMatchCallArgs_all_i64' h
  | true =>
    rcases h with ⟨_, rfl, hrest⟩
    intro v hv; simp only [List.mem_cons] at hv
    rcases hv with rfl | hmem
    · exact ⟨rb.x8, rfl⟩
    · exact valsMatchCallArgs_all_i64' hrest v hmem

private theorem valsMatchCallArgsAll_length' {isSret : Bool} {rb : MachineRegs}
    {n vn : Nat} {vs : List Val} (h : valsMatchCallArgsAll isSret rb n vn vs) :
    vs.length = (if isSret then n + 1 else n) + vn := by
  cases vn with
  | zero => simpa using valsMatchCallArgsBy_length' h
  | succ _ =>
    rcases h with ⟨_, _, rfl, hgpr, hvec⟩
    rw [List.length_append, valsMatchCallArgsBy_length' hgpr, valsMatchCallVArgs_length' hvec]

private theorem valsMatchCallArgsAll_vargs_valid' {isSret : Bool} {rb : MachineRegs}
    {n vn : Nat} {vs : List Val} (h : valsMatchCallArgsAll isSret rb n vn vs) :
    callVArgsValid ((if isSret then n + 1 else n) + vn) vn vs := by
  cases vn with
  | zero => trivial
  | succ vn' =>
    rcases h with ⟨gprVals, _, rfl, hgpr, hvec⟩
    have hglen := valsMatchCallArgsBy_length' hgpr
    have hsub : (if isSret then n + 1 else n) + (vn' + 1) - (vn' + 1) = gprVals.length := by omega
    simp only [callVArgsValid, hsub, List.drop_left]
    exact valsMatchCallVArgs_all_v128' hvec

private theorem not_v128_of_all_i64' {vs : List Val} {k : Nat}
    (hi64 : ∀ v ∈ vs, ∃ x : BitVec 64, v = .i64 x)
    (hlt : k < vs.length)
    (hv128 : ∀ v ∈ vs.drop k, ∃ q : BitVec 128, v = .v128 q) : False := by
  have hne : (vs.drop k).length > 0 := by simp; omega
  cases hd : vs.drop k with
  | nil => simp [hd] at hne
  | cons v _ =>
    have hvDrop : v ∈ vs.drop k := by rw [hd]; exact List.mem_cons_self
    obtain ⟨x, hx⟩ := hi64 v (List.mem_of_mem_drop hvDrop)
    obtain ⟨q, hq⟩ := hv128 v hvDrop
    rw [hx] at hq; cases hq

/-- Prove `CalleeAddrUnwindOk` unconditionally for `v2UnwindCalleeEnv` (`BLR` and indirect tail `BR`). -/
theorem v2UnwindCalleeEnv_calleeAddrUnwindOk {env : UnwindEnv}
    {cfg : CallCfg} {ctx : SepProp} :
    CalleeAddrUnwindOk env.onExit env.onUnwind ctx cfg.maxCalleeStack
      (v2UnwindCalleeEnv env cfg).hasCallAddr cfg.flavor := by
  intro target argCount retCount irSpec hhas hleArg hleRet
  rcases hhas with ⟨spec, isSret, ac, rc, vac, vrc, hfits, hirEq⟩
  obtain ⟨hleA, hleVA, hleR, hleVR, hargLocs, hretLocs, hstack, hflav⟩ := fitsCall_unpack' hfits
  let acIr := (if isSret then ac + 1 else ac) + vac
  have hpreMain : ∀ rb argVals,
      valsMatchCallArgsAll isSret rb argCount vac argVals →
      (v2UnwindIrSpecAddr env target acIr rc spec isSret vac vrc).pre argVals ⊢
        (UnwindFnSpecAt env target spec ∗ spec.pre (spec.sig.readArgs rb)) := by
    intro rb argVals hvm
    dsimp only [v2UnwindIrSpecAddr]
    refine pure_sepConj_elim_left fun ⟨hlen, _⟩ => ?_
    have hvmLen := valsMatchCallArgsAll_length' hvm
    have hac : argCount = ac := by
      have h1 : (if isSret then argCount + 1 else argCount) + vac =
          (if isSret then ac + 1 else ac) + vac := hvmLen.symm.trans hlen
      cases isSret <;> simp at h1 <;> omega
    subst hac
    have heqArgs := valsMatchCallArgsAll_eq_read' hleA hleVA hvm
    have hrArgs : spec.sig.readArgs rb =
        ((if isSret then .sret :: RegLoc.gprs argCount else RegLoc.gprs argCount) ++
          RegLoc.simds vac).map (RegLoc.read rb) := by
      simp [CallSig.readArgs, hargLocs]
    rw [heqArgs, ← hrArgs]; exact Entails.rfl
  refine ⟨{
    stackNeed := spec.sig.stackNeed
    pre  := fun rb => UnwindFnSpecAt env target spec ∗ spec.pre (spec.sig.readArgs rb)
    post := fun rb rb' => spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb') },
    ⟨fun rb w => by simp, fun rb rb' w => by simp⟩,
    hstack, ?_, ?_, ?_, ?_⟩
  · have hok := unwindAbiCallOk_self_unwindFnSpecAt env target ctx spec
    rw [hflav] at hok; exact hok
  · intro rb argVals hvm; rw [hirEq] at hvm ⊢; exact hpreMain rb argVals hvm
  · intro rb rb' argVals hvm _
    rw [hirEq] at hvm ⊢
    dsimp only [v2UnwindIrSpecAddr, v2CallPostAddr] at hvm ⊢
    by_cases hmatch : argCount = ac ∧ retCount = rc
    · rcases hmatch with ⟨rfl, rfl⟩
      have hargLen : argVals.length = acIr := valsMatchCallArgsAll_length' hvm
      have hvargs : callVArgsValid acIr vac argVals := valsMatchCallArgsAll_vargs_valid' hvm
      have hretValid : retValsValid retCount vrc (readCallRetValsAll rb' retCount vrc) :=
        readCallRetValsAll_retValsValid hleRet
      have hcond : (validCallArgsBool acIr vac argVals &&
          validRetValsBool retCount vrc (readCallRetValsAll rb' retCount vrc)) = true := by
        simp only [Bool.and_eq_true, validCallArgsBool, validCallArgsBoolG_iff,
          validRetValsBool, validRetValsBoolG_iff]
        exact ⟨⟨hargLen, hvargs⟩, hretValid⟩
      simp only [acIr] at hcond; simp only [hcond, ↓reduceIte]
      have heqArgs := valsMatchCallArgsAll_eq_read' hleA hleVA hvm
      have hrArgs : spec.sig.readArgs rb =
          ((if isSret then .sret :: RegLoc.gprs argCount else RegLoc.gprs argCount) ++
            RegLoc.simds vac).map (RegLoc.read rb) := by
        simp [CallSig.readArgs, hargLocs]
      have heqRets := readCallRetValsAll_eq_read' (rb' := rb') hleR hleVR
      have hrRets : spec.sig.readRets rb' =
          (RegLoc.gprs retCount ++ RegLoc.simds vrc).map (RegLoc.read rb') := by
        simp [CallSig.readRets, hretLocs]
      rw [heqArgs, ← hrArgs, heqRets, ← hrRets]; exact Entails.rfl
    · have hargLen := valsMatchCallArgsAll_length' hvm
      have hretValid := readCallRetValsAll_retValsValid (rb' := rb') (vrc := vrc) hleRet
      have hretLen : (readCallRetValsAll rb' retCount vrc).length = retCount + vrc := by
        cases vrc with
        | zero => simpa [retValsValid] using hretValid.1
        | succ _ => exact hretValid.1
      have hcond : (validCallArgsBool acIr vac argVals &&
          validRetValsBool rc vrc (readCallRetValsAll rb' retCount vrc)) = false := by
        cases hc : (validCallArgsBool acIr vac argVals &&
            validRetValsBool rc vrc (readCallRetValsAll rb' retCount vrc))
        · rfl
        · simp only [Bool.and_eq_true, validCallArgsBool, validCallArgsBoolG_iff,
            validRetValsBool, validRetValsBoolG_iff] at hc
          have h1 : (if isSret then argCount + 1 else argCount) + vac =
              (if isSret then ac + 1 else ac) + vac := hargLen.symm.trans hc.1.1
          have hac : argCount = ac := by cases isSret <;> simp at h1 <;> omega
          have hrc : retCount = rc := by
            cases vrc with
            | zero => have hr1 : (readCallRetValsAll rb' retCount 0).length = rc := hc.2.1; omega
            | succ vrc' => have hr1 : (readCallRetValsAll rb' retCount (vrc' + 1)).length = rc + (vrc' + 1) := hc.2.1; omega
          exact absurd ⟨hac, hrc⟩ hmatch
      simp only [acIr] at hcond; simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact sepExists_intro (fun R : SepProp => R) _
  · intro hne
    rw [hirEq] at hne ⊢
    dsimp only [v2UnwindIrSpecAddr] at hne
    cases vac with
    | succ vac' =>
      refine ⟨?_, ?_⟩
      · intro rb argVals hvm
        dsimp only [v2UnwindIrSpecAddr]
        refine pure_sepConj_elim_left fun ⟨hlen, hvargs⟩ => ?_
        have hi64 := valsMatchCallArgsBy_all_i64' hvm
        have hlt : acIr - (vac' + 1) < argVals.length := by simp only [acIr] at hlen ⊢; omega
        exact False.elim (not_v128_of_all_i64' hi64 hlt hvargs)
      · intro rb rb' argVals hvm _
        dsimp only [v2UnwindIrSpecAddr, v2CallPostAddr]
        have hi64 := valsMatchCallArgsBy_all_i64' hvm
        have hcond : (validCallArgsBool acIr (vac' + 1) argVals &&
            validRetValsBool rc vrc (readCallRetVals rb' retCount)) = false := by
          cases hc : (validCallArgsBool acIr (vac' + 1) argVals &&
              validRetValsBool rc vrc (readCallRetVals rb' retCount))
          · rfl
          · simp only [Bool.and_eq_true, validCallArgsBool, validCallArgsBoolG_iff] at hc
            have hlt : acIr - (vac' + 1) < argVals.length := by simp only [acIr] at hc ⊢; omega
            exact False.elim (not_v128_of_all_i64' hi64 hlt hc.1.2)
        simp only [acIr] at hcond; simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        exact sepExists_intro (fun R : SepProp => R) _
    | zero =>
      cases vrc with
      | zero => rcases hne with h | h <;> exact absurd rfl h
      | succ vrc' =>
        refine ⟨?_, ?_⟩
        · intro rb argVals hvm; exact hpreMain rb argVals hvm
        · intro rb rb' argVals _ _
          dsimp only [v2UnwindIrSpecAddr, v2CallPostAddr]
          have hi64 := readCallRetVals_all_i64 (rb' := rb') hleRet
          have hcond : (validCallArgsBool acIr 0 argVals &&
              validRetValsBool rc (vrc' + 1) (readCallRetVals rb' retCount)) = false := by
            cases hc : (validCallArgsBool acIr 0 argVals &&
                validRetValsBool rc (vrc' + 1) (readCallRetVals rb' retCount))
            · rfl
            · simp only [Bool.and_eq_true, validRetValsBool, validRetValsBoolG_iff] at hc
              have hlt : rc < (readCallRetVals rb' retCount).length := by have := hc.2.1; omega
              exact False.elim (not_v128_of_all_i64' hi64 hlt hc.2.2.2)
          simp only [acIr] at hcond; simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          exact sepExists_intro (fun R : SepProp => R) _

private def regLocReadVal' (rb : MachineRegs) : RegLoc → Val
  | .x i   => .i64 (readGpr8 rb i)
  | .sret  => .i64 rb.x8
  | .xHi i => .i64 (readGprHi7 rb i)
  | .v i   => .v128 (readSimd8 rb i)
  | .vHi i => .v128 (readSimdHi8 rb i)
  | .x26   => .i64 rb.x26
  | .x28   => .i64 rb.x28
  | .sp    => .i64 rb.sp

private theorem regLocReadVal_eq' {rb : MachineRegs} :
    ∀ {locs : List RegLoc},
      (∀ l ∈ locs, l ≠ .sp) →
      valsMatchEntryLocs rb (locs.map regLocToEntryLoc) (locs.map (regLocReadVal' rb)) ∧
      abiValsOfVals (locs.map (regLocReadVal' rb)) = locs.map (RegLoc.read rb) ∧
      ArgsMatchLocs locs (locs.map (regLocReadVal' rb))
  | [], _ => ⟨trivial, rfl, trivial⟩
  | l :: ls, hNoSp => by
    have ih := regLocReadVal_eq' (rb := rb) (locs := ls) (fun x hx => hNoSp x (List.mem_cons_of_mem l hx))
    cases l with
    | x i =>
      have hgpr : rb.readReg64 (.gpr (BitVec.ofNat 5 i.val)) = readGpr8 rb i := by
        rcases i with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      exact ⟨⟨hgpr, ih.1⟩, congrArg (fun xs => AbiVal.gpr (readGpr8 rb i) :: xs) ih.2.1, ⟨trivial, ih.2.2⟩⟩
    | sret =>
      exact ⟨⟨rfl, ih.1⟩, congrArg (fun xs => AbiVal.gpr rb.x8 :: xs) ih.2.1, ⟨trivial, ih.2.2⟩⟩
    | xHi i =>
      have hgpr : rb.readReg64 (.gpr (BitVec.ofNat 5 (9 + i.val))) = readGprHi7 rb i := by
        rcases i with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
      exact ⟨⟨hgpr, ih.1⟩, congrArg (fun xs => AbiVal.gpr (readGprHi7 rb i) :: xs) ih.2.1, ⟨trivial, ih.2.2⟩⟩
    | v i =>
      have hvec : rb.readVReg128 (BitVec.ofNat 5 i.val) = readSimd8 rb i := by
        rcases i with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      exact ⟨⟨hvec, ih.1⟩, congrArg (fun xs => AbiVal.simd (readSimd8 rb i) :: xs) ih.2.1, ⟨trivial, ih.2.2⟩⟩
    | vHi i =>
      have hvec : rb.readVReg128 (BitVec.ofNat 5 (8 + i.val)) = readSimdHi8 rb i := by
        rcases i with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      exact ⟨⟨hvec, ih.1⟩, congrArg (fun xs => AbiVal.simd (readSimdHi8 rb i) :: xs) ih.2.1, ⟨trivial, ih.2.2⟩⟩
    | x26 => exact ⟨⟨rfl, ih.1⟩, congrArg (fun xs => AbiVal.gpr rb.x26 :: xs) ih.2.1, ⟨trivial, ih.2.2⟩⟩
    | x28 => exact ⟨⟨rfl, ih.1⟩, congrArg (fun xs => AbiVal.gpr rb.x28 :: xs) ih.2.1, ⟨trivial, ih.2.2⟩⟩
    | sp => exact absurd rfl (hNoSp .sp (List.mem_cons_self ..))

private theorem valsMatchEntryLocs_abiVals' {rb : MachineRegs} :
    ∀ {locs : List RegLoc} {args : List Val},
      valsMatchEntryLocs rb (locs.map regLocToEntryLoc) args →
      abiValsOfVals args = locs.map (RegLoc.read rb)
  | [], [] => fun _ => rfl
  | [], _ :: _ => fun h => False.elim h
  | _ :: _, [] => fun h => by rename_i l _; cases l <;> cases h
  | l :: ls, v :: vs => fun h => by
    cases l with
    | x i =>
      cases v <;> simp [regLocToEntryLoc, valsMatchEntryLocs] at h
      have hgpr : rb.readReg64 (.gpr (BitVec.ofNat 5 i.val)) = readGpr8 rb i := by
        rcases i with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      simp only [abiValOfVal, List.map_cons, RegLoc.read]; rw [← h.1, hgpr]
      exact congrArg _ (valsMatchEntryLocs_abiVals' h.2)
    | sret =>
      cases v <;> simp [regLocToEntryLoc, valsMatchEntryLocs] at h
      simp only [abiValOfVal, List.map_cons, RegLoc.read]; rw [← h.1]
      exact congrArg _ (valsMatchEntryLocs_abiVals' h.2)
    | xHi i =>
      cases v <;> simp [regLocToEntryLoc, valsMatchEntryLocs] at h
      have hgpr : rb.readReg64 (.gpr (BitVec.ofNat 5 (9 + i.val))) = readGprHi7 rb i := by
        rcases i with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
      simp only [abiValOfVal, List.map_cons, RegLoc.read]; rw [← h.1, hgpr]
      exact congrArg _ (valsMatchEntryLocs_abiVals' h.2)
    | v i =>
      cases v <;> simp [regLocToEntryLoc, valsMatchEntryLocs] at h
      have hvec : rb.readVReg128 (BitVec.ofNat 5 i.val) = readSimd8 rb i := by
        rcases i with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      simp only [abiValOfVal, List.map_cons, RegLoc.read]; rw [← h.1, hvec]
      exact congrArg _ (valsMatchEntryLocs_abiVals' h.2)
    | vHi i =>
      cases v <;> simp [regLocToEntryLoc, valsMatchEntryLocs] at h
      have hvec : rb.readVReg128 (BitVec.ofNat 5 (8 + i.val)) = readSimdHi8 rb i := by
        rcases i with ⟨n, hn⟩; match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      simp only [abiValOfVal, List.map_cons, RegLoc.read]; rw [← h.1, hvec]
      exact congrArg _ (valsMatchEntryLocs_abiVals' h.2)
    | x26 =>
      cases v <;> simp [regLocToEntryLoc, valsMatchEntryLocs] at h
      simp only [abiValOfVal, List.map_cons, RegLoc.read]; rw [← h.1]
      exact congrArg _ (valsMatchEntryLocs_abiVals' h.2)
    | x28 =>
      cases v <;> simp [regLocToEntryLoc, valsMatchEntryLocs] at h
      simp only [abiValOfVal, List.map_cons, RegLoc.read]; rw [← h.1]
      exact congrArg _ (valsMatchEntryLocs_abiVals' h.2)
    | sp => cases v <;> simp [regLocToEntryLoc, valsMatchEntryLocs] at h

private theorem valsMatchRetRegs_abiVals' {rb' : MachineRegs} {retRegs : List (Reg × Ty)}
    {retVals : List Val} (hstd : isStandardRetRegs retRegs = true)
    (hvm : valsMatchRetRegs rb' retRegs retVals) :
    abiValsOfVals retVals = (RegLoc.gprs retRegs.length).map (RegLoc.read rb') := by
  unfold isStandardRetRegs at hstd
  split at hstd
  · rcases retVals with _ | _
    · rfl
    · cases hvm
  · rcases retVals with _ | ⟨v0, _ | _⟩
    · cases hvm
    · cases v0 with
      | i64 w =>
        simp only [valsMatchRetRegs] at hvm
        have hg1 : RegLoc.gprs 1 = [.x 0] := by simp [RegLoc.gprs, List.finRange]
        have hlen1 : ([(Reg.gpr 0#5, Ty.i64)] : List (Reg × Ty)).length = 1 := rfl
        have h0 : w = rb'.x0 := hvm.1.symm
        rw [hlen1, hg1, h0]
        simp [abiValsOfVals, abiValOfVal, RegLoc.read, readGpr8]
      | i32 _ | v128 _ | flags _ => simp [valsMatchRetRegs] at hvm
    · cases v0 <;> simp [valsMatchRetRegs] at hvm
  · rcases retVals with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · cases hvm
    · cases v0 <;> simp [valsMatchRetRegs] at hvm
    · cases v0 with
      | i64 w0 =>
        cases v1 with
        | i64 w1 =>
          simp only [valsMatchRetRegs] at hvm
          have hg2 : RegLoc.gprs 2 = [.x 0, .x 1] := by simp [RegLoc.gprs, List.finRange]
          have hlen2 : ([(Reg.gpr 0#5, Ty.i64), (Reg.gpr 1#5, Ty.i64)] : List (Reg × Ty)).length = 2 := rfl
          have h0 : w0 = rb'.x0 := hvm.1.symm
          have h1 : w1 = rb'.x1 := hvm.2.1.symm
          rw [hlen2, hg2, h0, h1]
          simp [abiValsOfVals, abiValOfVal, RegLoc.read, readGpr8]
        | i32 _ | v128 _ | flags _ => simp [valsMatchRetRegs] at hvm
      | i32 _ | v128 _ | flags _ => simp [valsMatchRetRegs] at hvm
    · cases v0 <;> simp [valsMatchRetRegs] at hvm; cases v1 <;> simp [valsMatchRetRegs] at hvm
  · cases hstd

private theorem valsMatchRetRegs_validRets' {rb' : MachineRegs} {retRegs : List (Reg × Ty)}
    {retVals : List Val} (hstd : isStandardRetRegs retRegs = true)
    (hvm : valsMatchRetRegs rb' retRegs retVals) :
    retVals.length = retRegs.length ∧ ∀ v ∈ retVals, ∃ x : BitVec 64, v = .i64 x := by
  unfold isStandardRetRegs at hstd
  split at hstd
  · rcases retVals with _ | _
    · simp
    · cases hvm
  · rcases retVals with _ | ⟨v0, _ | _⟩
    · cases hvm
    · cases v0 <;> simp [valsMatchRetRegs] at hvm ⊢
    · cases v0 <;> simp [valsMatchRetRegs] at hvm
  · rcases retVals with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · cases hvm
    · cases v0 <;> simp [valsMatchRetRegs] at hvm
    · cases v0 <;> cases v1 <;> simp [valsMatchRetRegs] at hvm ⊢
    · cases v0 <;> cases v1 <;> simp [valsMatchRetRegs] at hvm
  · cases hstd

private theorem isStandardRetVRegsAux_abiVals' {rb' : MachineRegs} :
    ∀ (i : Nat) (vrs : List VReg) (vs : List Val),
      isStandardRetVRegsAux i vrs = true →
      valsMatchRetVRegs rb' vrs vs →
      abiValsOfVals vs = (((List.finRange 8).drop i).take vrs.length).map (fun j => RegLoc.read rb' (.v j)) ∧
      vs.length = vrs.length ∧
      ∀ v ∈ vs, ∃ q : BitVec 128, v = .v128 q
  | _, [], [], _, _ => by simp
  | _, [], _ :: _, _, hvm => False.elim hvm
  | _, _ :: _, [], _, hvm => False.elim hvm
  | i, vr :: rest, v :: vs, hstd, hvm => by
    unfold isStandardRetVRegsAux at hstd
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hstd
    rcases hstd with ⟨⟨hi8, hvr⟩, hrest⟩
    cases v with
    | i32 _ | i64 _ | flags _ => cases hvm
    | v128 q =>
      rcases hvm with ⟨hq, hvmRest⟩
      have ih := isStandardRetVRegsAux_abiVals' (i + 1) rest vs hrest hvmRest
      have hdrop : (List.finRange 8).drop i = ⟨i, hi8⟩ :: (List.finRange 8).drop (i + 1) := by
        have h0 := List.drop_eq_getElem_cons (l := List.finRange 8) (i := i) (by simp [hi8])
        simpa [List.getElem_finRange] using h0
      have hreg : rb'.readVReg128 (BitVec.ofNat 5 i) = readSimd8 rb' ⟨i, hi8⟩ := by
        match i, hi8 with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      refine ⟨?_, by simp [ih.2.1], ?_⟩
      · rw [List.length_cons, hdrop, List.take_succ_cons, List.map_cons, abiValsOfVals_cons, abiValOfVal]
        rw [hvr] at hq; rw [← hq, hreg]
        exact congrArg (fun xs => AbiVal.simd (readSimd8 rb' ⟨i, hi8⟩) :: xs) ih.1
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hmem
        · exact ⟨q, rfl⟩
        · exact ih.2.2 w hmem

private theorem valsMatchRetLocs_abiVals' {rb' : MachineRegs} {retRegs : List (Reg × Ty)}
    {retVRegs : List VReg} {retVals : List Val}
    (hstd : isStandardRetLocs retRegs retVRegs = true)
    (hvm : valsMatchRetLocs rb' retRegs retVRegs retVals) :
    abiValsOfVals retVals =
      (RegLoc.gprs retRegs.length ++ RegLoc.simds retVRegs.length).map (RegLoc.read rb') := by
  cases retVRegs with
  | nil =>
    have hsim0 : RegLoc.simds 0 = [] := rfl
    rw [List.length_nil, hsim0, List.append_nil]; exact valsMatchRetRegs_abiVals' hstd hvm
  | cons vr rest =>
    unfold isStandardRetLocs isStandardRetVRegs at hstd; simp only [Bool.and_eq_true] at hstd
    rcases hvm with ⟨gprVals, vVals, rfl, hgpr, hvec⟩
    have h1 := valsMatchRetRegs_abiVals' hstd.1 hgpr
    have h2 := (isStandardRetVRegsAux_abiVals' 0 (vr :: rest) vVals hstd.2 hvec).1
    simp only [abiValsOfVals, List.map_append]
    rw [← show abiValsOfVals gprVals = gprVals.map abiValOfVal from rfl,
        ← show abiValsOfVals vVals = vVals.map abiValOfVal from rfl, h1]
    congr 1; simpa [RegLoc.simds, Function.comp_def] using h2

private theorem valsMatchRetLocs_validRets' {rb' : MachineRegs} {retRegs : List (Reg × Ty)}
    {retVRegs : List VReg} {retVals : List Val}
    (hstd : isStandardRetLocs retRegs retVRegs = true)
    (hvm : valsMatchRetLocs rb' retRegs retVRegs retVals) :
    retValsValid retRegs.length retVRegs.length retVals := by
  cases retVRegs with
  | nil => exact valsMatchRetRegs_validRets' hstd hvm
  | cons vr rest =>
    unfold isStandardRetLocs isStandardRetVRegs at hstd; simp only [Bool.and_eq_true] at hstd
    rcases hvm with ⟨gprVals, vVals, rfl, hgpr, hvec⟩
    have h1 := valsMatchRetRegs_validRets' hstd.1 hgpr
    have h2 := isStandardRetVRegsAux_abiVals' 0 (vr :: rest) vVals hstd.2 hvec
    simp only [retValsValid, List.length_cons, List.length_append, h1.1, h2.2.1]
    refine ⟨trivial, ?_, ?_⟩
    · rw [← h1.1, List.take_left]; exact h1.2
    · rw [← h1.1, List.drop_left]; exact h2.2.2

/-! ## 4. Core & Decompiled Unwind Soundness Theorems (`liftFn_sound_unwind*`) -/

private theorem liftFn_sound_unwind_core_with (allocaInv : (AllocaId → BitVec 64) → Prop)
    {env : UnwindEnv} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (spec : CallSpec)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hgot : ctx ⊢ GotSlotsLoaded m.gotTargets pl)
    (hdec : checkFnDecompiledGotAt atom m hints fn spec.sig.flavor = true)
    (hchkSpec : checkFnCallSpec m hints fn spec.sig = true)
    (hweak : ∀ p ∈ m.symSigs, pl.isUndefWeakTarget p.1 = false)
    (hinv_build : ∀ (sp0 : BitVec 64),
      let lay' : FrameLayout := { hints.layout with maxCalleeStack := spec.sig.stackNeed - hints.layout.frameSize }
      lay'.checkValid = true →
      lay'.allAllocasNonNull = true →
      fn.allocas = lay'.allocaSizes →
      lay'.frameSize + lay'.maxCalleeStack ≤ sp0.toNat →
      sp0.toNat % 16 = 0 →
      (∀ (i sz : Nat), lay'.allocaSizes[i]? = some sz →
        (allocaBaseOf lay' sp0 i).toNat + sz ≤ USER_VA_LIMIT) →
      allocaInv (allocaBaseOf lay' sp0))
    (hok : FnV2OkUnwindWith allocaInv env
      (CallCfg.ofFn pl m hints (spec.sig.stackNeed - hints.layout.frameSize) spec.sig.flavor)
      ctx fn spec) :
    ctx ⊢ UnwindFnSpecAt env (pl.atomAddr atom.id + BitVec.ofNat 64 m.entryOff) spec := by
  unfold checkFnCallSpec checkFnCallSpecShape at hchkSpec
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchkSpec
  rcases hchkSpec with ⟨⟨hnonnull, hframeLe⟩, ⟨⟨⟨⟨hall64, hallocEq⟩, hstdRet⟩, hretLocs⟩, hentry⟩⟩
  cases hentryBin : hints.blockIns[m.entry]? with
  | none => simp [hentryBin] at hentry
  | some entryBin =>
    simp only [hentryBin, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      beq_iff_eq, beq_eq_false_iff_ne] at hentry
    rcases hentry with ⟨hNoSp, hentry⟩
    let mcs := spec.sig.stackNeed - hints.layout.frameSize
    let hints' : FnHints := { hints with layout := { hints.layout with maxCalleeStack := mcs } }
    let cfg := CallCfg.ofFn pl m hints mcs spec.sig.flavor
    let envAt : BitVec 64 → UnwindEnv := fun sp0 =>
      unwindEnvWithAllocas fn.allocas (allocaBaseOf hints'.layout sp0) env
    let callees : BitVec 64 → CalleeEnv := fun sp0 => v2UnwindCalleeEnv (envAt sp0) cfg
    let callUnwind : BitVec 64 → BitVec 64 → SepProp := fun sp0 => (envAt sp0).onUnwind
    let irSpec : BitVec 64 → IRCallSpec := fun _ =>
      { pre  := fun args => ⌜ArgsMatchSig spec.sig args⌝ ∗ ctx ∗ spec.pre (abiValsOfVals args)
        post := fun args rv =>
          if cfg.validRets rv then spec.post (abiValsOfVals args) (abiValsOfVals rv)
          else ∃ₛ R : SepProp, R }
    let bridgeAbi : AbiSpec :=
      { stackNeed := spec.sig.stackNeed
        pre  := fun rb => ctx ∗ spec.pre (spec.sig.readArgs rb)
        post := fun rb rb' => spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb') }
    have hdec' : checkFnDecompiledGotAt atom m hints' fn spec.sig.flavor = true :=
      checkFnDecompiledGotAt_withMaxCalleeStack mcs hdec
    have hall64' : hints'.allBlockIn64 = true := hall64
    have hentry' : hints'.blockIns[m.entry]? = some entryBin := hentryBin
    have hgotOk : GotSlotsOk m pl ctx := fun t ht => Entails.trans hgot (GotSlotsLoaded.get ht)
    have hcallees : ∀ sp0 : BitVec 64,
        CalleeAbiEnvUnwindTailSpOn env.onExit (callUnwind sp0) (callUnwind sp0) atom pl ctx mcs
          (hints'.layout.frameSize + mcs)
          (sp0 - BitVec.ofNat 64 hints'.layout.frameSize) sp0
          m.symSigs (callees sp0) (· ∈ m.liveCallOffsets) m.sretSyms spec.sig.flavor m.symSimdSigs := by
      intro sp0
      have h := v2UnwindCalleeEnv_calleeAbiEnvUnwindTailSpOn
        (env := envAt sp0) (hints := hints) (mcs := mcs) (flavor := spec.sig.flavor) hven hweak sp0
      rwa [unwindEnvWithAllocas_onExit] at h
    have hCallUnw : ∀ (sp0 pc' : BitVec 64),
        callUnwind sp0 pc' ⊢
          |==> (allocasUninit (allocaBaseOf hints'.layout sp0) hints'.layout.allocaSizes 0 ∗ env.onUnwind pc') := by
      intro sp0 pc'
      have hallEq' : fn.allocas = hints'.layout.allocaSizes := hallocEq
      rw [← hallEq']
      dsimp only [callUnwind, envAt, unwindEnvWithAllocas, unwindWithAllocas]
      cases fn.allocas with
      | nil =>
        dsimp only [allocasUninit]
        exact Entails.trans (Entails.of_eq (emp_sepConj _).symm) (bupd_intro _)
      | cons _ _ => exact bupd_intro _
    have hTailUnw : ∀ (sp0 pc' : BitVec 64), callUnwind sp0 pc' ⊢ |==> env.onUnwind pc' := by
      intro sp0 pc'
      dsimp only [callUnwind, envAt, unwindEnvWithAllocas, unwindWithAllocas]
      cases fn.allocas with
      | nil => exact bupd_intro _
      | cons _ _ => exact Entails.trans (sepConj_elim_right _ _) (bupd_intro _)
    have hbridge : FnAbiBridgeSp hints' entryBin irSpec bridgeAbi spec.sig.flavor := by
      refine { stackEq := ?_, pre_ok := ?_, post_ok := ?_ }
      · simp [bridgeAbi, hints', mcs]; omega
      · intro rb0
        have hr := regLocReadVal_eq' (rb := rb0) (locs := spec.sig.argLocs) hNoSp
        let args := spec.sig.argLocs.map (regLocReadVal' rb0)
        refine Entails.trans ?_ (sepExists_intro (fun a => ⌜valsMatchEntryLocs rb0 entryBin.ssaLocs a⌝ ∗
          (irSpec rb0.sp).pre a) args)
        refine pure_sepConj_intro_left ?_ ?_
        · rw [← hentry]; exact hr.1
        · simp only [bridgeAbi, irSpec, CallSig.readArgs]
          rw [hr.2.1]; exact pure_sepConj_intro_left hr.2.2 Entails.rfl
      · intro rb0 rb' args retVals _ hvm hret
        have hvm' : valsMatchEntryLocs rb0 (spec.sig.argLocs.map regLocToEntryLoc) args := by rwa [hentry]
        have ha := valsMatchEntryLocs_abiVals' hvm'
        have hr := valsMatchRetLocs_abiVals' hstdRet hret
        have hv : cfg.validRets retVals = true := validRetValsBoolG_iff.mpr (valsMatchRetLocs_validRets' hstdRet hret)
        simp only [irSpec, bridgeAbi, CallSig.readArgs, CallSig.readRets, hv, ↓reduceIte]
        rw [ha, hr, ← hretLocs]; exact Entails.rfl
    have hinv : ∀ (sp0 : BitVec 64), hints'.layout.checkValid = true →
        hints'.layout.frameSize + hints'.layout.maxCalleeStack ≤ sp0.toNat →
        sp0.toNat % 16 = 0 →
        (∀ (i sz : Nat), hints'.layout.allocaSizes[i]? = some sz →
          (allocaBaseOf hints'.layout sp0 i).toNat + sz ≤ USER_VA_LIMIT) →
        allocaInv (allocaBaseOf hints'.layout sp0) ∧
          (allocaBaseOf hints'.layout sp0 = allocaBaseOf hints'.layout sp0) :=
      fun sp0 hvalid hcap hsp_align hva =>
        ⟨hinv_build sp0 hvalid hnonnull hallocEq hcap hsp_align hva, rfl⟩
    have hirOk : ∀ sp0 : BitVec 64,
        VDec.IR.IRFnOkWith (fun ab => allocaInv ab ∧ ab = allocaBaseOf hints'.layout sp0)
          fn (callees sp0) (irSpec sp0) := by
      intro sp0 allocaBase args ⟨hab, habEq⟩
      subst habEq
      simp only [irSpec, VDec.IR.IRReaches, sepConj_assoc]
      refine VDec.IR.IRReaches.pure_left fun hmatch => ?_
      have hwp := hok (allocaBaseOf hints'.layout sp0) args hab hmatch
      change (ctx ∗ spec.pre (abiValsOfVals args) ∗ allocasUninit (allocaBaseOf hints'.layout sp0) fn.allocas 0) ⊢
        wpBlockUnwind (envAt sp0) cfg fn (allocaBaseOf hints'.layout sp0)
          (fun retVals => spec.post (abiValsOfVals args) (abiValsOfVals retVals) ∗
            allocasUninit (allocaBaseOf hints'.layout sp0) fn.allocas 0)
          fn.entry args
          (fun rv => spec.post (abiValsOfVals args) (abiValsOfVals rv)) at hwp
      cases hall : fn.allocas with
      | nil =>
        rw [hall] at hwp
        dsimp only
        have hir := wpBlockUnwind_sound hwp
        rw [hall, List.isEmpty_nil] at hir
        refine VDec.IR.IRReaches.mono_posts (fun rv => ?_) (fun rv => ?_) hir
        · simp only [↓reduceIte, allocasUninit, sepConj_emp]
          exact Entails.rfl
        · simp only [allocasUninit, sepConj_emp]
          exact Entails.rfl
      | cons sz rest =>
        rw [hall] at hwp
        dsimp only
        have hir := wpBlockUnwind_sound hwp
        rw [hall, List.isEmpty_cons] at hir
        refine VDec.IR.IRReaches.mono_posts (fun rv => ?_) (fun _ => Entails.rfl) hir
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases cfg.validRets rv
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact sepConj_mono_left _ (sepExists_intro (fun R : SepProp => R) _)
        · simp only [↓reduceIte]; exact Entails.rfl
    have hcallAddr : ∀ sp0 : BitVec 64,
        CalleeAddrUnwindOk env.onExit (callUnwind sp0) ctx hints'.layout.maxCalleeStack
          (callees sp0).hasCallAddr spec.sig.flavor := by
      intro sp0
      have h := v2UnwindCalleeEnv_calleeAddrUnwindOk (env := envAt sp0) (cfg := cfg) (ctx := ctx)
      rwa [unwindEnvWithAllocas_onExit] at h
    have habi := liftFnAtom_unwind_sound_tail_gotAt_sp_on
      (fun sp0 ab => allocaInv ab ∧ ab = allocaBaseOf hints'.layout sp0)
      atom m hints' fn callUnwind callUnwind callees irSpec bridgeAbi entryBin
      hctx hgotOk hdec' hall64' hentry' hcallees hCallUnw hTailUnw hbridge hinv hirOk hcallAddr
    refine unwindFnSpecAt_of_unwindAbiCallOk ?_
    intro rb cap hsp hcap
    refine Reaches.mono_pre ?_ (habi rb cap hsp hcap)
    have hp : ctx ⊢ □ ctx := Entails.of_eq (pers_eq_self ctx).symm
    have hdup : ctx ⊢ (ctx ∗ ctx) := by
      refine Entails.trans hp (Entails.trans (Entails.of_eq (pers_dup_box _)) ?_)
      exact sepConj_mono (Entails.of_eq (pers_eq_self ctx)) (Entails.of_eq (pers_eq_self ctx))
    refine Entails.trans (sepConj_mono_left _ hdup) ?_
    simp only [bridgeAbi, CallSpec.toAbiSpec, sepConj_assoc]
    rw [sepConj_left_comm ctx (regsOwn rb), sepConj_left_comm ctx (StackBelow rb.sp cap)]
    exact Entails.rfl

/-- **Core VDec V2 Unwind Soundness Theorem**: lifts a single IPM-native `FnV2OkUnwind` proof
    directly into persistent `UnwindFnSpecAt`. -/
theorem liftFn_sound_unwind_core {env : UnwindEnv} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (spec : CallSpec)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hgot : ctx ⊢ GotSlotsLoaded m.gotTargets pl)
    (hdec : checkFnDecompiledGotAt atom m hints fn spec.sig.flavor = true)
    (hchkSpec : checkFnCallSpec m hints fn spec.sig = true)
    (hweak : ∀ p ∈ m.symSigs, pl.isUndefWeakTarget p.1 = false)
    (hok : FnV2OkUnwind env
      (CallCfg.ofFn pl m hints (spec.sig.stackNeed - hints.layout.frameSize) spec.sig.flavor)
      ctx fn spec) :
    ctx ⊢ UnwindFnSpecAt env (pl.atomAddr atom.id + BitVec.ofNat 64 m.entryOff) spec :=
  liftFn_sound_unwind_core_with (AllocaBaseBoundsOk fn.allocas)
    atom m hints fn spec hctx hven hgot hdec hchkSpec hweak
    (fun sp0 hvalid hnn hallocEq hcap _ hva i sz hi => by
      rw [hallocEq] at hi
      let ⟨_, hnn'⟩ := allocaBaseOf_nonNull hvalid hnn hcap hi
      exact ⟨hnn', hva i sz hi⟩)
    hok

/-- **Exact Mod-16 Per-Alloca Core VDec V2 Unwind Soundness Theorem**: lifts an IPM-native
    `FnV2OkUnwindMod16` proof directly into persistent `UnwindFnSpecAt`. -/
theorem liftFn_sound_unwind_core_mod16 {env : UnwindEnv} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (spec : CallSpec)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hgot : ctx ⊢ GotSlotsLoaded m.gotTargets pl)
    (hdec : checkFnDecompiledGotAt atom m hints fn spec.sig.flavor = true)
    (hchkSpec : checkFnCallSpec m hints fn spec.sig = true)
    (hweak : ∀ p ∈ m.symSigs, pl.isUndefWeakTarget p.1 = false)
    (hok : FnV2OkUnwindMod16 hints.layout.allocaOffs env
      (CallCfg.ofFn pl m hints (spec.sig.stackNeed - hints.layout.frameSize) spec.sig.flavor)
      ctx fn spec) :
    ctx ⊢ UnwindFnSpecAt env (pl.atomAddr atom.id + BitVec.ofNat 64 m.entryOff) spec :=
  liftFn_sound_unwind_core_with (AllocaBaseBoundsMod16Ok fn.allocas hints.layout.allocaOffs)
    atom m hints fn spec hctx hven hgot hdec hchkSpec hweak
    (fun sp0 hvalid hnn hallocEq hcap hsp_align hva => by
      refine ⟨fun i sz hi => ?_,
        allocaBaseOf_mod16 hvalid (Nat.le_trans (Nat.le_add_right _ _) hcap) hsp_align⟩
      rw [hallocEq] at hi
      let ⟨_, hnn'⟩ := allocaBaseOf_nonNull hvalid hnn hcap hi
      exact ⟨hnn', hva i sz hi⟩)
    hok

/-- Canonical VDec V2 unwind lifting theorem: turns a single `FnV2OkUnwind` proof into
    `(CodeAtomLoaded atom pl ∗ AtomVeneersLoaded atom pl ∗ GotSlotsLoaded m.gotTargets pl ∗ extraCtx) ⊢ UnwindFnSpecAt ... spec`. -/
theorem liftFn_sound_unwind {env : UnwindEnv} {pl : LinkPlacement}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (spec : CallSpec)
    {extraCtx : SepProp} [SepPersistent extraCtx]
    (hdec : checkFnDecompiledGotAt atom m hints fn spec.sig.flavor = true)
    (hok : FnV2OkUnwind env
      (CallCfg.ofFn pl m hints (spec.sig.stackNeed - hints.layout.frameSize) spec.sig.flavor)
      (CodeAtomLoaded atom pl ∗ AtomVeneersLoaded atom pl ∗ GotSlotsLoaded m.gotTargets pl ∗ extraCtx)
      fn spec)
    (hchkSpec : checkFnCallSpec m hints fn spec.sig = true := by v2_chk_spec)
    (hstrong : allSigsStrong m.symSigs = true := by decide +kernel) :
    (CodeAtomLoaded atom pl ∗ AtomVeneersLoaded atom pl ∗ GotSlotsLoaded m.gotTargets pl ∗ extraCtx) ⊢
      UnwindFnSpecAt env (pl.atomAddr atom.id + BitVec.ofNat 64 m.entryOff) spec :=
  liftFn_sound_unwind_core atom m hints fn spec
    (sepConj_elim_left _ _)
    (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
    (Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)))
    hdec hchkSpec (allSigsStrong_ok hstrong) hok

/-- Standard `arm64-decompile` V2 unwind soundness wrapper over arbitrary persistent `ctx`:
    accepts `checkFnDecompiled`, eliminates `+ 0#64` address arithmetic, and discharges
    `GotSlotsLoaded` from `m.gotTargets = []`. -/
theorem liftFn_sound_unwind_decompiled {env : UnwindEnv} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (spec : CallSpec)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn spec.sig.flavor = true)
    (hok : FnV2OkUnwind env
      (CallCfg.ofFn pl m hints (spec.sig.stackNeed - hints.layout.frameSize) spec.sig.flavor)
      ctx fn spec)
    (hnoGot : m.gotTargets = [] := by decide +kernel)
    (hentry0 : m.entryOff = 0 := by decide +kernel)
    (hchkSpec : checkFnCallSpec m hints fn spec.sig = true := by v2_chk_spec)
    (hstrong : allSigsStrong m.symSigs = true := by decide +kernel) :
    ctx ⊢ UnwindFnSpecAt env (pl.atomAddr atom.id) spec := by
  have hgot : ctx ⊢ GotSlotsLoaded m.gotTargets pl := by
    rw [hnoGot]; unfold GotSlotsLoaded; exact affine_elim ctx
  have hcore := liftFn_sound_unwind_core atom m hints fn spec hcode hven hgot
    (checkFnDecompiledGotAt_of_checkFnDecompiled hdec hentry0)
    hchkSpec (allSigsStrong_ok hstrong) hok
  rw [hentry0, show (BitVec.ofNat 64 0) = 0#64 from rfl, BitVec.add_zero] at hcore
  exact hcore

/-- Leaf-function `arm64-decompile` V2 unwind soundness wrapper for relocation-free atoms. -/
theorem liftFn_sound_unwind_decompiled_noRelocs {env : UnwindEnv} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (spec : CallSpec)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn spec.sig.flavor = true)
    (hok : FnV2OkUnwind env
      (CallCfg.ofFn pl m hints (spec.sig.stackNeed - hints.layout.frameSize) spec.sig.flavor)
      ctx fn spec)
    (hrel : atom.relocs = [] := by decide +kernel)
    (hnoGot : m.gotTargets = [] := by decide +kernel)
    (hentry0 : m.entryOff = 0 := by decide +kernel)
    (hchkSpec : checkFnCallSpec m hints fn spec.sig = true := by v2_chk_spec)
    (hstrong : allSigsStrong m.symSigs = true := by decide +kernel) :
    ctx ⊢ UnwindFnSpecAt env (pl.atomAddr atom.id) spec :=
  liftFn_sound_unwind_decompiled atom m hints fn spec hcode
    (Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noRelocs hrel))
    hdec hok hnoGot hentry0 hchkSpec hstrong

/-- Leaf-function `arm64-decompile` V2 unwind soundness wrapper for atoms with no `.call26`/`.jump26`
    relocations. -/
theorem liftFn_sound_unwind_decompiled_noCallRelocs {env : UnwindEnv} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (spec : CallSpec)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn spec.sig.flavor = true)
    (hok : FnV2OkUnwind env
      (CallCfg.ofFn pl m hints (spec.sig.stackNeed - hints.layout.frameSize) spec.sig.flavor)
      ctx fn spec)
    (hnoCall : atom.relocs.all (fun r => decide (r.kind ≠ .call26 ∧ r.kind ≠ .jump26)) = true :=
      by decide +kernel)
    (hnoGot : m.gotTargets = [] := by decide +kernel)
    (hentry0 : m.entryOff = 0 := by decide +kernel)
    (hchkSpec : checkFnCallSpec m hints fn spec.sig = true := by v2_chk_spec)
    (hstrong : allSigsStrong m.symSigs = true := by decide +kernel) :
    ctx ⊢ UnwindFnSpecAt env (pl.atomAddr atom.id) spec :=
  liftFn_sound_unwind_decompiled atom m hints fn spec hcode
    (Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noCallRelocs hnoCall))
    hdec hok hnoGot hentry0 hchkSpec hstrong

/-- Symbolic-stack-budget `arm64-decompile` V2 unwind soundness wrapper: overrides
    `hints.layout.maxCalleeStack` with `maxCalleeStack` via `checkFnDecompiled_withMaxCalleeStack`. -/
theorem liftFn_sound_unwind_decompiled_withMaxCalleeStack {env : UnwindEnv}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (spec : CallSpec)
    (maxCalleeStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn spec.sig.flavor = true)
    (hok : FnV2OkUnwind env
      (CallCfg.ofFn pl m hints maxCalleeStack spec.sig.flavor)
      ctx fn spec)
    (hstack : spec.sig.stackNeed = hints.layout.frameSize + maxCalleeStack :=
      by dsimp only; omega)
    (hnoGot : m.gotTargets = [] := by decide +kernel)
    (hentry0 : m.entryOff = 0 := by decide +kernel)
    (hnonnull : ({ hints.layout with maxCalleeStack := maxCalleeStack } : FrameLayout).allAllocasNonNull = true :=
      by first
        | decide
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only; omega)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le _ (by decide) (by dsimp only; omega))
    (hchkShape : checkFnCallSpecShape m hints fn spec.sig.argLocs spec.sig.retLocs = true :=
      by dsimp only [CallSig.c, CallSig.sret, CallSig.mixed]; decide)
    (hstrong : allSigsStrong m.symSigs = true := by decide +kernel) :
    ctx ⊢ UnwindFnSpecAt env (pl.atomAddr atom.id) spec := by
  let hints' : FnHints := { hints with layout := { hints.layout with maxCalleeStack := maxCalleeStack } }
  have hsub : spec.sig.stackNeed - hints'.layout.frameSize = maxCalleeStack := by
    simp only [hints']; omega
  have hdec' : checkFnDecompiled atom m hints' fn spec.sig.flavor = true :=
    checkFnDecompiled_withMaxCalleeStack maxCalleeStack hdec
  have hchkSpec : checkFnCallSpec m hints' fn spec.sig = true := by
    unfold checkFnCallSpec
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨?_, ?_⟩, hchkShape⟩
    · rw [hsub]; exact hnonnull
    · simp only [hints']; omega
  have hok' : FnV2OkUnwind env
      (CallCfg.ofFn pl m hints' (spec.sig.stackNeed - hints'.layout.frameSize) spec.sig.flavor)
      ctx fn spec := by rw [hsub]; exact hok
  exact liftFn_sound_unwind_decompiled atom m hints' fn spec hcode hven hdec' hok'
    hnoGot hentry0 hchkSpec hstrong

/-- GOT-aware `arm64-decompile` V2 unwind soundness wrapper. -/
theorem liftFn_sound_unwind_decompiled_got {env : UnwindEnv} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (spec : CallSpec)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hgot : ctx ⊢ GotSlotsLoaded m.gotTargets pl)
    (hdec : checkFnDecompiledGot atom m hints fn spec.sig.flavor = true)
    (hok : FnV2OkUnwind env
      (CallCfg.ofFn pl m hints (spec.sig.stackNeed - hints.layout.frameSize) spec.sig.flavor)
      ctx fn spec)
    (hentry0 : m.entryOff = 0 := by decide +kernel)
    (hchkSpec : checkFnCallSpec m hints fn spec.sig = true := by v2_chk_spec)
    (hstrong : allSigsStrong m.symSigs = true := by decide +kernel) :
    ctx ⊢ UnwindFnSpecAt env (pl.atomAddr atom.id) spec := by
  have hcore := liftFn_sound_unwind_core atom m hints fn spec hcode hven hgot
    (checkFnDecompiledGotAt_of_checkFnDecompiledGot hdec hentry0)
    hchkSpec (allSigsStrong_ok hstrong) hok
  rw [hentry0, show (BitVec.ofNat 64 0) = 0#64 from rfl, BitVec.add_zero] at hcore
  exact hcore

/-- Mod-16 per-alloca `arm64-decompile` V2 unwind soundness wrapper. -/
theorem liftFn_sound_unwind_decompiled_mod16 {env : UnwindEnv} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (spec : CallSpec)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn spec.sig.flavor = true)
    (hok : FnV2OkUnwindMod16 hints.layout.allocaOffs env
      (CallCfg.ofFn pl m hints (spec.sig.stackNeed - hints.layout.frameSize) spec.sig.flavor)
      ctx fn spec)
    (hnoGot : m.gotTargets = [] := by decide +kernel)
    (hentry0 : m.entryOff = 0 := by decide +kernel)
    (hchkSpec : checkFnCallSpec m hints fn spec.sig = true := by v2_chk_spec)
    (hstrong : allSigsStrong m.symSigs = true := by decide +kernel) :
    ctx ⊢ UnwindFnSpecAt env (pl.atomAddr atom.id) spec := by
  have hgot : ctx ⊢ GotSlotsLoaded m.gotTargets pl := by
    rw [hnoGot]; unfold GotSlotsLoaded; exact affine_elim ctx
  have hcore := liftFn_sound_unwind_core_mod16 atom m hints fn spec hcode hven hgot
    (checkFnDecompiledGotAt_of_checkFnDecompiled hdec hentry0)
    hchkSpec (allSigsStrong_ok hstrong) hok
  rw [hentry0, show (BitVec.ofNat 64 0) = 0#64 from rfl, BitVec.add_zero] at hcore
  exact hcore

/-- Export a standard `arm64-decompile` V2 unwind proof directly to `UnwindAbiCallOk`. -/
theorem liftFn_unwindAbiCallOk_decompiled {env : UnwindEnv} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (spec : CallSpec)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn spec.sig.flavor = true)
    (hok : FnV2OkUnwind env
      (CallCfg.ofFn pl m hints (spec.sig.stackNeed - hints.layout.frameSize) spec.sig.flavor)
      ctx fn spec)
    (hnoGot : m.gotTargets = [] := by decide +kernel)
    (hentry0 : m.entryOff = 0 := by decide +kernel)
    (hchkSpec : checkFnCallSpec m hints fn spec.sig = true := by v2_chk_spec)
    (hstrong : allSigsStrong m.symSigs = true := by decide +kernel) :
    UnwindAbiCallOk env.onExit env.onUnwind (pl.atomAddr atom.id) ctx spec.toAbiSpec spec.sig.flavor :=
  unwindAbiCallOk_of_unwindFnSpecAt
    (liftFn_sound_unwind_decompiled atom m hints fn spec hcode hven hdec hok hnoGot hentry0 hchkSpec hstrong)

end VDec.V2

end

/-! ## 5. Unwind `V2ArchOps` Registration & `v2_start` Integration -/

public meta section

set_option autoImplicit false

namespace VDec.V2.Tactics

open Lean Meta Elab Tactic
open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.IPM.Engine VDec.IR VDec.V2

/-- Built-in AArch64 dual-exit unwind `V2ArchOps` descriptor. -/
def arm64UnwindV2ArchOps : V2ArchOps where
  archConst           := ``VDec.V2.arm64UnwindV2Arch
  propTy              := ``AtomSep.SepProp
  fnSpecAtConst       := ``AtomSep.ABI.V2.UnwindFnSpecAt
  callSpecType        := ``AtomSep.ABI.V2.CallSpec
  symAddrConst        := ``VDec.V2.CallCfg.symAddr
  argsMatchLocsConst  := ``VDec.V2.ArgsMatchLocs
  matchesValConst     := ``AtomSep.ABI.V2.RegLoc.matchesVal
  allocasUninitConst  := ``VDec.IR.allocasUninit
  exclFuelConst       := ``AtomSep.exclFuel
  wpBlockConst?       := some ``VDec.V2.wpBlockUnwind
  extraIrSimpConsts   := arm64V2ArchOps.extraIrSimpConsts ++
    #[``VDec.V2.unwindEnvWithAllocas, ``VDec.V2.unwindWithAllocas]
  checkCallSimpConsts := arm64V2ArchOps.checkCallSimpConsts.map (fun nm =>
    if nm == ``VDec.V2.arm64V2Arch then ``VDec.V2.arm64UnwindV2Arch else nm)

run_meta registerV2ArchOps arm64UnwindV2ArchOps

private def closeByFalseHypUnwind? (g : MVarId) (hypName : Name) : TacticM Bool := do
  let saved ← saveState
  let closed ← g.withContext do
    let some decl := (← getLCtx).findFromUserName? hypName | return false
    let hTy ← whnf (← instantiateMVars decl.type)
    if hTy.isConstOf ``False then
      let tgt ← instantiateMVars (← g.getType)
      let u ← getLevel tgt
      g.assign (mkApp2 (mkConst ``False.elim [u]) tgt decl.toExpr)
      return true
    return false
  if closed then
    return true
  restoreState saved
  return false

private def unpackEntryArgsUnwind (v2Ops : V2ArchOps) (g : MVarId) (argsName hmatchName : Name) :
    TacticM MVarId := do
  let mut g := g
  let mut curArgsName := argsName
  let mut curHmName := hmatchName
  let argsMatchId := mkIdent v2Ops.argsMatchLocsConst
  let matchesValId := mkIdent v2Ops.matchesValConst
  for idx in [:16] do
    let lookup? ← g.withContext do
      let lctx ← getLCtx
      let some aDecl := lctx.findFromUserName? curArgsName | return none
      let some mDecl := lctx.findFromUserName? curHmName | return none
      return some (aDecl.fvarId, mDecl.fvarId, (← whnf mDecl.type))
    let some (argsFVar, _hmFVar, mTy) := lookup? | break
    let done ← g.withContext do
      match mTy.getAppFnArgs with
      | (nm, #[locs, _]) =>
        if nm != v2Ops.argsMatchLocsConst then return none
        let locs ← whnf locs
        match locs.getAppFnArgs with
        | (``List.nil, _) => return some true
        | (``List.cons, _) => return some false
        | _ => return none
      | _ => return none
    match done with
    | none => break
    | some true =>
      let subs ← g.cases argsFVar #[{ varNames := [] }, { varNames := [] }]
      let #[sNil, sCons] := subs | break
      let gNil ← sNil.mvarId.withContext do
        if let some mDecl := (← getLCtx).findFromUserName? curHmName then
          sNil.mvarId.tryClear mDecl.fvarId
        else
          return sNil.mvarId
      if !(← closeByFalseHypUnwind? sCons.mvarId curHmName) then
        let _ ← evalTacticAt (← `(tactic| contradiction)) sCons.mvarId
      g := gNil
      break
    | some false =>
      let argName := Name.mkSimple s!"a{idx}"
      let restName := Name.mkSimple s!"args{idx}"
      let hm0Name := Name.mkSimple s!"_hm0_{idx}"
      let hmRestName := Name.mkSimple s!"_hmRest{idx}"
      let subs ← g.cases argsFVar
        #[{ varNames := [] }, { varNames := [`_v_tmp, restName] }]
      let #[sNil, sCons] := subs | break
      if !(← closeByFalseHypUnwind? sNil.mvarId curHmName) then
        let _ ← evalTacticAt (← `(tactic| contradiction)) sNil.mvarId
      let vSubs ← sCons.mvarId.withContext do
        let some vDecl := (← getLCtx).findFromUserName? `_v_tmp
          | throwError "unpackEntryArgsUnwind: missing `_v_tmp`"
        sCons.mvarId.cases vDecl.fvarId
          #[{ varNames := [argName] }, { varNames := [argName] },
            { varNames := [argName] }, { varNames := [argName] }]
      let mut nextGoal? : Option MVarId := none
      let hm0Id := mkIdent hm0Name
      let hmRestId := mkIdent hmRestName
      for vs in vSubs do
        let hmSubs ← vs.mvarId.withContext do
          let some mDecl := (← getLCtx).findFromUserName? curHmName
            | throwError "unpackEntryArgsUnwind: missing `{curHmName}`"
          vs.mvarId.cases mDecl.fvarId #[{ varNames := [hm0Name, hmRestName] }]
        let #[sAnd] := hmSubs
          | throwError "unpackEntryArgsUnwind: unexpected `ArgsMatchLocs` cases result"
        let gsSimp ← evalTacticAt (← `(tactic|
          try dsimp only [$argsMatchId:ident, $matchesValId:ident] at $hm0Id:ident $hmRestId:ident))
          sAnd.mvarId
        let [gSimp] := gsSimp | continue
        if ← closeByFalseHypUnwind? gSimp hm0Name then
          continue
        let hm0IsTrue ← gSimp.withContext do
          if let some hm0Decl := (← getLCtx).findFromUserName? hm0Name then
            return (← whnf (← instantiateMVars hm0Decl.type)).isConstOf ``True
          return false
        if !hm0IsTrue then
          let saved ← saveState
          let closed ← try
            let rem ← evalTacticAt (← `(tactic| nomatch $hm0Id:ident)) gSimp
            if rem.isEmpty then Pure.pure true
            else restoreState saved; Pure.pure false
          catch _ =>
            restoreState saved
            try
              let rem ← evalTacticAt (← `(tactic| contradiction)) gSimp
              if rem.isEmpty then Pure.pure true
              else restoreState saved; Pure.pure false
            catch _ =>
              restoreState saved; Pure.pure false
          if closed then continue
        let gClean ← gSimp.withContext do
          if let some hm0Decl := (← getLCtx).findFromUserName? hm0Name then
            gSimp.tryClear hm0Decl.fvarId
          else return gSimp
        if nextGoal?.isSome then
          throwError "unpackEntryArgsUnwind: multiple non-contradictory `Val` branches remained"
        nextGoal? := some gClean
      let some gNext := nextGoal? | break
      g := gNext
      curArgsName := restName
      curHmName := hmRestName
  return g

private def v2StartUnwindCore (patOpt : Option (TSyntax `ipat)) : TacticM Unit := do
  let g0 ← getMainGoal
  let fnInfo? ← g0.withContext do
    let ty := (← whnfR (← instantiateMVars (← g0.getType))).consumeMData
    match ty.getAppFnArgs with
    | (``VDec.V2.FnV2OkUnwind, #[_, _, _, fnExpr, specExpr]) =>
      return some (fnExpr, specExpr)
    | (``VDec.V2.FnV2OkUnwindWith, #[_, _, _, _, fnExpr, specExpr]) =>
      return some (fnExpr, specExpr)
    | _ => return none
  let some (fnExpr, specExpr) := fnInfo? | throwUnsupportedSyntax
  let v2Ops ← findV2ArchOps? (some (mkConst ``VDec.V2.arm64UnwindV2Arch)) (some (mkConst ``AtomSep.SepProp))
  let specUnfold? ← g0.withContext do
    match specExpr.getAppFn.constName? with
    | some sn => if ← isReducible sn then return some sn else return none
    | none => return none
  let (_, g1) ← g0.intro `allocaBase
  let (_, g2) ← g1.intro `args
  let (_, g3) ← g2.intro `hab
  let (_, g4) ← g3.intro `hmatch
  let g5 ← unpackEntryArgsUnwind v2Ops g4 `args `hmatch
  let mut g ← g5.withContext do
    let proj ← mkAppM ``VDec.IR.IRFn.allocas #[fnExpr]
    let allocasVal ← whnf proj
    let ty5 ← instantiateMVars (← g5.getType)
    let ty5' := ty5.replace fun e => if e == proj then some allocasVal else none
    if ty5' != ty5 then g5.replaceTargetDefEq ty5' else return g5
  g ← g.withContext do
    let mut thms : SimpTheorems := {}
    thms ← thms.addDeclToUnfold ``VDec.V2.unwindEnvWithAllocas
    thms ← thms.addDeclToUnfold ``VDec.V2.unwindWithAllocas
    if let some sn := specUnfold? then
      thms ← thms.addDeclToUnfold sn
    let sctx ← Simp.mkContext (config := { zeta := false, beta := true, iota := true, proj := true })
      (simpTheorems := #[thms])
    let ty ← instantiateMVars (← g.getType)
    let (ty', _) ← dsimp ty sctx
    if ty' != ty then g.replaceTargetDefEq ty' else return g
  replaceMainGoal [g]
  match patOpt with
  | none => evalTactic (← `(tactic| v2_start))
  | some pat => evalTactic (← `(tactic| v2_start as $pat))

/-- Extend `v2_start` and `v2_start as pat` for `FnV2OkUnwind` / `FnV2OkUnwindWith` /
    `FnV2OkUnwindMod16` goals, falling through to `TacticsGeneric`'s handlers on all other goals. -/
elab_rules : tactic
  | `(tactic| v2_start) => v2StartUnwindCore none
  | `(tactic| v2_start as $pat:ipat) => v2StartUnwindCore (some pat)

end VDec.V2.Tactics

end
