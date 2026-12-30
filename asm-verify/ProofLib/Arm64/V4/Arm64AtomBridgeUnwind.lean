/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2.Unwind
public import ProofLib.Arm64.V4.Arm64AtomBridge

import ProofLib.Core.V4.WP.Algebra
import ProofLib.Arm64.Sep.Tactics

/-!
# Dual-Exit Unwind Lowering Bridges for V4 `CodeAtom`s (`ProofLib.Arm64.V4.Arm64AtomBridgeUnwind`)

Lifts existing placement-generic Cert 1 certificates (`checkArm64Atom = true` and
`checkArm64AtomPartialProgress = true`) with **zero** TCB edits, **zero** decompiler changes,
and **zero** certificate regeneration into dual-exit `UnwindFnSpecAt` / `UnwindAbiCallOk`
soundness theorems supporting non-local control transfers (such as `setjmp`/`longjmp` or
exception unwinding):

- **Caller frame preservation**: Every call site frames `StackBelow` and reclaims the current
  function's own stack frame (all spill slots, padding, and local allocas) into `StackBelow rb.sp cap`
  on both normal return and unwind.
- **No `stopAllowed` world-reentry for unwind**: Unwind exits directly through
  `AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, onUnwind⟩`. In partial-correctness bridges
  (`lowerSoundPartialUnwindWith`), `stopAllowed (partialStop onExit)` is used strictly for
  non-terminating loops.
- **Seamless V2 ↔ V4 composition**: Exported certificates compose with L2 refinement passes
  (`.of_refines`) and discharge directly into `UnwindAbiCallOk` and persistent `UnwindFnSpecAt`.

- **Layer / Role**: Untrusted AArch64 V4 unwind bridge (`prooflib-arm64`, `Role::Proof`, `0 TCB`).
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

private theorem callConvToCallSig?_flavor {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {flavor : AbiFlavor} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig) :
    sig.flavor = flavor := by
  unfold callConvToCallSig? at hSig
  cases hA : cc.argLocs.mapM arm64LocToRegLoc? with
  | none => simp [hA, callConvToCallSigAux] at hSig
  | some a =>
      cases hR : cc.retLocs.mapM arm64LocToRegLoc? with
      | none => simp [hA, hR, callConvToCallSigAux] at hSig
      | some r =>
          simp [hA, hR, callConvToCallSigAux] at hSig
          rw [← hSig]

public section

/-! ## 1. Dual-Exit Soundness Certificates (`Arm64AbiLowerSound*Unwind*`) -/

/-- Dual-exit total-correctness soundness certificate without `tpidrOwn` ownership obligations,
    where `envCtx` may depend on the carved alloca base map `ab`. Execution from `entry` either
    returns normally to `rb.x30` preserving `CalleeSavedPreservedFor flavor` and
    `StackBelow rb.sp cap`, or unwinds to some `pc'` with `StackBelow rb.sp cap ∗ onUnwind pc'`. -/
@[expose] def Arm64AbiLowerSoundTermUnwindNoTpidrWithEnv
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (onUnwind : BitVec 64 → SepProp)
    (entry : BitVec 64) (ctx : SepProp)
    (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx) (cc : CallConv Arm64Loc)
    (stackNeed : Nat) (flavor : AbiFlavor)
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
              (wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fn ab
                (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                (fun out _ => onExit out) (readCallConvArgs cc rb))))
        (fun pc' =>
          (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp cap ∗
            (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∨ₛ
          (StackBelow rb.sp cap ∗ onUnwind pc'))

/-- Dual-exit total-correctness soundness certificate without `tpidrOwn` ownership obligations. -/
@[expose] def Arm64AbiLowerSoundTermUnwindNoTpidrWith
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (onUnwind : BitVec 64 → SepProp)
    (entry : BitVec 64) (ctx : SepProp)
    (envCtx : Arm64EnvCtx) (cc : CallConv Arm64Loc) (stackNeed : Nat) (flavor : AbiFlavor)
    (abPred : (AllocaId → BitVec 64) → Prop) (fn : V4Fn) : Prop :=
  Arm64AbiLowerSoundTermUnwindNoTpidrWithEnv onExit onUnwind entry ctx (fun _ => envCtx)
    cc stackNeed flavor abPred fn

/-- Dual-exit total-correctness soundness certificate threading read-only `tpidrOwn .discarded tp`. -/
@[expose] def Arm64AbiLowerSoundTermUnwindTpidrWith
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (onUnwind : BitVec 64 → SepProp)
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
              (wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
                (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                (fun out _ => onExit out) (readCallConvArgs cc rb)))) ∗
          tpidrOwn .discarded tp)
        (fun pc' =>
          ((⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp cap ∗
            (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∨ₛ
           (StackBelow rb.sp cap ∗ onUnwind pc')) ∗
          tpidrOwn .discarded tp)

/-- Dual-exit partial-correctness soundness certificate without `tpidrOwn` ownership obligations,
    where `envCtx` may depend on the carved alloca base map `ab`. `stopAllowed (partialStop onExit)`
    is used solely for non-terminating loops; unwind exits through `StackBelow rb.sp cap ∗ onUnwind pc'`. -/
@[expose] def Arm64AbiLowerSoundPartialUnwindNoTpidrWithEnv
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (onUnwind : BitVec 64 → SepProp)
    (entry : BitVec 64) (ctx : SepProp)
    (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx) (cc : CallConv Arm64Loc)
    (stackNeed : Nat) (flavor : AbiFlavor)
    (abPred : (AllocaId → BitVec 64) → Prop) (fn : V4Fn) : Prop :=
  ∀ (tp : BitVec 64) (rb : MachineRegs)
    (cap : Nat) (post tailPost : List Val → SepProp),
    rb.sp.toNat % 16 = 0 → stackNeed ≤ cap →
    ∃ ab : AllocaId → BitVec 64,
      abPred ab ∧
      Reaches onExit entry
        (stopAllowed (partialStop onExit) ∗
          ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (allocaRes fn.allocas ab -∗
            wpFnPartial arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fn ab
              (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
              (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
              (fun out _ => onExit out) (readCallConvArgs cc rb)))
        (fun pc' =>
          (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp cap ∗
            (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∨ₛ
          (StackBelow rb.sp cap ∗ onUnwind pc'))

/-- Dual-exit partial-correctness soundness certificate without `tpidrOwn` ownership obligations. -/
@[expose] def Arm64AbiLowerSoundPartialUnwindNoTpidrWith
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (onUnwind : BitVec 64 → SepProp)
    (entry : BitVec 64) (ctx : SepProp)
    (envCtx : Arm64EnvCtx) (cc : CallConv Arm64Loc) (stackNeed : Nat) (flavor : AbiFlavor)
    (abPred : (AllocaId → BitVec 64) → Prop) (fn : V4Fn) : Prop :=
  Arm64AbiLowerSoundPartialUnwindNoTpidrWithEnv onExit onUnwind entry ctx (fun _ => envCtx)
    cc stackNeed flavor abPred fn

/-- Dual-exit partial-correctness soundness certificate threading read-only `tpidrOwn .discarded tp`. -/
@[expose] def Arm64AbiLowerSoundPartialUnwindTpidrWith
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (onUnwind : BitVec 64 → SepProp)
    (entry : BitVec 64) (ctx : SepProp)
    (envCtx : Arm64EnvCtx) (cc : CallConv Arm64Loc) (stackNeed : Nat) (flavor : AbiFlavor)
    (abPred : (AllocaId → BitVec 64) → Prop) (fn : V4Fn) : Prop :=
  ∀ (tp : BitVec 64) (rb : MachineRegs)
    (cap : Nat) (post tailPost : List Val → SepProp),
    rb.sp.toNat % 16 = 0 → stackNeed ≤ cap →
    ∃ ab : AllocaId → BitVec 64,
      abPred ab ∧
      Reaches onExit entry
        (stopAllowed (partialStop onExit) ∗
          ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
            (allocaRes fn.allocas ab -∗
              wpFnPartial arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
                (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                (fun out _ => onExit out) (readCallConvArgs cc rb))) ∗
           tpidrOwn .discarded tp))
        (fun pc' =>
          ((⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp cap ∗
            (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∨ₛ
           (StackBelow rb.sp cap ∗ onUnwind pc')) ∗
          tpidrOwn .discarded tp)

/-! ## 2. L2 Refinement Composition (`.of_refines`) -/

/-- Compose an `.erased` `FnRefinesTerm` L2 pass with `Arm64AbiLowerSoundTermUnwindNoTpidrWithEnv`. -/
theorem Arm64AbiLowerSoundTermUnwindNoTpidrWithEnv.of_refines
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {entry : BitVec 64} {ctx ctxRef : SepProp} [SepPersistent ctx]
    {hPers : arm64V4Arch.logic.Persistent ctxRef}
    {envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx} {cc : CallConv Arm64Loc}
    {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fnHi fnLo : V4Fn}
    (hAlloc : fnHi.allocas = fnLo.allocas) (hCtx : ctx ⊢ ctxRef)
    (hRef : FnRefinesTerm arm64V4Arch .erased ctxRef hPers fnHi fnLo)
    (hLower : Arm64AbiLowerSoundTermUnwindNoTpidrWithEnv onExit onUnwind entry ctx envCtx cc
      stackNeed flavor abPred fnLo) :
    Arm64AbiLowerSoundTermUnwindNoTpidrWithEnv onExit onUnwind entry ctx envCtx cc
      stackNeed flavor abPred fnHi := by
  intro tp rb cap post tailPost hsp hcap
  obtain ⟨ab, hAb, hReach⟩ := hLower tp rb cap post tailPost hsp hcap
  refine ⟨ab, hAb, Reaches.mono_pre ?_ hReach⟩
  have hStep := hRef (envCtx ab) { tlsBase := tp } ab
    (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
    (fun rets => |==> (allocaRes fnLo.allocas ab ∗ tailPost rets))
    (fun out _ => onExit out) (readCallConvArgs cc rb)
  have hDup : ctx ⊢ ctx ∗ □ ctxRef :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono_right ctx (Entails.trans (SepPersistent.persistent (P := ctx)) (pers_mono hCtx)))
  have hWand :
      (□ ctxRef ∗ (allocaRes fnHi.allocas ab -∗
        uninitBupd arm64V4Arch.logic
          (wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fnHi ab
            (fun rets => |==> (allocaRes fnHi.allocas ab ∗ post rets))
            (fun rets => |==> (allocaRes fnHi.allocas ab ∗ tailPost rets))
            (fun out _ => onExit out) (readCallConvArgs cc rb)))) ⊢
      (allocaRes fnLo.allocas ab -∗
        uninitBupd arm64V4Arch.logic
          (wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fnLo ab
            (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
            (fun rets => |==> (allocaRes fnLo.allocas ab ∗ tailPost rets))
            (fun out _ => onExit out) (readCallConvArgs cc rb))) := by
    rw [hAlloc]
    refine sepImp_intro ?_
    refine Entails.trans (by sep_perm) ?_
    refine Entails.trans (sepConj_mono_right _ (sepImp_elim (Entails.refl _))) ?_
    exact Entails.trans (uninitBupd_frame_l arm64V4Arch.logic (□ ctxRef) _)
      (uninitBupd_mono arm64V4Arch.logic hStep)
  refine Entails.trans (sepConj_mono_left _ hDup)
    (Entails.trans (by sep_perm)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hWand))))

/-- Compose an `.erased` `FnRefinesTerm` L2 pass with `Arm64AbiLowerSoundTermUnwindNoTpidrWith`. -/
theorem Arm64AbiLowerSoundTermUnwindNoTpidrWith.of_refines
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {entry : BitVec 64} {ctx ctxRef : SepProp} [SepPersistent ctx]
    {hPers : arm64V4Arch.logic.Persistent ctxRef}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fnHi fnLo : V4Fn}
    (hAlloc : fnHi.allocas = fnLo.allocas) (hCtx : ctx ⊢ ctxRef)
    (hRef : FnRefinesTerm arm64V4Arch .erased ctxRef hPers fnHi fnLo)
    (hLower : Arm64AbiLowerSoundTermUnwindNoTpidrWith onExit onUnwind entry ctx envCtx cc
      stackNeed flavor abPred fnLo) :
    Arm64AbiLowerSoundTermUnwindNoTpidrWith onExit onUnwind entry ctx envCtx cc
      stackNeed flavor abPred fnHi :=
  Arm64AbiLowerSoundTermUnwindNoTpidrWithEnv.of_refines hAlloc hCtx hRef hLower

/-- Compose an `.erased` `FnRefinesTerm` L2 pass with `Arm64AbiLowerSoundTermUnwindTpidrWith`. -/
theorem Arm64AbiLowerSoundTermUnwindTpidrWith.of_refines
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {entry : BitVec 64} {ctx ctxRef : SepProp} [SepPersistent ctx]
    {hPers : arm64V4Arch.logic.Persistent ctxRef}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fnHi fnLo : V4Fn}
    (hAlloc : fnHi.allocas = fnLo.allocas) (hCtx : ctx ⊢ ctxRef)
    (hRef : FnRefinesTerm arm64V4Arch .erased ctxRef hPers fnHi fnLo)
    (hLower : Arm64AbiLowerSoundTermUnwindTpidrWith onExit onUnwind entry ctx envCtx cc
      stackNeed flavor abPred fnLo) :
    Arm64AbiLowerSoundTermUnwindTpidrWith onExit onUnwind entry ctx envCtx cc
      stackNeed flavor abPred fnHi := by
  intro tp rb cap post tailPost hsp hcap
  obtain ⟨ab, hAb, hReach⟩ := hLower tp rb cap post tailPost hsp hcap
  refine ⟨ab, hAb, Reaches.mono_pre ?_ hReach⟩
  have hStep := hRef envCtx { tlsBase := tp } ab
    (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
    (fun rets => |==> (allocaRes fnLo.allocas ab ∗ tailPost rets))
    (fun out _ => onExit out) (readCallConvArgs cc rb)
  have hDup : ctx ⊢ ctx ∗ □ ctxRef :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono_right ctx (Entails.trans (SepPersistent.persistent (P := ctx)) (pers_mono hCtx)))
  have hWand :
      (□ ctxRef ∗ (allocaRes fnHi.allocas ab -∗
        uninitBupd arm64V4Arch.logic
          (wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fnHi ab
            (fun rets => |==> (allocaRes fnHi.allocas ab ∗ post rets))
            (fun rets => |==> (allocaRes fnHi.allocas ab ∗ tailPost rets))
            (fun out _ => onExit out) (readCallConvArgs cc rb)))) ⊢
      (allocaRes fnLo.allocas ab -∗
        uninitBupd arm64V4Arch.logic
          (wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fnLo ab
            (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
            (fun rets => |==> (allocaRes fnLo.allocas ab ∗ tailPost rets))
            (fun out _ => onExit out) (readCallConvArgs cc rb))) := by
    rw [hAlloc]
    refine sepImp_intro ?_
    refine Entails.trans (by sep_perm) ?_
    refine Entails.trans (sepConj_mono_right _ (sepImp_elim (Entails.refl _))) ?_
    exact Entails.trans (uninitBupd_frame_l arm64V4Arch.logic (□ ctxRef) _)
      (uninitBupd_mono arm64V4Arch.logic hStep)
  refine sepConj_mono_left _ (Entails.trans (sepConj_mono_left _ hDup)
    (Entails.trans (by sep_perm)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hWand)))))

/-- Compose an `.erased` `FnRefinesPartial` L2 pass with `Arm64AbiLowerSoundPartialUnwindNoTpidrWithEnv`. -/
theorem Arm64AbiLowerSoundPartialUnwindNoTpidrWithEnv.of_refines
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {entry : BitVec 64} {ctx ctxRef : SepProp} [SepPersistent ctx]
    {hPers : arm64V4Arch.logic.Persistent ctxRef}
    {envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx} {cc : CallConv Arm64Loc}
    {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fnHi fnLo : V4Fn}
    (hAlloc : fnHi.allocas = fnLo.allocas) (hCtx : ctx ⊢ ctxRef)
    (hRef : FnRefinesPartial arm64V4Arch .erased ctxRef hPers fnHi fnLo)
    (hLower : Arm64AbiLowerSoundPartialUnwindNoTpidrWithEnv onExit onUnwind entry ctx envCtx cc
      stackNeed flavor abPred fnLo) :
    Arm64AbiLowerSoundPartialUnwindNoTpidrWithEnv onExit onUnwind entry ctx envCtx cc
      stackNeed flavor abPred fnHi := by
  intro tp rb cap post tailPost hsp hcap
  obtain ⟨ab, hAb, hReach⟩ := hLower tp rb cap post tailPost hsp hcap
  refine ⟨ab, hAb, Reaches.mono_pre ?_ hReach⟩
  have hStep := hRef (envCtx ab) { tlsBase := tp } ab
    (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
    (fun rets => |==> (allocaRes fnLo.allocas ab ∗ tailPost rets))
    (fun out _ => onExit out) (readCallConvArgs cc rb)
  have hDup : ctx ⊢ ctx ∗ □ ctxRef :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono_right ctx (Entails.trans (SepPersistent.persistent (P := ctx)) (pers_mono hCtx)))
  have hWand :
      (□ ctxRef ∗ (allocaRes fnHi.allocas ab -∗
        wpFnPartial arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fnHi ab
          (fun rets => |==> (allocaRes fnHi.allocas ab ∗ post rets))
          (fun rets => |==> (allocaRes fnHi.allocas ab ∗ tailPost rets))
          (fun out _ => onExit out) (readCallConvArgs cc rb))) ⊢
      (allocaRes fnLo.allocas ab -∗
        wpFnPartial arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fnLo ab
          (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
          (fun rets => |==> (allocaRes fnLo.allocas ab ∗ tailPost rets))
          (fun out _ => onExit out) (readCallConvArgs cc rb)) := by
    rw [hAlloc]
    refine sepImp_intro ?_
    refine Entails.trans (by sep_perm) ?_
    exact Entails.trans (sepConj_mono_right _ (sepImp_elim (Entails.refl _))) hStep
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hDup))
    (Entails.trans (by sep_perm)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hWand)))))

/-- Compose an `.erased` `FnRefinesPartial` L2 pass with `Arm64AbiLowerSoundPartialUnwindNoTpidrWith`. -/
theorem Arm64AbiLowerSoundPartialUnwindNoTpidrWith.of_refines
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {entry : BitVec 64} {ctx ctxRef : SepProp} [SepPersistent ctx]
    {hPers : arm64V4Arch.logic.Persistent ctxRef}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fnHi fnLo : V4Fn}
    (hAlloc : fnHi.allocas = fnLo.allocas) (hCtx : ctx ⊢ ctxRef)
    (hRef : FnRefinesPartial arm64V4Arch .erased ctxRef hPers fnHi fnLo)
    (hLower : Arm64AbiLowerSoundPartialUnwindNoTpidrWith onExit onUnwind entry ctx envCtx cc
      stackNeed flavor abPred fnLo) :
    Arm64AbiLowerSoundPartialUnwindNoTpidrWith onExit onUnwind entry ctx envCtx cc
      stackNeed flavor abPred fnHi :=
  Arm64AbiLowerSoundPartialUnwindNoTpidrWithEnv.of_refines hAlloc hCtx hRef hLower

/-- Compose an `.erased` `FnRefinesPartial` L2 pass with `Arm64AbiLowerSoundPartialUnwindTpidrWith`. -/
theorem Arm64AbiLowerSoundPartialUnwindTpidrWith.of_refines
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {entry : BitVec 64} {ctx ctxRef : SepProp} [SepPersistent ctx]
    {hPers : arm64V4Arch.logic.Persistent ctxRef}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fnHi fnLo : V4Fn}
    (hAlloc : fnHi.allocas = fnLo.allocas) (hCtx : ctx ⊢ ctxRef)
    (hRef : FnRefinesPartial arm64V4Arch .erased ctxRef hPers fnHi fnLo)
    (hLower : Arm64AbiLowerSoundPartialUnwindTpidrWith onExit onUnwind entry ctx envCtx cc
      stackNeed flavor abPred fnLo) :
    Arm64AbiLowerSoundPartialUnwindTpidrWith onExit onUnwind entry ctx envCtx cc
      stackNeed flavor abPred fnHi := by
  intro tp rb cap post tailPost hsp hcap
  obtain ⟨ab, hAb, hReach⟩ := hLower tp rb cap post tailPost hsp hcap
  refine ⟨ab, hAb, Reaches.mono_pre ?_ hReach⟩
  have hStep := hRef envCtx { tlsBase := tp } ab
    (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
    (fun rets => |==> (allocaRes fnLo.allocas ab ∗ tailPost rets))
    (fun out _ => onExit out) (readCallConvArgs cc rb)
  have hDup : ctx ⊢ ctx ∗ □ ctxRef :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono_right ctx (Entails.trans (SepPersistent.persistent (P := ctx)) (pers_mono hCtx)))
  have hWand :
      (□ ctxRef ∗ (allocaRes fnHi.allocas ab -∗
        wpFnPartial arm64V4Arch .erased envCtx { tlsBase := tp } fnHi ab
          (fun rets => |==> (allocaRes fnHi.allocas ab ∗ post rets))
          (fun rets => |==> (allocaRes fnHi.allocas ab ∗ tailPost rets))
          (fun out _ => onExit out) (readCallConvArgs cc rb))) ⊢
      (allocaRes fnLo.allocas ab -∗
        wpFnPartial arm64V4Arch .erased envCtx { tlsBase := tp } fnLo ab
          (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
          (fun rets => |==> (allocaRes fnLo.allocas ab ∗ tailPost rets))
          (fun out _ => onExit out) (readCallConvArgs cc rb)) := by
    rw [hAlloc]
    refine sepImp_intro ?_
    refine Entails.trans (by sep_perm) ?_
    exact Entails.trans (sepConj_mono_right _ (sepImp_elim (Entails.refl _))) hStep
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_left _ hDup)))
    (Entails.trans (by sep_perm)
      (sepConj_mono_right _ (sepConj_mono_left _
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hWand))))))

/-! ## 3. `UnwindAbiCallOk` & `UnwindFnSpecAt` Composition Adapters -/

/-- Lift an ordinary (non-unwinding) `FnSpecAt` over a `V4CallSpec` directly into `UnwindFnSpecAt`
    for any unwind postcondition. -/
theorem unwindFnSpecAt_of_fnSpecAt_v4CallSpec
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {entry : BitVec 64} {sig : CallSig} {spec : V4CallSpec SepProp} :
    FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) ⊢
      UnwindFnSpecAt ⟨onExit, onUnwind⟩ entry (V4CallSpec.toCallSpec sig spec) :=
  UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, onUnwind⟩)

/-- Frame the current function's `allocaRes allocas ab` across a callee's `UnwindFnSpecAt`,
    adapting its unwind postcondition from `onUnwind` to `v4CallUnwind allocas ab onUnwind`. -/
theorem unwindFnSpecAt_frame_v4CallUnwind
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {entry : BitVec 64} {allocas : List AllocaSlot} {ab : AllocaId → BitVec 64}
    (spec : CallSpec) :
    UnwindFnSpecAt ⟨onExit, onUnwind⟩ entry spec ⊢
      UnwindFnSpecAt ⟨onExit, v4CallUnwind allocas ab onUnwind⟩ entry
        (spec.frame (allocaRes allocas ab)) := by
  refine Entails.trans (UnwindFnSpecAt.frame spec (allocaRes allocas ab)) ?_
  exact UnwindFnSpecAt.mono_unwind (fun pc' => by dsimp only; rw [v4CallUnwind_eq]; sep_perm)

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermUnwindNoTpidrWithEnv` into `UnwindAbiCallOk`. -/
theorem unwindAbiCallOk_of_abiLowerSoundTermUnwindNoTpidrWithEnv
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {entry : BitVec 64} {ctx : SepProp}
    {envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundTermUnwindNoTpidrWithEnv onExit onUnwind entry ctx envCtx cc
      stackNeed flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    UnwindAbiCallOk onExit onUnwind entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) flavor := by
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec]
  let args := readCallConvArgs cc rb
  obtain ⟨ab, hAb, hReach⟩ := hLower 0#64 rb cap (spec.post args) (spec.post args) hsp hcap
  refine Reaches.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepImp_intro (Entails.trans (hWp args ab hAb) (uninitBupd_intro arm64V4Arch.logic _))))))
    (fun pc' => sepOr_elim
      (Entails.trans (sepConj_mono_right _ (sepExists_mono fun rb' =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepOr_elim (Entails.refl _) (Entails.refl _))))))
        (sepOr_intro_left _ _))
      (sepOr_intro_right _ _))
    hReach

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermUnwindNoTpidrWithEnv` directly into persistent
    `AtomSep.ABI.V2.UnwindFnSpecAt` for V2 ↔ V4 composition. -/
theorem unwindFnSpecAt_of_abiLowerSoundTermUnwindNoTpidrWithEnv
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : V4CallSpec SepProp} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermUnwindNoTpidrWithEnv onExit onUnwind entry ctx envCtx cc
      stackNeed flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    ctx ⊢ UnwindFnSpecAt ⟨onExit, onUnwind⟩ entry (V4CallSpec.toCallSpec sig spec) := by
  have hFlav : sig.flavor = flavor := callConvToCallSig?_flavor hSig
  apply unwindFnSpecAt_of_unwindAbiCallOk
  rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
  dsimp only [V4CallSpec.toCallSpec]; rw [hFlav]
  exact unwindAbiCallOk_of_abiLowerSoundTermUnwindNoTpidrWithEnv hLower hWp

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermUnwindNoTpidrWith` into `UnwindAbiCallOk`. -/
theorem unwindAbiCallOk_of_abiLowerSoundTermUnwindNoTpidrWith
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundTermUnwindNoTpidrWith onExit onUnwind entry ctx envCtx cc
      stackNeed flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    UnwindAbiCallOk onExit onUnwind entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) flavor :=
  unwindAbiCallOk_of_abiLowerSoundTermUnwindNoTpidrWithEnv hLower hWp

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermUnwindNoTpidrWith` into persistent `UnwindFnSpecAt`. -/
theorem unwindFnSpecAt_of_abiLowerSoundTermUnwindNoTpidrWith
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : V4CallSpec SepProp} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermUnwindNoTpidrWith onExit onUnwind entry ctx envCtx cc
      stackNeed flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    ctx ⊢ UnwindFnSpecAt ⟨onExit, onUnwind⟩ entry (V4CallSpec.toCallSpec sig spec) :=
  unwindFnSpecAt_of_abiLowerSoundTermUnwindNoTpidrWithEnv hSig hLower hWp

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermUnwindTpidrWith` into `UnwindAbiCallOk` when
    persistent `ctx` already implies `tpidrOwn .discarded tp`. -/
theorem unwindAbiCallOk_of_abiLowerSoundTermUnwindTpidrWith_ctx
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {entry tp : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : V4CallSpec SepProp}
    (hTp : ctx ⊢ tpidrOwn .discarded tp)
    (hLower : Arm64AbiLowerSoundTermUnwindTpidrWith onExit onUnwind entry ctx envCtx cc
      stackNeed flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    UnwindAbiCallOk onExit onUnwind entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) flavor := by
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec]
  let args := readCallConvArgs cc rb
  obtain ⟨ab, hAb, hReach⟩ := hLower tp rb cap (spec.post args) (spec.post args) hsp hcap
  have hDup : ctx ⊢ ctx ∗ tpidrOwn .discarded tp :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hTp)
  refine Reaches.conseq ?_ (fun pc' => Entails.trans (sepConj_elim_left _ _) ?_) hReach
  · refine Entails.trans (sepConj_mono_left _ hDup) ?_
    refine Entails.trans (Q := (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre args) ∗
        tpidrOwn .discarded tp) (by sep_perm) ?_
    exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepImp_intro (Entails.trans (hWp args ab hAb) (uninitBupd_intro arm64V4Arch.logic _))))))
  · exact sepOr_elim
      (Entails.trans (sepConj_mono_right _ (sepExists_mono fun rb' =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepOr_elim (Entails.refl _) (Entails.refl _))))))
        (sepOr_intro_left _ _))
      (sepOr_intro_right _ _)

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermUnwindTpidrWith` directly into persistent
    `UnwindFnSpecAt` when persistent `ctx` implies `tpidrOwn .discarded tp`. -/
theorem unwindFnSpecAt_of_abiLowerSoundTermUnwindTpidrWith_ctx
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {entry tp : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : V4CallSpec SepProp} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hTp : ctx ⊢ tpidrOwn .discarded tp)
    (hLower : Arm64AbiLowerSoundTermUnwindTpidrWith onExit onUnwind entry ctx envCtx cc
      stackNeed flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    ctx ⊢ UnwindFnSpecAt ⟨onExit, onUnwind⟩ entry (V4CallSpec.toCallSpec sig spec) := by
  have hFlav : sig.flavor = flavor := callConvToCallSig?_flavor hSig
  apply unwindFnSpecAt_of_unwindAbiCallOk
  rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
  dsimp only [V4CallSpec.toCallSpec]; rw [hFlav]
  exact unwindAbiCallOk_of_abiLowerSoundTermUnwindTpidrWith_ctx hTp hLower hWp

/-- Lift `wpFnPartial` + `Arm64AbiLowerSoundPartialUnwindNoTpidrWithEnv` into `UnwindAbiCallOk`
    under `stopAllowed (partialStop onExit) ∗ ctx`. -/
theorem unwindAbiCallOk_of_abiLowerSoundPartialUnwindNoTpidrWithEnv
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {entry : BitVec 64} {ctx : SepProp}
    {envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundPartialUnwindNoTpidrWithEnv onExit onUnwind entry ctx envCtx cc
      stackNeed flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (stopAllowed (partialStop onExit) ∗ spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnPartial arm64V4Arch .erased (envCtx ab) { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    UnwindAbiCallOk onExit onUnwind entry (stopAllowed (partialStop onExit) ∗ ctx)
      (V4CallSpec.toAbiSpec cc stackNeed spec) flavor := by
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec]
  let args := readCallConvArgs cc rb
  obtain ⟨ab, hAb, hReach⟩ := hLower 0#64 rb cap (spec.post args) (spec.post args) hsp hcap
  have hDup : stopAllowed (partialStop onExit) ⊢
      stopAllowed (partialStop onExit) ∗ stopAllowed (partialStop onExit) :=
    Entails.of_eq (pers_dup _)
  refine Reaches.conseq ?_ (fun pc' => sepOr_elim
    (Entails.trans (sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepOr_elim (Entails.refl _) (Entails.refl _))))))
      (sepOr_intro_left _ _))
    (sepOr_intro_right _ _)) hReach
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hDup)) ?_
  refine Entails.trans (Q := stopAllowed (partialStop onExit) ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      (stopAllowed (partialStop onExit) ∗ spec.pre args)) (by sep_perm) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
  exact sepImp_intro (Entails.trans (by sep_perm) (hWp args ab hAb))

/-- Lift `wpFnPartial` + `Arm64AbiLowerSoundPartialUnwindNoTpidrWithEnv` into persistent
    `UnwindFnSpecAt` under `stopAllowed (partialStop onExit) ∗ ctx`. -/
theorem unwindFnSpecAt_of_abiLowerSoundPartialUnwindNoTpidrWithEnv
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : V4CallSpec SepProp} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundPartialUnwindNoTpidrWithEnv onExit onUnwind entry ctx envCtx cc
      stackNeed flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (stopAllowed (partialStop onExit) ∗ spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnPartial arm64V4Arch .erased (envCtx ab) { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    (stopAllowed (partialStop onExit) ∗ ctx) ⊢
      UnwindFnSpecAt ⟨onExit, onUnwind⟩ entry (V4CallSpec.toCallSpec sig spec) := by
  have hFlav : sig.flavor = flavor := callConvToCallSig?_flavor hSig
  apply unwindFnSpecAt_of_unwindAbiCallOk
  rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
  dsimp only [V4CallSpec.toCallSpec]; rw [hFlav]
  exact unwindAbiCallOk_of_abiLowerSoundPartialUnwindNoTpidrWithEnv hLower hWp

/-- Lift `wpFnPartial` + `Arm64AbiLowerSoundPartialUnwindNoTpidrWith` into `UnwindAbiCallOk`. -/
theorem unwindAbiCallOk_of_abiLowerSoundPartialUnwindNoTpidrWith
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundPartialUnwindNoTpidrWith onExit onUnwind entry ctx envCtx cc
      stackNeed flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (stopAllowed (partialStop onExit) ∗ spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnPartial arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    UnwindAbiCallOk onExit onUnwind entry (stopAllowed (partialStop onExit) ∗ ctx)
      (V4CallSpec.toAbiSpec cc stackNeed spec) flavor :=
  unwindAbiCallOk_of_abiLowerSoundPartialUnwindNoTpidrWithEnv hLower hWp

/-- Lift `wpFnPartial` + `Arm64AbiLowerSoundPartialUnwindNoTpidrWith` into persistent `UnwindFnSpecAt`. -/
theorem unwindFnSpecAt_of_abiLowerSoundPartialUnwindNoTpidrWith
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : V4CallSpec SepProp} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundPartialUnwindNoTpidrWith onExit onUnwind entry ctx envCtx cc
      stackNeed flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (stopAllowed (partialStop onExit) ∗ spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnPartial arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    (stopAllowed (partialStop onExit) ∗ ctx) ⊢
      UnwindFnSpecAt ⟨onExit, onUnwind⟩ entry (V4CallSpec.toCallSpec sig spec) :=
  unwindFnSpecAt_of_abiLowerSoundPartialUnwindNoTpidrWithEnv hSig hLower hWp

/-- Lift `wpFnPartial` + `Arm64AbiLowerSoundPartialUnwindTpidrWith` into `UnwindAbiCallOk` when
    persistent `ctx` implies `tpidrOwn .discarded tp`. -/
theorem unwindAbiCallOk_of_abiLowerSoundPartialUnwindTpidrWith_ctx
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {entry tp : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : V4CallSpec SepProp}
    (hTp : ctx ⊢ tpidrOwn .discarded tp)
    (hLower : Arm64AbiLowerSoundPartialUnwindTpidrWith onExit onUnwind entry ctx envCtx cc
      stackNeed flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (stopAllowed (partialStop onExit) ∗ spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnPartial arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    UnwindAbiCallOk onExit onUnwind entry (stopAllowed (partialStop onExit) ∗ ctx)
      (V4CallSpec.toAbiSpec cc stackNeed spec) flavor := by
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec]
  let args := readCallConvArgs cc rb
  obtain ⟨ab, hAb, hReach⟩ := hLower tp rb cap (spec.post args) (spec.post args) hsp hcap
  have hDupS : stopAllowed (partialStop onExit) ⊢
      stopAllowed (partialStop onExit) ∗ stopAllowed (partialStop onExit) :=
    Entails.of_eq (pers_dup _)
  have hDupC : ctx ⊢ ctx ∗ tpidrOwn .discarded tp :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hTp)
  refine Reaches.conseq ?_ (fun pc' => Entails.trans (sepConj_elim_left _ _) ?_) hReach
  · refine Entails.trans (sepConj_mono_left _ (sepConj_mono hDupS hDupC)) ?_
    refine Entails.trans (Q := stopAllowed (partialStop onExit) ∗
        ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (stopAllowed (partialStop onExit) ∗ spec.pre args)) ∗
          tpidrOwn .discarded tp)) (by sep_perm) ?_
    refine sepConj_mono_right _ (sepConj_mono_left _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))))
    exact sepImp_intro (Entails.trans (by sep_perm) (hWp args ab hAb))
  · exact sepOr_elim
      (Entails.trans (sepConj_mono_right _ (sepExists_mono fun rb' =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepOr_elim (Entails.refl _) (Entails.refl _))))))
        (sepOr_intro_left _ _))
      (sepOr_intro_right _ _)

/-- Lift `wpFnPartial` + `Arm64AbiLowerSoundPartialUnwindTpidrWith` directly into persistent
    `UnwindFnSpecAt` when persistent `ctx` implies `tpidrOwn .discarded tp`. -/
theorem unwindFnSpecAt_of_abiLowerSoundPartialUnwindTpidrWith_ctx
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {entry tp : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : V4CallSpec SepProp} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hTp : ctx ⊢ tpidrOwn .discarded tp)
    (hLower : Arm64AbiLowerSoundPartialUnwindTpidrWith onExit onUnwind entry ctx envCtx cc
      stackNeed flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (stopAllowed (partialStop onExit) ∗ spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnPartial arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    (stopAllowed (partialStop onExit) ∗ ctx) ⊢
      UnwindFnSpecAt ⟨onExit, onUnwind⟩ entry (V4CallSpec.toCallSpec sig spec) := by
  have hFlav : sig.flavor = flavor := callConvToCallSig?_flavor hSig
  apply unwindFnSpecAt_of_unwindAbiCallOk
  rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
  dsimp only [V4CallSpec.toCallSpec]; rw [hFlav]
  exact unwindAbiCallOk_of_abiLowerSoundPartialUnwindTpidrWith_ctx hTp hLower hWp

/-! ## 4. Total-Correctness Dual-Exit Lowering Theorems (`lowerSoundUnwindWith`) -/

/-- `tpidr`-free placement-generic Cert 1 total-correctness dual-exit unwind lowering theorem
    over `checkArm64Atom = true` with `ab`-dependent `envCtx` and live-only veneers
    (`AtomLiveVeneersLoaded`). -/
theorem lowerSoundUnwindNoTpidrWithEnv_liveVeneers
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (onUnwind : BitVec 64 → SepProp)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hNoTp : checkAtomNoTpidr atom hints = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
        (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64DataRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.dataRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ _ _ h; cases h)
    (hIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      (envCtx ab).callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
          targetPc (V4CallSpec.toCallSpec sig spec)) := by intro _ _ _ _ _ _ h; cases h)
    (hGotRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotRefs →
      (envCtx ab).symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (envCtx ab).symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hSyms : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomSymDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.syms →
      (envCtx ab).symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by
        intro _ _ _ h; cases h)
    (hTailTop :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true ∨
      (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks) := by
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (arm64TailTop_of_all_not_jump26 (by decide))))
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCallees, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      (envCtx ab).callsInd fnPtr desc.ccId spec →
      ctx ⊢ UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
        fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotPairDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotPairs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hTlsDescRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64TlsDescRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.tlsDescRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ _ _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hIndExtEmpty : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJumpTablesExt : ∀ (ab : AllocaId → BitVec 64) (d : Arm64JumpTableDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo ((envCtx ab).symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ _ _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermUnwindNoTpidrWithEnv onExit onUnwind (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn := by
  have hCore := arm64AtomBridge_abiLowerSoundTermUnwindOptCore 0 none onExit onUnwind atom pl ctx
    ccTable cc hints fn envCtx maxCalleeStack calleeStack indCalleeStack (fun d => d.stackNeed)
    hcc hPres hCode hVen hChk
    (fun _ => Or.inl (checkAtomNoMrsTpidr_of_checkAtomNoTpidr atom hints hNoTp))
    (Or.inr (Or.inl ⟨rfl, hNoTp⟩))
    (fun d hd _ => hStackLe d hd)
    (fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
    hNoTailAlloc
    (fun d hd _ => hIndStackLe d hd)
    (fun d hd _ => Nat.le_trans (hIndStackLe d hd) (Nat.le_add_left _ _))
    (fun d hd => False.elim (hIndExtEmpty d hd)) hNoTailInd hTailTop
    (fun ab desc calleeCc sig spec hLay _ hd hcc' hsig hcall =>
      let h := hCalls ab desc calleeCc sig spec hLay hd hcc' hsig hcall
      ⟨h.1, Entails.trans h.2 UnwindFnSpecAt.toCallSpecAtSp_of_toCallSpec⟩)
    (fun ab desc calleeCc sig spec hLay _ => hCalls ab desc calleeCc sig spec hLay)
    hDataRefs hSyms hIndCalls hCallsInd
    (fun _ d _ _ _ _ _ hd => False.elim (hIndExtEmpty d hd))
    hJumpTablesExt hGotRefs hGotPairs hTlsDescRefs (hNoStxr := hNoStxr)
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hLay, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  rw [show pl.atomAddr atom.id + BitVec.ofNat 64 0 = pl.atomAddr atom.id by bv_omega] at hReach
  dsimp only at hReach
  exact ⟨ab, hLay.toLayout, Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach⟩

/-- `tpidr`-free placement-generic Cert 1 total-correctness dual-exit unwind lowering theorem
    with `ab`-dependent `envCtx` and full `AtomVeneersLoaded`. -/
theorem lowerSoundUnwindNoTpidrWithEnv
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (onUnwind : BitVec 64 → SepProp)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hNoTp : checkAtomNoTpidr atom hints = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
        (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64DataRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.dataRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ _ _ h; cases h)
    (hIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      (envCtx ab).callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
          targetPc (V4CallSpec.toCallSpec sig spec)) := by intro _ _ _ _ _ _ h; cases h)
    (hGotRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotRefs →
      (envCtx ab).symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (envCtx ab).symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hSyms : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomSymDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.syms →
      (envCtx ab).symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by
        intro _ _ _ h; cases h)
    (hTailTop :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true ∨
      (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks) := by
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (arm64TailTop_of_all_not_jump26 (by decide))))
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCallees, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      (envCtx ab).callsInd fnPtr desc.ccId spec →
      ctx ⊢ UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
        fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotPairDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotPairs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hTlsDescRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64TlsDescRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.tlsDescRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ _ _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hIndExtEmpty : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJumpTablesExt : ∀ (ab : AllocaId → BitVec 64) (d : Arm64JumpTableDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo ((envCtx ab).symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ _ _ h; cases h)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermUnwindNoTpidrWithEnv onExit onUnwind (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn :=
  lowerSoundUnwindNoTpidrWithEnv_liveVeneers onExit onUnwind atom pl ctx ccTable cc hints fn envCtx
    maxCalleeStack calleeStack hcc hPres hCode
    (Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded)
    hChk hNoTp hStackLe hCalls hDataRefs hIndCalls hGotRefs hSyms hTailTop indCalleeStack
    hIndStackLe hCallsInd hGotPairs hTlsDescRefs hNoTailAlloc hIndExtEmpty hNoTailInd hJumpTablesExt
    (hNoStxr := hNoStxr)

/-- `tpidr`-free placement-generic Cert 1 total-correctness dual-exit unwind lowering theorem
    with live-only veneers (`AtomLiveVeneersLoaded`). -/
theorem lowerSoundUnwindNoTpidrWith_liveVeneers
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (onUnwind : BitVec 64 → SepProp)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hNoTp : checkAtomNoTpidr atom hints = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
        (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
          targetPc (V4CallSpec.toCallSpec sig spec)) := by intro _ _ _ _ _ _ h; cases h)
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hTailTop :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true ∨
      (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks) := by
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (arm64TailTop_of_all_not_jump26 (by decide))))
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCallees, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
        fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ _ _ h; cases h)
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
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermUnwindNoTpidrWith onExit onUnwind (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn :=
  lowerSoundUnwindNoTpidrWithEnv_liveVeneers onExit onUnwind atom pl ctx ccTable cc hints fn
    (fun _ => envCtx) maxCalleeStack calleeStack hcc hPres hCode hVen hChk hNoTp hStackLe
    hCalls (fun _ d _ => hDataRefs d) hIndCalls (fun _ d _ => hGotRefs d) (fun _ d _ => hSyms d)
    hTailTop indCalleeStack hIndStackLe hCallsInd (fun _ d _ => hGotPairs d)
    (fun _ d _ => hTlsDescRefs d) hNoTailAlloc hIndExtEmpty hNoTailInd (fun _ d _ => hJumpTablesExt d)
    (hNoStxr := hNoStxr)

/-- `tpidr`-free placement-generic Cert 1 total-correctness dual-exit unwind lowering theorem
    over `checkArm64Atom = true` with full `AtomVeneersLoaded`. -/
theorem lowerSoundUnwindNoTpidrWith
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (onUnwind : BitVec 64 → SepProp)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hNoTp : checkAtomNoTpidr atom hints = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
        (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
          targetPc (V4CallSpec.toCallSpec sig spec)) := by intro _ _ _ _ _ _ h; cases h)
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hTailTop :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true ∨
      (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks) := by
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (arm64TailTop_of_all_not_jump26 (by decide))))
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCallees, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
        fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ _ _ h; cases h)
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
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermUnwindNoTpidrWith onExit onUnwind (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn :=
  lowerSoundUnwindNoTpidrWith_liveVeneers onExit onUnwind atom pl ctx ccTable cc hints fn envCtx
    maxCalleeStack calleeStack hcc hPres hCode
    (Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded)
    hChk hNoTp hStackLe hCalls hDataRefs hIndCalls hGotRefs hSyms hTailTop indCalleeStack
    hIndStackLe hCallsInd hGotPairs hTlsDescRefs hNoTailAlloc hIndExtEmpty hNoTailInd hJumpTablesExt
    (hNoStxr := hNoStxr)

/-- Primary dual-exit total-correctness lowering entry point (`lowerSoundUnwindWith`):
    consumes an unchanged `checkArm64Atom = true` certificate and lowers to
    `Arm64AbiLowerSoundTermUnwindNoTpidrWith`. -/
abbrev lowerSoundUnwindWith := @lowerSoundUnwindNoTpidrWith

/-- `tpidr`-threading placement-generic Cert 1 total-correctness dual-exit unwind lowering theorem
    over `checkArm64Atom = true` with live-only veneers (`AtomLiveVeneersLoaded`). -/
theorem lowerSoundUnwindTpidrWith_liveVeneers
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (onUnwind : BitVec 64 → SepProp)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
        (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
          targetPc (V4CallSpec.toCallSpec sig spec)) := by intro _ _ _ _ _ _ h; cases h)
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hTailTop :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true ∨
      (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks) := by
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (arm64TailTop_of_all_not_jump26 (by decide))))
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCallees, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
        fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ _ _ h; cases h)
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
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermUnwindTpidrWith onExit onUnwind (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn := by
  have hCore := arm64AtomBridge_abiLowerSoundTermUnwindOptCore 0 (some .discarded) onExit onUnwind
    atom pl ctx ccTable cc hints fn (fun _ => envCtx) maxCalleeStack calleeStack indCalleeStack
    (fun d => d.stackNeed) hcc hPres hCode hVen hChk
    (fun h => by cases h) (Or.inl rfl)
    (fun d hd _ => hStackLe d hd)
    (fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
    hNoTailAlloc
    (fun d hd _ => hIndStackLe d hd)
    (fun d hd _ => Nat.le_trans (hIndStackLe d hd) (Nat.le_add_left _ _))
    (fun d hd => False.elim (hIndExtEmpty d hd)) hNoTailInd hTailTop
    (fun ab desc calleeCc sig spec hLay _ hd hcc' hsig hcall =>
      let h := hCalls ab desc calleeCc sig spec hLay hd hcc' hsig hcall
      ⟨h.1, Entails.trans h.2 UnwindFnSpecAt.toCallSpecAtSp_of_toCallSpec⟩)
    (fun ab desc calleeCc sig spec hLay _ => hCalls ab desc calleeCc sig spec hLay)
    (fun _ d _ => hDataRefs d) (fun _ d _ => hSyms d) hIndCalls hCallsInd
    (fun _ d _ _ _ _ _ hd => False.elim (hIndExtEmpty d hd))
    (fun _ d _ => hJumpTablesExt d) (fun _ d _ => hGotRefs d) (fun _ d _ => hGotPairs d)
    (fun _ d _ => hTlsDescRefs d) (hNoStxr := hNoStxr)
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hLay, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  rw [show pl.atomAddr atom.id + BitVec.ofNat 64 0 = pl.atomAddr atom.id by bv_omega] at hReach
  exact ⟨ab, hLay.toLayout, hReach⟩

/-- `tpidr`-threading placement-generic Cert 1 total-correctness dual-exit unwind lowering theorem
    over `checkArm64Atom = true` with full `AtomVeneersLoaded`. -/
theorem lowerSoundUnwindTpidrWith
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (onUnwind : BitVec 64 → SepProp)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
        (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        (ctx ⊢ UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
          targetPc (V4CallSpec.toCallSpec sig spec)) := by intro _ _ _ _ _ _ h; cases h)
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hTailTop :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true ∨
      (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks) := by
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (arm64TailTop_of_all_not_jump26 (by decide))))
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCallees, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      ctx ⊢ UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
        fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ _ _ h; cases h)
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
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundTermUnwindTpidrWith onExit onUnwind (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn :=
  lowerSoundUnwindTpidrWith_liveVeneers onExit onUnwind atom pl ctx ccTable cc hints fn envCtx
    maxCalleeStack calleeStack hcc hPres hCode
    (Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded)
    hChk hStackLe hCalls hDataRefs hIndCalls hGotRefs hSyms hTailTop indCalleeStack
    hIndStackLe hCallsInd hGotPairs hTlsDescRefs hNoTailAlloc hIndExtEmpty hNoTailInd hJumpTablesExt
    (hNoStxr := hNoStxr)

/-! ## 5. Partial-Correctness Dual-Exit Lowering Theorems (`lowerSoundPartialUnwindWith`) -/

/-- `tpidr`-free placement-generic Cert 1 partial-correctness dual-exit unwind lowering theorem
    over `checkArm64Atom = true` and `checkArm64AtomPartialProgress = true`, with `ab`-dependent
    `envCtx` and live-only veneers (`AtomLiveVeneersLoaded`). -/
theorem lowerSoundPartialUnwindNoTpidrWithEnv_liveVeneers
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (onUnwind : BitVec 64 → SepProp)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hNoTp : checkAtomNoTpidr atom hints = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      ((stopAllowed (partialStop onExit) ∗ ctx) ⊢
        UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
          (pl.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64DataRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.dataRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ _ _ h; cases h)
    (hIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      (envCtx ab).callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        ((stopAllowed (partialStop onExit) ∗ ctx) ⊢
          UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
            targetPc (V4CallSpec.toCallSpec sig spec)) := by intro _ _ _ _ _ _ h; cases h)
    (hGotRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotRefs →
      (envCtx ab).symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (envCtx ab).symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hSyms : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomSymDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.syms →
      (envCtx ab).symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by
        intro _ _ _ h; cases h)
    (hTailTop :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true ∨
      (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks) := by
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (arm64TailTop_of_all_not_jump26 (by decide))))
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCallees, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      (envCtx ab).callsInd fnPtr desc.ccId spec →
      (stopAllowed (partialStop onExit) ∗ ctx) ⊢
        UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
          fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotPairDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotPairs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hTlsDescRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64TlsDescRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.tlsDescRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ _ _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hIndExtEmpty : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJumpTablesExt : ∀ (ab : AllocaId → BitVec 64) (d : Arm64JumpTableDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo ((envCtx ab).symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ _ _ h; cases h)
    (hProg : checkArm64AtomPartialProgress hints fn = true := by decide)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundPartialUnwindNoTpidrWithEnv onExit onUnwind (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn := by
  have hCore := arm64AtomBridge_abiLowerSoundPartialUnwindOptCore 0 none onExit onUnwind atom pl ctx
    ccTable cc hints fn envCtx maxCalleeStack calleeStack indCalleeStack (fun d => d.stackNeed)
    hcc hPres hCode hVen hChk hProg
    (fun _ => Or.inl (checkAtomNoMrsTpidr_of_checkAtomNoTpidr atom hints hNoTp))
    (Or.inr (Or.inl ⟨rfl, hNoTp⟩))
    (fun d hd _ => hStackLe d hd)
    (fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
    hNoTailAlloc
    (fun d hd _ => hIndStackLe d hd)
    (fun d hd _ => Nat.le_trans (hIndStackLe d hd) (Nat.le_add_left _ _))
    (fun d hd => False.elim (hIndExtEmpty d hd)) hNoTailInd hTailTop
    (fun ab desc calleeCc sig spec hLay _ => hCalls ab desc calleeCc sig spec hLay)
    (fun ab desc calleeCc sig spec hLay _ => hCalls ab desc calleeCc sig spec hLay)
    hDataRefs hSyms hIndCalls hCallsInd
    (fun _ d _ _ _ _ _ hd => False.elim (hIndExtEmpty d hd))
    hJumpTablesExt hGotRefs hGotPairs hTlsDescRefs (hNoStxr := hNoStxr)
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hLay, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  rw [show pl.atomAddr atom.id + BitVec.ofNat 64 0 = pl.atomAddr atom.id by bv_omega] at hReach
  dsimp only at hReach
  exact ⟨ab, hLay.toLayout, Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach⟩

/-- `tpidr`-free placement-generic Cert 1 partial-correctness dual-exit unwind lowering theorem
    with `ab`-dependent `envCtx` and full `AtomVeneersLoaded`. -/
theorem lowerSoundPartialUnwindNoTpidrWithEnv
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (onUnwind : BitVec 64 → SepProp)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hNoTp : checkAtomNoTpidr atom hints = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      ((stopAllowed (partialStop onExit) ∗ ctx) ⊢
        UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
          (pl.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64DataRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.dataRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ _ _ h; cases h)
    (hIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      (envCtx ab).callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        ((stopAllowed (partialStop onExit) ∗ ctx) ⊢
          UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
            targetPc (V4CallSpec.toCallSpec sig spec)) := by intro _ _ _ _ _ _ h; cases h)
    (hGotRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotRefs →
      (envCtx ab).symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (envCtx ab).symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hSyms : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomSymDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.syms →
      (envCtx ab).symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by
        intro _ _ _ h; cases h)
    (hTailTop :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true ∨
      (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks) := by
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (arm64TailTop_of_all_not_jump26 (by decide))))
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCallees, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      (envCtx ab).callsInd fnPtr desc.ccId spec →
      (stopAllowed (partialStop onExit) ∗ ctx) ⊢
        UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
          fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotPairDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotPairs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ _ _ h; cases h)
    (hTlsDescRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64TlsDescRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.tlsDescRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ _ _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hIndExtEmpty : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJumpTablesExt : ∀ (ab : AllocaId → BitVec 64) (d : Arm64JumpTableDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo ((envCtx ab).symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16) := by intro _ _ _ h; cases h)
    (hProg : checkArm64AtomPartialProgress hints fn = true := by decide)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundPartialUnwindNoTpidrWithEnv onExit onUnwind (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn :=
  lowerSoundPartialUnwindNoTpidrWithEnv_liveVeneers onExit onUnwind atom pl ctx ccTable cc hints fn
    envCtx maxCalleeStack calleeStack hcc hPres hCode
    (Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded)
    hChk hNoTp hStackLe hCalls hDataRefs hIndCalls hGotRefs hSyms hTailTop indCalleeStack
    hIndStackLe hCallsInd hGotPairs hTlsDescRefs hNoTailAlloc hIndExtEmpty hNoTailInd
    hJumpTablesExt hProg (hNoStxr := hNoStxr)

/-- `tpidr`-free placement-generic Cert 1 partial-correctness dual-exit unwind lowering theorem
    with live-only veneers (`AtomLiveVeneersLoaded`). -/
theorem lowerSoundPartialUnwindNoTpidrWith_liveVeneers
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (onUnwind : BitVec 64 → SepProp)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hNoTp : checkAtomNoTpidr atom hints = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      ((stopAllowed (partialStop onExit) ∗ ctx) ⊢
        UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
          (pl.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        ((stopAllowed (partialStop onExit) ∗ ctx) ⊢
          UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
            targetPc (V4CallSpec.toCallSpec sig spec)) := by intro _ _ _ _ _ _ h; cases h)
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hTailTop :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true ∨
      (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks) := by
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (arm64TailTop_of_all_not_jump26 (by decide))))
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCallees, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      (stopAllowed (partialStop onExit) ∗ ctx) ⊢
        UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
          fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ _ _ h; cases h)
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
    (hProg : checkArm64AtomPartialProgress hints fn = true := by decide)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundPartialUnwindNoTpidrWith onExit onUnwind (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn :=
  lowerSoundPartialUnwindNoTpidrWithEnv_liveVeneers onExit onUnwind atom pl ctx ccTable cc hints fn
    (fun _ => envCtx) maxCalleeStack calleeStack hcc hPres hCode hVen hChk hNoTp hStackLe
    hCalls (fun _ d _ => hDataRefs d) hIndCalls (fun _ d _ => hGotRefs d) (fun _ d _ => hSyms d)
    hTailTop indCalleeStack hIndStackLe hCallsInd (fun _ d _ => hGotPairs d)
    (fun _ d _ => hTlsDescRefs d) hNoTailAlloc hIndExtEmpty hNoTailInd
    (fun _ d _ => hJumpTablesExt d) hProg (hNoStxr := hNoStxr)

/-- `tpidr`-free placement-generic Cert 1 partial-correctness dual-exit unwind lowering theorem
    over `checkArm64Atom = true` and `checkArm64AtomPartialProgress = true` with full
    `AtomVeneersLoaded`. -/
theorem lowerSoundPartialUnwindNoTpidrWith
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (onUnwind : BitVec 64 → SepProp)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hNoTp : checkAtomNoTpidr atom hints = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      ((stopAllowed (partialStop onExit) ∗ ctx) ⊢
        UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
          (pl.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        ((stopAllowed (partialStop onExit) ∗ ctx) ⊢
          UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
            targetPc (V4CallSpec.toCallSpec sig spec)) := by intro _ _ _ _ _ _ h; cases h)
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hTailTop :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true ∨
      (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks) := by
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (arm64TailTop_of_all_not_jump26 (by decide))))
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCallees, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      (stopAllowed (partialStop onExit) ∗ ctx) ⊢
        UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
          fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ _ _ h; cases h)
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
    (hProg : checkArm64AtomPartialProgress hints fn = true := by decide)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundPartialUnwindNoTpidrWith onExit onUnwind (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn :=
  lowerSoundPartialUnwindNoTpidrWith_liveVeneers onExit onUnwind atom pl ctx ccTable cc hints fn
    envCtx maxCalleeStack calleeStack hcc hPres hCode
    (Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded)
    hChk hNoTp hStackLe hCalls hDataRefs hIndCalls hGotRefs hSyms hTailTop indCalleeStack
    hIndStackLe hCallsInd hGotPairs hTlsDescRefs hNoTailAlloc hIndExtEmpty hNoTailInd
    hJumpTablesExt hProg (hNoStxr := hNoStxr)

/-- Primary dual-exit partial-correctness lowering entry point (`lowerSoundPartialUnwindWith`):
    consumes unchanged `checkArm64Atom = true` and `checkArm64AtomPartialProgress = true`
    certificates and lowers to `Arm64AbiLowerSoundPartialUnwindNoTpidrWith`. -/
abbrev lowerSoundPartialUnwindWith := @lowerSoundPartialUnwindNoTpidrWith

/-- `tpidr`-threading placement-generic Cert 1 partial-correctness dual-exit unwind lowering theorem
    over `checkArm64Atom = true` and `checkArm64AtomPartialProgress = true` with live-only veneers. -/
theorem lowerSoundPartialUnwindTpidrWith_liveVeneers
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (onUnwind : BitVec 64 → SepProp)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      ((stopAllowed (partialStop onExit) ∗ ctx) ⊢
        UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
          (pl.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        ((stopAllowed (partialStop onExit) ∗ ctx) ⊢
          UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
            targetPc (V4CallSpec.toCallSpec sig spec)) := by intro _ _ _ _ _ _ h; cases h)
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hTailTop :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true ∨
      (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks) := by
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (arm64TailTop_of_all_not_jump26 (by decide))))
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCallees, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      (stopAllowed (partialStop onExit) ∗ ctx) ⊢
        UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
          fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ _ _ h; cases h)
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
    (hProg : checkArm64AtomPartialProgress hints fn = true := by decide)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundPartialUnwindTpidrWith onExit onUnwind (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn := by
  have hCore := arm64AtomBridge_abiLowerSoundPartialUnwindOptCore 0 (some .discarded) onExit onUnwind
    atom pl ctx ccTable cc hints fn (fun _ => envCtx) maxCalleeStack calleeStack indCalleeStack
    (fun d => d.stackNeed) hcc hPres hCode hVen hChk hProg
    (fun h => by cases h) (Or.inl rfl)
    (fun d hd _ => hStackLe d hd)
    (fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
    hNoTailAlloc
    (fun d hd _ => hIndStackLe d hd)
    (fun d hd _ => Nat.le_trans (hIndStackLe d hd) (Nat.le_add_left _ _))
    (fun d hd => False.elim (hIndExtEmpty d hd)) hNoTailInd hTailTop
    (fun ab desc calleeCc sig spec hLay _ => hCalls ab desc calleeCc sig spec hLay)
    (fun ab desc calleeCc sig spec hLay _ => hCalls ab desc calleeCc sig spec hLay)
    (fun _ d _ => hDataRefs d) (fun _ d _ => hSyms d) hIndCalls hCallsInd
    (fun _ d _ _ _ _ _ hd => False.elim (hIndExtEmpty d hd))
    (fun _ d _ => hJumpTablesExt d) (fun _ d _ => hGotRefs d) (fun _ d _ => hGotPairs d)
    (fun _ d _ => hTlsDescRefs d) (hNoStxr := hNoStxr)
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hLay, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  rw [show pl.atomAddr atom.id + BitVec.ofNat 64 0 = pl.atomAddr atom.id by bv_omega] at hReach
  exact ⟨ab, hLay.toLayout, hReach⟩

/-- `tpidr`-threading placement-generic Cert 1 partial-correctness dual-exit unwind lowering theorem
    over `checkArm64Atom = true` and `checkArm64AtomPartialProgress = true` with full
    `AtomVeneersLoaded`. -/
theorem lowerSoundPartialUnwindTpidrWith
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (onUnwind : BitVec 64 → SepProp)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      ((stopAllowed (partialStop onExit) ∗ ctx) ⊢
        UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
          (pl.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        ((stopAllowed (partialStop onExit) ∗ ctx) ⊢
          UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
            targetPc (V4CallSpec.toCallSpec sig spec)) := by intro _ _ _ _ _ _ h; cases h)
    (hGotRefs : ∀ (desc : Arm64GotRefDesc), desc ∈ hints.gotRefs →
      envCtx.symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      envCtx.symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hSyms : ∀ desc ∈ hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by intro _ h; cases h)
    (hTailTop :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true ∨
      (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks) := by
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (arm64TailTop_of_all_not_jump26 (by decide))))
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCallees, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      (stopAllowed (partialStop onExit) ∗ ctx) ⊢
        UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
          fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ _ _ h; cases h)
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
    (hProg : checkArm64AtomPartialProgress hints fn = true := by decide)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundPartialUnwindTpidrWith onExit onUnwind (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn :=
  lowerSoundPartialUnwindTpidrWith_liveVeneers onExit onUnwind atom pl ctx ccTable cc hints fn
    envCtx maxCalleeStack calleeStack hcc hPres hCode
    (Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded)
    hChk hStackLe hCalls hDataRefs hIndCalls hGotRefs hSyms hTailTop indCalleeStack
    hIndStackLe hCallsInd hGotPairs hTlsDescRefs hNoTailAlloc hIndExtEmpty hNoTailInd
    hJumpTablesExt hProg (hNoStxr := hNoStxr)

end -- public section

end ProofLib.Arm64.V4
