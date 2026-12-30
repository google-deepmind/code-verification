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
import ProofLib.Arm64.V4.Arm64AtomBridge.SavedRetCore
import ProofLib.Arm64.V4.Arm64AtomBridge.SavedRet
import ProofLib.Arm64.V4.Arm64AtomBridge.StepCalls
import ProofLib.Arm64.V4.Arm64AtomBridge.StepD64Mixed
import ProofLib.Arm64.V4.Arm64AtomBridge.StepTailStandalone

/-!
# `Arm64AtomBridge.Partial`

Partial-correctness cyclic soundness predicates (`Arm64AbiLowerSoundPartial*`), `PartialOptGenAt`, and loop/unwind bridges.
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

local macro "fwd_ih_u" x:ident : term =>
  `(fun m hm c st fs d64 ops f e tr s h1 hSl h2 h3 h4 h5 h6 h7 hOff =>
    $x m hm c st fs d64 ops f e tr s h1 hSl h2 h3 h4 h5 h6 h7 (hOff := by first | exact hOff | exact ⟨hOff.1, by omega⟩))

public section

/-- Partial-correctness cyclic soundness certificate with `tpidrOwn .discarded tp`, parameterized
    by a pure layout invariant `abPred ab` on `ab`, consuming persistent
    `stopAllowed (partialStop onExit)` to close arbitrary unbounded retry/RNG/server loops. -/
@[expose] def Arm64AbiLowerSoundPartialTpidrWith (onExit : AsmCore.Process.ProcessOutcome → Prop)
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
        (fun pc' => (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∗
          tpidrOwn .discarded tp)

/-- Partial-correctness cyclic soundness certificate with `tpidrOwn .discarded tp`. -/
@[expose] def Arm64AbiLowerSoundPartialTpidr (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (entry : BitVec 64) (ctx : SepProp)
    (envCtx : Arm64EnvCtx) (cc : CallConv Arm64Loc) (stackNeed : Nat) (flavor : AbiFlavor)
    (fn : V4Fn) : Prop :=
  ∀ (tp : BitVec 64) (rb : MachineRegs)
    (cap : Nat) (post tailPost : List Val → SepProp),
    rb.sp.toNat % 16 = 0 → stackNeed ≤ cap →
    ∃ ab : AllocaId → BitVec 64,
      Reaches onExit entry
        (stopAllowed (partialStop onExit) ∗
          ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
            (allocaRes fn.allocas ab -∗
              wpFnPartial arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
                (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                (fun out _ => onExit out) (readCallConvArgs cc rb))) ∗
            tpidrOwn .discarded tp))
        (fun pc' => (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∗
          tpidrOwn .discarded tp)

/-- `tpidr`-free partial-correctness cyclic soundness certificate parameterized by `abPred ab`. -/
@[expose] def Arm64AbiLowerSoundPartialNoTpidrWith (onExit : AsmCore.Process.ProcessOutcome → Prop)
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
          ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (allocaRes fn.allocas ab -∗
            wpFnPartial arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
              (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
              (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
              (fun out _ => onExit out) (readCallConvArgs cc rb)))
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb')))

/-- Monitor-aware `tpidr`-free partial-correctness cyclic soundness certificate parameterized by
    `abPred ab`, consuming persistent `stopAllowedMon (partialStopMon onExit)` so diverging
    loops lift unconditionally to multi-threaded `MtSteps` divergence. -/
@[expose] def Arm64AbiLowerSoundPartialMonNoTpidrWith (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (entry : BitVec 64) (ctx : SepProp)
    (envCtx : Arm64EnvCtx) (cc : CallConv Arm64Loc) (stackNeed : Nat) (flavor : AbiFlavor)
    (abPred : (AllocaId → BitVec 64) → Prop) (fn : V4Fn) : Prop :=
  ∀ (tp : BitVec 64) (rb : MachineRegs)
    (cap : Nat) (post tailPost : List Val → SepProp),
    rb.sp.toNat % 16 = 0 → stackNeed ≤ cap →
    ∃ ab : AllocaId → BitVec 64,
      abPred ab ∧
      Reaches onExit entry
        (stopAllowedMon (partialStopMon onExit) ∗
          ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (allocaRes fn.allocas ab -∗
            wpFnPartial arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
              (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
              (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
              (fun out _ => onExit out) (readCallConvArgs cc rb)))
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb')))

/-- `tpidr`-free partial-correctness cyclic soundness certificate. -/
@[expose] def Arm64AbiLowerSoundPartialNoTpidr (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (entry : BitVec 64) (ctx : SepProp)
    (envCtx : Arm64EnvCtx) (cc : CallConv Arm64Loc) (stackNeed : Nat) (flavor : AbiFlavor)
    (fn : V4Fn) : Prop :=
  ∀ (tp : BitVec 64) (rb : MachineRegs)
    (cap : Nat) (post tailPost : List Val → SepProp),
    rb.sp.toNat % 16 = 0 → stackNeed ≤ cap →
    ∃ ab : AllocaId → BitVec 64,
      Reaches onExit entry
        (stopAllowed (partialStop onExit) ∗
          ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (allocaRes fn.allocas ab -∗
            wpFnPartial arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
              (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
              (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
              (fun out _ => onExit out) (readCallConvArgs cc rb)))
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb')))

/-- `tpidr`-free `SVC #0` partial-correctness cyclic soundness certificate over
    `arm64V4ArchNoTpidr`, parameterized by `abPred ab`. -/
@[expose] def Arm64AbiLowerSoundPartialNoTpidrSvcWith (onExit : AsmCore.Process.ProcessOutcome → Prop)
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
          ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (allocaRes fn.allocas ab -∗
            wpFnPartial arm64V4ArchNoTpidr .erased envCtx { tlsBase := tp } fn ab
              (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
              (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
              (fun out _ => onExit out) (readCallConvArgs cc rb)))
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb')))

/-- `tpidr`-free `SVC #0` partial-correctness cyclic soundness certificate over
    `arm64V4ArchNoTpidr`. -/
@[expose] def Arm64AbiLowerSoundPartialNoTpidrSvc (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (entry : BitVec 64) (ctx : SepProp)
    (envCtx : Arm64EnvCtx) (cc : CallConv Arm64Loc) (stackNeed : Nat) (flavor : AbiFlavor)
    (fn : V4Fn) : Prop :=
  ∀ (tp : BitVec 64) (rb : MachineRegs)
    (cap : Nat) (post tailPost : List Val → SepProp),
    rb.sp.toNat % 16 = 0 → stackNeed ≤ cap →
    ∃ ab : AllocaId → BitVec 64,
      Reaches onExit entry
        (stopAllowed (partialStop onExit) ∗
          ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (allocaRes fn.allocas ab -∗
            wpFnPartial arm64V4ArchNoTpidr .erased envCtx { tlsBase := tp } fn ab
              (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
              (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
              (fun out _ => onExit out) (readCallConvArgs cc rb)))
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb')))

/-- Forget `abPred` from `Arm64AbiLowerSoundPartialTpidrWith`. -/
theorem Arm64AbiLowerSoundPartialTpidrWith.forget
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (h : Arm64AbiLowerSoundPartialTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn) :
    Arm64AbiLowerSoundPartialTpidr onExit entry ctx envCtx cc stackNeed flavor fn :=
  fun tp rb cap post tailPost hsp hcap =>
    let ⟨ab, _, hR⟩ := h tp rb cap post tailPost hsp hcap; ⟨ab, hR⟩

/-- Forget `abPred` from `Arm64AbiLowerSoundPartialNoTpidrWith`. -/
theorem Arm64AbiLowerSoundPartialNoTpidrWith.forget
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (h : Arm64AbiLowerSoundPartialNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn) :
    Arm64AbiLowerSoundPartialNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn :=
  fun tp rb cap post tailPost hsp hcap =>
    let ⟨ab, _, hR⟩ := h tp rb cap post tailPost hsp hcap; ⟨ab, hR⟩

/-- Forget `abPred` from `Arm64AbiLowerSoundPartialNoTpidrSvcWith`. -/
theorem Arm64AbiLowerSoundPartialNoTpidrSvcWith.forget
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (h : Arm64AbiLowerSoundPartialNoTpidrSvcWith onExit entry ctx envCtx cc stackNeed flavor abPred fn) :
    Arm64AbiLowerSoundPartialNoTpidrSvc onExit entry ctx envCtx cc stackNeed flavor fn :=
  fun tp rb cap post tailPost hsp hcap =>
    let ⟨ab, _, hR⟩ := h tp rb cap post tailPost hsp hcap; ⟨ab, hR⟩

/-- Weaken `Arm64AbiLowerSoundPartialNoTpidrWith` to `Arm64AbiLowerSoundPartialTpidrWith`. -/
theorem Arm64AbiLowerSoundPartialNoTpidrWith.to_tpidr
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (h : Arm64AbiLowerSoundPartialNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn) :
    Arm64AbiLowerSoundPartialTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn := by
  intro tp rb cap post tailPost hsp hcap
  obtain ⟨ab, hAb, hReach⟩ := h tp rb cap post tailPost hsp hcap
  exact ⟨ab, hAb, Reaches.mono_pre (by sep_perm) (Reaches.frame (tpidrOwn .discarded tp) hReach)⟩

/-- Compose an `.erased` `FnRefinesPartial` L2 pass with `Arm64AbiLowerSoundPartialNoTpidrWith`. -/
theorem Arm64AbiLowerSoundPartialNoTpidrWith.of_refines
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx ctxRef : SepProp}
    [SepPersistent ctx] {hPers : arm64V4Arch.logic.Persistent ctxRef}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fnHi fnLo : V4Fn}
    (hAlloc : fnHi.allocas = fnLo.allocas) (hCtx : ctx ⊢ ctxRef)
    (hRef : FnRefinesPartial arm64V4Arch .erased ctxRef hPers fnHi fnLo)
    (hLower : Arm64AbiLowerSoundPartialNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fnLo) :
    Arm64AbiLowerSoundPartialNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fnHi := by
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
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hDup))
    (Entails.trans (by sep_perm)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hWand)))))

/-- Compose an `.erased` `FnRefinesPartial` L2 pass with `Arm64AbiLowerSoundPartialNoTpidr`. -/
theorem Arm64AbiLowerSoundPartialNoTpidr.of_refines
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx ctxRef : SepProp}
    [SepPersistent ctx] {hPers : arm64V4Arch.logic.Persistent ctxRef}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fnHi fnLo : V4Fn}
    (hAlloc : fnHi.allocas = fnLo.allocas) (hCtx : ctx ⊢ ctxRef)
    (hRef : FnRefinesPartial arm64V4Arch .erased ctxRef hPers fnHi fnLo)
    (hLower : Arm64AbiLowerSoundPartialNoTpidr onExit entry ctx envCtx cc stackNeed flavor fnLo) :
    Arm64AbiLowerSoundPartialNoTpidr onExit entry ctx envCtx cc stackNeed flavor fnHi :=
  (Arm64AbiLowerSoundPartialNoTpidrWith.of_refines (abPred := fun _ => True) hAlloc hCtx hRef
    (fun tp rb cap post tailPost hsp hcap =>
      let ⟨ab, hR⟩ := hLower tp rb cap post tailPost hsp hcap; ⟨ab, trivial, hR⟩)).forget

/-- Compose an `.erased` `FnRefinesPartial` L2 pass with `Arm64AbiLowerSoundPartialTpidrWith`. -/
theorem Arm64AbiLowerSoundPartialTpidrWith.of_refines
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx ctxRef : SepProp}
    [SepPersistent ctx] {hPers : arm64V4Arch.logic.Persistent ctxRef}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fnHi fnLo : V4Fn}
    (hAlloc : fnHi.allocas = fnLo.allocas) (hCtx : ctx ⊢ ctxRef)
    (hRef : FnRefinesPartial arm64V4Arch .erased ctxRef hPers fnHi fnLo)
    (hLower : Arm64AbiLowerSoundPartialTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fnLo) :
    Arm64AbiLowerSoundPartialTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fnHi := by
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

/-- Compose an `.erased` `FnRefinesPartial` L2 pass with `Arm64AbiLowerSoundPartialNoTpidrSvcWith`. -/
theorem Arm64AbiLowerSoundPartialNoTpidrSvcWith.of_refines
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx ctxRef : SepProp}
    [SepPersistent ctx] {hPers : arm64V4ArchNoTpidr.logic.Persistent ctxRef}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fnHi fnLo : V4Fn}
    (hAlloc : fnHi.allocas = fnLo.allocas) (hCtx : ctx ⊢ ctxRef)
    (hRef : FnRefinesPartial arm64V4ArchNoTpidr .erased ctxRef hPers fnHi fnLo)
    (hLower : Arm64AbiLowerSoundPartialNoTpidrSvcWith onExit entry ctx envCtx cc stackNeed flavor abPred fnLo) :
    Arm64AbiLowerSoundPartialNoTpidrSvcWith onExit entry ctx envCtx cc stackNeed flavor abPred fnHi := by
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
        wpFnPartial arm64V4ArchNoTpidr .erased envCtx { tlsBase := tp } fnHi ab
          (fun rets => |==> (allocaRes fnHi.allocas ab ∗ post rets))
          (fun rets => |==> (allocaRes fnHi.allocas ab ∗ tailPost rets))
          (fun out _ => onExit out) (readCallConvArgs cc rb))) ⊢
      (allocaRes fnLo.allocas ab -∗
        wpFnPartial arm64V4ArchNoTpidr .erased envCtx { tlsBase := tp } fnLo ab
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

/-- Lift `wpFnPartial` + `Arm64AbiLowerSoundPartialNoTpidrWith` into `AbiCallOk` under
    `stopAllowed (partialStop onExit) ∗ ctx` (also making `stopAllowed (partialStop onExit)`
    available inside `hWp` for calling partial-correctness callees). -/
theorem abiCallOk_of_abiLowerSoundPartialNoTpidrWith {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundPartialNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (stopAllowed (partialStop onExit) ∗ spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnPartial arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry (stopAllowed (partialStop onExit) ∗ ctx)
      (V4CallSpec.toAbiSpec cc stackNeed spec) flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec]
  let args := readCallConvArgs cc rb
  obtain ⟨ab, hAb, hReach⟩ := hLower 0#64 rb cap (spec.post args) (spec.post args) hsp hcap
  have hDup : stopAllowed (partialStop onExit) ⊢
      stopAllowed (partialStop onExit) ∗ stopAllowed (partialStop onExit) :=
    Entails.of_eq (pers_dup _)
  refine Reaches.conseq ?_ (fun pc' => sepConj_mono_right _ (sepExists_elim fun rb' => ?_)) hReach
  · refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hDup)) ?_
    refine Entails.trans (Q := stopAllowed (partialStop onExit) ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (stopAllowed (partialStop onExit) ∗ spec.pre args)) (by sep_perm) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    exact sepImp_intro (Entails.trans (by sep_perm) (hWp args ab hAb))
  · refine Entails.trans ?_ (sepExists_intro _ rb')
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepOr_elim (Entails.refl _) (Entails.refl _))))

/-- Lift `wpFnPartial` + `Arm64AbiLowerSoundPartialNoTpidr` into `AbiCallOk` under
    `stopAllowed (partialStop onExit) ∗ ctx`. -/
theorem abiCallOk_of_abiLowerSoundPartialNoTpidr {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor} {fn : V4Fn}
    {spec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundPartialNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      (stopAllowed (partialStop onExit) ∗ spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnPartial arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry (stopAllowed (partialStop onExit) ∗ ctx)
      (V4CallSpec.toAbiSpec cc stackNeed spec) flavor :=
  abiCallOk_of_abiLowerSoundPartialNoTpidrWith (abPred := fun _ => True)
    (fun tp rb cap post tailPost hsp hcap =>
      let ⟨ab, hR⟩ := hLower tp rb cap post tailPost hsp hcap; ⟨ab, trivial, hR⟩)
    (fun args ab _ => hWp args ab)

/-- Lift `wpFnPartial` + `Arm64AbiLowerSoundPartialNoTpidrWith` directly into persistent ABI V2
    `FnSpecAt` under `stopAllowed (partialStop onExit) ∗ ctx`. -/
theorem fnSpecAt_of_abiLowerSoundPartialNoTpidrWith {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : V4CallSpec SepProp} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundPartialNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (stopAllowed (partialStop onExit) ∗ spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnPartial arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    (stopAllowed (partialStop onExit) ∗ ctx) ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) := by
  have hFlav : sig.flavor = flavor := (callConvToCallSig?_unpack_local hSig).2.2.2
  apply fnSpecAt_of_abiCallOk
  rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
  dsimp only [V4CallSpec.toCallSpec]; rw [hFlav]
  exact abiCallOk_of_abiLowerSoundPartialNoTpidrWith hLower hWp

/-- Lift `wpFnPartial` + `Arm64AbiLowerSoundPartialMonNoTpidrWith` into `AbiCallOk` under
    `stopAllowedMon (partialStopMon onExit) ∗ ctx`. -/
theorem abiCallOk_of_abiLowerSoundPartialMonNoTpidrWith {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundPartialMonNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (stopAllowedMon (partialStopMon onExit) ∗ spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnPartial arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry (stopAllowedMon (partialStopMon onExit) ∗ ctx)
      (V4CallSpec.toAbiSpec cc stackNeed spec) flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec]
  let args := readCallConvArgs cc rb
  obtain ⟨ab, hAb, hReach⟩ := hLower 0#64 rb cap (spec.post args) (spec.post args) hsp hcap
  have hDup : stopAllowedMon (partialStopMon onExit) ⊢
      stopAllowedMon (partialStopMon onExit) ∗ stopAllowedMon (partialStopMon onExit) :=
    Entails.of_eq (pers_dup _)
  refine Reaches.conseq ?_ (fun pc' => sepConj_mono_right _ (sepExists_elim fun rb' => ?_)) hReach
  · refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hDup)) ?_
    refine Entails.trans (Q := stopAllowedMon (partialStopMon onExit) ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (stopAllowedMon (partialStopMon onExit) ∗ spec.pre args)) (by sep_perm) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    exact sepImp_intro (Entails.trans (by sep_perm) (hWp args ab hAb))
  · refine Entails.trans ?_ (sepExists_intro _ rb')
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepOr_elim (Entails.refl _) (Entails.refl _))))

/-- Lift `wpFnPartial` + `Arm64AbiLowerSoundPartialMonNoTpidrWith` directly into persistent ABI V2
    `FnSpecAt` under `stopAllowedMon (partialStopMon onExit) ∗ ctx`. -/
theorem fnSpecAt_of_abiLowerSoundPartialMonNoTpidrWith {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : V4CallSpec SepProp} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundPartialMonNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (stopAllowedMon (partialStopMon onExit) ∗ spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnPartial arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    (stopAllowedMon (partialStopMon onExit) ∗ ctx) ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) := by
  have hFlav : sig.flavor = flavor := (callConvToCallSig?_unpack_local hSig).2.2.2
  apply fnSpecAt_of_abiCallOk
  rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
  dsimp only [V4CallSpec.toCallSpec]; rw [hFlav]
  exact abiCallOk_of_abiLowerSoundPartialMonNoTpidrWith hLower hWp

/-- Lift `wpFnPartial` + `Arm64AbiLowerSoundPartialNoTpidr` directly into persistent ABI V2
    `FnSpecAt` under `stopAllowed (partialStop onExit) ∗ ctx`. -/
theorem fnSpecAt_of_abiLowerSoundPartialNoTpidr {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor} {fn : V4Fn}
    {spec : V4CallSpec SepProp} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundPartialNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      (stopAllowed (partialStop onExit) ∗ spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnPartial arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    (stopAllowed (partialStop onExit) ∗ ctx) ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_abiLowerSoundPartialNoTpidrWith (abPred := fun _ => True) hSig
    (fun tp rb cap post tailPost hsp hcap =>
      let ⟨ab, hR⟩ := hLower tp rb cap post tailPost hsp hcap; ⟨ab, trivial, hR⟩)
    (fun args ab _ => hWp args ab)

/-- Lift `wpFnPartial` + `Arm64AbiLowerSoundPartialNoTpidrSvcWith` into `AbiCallOk` under
    `stopAllowed (partialStop onExit) ∗ ctx`. -/
theorem abiCallOk_of_abiLowerSoundPartialNoTpidrSvcWith {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundPartialNoTpidrSvcWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (stopAllowed (partialStop onExit) ∗ spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnPartial arm64V4ArchNoTpidr .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry (stopAllowed (partialStop onExit) ∗ ctx)
      (V4CallSpec.toAbiSpec cc stackNeed spec) flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec]
  let args := readCallConvArgs cc rb
  obtain ⟨ab, hAb, hReach⟩ := hLower 0#64 rb cap (spec.post args) (spec.post args) hsp hcap
  have hDup : stopAllowed (partialStop onExit) ⊢
      stopAllowed (partialStop onExit) ∗ stopAllowed (partialStop onExit) :=
    Entails.of_eq (pers_dup _)
  refine Reaches.conseq ?_ (fun pc' => sepConj_mono_right _ (sepExists_elim fun rb' => ?_)) hReach
  · refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hDup)) ?_
    refine Entails.trans (Q := stopAllowed (partialStop onExit) ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (stopAllowed (partialStop onExit) ∗ spec.pre args)) (by sep_perm) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    exact sepImp_intro (Entails.trans (by sep_perm) (hWp args ab hAb))
  · refine Entails.trans ?_ (sepExists_intro _ rb')
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepOr_elim (Entails.refl _) (Entails.refl _))))

/-- Lift `wpFnPartial` + `Arm64AbiLowerSoundPartialNoTpidrSvcWith` directly into persistent ABI V2
    `FnSpecAt` under `stopAllowed (partialStop onExit) ∗ ctx`. -/
theorem fnSpecAt_of_abiLowerSoundPartialNoTpidrSvcWith {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : V4CallSpec SepProp} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundPartialNoTpidrSvcWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (stopAllowed (partialStop onExit) ∗ spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnPartial arm64V4ArchNoTpidr .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    (stopAllowed (partialStop onExit) ∗ ctx) ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) := by
  have hFlav : sig.flavor = flavor := (callConvToCallSig?_unpack_local hSig).2.2.2
  apply fnSpecAt_of_abiCallOk
  rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
  dsimp only [V4CallSpec.toCallSpec]; rw [hFlav]
  exact abiCallOk_of_abiLowerSoundPartialNoTpidrSvcWith hLower hWp

/-- Lift `wpFnPartial` + `Arm64AbiLowerSoundPartialTpidrWith` into `AbiCallOk` (threading
    `tpidrOwn .discarded tp` in `ctx` alongside `stopAllowed (partialStop onExit)`). -/
theorem abiCallOk_of_abiLowerSoundPartialTpidrWith_ctx {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry tp : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : V4CallSpec SepProp}
    (hTp : ctx ⊢ tpidrOwn .discarded tp)
    (hLower : Arm64AbiLowerSoundPartialTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (stopAllowed (partialStop onExit) ∗ spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnPartial arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry (stopAllowed (partialStop onExit) ∗ ctx)
      (V4CallSpec.toAbiSpec cc stackNeed spec) flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec]
  let args := readCallConvArgs cc rb
  obtain ⟨ab, hAb, hReach⟩ := hLower tp rb cap (spec.post args) (spec.post args) hsp hcap
  have hDupStop : stopAllowed (partialStop onExit) ⊢
      stopAllowed (partialStop onExit) ∗ stopAllowed (partialStop onExit) :=
    Entails.of_eq (pers_dup _)
  have hDupCtx : ctx ⊢ ctx ∗ tpidrOwn .discarded tp :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hTp)
  refine Reaches.conseq ?_ (fun pc' => Entails.trans (sepConj_elim_left _ _)
    (sepConj_mono_right _ (sepExists_elim fun rb' => ?_))) hReach
  · refine Entails.trans (sepConj_mono_left _ (sepConj_mono hDupStop hDupCtx)) ?_
    refine Entails.trans (Q := stopAllowed (partialStop onExit) ∗
        ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (stopAllowed (partialStop onExit) ∗ spec.pre args)) ∗
          tpidrOwn .discarded tp)) (by sep_perm) ?_
    refine sepConj_mono_right _ (sepConj_mono_left _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))))
    exact sepImp_intro (Entails.trans (by sep_perm) (hWp args ab hAb))
  · refine Entails.trans ?_ (sepExists_intro _ rb')
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepOr_elim (Entails.refl _) (Entails.refl _))))

/-- Lift `wpFnPartial` + `Arm64AbiLowerSoundPartialTpidrWith` directly into persistent ABI V2
    `FnSpecAt` when `ctx ⊢ tpidrOwn .discarded tp`. -/
theorem fnSpecAt_of_abiLowerSoundPartialTpidrWith_ctx {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry tp : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : V4CallSpec SepProp} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hTp : ctx ⊢ tpidrOwn .discarded tp)
    (hLower : Arm64AbiLowerSoundPartialTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (stopAllowed (partialStop onExit) ∗ spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnPartial arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    (stopAllowed (partialStop onExit) ∗ ctx) ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) := by
  have hFlav : sig.flavor = flavor := (callConvToCallSig?_unpack_local hSig).2.2.2
  apply fnSpecAt_of_abiCallOk
  rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
  dsimp only [V4CallSpec.toCallSpec]; rw [hFlav]
  exact abiCallOk_of_abiLowerSoundPartialTpidrWith_ctx hTp hLower hWp

end -- public section

private theorem wpAtEff_of_cont
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc : BitVec 64} {P : SepProp} {cont : BitVec 64 → SepProp}
    (h : P ⊢ cont pc) :
    P ⊢ WpAtEff onExit pc cont :=
  wpAtEff_of_reachesEff (reachesEffG_conseq (A := arm64EffHoareArch) (Entails.refl _)
    (reachesEffG_refl (A := arm64EffHoareArch) (onExit := onExit) (pc := pc) (P := P))
    (fun pc' => pure_sepConj_elim_left fun hEq => by subst hEq; exact h))

private theorem reaches_bupd_post {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {pc : BitVec 64} {P : SepProp} {Q : BitVec 64 → SepProp}
    (h : Reaches onExit pc P (fun pc' => |==> Q pc')) :
    Reaches onExit pc P Q := by
  rw [reaches_iff_reachesEff_erased] at h ⊢
  exact reachesEff_of_wpAtEff (Entails.trans (wpAtEff_of_reachesEff h) wpAtEff_bupd_post)

private theorem bv64_add_ofNat_ne_of_lt_le20 (base : BitVec 64) {off0 off1 : Nat}
    (hlt : off0 < off1) (hle : off1 ≤ off0 + 20) :
    base + BitVec.ofNat 64 off1 ≠ base + BitVec.ofNat 64 off0 := by
  intro hEq
  let d := off1 - off0
  have hdEq : off1 = off0 + d := by omega
  have hdPos : 1 ≤ d := by omega
  have hdLe : d ≤ 20 := by omega
  rw [hdEq, BitVec.ofNat_add] at hEq
  have hZero : BitVec.ofNat 64 d = 0#64 := by bv_omega
  have hToNat := congrArg BitVec.toNat hZero
  simp only [BitVec.toNat_ofNat] at hToNat
  omega

private theorem checkArm64AtomPartialProgress_getElem?
    {hints : Arm64AtomHints} {fn : V4Fn}
    (hProg : checkArm64AtomPartialProgress hints fn = true)
    {b : BlockId} {bh : Arm64AtomBlockHint} {blk : V4Block}
    (hBh : hints.blocks[b]? = some bh) (hBlk : fn.blocks[b]? = some blk)
    (hDead : bh.dead = false) :
    1 ≤ bh.insnsLen ∧
    ((bh.insnsLen == 1 || (match blk.term with | .switch _ _ _ => true | _ => false)) = true →
      ∀ tgt ∈ termTargets blk.term, ∀ tgtBh, hints.blocks[tgt]? = some tgtBh →
        BitVec.ofNat 64 tgtBh.off ≠ BitVec.ofNat 64 bh.off) := by
  have hZip : (hints.blocks.zip fn.blocks)[b]? = some (bh, blk) := by
    rw [List.getElem?_zip_eq_some]
    exact ⟨hBh, hBlk⟩
  have hMem : (bh, blk) ∈ hints.blocks.zip fn.blocks := List.mem_of_getElem? hZip
  unfold checkArm64AtomPartialProgress at hProg
  have hAll := List.all_eq_true.mp hProg (bh, blk) hMem
  dsimp only at hAll
  rw [hDead] at hAll
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hAll
  refine ⟨hAll.1, fun hCond tgt hTgt tgtBh hTgtBh => ?_⟩
  have h2 := hAll.2
  have hCond' : (bh.insnsLen == 1 || (match blk.term with | .switch _ _ _ => true | _ => false)) = true := hCond
  cases hT : blk.term <;> simp only [hT] at hCond' h2
  all_goals
    rw [hCond'] at h2
    simp only [↓reduceIte, List.all_eq_true] at h2
    have hRes := h2 tgt (by simpa [hT] using hTgt)
    rw [hTgtBh] at hRes
    exact bne_iff_ne.mp hRes

private theorem arm64AtomBridge_abiLowerSoundPartialOptGenAt
    (entryOff : Nat)
    (tpidrMode : Option Dfrac) (exactPres : Bool) {svcNoTpidr : Bool}
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (stopTok : SepProp) [SepPersistent stopTok]
    (hPartialLoop : ∀ {pc_hdr : BitVec 64} {Inv : SepProp} {Mid post : BitVec 64 → SepProp},
      Reaches onExit pc_hdr (stopTok ∗ Inv) (fun pc => (⌜pc ≠ pc_hdr⌝ ∗ Mid pc) ∨ₛ post pc) →
      (∀ pc_mid, pc_mid ≠ pc_hdr →
        Reaches onExit pc_mid (stopTok ∗ Mid pc_mid) (fun pc => (⌜pc = pc_hdr⌝ ∗ Inv) ∨ₛ post pc)) →
      Reaches onExit pc_hdr (stopTok ∗ Inv) post)
    (onUnwind : BitVec 64 → SepProp)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (tailWrap : (AllocaId → BitVec 64) → (List Val → SepProp) → List Val → SepProp)
    (maxCalleeStack : Nat)
    (calleeStack tailAllocStack : Arm64AtomCalleeDesc → Nat)
    (indCalleeStack : Arm64IndCallDesc → Nat)
    (indCalleeExtStack tailAllocIndStack : Arm64IndCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : exactPres = false → ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hExact : exactPres = true →
      hints.callees = [] ∧ hints.indCalls = [] ∧ hints.indCallees = [] ∧
      hints.tailAllocCallees = [] ∧ hints.indCalleesExt = [] ∧ hints.tailAllocIndCallees = [] ∧
      atomHasNoD64Spill atom hints = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : exactPres = false → ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64AtomAtOff entryOff atom ccTable hints fn = true)
    (hProg : checkArm64AtomPartialProgress hints fn = true)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial)
    (hNoTp : tpidrMode = none → checkAtomNoMrsTpidr atom hints = true ∨ fnUsesTlsBase fn = false)
    (hNoSvc : svcNoTpidr = true ∨ tpidrMode = some .discarded ∨
      (tpidrMode = none ∧ checkAtomNoTpidr atom hints = true) ∨
      fnUsesSyscall fn = false)
    (hStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.maxCalleeStack → calleeStack d ≤ maxCalleeStack)
    (hTailStackLe : ∀ d ∈ hints.callees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      calleeStack d ≤ hints.frameSize + maxCalleeStack)
    (hTailAllocStackLe : ∀ d ∈ hints.tailAllocCallees, tailAllocStack d ≤ hints.frameSize + maxCalleeStack)
    (hIndStackLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.maxCalleeStack →
      indCalleeStack d ≤ maxCalleeStack)
    (hTailIndStackLe : ∀ d ∈ hints.indCallees, d.stackNeed ≤ hints.frameSize + hints.maxCalleeStack →
      indCalleeStack d ≤ hints.frameSize + maxCalleeStack)
    (hIndExtStackLe : ∀ d ∈ hints.indCalleesExt, indCalleeExtStack d ≤ maxCalleeStack)
    (hIndExtTailStackLe : ∀ d ∈ hints.indCalleesExt, indCalleeExtStack d ≤ hints.frameSize + maxCalleeStack)
    (hTailAllocIndStackLe : ∀ d ∈ hints.tailAllocIndCallees,
      tailAllocIndStack d ≤ hints.frameSize + maxCalleeStack)
    (hTailWrapNoAlloc : ∀ (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp) (rets : List Val),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      hints.chunks.any (fun | .localAlloca _ _ => true | _ => false) = false →
      tailWrap ab tailPost rets ⊢ |==> tailPost rets)
    (hTailWrapAlloc : ∀ (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp) (rets : List Val),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      hints.tailAllocIndCallees ≠ [] →
      tailWrap ab tailPost rets ⊢ |==> tailPost rets)
    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, Op.call desc.sym desc.ccId argVars ∈ b.ops) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      ((stopTok ∗ ctx) ⊢
        AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
          (pl.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig spec)))
    (hTailMode :
      ((frameChunksNoLocalAllocas hints.chunks = true ∨
        atom.relocs.all (fun r => r.kind != .jump26) = true ∨
        (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
          calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks)) ∧
       (∀ d ∈ hints.tailAllocCallees, False) ∧
       (∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
          (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
        FrameChunksAbLayout hints.frameSize hints.chunks ab →
        (∃ b ∈ fn.blocks, ∃ argVars, b.term = .tailCall desc.sym desc.ccId argVars) →
        desc ∈ hints.callees →
        ccTable.lookup desc.ccId = some calleeCc →
        callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
        (envCtx ab).calls desc.sym desc.ccId spec →
        pl.isUndefWeakTarget desc.target = false ∧
        ((stopTok ∗ ctx) ⊢
          AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
            (pl.resolveTarget desc.target desc.addend)
            (V4CallSpec.toCallSpec sig spec))) ∧
       (∀ (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp) (rets : List Val),
        FrameChunksAbLayout hints.frameSize hints.chunks ab →
        tailWrap ab tailPost rets ⊢ |==> (allocaRes fn.allocas ab ∗ tailPost rets))) ∨
      ((∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
          (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
        FrameChunksAbLayout hints.frameSize hints.chunks ab →
        hints.tailAllocCallees.isEmpty = true →
        (∃ b ∈ fn.blocks, ∃ argVars, b.term = .tailCall desc.sym desc.ccId argVars) →
        desc ∈ hints.callees →
        ccTable.lookup desc.ccId = some calleeCc →
        callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
        (envCtx ab).calls desc.sym desc.ccId spec →
        ∃ realSpec : V4CallSpec SepProp,
          (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ realSpec.pre args)) ∧
          (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
          pl.isUndefWeakTarget desc.target = false ∧
          ((stopTok ∗ ctx) ⊢
            AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, onUnwind⟩ (pl.resolveTarget desc.target desc.addend)
              (V4CallSpec.toCallSpec sig realSpec))) ∧
       (∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
          (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
        FrameChunksAbLayout hints.frameSize hints.chunks ab →
        (∃ b ∈ fn.blocks, ∃ argVars, b.term = .tailCall desc.sym desc.ccId argVars) →
        desc ∈ hints.tailAllocCallees →
        ccTable.lookup desc.ccId = some calleeCc →
        callConvToCallSig? calleeCc (tailAllocStack desc) desc.flavor = some sig →
        (envCtx ab).calls desc.sym desc.ccId spec →
        ∃ realSpec : V4CallSpec SepProp,
          (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ realSpec.pre args)) ∧
          (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
          pl.isUndefWeakTarget desc.target = false ∧
          ((stopTok ∗ ctx) ⊢
            AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, onUnwind⟩ (pl.resolveTarget desc.target desc.addend)
              (V4CallSpec.toCallSpec sig realSpec))) ∧
       (∀ (ab : AllocaId → BitVec 64) (tailPost : List Val → SepProp) (rets : List Val),
        FrameChunksAbLayout hints.frameSize hints.chunks ab →
        tailWrap ab tailPost rets ⊢ |==> tailPost rets)))
    (hDataRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64DataRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.dataRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend)
    (hSyms : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomSymDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.syms →
      (envCtx ab).symAddr desc.sym = pl.resolveTarget desc.target desc.addend)
    (hIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      (envCtx ab).callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        ((stopTok ∗ ctx) ⊢
          AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
            targetPc (V4CallSpec.toCallSpec sig spec)))
    (hCallsInd : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      (envCtx ab).callsInd fnPtr desc.ccId spec →
      (stopTok ∗ ctx) ⊢
        AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
          fnPtr (V4CallSpec.toCallSpec sig spec))
    (hCallsIndExt : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCalleesExt →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeExtStack desc) desc.flavor = some sig →
      (envCtx ab).callsInd fnPtr desc.ccId spec →
      (stopTok ∗ ctx) ⊢
        AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
          fnPtr (V4CallSpec.toCallSpec sig spec))
    (hTailAllocIndCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.tailAllocIndCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (tailAllocIndStack desc) desc.flavor = some sig →
      (envCtx ab).callsInd fnPtr desc.ccId spec →
      ∃ realSpec : V4CallSpec SepProp,
        (∀ args, spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ realSpec.pre args)) ∧
        (∀ args rets, realSpec.post args rets ⊢ spec.post args rets) ∧
        ((stopTok ∗ ctx) ⊢
          AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, onUnwind⟩ fnPtr (V4CallSpec.toCallSpec sig realSpec)))
    (hJumpTablesExt : ∀ (ab : AllocaId → BitVec 64) (d : Arm64JumpTableDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo ((envCtx ab).symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16))
    (hGotRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotRefs →
      (envCtx ab).symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (envCtx ab).symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target))
    (hGotPairs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotPairDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotPairs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target))
    (hTlsDescRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64TlsDescRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.tlsDescRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64) :
    ∀ (tp : BitVec 64) (rb : MachineRegs)
      (cap : Nat) (post tailPost : List Val → SepProp),
      rb.sp.toNat % 16 = 0 → hints.frameSize + maxCalleeStack ≤ cap →
      ∃ ab : AllocaId → BitVec 64,
        FrameChunksAbLayoutMin (hints.frameSize + maxCalleeStack) hints.frameSize hints.chunks ab ∧
        Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 entryOff)
          (stopTok ∗
            ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
              (allocaRes fn.allocas ab -∗
                wpFnPartial (arm64V4ArchOpt svcNoTpidr) .erased (envCtx ab) { tlsBase := tp } fn ab
                  (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                  (tailWrap ab tailPost)
                  (fun out _ => onExit out) (readCallConvArgs cc rb))) ∗
             tpidrOpt tpidrMode tp))
          (fun pc' =>
            ((⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜PresRel exactPres cc rb rb'⌝ ∗
              regsOwn rb' ∗ StackBelow rb.sp cap ∗
              (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∨ₛ
             (StackBelow rb.sp cap ∗ onUnwind pc')) ∗
           tpidrOpt tpidrMode tp) := by
  let _ := hNoStxr
  unfold checkArm64AtomAtOff checkArm64AtomHeaderForAt at hChk
  rw [hcc] at hChk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at hChk
  rcases hChk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hNotGo, hAlignAtom⟩, hFrameMod⟩, hFrameBytes⟩, ⟨hFrameBound, hReqBase⟩⟩, hChunksAlloc⟩,
    _hSpillsChk⟩, hNoSlot⟩, hStackAl16⟩, hNodup⟩, hLenEq⟩, hEntryChk⟩, hBlocksChk⟩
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
          ⟨0xfffffffffffffff0#64, by decide, fun h => h, rfl⟩, ?_⟩
        refine Reaches.mono_pre (P' := StackBelow rb.sp cap ∗ _) (by sep_perm) ?_
        refine Reaches.mono_pre (sepConj_mono_left _ (stackBelow_alloc hCap)) ?_
        refine Reaches.mono_pre (P' := ⌜hints.frameSize + maxCalleeStack ≤ rb.sp.toNat⌝ ∗ _) (by sep_perm) ?_
        exact Reaches.pure_left fun hLe => by omega
      have hSpMin : hints.frameSize + maxCalleeStack ≤ rb.sp.toNat := by omega
      let ab : AllocaId → BitVec 64 := frameChunksAb rb.sp hints.frameSize hints.chunks
      have hAbLayout : FrameChunksAbLayout hints.frameSize hints.chunks ab := ⟨rb.sp, hSpAl, rfl⟩
      refine ⟨ab, ⟨rb.sp, hSpAl, fun _ => hSpMin, rfl⟩, ?_⟩
      have hFrameLeCap : hints.frameSize ≤ cap := by omega
      let PadRes := frameChunksPadRes rb.sp (-(hints.frameSize : Int)) hints.chunks
      let StackRem := StackBelow (rb.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗ PadRes
      let initFreeSlots := frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks
      refine Reaches.mono_pre (P' := StackBelow rb.sp cap ∗ _) (by sep_perm) ?_
      refine Reaches.mono_pre (sepConj_mono_left _ (stackBelow_alloc hFrameLeCap)) ?_
      refine Reaches.mono_pre (P' := ⌜hints.frameSize ≤ rb.sp.toNat⌝ ∗ _) (by sep_perm)
        (Reaches.pure_left fun hFrameLeSp => ?_)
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
      have hStackBack : (StackRem ∗ freeSlotsRes rb.sp initFreeSlots ∗ allocaRes fn.allocas ab) =
          StackBelow rb.sp cap := by
        have hRearr : (StackRem ∗ freeSlotsRes rb.sp initFreeSlots ∗ allocaRes fn.allocas ab) =
            (StackBelow (rb.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
              allocaRes fn.allocas ab ∗ PadRes ∗ freeSlotsRes rb.sp initFreeSlots) := by
          dsimp only [StackRem, PadRes]; exact Entails.antisymm (by sep_perm) (by sep_perm)
        rw [hRearr, hReclaim]
      rw [hCarve]
      let base := pl.atomAddr atom.id
      let ctxS : SepProp := stopTok ∗ ctx
      let retTarget : BitVec 64 → SepProp := fun pc' =>
        ((⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜PresRel exactPres cc rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∨ₛ
         (StackBelow rb.sp cap ∗ onUnwind pc')) ∗
        tpidrOpt tpidrMode tp
      let I : BlockId → List Val → SepProp :=
        wpBlockPartial (arm64V4ArchOpt svcNoTpidr) .erased (envCtx ab) { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
          (tailWrap ab tailPost)
          (fun out _ => onExit out)
      have hUnfoldI : ∀ (b : BlockId) (vs : List Val),
          I b vs ⊢
            wpBlockStep (arm64V4ArchOpt svcNoTpidr) .erased (envCtx ab) { tlsBase := tp } fn ab
              (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
              (tailWrap ab tailPost)
              (fun out _ => onExit out) I b vs := fun b vs =>
        wpBlockPartial_unfold (arm64V4ArchOpt svcNoTpidr) .erased (envCtx ab) { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
          (tailWrap ab tailPost) (fun out _ => onExit out) b vs
      let BlkState : BlockId → Arm64AtomBlockHint → SepProp := fun b bh =>
        ∃ₛ (vs : List Val) (fs : FrameState Arm64Loc)
           (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State),
          ⌜hints.blocks[b]? = some bh ∧ FsCompatOpt exactPres rb ab fs ∧
           SlotPermInv true hints bh.saved bh.retState bh.freeSlots bh.d64Spills⌝ ∗
          ctx ∗
          L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs.withSpOffset bh.spOff)
            bh.entryLocs bh.saved bh.retState vs.reverse tr s ∗
          StackRem ∗
          freeSlotsRes rb.sp bh.freeSlots ∗
          d64SpillsRes fs bh.d64Spills ∗
          tpidrOpt tpidrMode tp ∗
          I b vs
      have hTailStackNoAlloc :
          hints.chunks.any (fun | .localAlloca _ _ => true | _ => false) = false →
          ((StackBelow (rb.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
            frameChunksPadRes rb.sp (-(hints.frameSize : Int)) hints.chunks) ∗
            freeSlotsRes rb.sp (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)) =
          StackBelow rb.sp cap := fun hNoAlloc => by
        have hAlNil : fn.allocas = [] := allocas_nil_of_noLocalAlloca hChunksAlloc hNoAlloc
        have hAlEmp : allocaRes fn.allocas ab = emp := by rw [hAlNil]; rfl
        have hRecl := hReclaim
        rw [hAlEmp] at hRecl
        calc ((StackBelow (rb.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                frameChunksPadRes rb.sp (-(hints.frameSize : Int)) hints.chunks) ∗
                freeSlotsRes rb.sp (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks))
            = (StackBelow (rb.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                emp ∗ frameChunksPadRes rb.sp (-(hints.frameSize : Int)) hints.chunks ∗
                freeSlotsRes rb.sp (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)) :=
              Entails.antisymm (by sep_perm) (by sep_perm)
          _ = StackBelow rb.sp cap := hRecl
      have mkH : ∀ (b : BlockId) (blk : V4Block) (cont : BitVec 64 → SepProp),
          blk ∈ fn.blocks →
          (∀ pc', retTarget pc' ⊢ cont pc') →
          BlockInsnsHyps tpidrMode exactPres .sysv true atom pl ctxS ccTable cc hints fn onExit onUnwind (envCtx ab) tp
            rb cap maxCalleeStack calleeStack tailAllocStack indCalleeStack indCalleeExtStack
            tailAllocIndStack ab b blk.ops blk.term
            (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
            (tailWrap ab tailPost) I (fun pc' => |==> cont pc') := by
        intro b blk cont hBlkMem hRet
        have hCtxTo : ctxS ⊢ ctx := sepConj_elim_right _ _
        refine ⟨⟨blk, hBlkMem, rfl, rfl⟩,
          hAlignAtom, hFrameMod, hSpAl,
          (by rw [hRedBytesEq]; omega),
          fun h => Bool.noConfusion (hNotGo.symm.trans h),
          (by rw [hBaseOffEq]; rfl), hCap,
          hStackLe, hTailStackLe, hTailAllocStackLe, hIndStackLe, hTailIndStackLe,
          hIndExtStackLe, hIndExtTailStackLe, hTailAllocIndStackLe, hPres, hExact, hChunksAlloc,
          (by rw [hRemBaseEq, hBaseOffEq, hEntryBaseEq]; exact hReclaim),
          (fun _ => by rw [hBaseOffEq]; exact hTopSplit),
          Entails.trans hCtxTo hCode,
          fun hF => Entails.trans hCtxTo (hVen hF),
          fun desc hd => hDataRefs ab desc hAbLayout hd,
          fun desc hd => hSyms ab desc hAbLayout hd,
          fun desc hd => let ⟨h1, h2, h3⟩ := hGotRefs ab desc hAbLayout hd; ⟨h1, h2, Entails.trans hCtxTo h3⟩,
          fun desc hd => let ⟨h1, h2⟩ := hGotPairs ab desc hAbLayout hd; ⟨h1, Entails.trans hCtxTo h2⟩,
          fun desc hd => hTlsDescRefs ab desc hAbLayout hd,
          fun _ desc calleeCc sig spec hHasCall hd hcc' hsig hc =>
            let h := hCalls ab desc calleeCc sig spec hAbLayout hHasCall hd hcc' hsig hc
            ⟨h.1, Entails.trans h.2 UnwindFnSpecAt.toCallSpecAtSp_of_toCallSpec⟩,
          fun h => Bool.noConfusion (hNotGo.symm.trans h),
          fun _ desc calleeCc targetPc spec hd hcc' hc =>
            let ⟨s, sig, h1, h2, hf⟩ := hIndCalls ab desc calleeCc targetPc spec hAbLayout hd hcc' hc
            ⟨s, sig, h1, h2, Entails.trans hf UnwindFnSpecAt.toCallSpec_ind_of_toCallSpec⟩,
          fun h => Bool.noConfusion (hNotGo.symm.trans h),
          fun _ desc calleeCc sig fnPtr spec hd hcc' hsig hc =>
            hCallsInd ab desc calleeCc sig fnPtr spec hAbLayout hd hcc' hsig hc,
          fun h => Bool.noConfusion (hNotGo.symm.trans h),
          fun _ desc calleeCc sig fnPtr spec hd hcc' hsig hc =>
            hCallsIndExt ab desc calleeCc sig fnPtr spec hAbLayout hd hcc' hsig hc,
          fun h => Bool.noConfusion (hNotGo.symm.trans h),
          fun _ desc calleeCc sig fnPtr spec hd hcc' hsig hc =>
            hTailAllocIndCalls ab desc calleeCc sig fnPtr spec hAbLayout hd hcc' hsig hc,
          fun d hd => Entails.trans hCtxTo (hJumpTablesExt ab d hAbLayout hd),
          fun _ => hTailStackNoAlloc, ?_, ?_, ?_, ?_,
          (fun _ => hNoSlot),
          (fun _ pc' => Entails.of_eq (bupd_trans _)),
          (fun _ pc' => by
            rw [hEntryBaseEq]
            refine Entails.trans ?_ (bupd_intro _)
            refine Entails.trans ?_ (hRet pc')
            dsimp only [retTarget]
            exact Entails.trans (by sep_perm) (sepConj_mono_left _ (sepOr_intro_right _ _))),
          (fun h => by cases h),
          (fun hNe => absurd (cpuProfile_eq_of_beq hReqBase) hNe)⟩
        · intro hNotEx _ pc' rb2 hNoAlloc hPc' hCs
          subst hNotEx
          refine Entails.trans
            (Q := tailWrap ab tailPost (readCallConvRets cc rb2) ∗
              (regsOwn rb2 ∗ StackBelow rb.sp cap ∗ tpidrOpt tpidrMode tp)) (by sep_perm) ?_
          refine Entails.trans (sepConj_mono_left _ (hTailWrapNoAlloc ab tailPost (readCallConvRets cc rb2) hAbLayout hNoAlloc)) ?_
          refine Entails.trans (bupd_frame_r _ _) (bupd_mono (Entails.trans ?_ (hRet pc')))
          dsimp only [retTarget]
          refine Entails.trans
            (Q := (regsOwn rb2 ∗ StackBelow rb.sp cap ∗ tailPost (readCallConvRets cc rb2)) ∗ tpidrOpt tpidrMode tp)
            (by sep_perm) (sepConj_mono_left _ (Entails.trans ?_ (sepOr_intro_left _ _)))
          refine pure_sepConj_intro_left hPc' ?_
          refine Entails.trans ?_ (sepExists_intro _ rb2)
          refine pure_sepConj_intro_left hCs ?_
          exact sepConj_mono_right _ (sepConj_mono_right _ (sepOr_intro_right _ _))
        · intro hNotEx _ pc' rb2 hNonEmpty hPc' hCs
          subst hNotEx
          refine Entails.trans
            (Q := tailWrap ab tailPost (readCallConvRets cc rb2) ∗
              (regsOwn rb2 ∗ StackBelow rb.sp cap ∗ tpidrOpt tpidrMode tp)) (by sep_perm) ?_
          refine Entails.trans (sepConj_mono_left _ (hTailWrapAlloc ab tailPost (readCallConvRets cc rb2) hAbLayout hNonEmpty)) ?_
          refine Entails.trans (bupd_frame_r _ _) (bupd_mono (Entails.trans ?_ (hRet pc')))
          dsimp only [retTarget]
          refine Entails.trans
            (Q := (regsOwn rb2 ∗ StackBelow rb.sp cap ∗ tailPost (readCallConvRets cc rb2)) ∗ tpidrOpt tpidrMode tp)
            (by sep_perm) (sepConj_mono_left _ (Entails.trans ?_ (sepOr_intro_left _ _)))
          refine pure_sepConj_intro_left hPc' ?_
          refine Entails.trans ?_ (sepExists_intro _ rb2)
          refine pure_sepConj_intro_left hCs ?_
          exact sepConj_mono_right _ (sepConj_mono_right _ (sepOr_intro_right _ _))
        · intro hNotEx
          subst hNotEx
          rcases hTailMode with ⟨hTopLe, hNoTailAlloc, hTailDirect, hTailWrapAlloc'⟩ | ⟨hTailReclaimCalls, hTailAllocCalls, hTailWrapPure⟩
          · left
            refine ⟨fun _ => hTopLe, fun h => Bool.noConfusion (hNotGo.symm.trans h), hNoTailAlloc,
              fun _ desc calleeCc sig spec ⟨argVars, hTermEq⟩ hd hcc' hsig hc =>
                hTailDirect ab desc calleeCc sig spec hAbLayout ⟨blk, hBlkMem, argVars, hTermEq⟩ hd hcc' hsig hc,
              fun h => Bool.noConfusion (hNotGo.symm.trans h),
              fun pc' rb' hPc' hCs => by
                rw [hRemBaseEq, hBaseOffEq]
                refine Entails.trans
                  (Q := tailWrap ab tailPost (readCallConvRets cc rb') ∗
                    (regsOwn rb' ∗
                      StackBelow (rb.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                      frameChunksPadRes rb.sp (-(hints.frameSize : Int)) hints.chunks ∗
                      freeSlotsRes rb.sp (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks) ∗
                      tpidrOpt tpidrMode tp)) (by sep_perm) ?_
                refine Entails.trans (sepConj_mono_left _ (hTailWrapAlloc' ab tailPost (readCallConvRets cc rb') hAbLayout)) ?_
                refine Entails.trans (bupd_frame_r _ _) (bupd_mono (Entails.trans ?_ (hRet pc')))
                dsimp only [retTarget]
                refine Entails.trans
                  (Q := (regsOwn rb' ∗
                      (StackBelow (rb.sp - BitVec.ofNat 64 hints.frameSize) (cap - hints.frameSize) ∗
                        allocaRes fn.allocas ab ∗
                        frameChunksPadRes rb.sp (-(hints.frameSize : Int)) hints.chunks ∗
                        freeSlotsRes rb.sp (frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)) ∗
                      tailPost (readCallConvRets cc rb')) ∗ tpidrOpt tpidrMode tp)
                  (by sep_perm) (sepConj_mono_left _ (Entails.trans ?_ (sepOr_intro_left _ _)))
                rw [hReclaim]
                refine pure_sepConj_intro_left hPc' ?_
                refine Entails.trans ?_ (sepExists_intro _ rb')
                refine pure_sepConj_intro_left hCs ?_
                exact sepConj_mono_right _ (sepConj_mono_right _ (sepOr_intro_right _ _))⟩
          · right
            refine ⟨hNotGo,
              fun desc calleeCc sig spec hEmp ⟨argVars, hTermEq⟩ hd hcc' hsig hc =>
                hTailReclaimCalls ab desc calleeCc sig spec hAbLayout hEmp ⟨blk, hBlkMem, argVars, hTermEq⟩ hd hcc' hsig hc,
              fun desc calleeCc sig spec ⟨argVars, hTermEq⟩ hd hcc' hsig hc =>
                hTailAllocCalls ab desc calleeCc sig spec hAbLayout ⟨blk, hBlkMem, argVars, hTermEq⟩ hd hcc' hsig hc,
              fun pc' rb2 hPc' hCs => by
                refine Entails.trans
                  (Q := tailWrap ab tailPost (readCallConvRets cc rb2) ∗
                    (regsOwn rb2 ∗ StackBelow rb.sp cap ∗ tpidrOpt tpidrMode tp)) (by sep_perm) ?_
                refine Entails.trans (sepConj_mono_left _ (hTailWrapPure ab tailPost (readCallConvRets cc rb2) hAbLayout)) ?_
                refine Entails.trans (bupd_frame_r _ _) (bupd_mono (Entails.trans ?_ (hRet pc')))
                dsimp only [retTarget]
                refine Entails.trans
                  (Q := (regsOwn rb2 ∗ StackBelow rb.sp cap ∗ tailPost (readCallConvRets cc rb2)) ∗ tpidrOpt tpidrMode tp)
                  (by sep_perm) (sepConj_mono_left _ (Entails.trans ?_ (sepOr_intro_left _ _)))
                refine pure_sepConj_intro_left hPc' ?_
                refine Entails.trans ?_ (sepExists_intro _ rb2)
                refine pure_sepConj_intro_left hCs ?_
                exact sepConj_mono_right _ (sepConj_mono_right _ (sepOr_intro_right _ _))⟩
        · intro fs' pc' hCompat'
          rw [hRemBaseEq, hBaseOffEq]
          have hArm : ∀ (P : List Val → SepProp) (hInj : ∀ vs, P vs ⊢ (post vs ∨ₛ tailPost vs)),
              (L1RetRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc fs'
                (fun rets => |==> (allocaRes fn.allocas ab ∗ P rets)) pc' ∗
               StackRem ∗ freeSlotsRes rb.sp initFreeSlots ∗ tpidrOpt tpidrMode tp) ⊢ |==> cont pc' := by
            intro P hInj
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
            have hPresRel : PresRel exactPres cc rb rb' := by
              cases exactPres with
              | true =>
                  dsimp only [PresRel, ite_true]
                  intro l hl
                  by_cases hSpL : l = .sp
                  · subst hSpL
                    have hSpEq : rb'.sp = rb.sp := by
                      change sRet.sp = rb.sp; rw [hSpRet, hCompat'.1]
                    simpa [Arm64Loc.readMachineRegs] using hSpEq
                  · rw [Arm64Loc.readMachineRegs_ofState sRet l, hPresRet l hl hSpL, hCompat'.2.2.2]
              | false =>
                  dsimp only [PresRel, Bool.false_eq_true, ite_false]
                  refine calleeSavedPreserved_of_fsCompat hCompat' (hPres rfl) ?_ ?_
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
            refine Entails.trans
              (Q := (|==> (allocaRes fn.allocas ab ∗ P (readCallConvRets cc rb'))) ∗
                ((regsOwn rb' ∗ StackRem ∗ freeSlotsRes rb.sp initFreeSlots) ∗ tpidrOpt tpidrMode tp))
              (by change ((regsOwn rb' ∗ emp ∗ emp ∗
                    |==> (allocaRes fn.allocas ab ∗ P (readCallConvRets cc rb'))) ∗
                    StackRem ∗ freeSlotsRes rb.sp initFreeSlots ∗ tpidrOpt tpidrMode tp) ⊢ _; sep_perm)
              (Entails.trans (bupd_frame_r _ _) (bupd_mono (Entails.trans ?_ (hRet pc'))))
            dsimp only [retTarget]
            refine Entails.trans
              (Q := (regsOwn rb' ∗ (StackRem ∗ freeSlotsRes rb.sp initFreeSlots ∗
                allocaRes fn.allocas ab) ∗ P (readCallConvRets cc rb')) ∗ tpidrOpt tpidrMode tp)
              (by sep_perm) (sepConj_mono_left _ (Entails.trans ?_ (sepOr_intro_left _ _)))
            rw [hStackBack]
            refine pure_sepConj_intro_left (hPcRet.trans (fsCompatOpt_retAddr hCompat')) ?_
            refine Entails.trans ?_ (sepExists_intro _ rb')
            refine pure_sepConj_intro_left hPresRel ?_
            exact sepConj_mono_right _ (sepConj_mono_right _ (hInj (readCallConvRets cc rb')))
          simp only [L1ExitRel, L1TailRel, v4_sepOr]
          refine Entails.trans (Entails.of_eq (sepOr_sepConj_left _ _ _)) ?_
          exact sepOr_elim
            (hArm post (fun _ => sepOr_intro_left _ _))
            (Entails.trans (sepConj_mono_left _ (l1RetRel_false_elim (useTpidr := false) (Q := ⌜False⌝)))
              (pure_sepConj_elim_left False.elim))
      have hL1CtxS : (effErased ∗ stopTok ∗ ctx) ⊢
          l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctxS) := by
        simp only [l1Ctx, arm64L0MachineOpt_ditCtx_erased, v4_sepConj, v4_pers, ctxS]
        exact Entails.trans (SepPersistent.persistent (P := effErased ∗ stopTok ∗ ctx))
          (Entails.of_eq (sepConj_emp _).symm)
      have hL1CtxElim : l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctxS) ⊢
          (effErased ∗ stopTok ∗ ctx) := by
        simp only [l1Ctx, arm64L0MachineOpt_ditCtx_erased, v4_sepConj, v4_pers, ctxS]
        exact Entails.trans (sepConj_elim_left _ _) (pers_elim _)
      let GoalFor : (BitVec 64 → SepProp) → BlockId → Prop := fun cont b =>
        ∀ (bh : Arm64AtomBlockHint), hints.blocks[b]? = some bh →
          Reaches onExit (base + BitVec.ofNat 64 bh.off)
            (stopTok ∗ BlkState b bh)
            cont
      have hClose : ∀ (S : List BlockId) (cont : BitVec 64 → SepProp),
          (∀ pc', retTarget pc' ⊢ cont pc') →
          (∀ b, b ∉ S → GoalFor cont b) →
          ∀ b, GoalFor cont b := by
        intro S
        induction S with
        | nil =>
            intro cont _ hExt b
            exact hExt b (by simp)
        | cons h rest ih =>
            intro cont hRet hExt
            have hHdr : GoalFor cont h := by
              intro bh hBh
              cases hBlk : fn.blocks[h]? with
              | none =>
                  rw [reaches_iff_reachesEff_erased]
                  apply reachesEff_of_wpAtEff
                  refine Entails.trans (Q := BlkState h bh ∗ (effErased ∗ stopTok)) (by sep_perm) ?_
                  dsimp only [BlkState]
                  simp only [sepExists_sepConj_left]
                  refine sepExists_elim fun vs => sepExists_elim fun fs =>
                    sepExists_elim fun tr => sepExists_elim fun s => ?_
                  refine Entails.trans (Q := I h vs ∗ _) (by sep_perm) ?_
                  refine Entails.trans (sepConj_mono_left _ (hUnfoldI h vs)) ?_
                  simp only [wpBlockStep, hBlk, v4Opt_pure]
                  exact pure_sepConj_elim_left False.elim
              | some blk =>
                  have hBlkOk := checkArm64AtomBlocksAux_getElem? atom ccTable cc hints
                    (mcfgOfBase 0#64 fn.entry hints.blocks) initFreeSlots hints.blocks fn.blocks
                    hBlocksChk h bh blk hBh hBlk
                  have hBlkMem : blk ∈ fn.blocks := List.mem_of_getElem? hBlk
                  have hBhMem : bh ∈ hints.blocks := List.mem_of_getElem? hBh
                  unfold checkArm64AtomBlock at hBlkOk
                  cases hDead : bh.dead with
                  | true =>
                      rw [hDead] at hBlkOk
                      simp only [↓reduceIte, Bool.and_eq_true, List.isEmpty_iff] at hBlkOk
                      rcases hBlkOk with ⟨⟨_, hOpsNil⟩, hTermUnr⟩
                      cases hT : blk.term <;> simp [hT] at hTermUnr
                      rw [reaches_iff_reachesEff_erased]
                      apply reachesEff_of_wpAtEff
                      refine Entails.trans (Q := BlkState h bh ∗ (effErased ∗ stopTok)) (by sep_perm) ?_
                      dsimp only [BlkState]
                      simp only [sepExists_sepConj_left]
                      refine sepExists_elim fun vs => sepExists_elim fun fs =>
                        sepExists_elim fun tr => sepExists_elim fun s => ?_
                      refine Entails.trans (Q := I h vs ∗ _) (by sep_perm) ?_
                      refine Entails.trans (sepConj_mono_left _ (hUnfoldI h vs)) ?_
                      simp only [wpBlockStep, hBlk, arm64V4ArchOpt_emitLeak_erased, v4Opt_sepConj,
                        emp_sepConj, hOpsNil, wpOps, hT, wpTerm, v4Opt_pure]
                      exact pure_sepConj_elim_left False.elim
                  | false =>
                      rw [hDead] at hBlkOk
                      simp only [Bool.false_eq_true, ↓reduceIte] at hBlkOk
                      cases hStop : bh.stop with
                      | true => rw [hStop] at hBlkOk; simp at hBlkOk
                      | false =>
                      rw [hStop] at hBlkOk
                      simp only [Bool.false_eq_true, ↓reduceIte] at hBlkOk
                      let stInit : Arm64StepState :=
                        { locMap := bh.entryLocs, spOffset := bh.spOff, savedMap := bh.saved,
                          retState := bh.retState, spills := hints.spills }
                      cases hUndef : checkArm64AtomUndefLocs cc bh.undefLocs stInit blk.ops with
                      | none => rw [hUndef] at hBlkOk; simp at hBlkOk
                      | some uRes =>
                      rcases uRes with ⟨st1, ops1⟩
                      rw [hUndef] at hBlkOk; simp only [] at hBlkOk
                      have hOps1Sub := checkArm64AtomUndefLocs_ops_sub cc bh.undefLocs stInit st1 blk.ops ops1 hUndef
                      have hLiveBlk : ∀ i < bh.insnsLen, isLiveAtomOffset hints (bh.off + i * 4) := fun i hi =>
                        isLiveAtomOffset_of_block hBhMem hDead (Nat.le_add_right _ _) (by omega)
                      have hNoD64Blk : exactPres = true → ∀ i < bh.insnsLen,
                          (relocSiteAt atom.relocs (bh.off + i * 4)).isNone = true →
                          match _root_.Arm64.decode (word32OfBytesLE atom.bytes (bh.off + i * 4)) with
                          | some (.ldrSimd .D64 vt _) => !arm64IsD8To15 vt = true
                          | some (.ldpSimd .D64 vt1 vt2 _) => (!arm64IsD8To15 vt1 || !arm64IsD8To15 vt2) = true
                          | _ => True := fun hEx i hi hRelN => by
                        have hAll := (hExact hEx).2.2.2.2.2.2
                        unfold atomHasNoD64Spill at hAll
                        have hB := List.all_eq_true.mp hAll bh hBhMem
                        simp only [hDead, Bool.false_or, Bool.and_eq_true] at hB
                        have hI := List.all_eq_true.mp hB.2 i (List.mem_range.mpr hi)
                        have hSomeF : (relocSiteAt atom.relocs (bh.off + i * 4)).isSome = false := by
                          cases hR : relocSiteAt atom.relocs (bh.off + i * 4) <;> simp [hR] at hRelN ⊢
                        simp only [hSomeF, Bool.false_eq_true, ↓reduceIte] at hI
                        cases hD : _root_.Arm64.decode (word32OfBytesLE atom.bytes (bh.off + i * 4)) with
                        | none => trivial
                        | some ins =>
                            rw [hD] at hI
                            cases ins with
                            | ldrSimd sz vt _ => cases sz <;> first | trivial | exact hI
                            | ldpSimd sz vt1 vt2 _ => cases sz <;> first | trivial | exact hI
                            | _ => trivial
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
                      have hBlkNoSvc : svcNoTpidr = true ∨ tpidrMode = some .discarded ∨
                          (tpidrMode = none ∧ checkAtomNoTpidrBlockInsns atom bh.insnsLen bh.off = true) ∨
                          ops1.all (fun o => !opUsesSyscall o) = true := by
                        rcases hNoSvc with hS0 | hS1 | ⟨hN, hAll⟩ | hNoSvcFn
                        · exact Or.inl hS0
                        · exact Or.inr (Or.inl hS1)
                        · refine Or.inr (Or.inr (Or.inl ⟨hN, ?_⟩))
                          unfold checkAtomNoTpidr at hAll
                          have h1 := List.all_eq_true.mp hAll bh hBhMem
                          simpa only [hDead, Bool.false_eq_true, ↓reduceIte] using h1
                        · right; right; right
                          have hBlkAll := fnUsesSyscall_block_ops hNoSvcFn hBlkMem
                          exact List.all_eq_true.mpr fun o ho => List.all_eq_true.mp hBlkAll o (hOps1Sub o ho)
                      have ⟨hLenPos, hProgBranch⟩ :=
                        checkArm64AtomPartialProgress_getElem? hProg hBh hBlk hDead
                      let pc_hdr := base + BitVec.ofNat 64 bh.off
                      let Inv := BlkState h bh
                      let contLoop : BitVec 64 → SepProp := fun pc' => (⌜pc' = pc_hdr⌝ ∗ Inv) ∨ₛ cont pc'
                      have hAllLoop : ∀ b, GoalFor contLoop b := by
                        refine ih contLoop (fun pc' => Entails.trans (hRet pc') (sepOr_intro_right _ _)) ?_
                        intro b hbNotRest
                        by_cases hEq : b = h
                        · subst hEq
                          intro bh' hBh'
                          rw [hBh] at hBh'; injection hBh' with hBhEq; subst hBhEq
                          exact Reaches.mono_pre
                            (P' := ⌜pc_hdr = pc_hdr⌝ ∗ Inv)
                            (Entails.trans (sepConj_elim_right _ _)
                              (pure_sepConj_intro_left (rfl : pc_hdr = pc_hdr) Entails.rfl))
                            (Reaches.mono_post (fun pc' => sepOr_intro_left _ _)
                              (Reaches.refl_post onExit pc_hdr (fun pc' => ⌜pc' = pc_hdr⌝ ∗ Inv)))
                        · have hbNotIn : b ∉ h :: rest := by
                            intro hMem; simp only [List.mem_cons] at hMem
                            exact hMem.elim hEq hbNotRest
                          intro bh' hBh'
                          exact Reaches.mono_post (fun pc' => sepOr_intro_right _ _) (hExt b hbNotIn bh' hBh')
                      by_cases hCase1 : (bh.insnsLen == 1 ||
                          (match blk.term with | .switch _ _ _ => true | _ => false)) = true
                      · -- Subcase 1a: 1-insn or `.switch` block — jumps directly to distinct-PC block `tgt`
                        let Mid : BitVec 64 → SepProp := fun pc' =>
                          ∃ₛ (tgt : BlockId) (tgtBh : Arm64AtomBlockHint),
                            ⌜pc' = base + BitVec.ofNat 64 tgtBh.off ∧ hints.blocks[tgt]? = some tgtBh⌝ ∗
                            BlkState tgt tgtBh
                        refine hPartialLoop (pc_hdr := pc_hdr) (Inv := Inv) (Mid := Mid) (post := cont) ?_ ?_
                        · -- `hMid`: execute block `h`, stopping at `Mid (base + tgtBh.off)` or `cont`
                          apply reaches_bupd_post
                          rw [reaches_iff_reachesEff_erased]
                          apply reachesEff_of_wpAtEff
                          dsimp only [Inv]
                          refine Entails.trans (Q := BlkState h bh ∗
                              (effErased ∗ stopTok)) (by sep_perm) ?_
                          dsimp only [BlkState]
                          simp only [sepExists_sepConj_left]
                          refine sepExists_elim fun vs => sepExists_elim fun fs =>
                            sepExists_elim fun tr => sepExists_elim fun s => ?_
                          refine Entails.trans (Q := ⌜hints.blocks[h]? = some bh ∧ FsCompatOpt exactPres rb ab fs ∧
                              SlotPermInv true hints bh.saved bh.retState bh.freeSlots bh.d64Spills⌝ ∗ _)
                            (by sep_perm) (pure_sepConj_elim_left fun ⟨_, hCompat, hSlots⟩ => ?_)
                          have hAbFs : fs.ab = ab := fsCompatOpt_ab hCompat
                          let contMid : BitVec 64 → SepProp := fun pc' => (⌜pc' ≠ pc_hdr⌝ ∗ Mid pc') ∨ₛ cont pc'
                          have hH := mkH h blk contMid hBlkMem
                            (fun pc' => Entails.trans (hRet pc') (sepOr_intro_right _ _))
                          have hJumpMid : ∀ (tgt : BlockId) (tgtArgs : List Val) (tgtBh : Arm64AtomBlockHint)
                              (fs' : FrameState Arm64Loc) (tr' : List (AsmCore.Effect RegWidth)) (s' : _root_.Arm64.State),
                              tgt ∈ termTargets blk.term →
                              hints.blocks[tgt]? = some tgtBh →
                              FsCompatOpt exactPres rb ab fs' →
                              SlotPermInv true hints tgtBh.saved tgtBh.retState tgtBh.freeSlots tgtBh.d64Spills →
                              (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctxS) ∗
                                L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs'.withSpOffset tgtBh.spOff)
                                  tgtBh.entryLocs tgtBh.saved tgtBh.retState tgtArgs.reverse tr' s' ∗
                                StackRem ∗ freeSlotsRes rb.sp tgtBh.freeSlots ∗
                                d64SpillsRes fs' tgtBh.d64Spills ∗ tpidrOpt tpidrMode tp ∗ I tgt tgtArgs) ⊢
                              WpAtEff (fun out _ => onExit out) (base + BitVec.ofNat 64 tgtBh.off) (fun pc' => |==> contMid pc') := by
                            intro tgt tgtArgs tgtBh fs' tr' s' hMemTgt hTgtBh hCompat' hSlots'
                            have hOffNe : BitVec.ofNat 64 tgtBh.off ≠ BitVec.ofNat 64 bh.off :=
                              hProgBranch hCase1 tgt hMemTgt tgtBh hTgtBh
                            have hPcNe : base + BitVec.ofNat 64 tgtBh.off ≠ pc_hdr := by
                              intro hEq; exact hOffNe (by dsimp only [pc_hdr] at hEq; bv_omega)
                            refine wpAtEff_of_cont (Entails.trans ?_ (bupd_intro _))
                            refine Entails.trans ?_ (sepOr_intro_left _ _)
                            refine pure_sepConj_intro_left hPcNe ?_
                            dsimp only [Mid, BlkState]
                            refine Entails.trans ?_ (sepExists_intro _ tgt)
                            refine Entails.trans ?_ (sepExists_intro _ tgtBh)
                            refine pure_sepConj_intro_left ⟨rfl, hTgtBh⟩ ?_
                            refine Entails.trans ?_ (sepExists_intro _ tgtArgs)
                            refine Entails.trans ?_ (sepExists_intro _ fs')
                            refine Entails.trans ?_ (sepExists_intro _ tr')
                            refine Entails.trans ?_ (sepExists_intro _ s')
                            refine pure_sepConj_intro_left ⟨hTgtBh, hCompat', hSlots'⟩ ?_
                            refine Entails.trans (sepConj_mono_left _ hL1CtxElim) (by sep_perm)
                          have hSlow := checkArm64AtomBlockInsnsSlow_sound (svcNoTpidr := svcNoTpidr) hH
                            (fun tgt tgtArgs tgtBh fs' tr' s' hMemTgt hTgtBh hCompat' hSlots' => by
                              rw [hRemBaseEq, hBaseOffEq]
                              exact hJumpMid tgt tgtArgs tgtBh fs' tr' s' hMemTgt hTgtBh hCompat' hSlots')
                          rw [checkArm64AtomBlockInsns_eq_true_iff] at hBlkOk
                          have hNoTp' : tpidrMode = none →
                              checkAtomNoMrsTpidrBlockInsnsSlow atom bh.insnsLen bh.off = true ∨
                              ops1.all (fun op => !opUsesTlsBase op) = true := fun hF =>
                            (hBlkNoTp hF).imp (fun ht => ((checkAtomNoMrsTpidrBlockInsns_eq_true_iff atom bh.insnsLen bh.off).mp ht).2) id
                          have hNoSvc' : svcNoTpidr = true ∨ tpidrMode = some .discarded ∨
                              (tpidrMode = none ∧ checkAtomNoTpidrBlockInsnsSlow atom bh.insnsLen bh.off = true) ∨
                              ops1.all (fun op => !opUsesSyscall op) = true :=
                            hBlkNoSvc.imp id fun h0 =>
                              h0.imp id fun h1 =>
                                h1.imp (fun ⟨hm, ht⟩ => ⟨hm, ((checkAtomNoTpidrBlockInsns_eq_true_iff atom bh.insnsLen bh.off).mp ht).2⟩) id
                          let FrameBlk := StackRem ∗ freeSlotsRes rb.sp bh.freeSlots ∗ d64SpillsRes fs bh.d64Spills ∗ tpidrOpt tpidrMode tp
                          have hUndefSound := checkArm64AtomUndefLocs_sound (useTpidr := false) (svcNoTpidr := svcNoTpidr)
                            cc (effErased ∗ ctxS) (envCtx ab)
                            { tlsBase := tp } fs (fun out _ => onExit out)
                            (fun env' => wpTerm (arm64V4ArchOpt svcNoTpidr) .erased (envCtx ab) h I
                              (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                              (tailWrap ab tailPost) blk.term env')
                            FrameBlk
                            (WpAtEff (fun out _ => onExit out) pc_hdr (fun pc' => |==> contMid pc'))
                            bh.undefLocs stInit st1 blk.ops ops1 vs.reverse tr s hUndef
                            (fun env1 => by
                              have hSlots1 : SlotPermInv true hints st1.savedMap st1.retState bh.freeSlots bh.d64Spills :=
                                slotPerm_of_savedRetEq hSlots (checkArm64AtomUndefLocs_saved_ret hUndef)
                              have hS := hSlow bh.insnsLen bh.off st1 bh.freeSlots bh.d64Spills ops1 fs env1 tr s
                                hCompat hSlots1 hOps1Sub hLiveBlk hNoD64Blk (by rw [hBaseOffEq]; exact hBlkOk.2) hNoTp' hNoSvc'
                              dsimp only [BlockInsnsGoal] at hS
                              rw [hRemBaseEq, hBaseOffEq] at hS
                              exact Entails.trans (by dsimp only [FrameBlk, StackRem]; sep_perm) hS)
                          rw [hAbFs] at hUndefSound
                          refine Entails.trans (Q := I h vs ∗ _) (by sep_perm) ?_
                          refine Entails.trans (sepConj_mono_left _ (hUnfoldI h vs)) ?_
                          simp only [wpBlockStep, hBlk, arm64V4ArchOpt_emitLeak_erased, v4Opt_sepConj, emp_sepConj]
                          refine Entails.trans (Q := (effErased ∗ stopTok ∗ ctx) ∗ _) (by sep_perm) ?_
                          refine Entails.trans (sepConj_mono_left _ hL1CtxS) ?_
                          refine Entails.trans (by dsimp only [FrameBlk, StackRem, stInit]; sep_perm) hUndefSound
                        · -- `hBack`: resume from `Mid pc_mid` via `hAllLoop`
                          intro pc_mid _
                          dsimp only [Mid]
                          rw [sepExists_sepConj_right]
                          refine Reaches.exists_left fun tgt => ?_
                          rw [sepExists_sepConj_right]
                          refine Reaches.exists_left fun tgtBh => ?_
                          refine Reaches.mono_pre (P' := ⌜pc_mid = base + BitVec.ofNat 64 tgtBh.off ∧ hints.blocks[tgt]? = some tgtBh⌝ ∗
                              (stopTok ∗ BlkState tgt tgtBh))
                            (by sep_perm) (Reaches.pure_left fun ⟨hPcEq, hTgtBh⟩ => ?_)
                          rw [hPcEq]
                          exact hAllLoop tgt tgtBh hTgtBh
                      · -- Subcase 1b: `bh.insnsLen ≥ 2` and `blk.term` is not `.switch` — split after first instruction!
                        have hCase1F : (bh.insnsLen == 1 ||
                            (match blk.term with | .switch _ _ _ => true | _ => false)) = false :=
                          Bool.eq_false_iff.mpr hCase1
                        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hCase1F
                        rcases hCase1F with ⟨hLenNe1, hNotSwitchB⟩
                        have hNotSwitch : ∀ scrut arms, blk.term ≠ .switch scrut arms none := by
                          intro scrut arms hEq; rw [hEq] at hNotSwitchB; cases hNotSwitchB
                        cases hLenSucc : bh.insnsLen with
                        | zero => omega
                        | succ n =>
                        have hNPos : 1 ≤ n := by omega
                        let Mid : BitVec 64 → SepProp := fun pc' =>
                          ∃ₛ (m : Nat) (curOff' : Nat) (st' : Arm64StepState) (freeSlots' : List Int)
                             (d64Spills' : List (Arm64Loc × Int)) (remOps' : List Op)
                             (fs' : FrameState Arm64Loc) (env' : List Val)
                             (tr' : List (AsmCore.Effect RegWidth)) (s' : _root_.Arm64.State),
                            ⌜pc' = base + BitVec.ofNat 64 curOff' ∧
                             FsCompatOpt exactPres rb ab fs' ∧
                             SlotPermInv true hints st'.savedMap st'.retState freeSlots' d64Spills' ∧
                             (∀ o ∈ remOps', o ∈ blk.ops) ∧
                             (∀ i < m, isLiveAtomOffset hints (curOff' + i * 4)) ∧
                             (exactPres = true → ∀ i < m, (relocSiteAt atom.relocs (curOff' + i * 4)).isNone = true →
                               match _root_.Arm64.decode (word32OfBytesLE atom.bytes (curOff' + i * 4)) with
                               | some (.ldrSimd .D64 vt _) => !arm64IsD8To15 vt = true
                               | some (.ldpSimd .D64 vt1 vt2 _) => (!arm64IsD8To15 vt1 || !arm64IsD8To15 vt2) = true
                               | _ => True) ∧
                             checkArm64AtomBlockInsnsSlow atom ccTable cc hints (mcfgOfBase 0#64 fn.entry hints.blocks)
                               initFreeSlots blk.term m curOff' st' freeSlots' d64Spills' remOps' = true ∧
                             (tpidrMode = none →
                               checkAtomNoMrsTpidrBlockInsnsSlow atom m curOff' = true ∨
                               remOps'.all (fun op => !opUsesTlsBase op) = true) ∧
                             (svcNoTpidr = true ∨ tpidrMode = some .discarded ∨
                               (tpidrMode = none ∧ checkAtomNoTpidrBlockInsnsSlow atom m curOff' = true) ∨
                               remOps'.all (fun op => !opUsesSyscall op) = true)⌝ ∗
                            l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctxS) ∗
                            L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs'.withSpOffset st'.spOffset)
                              st'.locMap st'.savedMap st'.retState env' tr' s' ∗
                            StackRem ∗ freeSlotsRes rb.sp freeSlots' ∗ d64SpillsRes fs' d64Spills' ∗
                            tpidrOpt tpidrMode tp ∗
                            wpOps (arm64V4ArchOpt svcNoTpidr) .erased (envCtx ab) { tlsBase := tp } fs'.ab
                              (fun out _ => onExit out) remOps' env' (fun env'' =>
                                wpTerm (arm64V4ArchOpt svcNoTpidr) .erased (envCtx ab) h I
                                  (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                                  (tailWrap ab tailPost) blk.term env'')
                        refine hPartialLoop (pc_hdr := pc_hdr) (Inv := Inv) (Mid := Mid) (post := cont) ?_ ?_
                        · -- `hMid`: execute first instruction/reloc-sequence of block `h` via `checkArm64AtomBlockInsns_sound_step`
                          apply reaches_bupd_post
                          rw [reaches_iff_reachesEff_erased]
                          apply reachesEff_of_wpAtEff
                          dsimp only [Inv]
                          refine Entails.trans (Q := BlkState h bh ∗
                              (effErased ∗ stopTok)) (by sep_perm) ?_
                          dsimp only [BlkState]
                          simp only [sepExists_sepConj_left]
                          refine sepExists_elim fun vs => sepExists_elim fun fs =>
                            sepExists_elim fun tr => sepExists_elim fun s => ?_
                          refine Entails.trans (Q := ⌜hints.blocks[h]? = some bh ∧ FsCompatOpt exactPres rb ab fs ∧
                              SlotPermInv true hints bh.saved bh.retState bh.freeSlots bh.d64Spills⌝ ∗ _)
                            (by sep_perm) (pure_sepConj_elim_left fun ⟨_, hCompat, hSlots⟩ => ?_)
                          have hAbFs : fs.ab = ab := fsCompatOpt_ab hCompat
                          let contMid : BitVec 64 → SepProp := fun pc' => (⌜pc' ≠ pc_hdr⌝ ∗ Mid pc') ∨ₛ cont pc'
                          have hH := mkH h blk contMid hBlkMem
                            (fun pc' => Entails.trans (hRet pc') (sepOr_intro_right _ _))
                          rw [hLenSucc] at hBlkOk hLiveBlk hNoD64Blk hBlkNoTp hBlkNoSvc
                          rw [checkArm64AtomBlockInsns_eq_true_iff] at hBlkOk
                          have hNoTp' : tpidrMode = none →
                              checkAtomNoMrsTpidrBlockInsnsSlow atom (n + 1) bh.off = true ∨
                              ops1.all (fun op => !opUsesTlsBase op) = true := fun hF =>
                            (hBlkNoTp hF).imp (fun ht => ((checkAtomNoMrsTpidrBlockInsns_eq_true_iff atom (n + 1) bh.off).mp ht).2) id
                          have hNoSvc' : svcNoTpidr = true ∨ tpidrMode = some .discarded ∨
                              (tpidrMode = none ∧ checkAtomNoTpidrBlockInsnsSlow atom (n + 1) bh.off = true) ∨
                              ops1.all (fun op => !opUsesSyscall op) = true :=
                            hBlkNoSvc.imp id fun h0 =>
                              h0.imp id fun h1 =>
                                h1.imp (fun ⟨hm, ht⟩ => ⟨hm, ((checkAtomNoTpidrBlockInsns_eq_true_iff atom (n + 1) bh.off).mp ht).2⟩) id
                          have hIhMid : ∀ m < n + 1, BlockInsnsSlowPropAt (fun off' => bh.off < off' ∧ off' ≤ bh.off + 20)
                              tpidrMode exactPres svcNoTpidr true atom pl ctxS ccTable cc hints fn onExit
                              (envCtx ab) tp rb cap ab h blk.ops blk.term
                              (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                              (tailWrap ab tailPost) I (fun pc' => |==> contMid pc') m := by
                            intro m _ curOff' st' fs' d64' remOps' frame' env' tr' s'
                              hC' hSl' hOps' hLive' hNoD64' hChk' hTp' hSvc' ⟨hLt, hLe⟩
                            rw [hBaseOffEq] at hChk'
                            have hPcNe : base + BitVec.ofNat 64 curOff' ≠ pc_hdr :=
                              bv64_add_ofNat_ne_of_lt_le20 base hLt hLe
                            refine wpAtEff_of_cont (Entails.trans ?_ (bupd_intro _))
                            refine Entails.trans ?_ (sepOr_intro_left _ _)
                            refine pure_sepConj_intro_left hPcNe ?_
                            dsimp only [Mid]
                            refine Entails.trans ?_ (sepExists_intro _ m)
                            refine Entails.trans ?_ (sepExists_intro _ curOff')
                            refine Entails.trans ?_ (sepExists_intro _ st')
                            refine Entails.trans ?_ (sepExists_intro _ fs')
                            refine Entails.trans ?_ (sepExists_intro _ d64')
                            refine Entails.trans ?_ (sepExists_intro _ remOps')
                            refine Entails.trans ?_ (sepExists_intro _ frame')
                            refine Entails.trans ?_ (sepExists_intro _ env')
                            refine Entails.trans ?_ (sepExists_intro _ tr')
                            refine Entails.trans ?_ (sepExists_intro _ s')
                            refine pure_sepConj_intro_left
                              ⟨rfl, hC', hSl', hOps', hLive', hNoD64', hChk', hTp', hSvc'⟩ ?_
                            rw [hRemBaseEq, hBaseOffEq]; dsimp only [StackRem]; sep_perm
                          let FrameBlk := StackRem ∗ freeSlotsRes rb.sp bh.freeSlots ∗ d64SpillsRes fs bh.d64Spills ∗ tpidrOpt tpidrMode tp
                          have hUndefSound := checkArm64AtomUndefLocs_sound (useTpidr := false) (svcNoTpidr := svcNoTpidr)
                            cc (effErased ∗ ctxS) (envCtx ab)
                            { tlsBase := tp } fs (fun out _ => onExit out)
                            (fun env' => wpTerm (arm64V4ArchOpt svcNoTpidr) .erased (envCtx ab) h I
                              (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                              (tailWrap ab tailPost) blk.term env')
                            FrameBlk
                            (WpAtEff (fun out _ => onExit out) pc_hdr (fun pc' => |==> contMid pc'))
                            bh.undefLocs stInit st1 blk.ops ops1 vs.reverse tr s hUndef
                            (fun env1 => by
                              have hSlots1 : SlotPermInv true hints st1.savedMap st1.retState bh.freeSlots bh.d64Spills :=
                                slotPerm_of_savedRetEq hSlots (checkArm64AtomUndefLocs_saved_ret hUndef)
                              have hStep := checkArm64AtomBlockInsns_sound_step hH n bh.off st1 bh.freeSlots bh.d64Spills ops1
                                fs env1 tr s hCompat hSlots1 hOps1Sub hLiveBlk hNoD64Blk
                                (by rw [hBaseOffEq]; exact hBlkOk.2) hNoTp' hNoSvc'
                                (fun hImpossible => by
                                  rcases hImpossible with hZero | ⟨sc, ar, hSw⟩
                                  · omega
                                  · exact False.elim (hNotSwitch sc ar hSw))
                                (fwd_ih_u hIhMid)
                              dsimp only [BlockInsnsGoal] at hStep
                              rw [hRemBaseEq, hBaseOffEq] at hStep
                              exact Entails.trans (by dsimp only [FrameBlk, StackRem]; sep_perm) hStep)
                          rw [hAbFs] at hUndefSound
                          refine Entails.trans (Q := I h vs ∗ _) (by sep_perm) ?_
                          refine Entails.trans (sepConj_mono_left _ (hUnfoldI h vs)) ?_
                          simp only [wpBlockStep, hBlk, arm64V4ArchOpt_emitLeak_erased, v4Opt_sepConj, emp_sepConj]
                          refine Entails.trans (Q := (effErased ∗ stopTok ∗ ctx) ∗ _) (by sep_perm) ?_
                          refine Entails.trans (sepConj_mono_left _ hL1CtxS) ?_
                          refine Entails.trans (by dsimp only [FrameBlk, StackRem, stInit]; sep_perm) hUndefSound
                        · -- `hBack`: finish remaining `m` insns of block `h` via `checkArm64AtomBlockInsnsSlow_sound`,
                          -- delegating any block jump (including self-loop `tgt = h`) to `hAllLoop`!
                          intro pc_mid _
                          apply reaches_bupd_post
                          rw [reaches_iff_reachesEff_erased]
                          apply reachesEff_of_wpAtEff
                          refine Entails.trans (Q := Mid pc_mid ∗
                              (effErased ∗ stopTok)) (by sep_perm) ?_
                          dsimp only [Mid]
                          simp only [sepExists_sepConj_left]
                          refine sepExists_elim fun m => sepExists_elim fun curOff' =>
                            sepExists_elim fun st' => sepExists_elim fun fs' =>
                            sepExists_elim fun d64' => sepExists_elim fun remOps' =>
                            sepExists_elim fun frame' => sepExists_elim fun env' =>
                            sepExists_elim fun tr' => sepExists_elim fun s' => ?_
                          rw [sepConj_assoc]
                          refine pure_sepConj_elim_left fun ⟨hPcEq, hC', hSl', hOps', hLive', hNoD64', hChk', hTp', hSvc'⟩ => ?_
                          rw [hPcEq]
                          have hHBack := mkH h blk contLoop hBlkMem
                            (fun pc' => Entails.trans (hRet pc') (sepOr_intro_right _ _))
                          have hJumpBack : ∀ (tgt : BlockId) (tgtArgs : List Val) (tgtBh : Arm64AtomBlockHint)
                              (fsJ : FrameState Arm64Loc) (trJ : List (AsmCore.Effect RegWidth)) (sJ : _root_.Arm64.State),
                              tgt ∈ termTargets blk.term →
                              hints.blocks[tgt]? = some tgtBh →
                              FsCompatOpt exactPres rb ab fsJ →
                              SlotPermInv true hints tgtBh.saved tgtBh.retState tgtBh.freeSlots tgtBh.d64Spills →
                              (l1Ctx (arm64L0MachineOpt false) .erased (effErased ∗ ctxS) ∗
                                L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fsJ.withSpOffset tgtBh.spOff)
                                  tgtBh.entryLocs tgtBh.saved tgtBh.retState tgtArgs.reverse trJ sJ ∗
                                StackRem ∗ freeSlotsRes rb.sp tgtBh.freeSlots ∗
                                d64SpillsRes fsJ tgtBh.d64Spills ∗ tpidrOpt tpidrMode tp ∗ I tgt tgtArgs) ⊢
                              WpAtEff (fun out _ => onExit out) (base + BitVec.ofNat 64 tgtBh.off) (fun pc' => |==> contLoop pc') := by
                            intro tgt tgtArgs tgtBh fsJ trJ sJ _ hTgtBh hCompatJ hSlotsJ
                            have hReachTgt := hAllLoop tgt tgtBh hTgtBh
                            rw [reaches_iff_reachesEff_erased] at hReachTgt
                            have hWpTgt := Entails.trans (wpAtEff_of_reachesEff hReachTgt)
                              (wpAtEff_mono (fun pc' => bupd_intro _))
                            refine Entails.trans (sepConj_mono_left _ hL1CtxElim) ?_
                            refine Entails.trans ?_ hWpTgt
                            dsimp only [BlkState]
                            refine Entails.trans
                              (Q := effErased ∗ stopTok ∗
                                (ctx ∗
                                  L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fsJ.withSpOffset tgtBh.spOff)
                                    tgtBh.entryLocs tgtBh.saved tgtBh.retState tgtArgs.reverse trJ sJ ∗
                                  StackRem ∗ freeSlotsRes rb.sp tgtBh.freeSlots ∗
                                  d64SpillsRes fsJ tgtBh.d64Spills ∗ tpidrOpt tpidrMode tp ∗ I tgt tgtArgs))
                              (by sep_perm) ?_
                            refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
                            refine Entails.trans ?_ (sepExists_intro _ tgtArgs)
                            refine Entails.trans ?_ (sepExists_intro _ fsJ)
                            refine Entails.trans ?_ (sepExists_intro _ trJ)
                            refine Entails.trans ?_ (sepExists_intro _ sJ)
                            exact pure_sepConj_intro_left ⟨hTgtBh, hCompatJ, hSlotsJ⟩ (Entails.refl _)
                          have hSlowBack := checkArm64AtomBlockInsnsSlow_sound (svcNoTpidr := svcNoTpidr) hHBack
                            (fun tgt tgtArgs tgtBh fsJ trJ sJ hMem hTgtBh hCompatJ hSlotsJ => by
                              rw [hRemBaseEq, hBaseOffEq]
                              exact hJumpBack tgt tgtArgs tgtBh fsJ trJ sJ hMem hTgtBh hCompatJ hSlotsJ)
                            m curOff' st' fs' d64' remOps' frame' env' tr' s'
                            hC' hSl' hOps' hLive' hNoD64' (by rw [hBaseOffEq]; exact hChk') hTp' hSvc' trivial
                          dsimp only [BlockInsnsGoal] at hSlowBack
                          rw [hRemBaseEq, hBaseOffEq] at hSlowBack
                          exact Entails.trans (by dsimp only [StackRem]; sep_perm) hSlowBack
            -- Now `hHdr : GoalFor cont h` holds; close all blocks via `ih` on `rest`!
            refine ih cont hRet ?_
            intro b hbNotRest
            by_cases hEq : b = h
            · subst hEq; exact hHdr
            · refine hExt b ?_
              intro hMem; simp only [List.mem_cons] at hMem
              exact hMem.elim hEq hbNotRest
      have hAllBlocks : ∀ b, GoalFor retTarget b := by
        refine hClose (List.range hints.blocks.length) retTarget (fun _ => Entails.refl _) ?_
        intro b hbNotIn bh hBh
        have hLt : b < hints.blocks.length := (List.getElem?_eq_some_iff.mp hBh).1
        exact False.elim (hbNotIn (List.mem_range.mpr hLt))
      -- Instantiate at `fn.entry` (`eh`)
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
          L1StepRel (arm64L0MachineOpt false) .erased { tlsBase := tp } cc (fs0.withSpOffset eh.spOff)
            eh.entryLocs eh.saved eh.retState (readCallConvArgs cc rb).reverse [] s0 := by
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
      have hEhFsEq : freeSlotsRes rb.sp initFreeSlots = freeSlotsRes rb.sp eh.freeSlots :=
        (permSlots_sound rb.sp hEhFsPerm).symm
      have hEhD64Eq : d64SpillsRes fs0 eh.d64Spills = emp := by rw [hEhD64Nil]; rfl
      have hEntryGoal := hAllBlocks fn.entry eh hEntryH
      rw [hEhOff0] at hEntryGoal
      refine Reaches.mono_pre ?_ hEntryGoal
      dsimp only [BlkState]
      refine Entails.trans
        (Q := stopTok ∗
          (ctx ∗ regsOwn rb ∗ StackRem ∗ freeSlotsRes rb.sp initFreeSlots ∗ emp ∗ tpidrOpt tpidrMode tp ∗
            ((allocaRes fn.allocas ab -∗ I fn.entry (readCallConvArgs cc rb)) ∗ allocaRes fn.allocas ab)))
        (by dsimp only [StackRem, PadRes, initFreeSlots, ab, I, wpFnPartial]; sep_perm) ?_
      refine sepConj_mono_right _ ?_
      refine Entails.trans ?_ (sepExists_intro _ (readCallConvArgs cc rb))
      refine Entails.trans ?_ (sepExists_intro _ fs0)
      refine Entails.trans ?_ (sepExists_intro _ [])
      refine Entails.trans ?_ (sepExists_intro _ s0)
      have hEntrySlots : SlotPermInv true hints eh.saved eh.retState eh.freeSlots eh.d64Spills := fun _ => by
        rw [hEhSaved, hEhRet, hEhD64Nil, hBaseOffEq]
        simp only [occupiedSlots, preservedMapSlots_allInReg, savedLocSlots, List.map_nil, List.nil_append]
        exact permSlots_to_perm hEhFsPerm
      refine pure_sepConj_intro_left ⟨hEntryH, fsCompatOpt_entry exactPres rb ab, hEntrySlots⟩ ?_
      rw [hEhD64Eq]
      exact sepConj_mono Entails.rfl (sepConj_mono hEntryStepRel
        (sepConj_mono Entails.rfl (sepConj_mono (Entails.of_eq hEhFsEq)
          (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepImp_mp _ _))))))

private theorem arm64AtomBridge_abiLowerSoundPartialOptCore
    (tpidrMode : Option Dfrac) (exactPres : Bool)
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (stopTok : SepProp) [SepPersistent stopTok]
    (hPartialLoop : ∀ {pc_hdr : BitVec 64} {Inv : SepProp} {Mid post : BitVec 64 → SepProp},
      Reaches onExit pc_hdr (stopTok ∗ Inv) (fun pc => (⌜pc ≠ pc_hdr⌝ ∗ Mid pc) ∨ₛ post pc) →
      (∀ pc_mid, pc_mid ≠ pc_hdr →
        Reaches onExit pc_mid (stopTok ∗ Mid pc_mid) (fun pc => (⌜pc = pc_hdr⌝ ∗ Inv) ∨ₛ post pc)) →
      Reaches onExit pc_hdr (stopTok ∗ Inv) post)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (indCalleeStack : Arm64IndCallDesc → Nat)
    (indCalleeExtStack : Arm64IndCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : exactPres = false → ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hExact : exactPres = true →
      hints.callees = [] ∧ hints.indCalls = [] ∧ hints.indCallees = [] ∧
      hints.tailAllocCallees = [] ∧ hints.indCalleesExt = [] ∧ hints.tailAllocIndCallees = [] ∧
      atomHasNoD64Spill atom hints = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : exactPres = false → ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hProg : checkArm64AtomPartialProgress hints fn = true)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial)
    (hNoTp : tpidrMode = none → checkAtomNoTpidr atom hints = true ∨ fnUsesTlsBase fn = false)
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
    (hIndExtStackLe : ∀ d ∈ hints.indCalleesExt, indCalleeExtStack d ≤ maxCalleeStack)
    (hNoTailInd : hints.tailAllocIndCallees = [])
    (hTailTopLe :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true ∨
      (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks))
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      ((stopTok ∗ ctx) ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ hints.dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend)
    (hSyms : ∀ desc ∈ hints.syms, envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend)
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalls →
      ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : CallSig),
        indStack ≤ (if desc.isTail then hints.frameSize + maxCalleeStack else maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        ((stopTok ∗ ctx) ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)))
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      (stopTok ∗ ctx) ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec))
    (hCallsIndExt : ∀ (desc : Arm64IndCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCalleesExt →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeExtStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      (stopTok ∗ ctx) ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec))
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
        FrameChunksAbLayoutMin (hints.frameSize + maxCalleeStack) hints.frameSize hints.chunks ab ∧
        Reaches onExit (pl.atomAddr atom.id)
          (stopTok ∗
            ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
              (allocaRes fn.allocas ab -∗
                wpFnPartial arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
                  (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                  (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                  (fun out _ => onExit out) (readCallConvArgs cc rb))) ∗
             tpidrOpt tpidrMode tp))
          (fun pc' => (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜PresRel exactPres cc rb rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp cap ∗
            (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∗
           tpidrOpt tpidrMode tp) := by
  have hGen := arm64AtomBridge_abiLowerSoundPartialOptGenAt 0 tpidrMode exactPres (svcNoTpidr := false)
    onExit stopTok hPartialLoop (fun _ => ⌜False⌝) atom pl ctx ccTable cc hints fn (fun _ => envCtx)
    (fun ab tp' rets => |==> (allocaRes fn.allocas ab ∗ tp' rets))
    maxCalleeStack calleeStack (fun d => d.stackNeed) indCalleeStack indCalleeExtStack (fun d => d.stackNeed)
    hcc hPres hExact hCode hVen hChk hProg hNoStxr
    (fun hNone => (hNoTp hNone).imp (checkAtomNoMrsTpidr_of_checkAtomNoTpidr atom hints) id)
    (Or.inr hNoSvc)
    hStackLe hTailStackLe (fun d hd => False.elim (hNoTailAlloc d hd))
    hIndStackLe hTailIndStackLe hIndExtStackLe
    (fun d hd => Nat.le_trans (hIndExtStackLe d hd) (Nat.le_add_left _ _))
    (fun d hd => by rw [hNoTailInd] at hd; cases hd)
    (fun ab tp' rets _ _ => bupd_mono (sepConj_elim_right _ _))
    (fun _ _ _ _ hNe => False.elim (hNe hNoTailInd))
    (fun _ desc calleeCc sig spec _ _ hd hCc hSig hCall =>
      let h := hCalls desc calleeCc sig spec hd hCc hSig hCall
      ⟨h.1, Entails.trans h.2 (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩))⟩)
    (Or.inl ⟨hTailTopLe, hNoTailAlloc,
      fun _ desc calleeCc sig spec _ _ hd hCc hSig hCall =>
        let h := hCalls desc calleeCc sig spec hd hCc hSig hCall
        ⟨h.1, Entails.trans h.2 (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩))⟩,
      fun _ _ _ _ => Entails.refl _⟩)
    (fun _ desc _ => hDataRefs desc)
    (fun _ desc _ => hSyms desc)
    (fun _ desc calleeCc targetPc spec _ hd hCc hCall =>
      let ⟨s, sig, h1, h2, hf⟩ := hIndCalls desc calleeCc targetPc spec hd hCc hCall
      ⟨s, sig, h1, h2, Entails.trans hf (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩))⟩)
    (fun _ desc calleeCc sig fnPtr spec _ hd hCc hSig hCall =>
      Entails.trans (hCallsInd desc calleeCc sig fnPtr spec hd hCc hSig hCall)
        (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩)))
    (fun _ desc calleeCc sig fnPtr spec _ hd hCc hSig hCall =>
      Entails.trans (hCallsIndExt desc calleeCc sig fnPtr spec hd hCc hSig hCall)
        (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩)))
    (fun _ desc _ _ _ _ _ hd => by rw [hNoTailInd] at hd; cases hd)
    (fun _ d _ => hJumpTablesExt d)
    (fun _ desc _ => hGotRefs desc)
    (fun _ desc _ => hGotPairs desc)
    (fun _ desc _ => hTlsDescRefs desc)
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hLay, hReach⟩ := hGen tp rb cap post tailPost hSpAl hCap
  rw [show pl.atomAddr atom.id + BitVec.ofNat 64 0 = pl.atomAddr atom.id by bv_omega] at hReach
  exact ⟨ab, hLay, Reaches.mono_post (fun pc' =>
    sepConj_mono_left _ (sepOr_elim (Entails.refl _)
      (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left False.elim)))) hReach⟩

public section

/-- `tpidr`-free placement-generic Cert 1 partial-correctness soundness theorem over
    `checkArm64Atom = true`, exposing `FrameChunksAbLayout`, requiring only live veneers
    (`AtomLiveVeneersLoaded`), and supporting symbolic callee stack bounds, direct `BL` calls,
    indirect `BLR` calls, and arbitrary unbounded retry/RNG/server loops via `wpFnPartial` /
    `Reaches.partial_loop_multi` under `stopAllowed (partialStop onExit)`. -/
theorem arm64AtomBridge_abiLowerSoundPartialNoTpidrWith_liveVeneers
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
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
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      ((stopAllowed (partialStop onExit) ∗ ctx) ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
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
        ((stopAllowed (partialStop onExit) ∗ ctx) ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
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
      (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks) := by
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (arm64TailTop_of_all_not_jump26 (by decide))))
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCallees, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      (stopAllowed (partialStop onExit) ∗ ctx) ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hIndExtEmpty : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJtExtEmpty : ∀ d ∈ hints.jumpTablesExt, False := by intro _ h; cases h)
    (hProg : checkArm64AtomPartialProgress hints fn = true := by decide)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundPartialNoTpidrWith onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn := by
  have hCore := arm64AtomBridge_abiLowerSoundPartialOptCore none false onExit
    (stopAllowed (partialStop onExit)) (fun hM hB => Reaches.partial_loop_multi hM hB) atom pl ctx ccTable cc hints fn
    envCtx maxCalleeStack calleeStack indCalleeStack (fun d => d.stackNeed) hcc (fun _ => hPres) (fun h => by cases h)
    hCode (fun _ => hVen)
    hChk hProg hNoStxr (fun _ => Or.inl hNoTp) (Or.inr (Or.inl ⟨rfl, hNoTp⟩))
    (fun d hd _ => hStackLe d hd)
    (fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
    hNoTailAlloc
    (fun d hd _ => hIndStackLe d hd)
    (fun d hd _ => Nat.le_trans (hIndStackLe d hd) (Nat.le_add_left _ _))
    (fun d hd => False.elim (hIndExtEmpty d hd)) hNoTailInd
    hTailTop hCalls hDataRefs hSyms hIndCalls hCallsInd
    (fun d _ _ _ _ hd => False.elim (hIndExtEmpty d hd))
    (fun d hd => False.elim (hJtExtEmpty d hd))
    hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hLay, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  refine ⟨ab, hLay.toLayout, ?_⟩
  simp only [tpidrOpt, PresRel, Bool.false_eq_true, ↓reduceIte] at hReach
  exact Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach

/-- `tpidr`-free placement-generic Cert 1 partial-correctness soundness theorem over
    `checkArm64Atom = true`, exposing `FrameChunksAbLayout` and supporting symbolic callee stack
    bounds, direct `BL` calls, indirect `BLR` calls, and arbitrary unbounded retry/RNG/server loops
    via `wpFnPartial` / `Reaches.partial_loop_multi` under `stopAllowed (partialStop onExit)`. -/
theorem arm64AtomBridge_abiLowerSoundPartialNoTpidrWith
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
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
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      ((stopAllowed (partialStop onExit) ∗ ctx) ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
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
        ((stopAllowed (partialStop onExit) ∗ ctx) ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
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
      (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks) := by
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (arm64TailTop_of_all_not_jump26 (by decide))))
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCallees, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      (stopAllowed (partialStop onExit) ∗ ctx) ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hIndExtEmpty : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJtExtEmpty : ∀ d ∈ hints.jumpTablesExt, False := by intro _ h; cases h)
    (hProg : checkArm64AtomPartialProgress hints fn = true := by decide)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundPartialNoTpidrWith onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn :=
  arm64AtomBridge_abiLowerSoundPartialNoTpidrWith_liveVeneers onExit atom pl ctx ccTable cc hints fn
    envCtx maxCalleeStack calleeStack hcc hPres hCode
    (Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded)
    hChk hNoTp hStackLe hCalls hDataRefs hIndCalls hGotRefs hSyms hTailTop
    indCalleeStack hIndStackLe hCallsInd hGotPairs hTlsDescRefs
    hNoTailAlloc hIndExtEmpty hNoTailInd hJtExtEmpty hProg hNoStxr

/-- Monitor-aware `tpidr`-free placement-generic Cert 1 partial-correctness soundness theorem
    over `checkArm64Atom = true`, requiring only live veneers (`AtomLiveVeneersLoaded`) and
    consuming `stopAllowedMon (partialStopMon onExit)` via `Reaches.partial_loop_multi_mon`. -/
theorem arm64AtomBridge_abiLowerSoundPartialMonNoTpidrWith_liveVeneers
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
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
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      ((stopAllowedMon (partialStopMon onExit) ∗ ctx) ⊢
        FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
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
        ((stopAllowedMon (partialStopMon onExit) ∗ ctx) ⊢
          FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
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
      (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks) := by
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (arm64TailTop_of_all_not_jump26 (by decide))))
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCallees, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      (stopAllowedMon (partialStopMon onExit) ∗ ctx) ⊢
        FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hIndExtEmpty : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJtExtEmpty : ∀ d ∈ hints.jumpTablesExt, False := by intro _ h; cases h)
    (hProg : checkArm64AtomPartialProgress hints fn = true := by decide)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundPartialMonNoTpidrWith onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn := by
  have hCore := arm64AtomBridge_abiLowerSoundPartialOptCore none false onExit
    (stopAllowedMon (partialStopMon onExit)) (fun hM hB => Reaches.partial_loop_multi_mon hM hB)
    atom pl ctx ccTable cc hints fn
    envCtx maxCalleeStack calleeStack indCalleeStack (fun d => d.stackNeed) hcc (fun _ => hPres) (fun h => by cases h)
    hCode (fun _ => hVen)
    hChk hProg hNoStxr (fun _ => Or.inl hNoTp) (Or.inr (Or.inl ⟨rfl, hNoTp⟩))
    (fun d hd _ => hStackLe d hd)
    (fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
    hNoTailAlloc
    (fun d hd _ => hIndStackLe d hd)
    (fun d hd _ => Nat.le_trans (hIndStackLe d hd) (Nat.le_add_left _ _))
    (fun d hd => False.elim (hIndExtEmpty d hd)) hNoTailInd
    hTailTop hCalls hDataRefs hSyms hIndCalls hCallsInd
    (fun d _ _ _ _ hd => False.elim (hIndExtEmpty d hd))
    (fun d hd => False.elim (hJtExtEmpty d hd))
    hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hLay, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  refine ⟨ab, hLay.toLayout, ?_⟩
  simp only [tpidrOpt, PresRel, Bool.false_eq_true, ↓reduceIte] at hReach
  exact Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach

/-- Monitor-aware `tpidr`-free placement-generic Cert 1 partial-correctness soundness theorem
    over `checkArm64Atom = true`, consuming `stopAllowedMon (partialStopMon onExit)` via
    `Reaches.partial_loop_multi_mon`. -/
theorem arm64AtomBridge_abiLowerSoundPartialMonNoTpidrWith
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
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
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      ((stopAllowedMon (partialStopMon onExit) ∗ ctx) ⊢
        FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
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
        ((stopAllowedMon (partialStopMon onExit) ∗ ctx) ⊢
          FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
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
      (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks) := by
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (arm64TailTop_of_all_not_jump26 (by decide))))
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCallees, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      (stopAllowedMon (partialStopMon onExit) ∗ ctx) ⊢
        FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hIndExtEmpty : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJtExtEmpty : ∀ d ∈ hints.jumpTablesExt, False := by intro _ h; cases h)
    (hProg : checkArm64AtomPartialProgress hints fn = true := by decide)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundPartialMonNoTpidrWith onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn :=
  arm64AtomBridge_abiLowerSoundPartialMonNoTpidrWith_liveVeneers onExit atom pl ctx ccTable cc hints fn
    envCtx maxCalleeStack calleeStack hcc hPres hCode
    (Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded)
    hChk hNoTp hStackLe hCalls hDataRefs hIndCalls hGotRefs hSyms hTailTop
    indCalleeStack hIndStackLe hCallsInd hGotPairs hTlsDescRefs
    hNoTailAlloc hIndExtEmpty hNoTailInd hJtExtEmpty hProg hNoStxr

/-- Minimum-SP variant of `arm64AtomBridge_abiLowerSoundPartialNoTpidrWith` exposing
    `FrameChunksAbLayoutMin (hints.frameSize + maxCalleeStack) hints.frameSize hints.chunks`. -/
theorem arm64AtomBridge_abiLowerSoundPartialNoTpidrWithMin
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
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
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      ((stopAllowed (partialStop onExit) ∗ ctx) ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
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
        ((stopAllowed (partialStop onExit) ∗ ctx) ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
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
      (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks) := by
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (arm64TailTop_of_all_not_jump26 (by decide))))
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCallees, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      (stopAllowed (partialStop onExit) ∗ ctx) ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hIndExtEmpty : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJtExtEmpty : ∀ d ∈ hints.jumpTablesExt, False := by intro _ h; cases h)
    (hProg : checkArm64AtomPartialProgress hints fn = true := by decide)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundPartialNoTpidrWith onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayoutMin (hints.frameSize + maxCalleeStack) hints.frameSize hints.chunks) fn := by
  have hCore := arm64AtomBridge_abiLowerSoundPartialOptCore none false onExit
    (stopAllowed (partialStop onExit)) (fun hM hB => Reaches.partial_loop_multi hM hB) atom pl ctx ccTable cc hints fn
    envCtx maxCalleeStack calleeStack indCalleeStack (fun d => d.stackNeed) hcc (fun _ => hPres) (fun h => by cases h)
    hCode (fun _ => Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded)
    hChk hProg hNoStxr (fun _ => Or.inl hNoTp) (Or.inr (Or.inl ⟨rfl, hNoTp⟩))
    (fun d hd _ => hStackLe d hd)
    (fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
    hNoTailAlloc
    (fun d hd _ => hIndStackLe d hd)
    (fun d hd _ => Nat.le_trans (hIndStackLe d hd) (Nat.le_add_left _ _))
    (fun d hd => False.elim (hIndExtEmpty d hd)) hNoTailInd
    hTailTop hCalls hDataRefs hSyms hIndCalls hCallsInd
    (fun d _ _ _ _ hd => False.elim (hIndExtEmpty d hd))
    (fun d hd => False.elim (hJtExtEmpty d hd))
    hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hLay, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  refine ⟨ab, hLay, ?_⟩
  simp only [tpidrOpt, PresRel, Bool.false_eq_true, ↓reduceIte] at hReach
  exact Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach

/-- `tpidr`-free placement-generic Cert 1 partial-correctness soundness theorem over
    `checkArm64Atom = true`. -/
theorem arm64AtomBridge_abiLowerSoundPartialNoTpidr
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hNoTp : checkAtomNoTpidr atom hints = true)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      ((stopAllowed (partialStop onExit) ∗ ctx) ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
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
        ((stopAllowed (partialStop onExit) ∗ ctx) ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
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
      (stopAllowed (partialStop onExit) ∗ ctx) ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hIndExtEmpty : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJtExtEmpty : ∀ d ∈ hints.jumpTablesExt, False := by intro _ h; cases h)
    (hProg : checkArm64AtomPartialProgress hints fn = true := by decide)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundPartialNoTpidr onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + hints.maxCalleeStack) .sysv fn := by
  have hCore := arm64AtomBridge_abiLowerSoundPartialOptCore none false onExit
    (stopAllowed (partialStop onExit)) (fun hM hB => Reaches.partial_loop_multi hM hB) atom pl ctx ccTable cc hints fn
    envCtx hints.maxCalleeStack (fun d => d.stackNeed) (fun d => d.stackNeed) (fun d => d.stackNeed)
    hcc (fun _ => hPres) (fun h => by cases h)
    hCode (fun _ => Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded)
    hChk hProg hNoStxr (fun _ => Or.inl hNoTp) (Or.inr (Or.inl ⟨rfl, hNoTp⟩))
    (fun _ _ h => h) (fun _ _ h => h) hNoTailAlloc
    (fun _ _ h => h) (fun _ _ h => h)
    (fun d hd => False.elim (hIndExtEmpty d hd)) hNoTailInd
    (Or.inr (Or.inr (fun _ _ _ h => h)))
    hCalls hDataRefs hSyms hIndCalls hCallsInd
    (fun d _ _ _ _ hd => False.elim (hIndExtEmpty d hd))
    (fun d hd => False.elim (hJtExtEmpty d hd))
    hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, _, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  refine ⟨ab, ?_⟩
  simp only [tpidrOpt, PresRel, Bool.false_eq_true, ↓reduceIte] at hReach
  exact Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach

/-- Placement-generic Cert 1 partial-correctness soundness theorem with `tpidrOwn .discarded tp`,
    exposing `FrameChunksAbLayout` and supporting symbolic callee stack bounds, direct `BL` calls,
    indirect `BLR` calls, and arbitrary unbounded retry/RNG/server loops. -/
theorem arm64AtomBridge_abiLowerSoundPartialTpidrWith
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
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
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      ((stopAllowed (partialStop onExit) ∗ ctx) ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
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
        ((stopAllowed (partialStop onExit) ∗ ctx) ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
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
      (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks) := by
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (arm64TailTop_of_all_not_jump26 (by decide))))
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCallees, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      (stopAllowed (partialStop onExit) ∗ ctx) ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hIndExtEmpty : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJtExtEmpty : ∀ d ∈ hints.jumpTablesExt, False := by intro _ h; cases h)
    (hProg : checkArm64AtomPartialProgress hints fn = true := by decide)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundPartialTpidrWith onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn := by
  have hCore := arm64AtomBridge_abiLowerSoundPartialOptCore (some .discarded) false onExit
    (stopAllowed (partialStop onExit)) (fun hM hB => Reaches.partial_loop_multi hM hB) atom pl ctx
    ccTable cc hints fn envCtx maxCalleeStack calleeStack indCalleeStack (fun d => d.stackNeed)
    hcc (fun _ => hPres) (fun h => by cases h)
    hCode (fun _ => Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded)
    hChk hProg hNoStxr (fun h => by cases h) (Or.inl rfl)
    (fun d hd _ => hStackLe d hd)
    (fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
    hNoTailAlloc
    (fun d hd _ => hIndStackLe d hd)
    (fun d hd _ => Nat.le_trans (hIndStackLe d hd) (Nat.le_add_left _ _))
    (fun d hd => False.elim (hIndExtEmpty d hd)) hNoTailInd
    hTailTop hCalls hDataRefs hSyms hIndCalls hCallsInd
    (fun d _ _ _ _ hd => False.elim (hIndExtEmpty d hd))
    (fun d hd => False.elim (hJtExtEmpty d hd))
    hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hLay, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  refine ⟨ab, hLay.toLayout, ?_⟩
  simp only [tpidrOpt, PresRel, Bool.false_eq_true, ↓reduceIte] at hReach
  exact hReach

/-- Placement-generic Cert 1 partial-correctness soundness theorem with `tpidrOwn .discarded tp`. -/
theorem arm64AtomBridge_abiLowerSoundPartialTpidr
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      ((stopAllowed (partialStop onExit) ∗ ctx) ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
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
        ((stopAllowed (partialStop onExit) ∗ ctx) ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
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
      (stopAllowed (partialStop onExit) ∗ ctx) ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hIndExtEmpty : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJtExtEmpty : ∀ d ∈ hints.jumpTablesExt, False := by intro _ h; cases h)
    (hProg : checkArm64AtomPartialProgress hints fn = true := by decide)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundPartialTpidr onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + hints.maxCalleeStack) .sysv fn := by
  have hCore := arm64AtomBridge_abiLowerSoundPartialOptCore (some .discarded) false onExit
    (stopAllowed (partialStop onExit)) (fun hM hB => Reaches.partial_loop_multi hM hB) atom pl ctx
    ccTable cc hints fn envCtx hints.maxCalleeStack (fun d => d.stackNeed) (fun d => d.stackNeed)
    (fun d => d.stackNeed) hcc (fun _ => hPres) (fun h => by cases h)
    hCode (fun _ => Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded)
    hChk hProg hNoStxr (fun h => by cases h) (Or.inl rfl)
    (fun _ _ h => h) (fun _ _ h => h) hNoTailAlloc
    (fun _ _ h => h) (fun _ _ h => h)
    (fun d hd => False.elim (hIndExtEmpty d hd)) hNoTailInd
    (Or.inr (Or.inr (fun _ _ _ h => h)))
    hCalls hDataRefs hSyms hIndCalls hCallsInd
    (fun d _ _ _ _ hd => False.elim (hIndExtEmpty d hd))
    (fun d hd => False.elim (hJtExtEmpty d hd))
    hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, _, hReach⟩ := hCore tp rb cap post tailPost hSpAl hCap
  refine ⟨ab, ?_⟩
  simp only [tpidrOpt, PresRel, Bool.false_eq_true, ↓reduceIte] at hReach
  exact hReach

/-- `tpidr`-free `SVC #0` placement-generic Cert 1 partial-correctness soundness theorem over
    `checkArm64Atom = true` and `checkAtomNoMrsTpidr = true` (e.g., direct `SYS_getrandom` retry
    loops without `tpidrOwn`). -/
theorem arm64AtomBridge_abiLowerSoundPartialNoTpidrSvcWith
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hChk : checkArm64Atom atom ccTable hints fn = true)
    (hNoMrsTp : checkAtomNoMrsTpidr atom hints = true)
    (hStackLe : ∀ d ∈ hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      ((stopAllowed (partialStop onExit) ∗ ctx) ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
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
        ((stopAllowed (partialStop onExit) ∗ ctx) ⊢ FnSpecAt onExit targetPc (V4CallSpec.toCallSpec sig spec)) := by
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
      (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks) := by
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (arm64TailTop_of_all_not_jump26 (by decide))))
    (indCalleeStack : Arm64IndCallDesc → Nat := fun d => d.stackNeed)
    (hIndStackLe : ∀ d ∈ hints.indCallees, indCalleeStack d ≤ maxCalleeStack := by intro _ h; cases h)
    (hCallsInd : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      (stopAllowed (partialStop onExit) ∗ ctx) ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec) := by intro _ _ _ _ _ h; cases h)
    (hGotPairs : ∀ (desc : Arm64GotPairDesc), desc ∈ hints.gotPairs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target) := by intro _ h; cases h)
    (hTlsDescRefs : ∀ (desc : Arm64TlsDescRefDesc), desc ∈ hints.tlsDescRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64 := by intro _ h; cases h)
    (hNoTailAlloc : ∀ d ∈ hints.tailAllocCallees, False := by intro _ h; cases h)
    (hIndExtEmpty : ∀ d ∈ hints.indCalleesExt, False := by intro _ h; cases h)
    (hNoTailInd : hints.tailAllocIndCallees = [] := by rfl)
    (hJtExtEmpty : ∀ d ∈ hints.jumpTablesExt, False := by intro _ h; cases h)
    (hProg : checkArm64AtomPartialProgress hints fn = true := by decide)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    Arm64AbiLowerSoundPartialNoTpidrSvcWith onExit (pl.atomAddr atom.id) ctx envCtx cc
      (hints.frameSize + maxCalleeStack) .sysv
      (FrameChunksAbLayout hints.frameSize hints.chunks) fn := by
  have hGen := arm64AtomBridge_abiLowerSoundPartialOptGenAt 0 none false (svcNoTpidr := true)
    onExit (stopAllowed (partialStop onExit)) (fun hM hB => Reaches.partial_loop_multi hM hB) (fun _ => ⌜False⌝) atom pl ctx ccTable cc hints fn (fun _ => envCtx)
    (fun ab tp' rets => |==> (allocaRes fn.allocas ab ∗ tp' rets))
    maxCalleeStack calleeStack (fun d => d.stackNeed) indCalleeStack (fun d => d.stackNeed) (fun d => d.stackNeed)
    hcc (fun _ => hPres) (fun h => by cases h)
    hCode (fun _ => Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded)
    hChk hProg hNoStxr (fun _ => Or.inl hNoMrsTp) (Or.inl rfl)
    (fun d hd _ => hStackLe d hd)
    (fun d hd _ => Nat.le_trans (hStackLe d hd) (Nat.le_add_left _ _))
    (fun d hd => False.elim (hNoTailAlloc d hd))
    (fun d hd _ => hIndStackLe d hd)
    (fun d hd _ => Nat.le_trans (hIndStackLe d hd) (Nat.le_add_left _ _))
    (fun d hd => False.elim (hIndExtEmpty d hd))
    (fun d hd => False.elim (hIndExtEmpty d hd))
    (fun d hd => by rw [hNoTailInd] at hd; cases hd)
    (fun ab tp' rets _ _ => bupd_mono (sepConj_elim_right _ _))
    (fun _ _ _ _ hNe => False.elim (hNe hNoTailInd))
    (fun _ desc calleeCc sig spec _ _ hd hCc hSig hCall =>
      let h := hCalls desc calleeCc sig spec hd hCc hSig hCall
      ⟨h.1, Entails.trans h.2 (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩))⟩)
    (Or.inl ⟨hTailTop, hNoTailAlloc,
      fun _ desc calleeCc sig spec _ _ hd hCc hSig hCall =>
        let h := hCalls desc calleeCc sig spec hd hCc hSig hCall
        ⟨h.1, Entails.trans h.2 (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩))⟩,
      fun _ _ _ _ => Entails.refl _⟩)
    (fun _ desc _ => hDataRefs desc)
    (fun _ desc _ => hSyms desc)
    (fun _ desc calleeCc targetPc spec _ hd hCc hCall =>
      let ⟨s, sig, h1, h2, hf⟩ := hIndCalls desc calleeCc targetPc spec hd hCc hCall
      ⟨s, sig, h1, h2, Entails.trans hf (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩))⟩)
    (fun _ desc calleeCc sig fnPtr spec _ hd hCc hSig hCall =>
      Entails.trans (hCallsInd desc calleeCc sig fnPtr spec hd hCc hSig hCall)
        (AtomSep.ABI.V2.UnwindFnSpecAt.of_fnSpecAt (env := ⟨onExit, _⟩)))
    (fun _ d _ _ _ _ _ hd => False.elim (hIndExtEmpty d hd))
    (fun _ desc _ _ _ _ _ hd => by rw [hNoTailInd] at hd; cases hd)
    (fun _ d _ hd => False.elim (hJtExtEmpty d hd))
    (fun _ desc _ => hGotRefs desc)
    (fun _ desc _ => hGotPairs desc)
    (fun _ desc _ => hTlsDescRefs desc)
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hLay, hReach⟩ := hGen tp rb cap post tailPost hSpAl hCap
  rw [show pl.atomAddr atom.id + BitVec.ofNat 64 0 = pl.atomAddr atom.id by bv_omega] at hReach
  refine ⟨ab, hLay.toLayout, ?_⟩
  have hReach' := Reaches.mono_post (fun pc' =>
    sepConj_mono_left _ (sepOr_elim (Entails.refl _)
      (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left False.elim)))) hReach
  simp only [tpidrOpt, PresRel, Bool.false_eq_true, ↓reduceIte] at hReach'
  exact Reaches.conseq (by sep_perm) (fun pc' => by sep_perm) hReach'

/-- Direct single-header partial-loop combinator over `Arm64AbiLowerSoundPartialNoTpidrWith`:
    proves `FnSpecAt` under `stopAllowed (partialStop onExit) ∗ ctx` by supplying an entry-to-header
    proof (ending at `wpBlockPartial`) and a header loop invariant `Inv` closed via
    `wpBlockPartial_loop`. -/
theorem arm64AtomBridge_partial_loop {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : V4CallSpec SepProp} {sig : CallSig}
    (hdr : BlockId)
    (Inv : List Val → (AllocaId → BitVec 64) → List Val → SepProp)
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundPartialNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hEntry : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (∀ vs, Inv args ab vs ⊢
        wpBlockPartial arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) hdr vs) →
      (stopAllowed (partialStop onExit) ∗ spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnPartial arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args)
    (hLoop : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      ∀ (jump : BlockId → List Val → SepProp),
        (∀ vs, Inv args ab vs ⊢ jump hdr vs) →
        (∀ b vs,
          wpBlockPartial arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
            (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
            (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
            (fun out _ => onExit out) b vs ⊢ jump b vs) →
        (∀ b vs,
          wpBlockStep arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
            (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
            (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
            (fun out _ => onExit out) jump b vs ⊢ jump b vs) →
        ∀ vs, Inv args ab vs ⊢
          wpBlockStep arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
            (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
            (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
            (fun out _ => onExit out) jump hdr vs) :
    (stopAllowed (partialStop onExit) ∗ ctx) ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) := by
  refine fnSpecAt_of_abiLowerSoundPartialNoTpidrWith hSig hLower fun args ab hAb => ?_
  refine hEntry args ab hAb fun vs => ?_
  exact wpBlockPartial_loop arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
    (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
    (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
    (fun out _ => onExit out) hdr (Inv args ab) (hLoop args ab hAb) vs

/-- Monitor-aware single-header partial-loop combinator over
    `Arm64AbiLowerSoundPartialMonNoTpidrWith`, proving `FnSpecAt` under
    `stopAllowedMon (partialStopMon onExit) ∗ ctx`. -/
theorem arm64AtomBridge_partial_loop_mon {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : V4CallSpec SepProp} {sig : CallSig}
    (hdr : BlockId)
    (Inv : List Val → (AllocaId → BitVec 64) → List Val → SepProp)
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundPartialMonNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hEntry : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (∀ vs, Inv args ab vs ⊢
        wpBlockPartial arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) hdr vs) →
      (stopAllowedMon (partialStopMon onExit) ∗ spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnPartial arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args)
    (hLoop : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      ∀ (jump : BlockId → List Val → SepProp),
        (∀ vs, Inv args ab vs ⊢ jump hdr vs) →
        (∀ b vs,
          wpBlockPartial arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
            (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
            (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
            (fun out _ => onExit out) b vs ⊢ jump b vs) →
        (∀ b vs,
          wpBlockStep arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
            (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
            (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
            (fun out _ => onExit out) jump b vs ⊢ jump b vs) →
        ∀ vs, Inv args ab vs ⊢
          wpBlockStep arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
            (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
            (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
            (fun out _ => onExit out) jump hdr vs) :
    (stopAllowedMon (partialStopMon onExit) ∗ ctx) ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) := by
  refine fnSpecAt_of_abiLowerSoundPartialMonNoTpidrWith hSig hLower fun args ab hAb => ?_
  refine hEntry args ab hAb fun vs => ?_
  exact wpBlockPartial_loop arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
    (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
    (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
    (fun out _ => onExit out) hdr (Inv args ab) (hLoop args ab hAb) vs

/-- Core placement-generic Cert 1 partial-correctness lowering bridge with dual-exit non-local
    unwind support (`UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩`).
    Consumes the existing `checkArm64AtomAtOff = true` and `checkArm64AtomPartialProgress = true`
    certificates unchanged; `stopAllowed (partialStop onExit)` is used strictly for non-terminating
    loops while unwind preserves caller stack frames via `UnwindFnSpecAt`. -/
theorem arm64AtomBridge_abiLowerSoundPartialUnwindOptCore
    (entryOff : Nat) (tpidrMode : Option Dfrac)
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (onUnwind : BitVec 64 → SepProp)
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (fn : V4Fn) (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (indCalleeStack : Arm64IndCallDesc → Nat)
    (indCalleeExtStack : Arm64IndCalleeDesc → Nat)
    (hcc : ccTable.lookup fn.cc = some cc)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hChk : checkArm64AtomAtOff entryOff atom ccTable hints fn = true)
    (hProg : checkArm64AtomPartialProgress hints fn = true)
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
    (hIndExtStackLe : ∀ d ∈ hints.indCalleesExt, indCalleeExtStack d ≤ maxCalleeStack)
    (hNoTailInd : hints.tailAllocIndCallees = [])
    (hTailTopLe :
      frameChunksNoLocalAllocas hints.chunks = true ∨
      atom.relocs.all (fun r => r.kind != .jump26) = true ∨
      (∀ d ∈ hints.callees, arm64CalleeHasJump26 atom d = true →
        d.stackNeed ≤ frameChunksTopNonAllocaBytes hints.chunks →
        calleeStack d ≤ frameChunksTopNonAllocaBytes hints.chunks))
    (hCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, Op.call desc.sym desc.ccId argVars ∈ b.ops) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      ((stopAllowed (partialStop onExit) ∗ ctx) ⊢
        AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
          (pl.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig spec)))
    (hTailCalls : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      (∃ b ∈ fn.blocks, ∃ argVars, b.term = .tailCall desc.sym desc.ccId argVars) →
      desc ∈ hints.callees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      (envCtx ab).calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      ((stopAllowed (partialStop onExit) ∗ ctx) ⊢
        AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
          (pl.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64DataRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.dataRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend)
    (hSyms : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64AtomSymDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.syms →
      (envCtx ab).symAddr desc.sym = pl.resolveTarget desc.target desc.addend)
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
          AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
            targetPc (V4CallSpec.toCallSpec sig spec)))
    (hCallsInd : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCallDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCallees →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeStack desc) desc.flavor = some sig →
      (envCtx ab).callsInd fnPtr desc.ccId spec →
      (stopAllowed (partialStop onExit) ∗ ctx) ⊢
        AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
          fnPtr (V4CallSpec.toCallSpec sig spec))
    (hCallsIndExt : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64IndCalleeDesc)
        (calleeCc : CallConv Arm64Loc) (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.indCalleesExt →
      ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (indCalleeExtStack desc) desc.flavor = some sig →
      (envCtx ab).callsInd fnPtr desc.ccId spec →
      (stopAllowed (partialStop onExit) ∗ ctx) ⊢
        AtomSep.ABI.V2.UnwindFnSpecAt ⟨onExit, v4CallUnwind fn.allocas ab onUnwind⟩
          fnPtr (V4CallSpec.toCallSpec sig spec))
    (hJumpTablesExt : ∀ (ab : AllocaId → BitVec 64) (d : Arm64JumpTableDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      d ∈ hints.jumpTablesExt →
      ctx ⊢ ptsTo ((envCtx ab).symAddr d.tblSym + BitVec.ofInt 64 d.tblAddend) .discarded
        (d.entries.flatMap AsmCore.leBytes16))
    (hGotRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotRefs →
      (envCtx ab).symAddr desc.pageSym = Arm64.Obj.pageOf (pl.gotSlot desc.target) ∧
      (envCtx ab).symAddr desc.targetSym = pl.targetBase desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target))
    (hGotPairs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64GotPairDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.gotPairs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target))
    (hTlsDescRefs : ∀ (ab : AllocaId → BitVec 64) (desc : Arm64TlsDescRefDesc),
      FrameChunksAbLayout hints.frameSize hints.chunks ab →
      desc ∈ hints.tlsDescRefs →
      (envCtx ab).symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend &&& 0xffffffff#64)
    {StxrCompat : Prop}
    (hNoStxr : StxrCompat := by exact trivial) :
    ∀ (tp : BitVec 64) (rb : MachineRegs)
      (cap : Nat) (post tailPost : List Val → SepProp),
      rb.sp.toNat % 16 = 0 → hints.frameSize + maxCalleeStack ≤ cap →
      ∃ ab : AllocaId → BitVec 64,
        FrameChunksAbLayoutMin (hints.frameSize + maxCalleeStack) hints.frameSize hints.chunks ab ∧
        Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 entryOff)
          (stopAllowed (partialStop onExit) ∗
            ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
              (allocaRes fn.allocas ab -∗
                wpFnPartial arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fn ab
                  (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                  (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                  (fun out _ => onExit out) (readCallConvArgs cc rb))) ∗
             (match tpidrMode with | none => emp | some q => tpidrOwn q tp)))
          (fun pc' =>
            ((⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗
              regsOwn rb' ∗ StackBelow rb.sp cap ∗
              (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∨ₛ
             (StackBelow rb.sp cap ∗ onUnwind pc')) ∗
           (match tpidrMode with | none => emp | some q => tpidrOwn q tp)) := by
  have hGen := arm64AtomBridge_abiLowerSoundPartialOptGenAt entryOff tpidrMode false (svcNoTpidr := false)
    onExit (stopAllowed (partialStop onExit)) (fun hM hB => Reaches.partial_loop_multi hM hB) onUnwind atom pl ctx ccTable cc hints fn envCtx
    (fun ab tp' rets => |==> (allocaRes fn.allocas ab ∗ tp' rets))
    maxCalleeStack calleeStack (fun d => d.stackNeed) indCalleeStack indCalleeExtStack (fun d => d.stackNeed)
    hcc (fun _ => hPres) (fun h => by cases h) hCode (fun _ => hVen) hChk hProg hNoStxr hNoTp (Or.inr hNoSvc)
    hStackLe hTailStackLe (fun d hd => False.elim (hNoTailAlloc d hd))
    hIndStackLe hTailIndStackLe hIndExtStackLe
    (fun d hd => Nat.le_trans (hIndExtStackLe d hd) (Nat.le_add_left _ _))
    (fun d hd => by rw [hNoTailInd] at hd; cases hd)
    (fun ab tp' rets _ _ => bupd_mono (sepConj_elim_right _ _))
    (fun _ _ _ _ hNe => False.elim (hNe hNoTailInd))
    hCalls
    (Or.inl ⟨hTailTopLe, hNoTailAlloc, hTailCalls, fun _ _ _ _ => Entails.refl _⟩)
    hDataRefs hSyms hIndCalls hCallsInd hCallsIndExt
    (fun _ desc _ _ _ _ _ hd => by rw [hNoTailInd] at hd; cases hd)
    hJumpTablesExt hGotRefs hGotPairs hTlsDescRefs
  intro tp rb cap post tailPost hSpAl hCap
  obtain ⟨ab, hLay, hReach⟩ := hGen tp rb cap post tailPost hSpAl hCap
  refine ⟨ab, hLay, ?_⟩
  cases tpidrMode <;> simpa [tpidrOpt, PresRel] using hReach

end -- public section

end ProofLib.Arm64.V4
