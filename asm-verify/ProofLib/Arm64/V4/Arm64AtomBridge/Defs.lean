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

import ProofLib.Arm64.BV.Decode
import ProofLib.Core.V4.L1.Prologue
import ProofLib.Core.V4.WP.Algebra
import ProofLib.Arm64.Effects.Hoare
import ProofLib.Core.IPM.Dsl
import ProofLib.Arm64.Logic.World
import ProofLib.Arm64.Sep.Tactics

/-!
# `Arm64AtomBridge.Defs`

ABI-level cyclic soundness predicates (`Arm64AbiLowerSoundTerm*`, `Arm64CcLowerSoundTerm*`, `Arm64GoAbiLowerSoundTerm*`), live-veneer predicates, and `AbiCallOk`/`FnSpecAt` lifts.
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

theorem wand_uninitBupd_intro (A B : SepProp) :
    (A -∗ B) ⊢ (A -∗ uninitBupd arm64V4Arch.logic B) :=
  sepImp_intro (Entails.trans (sepImp_mp _ _) (uninitBupd_intro arm64V4Arch.logic B))

/-- Cyclic total-correctness soundness certificate parameterized by a pure layout invariant
    `abPred ab` on the stack alloca base map `ab` (e.g., 16-byte stack alignment and relative
    offsets between frame chunks). -/
@[expose] def Arm64AbiLowerSoundTermTpidrWith (onExit : AsmCore.Process.ProcessOutcome → Prop)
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
        (fun pc' => (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∗
          tpidrOwn .discarded tp)

/-- Cyclic total-correctness soundness certificate connecting a lowered V4 function `fn`
    (`wpFnTerm` in `.erased` mode, with automatic stack-alloca carving/reclamation and
    `CalleeSavedPreservedFor flavor`) to AArch64 machine `Reaches` at `entry`. -/
@[expose] def Arm64AbiLowerSoundTermTpidr (onExit : AsmCore.Process.ProcessOutcome → Prop)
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
              (wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
                (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                (fun out _ => onExit out) (readCallConvArgs cc rb)))) ∗
          tpidrOwn .discarded tp)
        (fun pc' => (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∗
          tpidrOwn .discarded tp)

/-- Forget the pure alloca-layout predicate from `Arm64AbiLowerSoundTermTpidrWith`. -/
theorem Arm64AbiLowerSoundTermTpidrWith.forget
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (h : Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn) :
    Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn := by
  intro tp rb cap post tailPost hsp hcap
  obtain ⟨ab, _, hReach⟩ := h tp rb cap post tailPost hsp hcap
  exact ⟨ab, hReach⟩

/-- Compose an `.erased` cyclic `FnRefinesTerm` L2 pass with `Arm64AbiLowerSoundTermTpidrWith`. -/
theorem Arm64AbiLowerSoundTermTpidrWith.of_refines
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx ctxRef : SepProp}
    [SepPersistent ctx] {hPers : arm64V4Arch.logic.Persistent ctxRef}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fnHi fnLo : V4Fn}
    (hAlloc : fnHi.allocas = fnLo.allocas) (hCtx : ctx ⊢ ctxRef)
    (hRef : FnRefinesTerm arm64V4Arch .erased ctxRef hPers fnHi fnLo)
    (hLower : Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fnLo) :
    Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fnHi := by
  intro tp rb cap post tailPost hsp hcap
  obtain ⟨ab, hAb, hReach⟩ := hLower tp rb cap post tailPost hsp hcap
  refine ⟨ab, hAb, Reaches.mono_pre ?_ hReach⟩
  have hStep : (□ ctxRef ∗ wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fnHi ab
      (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
      (fun rets => |==> (allocaRes fnLo.allocas ab ∗ tailPost rets))
      (fun out _ => onExit out) (readCallConvArgs cc rb)) ⊢
      wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fnLo ab
        (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
        (fun rets => |==> (allocaRes fnLo.allocas ab ∗ tailPost rets))
        (fun out _ => onExit out) (readCallConvArgs cc rb) :=
    hRef envCtx { tlsBase := tp } ab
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
  refine sepConj_mono_left _ ?_
  refine Entails.trans (sepConj_mono_left _ hDup)
    (Entails.trans (by sep_perm)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hWand))))

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermTpidrWith` into `AbiCallOk` (eliminating `tpidrOwn`). -/
theorem abiCallOk_of_abiLowerSoundTermTpidrWith {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : V4CallSpec SepProp}
    [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hLower : Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec]
  let args := readCallConvArgs cc rb
  refine reaches_elim_tpidr_discarded fun tp => ?_
  obtain ⟨ab, hAb, hReach⟩ := hLower tp rb cap (spec.post args) (spec.post args) hsp hcap
  refine Reaches.conseq
    (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepImp_intro (Entails.trans (hWp tp args ab hAb) (uninitBupd_intro arm64V4Arch.logic _)))))))
    (fun pc' => sepConj_mono_left _ (sepConj_mono_right _ (sepExists_elim fun rb' => ?_))) hReach
  refine Entails.trans ?_ (sepExists_intro _ rb')
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepOr_elim (Entails.refl _) (Entails.refl _))))

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermTpidrWith` into `AbiCallOk` when the caller
    contract already threads persistent `tpidrOwn .discarded tp` directly (no `SepNoTpidr`
    instances required). -/
theorem abiCallOk_of_abiLowerSoundTermTpidrWith_withTpidr
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (tp : BitVec 64) (spec : V4CallSpec SepProp)
    (hLower : Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (spec.pre args ∗ tpidrOwn .discarded tp ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx
      { stackNeed := stackNeed
        pre := fun rb => tpidrOwn .discarded tp ∗ spec.pre (readCallConvArgs cc rb)
        post := fun rb rb' => tpidrOwn .discarded tp ∗
          spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') } flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only
  let args := readCallConvArgs cc rb
  obtain ⟨ab, hAb, hReach⟩ := hLower tp rb cap (spec.post args) (spec.post args) hsp hcap
  refine Reaches.conseq ?_ (fun pc' => ?_) hReach
  · have hDup : tpidrOwn .discarded tp ⊢ tpidrOwn .discarded tp ∗ tpidrOwn .discarded tp :=
      Entails.of_eq (pers_dup _)
    have hImp : (spec.pre args ∗ tpidrOwn .discarded tp) ⊢
        (allocaRes fn.allocas ab -∗
          uninitBupd arm64V4Arch.logic
            (wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
              (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
              (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
              (fun out _ => onExit out) args)) :=
      sepImp_intro (Entails.trans (by sep_perm)
        (Entails.trans (hWp args ab hAb) (uninitBupd_intro arm64V4Arch.logic _)))
    refine Entails.trans
      (Q := (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre args) ∗ tpidrOwn .discarded tp)
      (by sep_perm) ?_
    refine Entails.trans (sepConj_mono_right _ hDup) ?_
    refine Entails.trans
      (Q := (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (spec.pre args ∗ tpidrOwn .discarded tp)) ∗ tpidrOwn .discarded tp)
      (by sep_perm) ?_
    exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hImp)))
  · refine Entails.trans
      (Q := ⌜pc' = rb.x30⌝ ∗ ((∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗
        (spec.post args (readCallConvRets cc rb') ∨ₛ spec.post args (readCallConvRets cc rb'))) ∗
        tpidrOwn .discarded tp))
      (by sep_perm) (sepConj_mono_right _ ?_)
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro rb'
    refine Entails.trans ?_ (sepExists_intro _ rb')
    refine Entails.trans
      (Q := ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
        (tpidrOwn .discarded tp ∗
          (spec.post args (readCallConvRets cc rb') ∨ₛ spec.post args (readCallConvRets cc rb'))))
      (by sep_perm) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepOr_elim (Entails.refl _) (Entails.refl _)))))

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermTpidr` into `AbiCallOk` when the caller
    contract already threads persistent `tpidrOwn .discarded tp` directly. -/
theorem abiCallOk_of_abiLowerSoundTermTpidr_withTpidr
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor} {fn : V4Fn}
    (tp : BitVec 64) (spec : V4CallSpec SepProp)
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      (spec.pre args ∗ tpidrOwn .discarded tp ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx
      { stackNeed := stackNeed
        pre := fun rb => tpidrOwn .discarded tp ∗ spec.pre (readCallConvArgs cc rb)
        post := fun rb rb' => tpidrOwn .discarded tp ∗
          spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') } flavor :=
  abiCallOk_of_abiLowerSoundTermTpidrWith_withTpidr (abPred := fun _ => True) tp spec
    (fun tp0 rb cap post tailPost hsp hcap =>
      let ⟨ab, hR⟩ := hLower tp0 rb cap post tailPost hsp hcap
      ⟨ab, trivial, hR⟩)
    (fun args ab _ => hWp args ab)

/-- Compose an `.erased` cyclic `FnRefinesTerm` L2 pass with `Arm64AbiLowerSoundTermTpidr`. -/
theorem Arm64AbiLowerSoundTermTpidr.of_refines
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx ctxRef : SepProp}
    [SepPersistent ctx] {hPers : arm64V4Arch.logic.Persistent ctxRef}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fnHi fnLo : V4Fn} (hAlloc : fnHi.allocas = fnLo.allocas) (hCtx : ctx ⊢ ctxRef)
    (hRef : FnRefinesTerm arm64V4Arch .erased ctxRef hPers fnHi fnLo)
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fnLo) :
    Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fnHi := by
  intro tp rb cap post tailPost hsp hcap
  obtain ⟨ab, hReach⟩ := hLower tp rb cap post tailPost hsp hcap
  refine ⟨ab, Reaches.mono_pre ?_ hReach⟩
  have hStep : (□ ctxRef ∗ wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fnHi ab
      (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
      (fun rets => |==> (allocaRes fnLo.allocas ab ∗ tailPost rets))
      (fun out _ => onExit out) (readCallConvArgs cc rb)) ⊢
      wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fnLo ab
        (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
        (fun rets => |==> (allocaRes fnLo.allocas ab ∗ tailPost rets))
        (fun out _ => onExit out) (readCallConvArgs cc rb) :=
    hRef envCtx { tlsBase := tp } ab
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
  refine sepConj_mono_left _ ?_
  refine Entails.trans (sepConj_mono_left _ hDup)
    (Entails.trans (by sep_perm)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hWand))))

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermTpidr` into `AbiCallOk` (eliminating `tpidrOwn`). -/
theorem abiCallOk_of_abiLowerSoundTermTpidr {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor} {fn : V4Fn}
    {spec : V4CallSpec SepProp}
    [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec]
  let args := readCallConvArgs cc rb
  refine reaches_elim_tpidr_discarded fun tp => ?_
  obtain ⟨ab, hReach⟩ := hLower tp rb cap (spec.post args) (spec.post args) hsp hcap
  refine Reaches.conseq
    (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepImp_intro (Entails.trans (hWp tp args ab) (uninitBupd_intro arm64V4Arch.logic _)))))))
    (fun pc' => sepConj_mono_left _ (sepConj_mono_right _ (sepExists_elim fun rb' => ?_))) hReach
  refine Entails.trans ?_ (sepExists_intro _ rb')
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepOr_elim (Entails.refl _) (Entails.refl _))))

theorem callConvToCallSig?_unpack_local {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {flavor : AbiFlavor} {sig : CallSig}
    (h : callConvToCallSig? cc stackNeed flavor = some sig) :
    cc.argLocs.mapM arm64LocToRegLoc? = some sig.argLocs ∧
    cc.retLocs.mapM arm64LocToRegLoc? = some sig.retLocs ∧
    sig.stackNeed = stackNeed ∧ sig.flavor = flavor := by
  unfold callConvToCallSig? at h
  cases hA : cc.argLocs.mapM arm64LocToRegLoc? <;>
    cases hR : cc.retLocs.mapM arm64LocToRegLoc? <;>
    simp [hA, hR, callConvToCallSigAux] at h
  subst h; exact ⟨rfl, rfl, rfl, rfl⟩

theorem callConvToCallSig?_withStack {cc : CallConv Arm64Loc} {n1 n2 : Nat}
    {flavor : AbiFlavor} {sig : CallSig}
    (h : callConvToCallSig? cc n1 flavor = some sig) :
    callConvToCallSig? cc n2 flavor = some { sig with stackNeed := n2 } := by
  unfold callConvToCallSig? at h ⊢
  cases hA : cc.argLocs.mapM arm64LocToRegLoc? <;>
    cases hR : cc.retLocs.mapM arm64LocToRegLoc? <;>
    simp [hA, hR, callConvToCallSigAux] at h ⊢
  subst h; exact ⟨rfl, rfl, rfl⟩

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermTpidr` directly into persistent ABI V2 `FnSpecAt`. -/
theorem fnSpecAt_of_abiLowerSoundTermTpidr {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor} {fn : V4Fn}
    {spec : V4CallSpec SepProp} {sig : CallSig}
    [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) := by
  have hFlav : sig.flavor = flavor := (callConvToCallSig?_unpack_local hSig).2.2.2
  apply fnSpecAt_of_abiCallOk
  rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
  dsimp only [V4CallSpec.toCallSpec]; rw [hFlav]
  exact abiCallOk_of_abiLowerSoundTermTpidr hLower hWp

/-- One-step cyclic shallow lift from `Shallow.RegionLiftTerm` + `Arm64AbiLowerSoundTermTpidr`
    to persistent `tpidr`-free `FnSpecAt`. -/
theorem fnSpecAt_of_regionLiftTerm_abi {U : Type}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    [SepPersistent ctx] {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc}
    {stackNeed : Nat} {flavor : AbiFlavor} {fn : V4Fn} {stSpec : Shallow.ShallowState U SepProp}
    {rv : Shallow.RegionView} {pre : (AllocaId → BitVec 64) → List Val → Shallow.WorldState U → Prop}
    {exitPost : Shallow.RegionPost U} {callSpec : V4CallSpec SepProp} {sig : CallSig}
    [∀ args, SepNoTpidr (callSpec.pre args)] [∀ args rets, SepNoTpidr (callSpec.post args rets)]
    (hEntry : rv.entry = fn.entry) (hExits : rv.exits = [])
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hPre : ∀ args ab, (callSpec.pre args ∗ allocaRes fn.allocas ab) ⊢
      ∃ₛ w : Shallow.WorldState U, ⌜pre ab args w⌝ ∗ Shallow.interpWorld stSpec w)
    (hLift : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      Shallow.RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
        (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
        (fun out _ => onExit out) stSpec rv (pre ab) exitPost) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig callSpec) := by
  refine fnSpecAt_of_abiLowerSoundTermTpidr hSig hLower (fun tp args ab =>
    Entails.trans (hPre args ab) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW => ?_))
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Shallow.wpFnTerm_of_regionLiftTerm hEntry hExits (hLift tp args ab) hPreW)

/-- Cyclic total-correctness soundness certificate where `envCtx` may depend on the carved
    alloca base mapping `ab` and tail-call postconditions omit `allocaRes fn.allocas ab`
    (because tail calls reclaim the caller's stack frame, including local allocas, before jumping
    via `spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ realSpec.pre args)`). -/
@[expose] def Arm64AbiLowerSoundTermTpidrWithTailAlloca
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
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
        ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (allocaRes fn.allocas ab -∗
            uninitBupd arm64V4Arch.logic
              (wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fn ab
                (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                (fun rets => |==> tailPost rets)
                (fun out _ => onExit out) (readCallConvArgs cc rb)))) ∗
          tpidrOwn .discarded tp)
        (fun pc' => (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∗
          tpidrOwn .discarded tp)

/-- Compose an `.erased` cyclic `FnRefinesTerm` L2 pass with
    `Arm64AbiLowerSoundTermTpidrWithTailAlloca`. -/
theorem Arm64AbiLowerSoundTermTpidrWithTailAlloca.of_refines
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx ctxRef : SepProp}
    [SepPersistent ctx] {hPers : arm64V4Arch.logic.Persistent ctxRef}
    {envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx} {cc : CallConv Arm64Loc}
    {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fnHi fnLo : V4Fn}
    (hAlloc : fnHi.allocas = fnLo.allocas) (hCtx : ctx ⊢ ctxRef)
    (hRef : FnRefinesTerm arm64V4Arch .erased ctxRef hPers fnHi fnLo)
    (hLower : Arm64AbiLowerSoundTermTpidrWithTailAlloca onExit entry ctx envCtx cc stackNeed
      flavor abPred fnLo) :
    Arm64AbiLowerSoundTermTpidrWithTailAlloca onExit entry ctx envCtx cc stackNeed flavor
      abPred fnHi := by
  intro tp rb cap post tailPost hsp hcap
  obtain ⟨ab, hAb, hReach⟩ := hLower tp rb cap post tailPost hsp hcap
  refine ⟨ab, hAb, Reaches.mono_pre ?_ hReach⟩
  have hStep : (□ ctxRef ∗ wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fnHi ab
      (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
      (fun rets => |==> tailPost rets)
      (fun out _ => onExit out) (readCallConvArgs cc rb)) ⊢
      wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fnLo ab
        (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
        (fun rets => |==> tailPost rets)
        (fun out _ => onExit out) (readCallConvArgs cc rb) :=
    hRef (envCtx ab) { tlsBase := tp } ab
      (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
      (fun rets => |==> tailPost rets)
      (fun out _ => onExit out) (readCallConvArgs cc rb)
  have hDup : ctx ⊢ ctx ∗ □ ctxRef :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono_right ctx (Entails.trans (SepPersistent.persistent (P := ctx)) (pers_mono hCtx)))
  have hWand :
      (□ ctxRef ∗ (allocaRes fnHi.allocas ab -∗
        uninitBupd arm64V4Arch.logic
          (wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fnHi ab
            (fun rets => |==> (allocaRes fnHi.allocas ab ∗ post rets))
            (fun rets => |==> tailPost rets)
            (fun out _ => onExit out) (readCallConvArgs cc rb)))) ⊢
      (allocaRes fnLo.allocas ab -∗
        uninitBupd arm64V4Arch.logic
          (wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fnLo ab
            (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
            (fun rets => |==> tailPost rets)
            (fun out _ => onExit out) (readCallConvArgs cc rb))) := by
    rw [hAlloc]
    refine sepImp_intro ?_
    refine Entails.trans (by sep_perm) ?_
    refine Entails.trans (sepConj_mono_right _ (sepImp_elim (Entails.refl _))) ?_
    exact Entails.trans (uninitBupd_frame_l arm64V4Arch.logic (□ ctxRef) _)
      (uninitBupd_mono arm64V4Arch.logic hStep)
  refine sepConj_mono_left _ ?_
  refine Entails.trans (sepConj_mono_left _ hDup)
    (Entails.trans (by sep_perm)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hWand))))

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermTpidrWithTailAlloca` into `AbiCallOk`
    (eliminating `tpidrOwn`). -/
theorem abiCallOk_of_abiLowerSoundTermTpidrWithTailAlloca
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : V4CallSpec SepProp}
    [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hLower : Arm64AbiLowerSoundTermTpidrWithTailAlloca onExit entry ctx envCtx cc stackNeed
      flavor abPred fn)
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> spec.post args rets)
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec]
  let args := readCallConvArgs cc rb
  refine reaches_elim_tpidr_discarded fun tp => ?_
  obtain ⟨ab, hAb, hReach⟩ := hLower tp rb cap (spec.post args) (spec.post args) hsp hcap
  refine Reaches.conseq
    (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepImp_intro (Entails.trans (hWp tp args ab hAb) (uninitBupd_intro arm64V4Arch.logic _)))))))
    (fun pc' => sepConj_mono_left _ (sepConj_mono_right _ (sepExists_elim fun rb' => ?_))) hReach
  refine Entails.trans ?_ (sepExists_intro _ rb')
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepOr_elim (Entails.refl _) (Entails.refl _))))

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermTpidrWithTailAlloca` directly into persistent
    ABI V2 `FnSpecAt`. -/
theorem fnSpecAt_of_abiLowerSoundTermTpidrWithTailAlloca
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : V4CallSpec SepProp} {sig : CallSig}
    [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermTpidrWithTailAlloca onExit entry ctx envCtx cc stackNeed
      flavor abPred fn)
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> spec.post args rets)
          (fun out _ => onExit out) args) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) := by
  have hFlav : sig.flavor = flavor := (callConvToCallSig?_unpack_local hSig).2.2.2
  apply fnSpecAt_of_abiCallOk
  rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
  dsimp only [V4CallSpec.toCallSpec]; rw [hFlav]
  exact abiCallOk_of_abiLowerSoundTermTpidrWithTailAlloca hLower hWp

/-- Entry-`sp`-aware variant of `Arm64AbiLowerSoundTermTpidrWithTailAlloca` whose layout invariant
    `abPred rb.sp ab` directly exposes the caller's entry stack pointer `rb.sp` alongside `ab`
    (supporting functions that read incoming caller stack arguments at `[rb.sp + off .. rb.sp + off + N)`
    as well as functions making outgoing stack-argument calls). -/
@[expose] def Arm64AbiLowerSoundTermTpidrWithTailAllocaAtSp
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (entry : BitVec 64) (ctx : SepProp)
    (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx) (cc : CallConv Arm64Loc)
    (stackNeed : Nat) (flavor : AbiFlavor)
    (abPred : BitVec 64 → (AllocaId → BitVec 64) → Prop) (fn : V4Fn) : Prop :=
  ∀ (tp : BitVec 64) (rb : MachineRegs)
    (cap : Nat) (post tailPost : List Val → SepProp),
    rb.sp.toNat % 16 = 0 → stackNeed ≤ cap →
    ∃ ab : AllocaId → BitVec 64,
      abPred rb.sp ab ∧
      Reaches onExit entry
        ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (allocaRes fn.allocas ab -∗
            uninitBupd arm64V4Arch.logic
              (wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fn ab
                (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                (fun rets => |==> tailPost rets)
                (fun out _ => onExit out) (readCallConvArgs cc rb)))) ∗
          tpidrOwn .discarded tp)
        (fun pc' => (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∗
          tpidrOwn .discarded tp)

/-- Forget `rb.sp` from `Arm64AbiLowerSoundTermTpidrWithTailAllocaAtSp` via a layout projection. -/
theorem Arm64AbiLowerSoundTermTpidrWithTailAllocaAtSp.toWithTailAlloca
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx} {cc : CallConv Arm64Loc}
    {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : BitVec 64 → (AllocaId → BitVec 64) → Prop}
    {abPred' : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (hWeaken : ∀ sp0 ab, abPred sp0 ab → abPred' ab)
    (h : Arm64AbiLowerSoundTermTpidrWithTailAllocaAtSp onExit entry ctx envCtx cc stackNeed
      flavor abPred fn) :
    Arm64AbiLowerSoundTermTpidrWithTailAlloca onExit entry ctx envCtx cc stackNeed
      flavor abPred' fn := by
  intro tp rb cap post tailPost hsp hcap
  obtain ⟨ab, hAb, hReach⟩ := h tp rb cap post tailPost hsp hcap
  exact ⟨ab, hWeaken rb.sp ab hAb, hReach⟩

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermTpidrWithTailAllocaAtSp` into `AbiCallOk` for an
    entry-`sp`-parameterized `V4CallSpec` (`spec rb.sp`). -/
theorem abiCallOk_of_abiLowerSoundTermTpidrWithTailAllocaAtSp
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : BitVec 64 → (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : BitVec 64 → V4CallSpec SepProp}
    [∀ sp0 args, SepNoTpidr ((spec sp0).pre args)]
    [∀ sp0 args rets, SepNoTpidr ((spec sp0).post args rets)]
    (hLower : Arm64AbiLowerSoundTermTpidrWithTailAllocaAtSp onExit entry ctx envCtx cc stackNeed
      flavor abPred fn)
    (hWp : ∀ (tp sp0 : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      abPred sp0 ab →
      ((spec sp0).pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ (spec sp0).post args rets))
          (fun rets => |==> (spec sp0).post args rets)
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpecWithSp cc stackNeed spec) flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpecWithSp]
  let args := readCallConvArgs cc rb
  refine reaches_elim_tpidr_discarded fun tp => ?_
  obtain ⟨ab, hAb, hReach⟩ :=
    hLower tp rb cap ((spec rb.sp).post args) ((spec rb.sp).post args) hsp hcap
  refine Reaches.conseq
    (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepImp_intro (Entails.trans (hWp tp rb.sp args ab hAb) (uninitBupd_intro arm64V4Arch.logic _)))))))
    (fun pc' => sepConj_mono_left _ (sepConj_mono_right _ (sepExists_elim fun rb' => ?_))) hReach
  refine Entails.trans ?_ (sepExists_intro _ rb')
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepOr_elim (Entails.refl _) (Entails.refl _))))

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermTpidrWithTailAllocaAtSp` directly into persistent
    ABI V2 `FnSpecAt` with signature `sig.withSp`. -/
theorem fnSpecAt_of_abiLowerSoundTermTpidrWithTailAllocaAtSp
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : BitVec 64 → (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : BitVec 64 → V4CallSpec SepProp} {sig : CallSig}
    [∀ sp0 args, SepNoTpidr ((spec sp0).pre args)]
    [∀ sp0 args rets, SepNoTpidr ((spec sp0).post args rets)]
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermTpidrWithTailAllocaAtSp onExit entry ctx envCtx cc stackNeed
      flavor abPred fn)
    (hWp : ∀ (tp sp0 : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      abPred sp0 ab →
      ((spec sp0).pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ (spec sp0).post args rets))
          (fun rets => |==> (spec sp0).post args rets)
          (fun out _ => onExit out) args) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpecWithSp sig spec) :=
  fnSpecAt_of_toAbiSpecWithSp hSig (abiCallOk_of_abiLowerSoundTermTpidrWithTailAllocaAtSp hLower hWp)

/-- Direct `Arm64AbiLowerSoundTermTpidrWith → AbiCallOk` bridge when the persistent context `ctx`
    already supplies `tpidrOwn .discarded tp`, requiring zero `SepNoTpidr` instances. -/
theorem abiCallOk_of_abiLowerSoundTermTpidrWith_ctx
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    [SepPersistent ctx] {tp : BitVec 64} (hTp : ctx ⊢ tpidrOwn .discarded tp)
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn} {spec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec] at hcap ⊢
  obtain ⟨ab, hAb, hReach⟩ := hLower tp rb cap (spec.post (readCallConvArgs cc rb))
    (spec.post (readCallConvArgs cc rb)) hsp hcap
  have hCurried : spec.pre (readCallConvArgs cc rb) ⊢
      (allocaRes fn.allocas ab -∗
        uninitBupd arm64V4Arch.logic
          (wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
            (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post (readCallConvArgs cc rb) rets))
            (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post (readCallConvArgs cc rb) rets))
            (fun out _ => onExit out) (readCallConvArgs cc rb))) :=
    sepImp_intro (Entails.trans (hWp (readCallConvArgs cc rb) ab hAb) (uninitBupd_intro arm64V4Arch.logic _))
  have hCtxTp : ctx ⊢ (ctx ∗ tpidrOwn .discarded tp) :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hTp)
  refine Reaches.conseq ?_ (fun pc' => ?_) hReach
  · refine Entails.trans (sepConj_mono_left _ hCtxTp) ?_
    refine Entails.trans (Q := ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        spec.pre (readCallConvArgs cc rb)) ∗ tpidrOwn .discarded tp)) (by sep_perm) ?_
    exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ hCurried)))
  · refine Entails.trans (sepConj_elim_left _ _) ?_
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    exact sepOr_elim (Entails.refl _) (Entails.refl _)

/-- Wrap a callee `V4CallSpec` for a tail call from a function with local stack allocas:
    the caller surrenders `|==> allocaRes allocas ab` before jumping to the callee so the
    bridge can reclaim `StackBelow entrySp cap` prior to entering the callee. -/
@[expose] def V4CallSpec.withTailAlloca (allocas : List AllocaSlot) (ab : AllocaId → BitVec 64)
    (callee : V4CallSpec SepProp) : V4CallSpec SepProp where
  cc := callee.cc
  pre args := (|==> allocaRes allocas ab) ∗ callee.pre args
  post args rets := callee.post args rets

/-- Alloca-indexed cyclic total-correctness soundness certificate allowing `envCtx ab`
    (e.g. tail-call specs wrapped with `V4CallSpec.withTailAlloca`) to depend on the carved
    stack-alloca base map `ab`. On tail calls, `allocaRes fn.allocas ab` is reclaimed before
    entering the callee, so `tailPost` does not demand `allocaRes fn.allocas ab` again. -/
@[expose] def Arm64AbiLowerSoundTermTpidrWithEnv (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (entry : BitVec 64) (ctx : SepProp)
    (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx)
    (cc : CallConv Arm64Loc) (stackNeed : Nat) (flavor : AbiFlavor)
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
              (wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fn ab
                (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                (fun rets => |==> tailPost rets)
                (fun out _ => onExit out) (readCallConvArgs cc rb)))) ∗
          tpidrOwn .discarded tp)
        (fun pc' => (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∗
          tpidrOwn .discarded tp)

/-- Compose an `.erased` cyclic `FnRefinesTerm` L2 pass with `Arm64AbiLowerSoundTermTpidrWithEnv`. -/
theorem Arm64AbiLowerSoundTermTpidrWithEnv.of_refines
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx ctxRef : SepProp}
    [SepPersistent ctx] {hPers : arm64V4Arch.logic.Persistent ctxRef}
    {envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {flavor : AbiFlavor} {abPred : (AllocaId → BitVec 64) → Prop} {fnHi fnLo : V4Fn}
    (hAlloc : fnHi.allocas = fnLo.allocas) (hCtx : ctx ⊢ ctxRef)
    (hRef : FnRefinesTerm arm64V4Arch .erased ctxRef hPers fnHi fnLo)
    (hLower : Arm64AbiLowerSoundTermTpidrWithEnv onExit entry ctx envCtx cc stackNeed flavor abPred fnLo) :
    Arm64AbiLowerSoundTermTpidrWithEnv onExit entry ctx envCtx cc stackNeed flavor abPred fnHi :=
  Arm64AbiLowerSoundTermTpidrWithTailAlloca.of_refines hAlloc hCtx hRef hLower

/-- Downgrade a constant-`envCtx` `Arm64AbiLowerSoundTermTpidrWithEnv` to `Arm64AbiLowerSoundTermTpidrWith`. -/
theorem Arm64AbiLowerSoundTermTpidrWithEnv.to_with
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {flavor : AbiFlavor} {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (h : Arm64AbiLowerSoundTermTpidrWithEnv onExit entry ctx (fun _ => envCtx) cc stackNeed flavor abPred fn) :
    Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn := by
  intro tp rb cap post tailPost hsp hcap
  obtain ⟨ab, hAb, hReach⟩ := h tp rb cap post tailPost hsp hcap
  refine ⟨ab, hAb, Reaches.mono_pre ?_ hReach⟩
  refine sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
  refine sepImp_intro (Entails.trans (sepImp_elim (Entails.refl _)) ?_)
  refine uninitBupd_mono arm64V4Arch.logic ?_
  exact wpFnTerm_mono arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
    (fun _ => Entails.refl _)
    (fun _ => bupd_mono (sepConj_elim_right _ _))
    (fun _ _ h => h) _

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermTpidrWithEnv` into `AbiCallOk` (eliminating `tpidrOwn`). -/
theorem abiCallOk_of_abiLowerSoundTermTpidrWithEnv
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    [SepPersistent ctx] {envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn} {spec : V4CallSpec SepProp}
    [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hLower : Arm64AbiLowerSoundTermTpidrWithEnv onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> spec.post args rets)
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) flavor :=
  abiCallOk_of_abiLowerSoundTermTpidrWithTailAlloca hLower hWp

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermTpidrWithEnv` into `AbiCallOk` when `ctx` supplies
    persistent `tpidrOwn .discarded tp`. -/
theorem abiCallOk_of_abiLowerSoundTermTpidrWithEnv_ctx
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    [SepPersistent ctx] {tp : BitVec 64} (hTp : ctx ⊢ tpidrOwn .discarded tp)
    {envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn} {spec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundTermTpidrWithEnv onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> spec.post args rets)
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec] at hcap ⊢
  obtain ⟨ab, hAb, hReach⟩ := hLower tp rb cap (spec.post (readCallConvArgs cc rb))
    (spec.post (readCallConvArgs cc rb)) hsp hcap
  have hCurried : spec.pre (readCallConvArgs cc rb) ⊢
      (allocaRes fn.allocas ab -∗
        uninitBupd arm64V4Arch.logic
          (wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fn ab
            (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post (readCallConvArgs cc rb) rets))
            (fun rets => |==> spec.post (readCallConvArgs cc rb) rets)
            (fun out _ => onExit out) (readCallConvArgs cc rb))) :=
    sepImp_intro (Entails.trans (hWp (readCallConvArgs cc rb) ab hAb) (uninitBupd_intro arm64V4Arch.logic _))
  have hCtxTp : ctx ⊢ (ctx ∗ tpidrOwn .discarded tp) :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hTp)
  refine Reaches.conseq ?_ (fun pc' => ?_) hReach
  · refine Entails.trans (sepConj_mono_left _ hCtxTp) ?_
    refine Entails.trans (Q := ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        spec.pre (readCallConvArgs cc rb)) ∗ tpidrOwn .discarded tp)) (by sep_perm) ?_
    exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ hCurried)))
  · refine Entails.trans (sepConj_elim_left _ _) ?_
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    exact sepOr_elim (Entails.refl _) (Entails.refl _)

/-- Alignment-aware cyclic total-correctness soundness certificate extending
    `Arm64AbiLowerSoundTermTpidr` with the exact modulo-16 alignment `(ab s).toNat % 16 = mod16 s`
    of every local alloca slot `s`. -/
@[expose] def Arm64AbiLowerSoundTermTpidrMod16
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (entry : BitVec 64) (ctx : SepProp)
    (envCtx : Arm64EnvCtx) (cc : CallConv Arm64Loc) (stackNeed : Nat) (flavor : AbiFlavor)
    (mod16 : AllocaId → Nat) (fn : V4Fn) : Prop :=
  ∀ (tp : BitVec 64) (rb : MachineRegs)
    (cap : Nat) (post tailPost : List Val → SepProp),
    rb.sp.toNat % 16 = 0 → stackNeed ≤ cap →
    ∃ ab : AllocaId → BitVec 64,
      (∀ s : AllocaId, (ab s).toNat % 16 = mod16 s) ∧
      Reaches onExit entry
        ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (allocaRes fn.allocas ab -∗
            uninitBupd arm64V4Arch.logic
              (wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
                (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                (fun out _ => onExit out) (readCallConvArgs cc rb)))) ∗
          tpidrOwn .discarded tp)
        (fun pc' => (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∗
          tpidrOwn .discarded tp)

/-- Drop the modulo-16 alloca alignment guarantee to recover `Arm64AbiLowerSoundTermTpidr`. -/
theorem Arm64AbiLowerSoundTermTpidrMod16.to_tpidr
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {mod16 : AllocaId → Nat} {fn : V4Fn}
    (h : Arm64AbiLowerSoundTermTpidrMod16 onExit entry ctx envCtx cc stackNeed flavor mod16 fn) :
    Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn := by
  intro tp rb cap post tailPost hsp hcap
  obtain ⟨ab, _, hReach⟩ := h tp rb cap post tailPost hsp hcap
  exact ⟨ab, hReach⟩

/-- Compose an `.erased` cyclic `FnRefinesTerm` L2 pass with `Arm64AbiLowerSoundTermTpidrMod16`,
    preserving the modulo-16 alloca alignment map `mod16`. -/
theorem Arm64AbiLowerSoundTermTpidrMod16.of_refines
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx ctxRef : SepProp}
    [SepPersistent ctx] {hPers : arm64V4Arch.logic.Persistent ctxRef}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {mod16 : AllocaId → Nat}
    {fnHi fnLo : V4Fn} (hAlloc : fnHi.allocas = fnLo.allocas) (hCtx : ctx ⊢ ctxRef)
    (hRef : FnRefinesTerm arm64V4Arch .erased ctxRef hPers fnHi fnLo)
    (hLower : Arm64AbiLowerSoundTermTpidrMod16 onExit entry ctx envCtx cc stackNeed flavor mod16 fnLo) :
    Arm64AbiLowerSoundTermTpidrMod16 onExit entry ctx envCtx cc stackNeed flavor mod16 fnHi := by
  intro tp rb cap post tailPost hsp hcap
  obtain ⟨ab, hMod, hReach⟩ := hLower tp rb cap post tailPost hsp hcap
  refine ⟨ab, hMod, Reaches.mono_pre ?_ hReach⟩
  have hStep : (□ ctxRef ∗ wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fnHi ab
      (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
      (fun rets => |==> (allocaRes fnLo.allocas ab ∗ tailPost rets))
      (fun out _ => onExit out) (readCallConvArgs cc rb)) ⊢
      wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fnLo ab
        (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
        (fun rets => |==> (allocaRes fnLo.allocas ab ∗ tailPost rets))
        (fun out _ => onExit out) (readCallConvArgs cc rb) :=
    hRef envCtx { tlsBase := tp } ab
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
  refine sepConj_mono_left _ ?_
  refine Entails.trans (sepConj_mono_left _ hDup)
    (Entails.trans (by sep_perm)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hWand))))

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermTpidrMod16` into `AbiCallOk` (eliminating `tpidrOwn`
    and passing the modulo-16 alloca alignment fact `hMod` to `hWp`). -/
theorem abiCallOk_of_abiLowerSoundTermTpidrMod16 {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {mod16 : AllocaId → Nat} {fn : V4Fn}
    {spec : V4CallSpec SepProp}
    [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hLower : Arm64AbiLowerSoundTermTpidrMod16 onExit entry ctx envCtx cc stackNeed flavor mod16 fn)
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      (∀ s : AllocaId, (ab s).toNat % 16 = mod16 s) →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec]
  let args := readCallConvArgs cc rb
  refine reaches_elim_tpidr_discarded fun tp => ?_
  obtain ⟨ab, hMod, hReach⟩ := hLower tp rb cap (spec.post args) (spec.post args) hsp hcap
  refine Reaches.conseq
    (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepImp_intro (Entails.trans (hWp tp args ab hMod) (uninitBupd_intro arm64V4Arch.logic _)))))))
    (fun pc' => sepConj_mono_left _ (sepConj_mono_right _ (sepExists_elim fun rb' => ?_))) hReach
  refine Entails.trans ?_ (sepExists_intro _ rb')
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepOr_elim (Entails.refl _) (Entails.refl _))))

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermTpidrMod16` directly into persistent ABI V2 `FnSpecAt`
    with the modulo-16 alloca alignment fact `hMod` available to `hWp`. -/
theorem fnSpecAt_of_abiLowerSoundTermTpidrMod16 {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {mod16 : AllocaId → Nat} {fn : V4Fn}
    {spec : V4CallSpec SepProp} {sig : CallSig}
    [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermTpidrMod16 onExit entry ctx envCtx cc stackNeed flavor mod16 fn)
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      (∀ s : AllocaId, (ab s).toNat % 16 = mod16 s) →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) := by
  have hFlav : sig.flavor = flavor := (callConvToCallSig?_unpack_local hSig).2.2.2
  apply fnSpecAt_of_abiCallOk
  rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
  dsimp only [V4CallSpec.toCallSpec]; rw [hFlav]
  exact abiCallOk_of_abiLowerSoundTermTpidrMod16 hLower hWp

/-- Cyclic total-correctness soundness certificate parameterized by a relational invariant `abRel`
    on the concrete stack-alloca base map `ab` (e.g. `frameChunksAbRel`). -/
@[expose] def Arm64AbiLowerSoundTermTpidrRel
    (abRel : (AllocaId → BitVec 64) → Prop)
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (entry : BitVec 64) (ctx : SepProp)
    (envCtx : Arm64EnvCtx) (cc : CallConv Arm64Loc) (stackNeed : Nat) (flavor : AbiFlavor)
    (fn : V4Fn) : Prop :=
  ∀ (tp : BitVec 64) (rb : MachineRegs)
    (cap : Nat) (post tailPost : List Val → SepProp),
    rb.sp.toNat % 16 = 0 → stackNeed ≤ cap →
    ∃ ab : AllocaId → BitVec 64, abRel ab ∧
      Reaches onExit entry
        ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (allocaRes fn.allocas ab -∗
            uninitBupd arm64V4Arch.logic
              (wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
                (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                (fun out _ => onExit out) (readCallConvArgs cc rb)))) ∗
          tpidrOwn .discarded tp)
        (fun pc' => (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∗
          tpidrOwn .discarded tp)

/-- Forget `abRel` to obtain a plain `Arm64AbiLowerSoundTermTpidr` certificate. -/
theorem Arm64AbiLowerSoundTermTpidrRel.to_plain
    {abRel : (AllocaId → BitVec 64) → Prop}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn}
    (h : Arm64AbiLowerSoundTermTpidrRel abRel onExit entry ctx envCtx cc stackNeed flavor fn) :
    Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn := by
  intro tp rb cap post tailPost hsp hcap
  obtain ⟨ab, _, hReach⟩ := h tp rb cap post tailPost hsp hcap
  exact ⟨ab, hReach⟩

/-- Compose an `.erased` cyclic `FnRefinesTerm` L2 pass with `Arm64AbiLowerSoundTermTpidrRel`. -/
theorem Arm64AbiLowerSoundTermTpidrRel.of_refines
    {abRel : (AllocaId → BitVec 64) → Prop}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx ctxRef : SepProp}
    [SepPersistent ctx] {hPers : arm64V4Arch.logic.Persistent ctxRef}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fnHi fnLo : V4Fn} (hAlloc : fnHi.allocas = fnLo.allocas) (hCtx : ctx ⊢ ctxRef)
    (hRef : FnRefinesTerm arm64V4Arch .erased ctxRef hPers fnHi fnLo)
    (hLower : Arm64AbiLowerSoundTermTpidrRel abRel onExit entry ctx envCtx cc stackNeed flavor fnLo) :
    Arm64AbiLowerSoundTermTpidrRel abRel onExit entry ctx envCtx cc stackNeed flavor fnHi := by
  intro tp rb cap post tailPost hsp hcap
  obtain ⟨ab, hAbRel, hReach⟩ := hLower tp rb cap post tailPost hsp hcap
  refine ⟨ab, hAbRel, Reaches.mono_pre ?_ hReach⟩
  have hStep : (□ ctxRef ∗ wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fnHi ab
      (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
      (fun rets => |==> (allocaRes fnLo.allocas ab ∗ tailPost rets))
      (fun out _ => onExit out) (readCallConvArgs cc rb)) ⊢
      wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fnLo ab
        (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
        (fun rets => |==> (allocaRes fnLo.allocas ab ∗ tailPost rets))
        (fun out _ => onExit out) (readCallConvArgs cc rb) :=
    hRef envCtx { tlsBase := tp } ab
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
  refine sepConj_mono_left _ ?_
  refine Entails.trans (sepConj_mono_left _ hDup)
    (Entails.trans (by sep_perm)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hWand))))

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermTpidrRel` into `AbiCallOk` (providing `abRel ab`
    to the caller's WP proof and eliminating `tpidrOwn`). -/
theorem abiCallOk_of_abiLowerSoundTermTpidrRel
    {abRel : (AllocaId → BitVec 64) → Prop}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor} {fn : V4Fn}
    {spec : V4CallSpec SepProp}
    [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hLower : Arm64AbiLowerSoundTermTpidrRel abRel onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      abRel ab →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec]
  let args := readCallConvArgs cc rb
  refine reaches_elim_tpidr_discarded fun tp => ?_
  obtain ⟨ab, hAbRel, hReach⟩ := hLower tp rb cap (spec.post args) (spec.post args) hsp hcap
  refine Reaches.conseq
    (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepImp_intro (Entails.trans (hWp tp args ab hAbRel) (uninitBupd_intro arm64V4Arch.logic _)))))))
    (fun pc' => sepConj_mono_left _ (sepConj_mono_right _ (sepExists_elim fun rb' => ?_))) hReach
  refine Entails.trans ?_ (sepExists_intro _ rb')
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepOr_elim (Entails.refl _) (Entails.refl _))))

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermTpidrRel` directly into persistent ABI V2 `FnSpecAt`
    (providing `abRel ab` to the caller's WP proof). -/
theorem fnSpecAt_of_abiLowerSoundTermTpidrRel
    {abRel : (AllocaId → BitVec 64) → Prop}
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor} {fn : V4Fn}
    {spec : V4CallSpec SepProp} {sig : CallSig}
    [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermTpidrRel abRel onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      abRel ab →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) := by
  have hFlav : sig.flavor = flavor := (callConvToCallSig?_unpack_local hSig).2.2.2
  apply fnSpecAt_of_abiCallOk
  rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
  dsimp only [V4CallSpec.toCallSpec]; rw [hFlav]
  exact abiCallOk_of_abiLowerSoundTermTpidrRel hLower hWp

/-- Cyclic total-correctness soundness certificate parameterized by a pure layout invariant
    `abPred ab` on `ab`, with ZERO `tpidrOwn` ownership obligations (for `MRS TPIDR_EL0`-free
    and `SVC #0`-free atoms). Allows lifting polymorphic `AbiCallOk` / `FnSpecAt` contracts
    over arbitrary unconstrained `SepProp` resources without `SepNoTpidr` typeclasses. -/
@[expose] def Arm64AbiLowerSoundTermNoTpidrWith (onExit : AsmCore.Process.ProcessOutcome → Prop)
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
              (wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
                (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                (fun out _ => onExit out) (readCallConvArgs cc rb))))
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb')))

/-- Cyclic total-correctness soundness certificate with ZERO `tpidrOwn` ownership obligations. -/
@[expose] def Arm64AbiLowerSoundTermNoTpidr (onExit : AsmCore.Process.ProcessOutcome → Prop)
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
              (wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
                (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                (fun out _ => onExit out) (readCallConvArgs cc rb))))
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb')))

/-- Modulo-16 alloca-aligned cyclic soundness certificate with ZERO `tpidrOwn` obligations. -/
@[expose] def Arm64AbiLowerSoundTermNoTpidrMod16
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (entry : BitVec 64) (ctx : SepProp)
    (envCtx : Arm64EnvCtx) (cc : CallConv Arm64Loc) (stackNeed : Nat) (flavor : AbiFlavor)
    (mod16 : AllocaId → Nat) (fn : V4Fn) : Prop :=
  Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor
    (fun ab => ∀ s : AllocaId, (ab s).toNat % 16 = mod16 s) fn

/-- Forget the pure alloca-layout predicate from `Arm64AbiLowerSoundTermNoTpidrWith`. -/
theorem Arm64AbiLowerSoundTermNoTpidrWith.forget
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (h : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn) :
    Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn := by
  intro tp rb cap post tailPost hsp hcap
  obtain ⟨ab, _, hReach⟩ := h tp rb cap post tailPost hsp hcap
  exact ⟨ab, hReach⟩

/-- Forget the modulo-16 alloca alignment from `Arm64AbiLowerSoundTermNoTpidrMod16`. -/
theorem Arm64AbiLowerSoundTermNoTpidrMod16.to_noTpidr
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {mod16 : AllocaId → Nat} {fn : V4Fn}
    (h : Arm64AbiLowerSoundTermNoTpidrMod16 onExit entry ctx envCtx cc stackNeed flavor mod16 fn) :
    Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn :=
  h.forget

/-- Weaken `Arm64AbiLowerSoundTermNoTpidrWith` to `Arm64AbiLowerSoundTermTpidrWith` by framing
    `tpidrOwn .discarded tp`. -/
theorem Arm64AbiLowerSoundTermNoTpidrWith.to_tpidr
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (h : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn) :
    Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn := by
  intro tp rb cap post tailPost hsp hcap
  obtain ⟨ab, hAb, hReach⟩ := h tp rb cap post tailPost hsp hcap
  exact ⟨ab, hAb, Reaches.frame (tpidrOwn .discarded tp) hReach⟩

/-- Weaken `Arm64AbiLowerSoundTermNoTpidr` to `Arm64AbiLowerSoundTermTpidr` by framing
    `tpidrOwn .discarded tp`. -/
theorem Arm64AbiLowerSoundTermNoTpidr.to_tpidr
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn}
    (h : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn) :
    Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn := by
  intro tp rb cap post tailPost hsp hcap
  obtain ⟨ab, hReach⟩ := h tp rb cap post tailPost hsp hcap
  exact ⟨ab, Reaches.frame (tpidrOwn .discarded tp) hReach⟩

/-- Compose an `.erased` cyclic `FnRefinesTerm` L2 pass with `Arm64AbiLowerSoundTermNoTpidrWith`. -/
theorem Arm64AbiLowerSoundTermNoTpidrWith.of_refines
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx ctxRef : SepProp}
    [SepPersistent ctx] {hPers : arm64V4Arch.logic.Persistent ctxRef}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fnHi fnLo : V4Fn}
    (hAlloc : fnHi.allocas = fnLo.allocas) (hCtx : ctx ⊢ ctxRef)
    (hRef : FnRefinesTerm arm64V4Arch .erased ctxRef hPers fnHi fnLo)
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fnLo) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fnHi := by
  intro tp rb cap post tailPost hsp hcap
  obtain ⟨ab, hAb, hReach⟩ := hLower tp rb cap post tailPost hsp hcap
  refine ⟨ab, hAb, Reaches.mono_pre ?_ hReach⟩
  have hStep : (□ ctxRef ∗ wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fnHi ab
      (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
      (fun rets => |==> (allocaRes fnLo.allocas ab ∗ tailPost rets))
      (fun out _ => onExit out) (readCallConvArgs cc rb)) ⊢
      wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fnLo ab
        (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
        (fun rets => |==> (allocaRes fnLo.allocas ab ∗ tailPost rets))
        (fun out _ => onExit out) (readCallConvArgs cc rb) :=
    hRef envCtx { tlsBase := tp } ab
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
  refine Entails.trans (sepConj_mono_left _ hDup)
    (Entails.trans (by sep_perm)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hWand))))

/-- Compose an `.erased` cyclic `FnRefinesTerm` L2 pass with `Arm64AbiLowerSoundTermNoTpidr`. -/
theorem Arm64AbiLowerSoundTermNoTpidr.of_refines
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx ctxRef : SepProp}
    [SepPersistent ctx] {hPers : arm64V4Arch.logic.Persistent ctxRef}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fnHi fnLo : V4Fn}
    (hAlloc : fnHi.allocas = fnLo.allocas) (hCtx : ctx ⊢ ctxRef)
    (hRef : FnRefinesTerm arm64V4Arch .erased ctxRef hPers fnHi fnLo)
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fnLo) :
    Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fnHi :=
  (Arm64AbiLowerSoundTermNoTpidrWith.of_refines (abPred := fun _ => True) hAlloc hCtx hRef
    (fun tp rb cap post tailPost hsp hcap =>
      let ⟨ab, hR⟩ := hLower tp rb cap post tailPost hsp hcap; ⟨ab, trivial, hR⟩)).forget

/-- Compose an `.erased` cyclic `FnRefinesTerm` L2 pass with `Arm64AbiLowerSoundTermNoTpidrMod16`. -/
theorem Arm64AbiLowerSoundTermNoTpidrMod16.of_refines
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx ctxRef : SepProp}
    [SepPersistent ctx] {hPers : arm64V4Arch.logic.Persistent ctxRef}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {mod16 : AllocaId → Nat} {fnHi fnLo : V4Fn}
    (hAlloc : fnHi.allocas = fnLo.allocas) (hCtx : ctx ⊢ ctxRef)
    (hRef : FnRefinesTerm arm64V4Arch .erased ctxRef hPers fnHi fnLo)
    (hLower : Arm64AbiLowerSoundTermNoTpidrMod16 onExit entry ctx envCtx cc stackNeed flavor mod16 fnLo) :
    Arm64AbiLowerSoundTermNoTpidrMod16 onExit entry ctx envCtx cc stackNeed flavor mod16 fnHi :=
  Arm64AbiLowerSoundTermNoTpidrWith.of_refines hAlloc hCtx hRef hLower

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermNoTpidrWith` into `AbiCallOk` with ZERO `SepNoTpidr`
    or `tpidrOwn` obligations (works directly for polymorphic `SepProp` preconditions/postconditions). -/
theorem abiCallOk_of_abiLowerSoundTermNoTpidrWith {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec]
  let args := readCallConvArgs cc rb
  obtain ⟨ab, hAb, hReach⟩ := hLower 0#64 rb cap (spec.post args) (spec.post args) hsp hcap
  refine Reaches.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepImp_intro (Entails.trans (hWp args ab hAb) (uninitBupd_intro arm64V4Arch.logic _))))))
    (fun pc' => sepConj_mono_right _ (sepExists_elim fun rb' => ?_)) hReach
  refine Entails.trans ?_ (sepExists_intro _ rb')
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepOr_elim (Entails.refl _) (Entails.refl _))))

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermNoTpidr` into `AbiCallOk` with ZERO `SepNoTpidr`
    or `tpidrOwn` obligations. -/
theorem abiCallOk_of_abiLowerSoundTermNoTpidr {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor} {fn : V4Fn}
    {spec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) flavor :=
  abiCallOk_of_abiLowerSoundTermNoTpidrWith (abPred := fun _ => True)
    (fun tp rb cap post tailPost hsp hcap =>
      let ⟨ab, hR⟩ := hLower tp rb cap post tailPost hsp hcap; ⟨ab, trivial, hR⟩)
    (fun args ab _ => hWp args ab)

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermNoTpidrMod16` into `AbiCallOk` with ZERO `SepNoTpidr`
    or `tpidrOwn` obligations. -/
theorem abiCallOk_of_abiLowerSoundTermNoTpidrMod16 {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {mod16 : AllocaId → Nat} {fn : V4Fn}
    {spec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundTermNoTpidrMod16 onExit entry ctx envCtx cc stackNeed flavor mod16 fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      (∀ s : AllocaId, (ab s).toNat % 16 = mod16 s) →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) flavor :=
  abiCallOk_of_abiLowerSoundTermNoTpidrWith hLower hWp

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermNoTpidrWith` directly into persistent ABI V2 `FnSpecAt`
    with ZERO `SepNoTpidr` or `tpidrOwn` obligations. -/
theorem fnSpecAt_of_abiLowerSoundTermNoTpidrWith {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : V4CallSpec SepProp} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) := by
  have hFlav : sig.flavor = flavor := (callConvToCallSig?_unpack_local hSig).2.2.2
  apply fnSpecAt_of_abiCallOk
  rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
  dsimp only [V4CallSpec.toCallSpec]; rw [hFlav]
  exact abiCallOk_of_abiLowerSoundTermNoTpidrWith hLower hWp

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermNoTpidr` directly into persistent ABI V2 `FnSpecAt`
    with ZERO `SepNoTpidr` or `tpidrOwn` obligations. -/
theorem fnSpecAt_of_abiLowerSoundTermNoTpidr {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor} {fn : V4Fn}
    {spec : V4CallSpec SepProp} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) := by
  have hFlav : sig.flavor = flavor := (callConvToCallSig?_unpack_local hSig).2.2.2
  apply fnSpecAt_of_abiCallOk
  rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
  dsimp only [V4CallSpec.toCallSpec]; rw [hFlav]
  exact abiCallOk_of_abiLowerSoundTermNoTpidr hLower hWp

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermNoTpidrMod16` directly into persistent ABI V2 `FnSpecAt`
    with ZERO `SepNoTpidr` or `tpidrOwn` obligations. -/
theorem fnSpecAt_of_abiLowerSoundTermNoTpidrMod16 {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {mod16 : AllocaId → Nat} {fn : V4Fn}
    {spec : V4CallSpec SepProp} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermNoTpidrMod16 onExit entry ctx envCtx cc stackNeed flavor mod16 fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      (∀ s : AllocaId, (ab s).toNat % 16 = mod16 s) →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_abiLowerSoundTermNoTpidrWith hSig hLower hWp

/-- Cyclic total-correctness soundness certificate with ZERO `tpidrOwn` ownership obligations
    where `envCtx` may depend on the carved alloca base mapping `ab` and tail-call postconditions
    omit `allocaRes fn.allocas ab` (because tail calls reclaim the caller's stack frame, including
    local allocas, before jumping via
    `spec.pre args ⊢ |==> (allocaRes fn.allocas ab ∗ realSpec.pre args)`). -/
@[expose] def Arm64AbiLowerSoundTermNoTpidrWithTailAlloca
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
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
                (fun rets => |==> tailPost rets)
                (fun out _ => onExit out) (readCallConvArgs cc rb))))
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb')))

/-- Weaken `Arm64AbiLowerSoundTermNoTpidrWithTailAlloca` to
    `Arm64AbiLowerSoundTermTpidrWithTailAlloca` by framing `tpidrOwn .discarded tp`. -/
theorem Arm64AbiLowerSoundTermNoTpidrWithTailAlloca.to_tpidr
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx} {cc : CallConv Arm64Loc}
    {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (h : Arm64AbiLowerSoundTermNoTpidrWithTailAlloca onExit entry ctx envCtx cc stackNeed
      flavor abPred fn) :
    Arm64AbiLowerSoundTermTpidrWithTailAlloca onExit entry ctx envCtx cc stackNeed
      flavor abPred fn := by
  intro tp rb cap post tailPost hsp hcap
  obtain ⟨ab, hAb, hReach⟩ := h tp rb cap post tailPost hsp hcap
  exact ⟨ab, hAb, Reaches.frame (tpidrOwn .discarded tp) hReach⟩

/-- Compose an `.erased` cyclic `FnRefinesTerm` L2 pass with
    `Arm64AbiLowerSoundTermNoTpidrWithTailAlloca`. -/
theorem Arm64AbiLowerSoundTermNoTpidrWithTailAlloca.of_refines
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx ctxRef : SepProp}
    [SepPersistent ctx] {hPers : arm64V4Arch.logic.Persistent ctxRef}
    {envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx} {cc : CallConv Arm64Loc}
    {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fnHi fnLo : V4Fn}
    (hAlloc : fnHi.allocas = fnLo.allocas) (hCtx : ctx ⊢ ctxRef)
    (hRef : FnRefinesTerm arm64V4Arch .erased ctxRef hPers fnHi fnLo)
    (hLower : Arm64AbiLowerSoundTermNoTpidrWithTailAlloca onExit entry ctx envCtx cc stackNeed
      flavor abPred fnLo) :
    Arm64AbiLowerSoundTermNoTpidrWithTailAlloca onExit entry ctx envCtx cc stackNeed
      flavor abPred fnHi := by
  intro tp rb cap post tailPost hsp hcap
  obtain ⟨ab, hAb, hReach⟩ := hLower tp rb cap post tailPost hsp hcap
  refine ⟨ab, hAb, Reaches.mono_pre ?_ hReach⟩
  have hStep : (□ ctxRef ∗ wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fnHi ab
      (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
      (fun rets => |==> tailPost rets)
      (fun out _ => onExit out) (readCallConvArgs cc rb)) ⊢
      wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fnLo ab
        (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
        (fun rets => |==> tailPost rets)
        (fun out _ => onExit out) (readCallConvArgs cc rb) :=
    hRef (envCtx ab) { tlsBase := tp } ab
      (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
      (fun rets => |==> tailPost rets)
      (fun out _ => onExit out) (readCallConvArgs cc rb)
  have hDup : ctx ⊢ ctx ∗ □ ctxRef :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono_right ctx (Entails.trans (SepPersistent.persistent (P := ctx)) (pers_mono hCtx)))
  have hWand :
      (□ ctxRef ∗ (allocaRes fnHi.allocas ab -∗
        uninitBupd arm64V4Arch.logic
          (wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fnHi ab
            (fun rets => |==> (allocaRes fnHi.allocas ab ∗ post rets))
            (fun rets => |==> tailPost rets)
            (fun out _ => onExit out) (readCallConvArgs cc rb)))) ⊢
      (allocaRes fnLo.allocas ab -∗
        uninitBupd arm64V4Arch.logic
          (wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fnLo ab
            (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
            (fun rets => |==> tailPost rets)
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

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermNoTpidrWithTailAlloca` into `AbiCallOk` with ZERO
    `SepNoTpidr` or `tpidrOwn` obligations. -/
theorem abiCallOk_of_abiLowerSoundTermNoTpidrWithTailAlloca
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp}
    {envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundTermNoTpidrWithTailAlloca onExit entry ctx envCtx cc stackNeed
      flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> spec.post args rets)
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec]
  let args := readCallConvArgs cc rb
  obtain ⟨ab, hAb, hReach⟩ := hLower 0#64 rb cap (spec.post args) (spec.post args) hsp hcap
  refine Reaches.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepImp_intro (Entails.trans (hWp args ab hAb) (uninitBupd_intro arm64V4Arch.logic _))))))
    (fun pc' => sepConj_mono_right _ (sepExists_elim fun rb' => ?_)) hReach
  refine Entails.trans ?_ (sepExists_intro _ rb')
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepOr_elim (Entails.refl _) (Entails.refl _))))

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermNoTpidrWithTailAlloca` directly into persistent
    ABI V2 `FnSpecAt` with ZERO `SepNoTpidr` or `tpidrOwn` obligations. -/
theorem fnSpecAt_of_abiLowerSoundTermNoTpidrWithTailAlloca
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : V4CallSpec SepProp} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermNoTpidrWithTailAlloca onExit entry ctx envCtx cc stackNeed
      flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> spec.post args rets)
          (fun out _ => onExit out) args) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) := by
  have hFlav : sig.flavor = flavor := (callConvToCallSig?_unpack_local hSig).2.2.2
  apply fnSpecAt_of_abiCallOk
  rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
  dsimp only [V4CallSpec.toCallSpec]; rw [hFlav]
  exact abiCallOk_of_abiLowerSoundTermNoTpidrWithTailAlloca hLower hWp

/-- Entry-`sp`-aware variant of `Arm64AbiLowerSoundTermNoTpidrWithTailAlloca` whose layout
    invariant `abPred rb.sp ab` directly exposes the caller's entry stack pointer `rb.sp`
    alongside `ab` (supporting incoming caller stack arguments at `[rb.sp + off .. rb.sp + off + N)`
    as well as outgoing stack-argument calls, with ZERO `tpidrOwn` obligations). -/
@[expose] def Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (entry : BitVec 64) (ctx : SepProp)
    (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx) (cc : CallConv Arm64Loc)
    (stackNeed : Nat) (flavor : AbiFlavor)
    (abPred : BitVec 64 → (AllocaId → BitVec 64) → Prop) (fn : V4Fn) : Prop :=
  ∀ (tp : BitVec 64) (rb : MachineRegs)
    (cap : Nat) (post tailPost : List Val → SepProp),
    rb.sp.toNat % 16 = 0 → stackNeed ≤ cap →
    ∃ ab : AllocaId → BitVec 64,
      abPred rb.sp ab ∧
      Reaches onExit entry
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (allocaRes fn.allocas ab -∗
            uninitBupd arm64V4Arch.logic
              (wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fn ab
                (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                (fun rets => |==> tailPost rets)
                (fun out _ => onExit out) (readCallConvArgs cc rb))))
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb')))

/-- Forget `rb.sp` from `Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp` via a layout
    projection. -/
theorem Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp.toWithTailAlloca
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx} {cc : CallConv Arm64Loc}
    {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : BitVec 64 → (AllocaId → BitVec 64) → Prop}
    {abPred' : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (hWeaken : ∀ sp0 ab, abPred sp0 ab → abPred' ab)
    (h : Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp onExit entry ctx envCtx cc stackNeed
      flavor abPred fn) :
    Arm64AbiLowerSoundTermNoTpidrWithTailAlloca onExit entry ctx envCtx cc stackNeed
      flavor abPred' fn := by
  intro tp rb cap post tailPost hsp hcap
  obtain ⟨ab, hAb, hReach⟩ := h tp rb cap post tailPost hsp hcap
  exact ⟨ab, hWeaken rb.sp ab hAb, hReach⟩

/-- Compose an `.erased` cyclic `FnRefinesTerm` L2 pass with
    `Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp`. -/
theorem Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp.of_refines
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx ctxRef : SepProp}
    [SepPersistent ctx] {hPers : arm64V4Arch.logic.Persistent ctxRef}
    {envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx} {cc : CallConv Arm64Loc}
    {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : BitVec 64 → (AllocaId → BitVec 64) → Prop} {fnHi fnLo : V4Fn}
    (hAlloc : fnHi.allocas = fnLo.allocas) (hCtx : ctx ⊢ ctxRef)
    (hRef : FnRefinesTerm arm64V4Arch .erased ctxRef hPers fnHi fnLo)
    (hLower : Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp onExit entry ctx envCtx cc stackNeed
      flavor abPred fnLo) :
    Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp onExit entry ctx envCtx cc stackNeed
      flavor abPred fnHi := by
  intro tp rb cap post tailPost hsp hcap
  obtain ⟨ab, hAb, hReach⟩ := hLower tp rb cap post tailPost hsp hcap
  refine ⟨ab, hAb, Reaches.mono_pre ?_ hReach⟩
  have hStep : (□ ctxRef ∗ wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fnHi ab
      (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
      (fun rets => |==> tailPost rets)
      (fun out _ => onExit out) (readCallConvArgs cc rb)) ⊢
      wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fnLo ab
        (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
        (fun rets => |==> tailPost rets)
        (fun out _ => onExit out) (readCallConvArgs cc rb) :=
    hRef (envCtx ab) { tlsBase := tp } ab
      (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
      (fun rets => |==> tailPost rets)
      (fun out _ => onExit out) (readCallConvArgs cc rb)
  have hDup : ctx ⊢ ctx ∗ □ ctxRef :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono_right ctx (Entails.trans (SepPersistent.persistent (P := ctx)) (pers_mono hCtx)))
  have hWand :
      (□ ctxRef ∗ (allocaRes fnHi.allocas ab -∗
        uninitBupd arm64V4Arch.logic
          (wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fnHi ab
            (fun rets => |==> (allocaRes fnHi.allocas ab ∗ post rets))
            (fun rets => |==> tailPost rets)
            (fun out _ => onExit out) (readCallConvArgs cc rb)))) ⊢
      (allocaRes fnLo.allocas ab -∗
        uninitBupd arm64V4Arch.logic
          (wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fnLo ab
            (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
            (fun rets => |==> tailPost rets)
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

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp` into `AbiCallOk` for an
    entry-`sp`-parameterized `V4CallSpec` (`spec rb.sp`) with ZERO `tpidrOwn` obligations. -/
theorem abiCallOk_of_abiLowerSoundTermNoTpidrWithTailAllocaAtSp
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp}
    {envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : BitVec 64 → (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : BitVec 64 → V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp onExit entry ctx envCtx cc stackNeed
      flavor abPred fn)
    (hWp : ∀ (sp0 : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      abPred sp0 ab →
      ((spec sp0).pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ (spec sp0).post args rets))
          (fun rets => |==> (spec sp0).post args rets)
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpecWithSp cc stackNeed spec) flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpecWithSp]
  let args := readCallConvArgs cc rb
  obtain ⟨ab, hAb, hReach⟩ :=
    hLower 0#64 rb cap ((spec rb.sp).post args) ((spec rb.sp).post args) hsp hcap
  refine Reaches.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepImp_intro (Entails.trans (hWp rb.sp args ab hAb) (uninitBupd_intro arm64V4Arch.logic _))))))
    (fun pc' => sepConj_mono_right _ (sepExists_elim fun rb' => ?_)) hReach
  refine Entails.trans ?_ (sepExists_intro _ rb')
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepOr_elim (Entails.refl _) (Entails.refl _))))

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp` directly into persistent
    ABI V2 `FnSpecAt` with signature `sig.withSp` and ZERO `tpidrOwn` obligations. -/
theorem fnSpecAt_of_abiLowerSoundTermNoTpidrWithTailAllocaAtSp
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : BitVec 64 → (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : BitVec 64 → V4CallSpec SepProp} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermNoTpidrWithTailAllocaAtSp onExit entry ctx envCtx cc stackNeed
      flavor abPred fn)
    (hWp : ∀ (sp0 : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      abPred sp0 ab →
      ((spec sp0).pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ (spec sp0).post args rets))
          (fun rets => |==> (spec sp0).post args rets)
          (fun out _ => onExit out) args) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpecWithSp sig spec) :=
  fnSpecAt_of_toAbiSpecWithSp hSig (abiCallOk_of_abiLowerSoundTermNoTpidrWithTailAllocaAtSp hLower hWp)

/-- Cyclic total-correctness soundness certificate over `arm64V4ArchNoTpidr` parameterized by a
    pure layout invariant `abPred ab` on `ab`, with ZERO `tpidrOwn` obligations (sound for
    `MRS TPIDR_EL0`-free atoms that may execute `SVC #0` while `tpidrOwn .full` lives in the
    caller frame). -/
@[expose] def Arm64AbiLowerSoundTermNoTpidrSvcWith (onExit : AsmCore.Process.ProcessOutcome → Prop)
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
            wpFnTerm arm64V4ArchNoTpidr .erased envCtx { tlsBase := tp } fn ab
              (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
              (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
              (fun out _ => onExit out) (readCallConvArgs cc rb)))
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb')))

/-- Cyclic total-correctness soundness certificate over `arm64V4ArchNoTpidr` with ZERO `tpidrOwn`
    obligations (allows `SVC #0` while rejecting `MRS Xt, TPIDR_EL0`). -/
@[expose] def Arm64AbiLowerSoundTermNoTpidrSvc (onExit : AsmCore.Process.ProcessOutcome → Prop)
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
            wpFnTerm arm64V4ArchNoTpidr .erased envCtx { tlsBase := tp } fn ab
              (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
              (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
              (fun out _ => onExit out) (readCallConvArgs cc rb)))
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb')))

/-- Forget the pure alloca-layout predicate from `Arm64AbiLowerSoundTermNoTpidrSvcWith`. -/
theorem Arm64AbiLowerSoundTermNoTpidrSvcWith.forget
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (h : Arm64AbiLowerSoundTermNoTpidrSvcWith onExit entry ctx envCtx cc stackNeed flavor abPred fn) :
    Arm64AbiLowerSoundTermNoTpidrSvc onExit entry ctx envCtx cc stackNeed flavor fn := by
  intro tp rb cap post tailPost hsp hcap
  obtain ⟨ab, _, hReach⟩ := h tp rb cap post tailPost hsp hcap
  exact ⟨ab, hReach⟩

/-- Compose an `.erased` cyclic `FnRefinesTerm` L2 pass over `arm64V4ArchNoTpidr` with
    `Arm64AbiLowerSoundTermNoTpidrSvcWith`. -/
theorem Arm64AbiLowerSoundTermNoTpidrSvcWith.of_refines
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx ctxRef : SepProp}
    [SepPersistent ctx] {hPers : arm64V4ArchNoTpidr.logic.Persistent ctxRef}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fnHi fnLo : V4Fn}
    (hAlloc : fnHi.allocas = fnLo.allocas) (hCtx : ctx ⊢ ctxRef)
    (hRef : FnRefinesTerm arm64V4ArchNoTpidr .erased ctxRef hPers fnHi fnLo)
    (hLower : Arm64AbiLowerSoundTermNoTpidrSvcWith onExit entry ctx envCtx cc stackNeed flavor abPred fnLo) :
    Arm64AbiLowerSoundTermNoTpidrSvcWith onExit entry ctx envCtx cc stackNeed flavor abPred fnHi := by
  intro tp rb cap post tailPost hsp hcap
  obtain ⟨ab, hAb, hReach⟩ := hLower tp rb cap post tailPost hsp hcap
  refine ⟨ab, hAb, Reaches.mono_pre ?_ hReach⟩
  have hStep : (□ ctxRef ∗ wpFnTerm arm64V4ArchNoTpidr .erased envCtx { tlsBase := tp } fnHi ab
      (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
      (fun rets => |==> (allocaRes fnLo.allocas ab ∗ tailPost rets))
      (fun out _ => onExit out) (readCallConvArgs cc rb)) ⊢
      wpFnTerm arm64V4ArchNoTpidr .erased envCtx { tlsBase := tp } fnLo ab
        (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
        (fun rets => |==> (allocaRes fnLo.allocas ab ∗ tailPost rets))
        (fun out _ => onExit out) (readCallConvArgs cc rb) :=
    hRef envCtx { tlsBase := tp } ab
      (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
      (fun rets => |==> (allocaRes fnLo.allocas ab ∗ tailPost rets))
      (fun out _ => onExit out) (readCallConvArgs cc rb)
  have hDup : ctx ⊢ ctx ∗ □ ctxRef :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono_right ctx (Entails.trans (SepPersistent.persistent (P := ctx)) (pers_mono hCtx)))
  have hWand :
      (□ ctxRef ∗ (allocaRes fnHi.allocas ab -∗
        wpFnTerm arm64V4ArchNoTpidr .erased envCtx { tlsBase := tp } fnHi ab
          (fun rets => |==> (allocaRes fnHi.allocas ab ∗ post rets))
          (fun rets => |==> (allocaRes fnHi.allocas ab ∗ tailPost rets))
          (fun out _ => onExit out) (readCallConvArgs cc rb))) ⊢
      (allocaRes fnLo.allocas ab -∗
        wpFnTerm arm64V4ArchNoTpidr .erased envCtx { tlsBase := tp } fnLo ab
          (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
          (fun rets => |==> (allocaRes fnLo.allocas ab ∗ tailPost rets))
          (fun out _ => onExit out) (readCallConvArgs cc rb)) := by
    rw [hAlloc]
    refine sepImp_intro ?_
    refine Entails.trans (by sep_perm) ?_
    exact Entails.trans (sepConj_mono_right _ (sepImp_elim (Entails.refl _))) hStep
  refine Entails.trans (sepConj_mono_left _ hDup)
    (Entails.trans (by sep_perm)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hWand))))

/-- Compose an `.erased` cyclic `FnRefinesTerm` L2 pass over `arm64V4ArchNoTpidr` with
    `Arm64AbiLowerSoundTermNoTpidrSvc`. -/
theorem Arm64AbiLowerSoundTermNoTpidrSvc.of_refines
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx ctxRef : SepProp}
    [SepPersistent ctx] {hPers : arm64V4ArchNoTpidr.logic.Persistent ctxRef}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fnHi fnLo : V4Fn}
    (hAlloc : fnHi.allocas = fnLo.allocas) (hCtx : ctx ⊢ ctxRef)
    (hRef : FnRefinesTerm arm64V4ArchNoTpidr .erased ctxRef hPers fnHi fnLo)
    (hLower : Arm64AbiLowerSoundTermNoTpidrSvc onExit entry ctx envCtx cc stackNeed flavor fnLo) :
    Arm64AbiLowerSoundTermNoTpidrSvc onExit entry ctx envCtx cc stackNeed flavor fnHi :=
  (Arm64AbiLowerSoundTermNoTpidrSvcWith.of_refines (abPred := fun _ => True) hAlloc hCtx hRef
    (fun tp rb cap post tailPost hsp hcap =>
      let ⟨ab, hR⟩ := hLower tp rb cap post tailPost hsp hcap; ⟨ab, trivial, hR⟩)).forget

/-- Lift `wpFnTerm arm64V4ArchNoTpidr` + `Arm64AbiLowerSoundTermNoTpidrSvcWith` into `AbiCallOk`
    with ZERO `SepNoTpidr` or `tpidrOwn` obligations. -/
theorem abiCallOk_of_abiLowerSoundTermNoTpidrSvcWith {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundTermNoTpidrSvcWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4ArchNoTpidr .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec]
  let args := readCallConvArgs cc rb
  obtain ⟨ab, hAb, hReach⟩ := hLower 0#64 rb cap (spec.post args) (spec.post args) hsp hcap
  refine Reaches.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepImp_intro (hWp args ab hAb)))))
    (fun pc' => sepConj_mono_right _ (sepExists_elim fun rb' => ?_)) hReach
  refine Entails.trans ?_ (sepExists_intro _ rb')
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepOr_elim (Entails.refl _) (Entails.refl _))))

/-- Lift `wpFnTerm arm64V4ArchNoTpidr` + `Arm64AbiLowerSoundTermNoTpidrSvc` into `AbiCallOk`
    with ZERO `SepNoTpidr` or `tpidrOwn` obligations. -/
theorem abiCallOk_of_abiLowerSoundTermNoTpidrSvc {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor} {fn : V4Fn}
    {spec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundTermNoTpidrSvc onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4ArchNoTpidr .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) flavor :=
  abiCallOk_of_abiLowerSoundTermNoTpidrSvcWith (abPred := fun _ => True)
    (fun tp rb cap post tailPost hsp hcap =>
      let ⟨ab, hR⟩ := hLower tp rb cap post tailPost hsp hcap; ⟨ab, trivial, hR⟩)
    (fun args ab _ => hWp args ab)

/-- Lift `wpFnTerm arm64V4ArchNoTpidr` + `Arm64AbiLowerSoundTermNoTpidrSvcWith` directly into
    persistent ABI V2 `FnSpecAt` with ZERO `SepNoTpidr` or `tpidrOwn` obligations. -/
theorem fnSpecAt_of_abiLowerSoundTermNoTpidrSvcWith {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : V4CallSpec SepProp} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermNoTpidrSvcWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4ArchNoTpidr .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) := by
  have hFlav : sig.flavor = flavor := (callConvToCallSig?_unpack_local hSig).2.2.2
  apply fnSpecAt_of_abiCallOk
  rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
  dsimp only [V4CallSpec.toCallSpec]; rw [hFlav]
  exact abiCallOk_of_abiLowerSoundTermNoTpidrSvcWith hLower hWp

/-- Lift `wpFnTerm arm64V4ArchNoTpidr` + `Arm64AbiLowerSoundTermNoTpidrSvc` directly into
    persistent ABI V2 `FnSpecAt` with ZERO `SepNoTpidr` or `tpidrOwn` obligations. -/
theorem fnSpecAt_of_abiLowerSoundTermNoTpidrSvc {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor} {fn : V4Fn}
    {spec : V4CallSpec SepProp} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermNoTpidrSvc onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4ArchNoTpidr .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) := by
  have hFlav : sig.flavor = flavor := (callConvToCallSig?_unpack_local hSig).2.2.2
  apply fnSpecAt_of_abiCallOk
  rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
  dsimp only [V4CallSpec.toCallSpec]; rw [hFlav]
  exact abiCallOk_of_abiLowerSoundTermNoTpidrSvc hLower hWp

/-- True iff a V4 IR operation accesses TLS (`TPIDR_EL0`) or invokes a syscall (`SVC #0`). -/
@[expose] def opUsesTlsBase : Op → Bool
  | .pure .tlsBase _ => true
  | .syscall _ _ => true
  | _ => false

/-- True iff a V4 IR operation invokes a syscall (`SVC #0`). -/
@[expose] def opUsesSyscall : Op → Bool
  | .syscall _ _ => true
  | _ => false

/-- True iff any block of `fn` contains a `.pure .tlsBase` (or `.syscall`) operation.
    When `fnUsesTlsBase fn = false`, the atom bridge discharges `Arm64AbiLowerSoundTermNoTpidr*`
    without threading `tpidrOwn` or requiring `SepNoTpidr` instances on caller contracts. -/
@[expose] def fnUsesTlsBase (fn : V4Fn) : Bool :=
  fn.blocks.any fun blk => blk.ops.any opUsesTlsBase

/-- True iff any block of `fn` contains an `Op.syscall` operation. -/
@[expose] def fnUsesSyscall (fn : V4Fn) : Bool :=
  fn.blocks.any fun blk => blk.ops.any opUsesSyscall

end -- public section

private theorem stackBelow_peek_le (sp : BitVec 64) (cap : Nat) :
    StackBelow sp cap ⊢ (⌜cap ≤ sp.toNat⌝ ∗ StackBelow sp cap) := by
  unfold StackBelow
  exact pure_sepConj_elim_left fun h =>
    pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl)

public section

/-- `tpidr`-free cyclic total-correctness soundness certificate exposing `abPred ab` under
    `stackNeed ≤ rb.sp.toNat` (discharged automatically from `StackBelow rb.sp cap` when
    lifting to `AbiCallOk` or `FnSpecAt`). -/
@[expose] def Arm64AbiLowerSoundTermNoTpidrWithMin (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (entry : BitVec 64) (ctx : SepProp)
    (envCtx : Arm64EnvCtx) (cc : CallConv Arm64Loc) (stackNeed : Nat) (flavor : AbiFlavor)
    (abPred : (AllocaId → BitVec 64) → Prop) (fn : V4Fn) : Prop :=
  ∀ (tp : BitVec 64) (rb : MachineRegs) (cap : Nat) (post tailPost : List Val → SepProp),
    rb.sp.toNat % 16 = 0 → stackNeed ≤ cap → stackNeed ≤ rb.sp.toNat →
    ∃ ab : AllocaId → BitVec 64,
      abPred ab ∧
      Reaches onExit entry
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (allocaRes fn.allocas ab -∗
            uninitBupd arm64V4Arch.logic
              (wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
                (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                (fun out _ => onExit out) (readCallConvArgs cc rb))))
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb')))

/-- Compose an `.erased` cyclic `FnRefinesTerm` L2 pass with `Arm64AbiLowerSoundTermNoTpidrWithMin`. -/
theorem Arm64AbiLowerSoundTermNoTpidrWithMin.of_refines
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx ctxRef : SepProp}
    [SepPersistent ctx] {hPers : arm64V4Arch.logic.Persistent ctxRef}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fnHi fnLo : V4Fn}
    (hAlloc : fnHi.allocas = fnLo.allocas) (hCtx : ctx ⊢ ctxRef)
    (hRef : FnRefinesTerm arm64V4Arch .erased ctxRef hPers fnHi fnLo)
    (hLower : Arm64AbiLowerSoundTermNoTpidrWithMin onExit entry ctx envCtx cc stackNeed flavor abPred fnLo) :
    Arm64AbiLowerSoundTermNoTpidrWithMin onExit entry ctx envCtx cc stackNeed flavor abPred fnHi := by
  intro tp rb cap post tailPost hsp hcap hSpGe
  obtain ⟨ab, hAb, hReach⟩ := hLower tp rb cap post tailPost hsp hcap hSpGe
  refine ⟨ab, hAb, Reaches.mono_pre ?_ hReach⟩
  have hStep : (□ ctxRef ∗ wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fnHi ab
      (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
      (fun rets => |==> (allocaRes fnLo.allocas ab ∗ tailPost rets))
      (fun out _ => onExit out) (readCallConvArgs cc rb)) ⊢
      wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fnLo ab
        (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
        (fun rets => |==> (allocaRes fnLo.allocas ab ∗ tailPost rets))
        (fun out _ => onExit out) (readCallConvArgs cc rb) :=
    hRef envCtx { tlsBase := tp } ab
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
  refine Entails.trans (sepConj_mono_left _ hDup)
    (Entails.trans (by sep_perm)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hWand))))

/-- Convert `Arm64AbiLowerSoundTermNoTpidrWithMin` into `Arm64AbiLowerSoundTermNoTpidrWith`
    whenever `abPred` is inhabited. -/
theorem Arm64AbiLowerSoundTermNoTpidrWithMin.to_with
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (hEx : ∃ ab, abPred ab)
    (hLower : Arm64AbiLowerSoundTermNoTpidrWithMin onExit entry ctx envCtx cc stackNeed flavor abPred fn) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn := by
  intro tp rb cap post tailPost hsp hcap
  by_cases hSpGe : stackNeed ≤ rb.sp.toNat
  · exact hLower tp rb cap post tailPost hsp hcap hSpGe
  · obtain ⟨ab, hAb⟩ := hEx
    refine ⟨ab, hAb, Reaches.mono_pre ?_ (Reaches.pure_left (P := emp) False.elim)⟩
    refine Entails.trans
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (stackBelow_peek_le rb.sp cap)))) ?_
    refine Entails.trans (Q := ⌜cap ≤ rb.sp.toNat⌝ ∗ _) (by sep_perm)
      (pure_sepConj_elim_left fun hCapLeSp => False.elim (hSpGe (Nat.le_trans hcap hCapLeSp)))

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermNoTpidrWithMin` directly into `AbiCallOk`,
    extracting `stackNeed ≤ rb.sp.toNat` from `StackBelow rb.sp cap`. -/
theorem abiCallOk_of_abiLowerSoundTermNoTpidrWithMin
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundTermNoTpidrWithMin onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec]
  let args := readCallConvArgs cc rb
  refine Reaches.mono_pre
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (stackBelow_peek_le rb.sp cap))))
      (by sep_perm : _ ⊢ ⌜cap ≤ rb.sp.toNat⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre args))) ?_
  refine Reaches.pure_left fun hCapLeSp => ?_
  obtain ⟨ab, hAb, hReach⟩ :=
    hLower 0#64 rb cap (spec.post args) (spec.post args) hsp hcap (Nat.le_trans hcap hCapLeSp)
  refine Reaches.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepImp_intro (Entails.trans (hWp args ab hAb) (uninitBupd_intro arm64V4Arch.logic _))))))
    (fun pc' => sepConj_mono_right _ (sepExists_elim fun rb' => ?_)) hReach
  refine Entails.trans ?_ (sepExists_intro _ rb')
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepOr_elim (Entails.refl _) (Entails.refl _))))

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermNoTpidrWithMin` directly into persistent ABI V2 `FnSpecAt`. -/
theorem fnSpecAt_of_abiLowerSoundTermNoTpidrWithMin
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : V4CallSpec SepProp} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermNoTpidrWithMin onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) := by
  have hFlav : sig.flavor = flavor := (callConvToCallSig?_unpack_local hSig).2.2.2
  apply fnSpecAt_of_abiCallOk
  rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
  dsimp only [V4CallSpec.toCallSpec]; rw [hFlav]
  exact abiCallOk_of_abiLowerSoundTermNoTpidrWithMin hLower hWp

/-- Fractional-`tpidr` cyclic total-correctness soundness certificate parameterized by `dqTp : Dfrac`
    and a pure layout invariant `abPred ab`. Preserves arbitrary `tpidrOwn dqTp tp` across execution
    without requiring `dqTp = .discarded` or `SepNoTpidr` instances. -/
@[expose] def Arm64AbiLowerSoundTermTpidrDfracWith (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (entry : BitVec 64) (ctx : SepProp)
    (envCtx : Arm64EnvCtx) (cc : CallConv Arm64Loc) (stackNeed : Nat) (flavor : AbiFlavor)
    (dqTp : Dfrac) (abPred : (AllocaId → BitVec 64) → Prop) (fn : V4Fn) : Prop :=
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
          tpidrOwn dqTp tp)
        (fun pc' => (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∗
          tpidrOwn dqTp tp)

/-- Fractional-`tpidr` cyclic total-correctness soundness certificate without a pure `ab` predicate. -/
@[expose] def Arm64AbiLowerSoundTermTpidrDfrac (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (entry : BitVec 64) (ctx : SepProp)
    (envCtx : Arm64EnvCtx) (cc : CallConv Arm64Loc) (stackNeed : Nat) (flavor : AbiFlavor)
    (dqTp : Dfrac) (fn : V4Fn) : Prop :=
  ∀ (tp : BitVec 64) (rb : MachineRegs)
    (cap : Nat) (post tailPost : List Val → SepProp),
    rb.sp.toNat % 16 = 0 → stackNeed ≤ cap →
    ∃ ab : AllocaId → BitVec 64,
      Reaches onExit entry
        ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (allocaRes fn.allocas ab -∗
            uninitBupd arm64V4Arch.logic
              (wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
                (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                (fun out _ => onExit out) (readCallConvArgs cc rb)))) ∗
          tpidrOwn dqTp tp)
        (fun pc' => (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∗
          tpidrOwn dqTp tp)

/-- Stack-minimum-aware fractional-`tpidr` cyclic total-correctness soundness certificate exposing
    `abPred ab` under `stackNeed ≤ rb.sp.toNat`. -/
@[expose] def Arm64AbiLowerSoundTermTpidrDfracWithMin (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (entry : BitVec 64) (ctx : SepProp)
    (envCtx : Arm64EnvCtx) (cc : CallConv Arm64Loc) (stackNeed : Nat) (flavor : AbiFlavor)
    (dqTp : Dfrac) (abPred : (AllocaId → BitVec 64) → Prop) (fn : V4Fn) : Prop :=
  ∀ (tp : BitVec 64) (rb : MachineRegs)
    (cap : Nat) (post tailPost : List Val → SepProp),
    rb.sp.toNat % 16 = 0 → stackNeed ≤ cap → stackNeed ≤ rb.sp.toNat →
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
          tpidrOwn dqTp tp)
        (fun pc' => (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∗
          tpidrOwn dqTp tp)

/-- Stack-minimum-aware `.discarded`-`tpidr` cyclic total-correctness soundness certificate. -/
@[expose] def Arm64AbiLowerSoundTermTpidrWithMin (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (entry : BitVec 64) (ctx : SepProp)
    (envCtx : Arm64EnvCtx) (cc : CallConv Arm64Loc) (stackNeed : Nat) (flavor : AbiFlavor)
    (abPred : (AllocaId → BitVec 64) → Prop) (fn : V4Fn) : Prop :=
  Arm64AbiLowerSoundTermTpidrDfracWithMin onExit entry ctx envCtx cc stackNeed flavor .discarded abPred fn

/-- Forget the pure alloca-layout predicate from `Arm64AbiLowerSoundTermTpidrDfracWith`. -/
theorem Arm64AbiLowerSoundTermTpidrDfracWith.forget
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {dqTp : Dfrac} {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (h : Arm64AbiLowerSoundTermTpidrDfracWith onExit entry ctx envCtx cc stackNeed flavor dqTp abPred fn) :
    Arm64AbiLowerSoundTermTpidrDfrac onExit entry ctx envCtx cc stackNeed flavor dqTp fn := by
  intro tp rb cap post tailPost hsp hcap
  obtain ⟨ab, _, hReach⟩ := h tp rb cap post tailPost hsp hcap
  exact ⟨ab, hReach⟩

/-- Compose an `.erased` cyclic `FnRefinesTerm` L2 pass with `Arm64AbiLowerSoundTermTpidrDfracWith`. -/
theorem Arm64AbiLowerSoundTermTpidrDfracWith.of_refines
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx ctxRef : SepProp}
    [SepPersistent ctx] {hPers : arm64V4Arch.logic.Persistent ctxRef}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {dqTp : Dfrac} {abPred : (AllocaId → BitVec 64) → Prop} {fnHi fnLo : V4Fn}
    (hAlloc : fnHi.allocas = fnLo.allocas) (hCtx : ctx ⊢ ctxRef)
    (hRef : FnRefinesTerm arm64V4Arch .erased ctxRef hPers fnHi fnLo)
    (hLower : Arm64AbiLowerSoundTermTpidrDfracWith onExit entry ctx envCtx cc stackNeed flavor dqTp abPred fnLo) :
    Arm64AbiLowerSoundTermTpidrDfracWith onExit entry ctx envCtx cc stackNeed flavor dqTp abPred fnHi := by
  intro tp rb cap post tailPost hsp hcap
  obtain ⟨ab, hAb, hReach⟩ := hLower tp rb cap post tailPost hsp hcap
  refine ⟨ab, hAb, Reaches.mono_pre ?_ hReach⟩
  have hStep : (□ ctxRef ∗ wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fnHi ab
      (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
      (fun rets => |==> (allocaRes fnLo.allocas ab ∗ tailPost rets))
      (fun out _ => onExit out) (readCallConvArgs cc rb)) ⊢
      wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fnLo ab
        (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
        (fun rets => |==> (allocaRes fnLo.allocas ab ∗ tailPost rets))
        (fun out _ => onExit out) (readCallConvArgs cc rb) :=
    hRef envCtx { tlsBase := tp } ab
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
  refine sepConj_mono_left _ ?_
  refine Entails.trans (sepConj_mono_left _ hDup)
    (Entails.trans (by sep_perm)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hWand))))

/-- Compose an `.erased` cyclic `FnRefinesTerm` L2 pass with `Arm64AbiLowerSoundTermTpidrDfrac`. -/
theorem Arm64AbiLowerSoundTermTpidrDfrac.of_refines
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx ctxRef : SepProp}
    [SepPersistent ctx] {hPers : arm64V4Arch.logic.Persistent ctxRef}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {dqTp : Dfrac} {fnHi fnLo : V4Fn}
    (hAlloc : fnHi.allocas = fnLo.allocas) (hCtx : ctx ⊢ ctxRef)
    (hRef : FnRefinesTerm arm64V4Arch .erased ctxRef hPers fnHi fnLo)
    (hLower : Arm64AbiLowerSoundTermTpidrDfrac onExit entry ctx envCtx cc stackNeed flavor dqTp fnLo) :
    Arm64AbiLowerSoundTermTpidrDfrac onExit entry ctx envCtx cc stackNeed flavor dqTp fnHi :=
  (Arm64AbiLowerSoundTermTpidrDfracWith.of_refines (abPred := fun _ => True) hAlloc hCtx hRef
    (fun tp rb cap post tailPost hsp hcap =>
      let ⟨ab, hR⟩ := hLower tp rb cap post tailPost hsp hcap
      ⟨ab, trivial, hR⟩)).forget

/-- Compose an `.erased` cyclic `FnRefinesTerm` L2 pass with `Arm64AbiLowerSoundTermTpidrDfracWithMin`. -/
theorem Arm64AbiLowerSoundTermTpidrDfracWithMin.of_refines
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx ctxRef : SepProp}
    [SepPersistent ctx] {hPers : arm64V4Arch.logic.Persistent ctxRef}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {dqTp : Dfrac} {abPred : (AllocaId → BitVec 64) → Prop} {fnHi fnLo : V4Fn}
    (hAlloc : fnHi.allocas = fnLo.allocas) (hCtx : ctx ⊢ ctxRef)
    (hRef : FnRefinesTerm arm64V4Arch .erased ctxRef hPers fnHi fnLo)
    (hLower : Arm64AbiLowerSoundTermTpidrDfracWithMin onExit entry ctx envCtx cc stackNeed flavor dqTp abPred fnLo) :
    Arm64AbiLowerSoundTermTpidrDfracWithMin onExit entry ctx envCtx cc stackNeed flavor dqTp abPred fnHi := by
  intro tp rb cap post tailPost hsp hcap hSpGe
  obtain ⟨ab, hAb, hReach⟩ := hLower tp rb cap post tailPost hsp hcap hSpGe
  refine ⟨ab, hAb, Reaches.mono_pre ?_ hReach⟩
  have hStep : (□ ctxRef ∗ wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fnHi ab
      (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
      (fun rets => |==> (allocaRes fnLo.allocas ab ∗ tailPost rets))
      (fun out _ => onExit out) (readCallConvArgs cc rb)) ⊢
      wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fnLo ab
        (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
        (fun rets => |==> (allocaRes fnLo.allocas ab ∗ tailPost rets))
        (fun out _ => onExit out) (readCallConvArgs cc rb) :=
    hRef envCtx { tlsBase := tp } ab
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
  refine sepConj_mono_left _ ?_
  refine Entails.trans (sepConj_mono_left _ hDup)
    (Entails.trans (by sep_perm)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hWand))))

/-- Convert `Arm64AbiLowerSoundTermTpidrDfracWithMin` into `Arm64AbiLowerSoundTermTpidrDfracWith`
    whenever `abPred` is inhabited. -/
theorem Arm64AbiLowerSoundTermTpidrDfracWithMin.to_with
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {dqTp : Dfrac} {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (hEx : ∃ ab, abPred ab)
    (hLower : Arm64AbiLowerSoundTermTpidrDfracWithMin onExit entry ctx envCtx cc stackNeed flavor dqTp abPred fn) :
    Arm64AbiLowerSoundTermTpidrDfracWith onExit entry ctx envCtx cc stackNeed flavor dqTp abPred fn := by
  intro tp rb cap post tailPost hsp hcap
  by_cases hSpGe : stackNeed ≤ rb.sp.toNat
  · exact hLower tp rb cap post tailPost hsp hcap hSpGe
  · obtain ⟨ab, hAb⟩ := hEx
    refine ⟨ab, hAb, Reaches.mono_pre ?_ (Reaches.pure_left (P := emp) False.elim)⟩
    refine Entails.trans (sepConj_mono_left _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (stackBelow_peek_le rb.sp cap))))) ?_
    refine Entails.trans (Q := ⌜cap ≤ rb.sp.toNat⌝ ∗ _) (by sep_perm)
      (pure_sepConj_elim_left fun hCapLeSp => False.elim (hSpGe (Nat.le_trans hcap hCapLeSp)))

/-- Compose an `.erased` cyclic `FnRefinesTerm` L2 pass with `Arm64AbiLowerSoundTermTpidrWithMin`. -/
theorem Arm64AbiLowerSoundTermTpidrWithMin.of_refines
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx ctxRef : SepProp}
    [SepPersistent ctx] {hPers : arm64V4Arch.logic.Persistent ctxRef}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fnHi fnLo : V4Fn}
    (hAlloc : fnHi.allocas = fnLo.allocas) (hCtx : ctx ⊢ ctxRef)
    (hRef : FnRefinesTerm arm64V4Arch .erased ctxRef hPers fnHi fnLo)
    (hLower : Arm64AbiLowerSoundTermTpidrWithMin onExit entry ctx envCtx cc stackNeed flavor abPred fnLo) :
    Arm64AbiLowerSoundTermTpidrWithMin onExit entry ctx envCtx cc stackNeed flavor abPred fnHi :=
  Arm64AbiLowerSoundTermTpidrDfracWithMin.of_refines hAlloc hCtx hRef hLower

/-- Convert `Arm64AbiLowerSoundTermTpidrWithMin` into `Arm64AbiLowerSoundTermTpidrWith`
    whenever `abPred` is inhabited. -/
theorem Arm64AbiLowerSoundTermTpidrWithMin.to_with
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (hEx : ∃ ab, abPred ab)
    (hLower : Arm64AbiLowerSoundTermTpidrWithMin onExit entry ctx envCtx cc stackNeed flavor abPred fn) :
    Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn :=
  Arm64AbiLowerSoundTermTpidrDfracWithMin.to_with hEx hLower

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermTpidrWithMin` into `AbiCallOk` (eliminating `tpidrOwn`). -/
theorem abiCallOk_of_abiLowerSoundTermTpidrWithMin
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : V4CallSpec SepProp}
    [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hLower : Arm64AbiLowerSoundTermTpidrWithMin onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec]
  let args := readCallConvArgs cc rb
  refine Reaches.mono_pre
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (stackBelow_peek_le rb.sp cap))))
      (by sep_perm : _ ⊢ ⌜cap ≤ rb.sp.toNat⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre args))) ?_
  refine Reaches.pure_left fun hCapLeSp => ?_
  refine reaches_elim_tpidr_discarded fun tp => ?_
  obtain ⟨ab, hAb, hReach⟩ :=
    hLower tp rb cap (spec.post args) (spec.post args) hsp hcap (Nat.le_trans hcap hCapLeSp)
  refine Reaches.conseq
    (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepImp_intro (Entails.trans (hWp tp args ab hAb) (uninitBupd_intro arm64V4Arch.logic _)))))))
    (fun pc' => sepConj_mono_left _ (sepConj_mono_right _ (sepExists_elim fun rb' => ?_))) hReach
  refine Entails.trans ?_ (sepExists_intro _ rb')
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepOr_elim (Entails.refl _) (Entails.refl _))))

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermTpidrWithMin` into `AbiCallOk` when the caller
    contract already threads persistent `tpidrOwn .discarded tp` directly. -/
theorem abiCallOk_of_abiLowerSoundTermTpidrWithMin_withTpidr
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (tp : BitVec 64) (spec : V4CallSpec SepProp)
    (hLower : Arm64AbiLowerSoundTermTpidrWithMin onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (spec.pre args ∗ tpidrOwn .discarded tp ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx
      { stackNeed := stackNeed
        pre := fun rb => tpidrOwn .discarded tp ∗ spec.pre (readCallConvArgs cc rb)
        post := fun rb rb' => tpidrOwn .discarded tp ∗
          spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') } flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only
  let args := readCallConvArgs cc rb
  refine Reaches.mono_pre
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (stackBelow_peek_le rb.sp cap))))
      (by sep_perm : _ ⊢ ⌜cap ≤ rb.sp.toNat⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (tpidrOwn .discarded tp ∗ spec.pre args)))) ?_
  refine Reaches.pure_left fun hCapLeSp => ?_
  obtain ⟨ab, hAb, hReach⟩ :=
    hLower tp rb cap (spec.post args) (spec.post args) hsp hcap (Nat.le_trans hcap hCapLeSp)
  refine Reaches.conseq ?_ (fun pc' => ?_) hReach
  · have hDup : tpidrOwn .discarded tp ⊢ tpidrOwn .discarded tp ∗ tpidrOwn .discarded tp :=
      Entails.of_eq (pers_dup _)
    have hImp : (spec.pre args ∗ tpidrOwn .discarded tp) ⊢
        (allocaRes fn.allocas ab -∗
          uninitBupd arm64V4Arch.logic
            (wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
              (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
              (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
              (fun out _ => onExit out) args)) :=
      sepImp_intro (Entails.trans (by sep_perm)
        (Entails.trans (hWp args ab hAb) (uninitBupd_intro arm64V4Arch.logic _)))
    refine Entails.trans
      (Q := (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre args) ∗ tpidrOwn .discarded tp)
      (by sep_perm) ?_
    refine Entails.trans (sepConj_mono_right _ hDup) ?_
    refine Entails.trans
      (Q := (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (spec.pre args ∗ tpidrOwn .discarded tp)) ∗ tpidrOwn .discarded tp)
      (by sep_perm) ?_
    exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hImp)))
  · refine Entails.trans
      (Q := ⌜pc' = rb.x30⌝ ∗ ((∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗
        (spec.post args (readCallConvRets cc rb') ∨ₛ spec.post args (readCallConvRets cc rb'))) ∗
        tpidrOwn .discarded tp))
      (by sep_perm) (sepConj_mono_right _ ?_)
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro rb'
    refine Entails.trans ?_ (sepExists_intro _ rb')
    refine Entails.trans
      (Q := ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
        (tpidrOwn .discarded tp ∗
          (spec.post args (readCallConvRets cc rb') ∨ₛ spec.post args (readCallConvRets cc rb'))))
      (by sep_perm) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepOr_elim (Entails.refl _) (Entails.refl _)))))

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermTpidrWithMin` directly into persistent ABI V2 `FnSpecAt`. -/
theorem fnSpecAt_of_abiLowerSoundTermTpidrWithMin
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : V4CallSpec SepProp} {sig : CallSig}
    [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermTpidrWithMin onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) := by
  have hFlav : sig.flavor = flavor := (callConvToCallSig?_unpack_local hSig).2.2.2
  apply fnSpecAt_of_abiCallOk
  rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
  dsimp only [V4CallSpec.toCallSpec]; rw [hFlav]
  exact abiCallOk_of_abiLowerSoundTermTpidrWithMin hLower hWp

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermTpidrDfracWith` into `AbiCallOk`, threading arbitrary
    fractional `tpidrOwn dqTp tp` across entry and return without requiring persistence or `SepNoTpidr`. -/
theorem abiCallOk_of_abiLowerSoundTermTpidrDfracWith
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {dqTp : Dfrac} {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (tp : BitVec 64) (spec : V4CallSpec SepProp)
    (hLower : Arm64AbiLowerSoundTermTpidrDfracWith onExit entry ctx envCtx cc stackNeed flavor dqTp abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx
      { stackNeed := stackNeed
        pre := fun rb => tpidrOwn dqTp tp ∗ spec.pre (readCallConvArgs cc rb)
        post := fun rb rb' => tpidrOwn dqTp tp ∗
          spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') } flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only
  let args := readCallConvArgs cc rb
  obtain ⟨ab, hAb, hReach⟩ := hLower tp rb cap (spec.post args) (spec.post args) hsp hcap
  refine Reaches.conseq ?_ (fun pc' => ?_) hReach
  · refine Entails.trans
      (Q := (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre args) ∗ tpidrOwn dqTp tp)
      (by sep_perm) ?_
    exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepImp_intro (Entails.trans (hWp args ab hAb) (uninitBupd_intro arm64V4Arch.logic _))))))
  · refine Entails.trans
      (Q := ⌜pc' = rb.x30⌝ ∗ ((∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗
        (spec.post args (readCallConvRets cc rb') ∨ₛ spec.post args (readCallConvRets cc rb'))) ∗
        tpidrOwn dqTp tp))
      (by sep_perm) (sepConj_mono_right _ ?_)
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro rb'
    refine Entails.trans ?_ (sepExists_intro _ rb')
    refine Entails.trans
      (Q := ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
        (tpidrOwn dqTp tp ∗
          (spec.post args (readCallConvRets cc rb') ∨ₛ spec.post args (readCallConvRets cc rb'))))
      (by sep_perm) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepOr_elim (Entails.refl _) (Entails.refl _)))))

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermTpidrDfrac` into `AbiCallOk` with arbitrary `dqTp : Dfrac`. -/
theorem abiCallOk_of_abiLowerSoundTermTpidrDfrac
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {dqTp : Dfrac} {fn : V4Fn}
    (tp : BitVec 64) (spec : V4CallSpec SepProp)
    (hLower : Arm64AbiLowerSoundTermTpidrDfrac onExit entry ctx envCtx cc stackNeed flavor dqTp fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx
      { stackNeed := stackNeed
        pre := fun rb => tpidrOwn dqTp tp ∗ spec.pre (readCallConvArgs cc rb)
        post := fun rb rb' => tpidrOwn dqTp tp ∗
          spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') } flavor :=
  abiCallOk_of_abiLowerSoundTermTpidrDfracWith (abPred := fun _ => True) tp spec
    (fun tp0 rb cap post tailPost hsp hcap =>
      let ⟨ab, hR⟩ := hLower tp0 rb cap post tailPost hsp hcap
      ⟨ab, trivial, hR⟩)
    (fun args ab _ => hWp args ab)

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermTpidrDfracWithMin` into `AbiCallOk`, extracting
    `stackNeed ≤ rb.sp.toNat` from `StackBelow rb.sp cap` and threading arbitrary `tpidrOwn dqTp tp`. -/
theorem abiCallOk_of_abiLowerSoundTermTpidrDfracWithMin
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {dqTp : Dfrac} {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (tp : BitVec 64) (spec : V4CallSpec SepProp)
    (hLower : Arm64AbiLowerSoundTermTpidrDfracWithMin onExit entry ctx envCtx cc stackNeed flavor dqTp abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx
      { stackNeed := stackNeed
        pre := fun rb => tpidrOwn dqTp tp ∗ spec.pre (readCallConvArgs cc rb)
        post := fun rb rb' => tpidrOwn dqTp tp ∗
          spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') } flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only
  let args := readCallConvArgs cc rb
  refine Reaches.mono_pre
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (stackBelow_peek_le rb.sp cap))))
      (by sep_perm : _ ⊢ ⌜cap ≤ rb.sp.toNat⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (tpidrOwn dqTp tp ∗ spec.pre args)))) ?_
  refine Reaches.pure_left fun hCapLeSp => ?_
  obtain ⟨ab, hAb, hReach⟩ :=
    hLower tp rb cap (spec.post args) (spec.post args) hsp hcap (Nat.le_trans hcap hCapLeSp)
  refine Reaches.conseq ?_ (fun pc' => ?_) hReach
  · refine Entails.trans
      (Q := (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre args) ∗ tpidrOwn dqTp tp)
      (by sep_perm) ?_
    exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepImp_intro (Entails.trans (hWp args ab hAb) (uninitBupd_intro arm64V4Arch.logic _))))))
  · refine Entails.trans
      (Q := ⌜pc' = rb.x30⌝ ∗ ((∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗
        (spec.post args (readCallConvRets cc rb') ∨ₛ spec.post args (readCallConvRets cc rb'))) ∗
        tpidrOwn dqTp tp))
      (by sep_perm) (sepConj_mono_right _ ?_)
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro rb'
    refine Entails.trans ?_ (sepExists_intro _ rb')
    refine Entails.trans
      (Q := ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
        (tpidrOwn dqTp tp ∗
          (spec.post args (readCallConvRets cc rb') ∨ₛ spec.post args (readCallConvRets cc rb'))))
      (by sep_perm) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepOr_elim (Entails.refl _) (Entails.refl _)))))

/-- `CallConvPreserved cc` cyclic total-correctness soundness certificate (`tpidr`-free),
    preserving every location in `cc.preservedLocs` (e.g. `outlineAtomicCallConv 1..3`). -/
@[expose] def Arm64CcLowerSoundTermNoTpidrWith (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (entry : BitVec 64) (ctx : SepProp)
    (envCtx : Arm64EnvCtx) (cc : CallConv Arm64Loc) (stackNeed : Nat)
    (abPred : (AllocaId → BitVec 64) → Prop) (fn : V4Fn) : Prop :=
  ∀ (rb : MachineRegs) (cap : Nat) (post tailPost : List Val → SepProp),
    rb.sp.toNat % 16 = 0 → stackNeed ≤ cap →
    ∃ ab : AllocaId → BitVec 64,
      abPred ab ∧
      Reaches onExit entry
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (allocaRes fn.allocas ab -∗
            wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
              (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
              (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
              (fun out _ => onExit out) (readCallConvArgs cc rb)))
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CallConvPreserved cc rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb')))

/-- `CallConvPreserved cc` cyclic total-correctness soundness certificate (`tpidr`-free). -/
@[expose] def Arm64CcLowerSoundTermNoTpidr (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (entry : BitVec 64) (ctx : SepProp)
    (envCtx : Arm64EnvCtx) (cc : CallConv Arm64Loc) (stackNeed : Nat) (fn : V4Fn) : Prop :=
  ∀ (rb : MachineRegs) (cap : Nat) (post tailPost : List Val → SepProp),
    rb.sp.toNat % 16 = 0 → stackNeed ≤ cap →
    ∃ ab : AllocaId → BitVec 64,
      Reaches onExit entry
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (allocaRes fn.allocas ab -∗
            wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
              (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
              (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
              (fun out _ => onExit out) (readCallConvArgs cc rb)))
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CallConvPreserved cc rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb')))

/-- `CallConvPreserved cc` cyclic total-correctness soundness certificate threading `tpidrOwn`. -/
@[expose] def Arm64CcLowerSoundTermTpidrWith (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (entry : BitVec 64) (ctx : SepProp)
    (envCtx : Arm64EnvCtx) (cc : CallConv Arm64Loc) (stackNeed : Nat)
    (abPred : (AllocaId → BitVec 64) → Prop) (fn : V4Fn) : Prop :=
  ∀ (tp : BitVec 64) (rb : MachineRegs) (cap : Nat) (post tailPost : List Val → SepProp),
    rb.sp.toNat % 16 = 0 → stackNeed ≤ cap →
    ∃ ab : AllocaId → BitVec 64,
      abPred ab ∧
      Reaches onExit entry
        ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (allocaRes fn.allocas ab -∗
            wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
              (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
              (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
              (fun out _ => onExit out) (readCallConvArgs cc rb))) ∗
          tpidrOwn .discarded tp)
        (fun pc' => (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CallConvPreserved cc rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∗
          tpidrOwn .discarded tp)

/-- `CallConvPreserved cc` cyclic total-correctness soundness certificate threading `tpidrOwn`. -/
@[expose] def Arm64CcLowerSoundTermTpidr (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (entry : BitVec 64) (ctx : SepProp)
    (envCtx : Arm64EnvCtx) (cc : CallConv Arm64Loc) (stackNeed : Nat) (fn : V4Fn) : Prop :=
  ∀ (tp : BitVec 64) (rb : MachineRegs) (cap : Nat) (post tailPost : List Val → SepProp),
    rb.sp.toNat % 16 = 0 → stackNeed ≤ cap →
    ∃ ab : AllocaId → BitVec 64,
      Reaches onExit entry
        ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (allocaRes fn.allocas ab -∗
            wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
              (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
              (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
              (fun out _ => onExit out) (readCallConvArgs cc rb))) ∗
          tpidrOwn .discarded tp)
        (fun pc' => (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CallConvPreserved cc rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∗
          tpidrOwn .discarded tp)

theorem Arm64CcLowerSoundTermNoTpidrWith.forget
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (h : Arm64CcLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed abPred fn) :
    Arm64CcLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed fn := by
  intro rb cap post tailPost hsp hcap
  obtain ⟨ab, _, hR⟩ := h rb cap post tailPost hsp hcap
  exact ⟨ab, hR⟩

theorem Arm64CcLowerSoundTermTpidrWith.forget
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (h : Arm64CcLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed abPred fn) :
    Arm64CcLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed fn := by
  intro tp rb cap post tailPost hsp hcap
  obtain ⟨ab, _, hR⟩ := h tp rb cap post tailPost hsp hcap
  exact ⟨ab, hR⟩

/-- Lift `wpFnTerm` + `Arm64CcLowerSoundTermNoTpidrWith` directly into `Arm64CcCallOk` with ZERO
    `tpidrOwn` and ZERO `SepNoTpidr` instances. -/
theorem arm64CcCallOk_of_ccLowerSoundTermNoTpidrWith
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn} {spec : V4CallSpec SepProp}
    (hLower : Arm64CcLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    Arm64CcCallOk onExit entry ctx cc stackNeed spec := by
  intro rb cap hsp hcap
  let args := readCallConvArgs cc rb
  obtain ⟨ab, hAb, hReach⟩ := hLower rb cap (spec.post args) (spec.post args) hsp hcap
  refine Reaches.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepImp_intro (hWp args ab hAb)))))
    (fun pc' => sepConj_mono_right _ (sepExists_elim fun rb' => ?_)) hReach
  refine Entails.trans ?_ (sepExists_intro _ rb')
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepOr_elim (Entails.refl _) (Entails.refl _))))

/-- Lift `wpFnTerm` + `Arm64CcLowerSoundTermNoTpidr` directly into `Arm64CcCallOk`. -/
theorem arm64CcCallOk_of_ccLowerSoundTermNoTpidr
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {fn : V4Fn} {spec : V4CallSpec SepProp}
    (hLower : Arm64CcLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    Arm64CcCallOk onExit entry ctx cc stackNeed spec :=
  arm64CcCallOk_of_ccLowerSoundTermNoTpidrWith (abPred := fun _ => True)
    (fun rb cap post tailPost hsp hcap =>
      let ⟨ab, hR⟩ := hLower rb cap post tailPost hsp hcap
      ⟨ab, trivial, hR⟩)
    (fun args ab _ => hWp args ab)

/-- True iff byte offset `off` falls inside a live (non-dead) block of `hints`. -/
@[expose] def isLiveAtomOffset (hints : Arm64AtomHints) (off : Nat) : Prop :=
  ∃ b ∈ hints.blocks, b.dead = false ∧ b.off ≤ off ∧ off < b.off + b.insnsLen * 4

/-- Persistent bundle asserting that every range-extension veneer referenced by `atom`'s call/jump
    relocations inside live (non-dead) blocks of `hints` under `pl` is 4-byte aligned and loaded in
    executable memory. Relocations inside `dead := true` blocks need no veneer proof. -/
@[expose] def AtomLiveVeneersLoaded (atom : CodeAtom) (hints : Arm64AtomHints)
    (pl : LinkPlacement) : SepProp :=
  □ (∀ₛ (r : RelocSite) (v : BitVec 64),
    ⌜r ∈ atom.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
     isLiveAtomOffset hints r.offset ∧
     pl.veneerAt atom.id r.offset = some v⌝ -∗
    (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)))

instance instSepPersistentAtomLiveVeneersLoaded (atom : CodeAtom) (hints : Arm64AtomHints)
    (pl : LinkPlacement) : SepPersistent (AtomLiveVeneersLoaded atom hints pl) := by
  unfold AtomLiveVeneersLoaded; infer_instance

/-- Weakening from full `AtomVeneersLoaded` to live-block-only `AtomLiveVeneersLoaded`. -/
theorem atomLiveVeneersLoaded_of_atomVeneersLoaded {atom : CodeAtom} {hints : Arm64AtomHints}
    {pl : LinkPlacement} :
    AtomVeneersLoaded atom pl ⊢ AtomLiveVeneersLoaded atom hints pl := by
  unfold AtomVeneersLoaded AtomLiveVeneersLoaded
  refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_)
  refine pure_sepConj_elim_right fun ⟨hMem, hKind, _, hVen⟩ => ?_
  have h1 : (∀ₛ (r0 : RelocSite) (v0 : BitVec 64),
      ⌜r0 ∈ atom.relocs ∧ (r0.kind = .call26 ∨ r0.kind = .jump26) ∧
       pl.veneerAt atom.id r0.offset = some v0⌝ -∗
      (⌜v0.toNat % 4 = 0⌝ ∗ VeneerLoaded v0 (pl.resolveTarget r0.target r0.addend))) ⊢
      (⌜r ∈ atom.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
       pl.veneerAt atom.id r.offset = some v⌝ -∗
      (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend))) :=
    Entails.trans (sepForall_elim _ r) (sepForall_elim _ v)
  exact Entails.trans h1 (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Entails.trans (sepConj_mono_right _ (pure_intro ⟨hMem, hKind, hVen⟩)) (sepImp_mp _ _)))

/-- Discharge `AtomLiveVeneersLoaded` from per-live-relocation `veneerAt = none` facts. -/
theorem atomLiveVeneersLoaded_of_relocs {atom : CodeAtom} {hints : Arm64AtomHints}
    {pl : LinkPlacement}
    (hno : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      isLiveAtomOffset hints r.offset → pl.veneerAt atom.id r.offset = none) :
    emp ⊢ AtomLiveVeneersLoaded atom hints pl := by
  unfold AtomLiveVeneersLoaded
  refine Entails.trans (SepPersistent.persistent (P := emp)) (pers_mono ?_)
  refine sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_
  refine pure_sepConj_elim_right fun ⟨hMem, hKind, hLive, hVen⟩ => ?_
  rw [hno r hMem hKind hLive] at hVen; cases hVen

/-- Discharge `AtomLiveVeneersLoaded` for any non-veneer placement (`veneerAt = none`). -/
theorem atomLiveVeneersLoaded_of_noVeneers {atom : CodeAtom} {hints : Arm64AtomHints}
    {pl : LinkPlacement} (hno : ∀ off, pl.veneerAt atom.id off = none) :
    emp ⊢ AtomLiveVeneersLoaded atom hints pl :=
  atomLiveVeneersLoaded_of_relocs fun r _ _ _ => hno r.offset

/-- Transport `FnSpecAt` across `pl.callTargetAddend` using live-only `AtomLiveVeneersLoaded`. -/
theorem atomLiveVeneersLoaded_callTargetAddend {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {atom : CodeAtom} {hints : Arm64AtomHints} {pl : LinkPlacement} {r : RelocSite}
    {spec : CallSpec} (hmem : r ∈ atom.relocs) (hkind : r.kind = .call26 ∨ r.kind = .jump26)
    (hlive : isLiveAtomOffset hints r.offset) :
    (AtomLiveVeneersLoaded atom hints pl ∗ FnSpecAt onExit (pl.resolveTarget r.target r.addend) spec) ⊢
      FnSpecAt onExit (pl.callTargetAddend atom.id r.offset r.target r.addend) spec := by
  unfold LinkPlacement.callTargetAddend
  cases hven : pl.veneerAt atom.id r.offset with
  | none =>
      simp only [Option.getD_none]
      exact sepConj_elim_right _ _
  | some v =>
      simp only [Option.getD_some]
      have hGet : AtomLiveVeneersLoaded atom hints pl ⊢
          (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)) := by
        unfold AtomLiveVeneersLoaded
        refine Entails.trans (pers_elim _) ?_
        refine Entails.trans (Entails.trans (sepForall_elim _ r) (sepForall_elim _ v)) ?_
        exact Entails.trans (Entails.of_eq (sepConj_emp _).symm)
          (Entails.trans (sepConj_mono_right _ (pure_intro ⟨hmem, hkind, hlive, hven⟩))
            (sepImp_mp _ _))
      refine Entails.trans (sepConj_mono_left _ hGet) ?_
      refine Entails.trans (Q := ⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend) ∗
        FnSpecAt onExit (pl.resolveTarget r.target r.addend) spec) (by sep_perm) veneerLoaded_fnSpecAt

/-- Transport `UnwindFnSpecAt` across `pl.callTargetAddend` using live-only `AtomLiveVeneersLoaded`. -/
theorem atomLiveVeneersLoaded_unwindCallTargetAddend {env : UnwindEnv}
    {atom : CodeAtom} {hints : Arm64AtomHints} {pl : LinkPlacement} {r : RelocSite}
    {spec : CallSpec} (hmem : r ∈ atom.relocs) (hkind : r.kind = .call26 ∨ r.kind = .jump26)
    (hlive : isLiveAtomOffset hints r.offset) :
    (AtomLiveVeneersLoaded atom hints pl ∗ UnwindFnSpecAt env (pl.resolveTarget r.target r.addend) spec) ⊢
      UnwindFnSpecAt env (pl.callTargetAddend atom.id r.offset r.target r.addend) spec := by
  unfold LinkPlacement.callTargetAddend
  cases hven : pl.veneerAt atom.id r.offset with
  | none =>
      simp only [Option.getD_none]
      exact sepConj_elim_right _ _
  | some v =>
      simp only [Option.getD_some]
      have hGet : AtomLiveVeneersLoaded atom hints pl ⊢
          (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)) := by
        unfold AtomLiveVeneersLoaded
        refine Entails.trans (pers_elim _) ?_
        refine Entails.trans (Entails.trans (sepForall_elim _ r) (sepForall_elim _ v)) ?_
        exact Entails.trans (Entails.of_eq (sepConj_emp _).symm)
          (Entails.trans (sepConj_mono_right _ (pure_intro ⟨hmem, hkind, hlive, hven⟩))
            (sepImp_mp _ _))
      refine Entails.trans (sepConj_mono_left _ hGet) ?_
      refine Entails.trans (Q := ⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend) ∗
        UnwindFnSpecAt env (pl.resolveTarget r.target r.addend) spec) (by sep_perm) veneerLoaded_unwindFnSpecAt

/-- Callee unwind postcondition wrapper for V4 functions: reduces definitionally to `onUnwind`
    when `allocas = []`, and carries the caller's `allocaRes allocas ab` back across non-local
    unwind so the caller's stack frame can be reclaimed into `StackBelow rb.sp cap`. -/
@[expose, reducible] def v4CallUnwind (allocas : List AllocaSlot) (ab : AllocaId → BitVec 64)
    (onUnwind : BitVec 64 → SepProp) : BitVec 64 → SepProp :=
  match allocas with
  | [] => onUnwind
  | _ :: _ => fun pc' => allocaRes allocas ab ∗ onUnwind pc'

/-- `v4CallUnwind allocas ab onUnwind pc'` is always equal to `allocaRes allocas ab ∗ onUnwind pc'`. -/
theorem v4CallUnwind_eq (allocas : List AllocaSlot) (ab : AllocaId → BitVec 64)
    (onUnwind : BitVec 64 → SepProp) (pc' : BitVec 64) :
    v4CallUnwind allocas ab onUnwind pc' = (allocaRes allocas ab ∗ onUnwind pc') := by
  cases allocas <;> simp [v4CallUnwind, allocaRes, allocaResAux, emp_sepConj]

/-- Lift any register-only `UnwindFnSpecAt` (`V4CallSpec.toCallSpec sig spec`) to
    `V4CallSpec.toCallSpecAtSp sig callerSp spec` by dropping the `rb.sp = callerSp` guard. -/
theorem UnwindFnSpecAt.toCallSpecAtSp_of_toCallSpec {env : UnwindEnv}
    {entry : BitVec 64} {sig : CallSig} {callerSp : BitVec 64} {spec : V4CallSpec SepProp} :
    UnwindFnSpecAt env entry (V4CallSpec.toCallSpec sig spec) ⊢
      UnwindFnSpecAt env entry (V4CallSpec.toCallSpecAtSp sig callerSp spec) := by
  apply unwindFnSpecAt_of_unwindAbiCallOk
  have hAbi := unwindFnSpecAt_iff_unwindAbiCallOk.mp
    (Entails.refl (UnwindFnSpecAt env entry (V4CallSpec.toCallSpec sig spec)))
  intro rb cap hsp hcap
  have hR := hAbi rb cap hsp hcap
  dsimp only [CallSpec.toAbiSpec, V4CallSpec.toCallSpec, V4CallSpec.toCallSpecAtSp,
    CallSig.withSp_stackNeed, CallSig.withSp_flavor, CallSig.withSp_readRets] at hR ⊢
  simp only [CallSig.withSp_readArgs_take]
  exact Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_elim_right _ _)))) hR

/-- Lift a register-only `FnSpecAt` (`V4CallSpec.toCallSpec sig spec`) to the indirect-call
    shape (`toCallSpec` for tail `BR`, `toCallSpecAtSp` for non-tail `BLR`). -/
theorem FnSpecAt.toCallSpec_ind_of_toCallSpec {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {sig : CallSig} {callerSp : BitVec 64} {spec : V4CallSpec SepProp}
    {isTail : Bool} :
    FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) ⊢
      FnSpecAt onExit entry
        (if isTail then V4CallSpec.toCallSpec sig spec
         else V4CallSpec.toCallSpecAtSp sig callerSp spec) := by
  cases isTail
  · exact FnSpecAt.toCallSpecAtSp_of_toCallSpec
  · exact Entails.rfl

/-- Lift a register-only `UnwindFnSpecAt` (`V4CallSpec.toCallSpec sig spec`) to the indirect-call
    shape (`toCallSpec` for tail `BR`, `toCallSpecAtSp` for non-tail `BLR`). -/
theorem UnwindFnSpecAt.toCallSpec_ind_of_toCallSpec {env : UnwindEnv}
    {entry : BitVec 64} {sig : CallSig} {callerSp : BitVec 64} {spec : V4CallSpec SepProp}
    {isTail : Bool} :
    UnwindFnSpecAt env entry (V4CallSpec.toCallSpec sig spec) ⊢
      UnwindFnSpecAt env entry
        (if isTail then V4CallSpec.toCallSpec sig spec
         else V4CallSpec.toCallSpecAtSp sig callerSp spec) := by
  cases isTail
  · exact UnwindFnSpecAt.toCallSpecAtSp_of_toCallSpec
  · exact Entails.rfl

/-- Go AArch64 `ABIInternal` call contract with Go's `-8(sp)` frame-pointer red zone:
    for any 16-byte aligned `rb.sp ≥ 8` and `cap ≥ spec.stackNeed`, execution uses only
    `StackBelow (rb.sp - 8#64) cap`, leaving the caller's saved `x29` slot `[rb.sp - 8, rb.sp)`
    framed and untouched across the call. -/
@[expose] def GoAbiCallOk (onExit : AsmCore.Process.ProcessOutcome → Prop) (entry : BitVec 64)
    (ctx : SepProp) (spec : AbiSpec) : Prop :=
  ∀ (rb : MachineRegs) (cap : Nat),
    rb.sp.toNat % 16 = 0 →
    8 ≤ rb.sp.toNat →
    spec.stackNeed ≤ cap →
    Reaches onExit entry
      (ctx ∗ regsOwn rb ∗ StackBelow (rb.sp - 8#64) cap ∗ spec.pre rb)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreservedFor .goInternal rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow (rb.sp - 8#64) cap ∗ spec.post rb rb')

/-- Lift a `GoAbiCallOk` contract (`stackNeed` bytes below `sp - 8`) to a standard top-level
    `AbiCallOk ... .goInternal` contract (`stackNeed + 8` bytes below `sp`) by framing the top
    8-byte red-zone slot `[rb.sp - 8, rb.sp)`. -/
theorem abiCallOk_of_goAbiCallOk {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {spec : AbiSpec}
    (hok : GoAbiCallOk onExit entry ctx spec) :
    AbiCallOk onExit entry ctx { spec with stackNeed := spec.stackNeed + 8 } .goInternal := by
  rw [AbiCallOk.def_iff]
  intro rb cap hSpAl hCap
  dsimp only at hCap
  have h8LeCap : 8 ≤ cap := by omega
  have hPre : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb) ⊢
      (⌜8 ≤ rb.sp.toNat⌝ ∗
        ((ctx ∗ regsOwn rb ∗ StackBelow (rb.sp - 8#64) (cap - 8) ∗ spec.pre rb) ∗
          ptsToUninit (rb.sp - 8#64) 8)) := by
    refine Entails.trans (Q := StackBelow rb.sp cap ∗ (ctx ∗ regsOwn rb ∗ spec.pre rb)) (by sep_perm) ?_
    refine Entails.trans (sepConj_mono_left _ (stackBelow_alloc h8LeCap)) ?_
    sep_perm
  refine Reaches.mono_pre hPre (Reaches.pure_left fun h8LeSp => ?_)
  have hInner := hok rb (cap - 8) hSpAl h8LeSp (by omega)
  refine Reaches.mono_post (fun pc' => ?_) (Reaches.frame (R := ptsToUninit (rb.sp - 8#64) 8) hInner)
  have hFree : (StackBelow (rb.sp - 8#64) (cap - 8) ∗ ptsToUninit (rb.sp - 8#64) 8) =
      StackBelow rb.sp cap := by
    have hCapEq : cap - 8 + 8 = cap := by omega
    simpa [hCapEq] using stackBelow_free_uninit (sp := rb.sp) (rem := cap - 8) (frame := 8) h8LeSp
  refine Entails.trans (Q := ⌜pc' = rb.x30⌝ ∗ ((∃ₛ rb', ⌜CalleeSavedPreservedFor .goInternal rb rb'⌝ ∗
      regsOwn rb' ∗ StackBelow (rb.sp - 8#64) (cap - 8) ∗ spec.post rb rb') ∗
      ptsToUninit (rb.sp - 8#64) 8)) (by sep_perm) ?_
  refine sepConj_mono_right _ ?_
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')
  refine Entails.trans (Q := ⌜CalleeSavedPreservedFor .goInternal rb rb'⌝ ∗ regsOwn rb' ∗
      (StackBelow (rb.sp - 8#64) (cap - 8) ∗ ptsToUninit (rb.sp - 8#64) 8) ∗ spec.post rb rb')
    (by sep_perm) ?_
  rw [hFree]; exact Entails.rfl

/-- Any zero-stack `.goInternal` `AbiCallOk` (such as a frameless Go leaf) immediately satisfies
    `GoAbiCallOk` by framing `StackBelow (rb.sp - 8#64) cap`. -/
theorem goAbiCallOk_of_abiCallOk_zero {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {spec : AbiSpec}
    (hZero : spec.stackNeed = 0)
    (hok : AbiCallOk onExit entry ctx spec .goInternal) :
    GoAbiCallOk onExit entry ctx spec := by
  intro rb cap hSpAl _ _
  have hInner := (AbiCallOk.def_iff.mp hok) rb 0 hSpAl (by omega)
  simp only [stackBelow_zero] at hInner
  refine Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (Reaches.frame (R := StackBelow (rb.sp - 8#64) cap) hInner)
  refine Entails.trans (Q := ⌜pc' = rb.x30⌝ ∗ ((∃ₛ rb', ⌜CalleeSavedPreservedFor .goInternal rb rb'⌝ ∗
      regsOwn rb' ∗ emp ∗ spec.post rb rb') ∗ StackBelow (rb.sp - 8#64) cap)) (by sep_perm) ?_
  refine sepConj_mono_right _ ?_
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')
  sep_perm

/-- Any zero-stack `.goInternal` `FnSpecAt` immediately satisfies `GoAbiCallOk`. -/
theorem goAbiCallOk_of_fnSpecAt_zero {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {spec : CallSpec}
    (hFlav : spec.sig.flavor = .goInternal) (hZero : spec.sig.stackNeed = 0)
    (hFn : ctx ⊢ FnSpecAt onExit entry spec) :
    GoAbiCallOk onExit entry ctx spec.toAbiSpec := by
  have hAbi := abiCallOk_of_fnSpecAt hFn
  rw [hFlav] at hAbi
  exact goAbiCallOk_of_abiCallOk_zero (by simpa [CallSpec.toAbiSpec] using hZero) hAbi

/-- Pin a V4 `V4CallSpec` to a specific call-site stack pointer `callerSp` inside a V1 `AbiSpec`
    (the `AbiSpec` counterpart to `V4CallSpec.toCallSpecAtSp`). -/
@[expose] def V4CallSpec.toAbiSpecAtSp (cc : CallConv Arm64Loc) (stackNeed : Nat)
    (callerSp : BitVec 64) (spec : V4CallSpec SepProp) : AbiSpec where
  stackNeed := stackNeed
  pre       := fun rb => ⌜rb.sp = callerSp⌝ ∗ spec.pre (readCallConvArgs cc rb)
  post      := fun rb rb' => spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb')

/-- Lift a stack-pointer-independent `GoAbiCallOk` to `V4CallSpec.toAbiSpecAtSp`. -/
theorem goAbiCallOk_toAbiSpecAtSp_of_toAbiSpec {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry callerSp : BitVec 64} {ctx : SepProp} {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {spec : V4CallSpec SepProp}
    (hok : GoAbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec)) :
    GoAbiCallOk onExit entry ctx (V4CallSpec.toAbiSpecAtSp cc stackNeed callerSp spec) := by
  intro rb cap hSpAl h8Le hCap
  have hInner := hok rb cap hSpAl h8Le hCap
  refine Reaches.mono_pre ?_ hInner
  dsimp only [V4CallSpec.toAbiSpecAtSp, V4CallSpec.toAbiSpec]
  refine Entails.trans (Q := ⌜rb.sp = callerSp⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow (rb.sp - 8#64) cap ∗
    spec.pre (readCallConvArgs cc rb))) (by sep_perm) ?_
  exact sepConj_elim_right _ _

/-- Specialize an entry-`sp`-parameterized `GoAbiCallOk` (`toAbiSpecWithSp`) to
    `V4CallSpec.toAbiSpecAtSp` at `callerSp`. -/
theorem goAbiCallOk_toAbiSpecAtSp_of_withSp {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry callerSp : BitVec 64} {ctx : SepProp} {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {spec : BitVec 64 → V4CallSpec SepProp}
    (hok : GoAbiCallOk onExit entry ctx (V4CallSpec.toAbiSpecWithSp cc stackNeed spec)) :
    GoAbiCallOk onExit entry ctx (V4CallSpec.toAbiSpecAtSp cc stackNeed callerSp (spec callerSp)) := by
  intro rb cap hSpAl h8Le hCap
  dsimp only [V4CallSpec.toAbiSpecAtSp]
  refine Reaches.mono_pre (P' := ⌜rb.sp = callerSp⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow (rb.sp - 8#64) cap ∗
      (spec callerSp).pre (readCallConvArgs cc rb))) (by sep_perm) ?_
  refine Reaches.pure_left fun hEq => ?_
  subst hEq
  exact hok rb cap hSpAl h8Le hCap

/-- `V4CallSpec.toAbiSpec` satisfies `FrameX16` whenever `x16` is not an argument location. -/
theorem V4CallSpec.toAbiSpec_frameX16 {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {spec : V4CallSpec SepProp}
    (hNoArg16 : (cc.argLocs.any fun l => arm64LocEq l Arm64Loc.x16) = false) :
    (V4CallSpec.toAbiSpec cc stackNeed spec).FrameX16 := by
  have hRead : ∀ (locs : List Arm64Loc) (rb : MachineRegs) (w : BitVec 64),
      (locs.any fun l => arm64LocEq l Arm64Loc.x16) = false →
      locs.map (Arm64Loc.readMachineRegs { rb with x16 := w }) =
        locs.map (Arm64Loc.readMachineRegs rb) := by
    intro locs rb w hNo
    induction locs with
    | nil => rfl
    | cons l rest ih =>
        simp only [List.any_cons, Bool.or_eq_false_iff] at hNo
        simp only [List.map_cons, ih hNo.2]
        congr 1
        cases l with
        | x n =>
            have hne : n.val ≠ 16 := by
              intro heq
              have hEq : arm64LocEq (Arm64Loc.x n) Arm64Loc.x16 = true := by
                rcases n with ⟨v, hv⟩; subst heq; rfl
              rw [hEq] at hNo; cases hNo.1
            rcases n with ⟨v, hv⟩
            have hReadGpr : ({ rb with x16 := w }).readGpr (BitVec.ofNat 5 v) = rb.readGpr (BitVec.ofNat 5 v) := by
              match v, hv with
              | 16, _ => exact absurd rfl hne
              | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
              | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 17, _ | 18, _ | 19, _
              | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ | 26, _ | 27, _ | 28, _
              | 29, _ | 30, _ => rfl
              | _ + 31, hv => omega
            simp only [Arm64Loc.readMachineRegs, hReadGpr]
        | v _ | sp | flagN | flagZ | flagC | flagV => rfl
  refine ⟨fun rb w => ?_, fun rb rb' w => ?_⟩
  · simp only [V4CallSpec.toAbiSpec, readCallConvArgs, hRead cc.argLocs rb w hNoArg16]
  · simp only [V4CallSpec.toAbiSpec, readCallConvArgs, hRead cc.argLocs rb w hNoArg16]

/-- `V4CallSpec.toAbiSpecAtSp` satisfies `FrameX16` whenever `x16` is not an argument location. -/
theorem V4CallSpec.toAbiSpecAtSp_frameX16 {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {callerSp : BitVec 64} {spec : V4CallSpec SepProp}
    (hNoArg16 : (cc.argLocs.any fun l => arm64LocEq l Arm64Loc.x16) = false) :
    (V4CallSpec.toAbiSpecAtSp cc stackNeed callerSp spec).FrameX16 := by
  have hBase := V4CallSpec.toAbiSpec_frameX16 (stackNeed := stackNeed) (spec := spec) hNoArg16
  refine ⟨fun rb w => ?_, fun rb rb' w => ?_⟩
  · have hPre := hBase.1 rb w
    simp only [V4CallSpec.toAbiSpecAtSp, V4CallSpec.toAbiSpec] at hPre ⊢
    rw [hPre]
  · exact hBase.2 rb rb' w

/-- Transport `GoAbiCallOk` across `pl.callTargetAddend` using live-only `AtomLiveVeneersLoaded`. -/
theorem atomLiveVeneersLoaded_callTargetAddend_go {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {atom : CodeAtom} {hints : Arm64AtomHints} {pl : LinkPlacement} {r : RelocSite}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hVen : ctx ⊢ AtomLiveVeneersLoaded atom hints pl)
    (hmem : r ∈ atom.relocs) (hkind : r.kind = .call26 ∨ r.kind = .jump26)
    (hlive : isLiveAtomOffset hints r.offset)
    (hx16 : spec.FrameX16)
    (hok : GoAbiCallOk onExit (pl.resolveTarget r.target r.addend) ctx spec) :
    GoAbiCallOk onExit (pl.callTargetAddend atom.id r.offset r.target r.addend) ctx spec := by
  unfold LinkPlacement.callTargetAddend
  cases hven : pl.veneerAt atom.id r.offset with
  | none =>
      simp only [Option.getD_none]
      exact hok
  | some v =>
      simp only [Option.getD_some]
      have hGet : ctx ⊢ (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)) := by
        refine Entails.trans hVen ?_
        unfold AtomLiveVeneersLoaded
        refine Entails.trans (pers_elim _) ?_
        refine Entails.trans (Entails.trans (sepForall_elim _ r) (sepForall_elim _ v)) ?_
        exact Entails.trans (Entails.of_eq (sepConj_emp _).symm)
          (Entails.trans (sepConj_mono_right _ (pure_intro ⟨hmem, hkind, hlive, hven⟩))
            (sepImp_mp _ _))
      intro rb cap hSpAl h8Le hCap
      have hExtract : (ctx ∗ regsOwn rb ∗ StackBelow (rb.sp - 8#64) cap ∗ spec.pre rb) ⊢
          (⌜v.toNat % 4 = 0⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow (rb.sp - 8#64) cap ∗ spec.pre rb)) := by
        refine Entails.trans (sepConj_mono_left _ (Entails.trans (Entails.of_eq (pers_dup ctx))
          (sepConj_mono_left _ (Entails.trans hGet (sepConj_elim_left _ _))))) (by sep_perm)
      refine Reaches.mono_pre hExtract (Reaches.pure_left fun hVAl => ?_)
      let spec' : AbiSpec :=
        { stackNeed := 0
          pre := fun rb0 => ⌜8 ≤ rb0.sp.toNat⌝ ∗ StackBelow (rb0.sp - 8#64) cap ∗ spec.pre rb0
          post := fun rb0 rb1 => StackBelow (rb0.sp - 8#64) cap ∗ spec.post rb0 rb1 }
      have hX16' : spec'.FrameX16 := by
        refine ⟨fun rb0 w => ?_, fun rb0 rb1 w => ?_⟩
        · dsimp only [spec']; rw [hx16.1]
        · dsimp only [spec']; rw [hx16.2]
      have hAbi0 : AbiCallOk onExit (pl.resolveTarget r.target r.addend) ctx spec' .goInternal := by
        rw [AbiCallOk.def_iff]
        intro rb0 cap0 hSp0 _
        refine Reaches.mono_pre
          (P' := ⌜8 ≤ rb0.sp.toNat⌝ ∗
            ((ctx ∗ regsOwn rb0 ∗ StackBelow (rb0.sp - 8#64) cap ∗ spec.pre rb0) ∗
              StackBelow rb0.sp cap0))
          (by dsimp only [spec']; sep_perm)
          (Reaches.pure_left fun h80 => ?_)
        have hInner := hok rb0 cap hSp0 h80 hCap
        refine Reaches.mono_post (fun pc' => ?_) (Reaches.frame (R := StackBelow rb0.sp cap0) hInner)
        refine Entails.trans (Q := ⌜pc' = rb0.x30⌝ ∗ ((∃ₛ rb', ⌜CalleeSavedPreservedFor .goInternal rb0 rb'⌝ ∗
            regsOwn rb' ∗ StackBelow (rb0.sp - 8#64) cap ∗ spec.post rb0 rb') ∗ StackBelow rb0.sp cap0))
          (by sep_perm) (sepConj_mono_right _ ?_)
        rw [sepExists_sepConj_left]
        refine sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')
        dsimp only [spec']; sep_perm
      have hVenOnly : ctx ⊢ VeneerLoaded v (pl.resolveTarget r.target r.addend) :=
        Entails.trans hGet (sepConj_elim_right _ _)
      have hVenOk := veneerLoaded_abiCallOk hVenOnly hX16' hAbi0 hVAl
      have hRun := (AbiCallOk.def_iff.mp hVenOk) rb 0 hSpAl (Nat.le_refl 0)
      simp only [stackBelow_zero, spec'] at hRun
      refine Reaches.conseq ?_ (fun pc' => ?_) hRun
      · refine Entails.trans
          (Q := ctx ∗ regsOwn rb ∗ emp ∗ (⌜8 ≤ rb.sp.toNat⌝ ∗ StackBelow (rb.sp - 8#64) cap ∗ spec.pre rb))
          ?_ Entails.rfl
        refine Entails.trans (Q := (ctx ∗ regsOwn rb ∗ StackBelow (rb.sp - 8#64) cap ∗ spec.pre rb) ∗ ⌜8 ≤ rb.sp.toNat⌝)
          (Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_mono_right _ (pure_intro h8Le))) (by sep_perm)
      · refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
        sep_perm

/-- Transport `GoAbiCallOk` across `pl.callTargetAddend` using full `AtomVeneersLoaded`. -/
theorem atomVeneersLoaded_callTargetAddend_go {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {atom : CodeAtom} {hints : Arm64AtomHints} {pl : LinkPlacement} {r : RelocSite}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hmem : r ∈ atom.relocs) (hkind : r.kind = .call26 ∨ r.kind = .jump26)
    (hlive : isLiveAtomOffset hints r.offset)
    (hx16 : spec.FrameX16)
    (hok : GoAbiCallOk onExit (pl.resolveTarget r.target r.addend) ctx spec) :
    GoAbiCallOk onExit (pl.callTargetAddend atom.id r.offset r.target r.addend) ctx spec :=
  atomLiveVeneersLoaded_callTargetAddend_go
    (Entails.trans hVen atomLiveVeneersLoaded_of_atomVeneersLoaded) hmem hkind hlive hx16 hok

/-- Cyclic total-correctness soundness certificate for Go AArch64 `ABIInternal` functions using the
    `-8(sp)` frame-pointer red zone (no `tpidrOwn`): assumes `StackBelow (rb.sp - 8#64) cap` with
    `8 ≤ rb.sp.toNat` and `stackNeed ≤ cap`. -/
@[expose] def Arm64GoAbiLowerSoundTermNoTpidrWith (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (entry : BitVec 64) (ctx : SepProp)
    (envCtx : Arm64EnvCtx) (cc : CallConv Arm64Loc) (stackNeed : Nat)
    (abPred : (AllocaId → BitVec 64) → Prop) (fn : V4Fn) : Prop :=
  ∀ (tp : BitVec 64) (rb : MachineRegs)
    (cap : Nat) (post tailPost : List Val → SepProp),
    rb.sp.toNat % 16 = 0 → 8 ≤ rb.sp.toNat → stackNeed ≤ cap →
    ∃ ab : AllocaId → BitVec 64,
      abPred ab ∧
      Reaches onExit entry
        (ctx ∗ regsOwn rb ∗ StackBelow (rb.sp - 8#64) cap ∗
          (allocaRes fn.allocas ab -∗
            uninitBupd arm64V4Arch.logic
              (wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
                (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                (fun out _ => onExit out) (readCallConvArgs cc rb))))
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor .goInternal rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow (rb.sp - 8#64) cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb')))

/-- Un-layouted cyclic total-correctness soundness certificate for Go AArch64 `ABIInternal`
    `-8(sp)` red-zone functions (no `tpidrOwn`). -/
@[expose] def Arm64GoAbiLowerSoundTermNoTpidr (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (entry : BitVec 64) (ctx : SepProp)
    (envCtx : Arm64EnvCtx) (cc : CallConv Arm64Loc) (stackNeed : Nat) (fn : V4Fn) : Prop :=
  Arm64GoAbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed (fun _ => True) fn

/-- Cyclic total-correctness soundness certificate for Go AArch64 `ABIInternal` functions using the
    `-8(sp)` frame-pointer red zone with `tpidrOwn .discarded tp`. -/
@[expose] def Arm64GoAbiLowerSoundTermTpidrWith (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (entry : BitVec 64) (ctx : SepProp)
    (envCtx : Arm64EnvCtx) (cc : CallConv Arm64Loc) (stackNeed : Nat)
    (abPred : (AllocaId → BitVec 64) → Prop) (fn : V4Fn) : Prop :=
  ∀ (tp : BitVec 64) (rb : MachineRegs)
    (cap : Nat) (post tailPost : List Val → SepProp),
    rb.sp.toNat % 16 = 0 → 8 ≤ rb.sp.toNat → stackNeed ≤ cap →
    ∃ ab : AllocaId → BitVec 64,
      abPred ab ∧
      Reaches onExit entry
        (ctx ∗ regsOwn rb ∗ StackBelow (rb.sp - 8#64) cap ∗ tpidrOwn .discarded tp ∗
          (allocaRes fn.allocas ab -∗
            uninitBupd arm64V4Arch.logic
              (wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
                (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                (fun out _ => onExit out) (readCallConvArgs cc rb))))
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor .goInternal rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow (rb.sp - 8#64) cap ∗ tpidrOwn .discarded tp ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb')))

/-- Un-layouted cyclic total-correctness soundness certificate for Go AArch64 `ABIInternal`
    `-8(sp)` red-zone functions with `tpidrOwn .discarded tp`. -/
@[expose] def Arm64GoAbiLowerSoundTermTpidr (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (entry : BitVec 64) (ctx : SepProp)
    (envCtx : Arm64EnvCtx) (cc : CallConv Arm64Loc) (stackNeed : Nat) (fn : V4Fn) : Prop :=
  Arm64GoAbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed (fun _ => True) fn

/-- Entry-`sp`-pinned cyclic total-correctness soundness certificate for Go AArch64 `ABIInternal`
    `-8(sp)` red-zone functions (no `tpidrOwn`), exposing `abPred rb.sp ab` and `envCtx ab`
    (for incoming caller stack arguments or Go caller-frame spills at `[rb.sp + off ..)`). -/
@[expose] def Arm64GoAbiLowerSoundTermNoTpidrWithAtSp
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (entry : BitVec 64) (ctx : SepProp)
    (envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx) (cc : CallConv Arm64Loc)
    (stackNeed : Nat) (abPred : BitVec 64 → (AllocaId → BitVec 64) → Prop) (fn : V4Fn) : Prop :=
  ∀ (tp : BitVec 64) (rb : MachineRegs)
    (cap : Nat) (post tailPost : List Val → SepProp),
    rb.sp.toNat % 16 = 0 → 8 ≤ rb.sp.toNat → stackNeed ≤ cap →
    ∃ ab : AllocaId → BitVec 64,
      abPred rb.sp ab ∧
      Reaches onExit entry
        (ctx ∗ regsOwn rb ∗ StackBelow (rb.sp - 8#64) cap ∗
          (allocaRes fn.allocas ab -∗
            uninitBupd arm64V4Arch.logic
              (wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fn ab
                (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                (fun out _ => onExit out) (readCallConvArgs cc rb))))
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor .goInternal rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow (rb.sp - 8#64) cap ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb')))

/-- Forget the pure layout predicate from `Arm64GoAbiLowerSoundTermNoTpidrWith`. -/
theorem Arm64GoAbiLowerSoundTermNoTpidrWith.forget
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (h : Arm64GoAbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed abPred fn) :
    Arm64GoAbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed fn := by
  intro tp rb cap post tailPost hSpAl h8Le hCap
  obtain ⟨ab, _, hReach⟩ := h tp rb cap post tailPost hSpAl h8Le hCap
  exact ⟨ab, trivial, hReach⟩

/-- Forget the pure layout predicate from `Arm64GoAbiLowerSoundTermTpidrWith`. -/
theorem Arm64GoAbiLowerSoundTermTpidrWith.forget
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (h : Arm64GoAbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed abPred fn) :
    Arm64GoAbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed fn := by
  intro tp rb cap post tailPost hSpAl h8Le hCap
  obtain ⟨ab, _, hReach⟩ := h tp rb cap post tailPost hSpAl h8Le hCap
  exact ⟨ab, trivial, hReach⟩

/-- Weaken `Arm64GoAbiLowerSoundTermNoTpidrWith` to `Arm64GoAbiLowerSoundTermTpidrWith` by framing
    `tpidrOwn .discarded tp`. -/
theorem Arm64GoAbiLowerSoundTermNoTpidrWith.to_tpidr
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (h : Arm64GoAbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed abPred fn) :
    Arm64GoAbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed abPred fn := by
  intro tp rb cap post tailPost hSpAl h8Le hCap
  obtain ⟨ab, hAb, hReach⟩ := h tp rb cap post tailPost hSpAl h8Le hCap
  refine ⟨ab, hAb, Reaches.conseq (by sep_perm) (fun pc' => ?_)
    (Reaches.frame (R := tpidrOwn .discarded tp) hReach)⟩
  refine Entails.trans (Q := ⌜pc' = rb.x30⌝ ∗ ((∃ₛ rb', ⌜CalleeSavedPreservedFor .goInternal rb rb'⌝ ∗
      regsOwn rb' ∗ StackBelow (rb.sp - 8#64) cap ∗
      (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∗
      tpidrOwn .discarded tp)) (by sep_perm) (sepConj_mono_right _ ?_)
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')
  sep_perm

/-- Forget `rb.sp` from `Arm64GoAbiLowerSoundTermNoTpidrWithAtSp` (when `envCtx` is constant). -/
theorem Arm64GoAbiLowerSoundTermNoTpidrWithAtSp.toWith
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {abPred : BitVec 64 → (AllocaId → BitVec 64) → Prop}
    {abPred' : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (hWeaken : ∀ sp0 ab, abPred sp0 ab → abPred' ab)
    (h : Arm64GoAbiLowerSoundTermNoTpidrWithAtSp onExit entry ctx (fun _ => envCtx) cc stackNeed abPred fn) :
    Arm64GoAbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed abPred' fn := by
  intro tp rb cap post tailPost hSpAl h8Le hCap
  obtain ⟨ab, hAb, hReach⟩ := h tp rb cap post tailPost hSpAl h8Le hCap
  exact ⟨ab, hWeaken rb.sp ab hAb, hReach⟩

/-- Lift `Arm64GoAbiLowerSoundTermNoTpidrWith` (`stackNeed` below `sp - 8`) to standard top-level
    `Arm64AbiLowerSoundTermNoTpidrWith ... (stackNeed + 8) .goInternal`. -/
theorem Arm64GoAbiLowerSoundTermNoTpidrWith.toNoTpidrWith
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    (h : Arm64GoAbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed abPred fn) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc (stackNeed + 8) .goInternal abPred fn := by
  intro tp rb cap post tailPost hSpAl hCap
  have h8LeCap : 8 ≤ cap := by omega
  by_cases h8LeSp : 8 ≤ rb.sp.toNat
  · obtain ⟨ab, hAb, hReach⟩ := h tp rb (cap - 8) post tailPost hSpAl h8LeSp (by omega)
    refine ⟨ab, hAb, ?_⟩
    have hFree : (StackBelow (rb.sp - 8#64) (cap - 8) ∗ ptsToUninit (rb.sp - 8#64) 8) =
        StackBelow rb.sp cap := by
      have hCapEq : cap - 8 + 8 = cap := by omega
      simpa [hCapEq] using stackBelow_free_uninit (sp := rb.sp) (rem := cap - 8) (frame := 8) h8LeSp
    refine Reaches.conseq ?_ (fun pc' => ?_) (Reaches.frame (R := ptsToUninit (rb.sp - 8#64) 8) hReach)
    · rw [← hFree]; sep_perm
    · refine Entails.trans (Q := ⌜pc' = rb.x30⌝ ∗ ((∃ₛ rb', ⌜CalleeSavedPreservedFor .goInternal rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow (rb.sp - 8#64) (cap - 8) ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb'))) ∗
          ptsToUninit (rb.sp - 8#64) 8)) (by sep_perm) (sepConj_mono_right _ ?_)
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')
      refine Entails.trans (Q := ⌜CalleeSavedPreservedFor .goInternal rb rb'⌝ ∗ regsOwn rb' ∗
          (StackBelow (rb.sp - 8#64) (cap - 8) ∗ ptsToUninit (rb.sp - 8#64) 8) ∗
          (post (readCallConvRets cc rb') ∨ₛ tailPost (readCallConvRets cc rb')))
        (by sep_perm) ?_
      rw [hFree]; exact Entails.rfl
  · obtain ⟨ab, hAb, _⟩ := h tp { rb with sp := 16#64 } (cap - 8) post tailPost
      (by change (16#64 : BitVec 64).toNat % 16 = 0; decide)
      (by change 8 ≤ (16#64 : BitVec 64).toNat; decide) (by omega)
    refine ⟨ab, hAb, ?_⟩
    refine Reaches.mono_pre (P' := StackBelow rb.sp cap ∗ (ctx ∗ regsOwn rb ∗
        (allocaRes fn.allocas ab -∗
          uninitBupd arm64V4Arch.logic
            (wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
              (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
              (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
              (fun out _ => onExit out) (readCallConvArgs cc rb))))) (by sep_perm) ?_
    refine Reaches.mono_pre (sepConj_mono_left _ (stackBelow_alloc h8LeCap)) ?_
    refine Reaches.mono_pre (P' := ⌜8 ≤ rb.sp.toNat⌝ ∗
        ((StackBelow (rb.sp - 8#64) (cap - 8) ∗ ptsToUninit (rb.sp - 8#64) 8) ∗
          (ctx ∗ regsOwn rb ∗
            (allocaRes fn.allocas ab -∗
              uninitBupd arm64V4Arch.logic
                (wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
                  (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
                  (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets))
                  (fun out _ => onExit out) (readCallConvArgs cc rb)))))) (by sep_perm)
      (Reaches.pure_left fun hGe => absurd hGe h8LeSp)

/-- Compose an `.erased` cyclic `FnRefinesTerm` L2 pass with `Arm64GoAbiLowerSoundTermNoTpidrWith`. -/
theorem Arm64GoAbiLowerSoundTermNoTpidrWith.of_refines
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx ctxRef : SepProp}
    [SepPersistent ctx] {hPers : arm64V4Arch.logic.Persistent ctxRef}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {abPred : (AllocaId → BitVec 64) → Prop} {fnHi fnLo : V4Fn}
    (hAlloc : fnHi.allocas = fnLo.allocas) (hCtx : ctx ⊢ ctxRef)
    (hRef : FnRefinesTerm arm64V4Arch .erased ctxRef hPers fnHi fnLo)
    (hLower : Arm64GoAbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed abPred fnLo) :
    Arm64GoAbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed abPred fnHi := by
  intro tp rb cap post tailPost hSpAl h8Le hCap
  obtain ⟨ab, hAb, hReach⟩ := hLower tp rb cap post tailPost hSpAl h8Le hCap
  refine ⟨ab, hAb, Reaches.mono_pre ?_ hReach⟩
  have hStep : (□ ctxRef ∗ wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fnHi ab
      (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
      (fun rets => |==> (allocaRes fnLo.allocas ab ∗ tailPost rets))
      (fun out _ => onExit out) (readCallConvArgs cc rb)) ⊢
      wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fnLo ab
        (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
        (fun rets => |==> (allocaRes fnLo.allocas ab ∗ tailPost rets))
        (fun out _ => onExit out) (readCallConvArgs cc rb) :=
    hRef envCtx { tlsBase := tp } ab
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
  refine Entails.trans (sepConj_mono_left _ hDup)
    (Entails.trans (by sep_perm)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hWand))))

/-- Compose an `.erased` cyclic `FnRefinesTerm` L2 pass with `Arm64GoAbiLowerSoundTermNoTpidr`. -/
theorem Arm64GoAbiLowerSoundTermNoTpidr.of_refines
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx ctxRef : SepProp}
    [SepPersistent ctx] {hPers : arm64V4Arch.logic.Persistent ctxRef}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {fnHi fnLo : V4Fn}
    (hAlloc : fnHi.allocas = fnLo.allocas) (hCtx : ctx ⊢ ctxRef)
    (hRef : FnRefinesTerm arm64V4Arch .erased ctxRef hPers fnHi fnLo)
    (hLower : Arm64GoAbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed fnLo) :
    Arm64GoAbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed fnHi :=
  Arm64GoAbiLowerSoundTermNoTpidrWith.of_refines hAlloc hCtx hRef hLower

/-- Compose an `.erased` cyclic `FnRefinesTerm` L2 pass with `Arm64GoAbiLowerSoundTermTpidrWith`. -/
theorem Arm64GoAbiLowerSoundTermTpidrWith.of_refines
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx ctxRef : SepProp}
    [SepPersistent ctx] {hPers : arm64V4Arch.logic.Persistent ctxRef}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {abPred : (AllocaId → BitVec 64) → Prop} {fnHi fnLo : V4Fn}
    (hAlloc : fnHi.allocas = fnLo.allocas) (hCtx : ctx ⊢ ctxRef)
    (hRef : FnRefinesTerm arm64V4Arch .erased ctxRef hPers fnHi fnLo)
    (hLower : Arm64GoAbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed abPred fnLo) :
    Arm64GoAbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed abPred fnHi := by
  intro tp rb cap post tailPost hSpAl h8Le hCap
  obtain ⟨ab, hAb, hReach⟩ := hLower tp rb cap post tailPost hSpAl h8Le hCap
  refine ⟨ab, hAb, Reaches.mono_pre ?_ hReach⟩
  have hStep : (□ ctxRef ∗ wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fnHi ab
      (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
      (fun rets => |==> (allocaRes fnLo.allocas ab ∗ tailPost rets))
      (fun out _ => onExit out) (readCallConvArgs cc rb)) ⊢
      wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fnLo ab
        (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
        (fun rets => |==> (allocaRes fnLo.allocas ab ∗ tailPost rets))
        (fun out _ => onExit out) (readCallConvArgs cc rb) :=
    hRef envCtx { tlsBase := tp } ab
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
  refine Entails.trans (sepConj_mono_left _ hDup)
    (Entails.trans (by sep_perm)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hWand)))))

/-- Compose an `.erased` cyclic `FnRefinesTerm` L2 pass with `Arm64GoAbiLowerSoundTermTpidr`. -/
theorem Arm64GoAbiLowerSoundTermTpidr.of_refines
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx ctxRef : SepProp}
    [SepPersistent ctx] {hPers : arm64V4Arch.logic.Persistent ctxRef}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {fnHi fnLo : V4Fn}
    (hAlloc : fnHi.allocas = fnLo.allocas) (hCtx : ctx ⊢ ctxRef)
    (hRef : FnRefinesTerm arm64V4Arch .erased ctxRef hPers fnHi fnLo)
    (hLower : Arm64GoAbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed fnLo) :
    Arm64GoAbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed fnHi :=
  Arm64GoAbiLowerSoundTermTpidrWith.of_refines hAlloc hCtx hRef hLower

/-- Compose an `.erased` cyclic `FnRefinesTerm` L2 pass with
    `Arm64GoAbiLowerSoundTermNoTpidrWithAtSp`. -/
theorem Arm64GoAbiLowerSoundTermNoTpidrWithAtSp.of_refines
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx ctxRef : SepProp}
    [SepPersistent ctx] {hPers : arm64V4Arch.logic.Persistent ctxRef}
    {envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {abPred : BitVec 64 → (AllocaId → BitVec 64) → Prop} {fnHi fnLo : V4Fn}
    (hAlloc : fnHi.allocas = fnLo.allocas) (hCtx : ctx ⊢ ctxRef)
    (hRef : FnRefinesTerm arm64V4Arch .erased ctxRef hPers fnHi fnLo)
    (hLower : Arm64GoAbiLowerSoundTermNoTpidrWithAtSp onExit entry ctx envCtx cc stackNeed abPred fnLo) :
    Arm64GoAbiLowerSoundTermNoTpidrWithAtSp onExit entry ctx envCtx cc stackNeed abPred fnHi := by
  intro tp rb cap post tailPost hSpAl h8Le hCap
  obtain ⟨ab, hAb, hReach⟩ := hLower tp rb cap post tailPost hSpAl h8Le hCap
  refine ⟨ab, hAb, Reaches.mono_pre ?_ hReach⟩
  have hStep : (□ ctxRef ∗ wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fnHi ab
      (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
      (fun rets => |==> (allocaRes fnLo.allocas ab ∗ tailPost rets))
      (fun out _ => onExit out) (readCallConvArgs cc rb)) ⊢
      wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fnLo ab
        (fun rets => |==> (allocaRes fnLo.allocas ab ∗ post rets))
        (fun rets => |==> (allocaRes fnLo.allocas ab ∗ tailPost rets))
        (fun out _ => onExit out) (readCallConvArgs cc rb) :=
    hRef (envCtx ab) { tlsBase := tp } ab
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

/-- Lift `wpFnTerm` + `Arm64GoAbiLowerSoundTermNoTpidrWith` directly into `GoAbiCallOk`
    (with ZERO `tpidrOwn` obligations and exact `-8(sp)` red-zone stack framing). -/
theorem goAbiCallOk_of_goLowerSoundTermNoTpidrWith {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc}
    {stackNeed : Nat} {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : V4CallSpec SepProp}
    (hLower : Arm64GoAbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    GoAbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) := by
  intro rb cap hSpAl h8Le hCap
  dsimp only [V4CallSpec.toAbiSpec] at hCap ⊢
  let args := readCallConvArgs cc rb
  obtain ⟨ab, hAb, hReach⟩ := hLower 0#64 rb cap (spec.post args) (spec.post args) hSpAl h8Le hCap
  refine Reaches.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepImp_intro (Entails.trans (hWp args ab hAb) (uninitBupd_intro arm64V4Arch.logic _))))))
    (fun pc' => sepConj_mono_right _ (sepExists_elim fun rb' => ?_)) hReach
  refine Entails.trans ?_ (sepExists_intro _ rb')
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepOr_elim (Entails.refl _) (Entails.refl _))))

/-- Lift `wpFnTerm` + `Arm64GoAbiLowerSoundTermNoTpidrWithAtSp` directly into `GoAbiCallOk`
    for an entry-`sp`-parameterized `V4CallSpec` (`spec rb.sp`). -/
theorem goAbiCallOk_of_goLowerSoundTermNoTpidrWithAtSp
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp}
    {envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx} {cc : CallConv Arm64Loc}
    {stackNeed : Nat} {abPred : BitVec 64 → (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : BitVec 64 → V4CallSpec SepProp}
    (hLower : Arm64GoAbiLowerSoundTermNoTpidrWithAtSp onExit entry ctx envCtx cc stackNeed abPred fn)
    (hWp : ∀ (sp0 : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      abPred sp0 ab →
      ((spec sp0).pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ (spec sp0).post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ (spec sp0).post args rets))
          (fun out _ => onExit out) args) :
    GoAbiCallOk onExit entry ctx (V4CallSpec.toAbiSpecWithSp cc stackNeed spec) := by
  intro rb cap hSpAl h8Le hCap
  dsimp only [V4CallSpec.toAbiSpecWithSp] at hCap ⊢
  let args := readCallConvArgs cc rb
  obtain ⟨ab, hAb, hReach⟩ :=
    hLower 0#64 rb cap ((spec rb.sp).post args) ((spec rb.sp).post args) hSpAl h8Le hCap
  refine Reaches.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepImp_intro (Entails.trans (hWp rb.sp args ab hAb) (uninitBupd_intro arm64V4Arch.logic _))))))
    (fun pc' => sepConj_mono_right _ (sepExists_elim fun rb' => ?_)) hReach
  refine Entails.trans ?_ (sepExists_intro _ rb')
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepOr_elim (Entails.refl _) (Entails.refl _))))

end -- public section

end ProofLib.Arm64.V4
