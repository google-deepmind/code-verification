/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.MuslRust.Proofs.Contracts
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.Effects.Hoare

/-!
# ProofLib V5 Helpers for `VerifiedLibraries.MuslRust` (`VerifiedLibraries.MuslRust.Proofs.V4.V5Helpers`)

- **Layer / Role**: Untrusted internal proof infrastructure (`Role::Proof`, `0 TCB`).
- **Purpose**: Supplements `ProofLib.Arm64.V5` (`MidProg` / `wpProgCall` / `Arm64Bridge`) with
  `VerifiedLibraries.MuslRust`-specific erased-mode helpers:
  1. `errnoOwn_dup_tpidr`, `reaches_intro_effErased`, `effStep_erased_any`, `sepNoTpidr_ptsToU*`,
  2. `fnSpecAt_of_abiCallOk_v4` and `MidProg` / `Arm64ProgLinkedTpidr` entry bridges
     (`abiCallOk_of_wpProgCall_withTpidr_pred`, `abiCallOk_of_wpProgCall_withTpidr_eff`,
     `abiCallOk_of_wpProgCall_tpidr_eff`, `abiCallOk_of_wpProgCall_exclFuel_tpidr`,
     `abiCallOk_of_singleMidFn_*_abiSpec`),
  3. Direct `midArch arm64V4Arch Φ` op steppers (`wpMidOps_assert`, `wpMidOps_rmwAtm_or_w32`,
     `ptsTo_encodeLE_w*`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.V4

open Arm64 Arm64.Process
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.Effects
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust

private theorem reaches_of_machCallWp_aux {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {flavor : AbiFlavor}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc}
    {sig : CallSig} {k : List Val → SepProp} {rb : MachineRegs} {cap : Nat}
    (hLookup : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : stackOf sym ≤ cap) :
    Reaches onExit (ext.symAddr sym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        machCallWp onExit ctx ext stackOf flavor sym ccId (readCallConvArgs cc rb) k)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗ k (readCallConvRets cc rb')) := by
  unfold machCallWp
  have hPull : ∀ (Φ : SepProp → Prop),
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ∃ₛ P_pre : SepProp, ⌜Φ P_pre⌝ ∗ P_pre) ⊢
      (∃ₛ P_pre : SepProp, ⌜Φ P_pre⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ P_pre)) := fun Φ => by
    rw [← sepConj_assoc, ← sepConj_assoc, sepConj_comm _ (sepExists _), sepExists_sepConj_left]
    refine sepExists_elim fun P_pre => Entails.trans ?_ (sepExists_intro _ P_pre); sep_perm
  exact Reaches.mono_pre (hPull _)
    (Reaches.exists_left fun _ => Reaches.pure_left fun hR => hR cc sig hLookup hSig rb cap hsp hcap rfl)

private theorem sepConj_sepExists_pull_aux {α : Type _} (P : SepProp) (Q : α → SepProp) :
    (P ∗ ∃ₛ x, Q x) ⊢ ∃ₛ x, P ∗ Q x := by
  rw [sepConj_comm, sepExists_sepConj_left]
  exact sepExists_mono fun _ => by sep_perm

public section

/-! ## 1. `SepNoTpidr`, `ErrnoOwn`, & `effErased` Utilities -/

instance sepNoTpidr_ptsToU8 (a : BitVec 64) (dq : Dfrac) (v : BitVec 8) :
    SepNoTpidr (ptsToU8 a dq v) := by
  unfold ptsToU8; infer_instance

instance sepNoTpidr_ptsToU16 (a : BitVec 64) (dq : Dfrac) (v : BitVec 16) :
    SepNoTpidr (ptsToU16 a dq v) := by
  unfold ptsToU16; infer_instance

instance sepNoTpidr_ptsToU32 (a : BitVec 64) (dq : Dfrac) (v : BitVec 32) :
    SepNoTpidr (ptsToU32 a dq v) := by
  unfold ptsToU32; infer_instance

instance sepNoTpidr_ptsToU64 (a : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    SepNoTpidr (ptsToU64 a dq v) := by
  unfold ptsToU64; infer_instance

/-- Duplicate the persistent `tpidrOwn .discarded tp` token inside `ErrnoOwn` while keeping
    `ErrnoOwn` intact. -/
theorem errnoOwn_dup_tpidr :
    ErrnoOwn ⊢ ∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗ ErrnoOwn := by
  unfold ErrnoOwn
  apply sepExists_elim; intro tp
  apply sepExists_elim; intro errnoVal
  refine Entails.trans ?_ (sepExists_intro _ tp)
  have hDup : tpidrOwn .discarded tp ⊢ tpidrOwn .discarded tp ∗ tpidrOwn .discarded tp :=
    Entails.of_eq (pers_dup (tpidrOwn .discarded tp))
  refine Entails.trans (sepConj_mono_left _ hDup) ?_
  refine Entails.trans
    (Q := tpidrOwn .discarded tp ∗ (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full errnoVal))
    (by sep_perm) ?_
  refine sepConj_mono_right _ (Entails.trans ?_ (sepExists_intro _ tp))
  refine Entails.trans ?_ (sepExists_intro _ errnoVal)
  exact Entails.refl _

/-- Any effect list satisfies erased `EffStep`. -/
theorem effStep_erased_any :
    EffStep (fun _ => True) (fun _ => True) id
      (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ emp ∗ memCreditsUnbounded)
      (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ emp ∗ memCreditsUnbounded) :=
  EffStep.ofChannels .ignored .ignored .ignored .any .unbounded

/-- Introduce persistent `effErased` into any `Reaches` goal at zero precondition cost. -/
theorem reaches_intro_effErased {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (effErased ∗ P) post) :
    Reaches onExit pc P post := by
  rw [Reaches.iff_execAt] at h ⊢
  refine Entails.trans (Q := effErased -∗ ExecAt onExit pc) ?_ effErased_elim_execAt
  exact sepImp_intro (Entails.trans (by sep_perm) h)

/-- Lift an `AbiCallOk` contract into `FnSpecAt` for any compatible `V4CallSpec`. -/
theorem fnSpecAt_of_abiCallOk_v4 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {sig : CallSig}
    {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hSig : callConvToCallSig? cc stackNeed .sysv = some sig)
    (hFlav : sig.flavor = .sysv)
    (hStack : abiSpec.stackNeed ≤ stackNeed)
    (hPre : ∀ rb : MachineRegs, v4Spec.pre (readCallConvArgs cc rb) ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs,
      abiSpec.post rb rb' ⊢ v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb'))
    (hOk : AbiCallOk onExit entry ctx abiSpec) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig v4Spec) := by
  apply fnSpecAt_of_abiCallOk
  rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
  change AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed v4Spec) sig.flavor
  rw [hFlav]
  exact AbiCallOk.conseq hStack hPre hPost hOk

theorem ptsTo_encodeLE_w8 (a : BitVec 64) (dq : Dfrac) (v : BitVec 8) :
    ptsTo a dq (Val.encodeLE .w8 (.int .w8 v)) = ptsToU8 a dq v := rfl
theorem ptsTo_encodeLE_w16 (a : BitVec 64) (dq : Dfrac) (v : BitVec 16) :
    ptsTo a dq (Val.encodeLE .w16 (.int .w16 v)) = ptsToU16 a dq v := rfl
theorem ptsTo_encodeLE_w32 (a : BitVec 64) (dq : Dfrac) (v : BitVec 32) :
    ptsTo a dq (Val.encodeLE .w32 (.int .w32 v)) = ptsToU32 a dq v := rfl
theorem ptsTo_encodeLE_w64 (a : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsTo a dq (Val.encodeLE .w64 (.int .w64 v)) = ptsToU64 a dq v := rfl

/-! ## 2. `MidProg` / `Arm64ProgLinkedTpidr` Entry Bridges -/

/-- Export `AbiCallOk` from `wpProgCall` + `Arm64ProgLinkedTpidr` when `spec.pre` carries its own
    persistent `tpidrOwn .discarded tp` (e.g. via `ErrnoOwn`, without `SepNoTpidr`). -/
theorem abiCallOk_of_wpProgCall_withTpidr_pred
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {P : MidProg} {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {flavor : AbiFlavor}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig}
    {spec : V4CallSpec SepProp}
    (hLinked : Arm64ProgLinkedTpidr onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hPreTp : ∀ args, spec.pre args ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ spec.pre args)
    (hWp : ∀ (tp : BitVec 64) (args : List Val), (ctx ∗ spec.pre args) ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    AbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf sym) spec) flavor := by
  rw [AbiCallOk.def_iff]; intro rb cap hsp hcap; dsimp only [V4CallSpec.toAbiSpec]
  have hPull : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre (readCallConvArgs cc rb)) ⊢
        ∃ₛ tp : BitVec 64, (ctx ∗ tpidrOwn .discarded tp) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (ctx ∗ spec.pre (readCallConvArgs cc rb)) := by
    refine Entails.trans
      (sepConj_mono (Entails.of_eq (pers_dup ctx))
        (sepConj_mono_right _ (sepConj_mono_right _ (hPreTp _)))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_sepExists_pull_aux _ _))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_sepExists_pull_aux _ _)) ?_
    exact Entails.trans (sepConj_sepExists_pull_aux _ _) (sepExists_mono fun _ => by sep_perm)
  refine Reaches.mono_pre hPull (Reaches.exists_left fun tp => ?_)
  exact Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (Entails.trans (hWp tp _) (prog_link_sound_tpidr hLinked sym ccId _ _)))))
    (reaches_of_machCallWp_aux hLookup hSig hsp hcap)

/-- Export `AbiCallOk` from `wpProgCall` + `Arm64ProgLinkedTpidr` exposing `effErased` when
    `spec` is `SepNoTpidr`. -/
theorem abiCallOk_of_wpProgCall_tpidr_eff
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx] [SepNoTpidrOwn ctx]
    {P : MidProg} {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {flavor : AbiFlavor}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig}
    {spec : V4CallSpec SepProp}
    [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hLinked : Arm64ProgLinkedTpidr onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hWp : ∀ (tp : BitVec 64) (args : List Val), (effErased ∗ ctx ∗ spec.pre args) ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    AbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf sym) spec) flavor := by
  rw [AbiCallOk.def_iff]; intro rb cap hsp hcap; dsimp only [V4CallSpec.toAbiSpec]
  refine reaches_intro_effErased ?_
  refine reaches_elim_tpidr_discarded fun tp => ?_
  have hDup : ctx ⊢ ctx ∗ ctx := Entails.of_eq (pers_dup ctx)
  have hTpDup : tpidrOwn .discarded tp ⊢ tpidrOwn .discarded tp ∗ tpidrOwn .discarded tp :=
    Entails.of_eq (pers_dup (tpidrOwn .discarded tp))
  have hMach := Entails.trans (hWp tp (readCallConvArgs cc rb))
    (prog_link_sound_tpidr hLinked sym ccId (readCallConvArgs cc rb) (spec.post (readCallConvArgs cc rb)))
  have hFramed := Reaches.frame (tpidrOwn .discarded tp)
    (reaches_of_machCallWp_aux (onExit := onExit) (ctx := ctx ∗ tpidrOwn .discarded tp)
      (k := spec.post (readCallConvArgs cc rb)) hLookup hSig hsp hcap)
  refine Reaches.mono_pre ?_ hFramed
  refine Entails.trans (sepConj_mono (sepConj_mono_right _ (sepConj_mono_left _ hDup)) hTpDup) ?_
  refine Entails.trans (by sep_perm :
      (effErased ∗ (ctx ∗ ctx) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre (readCallConvArgs cc rb)) ∗
        (tpidrOwn .discarded tp ∗ tpidrOwn .discarded tp) ⊢
      ((ctx ∗ tpidrOwn .discarded tp) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (effErased ∗ ctx ∗ spec.pre (readCallConvArgs cc rb))) ∗ tpidrOwn .discarded tp) ?_
  exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hMach)))

/-- Export `AbiCallOk` from `wpProgCall` + `Arm64ProgLinkedTpidr` exposing `effErased` when
    `spec.pre` carries its own persistent `tpidrOwn .discarded tp`. -/
theorem abiCallOk_of_wpProgCall_withTpidr_eff
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {P : MidProg} {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {flavor : AbiFlavor}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig}
    {spec : V4CallSpec SepProp}
    (hLinked : Arm64ProgLinkedTpidr onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hPreTp : ∀ args, spec.pre args ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ spec.pre args)
    (hWp : ∀ (tp : BitVec 64) (args : List Val), (effErased ∗ ctx ∗ spec.pre args) ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    AbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf sym) spec) flavor := by
  rw [AbiCallOk.def_iff]; intro rb cap hsp hcap; dsimp only [V4CallSpec.toAbiSpec]
  refine reaches_intro_effErased ?_
  have hPull : (effErased ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre (readCallConvArgs cc rb)) ⊢
        ∃ₛ tp : BitVec 64, (ctx ∗ tpidrOwn .discarded tp) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (effErased ∗ ctx ∗ spec.pre (readCallConvArgs cc rb)) := by
    refine Entails.trans
      (sepConj_mono_right _ (sepConj_mono (Entails.of_eq (pers_dup ctx))
        (sepConj_mono_right _ (sepConj_mono_right _ (hPreTp _))))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_sepExists_pull_aux _ _)))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_sepExists_pull_aux _ _))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_sepExists_pull_aux _ _)) ?_
    exact Entails.trans (sepConj_sepExists_pull_aux _ _) (sepExists_mono fun _ => by sep_perm)
  refine Reaches.mono_pre hPull (Reaches.exists_left fun tp => ?_)
  exact Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (Entails.trans (hWp tp _) (prog_link_sound_tpidr hLinked sym ccId _ _)))))
    (reaches_of_machCallWp_aux hLookup hSig hsp hcap)

/-- Export `AbiCallOk` from `wpProgCall` + `Arm64ProgLinkedTpidr` with `exclFuel` introduced via
    `Reaches.intro_exclFuel` (for LL/SC retry loops). -/
theorem abiCallOk_of_wpProgCall_exclFuel_withTpidr_pred
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {P : MidProg} {ext : Arm64EnvCtx} {stackOf : SymId → Nat} {flavor : AbiFlavor}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig}
    {spec : V4CallSpec SepProp}
    (hLinked : Arm64ProgLinkedTpidr onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hPreTp : ∀ args, spec.pre args ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ spec.pre args)
    (hWp : ∀ (fuel : Nat) (tp : BitVec 64) (args : List Val), (exclFuel fuel ∗ ctx ∗ spec.pre args) ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    AbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf sym) spec) flavor := by
  rw [AbiCallOk.def_iff]; intro rb cap hsp hcap; dsimp only [V4CallSpec.toAbiSpec]
  refine Reaches.intro_exclFuel fun fuel => ?_
  have hPull : (exclFuel fuel ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre (readCallConvArgs cc rb)) ⊢
        ∃ₛ tp : BitVec 64, (ctx ∗ tpidrOwn .discarded tp) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (exclFuel fuel ∗ ctx ∗ spec.pre (readCallConvArgs cc rb)) := by
    refine Entails.trans
      (sepConj_mono_right _ (sepConj_mono (Entails.of_eq (pers_dup ctx))
        (sepConj_mono_right _ (sepConj_mono_right _ (hPreTp _))))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_sepExists_pull_aux _ _)))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_sepExists_pull_aux _ _))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_sepExists_pull_aux _ _)) ?_
    exact Entails.trans (sepConj_sepExists_pull_aux _ _) (sepExists_mono fun _ => by sep_perm)
  refine Reaches.mono_pre hPull (Reaches.exists_left fun tp => ?_)
  exact Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (Entails.trans (hWp fuel tp _) (prog_link_sound_tpidr hLinked sym ccId _ _)))))
    (reaches_of_machCallWp_aux hLookup hSig hsp hcap)

/-! ## 3. `midArch arm64V4Arch Φ` Op Steppers (`assert`, `rmwAtm`) -/

section MidArchSteppers

variable {Φ : CallHandler SepProp} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
  {ab : AllocaId → BitVec 64}
  {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
  {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}

/-- Step an `.assert` op in `midArch arm64V4Arch Φ`. -/
theorem wpMidOps_assert {condVar : VarId}
    (hCond : (envGet env condVar).asBool = true)
    (hCont : P ⊢ wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit (.assert condVar :: rest) env k := by
  have heq := wpOp_assert_true_eq (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit condVar env
    (fun env' => wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest env' k) hCond
  change P ⊢ wpOp (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit (.assert condVar) env
    (fun env' => wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest env' k)
  exact heq.symm ▸ hCont

/-- Step a 32-bit atomic RMW (`Op.rmwAtm .or .w32 ord`) over `ptsToU32 addr .full oldV`
    in `midArch arm64V4Arch Φ`. -/
theorem wpMidOps_rmwAtm_or_w32 {ord : AtomOrd} {addrVar valVar : VarId}
    {addr : BitVec 64} {oldV maskV : BitVec 32}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hVal : envGet env valVar = .int .w32 maskV)
    (hCont : (ptsToU32 addr .full (oldV ||| maskV) ∗ P) ⊢
      wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest (.int .w32 oldV :: env) k) :
    (ptsToU32 addr .full oldV ∗ P) ⊢
      wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit
        (.rmwAtm .or .w32 ord addrVar valVar :: rest) env k := by
  change (ptsToU32 addr .full oldV ∗ P) ⊢
    wpOp (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit (.rmwAtm .or .w32 ord addrVar valVar) env
      (fun env' => wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest env' k)
  rw [wpOp_rmwAtm_erased_eq (midArch arm64V4Arch Φ) envCtx cfg ab onExit .or .w32 ord addrVar valVar env _]
  dsimp only [midArch, arm64V4Arch, arm64EmitLeak, MemW.bytes]
  rw [hAddr]
  change (ptsTo addr .full (leBytes32 oldV) ∗ P) ⊢
    ∃ₛ bs : List (BitVec 8), ⌜bs.length = 4⌝ ∗ ptsTo addr .full bs ∗
      (ptsTo addr .full (Val.encodeLE .w32 (evalRmwVal .or .w32 (Val.decodeLE .w32 bs) (envGet env valVar))) -∗
        wpOps (midArch arm64V4Arch Φ) .erased envCtx cfg ab onExit rest (Val.decodeLE .w32 bs :: env) k)
  refine Entails.trans ?_ (sepExists_intro _ (leBytes32 oldV))
  refine pure_sepConj_intro_left (AtomSep.Pure.leBytes32_length oldV) ?_
  refine sepConj_mono_right _ (sepImp_intro ?_)
  have hDec : Val.decodeLE .w32 (leBytes32 oldV) = .int .w32 oldV :=
    Val.decodeLE_encodeLE .w32 (v := .int .w32 oldV) rfl
  have hEval : evalRmwVal .or .w32 (Val.decodeLE .w32 (leBytes32 oldV)) (envGet env valVar) =
      .int .w32 (oldV ||| maskV) := by
    rw [hDec, hVal]; rfl
  rw [hEval, hDec]
  change (P ∗ ptsToU32 addr .full (oldV ||| maskV)) ⊢ _
  exact Entails.trans (by sep_perm) hCont

end MidArchSteppers

end

end VerifiedLibraries.MuslRust.V4
