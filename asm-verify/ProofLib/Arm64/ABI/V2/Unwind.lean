/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2.Contract
public import ProofLib.Arm64.ABI.V2.FnSpecAt
public import ProofLib.Arm64.IPM.Arm64
public import ProofLib.Arm64.Core.ObjUnit
import ProofLib.Core.Pure.Bytes

/-!
# Unwind-Aware Persistent Function Contracts (`ProofLib.ABI.V2.Unwind`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Design**:
  - `UnwindEnv` bundles the ambient process-exit predicate `onExit` together with the
    non-local unwind postcondition `onUnwind : BitVec 64 → SepProp` (used for `setjmp`/`longjmp`,
    C++ exception unwinding, and Rust panic unwinding).
  - `UnwindFnSpecAt env entry spec : SepProp` is a first-class `[SepPersistent]` separation-logic
    proposition extending `FnSpecAt` with a second postcondition disjunct
    `StackBelow rb.sp cap ∗ env.onUnwind pc'` for non-local control transfers that preserve the
    caller's unused stack slice.
  - Exact bijection with `UnwindAbiCallOk` (`unwindFnSpecAt_iff_unwindAbiCallOk`) provides smooth
    interop with V1-style `Reaches` proofs and exact-stack callee reductions
    (`UnwindAbiCallOk.of_exact_stack`), while `UnwindFnSpecAt.of_fnSpecAt` lifts any ordinary
    non-unwinding `FnSpecAt` contract in one step.
  - Linker range-extension veneers transport `UnwindFnSpecAt` transparently via
    `veneerLoaded_unwindFnSpecAt` and `atomVeneersLoaded_unwindCallTargetAddend`.
-/

public section

set_option autoImplicit false

namespace AtomSep.ABI.V2

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.IPM AtomSep.ObjLink

/-! ## 1. Unwind Environment, `UnwindFnSpecAt`, `UnwindSymFnSpec`, & `UnwindAbiCallOk` -/

/-- Ambient execution and non-local unwind environment shared across unwind-aware contracts.
    - `onExit` constrains process-terminating syscalls (as in `FnSpecAt`).
    - `onUnwind pc'` describes the separation-logic state at a non-local unwind landing site `pc'`
      (with the caller's `StackBelow rb.sp cap` already preserved alongside it). -/
structure UnwindEnv where
  onExit   : ProcessOutcome → Prop
  onUnwind : BitVec 64 → SepProp

/-- First-class persistent unwind-aware AAPCS64 function specification at address `entry`.
    Execution from `entry` either returns normally to `rb.x30` satisfying `spec.post` (and
    preserving callee-saved registers and `StackBelow rb.sp cap`), or performs a non-local unwind
    to some `pc'` satisfying `StackBelow rb.sp cap ∗ env.onUnwind pc'`. -/
@[expose] def UnwindFnSpecAt (env : UnwindEnv) (entry : BitVec 64)
    (spec : CallSpec) : SepProp :=
  □ (∀ₛ (rb : MachineRegs) (cap : Nat),
    ⌜rb.sp.toNat % 16 = 0 ∧ spec.sig.stackNeed ≤ cap⌝ -∗
    regsOwn rb -∗
    StackBelow rb.sp cap -∗
    spec.pre (spec.sig.readArgs rb) -∗
    WpAt env.onExit entry (fun pc' =>
      (⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreservedFor spec.sig.flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb'))
      ∨ₛ
      (StackBelow rb.sp cap ∗ env.onUnwind pc')))

instance instSepPersistentUnwindFnSpecAt (env : UnwindEnv) (entry : BitVec 64)
    (spec : CallSpec) : SepPersistent (UnwindFnSpecAt env entry spec) := by
  unfold UnwindFnSpecAt
  infer_instance

/-- Named unwind-aware symbol contract under `pl`: symbol `name` is defined (non-weak) and
    satisfies `UnwindFnSpecAt env (pl.symAddr name) spec`. -/
@[expose] def UnwindSymFnSpec (env : UnwindEnv) (pl : LinkPlacement)
    (name : String) (spec : CallSpec) : SepProp :=
  ⌜pl.undefWeak name = false⌝ ∗ UnwindFnSpecAt env (pl.symAddr name) spec

instance instSepPersistentUnwindSymFnSpec (env : UnwindEnv) (pl : LinkPlacement)
    (name : String) (spec : CallSpec) : SepPersistent (UnwindSymFnSpec env pl name spec) :=
  symFnSpecCore_persistent (instSepPersistentUnwindFnSpecAt env (pl.symAddr name) spec)

/-- Extract `UnwindFnSpecAt` from `UnwindSymFnSpec`. -/
theorem UnwindSymFnSpec.unwindFnSpecAt (env : UnwindEnv) (pl : LinkPlacement)
    (name : String) (spec : CallSpec) :
    UnwindSymFnSpec env pl name spec ⊢ UnwindFnSpecAt env (pl.symAddr name) spec :=
  SymFnSpecCore.fnSpecAt (UnwindFnSpecAt env) pl name spec

/-- Bind an atom-addressed `UnwindFnSpecAt` to a symbol name when `pl.symAddr name = pl.atomAddr id`. -/
theorem UnwindSymFnSpec.of_atom {env : UnwindEnv} {pl : LinkPlacement}
    {id : AtomId} {name : String} {spec : CallSpec}
    (hsym : pl.symAddr name = pl.atomAddr id)
    (hnonweak : pl.undefWeak name = false) :
    UnwindFnSpecAt env (pl.atomAddr id) spec ⊢ UnwindSymFnSpec env pl name spec :=
  SymFnSpecCore.of_atom hsym hnonweak

/-- Unwind-aware AAPCS64 procedure-call contract at `entry` under code/global context `ctx` and
    ABI `flavor`: either returns normally to `rb.x30` preserving `CalleeSavedPreservedFor flavor`
    and `StackBelow rb.sp cap`, or unwinds to `pc'` with `StackBelow rb.sp cap ∗ onUnwind pc'`. -/
@[expose] def UnwindAbiCallOk (onExit : ProcessOutcome → Prop)
    (onUnwind : BitVec 64 → SepProp) (entry : BitVec 64)
    (ctx : SepProp) (spec : AbiSpec) (flavor : AbiFlavor := .sysv) : Prop :=
  ∀ (rb : MachineRegs) (cap : Nat),
    rb.sp.toNat % 16 = 0 →
    spec.stackNeed ≤ cap →
    Reaches onExit entry
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb)
      (fun pc' =>
        (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb')
        ∨ₛ
        (StackBelow rb.sp cap ∗ onUnwind pc'))

/-! ## 2. Exact Bijection Between `UnwindFnSpecAt` and `UnwindAbiCallOk` -/

/-- Exact equivalence between persistent `ctx ⊢ UnwindFnSpecAt env entry spec` and
    `UnwindAbiCallOk env.onExit env.onUnwind entry ctx spec.toAbiSpec spec.sig.flavor`. -/
theorem unwindFnSpecAt_iff_unwindAbiCallOk {env : UnwindEnv} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {spec : CallSpec} :
    (ctx ⊢ UnwindFnSpecAt env entry spec) ↔
      UnwindAbiCallOk env.onExit env.onUnwind entry ctx spec.toAbiSpec spec.sig.flavor := by
  unfold UnwindFnSpecAt UnwindAbiCallOk CallSpec.toAbiSpec
  constructor
  · intro h rb cap hsp hcap
    refine reaches_of_wpAt ?_
    have h1 : ctx ⊢
        (⌜rb.sp.toNat % 16 = 0 ∧ spec.sig.stackNeed ≤ cap⌝ -∗
         regsOwn rb -∗ StackBelow rb.sp cap -∗ spec.pre (spec.sig.readArgs rb) -∗
         WpAt env.onExit entry (fun pc' =>
           (⌜pc' = rb.x30⌝ ∗
             ∃ₛ rb', ⌜CalleeSavedPreservedFor spec.sig.flavor rb rb'⌝ ∗
               regsOwn rb' ∗ StackBelow rb.sp cap ∗
               spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb'))
           ∨ₛ
           (StackBelow rb.sp cap ∗ env.onUnwind pc'))) :=
      Entails.trans h
        (Entails.trans (pers_elim _)
          (Entails.trans (sepForall_elim _ rb) (sepForall_elim _ cap)))
    have h2 : (ctx ∗ ⌜rb.sp.toNat % 16 = 0 ∧ spec.sig.stackNeed ≤ cap⌝) ⊢ _ :=
      sepImp_elim h1
    have h3 : ctx ⊢
        (regsOwn rb -∗ StackBelow rb.sp cap -∗ spec.pre (spec.sig.readArgs rb) -∗ _) :=
      Entails.trans (by rw [sepConj_comm]; exact pure_sepConj_intro_left ⟨hsp, hcap⟩ Entails.rfl) h2
    have h4 : (((ctx ∗ regsOwn rb) ∗ StackBelow rb.sp cap) ∗ spec.pre (spec.sig.readArgs rb)) ⊢ _ :=
      sepImp_elim (sepImp_elim (sepImp_elim h3))
    have hrearr :
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre (spec.sig.readArgs rb)) =
        (((ctx ∗ regsOwn rb) ∗ StackBelow rb.sp cap) ∗ spec.pre (spec.sig.readArgs rb)) := by
      simp only [sepConj_assoc]
    rw [hrearr]
    exact h4
  · intro h
    rw [← pers_eq_self ctx]
    refine pers_mono ?_
    apply sepForall_intro; intro rb
    apply sepForall_intro; intro cap
    apply sepImp_intro; rw [sepConj_comm]
    refine pure_sepConj_elim_left fun ⟨hsp, hcap⟩ => ?_
    apply sepImp_intro; apply sepImp_intro; apply sepImp_intro
    have hrearr :
        (((ctx ∗ regsOwn rb) ∗ StackBelow rb.sp cap) ∗ spec.pre (spec.sig.readArgs rb)) =
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre (spec.sig.readArgs rb)) := by
      simp only [sepConj_assoc]
    rw [hrearr]
    exact wpAt_of_reaches (h rb cap hsp hcap)

/-- Export an `UnwindFnSpecAt` proof to `UnwindAbiCallOk`. -/
theorem unwindAbiCallOk_of_unwindFnSpecAt {env : UnwindEnv} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {spec : CallSpec}
    (h : ctx ⊢ UnwindFnSpecAt env entry spec) :
    UnwindAbiCallOk env.onExit env.onUnwind entry ctx spec.toAbiSpec spec.sig.flavor :=
  unwindFnSpecAt_iff_unwindAbiCallOk.mp h

/-- Import an `UnwindAbiCallOk` proof whose `AbiSpec` matches `spec.toAbiSpec` into
    `UnwindFnSpecAt`. -/
theorem unwindFnSpecAt_of_unwindAbiCallOk {env : UnwindEnv} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {spec : CallSpec}
    (h : UnwindAbiCallOk env.onExit env.onUnwind entry ctx spec.toAbiSpec spec.sig.flavor) :
    ctx ⊢ UnwindFnSpecAt env entry spec :=
  unwindFnSpecAt_iff_unwindAbiCallOk.mpr h

/-- Import any `UnwindAbiCallOk` into `UnwindFnSpecAt` by supplying pre/post consequence
    entailments. -/
theorem unwindFnSpecAt_of_unwindAbiCallOk_conseq {env : UnwindEnv} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {abi : AbiSpec} {spec : CallSpec}
    (hstack : abi.stackNeed ≤ spec.sig.stackNeed)
    (hpre : ∀ rb, spec.pre (spec.sig.readArgs rb) ⊢ abi.pre rb)
    (hpost : ∀ rb rb', CalleeSavedPreservedFor spec.sig.flavor rb rb' →
      abi.post rb rb' ⊢ spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb'))
    (hok : UnwindAbiCallOk env.onExit env.onUnwind entry ctx abi spec.sig.flavor) :
    ctx ⊢ UnwindFnSpecAt env entry spec := by
  refine unwindFnSpecAt_of_unwindAbiCallOk fun rb cap hsp hcap => ?_
  refine Reaches.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpre rb))))
    (fun pc' => sepOr_elim
      (Entails.trans (sepConj_mono_right _ (sepExists_mono fun rb' => by
        refine pure_sepConj_elim_left fun hcs => ?_
        exact pure_sepConj_intro_left hcs
          (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb rb' hcs)))))
        (sepOr_intro_left _ _))
      (sepOr_intro_right _ _))
    (hok rb cap hsp (Nat.le_trans hstack hcap))

/-- Export an `UnwindFnSpecAt` proof to any `UnwindAbiCallOk` by supplying pre/post consequence
    entailments. -/
theorem unwindAbiCallOk_of_unwindFnSpecAt_conseq {env : UnwindEnv} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {abi : AbiSpec} {spec : CallSpec}
    (hstack : spec.sig.stackNeed ≤ abi.stackNeed)
    (hpre : ∀ rb, abi.pre rb ⊢ spec.pre (spec.sig.readArgs rb))
    (hpost : ∀ rb rb', CalleeSavedPreservedFor spec.sig.flavor rb rb' →
      spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb') ⊢ abi.post rb rb')
    (hok : ctx ⊢ UnwindFnSpecAt env entry spec) :
    UnwindAbiCallOk env.onExit env.onUnwind entry ctx abi spec.sig.flavor := by
  have habi := unwindAbiCallOk_of_unwindFnSpecAt hok
  intro rb cap hsp hcap
  refine Reaches.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpre rb))))
    (fun pc' => sepOr_elim
      (Entails.trans (sepConj_mono_right _ (sepExists_mono fun rb' => by
        refine pure_sepConj_elim_left fun hcs => ?_
        exact pure_sepConj_intro_left hcs
          (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb rb' hcs)))))
        (sepOr_intro_left _ _))
      (sepOr_intro_right _ _))
    (habi rb cap hsp (Nat.le_trans hstack hcap))

/-! ## 3. `UnwindAbiCallOk` Structural & Combinator Rules -/

namespace UnwindAbiCallOk

/-- Callee proof rule: verifying the subroutine body at exact stack capacity `spec.stackNeed`
    automatically establishes `UnwindAbiCallOk` for all `cap ≥ spec.stackNeed` by framing the
    lower unused stack slice `[sp - cap, sp - spec.stackNeed)` and re-gluing it on BOTH the
    normal-return and unwind disjuncts. -/
theorem of_exact_stack {onExit : ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {entry : BitVec 64} {ctx : SepProp} {spec : AbiSpec} {flavor : AbiFlavor}
    (hexact : ∀ rb : MachineRegs,
      rb.sp.toNat % 16 = 0 →
      Reaches onExit entry
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp spec.stackNeed ∗ spec.pre rb)
        (fun pc' =>
          (⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp spec.stackNeed ∗ spec.post rb rb')
          ∨ₛ
          (StackBelow rb.sp spec.stackNeed ∗ onUnwind pc'))) :
    UnwindAbiCallOk onExit onUnwind entry ctx spec flavor := by
  intro rb cap hsp hle
  let lower := ⌜cap ≤ rb.sp.toNat⌝ ∗ ptsToUninit (rb.sp - BitVec.ofNat 64 cap) (cap - spec.stackNeed)
  have hpre :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb) =
        ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp spec.stackNeed ∗ spec.pre rb) ∗ lower) := by
    rw [stackBelow_split_bottom hle]
    change (ctx ∗ regsOwn rb ∗ (StackBelow rb.sp spec.stackNeed ∗ lower) ∗ spec.pre rb) = _
    simp only [sepConj_assoc]
    rw [sepConj_comm lower (spec.pre rb)]
  rw [hpre]
  refine Reaches.mono_post ?_ (Reaches.frame lower (hexact rb hsp))
  intro pc'
  rw [sepOr_sepConj_left]
  refine sepOr_elim ?_ ?_
  · refine Entails.trans ?_ (sepOr_intro_left _ _)
    rw [sepConj_assoc, sepExists_sepConj_left]
    refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
    have hpost :
        ((⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp spec.stackNeed ∗ spec.post rb rb') ∗ lower) =
          (⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb') := by
      rw [stackBelow_split_bottom hle]
      change _ = (⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗ regsOwn rb' ∗ (StackBelow rb.sp spec.stackNeed ∗ lower) ∗ spec.post rb rb')
      simp only [sepConj_assoc]
      rw [sepConj_comm lower (spec.post rb rb')]
    exact Entails.of_eq hpost
  · refine Entails.trans ?_ (sepOr_intro_right _ _)
    have hunw :
        ((StackBelow rb.sp spec.stackNeed ∗ onUnwind pc') ∗ lower) =
          (StackBelow rb.sp cap ∗ onUnwind pc') := by
      rw [stackBelow_split_bottom hle]
      change _ = ((StackBelow rb.sp spec.stackNeed ∗ lower) ∗ onUnwind pc')
      simp only [sepConj_assoc]
      rw [sepConj_comm lower (onUnwind pc')]
    exact Entails.of_eq hunw

/-- Lift any non-unwinding `AbiCallOk` contract into `UnwindAbiCallOk` for arbitrary `onUnwind`. -/
theorem of_abiCallOk {onExit : ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {entry : BitVec 64} {ctx : SepProp} {spec : AbiSpec} {flavor : AbiFlavor}
    (hok : AbiCallOk onExit entry ctx spec flavor) :
    UnwindAbiCallOk onExit onUnwind entry ctx spec flavor :=
  fun rb cap hsp hcap =>
    Reaches.mono_post (fun _ => sepOr_intro_left _ _) (AbiCallOk.def_iff.mp hok rb cap hsp hcap)

/-- Strengthen the code/global context (`ctx' ⊢ ctx`). -/
theorem mono_ctx {onExit : ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {entry : BitVec 64} {ctx ctx' : SepProp} {spec : AbiSpec} {flavor : AbiFlavor}
    (hctx : ctx' ⊢ ctx)
    (hok : UnwindAbiCallOk onExit onUnwind entry ctx spec flavor) :
    UnwindAbiCallOk onExit onUnwind entry ctx' spec flavor :=
  fun rb cap hsp hcap =>
    Reaches.mono_pre (sepConj_mono_left _ hctx) (hok rb cap hsp hcap)

/-- Weaken the unwind postcondition (`∀ pc', onUnwind1 pc' ⊢ onUnwind2 pc'`). -/
theorem mono_unwind {onExit : ProcessOutcome → Prop}
    {onUnwind1 onUnwind2 : BitVec 64 → SepProp} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} {flavor : AbiFlavor}
    (hunw : ∀ pc', onUnwind1 pc' ⊢ onUnwind2 pc')
    (hok : UnwindAbiCallOk onExit onUnwind1 entry ctx spec flavor) :
    UnwindAbiCallOk onExit onUnwind2 entry ctx spec flavor :=
  fun rb cap hsp hcap =>
    Reaches.mono_post
      (fun pc' => sepOr_elim (sepOr_intro_left _ _)
        (Entails.trans (sepConj_mono_right _ (hunw pc')) (sepOr_intro_right _ _)))
      (hok rb cap hsp hcap)

/-- Weaken the unwind postcondition up to a basic update (`∀ pc', onUnwind1 pc' ⊢ |==> onUnwind2 pc'`). -/
theorem mono_unwind_bupd {onExit : ProcessOutcome → Prop}
    {onUnwind1 onUnwind2 : BitVec 64 → SepProp} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} {flavor : AbiFlavor}
    (hunw : ∀ pc', onUnwind1 pc' ⊢ |==> onUnwind2 pc')
    (hok : UnwindAbiCallOk onExit onUnwind1 entry ctx spec flavor) :
    UnwindAbiCallOk onExit onUnwind2 entry ctx spec flavor := by
  intro rb cap hsp hcap
  refine Reaches.bupd_post (Reaches.mono_post (fun pc' => ?_) (hok rb cap hsp hcap))
  refine sepOr_elim
    (Entails.trans (sepOr_intro_left _ _) (bupd_intro _))
    ?_
  refine Entails.trans (sepConj_mono_right _ (hunw pc')) ?_
  exact Entails.trans (bupd_frame_l _ _) (bupd_mono (sepOr_intro_right _ _))

/-- Weaken the process-exit predicate (`∀ out, onExit1 out → onExit2 out`), requiring
    `SepNoStop` on the context, pre/postconditions, and unwind postcondition. -/
theorem mono_onExit {onExit1 onExit2 : ProcessOutcome → Prop}
    {onUnwind : BitVec 64 → SepProp} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} {flavor : AbiFlavor}
    [SepNoStop ctx] [∀ rb, SepNoStop (spec.pre rb)]
    [∀ rb rb', SepNoStop (spec.post rb rb')] [∀ pc', SepNoStop (onUnwind pc')]
    (himp : ∀ out, onExit1 out → onExit2 out)
    (hok : UnwindAbiCallOk onExit1 onUnwind entry ctx spec flavor) :
    UnwindAbiCallOk onExit2 onUnwind entry (singleThreadMode ∗ ctx) spec flavor :=
  fun rb cap hsp hcap =>
    Reaches.conseq (by sep_perm) (fun _ => Entails.rfl) (Reaches.mono_exit himp (hok rb cap hsp hcap))

/-- Consequence rule on `UnwindAbiCallOk` (relax `stackNeed`, strengthen `pre`, weaken `post`,
    and optionally weaken `onUnwind`). -/
theorem conseq {onExit : ProcessOutcome → Prop}
    {onUnwind onUnwind' : BitVec 64 → SepProp} {entry : BitVec 64}
    {ctx : SepProp} {spec spec' : AbiSpec} {flavor : AbiFlavor}
    (hneed : spec.stackNeed ≤ spec'.stackNeed)
    (hpre : ∀ rb, spec'.pre rb ⊢ spec.pre rb)
    (hpost : ∀ rb rb', spec.post rb rb' ⊢ spec'.post rb rb')
    (hunw : ∀ pc', onUnwind pc' ⊢ onUnwind' pc' := by intro _; exact Entails.rfl)
    (hok : UnwindAbiCallOk onExit onUnwind entry ctx spec flavor) :
    UnwindAbiCallOk onExit onUnwind' entry ctx spec' flavor :=
  fun rb cap hsp hcap =>
    Reaches.conseq
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpre rb))))
      (fun pc' => sepOr_elim
        (Entails.trans
          (sepConj_mono_right _ (sepExists_mono fun rb' =>
            sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb rb')))))
          (sepOr_intro_left _ _))
        (Entails.trans (sepConj_mono_right _ (hunw pc')) (sepOr_intro_right _ _)))
      (hok rb cap hsp (Nat.le_trans hneed hcap))

/-- Frame an invariant resource `R` onto BOTH `spec.pre`/`spec.post` AND `onUnwind` via
    `Reaches.frame R`. -/
theorem frame {onExit : ProcessOutcome → Prop} {onUnwind : BitVec 64 → SepProp}
    {entry : BitVec 64} {ctx : SepProp} {spec : AbiSpec} {flavor : AbiFlavor}
    (R : SepProp)
    (hok : UnwindAbiCallOk onExit onUnwind entry ctx spec flavor) :
    UnwindAbiCallOk onExit (fun pc' => onUnwind pc' ∗ R) entry ctx (spec.frame R) flavor := by
  intro rb cap hsp hcap
  have hpre :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (spec.pre rb ∗ R)) =
        ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb) ∗ R) := by
    simp only [sepConj_assoc]
  rw [AbiSpec.frame, hpre]
  refine Reaches.mono_post ?_ (Reaches.frame R (hok rb cap hsp hcap))
  intro pc'
  rw [sepOr_sepConj_left]
  refine sepOr_elim ?_ ?_
  · refine Entails.trans ?_ (sepOr_intro_left _ _)
    rw [sepConj_assoc, sepExists_sepConj_left]
    refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
    simp only [sepConj_assoc]
    exact Entails.rfl
  · refine Entails.trans ?_ (sepOr_intro_right _ _)
    simp only [sepConj_assoc]
    exact Entails.rfl

end UnwindAbiCallOk

/-! ## 4. `UnwindFnSpecAt` Combinators & Self-Elimination -/

namespace UnwindFnSpecAt

/-- Lift any ordinary (non-unwinding) `FnSpecAt` contract into `UnwindFnSpecAt`. -/
theorem of_fnSpecAt {env : UnwindEnv} {entry : BitVec 64} {spec : CallSpec} :
    FnSpecAt env.onExit entry spec ⊢ UnwindFnSpecAt env entry spec :=
  unwindFnSpecAt_of_unwindAbiCallOk
    (UnwindAbiCallOk.of_abiCallOk (abiCallOk_of_fnSpecAt Entails.rfl))

/-- Convenience constructor for unwind-only functions (e.g. `longjmp` or `_Unwind_Resume`) that
    never return normally and always exit into `StackBelow rb.sp cap ∗ env.onUnwind pc'`. -/
theorem of_unwind_only {env : UnwindEnv} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {spec : CallSpec}
    (h : ∀ (rb : MachineRegs) (cap : Nat),
      rb.sp.toNat % 16 = 0 →
      spec.sig.stackNeed ≤ cap →
      Reaches env.onExit entry
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre (spec.sig.readArgs rb))
        (fun pc' => StackBelow rb.sp cap ∗ env.onUnwind pc')) :
    ctx ⊢ UnwindFnSpecAt env entry spec :=
  unwindFnSpecAt_of_unwindAbiCallOk fun rb cap hsp hcap =>
    Reaches.mono_post (fun _ => sepOr_intro_right _ _) (h rb cap hsp hcap)

/-- Frame an invariant resource `R` onto BOTH `spec` (pre/post) AND `env.onUnwind`. -/
theorem frame {env : UnwindEnv} {entry : BitVec 64} (spec : CallSpec) (R : SepProp) :
    UnwindFnSpecAt env entry spec ⊢
      UnwindFnSpecAt { env with onUnwind := fun pc' => env.onUnwind pc' ∗ R } entry (spec.frame R) :=
  unwindFnSpecAt_of_unwindAbiCallOk
    (UnwindAbiCallOk.frame R
      (unwindAbiCallOk_of_unwindFnSpecAt (env := env) (entry := entry) (spec := spec) Entails.rfl))

/-- Weaken the unwind postcondition of `UnwindFnSpecAt`. -/
theorem mono_unwind {env : UnwindEnv} {onUnwind' : BitVec 64 → SepProp}
    {entry : BitVec 64} {spec : CallSpec}
    (hunw : ∀ pc', env.onUnwind pc' ⊢ onUnwind' pc') :
    UnwindFnSpecAt env entry spec ⊢
      UnwindFnSpecAt { env with onUnwind := onUnwind' } entry spec :=
  unwindFnSpecAt_of_unwindAbiCallOk
    (UnwindAbiCallOk.mono_unwind hunw
      (unwindAbiCallOk_of_unwindFnSpecAt (env := env) (entry := entry) (spec := spec) Entails.rfl))

/-- Weaken the unwind postcondition of `UnwindFnSpecAt` up to a basic update (`|==>`). -/
theorem mono_unwind_bupd {env : UnwindEnv} {onUnwind' : BitVec 64 → SepProp}
    {entry : BitVec 64} {spec : CallSpec}
    (hunw : ∀ pc', env.onUnwind pc' ⊢ |==> onUnwind' pc') :
    UnwindFnSpecAt env entry spec ⊢
      UnwindFnSpecAt { env with onUnwind := onUnwind' } entry spec :=
  unwindFnSpecAt_of_unwindAbiCallOk
    (UnwindAbiCallOk.mono_unwind_bupd hunw
      (unwindAbiCallOk_of_unwindFnSpecAt (env := env) (entry := entry) (spec := spec) Entails.rfl))

/-- Weaken the process-exit predicate of `UnwindFnSpecAt` under a `[SepNoStop]` persistent
    context `ctx` and `[SepNoStop]` pre/post/unwind predicates. -/
theorem mono_onExit {env : UnwindEnv} {onExit' : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] [SepNoStop ctx]
    {spec : CallSpec}
    [hpre : ∀ args, SepNoStop (spec.pre args)]
    [hpost : ∀ args rets, SepNoStop (spec.post args rets)]
    [∀ pc', SepNoStop (env.onUnwind pc')]
    (himp : ∀ out, env.onExit out → onExit' out)
    (h : ctx ⊢ UnwindFnSpecAt env entry spec) :
    (singleThreadMode ∗ ctx) ⊢ UnwindFnSpecAt { env with onExit := onExit' } entry spec := by
  haveI : ∀ rb, SepNoStop (spec.toAbiSpec.pre rb) := fun rb => hpre (spec.sig.readArgs rb)
  haveI : ∀ rb rb', SepNoStop (spec.toAbiSpec.post rb rb') :=
    fun rb rb' => hpost (spec.sig.readArgs rb) (spec.sig.readRets rb')
  exact unwindFnSpecAt_of_unwindAbiCallOk
    (UnwindAbiCallOk.mono_onExit himp (unwindAbiCallOk_of_unwindFnSpecAt h))

/-- Direct monotonicity on `UnwindFnSpecAt` (strengthen `pre`, weaken `post`, relax `stackNeed`). -/
theorem mono {env : UnwindEnv} {entry : BitVec 64}
    {spec1 spec2 : CallSpec}
    (hpre : ∀ args, spec2.pre args ⊢ spec1.pre args)
    (hpost : ∀ args rets, spec1.post args rets ⊢ spec2.post args rets)
    (hstack : spec1.sig.stackNeed ≤ spec2.sig.stackNeed := by abi_sig_stack_le)
    (harg : spec1.sig.argLocs = spec2.sig.argLocs := by abi_sig_rfl)
    (hret : spec1.sig.retLocs = spec2.sig.retLocs := by abi_sig_rfl)
    (hflav : spec1.sig.flavor = spec2.sig.flavor := by abi_sig_rfl) :
    UnwindFnSpecAt env entry spec1 ⊢ UnwindFnSpecAt env entry spec2 := by
  have hreadArgs : ∀ rb, spec1.sig.readArgs rb = spec2.sig.readArgs rb := fun rb => by
    dsimp only [CallSig.readArgs]; rw [harg]
  have hreadRets : ∀ rb', spec1.sig.readRets rb' = spec2.sig.readRets rb' := fun rb' => by
    dsimp only [CallSig.readRets]; rw [hret]
  have h1 := unwindAbiCallOk_of_unwindFnSpecAt (ctx := UnwindFnSpecAt env entry spec1)
    (env := env) (entry := entry) (spec := spec1) Entails.rfl
  refine unwindFnSpecAt_of_unwindAbiCallOk fun rb cap hsp hcap => ?_
  have hstep := h1 rb cap hsp (Nat.le_trans hstack hcap)
  refine Reaches.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (by dsimp only [CallSpec.toAbiSpec]; rw [hreadArgs rb]; exact hpre _))))
    (fun pc' => sepOr_elim
      (Entails.trans
        (sepConj_mono_right _ (sepExists_mono fun rb' => by
          dsimp only [CallSpec.toAbiSpec]
          rw [hflav, hreadArgs rb, hreadRets rb']
          exact sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (hpost _ _)))))
        (sepOr_intro_left _ _))
      (sepOr_intro_right _ _))
    hstep

/-- Ramified consequence on `UnwindFnSpecAt`: strengthens `pre`, weakens `post`, relaxes
    `stackNeed`, and threads arbitrary `args`-dependent pure facts or spatial frames from
    `spec2.pre` into `spec2.post` (dropping the framed wand on the unwind disjunct by affinity). -/
theorem conseq {env : UnwindEnv} {entry : BitVec 64}
    {spec1 spec2 : CallSpec}
    (hpre : ∀ args, spec2.pre args ⊢
      spec1.pre args ∗ ∀ₛ rets : List AbiVal, (spec1.post args rets -∗ spec2.post args rets))
    (hstack : spec1.sig.stackNeed ≤ spec2.sig.stackNeed := by abi_sig_stack_le)
    (harg : spec1.sig.argLocs = spec2.sig.argLocs := by abi_sig_rfl)
    (hret : spec1.sig.retLocs = spec2.sig.retLocs := by abi_sig_rfl)
    (hflav : spec1.sig.flavor = spec2.sig.flavor := by abi_sig_rfl) :
    UnwindFnSpecAt env entry spec1 ⊢ UnwindFnSpecAt env entry spec2 := by
  have hreadArgs : ∀ rb, spec1.sig.readArgs rb = spec2.sig.readArgs rb := fun rb => by
    dsimp only [CallSig.readArgs]; rw [harg]
  have hreadRets : ∀ rb', spec1.sig.readRets rb' = spec2.sig.readRets rb' := fun rb' => by
    dsimp only [CallSig.readRets]; rw [hret]
  have h1 := unwindAbiCallOk_of_unwindFnSpecAt (ctx := UnwindFnSpecAt env entry spec1)
    (env := env) (entry := entry) (spec := spec1) Entails.rfl
  refine unwindFnSpecAt_of_unwindAbiCallOk fun rb cap hsp hcap => ?_
  let K : SepProp :=
    ∀ₛ rets : List AbiVal,
      (spec1.post (spec2.sig.readArgs rb) rets -∗ spec2.post (spec2.sig.readArgs rb) rets)
  have hstep := Reaches.frame K (h1 rb cap hsp (Nat.le_trans hstack hcap))
  refine Reaches.conseq ?_ (fun pc' => ?_) hstep
  · have hpre_rb : spec2.pre (spec2.sig.readArgs rb) ⊢ spec1.pre (spec1.sig.readArgs rb) ∗ K := by
      rw [hreadArgs rb]
      exact hpre (spec2.sig.readArgs rb)
    refine Entails.trans
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hpre_rb))) ?_
    simp only [CallSpec.toAbiSpec, sepConj_assoc]
    exact Entails.rfl
  · rw [sepOr_sepConj_left]
    refine sepOr_elim ?_ ?_
    · refine Entails.trans ?_ (sepOr_intro_left _ _)
      rw [sepConj_assoc, sepExists_sepConj_left]
      refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
      dsimp only [CallSpec.toAbiSpec]
      rw [hflav, hreadArgs rb, hreadRets rb']
      have hrearr :
          ((⌜CalleeSavedPreservedFor spec2.sig.flavor rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
            spec1.post (spec2.sig.readArgs rb) (spec2.sig.readRets rb')) ∗ K) =
          (⌜CalleeSavedPreservedFor spec2.sig.flavor rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
            (spec1.post (spec2.sig.readArgs rb) (spec2.sig.readRets rb') ∗ K)) := by
        simp only [sepConj_assoc]
      rw [hrearr]
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      refine Entails.trans
        (sepConj_mono_right _ (sepForall_elim _ (spec2.sig.readRets rb'))) ?_
      rw [sepConj_comm]
      exact sepImp_elim Entails.rfl
    · exact Entails.trans (sepConj_elim_left _ K) (sepOr_intro_right _ _)

end UnwindFnSpecAt

/-- Self-elimination of `UnwindFnSpecAt`: carrying `UnwindFnSpecAt env entry spec` directly inside
    the precondition of `UnwindAbiCallOk` (no external `ctx` needed). -/
theorem unwindAbiCallOk_self_unwindFnSpecAt (env : UnwindEnv) (entry : BitVec 64)
    (ctx : SepProp) (spec : CallSpec) :
    UnwindAbiCallOk env.onExit env.onUnwind entry ctx
      { stackNeed := spec.sig.stackNeed
        pre  := fun rb => UnwindFnSpecAt env entry spec ∗ spec.pre (spec.sig.readArgs rb)
        post := fun rb rb' => spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb') }
      spec.sig.flavor := by
  intro rb cap hsp hcap
  have h1 := unwindFnSpecAt_iff_unwindAbiCallOk (ctx := UnwindFnSpecAt env entry spec)
    (env := env) (entry := entry) (spec := spec) |>.mp Entails.rfl
  refine Reaches.mono_pre ?_ (h1 rb cap hsp hcap)
  have hdrop : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      (UnwindFnSpecAt env entry spec ∗ spec.pre (spec.sig.readArgs rb))) ⊢
      (regsOwn rb ∗ StackBelow rb.sp cap ∗
      (UnwindFnSpecAt env entry spec ∗ spec.pre (spec.sig.readArgs rb))) :=
    sepConj_elim_right _ _
  refine Entails.trans hdrop ?_
  have hrearr :
      (regsOwn rb ∗ StackBelow rb.sp cap ∗
        (UnwindFnSpecAt env entry spec ∗ spec.pre (spec.sig.readArgs rb))) =
      (UnwindFnSpecAt env entry spec ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        spec.pre (spec.sig.readArgs rb)) := by
    rw [sepConj_left_comm (StackBelow rb.sp cap), sepConj_left_comm (regsOwn rb)]
  exact Entails.of_eq hrearr

/-! ## 5. Linker Veneer Absorption (`veneerLoaded_unwindFnSpecAt` & `atomVeneersLoaded_unwindCallTargetAddend`) -/

private theorem decode_absLongThunkLdrX16_unwind :
    Arm64.decode absLongThunkLdrX16 = some (.ldrLit .W64 false (.gpr 16#5) 8#64) := by
  decide

private theorem decode_absLongThunkBrX16_unwind :
    Arm64.decode absLongThunkBrX16 = some (.br (.gpr 16#5)) := by
  decide

private theorem absLongThunk_unwindAbiCallOk {onExit : ProcessOutcome → Prop}
    {onUnwind : BitVec 64 → SepProp}
    {veneerAddr targetAddr : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {spec : AbiSpec} {flavor : AbiFlavor}
    (hx16 : spec.FrameX16)
    (halign8 : veneerAddr.toNat % 8 = 0)
    (hthunk : ctx ⊢ codeAt veneerAddr (absLongThunkBytes targetAddr))
    (hok : UnwindAbiCallOk onExit onUnwind targetAddr ctx spec flavor) :
    UnwindAbiCallOk onExit onUnwind veneerAddr ctx spec flavor := by
  have halign4 : veneerAddr.toNat % 4 = 0 := by omega
  have hsplit1 : absLongThunkBytes targetAddr =
      leBytes32 absLongThunkLdrX16 ++
        (leBytes32 absLongThunkBrX16 ++ leBytes64 targetAddr) := by
    simp [absLongThunkBytes, List.append_assoc]
  have hcode_split : codeAt veneerAddr (absLongThunkBytes targetAddr) =
      (codeAt veneerAddr (leBytes32 absLongThunkLdrX16) ∗
        (codeAt (veneerAddr + 4#64) (leBytes32 absLongThunkBrX16) ∗
          codeAt (veneerAddr + 8#64) (leBytes64 targetAddr))) := by
    rw [hsplit1, codeAt_append (by simp), codeAt_append (by simp)]
    simp [BitVec.add_assoc]
  have hcode0 : ctx ⊢ codeAt veneerAddr (leBytes32 absLongThunkLdrX16) :=
    Entails.trans hthunk (Entails.trans (Entails.of_eq hcode_split) (sepConj_elim_left _ _))
  have hcode1 : ctx ⊢ codeAt (veneerAddr + 4#64) (leBytes32 absLongThunkBrX16) :=
    Entails.trans hthunk (Entails.trans (Entails.of_eq hcode_split)
      (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)))
  have hcode2 : ctx ⊢ codeAt (veneerAddr + 8#64) (leBytes64 targetAddr) :=
    Entails.trans hthunk (Entails.trans (Entails.of_eq hcode_split)
      (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _)))
  intro rb cap hsp hcap
  have hdup : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb) ⊢
      |==> (ctx ∗ regsOwn rb ∗ ptsTo (veneerAddr + 8#64) .discarded (leBytes64 targetAddr) ∗
        (StackBelow rb.sp cap ∗ spec.pre rb)) := by
    have hc : ctx ⊢ (codeAt (veneerAddr + 8#64) (leBytes64 targetAddr) ∗ ctx) :=
      extract_pers hcode2
    have hb : (codeAt (veneerAddr + 8#64) (leBytes64 targetAddr) ∗ ctx) ⊢
        |==> (ptsTo (veneerAddr + 8#64) .discarded (leBytes64 targetAddr) ∗ ctx) :=
      Entails.trans
        (sepConj_mono_left ctx
          (codeAt_to_ptsTo_discarded (veneerAddr + 8#64) (leBytes64 targetAddr)))
        (bupd_frame_r _ ctx)
    have hb_all : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb) ⊢
        |==> ((ptsTo (veneerAddr + 8#64) .discarded (leBytes64 targetAddr) ∗ ctx) ∗
          (regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb)) :=
      Entails.trans (sepConj_mono_left _ (Entails.trans hc hb)) (bupd_frame_r _ _)
    refine Entails.trans hb_all (bupd_mono ?_)
    rw [sepConj_comm (ptsTo (veneerAddr + 8#64) .discarded (leBytes64 targetAddr)) ctx,
        sepConj_assoc ctx, ← sepConj_assoc (ptsTo (veneerAddr + 8#64) .discarded (leBytes64 targetAddr)),
        sepConj_comm (ptsTo (veneerAddr + 8#64) .discarded (leBytes64 targetAddr)) (regsOwn rb),
        sepConj_assoc (regsOwn rb)]
    exact Entails.rfl
  refine Reaches.bupd_left hdup ?_
  let rbT : MachineRegs := { rb with x16 := targetAddr }
  refine Reaches.step_mem_read_va_in_ctx (nextPc := veneerAddr + 4#64) (rb' := rbT)
      hcode0 halign4 decode_absLongThunkLdrX16_unwind ?_ ?_
  · intro s hrun hpc hrb hva hcan _ hread8
    have hcan8 : s.mem.canRead (veneerAddr + 8#64) 8 = true := by simpa using hcan
    have huntag : s.untagDataAddr (veneerAddr + 8#64) = veneerAddr + 8#64 := by
      have hmap : (s.mem.perm (veneerAddr + 8#64)).mapped = true := by
        have h0 : (s.mem.perm (veneerAddr + 8#64)).r = true := by
          have := hcan8
          simp only [Mem.canRead, Mem.allPerm, Bool.and_eq_true] at this
          exact this.1.1
        cases hp : s.mem.perm (veneerAddr + 8#64) <;>
          simp [hp, Option.r, Option.mapped] at h0 ⊢
      have hlt : (veneerAddr + 8#64).toNat < 2 ^ 48 := hva (veneerAddr + 8#64) hmap
      have h56 : (veneerAddr + 8#64).toNat < 2 ^ 56 := by omega
      unfold CpuState.untagDataAddr
      split
      · apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and]
        have hmask : (0x00ffffffffffffff#64 : BitVec 64).toNat = 2 ^ 56 - 1 := by decide
        rw [hmask, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h56]
      · rfl
    have hval64 : s.mem.read64 (veneerAddr + 8#64) = targetAddr := by
      simpa [BitVec.add_zero] using
        (read64_eq_word64OfBytesLE s.mem (veneerAddr + 8#64) (leBytes64 targetAddr) 0
          hread8 (by simp)).trans (AtomSep.Pure.word64OfBytesLE_leBytes64 targetAddr)
    have hs' : execInstPure (.ldrLit .W64 false (.gpr 16#5) 8#64) s =
        (s.writeReg .W64 (.gpr 16#5) targetAddr).advancePC := by
      change execLdrLit .W64 .X64 false (.gpr 16#5) 8#64 s = _
      unfold execLdrLit
      rw [hpc, huntag]
      change (if !s.mem.canRead (veneerAddr + 8#64) 8 then _
        else (s.writeReg .W64 (.gpr 16#5) (s.mem.read64 (veneerAddr + 8#64))).advancePC) = _
      rw [hcan8, hval64]; rfl
    dsimp only
    rw [hs']
    exact ⟨hrun, by change s.pc + 4#64 = veneerAddr + 4#64; rw [hpc],
      by rw [MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg, hrb]; rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hdrop : (ctx ∗ regsOwn rbT ∗
        ptsTo (veneerAddr + 8#64) .discarded (leBytes64 targetAddr) ∗
        (StackBelow rb.sp cap ∗ spec.pre rb)) ⊢
        (ctx ∗ regsOwn rbT ∗ (StackBelow rb.sp cap ∗ spec.pre rb)) :=
      sepConj_mono_right ctx (sepConj_mono_right (regsOwn rbT) (sepConj_elim_right _ _))
    refine Reaches.mono_pre hdrop ?_
    have hev_br :
        evalPureInstr? (veneerAddr + 4#64) (.br (.gpr 16#5)) rbT = some (targetAddr, rbT) := rfl
    refine Reaches.step_pure_in_ctx hcode1 (align4_add4 halign4)
      decode_absLongThunkBrX16_unwind hev_br ?_
    have hsp_eq : rbT.sp = rb.sp := rfl
    rw [← hx16.1 rb targetAddr, ← hsp_eq]
    refine Reaches.mono_post ?_ (hok rbT cap hsp hcap)
    intro pc'
    have hx30_eq : rbT.x30 = rb.x30 := rfl
    rw [hx30_eq, hsp_eq]
    refine sepOr_elim ?_ (sepOr_intro_right _ _)
    refine Entails.trans ?_ (sepOr_intro_left _ _)
    refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
    rw [hx16.2 rb rb' targetAddr]
    have hcs_eq : CalleeSavedPreservedFor flavor rbT rb' = CalleeSavedPreservedFor flavor rb rb' :=
      propext (calleeSavedPreservedFor_with_x16_left flavor rb rb' targetAddr)
    rw [hcs_eq]
    exact Entails.rfl

private theorem branchWord_trampoline_unwindAbiCallOk {onExit : ProcessOutcome → Prop}
    {onUnwind : BitVec 64 → SepProp}
    {tramp target : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {w : BitVec 32} {spec : AbiSpec} {flavor : AbiFlavor}
    (hcode : ctx ⊢ codeAt tramp (leBytes32 (branchWord w tramp target)))
    (halign : tramp.toNat % 4 = 0)
    (hw : w &&& 0xfc000000#32 = 0x14000000#32)
    (hrange : BranchInRange tramp target)
    (hok : UnwindAbiCallOk onExit onUnwind target ctx spec flavor) :
    UnwindAbiCallOk onExit onUnwind tramp ctx spec flavor :=
  fun rb cap hsp hcap =>
    Reaches.step_pure_in_ctx hcode halign (decode_branchWord_b hw hrange)
      (evalPureInstr?_branch_b tramp target rb) (hok rb cap hsp hcap)

/-- Lift `UnwindAbiCallOk onExit onUnwind targetAddr ctx spec` across
    `ctx ⊢ VeneerLoaded veneerAddr targetAddr` (handling both 4-byte `B` trampolines and 16-byte
    `__AArch64AbsLongThunk` veneers). -/
theorem veneerLoaded_unwindAbiCallOk {onExit : ProcessOutcome → Prop}
    {onUnwind : BitVec 64 → SepProp}
    {veneerAddr targetAddr : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {spec : AbiSpec} {flavor : AbiFlavor}
    (hven : ctx ⊢ VeneerLoaded veneerAddr targetAddr)
    (hx16 : spec.FrameX16)
    (hok : UnwindAbiCallOk onExit onUnwind targetAddr ctx spec flavor)
    (halign : veneerAddr.toNat % 4 = 0 := by decide) :
    UnwindAbiCallOk onExit onUnwind veneerAddr ctx spec flavor := by
  intro rb cap hsp hcap
  have hdup : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb) ⊢
      ∃ₛ slice, ⌜veneerRealizesSlice veneerAddr targetAddr slice = true⌝ ∗
        ((codeAt veneerAddr slice ∗ ctx) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb) := by
    have hc : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb) ⊢
        (VeneerLoaded veneerAddr targetAddr ∗
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb)) :=
      extract_pers (Entails.trans (sepConj_elim_left ctx _) hven)
    refine Entails.trans hc ?_
    unfold VeneerLoaded
    rw [sepExists_sepConj_left]
    refine sepExists_mono fun slice => ?_
    rw [sepConj_assoc, ← sepConj_assoc (codeAt veneerAddr slice) ctx]
    exact Entails.rfl
  refine Reaches.mono_pre hdup (Reaches.exists_left fun slice => Reaches.pure_left fun hreal => ?_)
  let ctx' := codeAt veneerAddr slice ∗ ctx
  have hok' : UnwindAbiCallOk onExit onUnwind targetAddr ctx' spec flavor :=
    UnwindAbiCallOk.mono_ctx (sepConj_elim_right _ ctx) hok
  rcases veneerRealizesSlice_sound hreal with ⟨halign8, rfl⟩ | ⟨hrange, rfl⟩
  · exact absLongThunk_unwindAbiCallOk hx16 halign8 (sepConj_elim_left _ ctx) hok' rb cap hsp hcap
  · exact branchWord_trampoline_unwindAbiCallOk (ctx := ctx')
      (sepConj_elim_left _ ctx) halign (by decide) hrange hok' rb cap hsp hcap

/-- A linker range-extension veneer at aligned `v` targeting `tgt` transports `UnwindFnSpecAt`
    transparently — zero `FrameX16` proof needed because `CallSpec` excludes `x16` by type. -/
theorem veneerLoaded_unwindFnSpecAt {env : UnwindEnv} {v tgt : BitVec 64}
    {spec : CallSpec} :
    (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v tgt ∗ UnwindFnSpecAt env tgt spec) ⊢
      UnwindFnSpecAt env v spec := by
  refine pure_sepConj_elim_left fun halign => ?_
  have hok : UnwindAbiCallOk env.onExit env.onUnwind tgt
      (VeneerLoaded v tgt ∗ UnwindFnSpecAt env tgt spec)
      spec.toAbiSpec spec.sig.flavor :=
    unwindAbiCallOk_of_unwindFnSpecAt (sepConj_elim_right _ _)
  have hven : (VeneerLoaded v tgt ∗ UnwindFnSpecAt env tgt spec) ⊢ VeneerLoaded v tgt :=
    sepConj_elim_left _ _
  exact unwindFnSpecAt_of_unwindAbiCallOk
    (veneerLoaded_unwindAbiCallOk hven spec.toAbiSpec_frameX16 hok halign)

private abbrev isArm64CallReloc (k : Arm64.Obj.RelocKind) : Prop :=
  k = .call26 ∨ k = .jump26

/-- Transport `UnwindFnSpecAt` across `pl.callTargetAddend` (handles both direct calls and
    range-extension veneers uniformly). -/
theorem atomVeneersLoaded_unwindCallTargetAddend {env : UnwindEnv}
    {atom : CodeAtom} {pl : LinkPlacement} {r : RelocSite} {spec : CallSpec}
    (hmem : r ∈ atom.relocs) (hkind : r.kind = .call26 ∨ r.kind = .jump26) :
    (AtomVeneersLoaded atom pl ∗ UnwindFnSpecAt env (pl.resolveTarget r.target r.addend) spec) ⊢
      UnwindFnSpecAt env (pl.callTargetAddend atom.id r.offset r.target r.addend) spec :=
  atomVeneersLoadedG_callTargetAddend (arch := arm64RelocArch) (isCallReloc := isArm64CallReloc)
    (align := 4) (veneerLoaded := VeneerLoaded) (specAt := fun a => UnwindFnSpecAt env a spec)
    hmem hkind (fun _ _ => veneerLoaded_unwindFnSpecAt)

end AtomSep.ABI.V2
