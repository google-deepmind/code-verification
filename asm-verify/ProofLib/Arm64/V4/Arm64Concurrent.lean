/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.WP.Concurrent
public import ProofLib.Arm64.V4.Arm64V4Arch
public import ProofLib.Arm64.V4.Arm64Abi
public import ProofLib.Arm64.ABI.V2.FnSpecAt
public import ProofLib.Arm64.Logic.ABI

import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.BV.MemEval

/-!
# AArch64 ProofLib V4 Concurrent Iris Bridge & LSE Spinlock (`ProofLib.Arm64.V4.Arm64Concurrent`)

- **Layer / Role**: Untrusted AArch64 ProofLib V4 concurrency backend (`prooflib-arm64`,
  `Role::Proof`, `0` TCB edits).
- **Exports**:
  1. `arm64V4ConcLogic`: concrete `V4ConcLogic AtomSep.SepProp arm64V4Arch.logic` backed directly
     by `AtomSep.later`, `AtomSep.fupd`, `AtomSep.inv`, `AtomSep.SepTimeless`, `AtomSep.Objective`,
     and `AtomSep.loeb`, plus 1-line specialization `wpFnTerm_to_wpFnConc_arm64`.
  2. Zero-cost lifting of unmodified sequential V1/V2/V4 subroutine proofs into concurrent threads
     (`ConcAbiCallOk`, `ConcFnSpecAt`, `reaches_to_mtWp_frame`, `abiCallOk_to_concAbiCallOk`,
     `abiCallOk_to_mtWp`, `arm64CcCallOk_to_mtWp`, `fnSpecAt_to_concFnSpecAt`, `fnSpecAt_to_mtWp`).
  3. Reusable verified AArch64 LSE `CASAL`/`STLR` spinlock (`spinlockInv`, `spinlock_alloc`,
     `spinlock_acquire` via `MtWp.loeb_at` + `WpOneStep.inv_open_timeless`, and `spinlock_release`
     via `WpOneStep.inv_open_timeless`).
-/

set_option autoImplicit false

namespace ProofLib.Arm64.V4

open _root_.Arm64
open _root_.Arm64.Process
open ProofLib.V4
open AtomSep
open AtomSep.ABI.V2

public section

/-! ## 1. Concrete AArch64 `V4ConcLogic` Instance (`arm64V4ConcLogic`) -/

/-- Concrete AArch64 Iris concurrency algebra backing `ProofLib.V4.wpFnConc` with the unified
    `AtomSep.SepProp` logic (`later`, `fupd`, `inv`, `SepTimeless`, `Objective`, `loeb`). -/
@[expose] def arm64V4ConcLogic : V4ConcLogic SepProp arm64V4Arch.logic where
  Mask := Mask
  Namespace := Namespace
  nsMask := Namespace.mask
  maskTop := Mask.top
  maskEmpty := Mask.empty
  maskSub := Mask.sub
  maskDiff := Mask.diff
  later := later
  fupd := fupd
  inv := inv
  IsTimeless := SepTimeless
  IsObjective := Objective
  later_intro := fun {P} => later_intro P
  later_mono := fun h => later_mono h
  later_sep := fun {P Q} => Entails.of_eq (later_sep P Q).symm
  loeb := fun h => loeb h
  fupd_intro := fun {E P} => fupd_intro E P
  fupd_mono := fun h => fupd_mono h
  fupd_trans := fun {_ _ _ P} => fupd_trans P
  fupd_frame_r := fun {E1 E2 P R} => fupd_frame_r E1 E2 P R
  bupd_fupd := fun {E P} => bupd_fupd E P
  inv_pers := fun N I => sepPersistent_inv N I
  inv_alloc := fun N E I hObj => @inv_alloc N E I hObj
  inv_acc := fun N E hSub I hObj => @inv_acc N E hSub I hObj
  timeless_inv_acc := fun N E hSub I hObj hTl => @inv_acc_timeless N E hSub I hObj hTl

@[simp] theorem arm64V4ConcLogic_maskTop : arm64V4ConcLogic.maskTop = Mask.top := rfl
@[simp] theorem arm64V4ConcLogic_maskEmpty : arm64V4ConcLogic.maskEmpty = Mask.empty := rfl
@[simp] theorem arm64V4ConcLogic_nsMask (N : Namespace) :
    arm64V4ConcLogic.nsMask N = N.mask := rfl
@[simp] theorem arm64V4ConcLogic_later (P : SepProp) : arm64V4ConcLogic.later P = (▷ P) := rfl
@[simp] theorem arm64V4ConcLogic_fupd (E1 E2 : Mask) (P : SepProp) :
    arm64V4ConcLogic.fupd E1 E2 P = (|={E1,E2}=> P) := rfl
@[simp] theorem arm64V4ConcLogic_inv (N : Mask) (I : SepProp) :
    arm64V4ConcLogic.inv N I = inv N I := rfl

/-- Zero-cost lifting from any sequential AArch64 V4 `wpBlockTerm` proof to concurrent
    `wpBlockConc` over `arm64V4ConcLogic`. -/
theorem wpBlockTerm_to_wpBlockConc_arm64 {lm : LeakModel} {envCtx : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    (blkId : BlockId) (args : List Val) :
    wpBlockTerm arm64V4Arch lm envCtx cfg fn ab post tailPost onExit blkId args ⊢
      wpBlockConc arm64V4Arch arm64V4ConcLogic lm envCtx cfg fn ab post tailPost onExit blkId args :=
  wpBlockTerm_to_wpBlockConc arm64V4Arch arm64V4ConcLogic lm envCtx cfg fn ab post tailPost onExit
    blkId args

/-- Zero-cost 1-line lifting from any sequential AArch64 V4 `wpFnTerm` proof to concurrent
    `wpFnConc` over `arm64V4ConcLogic`. -/
theorem wpFnTerm_to_wpFnConc_arm64 {lm : LeakModel} {envCtx : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    (entryArgs : List Val) :
    wpFnTerm arm64V4Arch lm envCtx cfg fn ab post tailPost onExit entryArgs ⊢
      wpFnConc arm64V4Arch arm64V4ConcLogic lm envCtx cfg fn ab post tailPost onExit entryArgs :=
  wpFnTerm_to_wpFnConc arm64V4Arch arm64V4ConcLogic lm envCtx cfg fn ab post tailPost onExit
    entryArgs

/-! ## 2. Zero-Cost Lifting of Unmodified V1 / V2 / V4 Subroutines into `MtWp` -/

/-- Lift any `Reaches onExit pc P post` proof directly into `MtWp onExit Mask.top pc` with an
    arbitrary concurrent frame `R` (e.g., invariants, ghost tokens, or lock-protected state). -/
theorem reaches_to_mtWp_frame {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp} (R : SepProp)
    (hr : Reaches onExit pc P post) :
    (concMode ∗ P ∗ R ∗ (∀ₛ pc', (post pc' ∗ R) -∗ MtWp onExit Mask.top pc')) ⊢
      MtWp onExit Mask.top pc :=
  Entails.trans (by sep_perm) (Reaches.frame R hr).to_mtWp

/-- Concurrent AAPCS64 procedure-call contract: invoking `entry` from ANY concurrent thread with
    an arbitrary concurrent frame `R` satisfies `MtWp onExit Mask.top entry` and returns to
    `rb.x30` preserving callee-saved registers, caller stack, and `R`. -/
@[expose] def ConcAbiCallOk (onExit : ProcessOutcome → Prop) (entry : BitVec 64)
    (ctx : SepProp) (spec : AbiSpec) (flavor : AbiFlavor := .sysv) : Prop :=
  ∀ (rb : MachineRegs) (cap : Nat) (R : SepProp),
    rb.sp.toNat % 16 = 0 →
    spec.stackNeed ≤ cap →
    (concMode ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb ∗ R ∗
      ((∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb' ∗ R) -∗
        MtWp onExit Mask.top rb.x30)) ⊢
    MtWp onExit Mask.top entry

/-- First-class persistent concurrent AAPCS64 function contract at `entry` in `MtWp`. -/
@[expose] def ConcFnSpecAt (onExit : ProcessOutcome → Prop) (entry : BitVec 64)
    (spec : CallSpec) : SepProp :=
  □ (∀ₛ (rb : MachineRegs) (cap : Nat) (R : SepProp),
    ⌜rb.sp.toNat % 16 = 0 ∧ spec.sig.stackNeed ≤ cap⌝ -∗
    concMode -∗
    regsOwn rb -∗
    StackBelow rb.sp cap -∗
    spec.pre (spec.sig.readArgs rb) -∗
    R -∗
    ((∃ₛ rb', ⌜CalleeSavedPreservedFor spec.sig.flavor rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗
        spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb') ∗ R) -∗
      MtWp onExit Mask.top rb.x30) -∗
    MtWp onExit Mask.top entry)

instance instSepPersistentConcFnSpecAt (onExit : ProcessOutcome → Prop) (entry : BitVec 64)
    (spec : CallSpec) : SepPersistent (ConcFnSpecAt onExit entry spec) := by
  unfold ConcFnSpecAt; infer_instance

private theorem lift_ret_cont {onExit : ProcessOutcome → Prop} {retPc : BitVec 64}
    {Post1 Post2 : MachineRegs → SepProp} {R : SepProp}
    (hEq : ∀ rb', (Post1 rb' ∗ R) = Post2 rb') :
    ((∃ₛ rb', Post2 rb') -∗ MtWp onExit Mask.top retPc) ⊢
      (∀ₛ pc', ((⌜pc' = retPc⌝ ∗ ∃ₛ rb', Post1 rb') ∗ R) -∗ MtWp onExit Mask.top pc') := by
  refine sepForall_intro fun pc' => sepImp_intro ?_
  have h1 :
      (((∃ₛ rb', Post2 rb') -∗ MtWp onExit Mask.top retPc) ∗
        ((⌜pc' = retPc⌝ ∗ ∃ₛ rb', Post1 rb') ∗ R)) ⊢
      (⌜pc' = retPc⌝ ∗
        (((∃ₛ rb', Post2 rb') -∗ MtWp onExit Mask.top retPc) ∗ ((∃ₛ rb', Post1 rb') ∗ R))) := by
    sep_perm
  refine Entails.trans h1 (pure_sepConj_elim_left fun hpc => ?_)
  subst hpc
  refine Entails.trans (sepConj_mono_right _ ?_) (sepImp_elim (Entails.refl _))
  rw [sepExists_sepConj_left]
  exact sepExists_mono fun rb' => Entails.of_eq (hEq rb')

/-- Zero-cost 1-line lifter from ANY unmodified `AbiCallOk` proof (V1, V2, or V4) to
    `ConcAbiCallOk`. -/
theorem abiCallOk_to_concAbiCallOk {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} {flavor : AbiFlavor}
    (hok : AbiCallOk onExit entry ctx spec flavor) :
    ConcAbiCallOk onExit entry ctx spec flavor := by
  intro rb cap R hsp hcap
  have hReach := (AbiCallOk.def_iff.mp hok) rb cap hsp hcap
  let K := (∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
    regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb' ∗ R) -∗ MtWp onExit Mask.top rb.x30
  have hPrep :
      (concMode ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb ∗ R ∗ K) ⊢
      (concMode ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb) ∗ R ∗ K) := by
    sep_perm
  refine Entails.trans hPrep
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (lift_ret_cont (Post1 := fun rb' => ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb')
        (fun _ => by simp only [sepConj_assoc])))))
      (reaches_to_mtWp_frame R hReach))

/-- Zero-cost lifter from ANY unmodified `AbiCallOk` proof directly into `MtWp onExit Mask.top entry`
    with an arbitrary concurrent frame `R`. -/
theorem abiCallOk_to_mtWp {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} {flavor : AbiFlavor}
    (hok : AbiCallOk onExit entry ctx spec flavor)
    (rb : MachineRegs) (cap : Nat) (R : SepProp)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : spec.stackNeed ≤ cap) :
    (concMode ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb ∗ R ∗
      ((∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb' ∗ R) -∗
        MtWp onExit Mask.top rb.x30)) ⊢
    MtWp onExit Mask.top entry :=
  abiCallOk_to_concAbiCallOk hok rb cap R hsp hcap

/-- Zero-cost lifter from ANY unmodified V4 `Arm64CcCallOk` proof directly into
    `MtWp onExit Mask.top entry` with an arbitrary concurrent frame `R`. -/
theorem arm64CcCallOk_to_mtWp {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {cc : CallConv Arm64Loc} {stackNeed : Nat} {spec : V4CallSpec SepProp}
    (hok : Arm64CcCallOk onExit entry ctx cc stackNeed spec)
    (rb : MachineRegs) (cap : Nat) (R : SepProp)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : stackNeed ≤ cap) :
    (concMode ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre (readCallConvArgs cc rb) ∗ R ∗
      ((∃ₛ rb', ⌜CallConvPreserved cc rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ∗ R) -∗
        MtWp onExit Mask.top rb.x30)) ⊢
    MtWp onExit Mask.top entry := by
  let K := (∃ₛ rb', ⌜CallConvPreserved cc rb rb'⌝ ∗
    regsOwn rb' ∗ StackBelow rb.sp cap ∗
    spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ∗ R) -∗ MtWp onExit Mask.top rb.x30
  have hPrep :
      (concMode ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre (readCallConvArgs cc rb) ∗ R ∗ K) ⊢
      (concMode ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre (readCallConvArgs cc rb)) ∗ R ∗ K) := by
    sep_perm
  refine Entails.trans hPrep
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (lift_ret_cont (Post1 := fun rb' => ⌜CallConvPreserved cc rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb'))
        (fun _ => by simp only [sepConj_assoc])))))
      (reaches_to_mtWp_frame R (hok rb cap hsp hcap)))

/-- Zero-cost lifter from ANY unmodified ABI V2 `FnSpecAt` directly into `MtWp onExit Mask.top entry`
    with an arbitrary concurrent frame `R`. -/
theorem fnSpecAt_to_mtWp {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {spec : CallSpec} (rb : MachineRegs) (cap : Nat) (R : SepProp)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : spec.sig.stackNeed ≤ cap) :
    (concMode ∗ FnSpecAt onExit entry spec ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      spec.pre (spec.sig.readArgs rb) ∗ R ∗
      ((∃ₛ rb', ⌜CalleeSavedPreservedFor spec.sig.flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb') ∗ R) -∗
        MtWp onExit Mask.top rb.x30)) ⊢
    MtWp onExit Mask.top entry :=
  abiCallOk_to_mtWp (fnSpecAt_iff_abiCallOk.mp (Entails.refl _)) rb cap R hsp hcap

/-- Zero-cost persistent upgrade from ABI V2 `FnSpecAt` to concurrent `ConcFnSpecAt`. -/
theorem fnSpecAt_to_concFnSpecAt {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {spec : CallSpec} :
    FnSpecAt onExit entry spec ⊢ ConcFnSpecAt onExit entry spec := by
  unfold ConcFnSpecAt
  rw [← pers_eq_self (FnSpecAt onExit entry spec)]
  refine pers_mono (sepForall_intro fun rb => sepForall_intro fun cap => sepForall_intro fun R => ?_)
  refine sepImp_intro ?_; rw [sepConj_comm]
  refine pure_sepConj_elim_left fun ⟨hsp, hcap⟩ => ?_
  refine sepImp_intro (sepImp_intro (sepImp_intro (sepImp_intro (sepImp_intro (sepImp_intro ?_)))))
  exact Entails.trans (by sep_perm) (fnSpecAt_to_mtWp rb cap R hsp hcap)

/-! ## 3. Ergonomic `WpOneStep` → `MtWp` Composition Helpers -/

/-- Execute a single returning `WpOneStep` step at `pc` advancing to `nextPc` and continue with
    `MtWp onExit E nextPc` while framing `F`. -/
theorem wpOneStep_bind_some_mtWp {onExit : ProcessOutcome → Prop} {E : Mask}
    {pc nextPc : BitVec 64} {P Q F : SepProp}
    (hstep : P ⊢ WpOneStep onExit E pc (fun opc => ⌜opc = some nextPc⌝ ∗ Q))
    (hcont : (Q ∗ F) ⊢ MtWp onExit E nextPc) :
    (P ∗ F) ⊢ MtWp onExit E pc := by
  refine Entails.trans (sepConj_mono_left F hstep)
    (Entails.trans (WpOneStep.frame_r F) (Entails.trans (WpOneStep.mono fun opc => ?_) WpOneStep.to_mtWp))
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hopc => ?_
  subst hopc
  exact hcont

/-- Execute a single returning `WpOneStep` step at `pc` advancing to `nextPc`, stripping one `▷`
    off a framed later resource `▷ L` (such as a Löb induction hypothesis). -/
theorem wpOneStep_later_bind_some_mtWp {onExit : ProcessOutcome → Prop} {E : Mask}
    {pc nextPc : BitVec 64} {P Q L F : SepProp}
    (hstep : P ⊢ WpOneStep onExit E pc (fun opc => ⌜opc = some nextPc⌝ ∗ Q))
    (hcont : (Q ∗ L ∗ F) ⊢ MtWp onExit E nextPc) :
    (P ∗ (▷ L) ∗ F) ⊢ MtWp onExit E pc := by
  have hPre : (P ∗ (▷ L) ∗ F) ⊢ ((P ∗ F) ∗ (▷ L)) := by sep_perm
  refine Entails.trans hPre
    (Entails.trans (sepConj_mono_left (▷ L) (Entails.trans (sepConj_mono_left F hstep) (WpOneStep.frame_r F)))
      (Entails.trans (WpOneStep.later_frame L) (Entails.trans (WpOneStep.mono fun opc => ?_) WpOneStep.to_mtWp)))
  rw [sepConj_assoc, sepConj_assoc]
  refine pure_sepConj_elim_left fun hopc => ?_
  subst hopc
  exact Entails.trans (by sep_perm) hcont

/-! ## 4. Reusable Verified AArch64 LSE Spinlock (`CASAL` + `STLR`) -/

/-- Spinlock invariant at 4-byte aligned `lockAddr` protecting arbitrary thread-independent
    timeless resource `R`: either unlocked (`0`) together with `R`, or locked (`1`). -/
@[expose] def spinlockInv (lockAddr : BitVec 64) (R : SepProp) : SepProp :=
  (ptsTo lockAddr .full (leBytes32 0#32) ∗ R) ∨ₛ ptsTo lockAddr .full (leBytes32 1#32)

instance objective_spinlockInv (lockAddr : BitVec 64) (R : SepProp) [Objective R] :
    Objective (spinlockInv lockAddr R) := by
  unfold spinlockInv; infer_instance

instance sepTimeless_spinlockInv (lockAddr : BitVec 64) (R : SepProp) [SepTimeless R] :
    SepTimeless (spinlockInv lockAddr R) := by
  unfold spinlockInv; infer_instance

/-- Allocate a fresh spinlock invariant `inv N.mask (spinlockInv lockAddr R)` from an initially
    unlocked 32-bit word (`0`) and protected resource `R`. -/
theorem spinlock_alloc (N : Namespace) (E : Mask) (lockAddr : BitVec 64) (R : SepProp)
    [Objective R] :
    (ptsTo lockAddr .full (leBytes32 0#32) ∗ R) ⊢ |={E,E}=> inv N.mask (spinlockInv lockAddr R) :=
  Entails.trans (sepOr_intro_left _ _) (inv_alloc_now N E (spinlockInv lockAddr R))

/-- `MOVZ W1, #0` (`0x52800001`). -/
@[expose] def spinlockMovZeroWord : BitVec 32 := 0x52800001#32
/-- `MOVZ W2, #1` (`0x52800022`). -/
@[expose] def spinlockMovOneWord : BitVec 32 := 0x52800022#32
/-- `CASAL W1, W2, [X0]` (`0x88e1fc02`). -/
@[expose] def spinlockCasalWord : BitVec 32 := 0x88e1fc02#32
/-- `CBNZ W1, #-12` (`0x35ffffa1`, branches from `pc + 12` back to `pc`). -/
@[expose] def spinlockCbnzLoopWord : BitVec 32 := 0x35ffffa1#32
/-- `STLR WZR, [X0]` (`0x889ffc1f`, atomic release store of `0` to `[X0]`). -/
@[expose] def spinlockStlrZeroWord : BitVec 32 := 0x889ffc1f#32

/-- Persistent code bundle for the 4-instruction LSE spinlock acquire loop starting at `pc`:
    `MOVZ W1, #0; MOVZ W2, #1; CASAL W1, W2, [X0]; CBNZ W1, #-12`. -/
@[expose] def spinlockAcquireCode (pc : BitVec 64) : SepProp :=
  codeAt pc (leBytes32 spinlockMovZeroWord) ∗
  codeAt (pc + 4#64) (leBytes32 spinlockMovOneWord) ∗
  codeAt (pc + 8#64) (leBytes32 spinlockCasalWord) ∗
  codeAt (pc + 12#64) (leBytes32 spinlockCbnzLoopWord)

instance instSepPersistentSpinlockAcquireCode (pc : BitVec 64) :
    SepPersistent (spinlockAcquireCode pc) := by
  unfold spinlockAcquireCode; infer_instance

private theorem decode_spinlockMovZero :
    Arm64.decode spinlockMovZeroWord = some (.moveWide .W32 .MOVZ (.gpr 1#5) 0#16 0) := by
  decide

private theorem decode_spinlockMovOne :
    Arm64.decode spinlockMovOneWord = some (.moveWide .W32 .MOVZ (.gpr 2#5) 1#16 0) := by
  decide

private theorem decode_spinlockCasal :
    Arm64.decode spinlockCasalWord = some (.cas .W32 true true (.gpr 1#5) (.gpr 0#5) (.gpr 2#5)) := by
  decide

private theorem decode_spinlockCbnzLoop :
    Arm64.decode spinlockCbnzLoopWord = some (.cbz .W32 true (.gpr 1#5) 0xfffffffffffffff4#64) := by
  decide

private theorem decode_spinlockStlrZero :
    Arm64.decode spinlockStlrZeroWord = some (.ldarStlr .W32 false (.gpr 0#5) .xzr) := by
  decide

private theorem step_movz_w1_zero {onExit : ProcessOutcome → Prop} {E : Mask}
    {pc : BitVec 64} {rb : MachineRegs} (hpc : pc.toNat % 4 = 0) :
    (codeAt pc (leBytes32 spinlockMovZeroWord) ∗ regsOwn rb) ⊢
      WpOneStep onExit E pc (fun opc => ⌜opc = some (pc + 4#64)⌝ ∗ regsOwn { rb with x1 := 0#64 }) := by
  refine WpOneStep.step_pure_instr hpc decode_spinlockMovZero (fun s hrun hpcEq hrb => ?_)
  have hreg : MachineRegs.ofState (execInstPure (.moveWide .W32 .MOVZ (.gpr 1#5) 0#16 0) s) =
      { rb with x1 := 0#64 } := by
    simp only [execInstPure, execMoveWide, MachineRegs.ofState_advancePC,
      MachineRegs.ofState_writeReg, hrb]
    rfl
  exact ⟨hrun, congrArg (· + 4#64) hpcEq, hreg,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_movz_w2_one {onExit : ProcessOutcome → Prop} {E : Mask}
    {pc : BitVec 64} {rb : MachineRegs} (hpc : pc.toNat % 4 = 0) :
    (codeAt pc (leBytes32 spinlockMovOneWord) ∗ regsOwn rb) ⊢
      WpOneStep onExit E pc (fun opc => ⌜opc = some (pc + 4#64)⌝ ∗ regsOwn { rb with x2 := 1#64 }) := by
  refine WpOneStep.step_pure_instr hpc decode_spinlockMovOne (fun s hrun hpcEq hrb => ?_)
  have hreg : MachineRegs.ofState (execInstPure (.moveWide .W32 .MOVZ (.gpr 2#5) 1#16 0) s) =
      { rb with x2 := 1#64 } := by
    simp only [execInstPure, execMoveWide, MachineRegs.ofState_advancePC,
      MachineRegs.ofState_writeReg, hrb]
    rfl
  exact ⟨hrun, congrArg (· + 4#64) hpcEq, hreg,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_cbnz_w1_zero {onExit : ProcessOutcome → Prop} {E : Mask}
    {pc : BitVec 64} {rb : MachineRegs} (hpc : pc.toNat % 4 = 0) (hx1 : rb.x1 = 0#64) :
    (codeAt pc (leBytes32 spinlockCbnzLoopWord) ∗ regsOwn rb) ⊢
      WpOneStep onExit E pc (fun opc => ⌜opc = some (pc + 4#64)⌝ ∗ regsOwn rb) := by
  refine WpOneStep.step_pure_instr hpc decode_spinlockCbnzLoop (fun s hrun hpcEq hrb => ?_)
  have hr1 : s.readReg .W32 (.gpr 1#5) = 0#64 := by
    rw [← MachineRegs.readReg_ofState, hrb]; simp [MachineRegs.readReg, MachineRegs.readReg32,
      MachineRegs.readReg64, MachineRegs.readGpr, hx1]
  simp only [execInstPure, hr1, beq_self_eq_true, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  exact ⟨hrun, congrArg (· + 4#64) hpcEq, by rw [MachineRegs.ofState_advancePC, hrb],
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem setPC_fields_preserved (s : State) (npc : BitVec 64) {rb : MachineRegs}
    (hrun : s.status = .Running) (hrb : MachineRegs.ofState s = rb) :
    let s' := s.setPC npc
    s'.status = .Running ∧ s'.pc = npc ∧ MachineRegs.ofState s' = rb ∧
    s'.mem = s.mem ∧ s'.tpidrEl0 = s.tpidrEl0 ∧ s'.brkStart = s.brkStart ∧
    s'.brk = s.brk ∧ s'.physMemAvail = s.physMemAvail ∧ s'.fs = s.fs ∧
    s'.trace = s.trace ∧ s'.sigActions = s.sigActions ∧ s'.sigAltStack = s.sigAltStack ∧
    s'.sigMask = s.sigMask ∧ s'.sigPending = s.sigPending ∧ s'.exclFails = s.exclFails :=
  ⟨hrun, rfl, by rw [MachineRegs.ofState_setPC, hrb],
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_cbnz_w1_one {onExit : ProcessOutcome → Prop} {E : Mask}
    {pc : BitVec 64} {rb : MachineRegs} (hpc : pc.toNat % 4 = 0) (hx1 : rb.x1 = 1#64) :
    (codeAt pc (leBytes32 spinlockCbnzLoopWord) ∗ regsOwn rb) ⊢
      WpOneStep onExit E pc (fun opc => ⌜opc = some (pc + 0xfffffffffffffff4#64)⌝ ∗ regsOwn rb) := by
  refine WpOneStep.step_pure_instr hpc decode_spinlockCbnzLoop (fun s hrun hpcEq hrb => ?_)
  have hr1 : s.readReg .W32 (.gpr 1#5) = 1#64 := by
    rw [← MachineRegs.readReg_ofState, hrb]; simp [MachineRegs.readReg, MachineRegs.readReg32,
      MachineRegs.readReg64, MachineRegs.readGpr, hx1]
  simp only [execInstPure, hr1, show (1#64 == 0#64) = false by decide,
    show (false != true) = true by decide, ↓reduceIte]
  rw [hpcEq]
  exact setPC_fields_preserved s (pc + 0xfffffffffffffff4#64) hrun hrb

private theorem mem_readSized_w32_zero (m : Memory) (ea : BitVec 64)
    (hread8 : ∀ (i : Nat) (hi : i < 4), m.read8 (ea + BitVec.ofNat 64 i) = (leBytes32 0#32)[i]'(by simp [leBytes32]; omega)) :
    m.readSized .W32 false ea = 0#64 := by
  rw [mem_readSized_zero m ea (leBytes32 0#32)
    (fun i hi => hread8 i (by simpa [leBytes32] using hi)) .W32 false (by simp [leBytes32, MemWidth.bytes])]
  decide

private theorem mem_readSized_w32_one (m : Memory) (ea : BitVec 64)
    (hread8 : ∀ (i : Nat) (hi : i < 4), m.read8 (ea + BitVec.ofNat 64 i) = (leBytes32 1#32)[i]'(by simp [leBytes32]; omega)) :
    m.readSized .W32 false ea = 1#64 := by
  rw [mem_readSized_zero m ea (leBytes32 1#32)
    (fun i hi => hread8 i (by simpa [leBytes32] using hi)) .W32 false (by simp [leBytes32, MemWidth.bytes])]
  decide

private theorem mem_writeSized_w32_leBytes32 (m : Memory) (ea : BitVec 64) (v : BitVec 64) :
    m.writeSized .W32 ea v = m.writeBytes ea (leBytes32 (v.truncate 32)) := by
  rw [mem_writeSized_eq_writeBytes]
  rfl

private theorem isAligned_w32_of_mod4 {ea : BitVec 64} (h : ea.toNat % 4 = 0) :
    MemWidth.W32.isAligned ea = true := by
  simp only [MemWidth.isAligned, beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  have h3 : (ea.toNat &&& 3) = ea.toNat % 4 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod ea.toNat 2
  simpa [BitVec.toNat_and, h3] using h

private theorem step_casal_w32_unlocked {onExit : ProcessOutcome → Prop} {E : Mask}
    {pc lockAddr : BitVec 64} {rb : MachineRegs}
    (hpc : pc.toNat % 4 = 0) (hlock : lockAddr.toNat % 4 = 0)
    (hx0 : rb.x0 = lockAddr) (hx1 : rb.x1 = 0#64) (hx2 : rb.x2 = 1#64) :
    (codeAt pc (leBytes32 spinlockCasalWord) ∗ cpuLse ∗ regsOwn rb ∗ ptsTo lockAddr .full (leBytes32 0#32)) ⊢
      WpOneStep onExit E pc (fun opc =>
        ⌜opc = some (pc + 4#64)⌝ ∗ regsOwn { rb with x1 := 0#64 } ∗ ptsTo lockAddr .full (leBytes32 1#32)) := by
  have hstep := WpOneStep.step_cas_ptsTo (onExit := onExit) (E := E) (pc := pc) (ea := lockAddr)
    (word := spinlockCasalWord) (sz := .W32) (acq := true) (rel := true)
    (rs := .gpr 1#5) (rn := .gpr 0#5) (rt := .gpr 2#5) (rb := rb)
    (oldBs := leBytes32 0#32) (newBs := leBytes32 1#32) (oldVal := 0#64)
    hpc decode_spinlockCasal
    (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx0]) rfl
    (isAligned_w32_of_mod4 hlock) (by simp [leBytes32, MemWidth.bytes]) (by simp [leBytes32, MemWidth.bytes])
    (fun m _ hr8 => mem_readSized_w32_zero m lockAddr hr8)
    (by
      have hr1 : rb.readReg64 (.gpr 1#5) = 0#64 := by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx1]
      have hr2 : rb.readReg64 (.gpr 2#5) = 1#64 := by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx2]
      simp only [hr1, hr2, show ((0#64 : BitVec 64).truncate 32).zeroExtend 64 = 0#64 by decide,
        beq_self_eq_true, ↓reduceIte]
      intro m; exact mem_writeSized_w32_leBytes32 m lockAddr 1#64)
  have hrbEq : rb.writeReg .W32 (.gpr 1#5) 0#64 = { rb with x1 := 0#64 } := by
    simp [MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
  simpa only [hrbEq] using hstep

private theorem step_casal_w32_locked {onExit : ProcessOutcome → Prop} {E : Mask}
    {pc lockAddr : BitVec 64} {rb : MachineRegs}
    (hpc : pc.toNat % 4 = 0) (hlock : lockAddr.toNat % 4 = 0)
    (hx0 : rb.x0 = lockAddr) (hx1 : rb.x1 = 0#64) :
    (codeAt pc (leBytes32 spinlockCasalWord) ∗ cpuLse ∗ regsOwn rb ∗ ptsTo lockAddr .full (leBytes32 1#32)) ⊢
      WpOneStep onExit E pc (fun opc =>
        ⌜opc = some (pc + 4#64)⌝ ∗ regsOwn { rb with x1 := 1#64 } ∗ ptsTo lockAddr .full (leBytes32 1#32)) := by
  have hstep := WpOneStep.step_cas_ptsTo (onExit := onExit) (E := E) (pc := pc) (ea := lockAddr)
    (word := spinlockCasalWord) (sz := .W32) (acq := true) (rel := true)
    (rs := .gpr 1#5) (rn := .gpr 0#5) (rt := .gpr 2#5) (rb := rb)
    (oldBs := leBytes32 1#32) (newBs := leBytes32 1#32) (oldVal := 1#64)
    hpc decode_spinlockCasal
    (by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx0]) rfl
    (isAligned_w32_of_mod4 hlock) (by simp [leBytes32, MemWidth.bytes]) (by simp [leBytes32, MemWidth.bytes])
    (fun m _ hr8 => mem_readSized_w32_one m lockAddr hr8)
    (by
      have hr1 : rb.readReg64 (.gpr 1#5) = 0#64 := by simp [MachineRegs.readReg64, MachineRegs.readGpr, hx1]
      simp only [hr1, show ((0#64 : BitVec 64).truncate 32).zeroExtend 64 = 0#64 by decide,
        show (1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte])
  have hrbEq : rb.writeReg .W32 (.gpr 1#5) 1#64 = { rb with x1 := 1#64 } := by
    simp [MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]
  simpa only [hrbEq] using hstep

private theorem step_stlr_wzr_zero {onExit : ProcessOutcome → Prop} {E : Mask}
    {pc lockAddr : BitVec 64} {rb : MachineRegs} {oldBs : List (BitVec 8)}
    (hpc : pc.toNat % 4 = 0) (hlock : lockAddr.toNat % 4 = 0)
    (hx0 : rb.x0 = lockAddr) (hlen : oldBs.length = 4) :
    (codeAt pc (leBytes32 spinlockStlrZeroWord) ∗ regsOwn rb ∗ ptsTo lockAddr .full oldBs) ⊢
      WpOneStep onExit E pc (fun opc =>
        ⌜opc = some (pc + 4#64)⌝ ∗ regsOwn rb ∗ ptsTo lockAddr .full (leBytes32 0#32)) := by
  have hne : oldBs ≠ [] := by intro h; rw [h] at hlen; cases hlen
  have hVaPull :
      (codeAt pc (leBytes32 spinlockStlrZeroWord) ∗ regsOwn rb ∗ ptsTo lockAddr .full oldBs) ⊢
      ⌜lockAddr.toNat + oldBs.length ≤ Arm64.USER_VA_LIMIT⌝ ∗
      (codeAt pc (leBytes32 spinlockStlrZeroWord) ∗ regsOwn rb ∗ ptsTo lockAddr .full oldBs) :=
    Entails.trans
      (sepConj_mono_right _ (sepConj_mono_right _ (assert_pure_left (ptsTo_va_bound hne))))
      (Entails.of_eq (by sep_perm))
  refine Entails.trans hVaPull (pure_sepConj_elim_left fun hle => ?_)
  have hlt : lockAddr.toNat < 2 ^ 48 := by
    have : Arm64.USER_VA_LIMIT = 2 ^ 48 := rfl
    omega
  refine WpOneStep.step_mem_write_ptsTo hpc decode_spinlockStlrZero
    (by simp [leBytes32, hlen]) (fun s hrun hpcEq hrb hcw => ?_)
  have hea : s.readReg64 (.gpr 0#5) = lockAddr := by
    rw [← MachineRegs.readReg64_ofState, hrb]; simp [MachineRegs.readReg64, MachineRegs.readGpr, hx0]
  have huntag : s.untagDataAddr lockAddr = lockAddr := by
    unfold Arm64.CpuState.untagDataAddr
    split
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and]
      have hm : (0x00ffffffffffffff#64 : BitVec 64).toNat = 2 ^ 56 - 1 := by decide
      rw [hm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
    · rfl
  have hcw4 : s.mem.canWrite lockAddr 4 = true := by simpa [leBytes32] using hcw
  have hwr : s.mem.writeSized .W32 lockAddr (s.readReg64 .xzr) = s.mem.writeBytes lockAddr (leBytes32 0#32) := by
    simpa [CpuState.readReg64] using mem_writeSized_w32_leBytes32 s.mem lockAddr 0#64
  simp only [execInstPure, checkRegSPAligned, hea, huntag, isAligned_w32_of_mod4 hlock, MemWidth.bytes, hcw4,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact ⟨hrun, congrArg (· + 4#64) hpcEq,
    by rw [MachineRegs.ofState_advancePC]; exact hrb, hwr,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Verified LSE `CASAL` spinlock acquire (`MOVZ W1, #0; MOVZ W2, #1; CASAL W1, W2, [X0]; CBNZ W1, #-12`):
    by Löb induction (`MtWp.loeb_at`) and atomic timeless invariant opening (`WpOneStep.inv_open_timeless`),
    spins until `CASAL` observes `0`, flips the lock word to `1`, and transfers protected resource `R`
    to the caller's continuation at `pc + 16#64`. -/
theorem spinlock_acquire {onExit : ProcessOutcome → Prop} {N E : Mask}
    {pc lockAddr : BitVec 64} {R : SepProp} [Objective R] [SepTimeless R]
    {rb : MachineRegs}
    (hsub : Mask.sub N E)
    (hpc : pc.toNat % 4 = 0)
    (hlock : lockAddr.toNat % 4 = 0)
    (hx0 : rb.x0 = lockAddr) :
    (cpuLse ∗
     inv N (spinlockInv lockAddr R) ∗
     spinlockAcquireCode pc ∗
     regsOwn rb ∗
     ((regsOwn { rb with x1 := 0#64, x2 := 1#64 } ∗ R) -∗ MtWp onExit E (pc + 16#64))) ⊢
    MtWp onExit E pc := by
  let invP := inv N (spinlockInv lockAddr R)
  let codeP := spinlockAcquireCode pc
  let K := (regsOwn { rb with x1 := 0#64, x2 := 1#64 } ∗ R) -∗ MtWp onExit E (pc + 16#64)
  let rb01 : MachineRegs := { rb with x1 := 0#64, x2 := 1#64 }
  let rb11 : MachineRegs := { rb with x1 := 1#64, x2 := 1#64 }
  let P := cpuLse ∗ invP ∗ codeP ∗ K ∗ (∃ₛ v1 : BitVec 64, ∃ₛ v2 : BitVec 64, regsOwn { rb with x1 := v1, x2 := v2 })
  have hpc4 : (pc + 4#64).toNat % 4 = 0 := align4_add4 hpc
  have hpc8 : (pc + 8#64).toNat % 4 = 0 := align4_add8 hpc
  have hpc12 : (pc + 12#64).toNat % 4 = 0 := align4_add_mul4 hpc 3
  -- Atomic `CASAL` step opening `inv N (spinlockInv lockAddr R)` at `pc + 8`.
  have hCasalStep :
      (invP ∗ codeAt (pc + 8#64) (leBytes32 spinlockCasalWord) ∗ cpuLse ∗ regsOwn rb01) ⊢
      WpOneStep onExit E (pc + 8#64) (fun opc =>
        ⌜opc = some (pc + 12#64)⌝ ∗ ((regsOwn rb01 ∗ R) ∨ₛ regsOwn rb11)) := by
    refine Entails.trans (sepConj_mono_right _ (sepImp_intro ?_))
      (WpOneStep.inv_open_timeless (I := spinlockInv lockAddr R) hsub)
    unfold spinlockInv
    rw [sepConj_comm, sepOr_sepConj_left]
    refine sepOr_elim ?_ ?_
    · -- Unlocked (`0`): CASAL succeeds, closes invariant with `1`, returns `R`.
      have hPrep : ((ptsTo lockAddr .full (leBytes32 0#32) ∗ R) ∗
          (codeAt (pc + 8#64) (leBytes32 spinlockCasalWord) ∗ cpuLse ∗ regsOwn rb01)) ⊢
          ((codeAt (pc + 8#64) (leBytes32 spinlockCasalWord) ∗ cpuLse ∗ regsOwn rb01 ∗
            ptsTo lockAddr .full (leBytes32 0#32)) ∗ R) := by sep_perm
      refine Entails.trans hPrep
        (Entails.trans (sepConj_mono_left R (step_casal_w32_unlocked hpc8 hlock hx0 rfl rfl))
          (Entails.trans (WpOneStep.frame_r R) (WpOneStep.mono fun opc => ?_)))
      rw [show pc + 8#64 + 4#64 = pc + 12#64 by bv_omega]
      have hMid : ((⌜opc = some (pc + 12#64)⌝ ∗ regsOwn rb01 ∗ ptsTo lockAddr .full (leBytes32 1#32)) ∗ R) ⊢
          (ptsTo lockAddr .full (leBytes32 1#32) ∗ (⌜opc = some (pc + 12#64)⌝ ∗ (regsOwn rb01 ∗ R))) := by sep_perm
      exact Entails.trans hMid (sepConj_mono (sepOr_intro_right _ _) (sepConj_mono_right _ (sepOr_intro_left _ _)))
    · -- Locked (`1`): CASAL fails, closes invariant with `1`, sets `W1 := 1` for retry.
      have hPrep : (ptsTo lockAddr .full (leBytes32 1#32) ∗
          (codeAt (pc + 8#64) (leBytes32 spinlockCasalWord) ∗ cpuLse ∗ regsOwn rb01)) ⊢
          (codeAt (pc + 8#64) (leBytes32 spinlockCasalWord) ∗ cpuLse ∗ regsOwn rb01 ∗
            ptsTo lockAddr .full (leBytes32 1#32)) := by sep_perm
      refine Entails.trans hPrep
        (Entails.trans (step_casal_w32_locked hpc8 hlock hx0 rfl) (WpOneStep.mono fun opc => ?_))
      rw [show pc + 8#64 + 4#64 = pc + 12#64 by bv_omega]
      have hMid : (⌜opc = some (pc + 12#64)⌝ ∗ regsOwn rb11 ∗ ptsTo lockAddr .full (leBytes32 1#32)) ⊢
          (ptsTo lockAddr .full (leBytes32 1#32) ∗ (⌜opc = some (pc + 12#64)⌝ ∗ regsOwn rb11)) := by sep_perm
      exact Entails.trans hMid (sepConj_mono (sepOr_intro_right _ _) (sepConj_mono_right _ (sepOr_intro_right _ _)))
  have hLoop : P ⊢ MtWp onExit E pc := by
    refine MtWp.loeb_at (sepImp_intro ?_)
    let ih := P -∗ MtWp onExit E pc
    -- Unpack `(v1, v2)` from `P`.
    have hUnpack : ((▷ ih) ∗ P) ⊢
        (∃ₛ v1 : BitVec 64, ∃ₛ v2 : BitVec 64,
          (▷ ih) ∗ cpuLse ∗ invP ∗ codeP ∗ K ∗ regsOwn { rb with x1 := v1, x2 := v2 }) := by
      dsimp only [P]
      have h1 : ((▷ ih) ∗ (cpuLse ∗ invP ∗ codeP ∗ K ∗
          (∃ₛ v1 : BitVec 64, ∃ₛ v2 : BitVec 64, regsOwn { rb with x1 := v1, x2 := v2 }))) ⊢
          ((∃ₛ v1 : BitVec 64, ∃ₛ v2 : BitVec 64, regsOwn { rb with x1 := v1, x2 := v2 }) ∗
            ((▷ ih) ∗ cpuLse ∗ invP ∗ codeP ∗ K)) := by sep_perm
      refine Entails.trans h1 ?_
      rw [sepExists_sepConj_left]; refine sepExists_mono fun v1 => ?_
      rw [sepExists_sepConj_left]; refine sepExists_mono fun v2 => by sep_perm
    refine Entails.trans hUnpack (sepExists_elim fun v1 => sepExists_elim fun v2 => ?_)
    -- Duplicate persistent `cpuLse`, `codeP`, and `invP` for both this iteration and any retry.
    have hDup : ((▷ ih) ∗ cpuLse ∗ invP ∗ codeP ∗ K ∗ regsOwn { rb with x1 := v1, x2 := v2 }) ⊢
        ((codeAt pc (leBytes32 spinlockMovZeroWord) ∗ regsOwn { rb with x1 := v1, x2 := v2 }) ∗
          (▷ ih) ∗ (cpuLse ∗ cpuLse ∗ invP ∗ invP ∗ codeP ∗
            codeAt (pc + 4#64) (leBytes32 spinlockMovOneWord) ∗
            codeAt (pc + 8#64) (leBytes32 spinlockCasalWord) ∗
            codeAt (pc + 12#64) (leBytes32 spinlockCbnzLoopWord) ∗ K)) := by
      have h0 : cpuLse ⊢ cpuLse ∗ cpuLse := Entails.of_eq (pers_dup cpuLse)
      have h1 : invP ⊢ invP ∗ invP := Entails.of_eq (pers_dup invP)
      have h2 : codeP ⊢ codeP ∗ codeP := Entails.of_eq (pers_dup codeP)
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono h0 (sepConj_mono h1 (sepConj_mono_left _ h2)))) ?_
      dsimp only [codeP, spinlockAcquireCode]
      sep_perm
    -- Step 1: `MOVZ W1, #0` strips `▷` off `ih`.
    refine Entails.trans hDup (wpOneStep_later_bind_some_mtWp
      (step_movz_w1_zero (rb := { rb with x1 := v1, x2 := v2 }) hpc) ?_)
    -- Step 2: `MOVZ W2, #1` at `pc + 4`.
    have hStep2Pre :
        (regsOwn { rb with x1 := 0#64, x2 := v2 } ∗ ih ∗
          (cpuLse ∗ cpuLse ∗ invP ∗ invP ∗ codeP ∗
            codeAt (pc + 4#64) (leBytes32 spinlockMovOneWord) ∗
            codeAt (pc + 8#64) (leBytes32 spinlockCasalWord) ∗
            codeAt (pc + 12#64) (leBytes32 spinlockCbnzLoopWord) ∗ K)) ⊢
        ((codeAt (pc + 4#64) (leBytes32 spinlockMovOneWord) ∗ regsOwn { rb with x1 := 0#64, x2 := v2 }) ∗
          (ih ∗ cpuLse ∗ cpuLse ∗ invP ∗ invP ∗ codeP ∗
            codeAt (pc + 8#64) (leBytes32 spinlockCasalWord) ∗
            codeAt (pc + 12#64) (leBytes32 spinlockCbnzLoopWord) ∗ K)) := by sep_perm
    refine Entails.trans hStep2Pre (wpOneStep_bind_some_mtWp
      (step_movz_w2_one (rb := { rb with x1 := 0#64, x2 := v2 }) hpc4) ?_)
    rw [show pc + 4#64 + 4#64 = pc + 8#64 by bv_omega]
    -- Step 3: `CASAL W1, W2, [X0]` at `pc + 8`.
    have hStep3Pre :
        (regsOwn rb01 ∗
          (ih ∗ cpuLse ∗ cpuLse ∗ invP ∗ invP ∗ codeP ∗
            codeAt (pc + 8#64) (leBytes32 spinlockCasalWord) ∗
            codeAt (pc + 12#64) (leBytes32 spinlockCbnzLoopWord) ∗ K)) ⊢
        ((invP ∗ codeAt (pc + 8#64) (leBytes32 spinlockCasalWord) ∗ cpuLse ∗ regsOwn rb01) ∗
          (ih ∗ cpuLse ∗ invP ∗ codeP ∗ codeAt (pc + 12#64) (leBytes32 spinlockCbnzLoopWord) ∗ K)) := by sep_perm
    refine Entails.trans hStep3Pre (wpOneStep_bind_some_mtWp hCasalStep ?_)
    -- Step 4: `CBNZ W1, #-12` at `pc + 12` branches on CASAL result.
    rw [sepOr_sepConj_left]
    refine sepOr_elim ?_ ?_
    · -- Acquired (`W1 = 0`): fall through to `pc + 16` with `R` and invoke caller continuation `K`.
      have hAcqPre : ((regsOwn rb01 ∗ R) ∗
          (ih ∗ cpuLse ∗ invP ∗ codeP ∗ codeAt (pc + 12#64) (leBytes32 spinlockCbnzLoopWord) ∗ K)) ⊢
          ((codeAt (pc + 12#64) (leBytes32 spinlockCbnzLoopWord) ∗ regsOwn rb01) ∗ (R ∗ K)) := by
        have hDrop : (ih ∗ cpuLse ∗ invP ∗ codeP ∗ codeAt (pc + 12#64) (leBytes32 spinlockCbnzLoopWord) ∗ K) ⊢
            (codeAt (pc + 12#64) (leBytes32 spinlockCbnzLoopWord) ∗ K) := by
          exact Entails.trans (by sep_perm : _ ⊢ (codeAt (pc + 12#64) (leBytes32 spinlockCbnzLoopWord) ∗ K) ∗ (ih ∗ cpuLse ∗ invP ∗ codeP))
            (sepConj_elim_left _ _)
        exact Entails.trans (sepConj_mono_right _ hDrop) (by sep_perm)
      refine Entails.trans hAcqPre (wpOneStep_bind_some_mtWp (step_cbnz_w1_zero (rb := rb01) hpc12 rfl) ?_)
      rw [show pc + 12#64 + 4#64 = pc + 16#64 by bv_omega]
      have hK : (regsOwn rb01 ∗ R ∗ K) ⊢ (K ∗ (regsOwn rb01 ∗ R)) := by sep_perm
      exact Entails.trans hK (sepImp_elim (Entails.refl _))
    · -- Contended (`W1 = 1`): branch back to `pc` and invoke Löb induction hypothesis `ih`.
      have hRetryPre : (regsOwn rb11 ∗
          (ih ∗ cpuLse ∗ invP ∗ codeP ∗ codeAt (pc + 12#64) (leBytes32 spinlockCbnzLoopWord) ∗ K)) ⊢
          ((codeAt (pc + 12#64) (leBytes32 spinlockCbnzLoopWord) ∗ regsOwn rb11) ∗
            (ih ∗ cpuLse ∗ invP ∗ codeP ∗ K)) := by sep_perm
      refine Entails.trans hRetryPre (wpOneStep_bind_some_mtWp (step_cbnz_w1_one (rb := rb11) hpc12 rfl) ?_)
      rw [show pc + 12#64 + 0xfffffffffffffff4#64 = pc by bv_omega]
      have hPack : (regsOwn rb11 ∗ (ih ∗ cpuLse ∗ invP ∗ codeP ∗ K)) ⊢ (ih ∗ P) := by
        have hEx : regsOwn rb11 ⊢ (∃ₛ v1 : BitVec 64, ∃ₛ v2 : BitVec 64, regsOwn { rb with x1 := v1, x2 := v2 }) :=
          Entails.trans (sepExists_intro (fun v2 => regsOwn { rb with x1 := 1#64, x2 := v2 }) 1#64)
            (sepExists_intro (fun v1 => ∃ₛ v2 : BitVec 64, regsOwn { rb with x1 := v1, x2 := v2 }) 1#64)
        exact Entails.trans (sepConj_mono_left _ hEx) (by dsimp only [P]; sep_perm)
      exact Entails.trans hPack (sepImp_elim (Entails.refl _))
  -- Instantiate `P` from entry `regsOwn rb`.
  have hrbInit : { rb with x1 := rb.x1, x2 := rb.x2 } = rb := by cases rb; rfl
  have hExInit : regsOwn rb ⊢ (∃ₛ v1 : BitVec 64, ∃ₛ v2 : BitVec 64, regsOwn { rb with x1 := v1, x2 := v2 }) := by
    rw [← hrbInit]
    exact Entails.trans (sepExists_intro (fun v2 => regsOwn { rb with x1 := rb.x1, x2 := v2 }) rb.x2)
      (sepExists_intro (fun v1 => ∃ₛ v2 : BitVec 64, regsOwn { rb with x1 := v1, x2 := v2 }) rb.x1)
  have hInit : (cpuLse ∗ invP ∗ codeP ∗ regsOwn rb ∗ K) ⊢ P :=
    Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hExInit))))
      (by dsimp only [P]; sep_perm)
  exact Entails.trans hInit hLoop

/-- Verified `STLR WZR, [X0]` spinlock release: opens `inv N (spinlockInv lockAddr R)` atomically,
    writes `0` to `lockAddr`, returns protected resource `R` into the invariant, and continues at
    `pc + 4#64`. -/
theorem spinlock_release {onExit : ProcessOutcome → Prop} {N E : Mask}
    {pc lockAddr : BitVec 64} {R : SepProp} [Objective R] [SepTimeless R]
    {rb : MachineRegs}
    (hsub : Mask.sub N E)
    (hpc : pc.toNat % 4 = 0)
    (hlock : lockAddr.toNat % 4 = 0)
    (hx0 : rb.x0 = lockAddr) :
    (inv N (spinlockInv lockAddr R) ∗
     codeAt pc (leBytes32 spinlockStlrZeroWord) ∗
     regsOwn rb ∗ R ∗
     (regsOwn rb -∗ MtWp onExit E (pc + 4#64))) ⊢
    MtWp onExit E pc := by
  have hStep :
      (inv N (spinlockInv lockAddr R) ∗ codeAt pc (leBytes32 spinlockStlrZeroWord) ∗ regsOwn rb ∗ R) ⊢
      WpOneStep onExit E pc (fun opc => ⌜opc = some (pc + 4#64)⌝ ∗ regsOwn rb) := by
    refine Entails.trans (sepConj_mono_right _ (sepImp_intro ?_))
      (WpOneStep.inv_open_timeless (I := spinlockInv lockAddr R) hsub)
    unfold spinlockInv
    rw [sepConj_comm, sepOr_sepConj_left]
    refine sepOr_elim ?_ ?_
    · -- Unlocked (`0`): overwrite `0` with `0`, return `R` (dropping duplicate via affine BI).
      have hPrep : ((ptsTo lockAddr .full (leBytes32 0#32) ∗ R) ∗
          (codeAt pc (leBytes32 spinlockStlrZeroWord) ∗ regsOwn rb ∗ R)) ⊢
          ((codeAt pc (leBytes32 spinlockStlrZeroWord) ∗ regsOwn rb ∗ ptsTo lockAddr .full (leBytes32 0#32)) ∗ R) := by
        have hDrop : ((ptsTo lockAddr .full (leBytes32 0#32) ∗ R) ∗
            (codeAt pc (leBytes32 spinlockStlrZeroWord) ∗ regsOwn rb ∗ R)) ⊢
            (((codeAt pc (leBytes32 spinlockStlrZeroWord) ∗ regsOwn rb ∗ ptsTo lockAddr .full (leBytes32 0#32)) ∗ R) ∗ R) := by
          sep_perm
        exact Entails.trans hDrop (sepConj_elim_left _ _)
      refine Entails.trans hPrep
        (Entails.trans (sepConj_mono_left R (step_stlr_wzr_zero hpc hlock hx0 (by simp [leBytes32])))
          (Entails.trans (WpOneStep.frame_r R) (WpOneStep.mono fun opc => ?_)))
      have hMid : ((⌜opc = some (pc + 4#64)⌝ ∗ regsOwn rb ∗ ptsTo lockAddr .full (leBytes32 0#32)) ∗ R) ⊢
          ((ptsTo lockAddr .full (leBytes32 0#32) ∗ R) ∗ (⌜opc = some (pc + 4#64)⌝ ∗ regsOwn rb)) := by sep_perm
      exact Entails.trans hMid (sepConj_mono_left _ (sepOr_intro_left _ _))
    · -- Locked (`1`): overwrite `1` with `0` and restore `R` into the unlocked branch.
      have hPrep : (ptsTo lockAddr .full (leBytes32 1#32) ∗
          (codeAt pc (leBytes32 spinlockStlrZeroWord) ∗ regsOwn rb ∗ R)) ⊢
          ((codeAt pc (leBytes32 spinlockStlrZeroWord) ∗ regsOwn rb ∗ ptsTo lockAddr .full (leBytes32 1#32)) ∗ R) := by
        sep_perm
      refine Entails.trans hPrep
        (Entails.trans (sepConj_mono_left R (step_stlr_wzr_zero hpc hlock hx0 (by simp [leBytes32])))
          (Entails.trans (WpOneStep.frame_r R) (WpOneStep.mono fun opc => ?_)))
      have hMid : ((⌜opc = some (pc + 4#64)⌝ ∗ regsOwn rb ∗ ptsTo lockAddr .full (leBytes32 0#32)) ∗ R) ⊢
          ((ptsTo lockAddr .full (leBytes32 0#32) ∗ R) ∗ (⌜opc = some (pc + 4#64)⌝ ∗ regsOwn rb)) := by sep_perm
      exact Entails.trans hMid (sepConj_mono_left _ (sepOr_intro_left _ _))
  have hPre :
      (inv N (spinlockInv lockAddr R) ∗ codeAt pc (leBytes32 spinlockStlrZeroWord) ∗
        regsOwn rb ∗ R ∗ (regsOwn rb -∗ MtWp onExit E (pc + 4#64))) ⊢
      ((inv N (spinlockInv lockAddr R) ∗ codeAt pc (leBytes32 spinlockStlrZeroWord) ∗ regsOwn rb ∗ R) ∗
        (regsOwn rb -∗ MtWp onExit E (pc + 4#64))) := by sep_perm
  refine Entails.trans hPre (wpOneStep_bind_some_mtWp hStep ?_)
  rw [sepConj_comm]
  exact sepImp_elim (Entails.refl _)

end

end ProofLib.Arm64.V4
