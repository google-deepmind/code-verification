/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.WP.Refinement

/-!
# ProofLib V4 Concurrent Weakest Precondition (`ProofLib.Core.V4.WP.Concurrent`)

- **Layer / Role**: ISA-agnostic verification core (`prooflib-core`, `Role::Proof`, zero target-ISA
  imports).
- **Design**:
  1. `V4ConcLogic`: extends `AtomSep.IPM.IpmLogic Prop_` with Iris step-indexing (`later`), fancy
     updates (`fupd`), impredicative invariants (`inv`), and timelessness (`IsTimeless`).
  2. `wpOpConc` / `wpOpsConc`: wraps single-step atomic memory ops (`.loadAtm`, `.storeAtm`,
     `.rmwAtm`, `.casAtm`) in a logical atomic shift around `wpOp` for invariant opening while
     preserving zero-cost lifting from sequential `wpOp`.
  3. `wpBlockConcStep` / `wpBlockConc` / `wpFnConc`: Knaster-Tarski greatest fixed point under
     `C.later`, yielding exact unfold/fold equations, Löb induction for spinlocks and CAS retry
     loops without termination fuel, and zero-cost lifting from `wpBlockTerm` / `wpFnTerm`.
-/

set_option autoImplicit false

public section

namespace ProofLib.V4

open AtomSep
open AtomSep.IPM

/-! ## 1. Iris Concurrency Carrier (`V4ConcLogic`) -/

/-- Architecture-neutral Iris concurrency algebra extending `AtomSep.IPM.IpmLogic Prop_`. -/
structure V4ConcLogic (Prop_ : Type) (L : AtomSep.IPM.IpmLogic Prop_) where
  Mask : Type
  Namespace : Type
  nsMask : Namespace → Mask
  maskTop : Mask
  maskEmpty : Mask
  maskSub : Mask → Mask → Prop
  maskDiff : Mask → Mask → Mask
  later : Prop_ → Prop_
  fupd : Mask → Mask → Prop_ → Prop_
  inv : Mask → Prop_ → Prop_
  IsTimeless : Prop_ → Prop
  IsObjective : Prop_ → Prop
  later_intro : ∀ {P : Prop_}, L.Entails P (later P)
  later_mono : ∀ {P Q : Prop_}, L.Entails P Q → L.Entails (later P) (later Q)
  later_sep : ∀ {P Q : Prop_}, L.Entails (L.sepConj (later P) (later Q)) (later (L.sepConj P Q))
  loeb : ∀ {P : Prop_}, L.Entails (later P) P → L.Entails L.emp P
  fupd_intro : ∀ {E : Mask} {P : Prop_}, L.Entails P (fupd E E P)
  fupd_mono : ∀ {E1 E2 : Mask} {P Q : Prop_}, L.Entails P Q → L.Entails (fupd E1 E2 P) (fupd E1 E2 Q)
  fupd_trans : ∀ {E1 E2 E3 : Mask} {P : Prop_}, L.Entails (fupd E1 E2 (fupd E2 E3 P)) (fupd E1 E3 P)
  fupd_frame_r : ∀ {E1 E2 : Mask} {P R : Prop_},
    L.Entails (L.sepConj (fupd E1 E2 P) R) (fupd E1 E2 (L.sepConj P R))
  bupd_fupd : ∀ {E : Mask} {P : Prop_}, L.Entails (L.bupd P) (fupd E E P)
  inv_pers : ∀ (N : Mask) (I : Prop_), L.Persistent (inv N I)
  inv_alloc : ∀ (N : Namespace) (E : Mask) (I : Prop_) (_hObj : IsObjective I),
    L.Entails (later I) (fupd E E (inv (nsMask N) I))
  inv_acc : ∀ (N E : Mask) (_h : maskSub N E) (I : Prop_) (_hObj : IsObjective I),
    L.Entails (inv N I)
      (fupd E (maskDiff E N) (L.sepConj (later I) (L.sepImp (later I) (fupd (maskDiff E N) E L.emp))))
  timeless_inv_acc : ∀ (N E : Mask) (_h : maskSub N E) (I : Prop_)
    (_hObj : IsObjective I) (_hT : IsTimeless I),
    L.Entails (inv N I)
      (fupd E (maskDiff E N) (L.sepConj I (L.sepImp I (fupd (maskDiff E N) E L.emp))))

namespace V4ConcLogic
section
variable {Prop_ : Type} {L : AtomSep.IPM.IpmLogic Prop_} (C : V4ConcLogic Prop_ L)

/-- Distribute `later` over `sepForallT`. -/
theorem later_forall_elim {α : Type} (Φ : α → Prop_) :
    L.Entails (C.later (L.sepForallT Φ)) (L.sepForallT fun x => C.later (Φ x)) :=
  L.sepForallT_intro fun x => C.later_mono (L.sepForallT_elim Φ x)

/-- Left framing rule for `fupd`. -/
theorem fupd_frame_l {E1 E2 : C.Mask} {R P : Prop_} :
    L.Entails (L.sepConj R (C.fupd E1 E2 P)) (C.fupd E1 E2 (L.sepConj R P)) := by
  rw [L.sepConj_comm R (C.fupd E1 E2 P), L.sepConj_comm R P]; exact C.fupd_frame_r

/-- Apply a wand across `fupd` on the right. -/
theorem fupd_wand_r {E1 E2 : C.Mask} {P Q : Prop_} :
    L.Entails (L.sepConj (C.fupd E1 E2 P) (L.sepImp P Q)) (C.fupd E1 E2 Q) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := L
  exact L.entails_trans C.fupd_frame_r (C.fupd_mono (IpmLogic.sepImp_mp_symm P Q))

/-- Compose `fupd` with a wand producing a subsequent `fupd`. -/
theorem fupd_wand_fupd {E1 E2 E3 : C.Mask} {P Q : Prop_} :
    L.Entails (L.sepConj (C.fupd E1 E2 P) (L.sepImp P (C.fupd E2 E3 Q))) (C.fupd E1 E3 Q) :=
  L.entails_trans C.fupd_wand_r C.fupd_trans

/-- Duplicate an invariant using `inv_pers`. -/
theorem inv_pers_dup (N : C.Mask) (I : Prop_) :
    L.Entails (C.inv N I) (L.sepConj (C.inv N I) (C.inv N I)) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := L
  have h := L.pers_dup_box (C.inv N I); rw [L.pers_eq_self (C.inv N I) (C.inv_pers N I)] at h
  exact IpmLogic.entails_of_eq h

/-- Quantified Löb induction over any `Type 0` index family `Φ : α → Prop_`. -/
theorem loeb_forall {α : Type} {Φ : α → Prop_}
    (h : ∀ x : α, L.Entails (L.sepForallT fun y => C.later (Φ y)) (Φ x)) :
    ∀ x : α, L.Entails L.emp (Φ x) := by
  have hAll := C.loeb (L.sepForallT_intro fun x => L.entails_trans (C.later_forall_elim Φ) (h x))
  exact fun x => L.entails_trans hAll (L.sepForallT_elim Φ x)

private theorem inv_close_step {E1 E2 : C.Mask} (J Q : Prop_) :
    L.Entails (L.sepConj (C.fupd E1 E1 (L.sepConj J Q)) (L.sepImp J (C.fupd E1 E2 L.emp)))
      (C.fupd E1 E2 Q) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := L
  refine L.entails_trans C.fupd_frame_r (L.entails_trans (C.fupd_mono ?_) C.fupd_trans)
  rw [IpmLogic.sepConj_right_comm]
  refine L.entails_trans (IpmLogic.sepConj_mono_left Q (IpmLogic.sepImp_mp_symm J _))
    (L.entails_trans C.fupd_frame_r (C.fupd_mono ?_))
  rw [L.emp_sepConj]; exact L.entails_refl _

private theorem inv_open_fupd_core {N E : C.Mask} {I J P Q : Prop_}
    (hAcc : L.Entails (C.inv N I)
      (C.fupd E (C.maskDiff E N) (L.sepConj J (L.sepImp J (C.fupd (C.maskDiff E N) E L.emp)))))
    (hBody : L.Entails (L.sepConj J P) (C.fupd (C.maskDiff E N) (C.maskDiff E N) (L.sepConj J Q))) :
    L.Entails (L.sepConj (C.inv N I) P) (C.fupd E E Q) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := L
  refine L.entails_trans (IpmLogic.sepConj_mono_left P hAcc)
    (L.entails_trans C.fupd_frame_r (L.entails_trans (C.fupd_mono ?_) C.fupd_trans))
  rw [IpmLogic.sepConj_right_comm]
  exact L.entails_trans (IpmLogic.sepConj_mono_left _ hBody) (inv_close_step C J Q)

/-- Allocate an invariant immediately from an objective proposition `I`. -/
theorem inv_alloc_now (N : C.Namespace) (E : C.Mask) (I : Prop_) (hObj : C.IsObjective I) :
    L.Entails I (C.fupd E E (C.inv (C.nsMask N) I)) :=
  L.entails_trans C.later_intro (C.inv_alloc N E I hObj)

/-- Open invariant `inv N I` (`N ⊆ E`) across a same-mask fancy update `|={E,E}=> Q`. -/
theorem inv_open_fupd {N E : C.Mask} (hSub : C.maskSub N E) {I P Q : Prop_}
    (hObj : C.IsObjective I)
    (hBody : L.Entails (L.sepConj (C.later I) P)
      (C.fupd (C.maskDiff E N) (C.maskDiff E N) (L.sepConj (C.later I) Q))) :
    L.Entails (L.sepConj (C.inv N I) P) (C.fupd E E Q) :=
  inv_open_fupd_core C (C.inv_acc N E hSub I hObj) hBody

/-- Open a timeless invariant `inv N I` (`N ⊆ E`) without `later` across `|={E,E}=> Q`. -/
theorem inv_open_timeless_fupd {N E : C.Mask} (hSub : C.maskSub N E) {I P Q : Prop_}
    (hObj : C.IsObjective I) (hT : C.IsTimeless I)
    (hBody : L.Entails (L.sepConj I P) (C.fupd (C.maskDiff E N) (C.maskDiff E N) (L.sepConj I Q))) :
    L.Entails (L.sepConj (C.inv N I) P) (C.fupd E E Q) :=
  inv_open_fupd_core C (C.timeless_inv_acc N E hSub I hObj hT) hBody

end
end V4ConcLogic

/-! ## 2. Private Separation-Logic Helpers -/

private theorem sepExistsT_mono_conc {Prop_ α : Type} (L : AtomSep.IPM.IpmLogic Prop_)
    {Φ Ψ : α → Prop_} (h : ∀ x, L.Entails (Φ x) (Ψ x)) :
    L.Entails (L.sepExistsT Φ) (L.sepExistsT Ψ) :=
  L.sepExistsT_elim fun x => L.entails_trans (h x) (L.sepExistsT_intro Ψ x)

private theorem sepImp_frame_r {Prop_ : Type} (L : AtomSep.IPM.IpmLogic Prop_) (P Q R : Prop_) :
    L.Entails (L.sepConj (L.sepImp P Q) R) (L.sepImp P (L.sepConj Q R)) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := L
  refine L.sepImp_intro ?_; rw [IpmLogic.sepConj_right_comm]
  exact IpmLogic.sepConj_mono_left R (IpmLogic.sepImp_mp P Q)

/-! ## 3. Atomic-Access Concurrent Operation WP (`wpOpConc`, `wpOpsConc`) -/

/-- Whether `op` is a single-step atomic memory op eligible for logical atomic invariant opening. -/
@[expose, reducible] def Op.isAtomic : Op → Bool
  | .loadAtm .. | .storeAtm .. | .rmwAtm .. | .casAtm .. | .loadExcl .. => true
  | _ => false

section
variable {Prop_ : Type} (A : V4Arch Prop_) (C : V4ConcLogic Prop_ A.logic)
  (lm : LeakModel) (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)

/-- Concurrent weakest precondition for a single V4 IR operation `op`. -/
@[expose] def wpOpConc
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (op : Op) (env : List Val) (k : List Val → Prop_) : Prop_ :=
  if op.isAtomic then
    C.fupd C.maskTop C.maskTop (A.logic.sepExistsT fun E : C.Mask => C.fupd C.maskTop E
      (wpOp A lm envCtx cfg ab onExit op env fun env' => C.fupd E C.maskTop (k env')))
  else
    C.fupd C.maskTop C.maskTop
      (wpOp A lm envCtx cfg ab onExit op env fun env' => C.fupd C.maskTop C.maskTop (k env'))

/-- `wpOpConc` is monotone in `onExit` and the continuation `k`. -/
theorem wpOpConc_mono
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    (hExit : ∀ o tr, onExit1 o tr → onExit2 o tr) (op : Op) (env : List Val)
    {k1 k2 : List Val → Prop_} (hk : ∀ env', A.logic.Entails (k1 env') (k2 env')) :
    A.logic.Entails (wpOpConc A C lm envCtx cfg ab onExit1 op env k1)
      (wpOpConc A C lm envCtx cfg ab onExit2 op env k2) := by
  unfold wpOpConc; split
  · exact C.fupd_mono (sepExistsT_mono_conc A.logic fun _ =>
      C.fupd_mono (wpOp_mono A lm envCtx cfg ab hExit op env fun env' => C.fupd_mono (hk env')))
  · exact C.fupd_mono (wpOp_mono A lm envCtx cfg ab hExit op env fun env' => C.fupd_mono (hk env'))

section
variable (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)

/-- Eliminate a leading `maskTop` fancy update before any `wpOpConc` operation. -/
theorem wpOpConc_fupd_left (op : Op) (env : List Val) (k : List Val → Prop_) :
    A.logic.Entails (C.fupd C.maskTop C.maskTop (wpOpConc A C lm envCtx cfg ab onExit op env k))
      (wpOpConc A C lm envCtx cfg ab onExit op env k) := by
  unfold wpOpConc; split <;> exact C.fupd_trans

/-- Zero-cost lifting from sequential `wpOp` to concurrent `wpOpConc` for every `op : Op`. -/
theorem wpOp_to_wpOpConc (op : Op) (env : List Val) (k : List Val → Prop_) :
    A.logic.Entails (wpOp A lm envCtx cfg ab onExit op env k)
      (wpOpConc A C lm envCtx cfg ab onExit op env k) := by
  unfold wpOpConc
  have hLift : A.logic.Entails (wpOp A lm envCtx cfg ab onExit op env k)
      (wpOp A lm envCtx cfg ab onExit op env fun env' => C.fupd C.maskTop C.maskTop (k env')) :=
    wpOp_mono A lm envCtx cfg ab (fun _ _ h => h) op env fun _ => C.fupd_intro
  split
  · exact A.logic.entails_trans hLift (A.logic.entails_trans (C.fupd_intro (E := C.maskTop))
      (A.logic.entails_trans (A.logic.sepExistsT_intro (fun E : C.Mask => C.fupd C.maskTop E
        (wpOp A lm envCtx cfg ab onExit op env fun env' => C.fupd E C.maskTop (k env'))) C.maskTop)
        C.fupd_intro))
  · exact A.logic.entails_trans hLift C.fupd_intro

private theorem stepLeak_frame_r {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ev : LeakEvent) (P R : Prop_) :
    A.logic.Entails (A.logic.sepConj (A.stepLeak lm ev P) R)
      (A.stepLeak lm ev (A.logic.sepConj P R)) := by
  rw [A.logic.sepConj_comm]
  refine A.logic.entails_trans (A.stepLeak_frame lm ev R P) (A.stepLeak_mono lm ev ?_)
  rw [A.logic.sepConj_comm]
  exact A.logic.entails_refl _

/-- Right framing rule for atomic `wpOp` operations (`loadAtm`, `storeAtm`, `rmwAtm`, `casAtm`). -/
theorem wpOp_frame_atomic (op : Op) (hAtm : op.isAtomic = true) (env : List Val)
    (k : List Val → Prop_) (R : Prop_) :
    A.logic.Entails (A.logic.sepConj (wpOp A lm envCtx cfg ab onExit op env k) R)
      (wpOp A lm envCtx cfg ab onExit op env fun env' => A.logic.sepConj (k env') R) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  cases op with
  | loadAtm _ _ _ =>
      simp only [wpOp]
      refine A.logic.entails_trans (stepLeak_frame_r A lm _ _ R) (A.stepLeak_mono lm _ ?_)
      rw [A.logic.sepExistsT_sepConj_left]; refine sepExistsT_mono_conc A.logic fun _ => ?_
      rw [A.logic.sepExistsT_sepConj_left]; refine sepExistsT_mono_conc A.logic fun _ => ?_
      rw [A.logic.sepConj_assoc, A.logic.sepConj_assoc]
      exact IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _ (sepImp_frame_r A.logic _ _ R))
  | storeAtm _ _ _ _ =>
      simp only [wpOp]
      refine A.logic.entails_trans (stepLeak_frame_r A lm _ _ R) (A.stepLeak_mono lm _ ?_)
      refine A.logic.entails_trans (A.logic.bupd_frame_r _ R) (A.logic.bupd_mono ?_)
      rw [A.logic.sepConj_assoc]; exact IpmLogic.sepConj_mono_right _ (sepImp_frame_r A.logic _ _ R)
  | rmwAtm _ _ _ _ _ =>
      simp only [wpOp]
      refine A.logic.entails_trans (stepLeak_frame_r A lm _ _ R) (A.stepLeak_mono lm _ ?_)
      refine A.logic.entails_trans (stepLeak_frame_r A lm _ _ R) (A.stepLeak_mono lm _ ?_)
      rw [A.logic.sepExistsT_sepConj_left]; refine sepExistsT_mono_conc A.logic fun _ => ?_
      rw [A.logic.sepConj_assoc, A.logic.sepConj_assoc]
      exact IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _ (sepImp_frame_r A.logic _ _ R))
  | casAtm _ _ _ _ _ _ =>
      simp only [wpOp]
      refine A.logic.entails_trans (stepLeak_frame_r A lm _ _ R) (A.stepLeak_mono lm _ ?_)
      rw [A.logic.sepExistsT_sepConj_left]; refine sepExistsT_mono_conc A.logic fun _ => ?_
      rw [A.logic.sepConj_assoc]; refine IpmLogic.sepConj_mono_right _ ?_
      split
      · refine A.logic.entails_trans (stepLeak_frame_r A lm _ _ R) (A.stepLeak_mono lm _ ?_)
        rw [A.logic.sepConj_assoc]
        exact IpmLogic.sepConj_mono_right _ (sepImp_frame_r A.logic _ _ R)
      · rw [A.logic.sepConj_assoc, A.logic.sepConj_assoc]
        exact IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _ (sepImp_frame_r A.logic _ _ R))
  | loadExcl _ _ _ =>
      simp only [wpOp]
      refine A.logic.entails_trans (stepLeak_frame_r A lm _ _ R) (A.stepLeak_mono lm _ ?_)
      rw [A.logic.sepExistsT_sepConj_left]; refine sepExistsT_mono_conc A.logic fun _ => ?_
      rw [A.logic.sepExistsT_sepConj_left]; refine sepExistsT_mono_conc A.logic fun _ => ?_
      rw [A.logic.sepConj_assoc, A.logic.sepConj_assoc]
      exact IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _ (sepImp_frame_r A.logic _ _ R))
  | _ => simp [Op.isAtomic] at hAtm

/-- Introduce a logical atomic shift at an arbitrary inner mask `E` for any atomic operation. -/
theorem wpOpConc_atomic_shift (op : Op) (hAtm : op.isAtomic = true) (E : C.Mask)
    (env : List Val) (k : List Val → Prop_) :
    A.logic.Entails (C.fupd C.maskTop E (wpOp A lm envCtx cfg ab onExit op env fun env' => C.fupd E C.maskTop (k env')))
      (wpOpConc A C lm envCtx cfg ab onExit op env k) := by
  simp only [wpOpConc, hAtm, ↓reduceIte]
  exact A.logic.entails_trans (A.logic.sepExistsT_intro (fun E' : C.Mask => C.fupd C.maskTop E'
    (wpOp A lm envCtx cfg ab onExit op env fun env' => C.fupd E' C.maskTop (k env'))) E) C.fupd_intro

private theorem wpOpConc_inv_open_core (op : Op) (hAtm : op.isAtomic = true) (env : List Val)
    (k : List Val → Prop_) {N : C.Mask} {I J P : Prop_}
    (hAcc : A.logic.Entails (C.inv N I) (C.fupd C.maskTop (C.maskDiff C.maskTop N)
      (A.logic.sepConj J (A.logic.sepImp J (C.fupd (C.maskDiff C.maskTop N) C.maskTop A.logic.emp)))))
    (hBody : A.logic.Entails (A.logic.sepConj J P) (C.fupd (C.maskDiff C.maskTop N) (C.maskDiff C.maskTop N)
      (wpOp A lm envCtx cfg ab onExit op env fun env' =>
        C.fupd (C.maskDiff C.maskTop N) (C.maskDiff C.maskTop N) (A.logic.sepConj J (k env'))))) :
    A.logic.Entails (A.logic.sepConj (C.inv N I) P) (wpOpConc A C lm envCtx cfg ab onExit op env k) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  refine A.logic.entails_trans ?_ (wpOpConc_atomic_shift A C lm envCtx cfg ab onExit op hAtm (C.maskDiff C.maskTop N) env k)
  refine A.logic.entails_trans (IpmLogic.sepConj_mono_left P hAcc)
    (A.logic.entails_trans C.fupd_frame_r (A.logic.entails_trans (C.fupd_mono ?_) C.fupd_trans))
  rw [IpmLogic.sepConj_right_comm]
  refine A.logic.entails_trans (IpmLogic.sepConj_mono_left _ hBody) (A.logic.entails_trans C.fupd_frame_r (C.fupd_mono ?_))
  exact A.logic.entails_trans (wpOp_frame_atomic A lm envCtx cfg ab onExit op hAtm env _ _)
    (wpOp_mono A lm envCtx cfg ab (fun _ _ h => h) op env fun env' => V4ConcLogic.inv_close_step C J (k env'))

/-- Open invariant `inv N I` (`N ⊆ ⊤`) directly around a single atomic V4 operation. -/
theorem wpOpConc_inv_open (op : Op) (hAtm : op.isAtomic = true) (env : List Val) (k : List Val → Prop_)
    {N : C.Mask} (hSub : C.maskSub N C.maskTop) {I P : Prop_} (hObj : C.IsObjective I)
    (hBody : A.logic.Entails (A.logic.sepConj (C.later I) P) (C.fupd (C.maskDiff C.maskTop N) (C.maskDiff C.maskTop N)
      (wpOp A lm envCtx cfg ab onExit op env fun env' =>
        C.fupd (C.maskDiff C.maskTop N) (C.maskDiff C.maskTop N) (A.logic.sepConj (C.later I) (k env'))))) :
    A.logic.Entails (A.logic.sepConj (C.inv N I) P) (wpOpConc A C lm envCtx cfg ab onExit op env k) :=
  wpOpConc_inv_open_core A C lm envCtx cfg ab onExit op hAtm env k (C.inv_acc N C.maskTop hSub I hObj) hBody

/-- Open a timeless invariant `inv N I` (`N ⊆ ⊤`) without `later` around a single atomic V4 op. -/
theorem wpOpConc_inv_open_timeless (op : Op) (hAtm : op.isAtomic = true) (env : List Val) (k : List Val → Prop_)
    {N : C.Mask} (hSub : C.maskSub N C.maskTop) {I P : Prop_}
    (hObj : C.IsObjective I) (hT : C.IsTimeless I)
    (hBody : A.logic.Entails (A.logic.sepConj I P) (C.fupd (C.maskDiff C.maskTop N) (C.maskDiff C.maskTop N)
      (wpOp A lm envCtx cfg ab onExit op env fun env' =>
        C.fupd (C.maskDiff C.maskTop N) (C.maskDiff C.maskTop N) (A.logic.sepConj I (k env'))))) :
    A.logic.Entails (A.logic.sepConj (C.inv N I) P) (wpOpConc A C lm envCtx cfg ab onExit op env k) :=
  wpOpConc_inv_open_core A C lm envCtx cfg ab onExit op hAtm env k (C.timeless_inv_acc N C.maskTop hSub I hObj hT) hBody

/-- Concurrent weakest precondition for a sequence of V4 IR operations. -/
@[expose] def wpOpsConc (ops : List Op) (env : List Val) (k : List Val → Prop_) : Prop_ :=
  match ops with
  | [] => k env
  | op :: rest => wpOpConc A C lm envCtx cfg ab onExit op env fun env' => wpOpsConc rest env' k

/-- Zero-cost lifting from sequential `wpOps` to concurrent `wpOpsConc`. -/
theorem wpOps_to_wpOpsConc (ops : List Op) (env : List Val) (k : List Val → Prop_) :
    A.logic.Entails (wpOps A lm envCtx cfg ab onExit ops env k)
      (wpOpsConc A C lm envCtx cfg ab onExit ops env k) := by
  induction ops generalizing env with
  | nil => exact A.logic.entails_refl _
  | cons op rest ih =>
      exact A.logic.entails_trans (wpOp_to_wpOpConc A C lm envCtx cfg ab onExit op env _)
        (wpOpConc_mono A C lm envCtx cfg ab (fun _ _ h => h) op env fun env' => ih env')

/-- Splitting/appending a sequence of operations composes `wpOpsConc` sequentially. -/
theorem wpOpsConc_append (ops1 ops2 : List Op) (env : List Val) (k : List Val → Prop_) :
    wpOpsConc A C lm envCtx cfg ab onExit (ops1 ++ ops2) env k =
      wpOpsConc A C lm envCtx cfg ab onExit ops1 env (fun env' => wpOpsConc A C lm envCtx cfg ab onExit ops2 env' k) := by
  induction ops1 generalizing env with
  | nil => rfl
  | cons op rest ih => simp only [List.cons_append, wpOpsConc]; congr 1; funext env'; exact ih env'

end

/-- `wpOpsConc` is monotone in `onExit` and the continuation `k`. -/
theorem wpOpsConc_mono
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    (hExit : ∀ o tr, onExit1 o tr → onExit2 o tr) (ops : List Op) (env : List Val)
    {k1 k2 : List Val → Prop_} (hk : ∀ env', A.logic.Entails (k1 env') (k2 env')) :
    A.logic.Entails (wpOpsConc A C lm envCtx cfg ab onExit1 ops env k1)
      (wpOpsConc A C lm envCtx cfg ab onExit2 ops env k2) := by
  induction ops generalizing env with
  | nil => exact hk env
  | cons op rest ih => exact wpOpConc_mono A C lm envCtx cfg ab hExit op env fun env' => ih env'

end

/-! ## 4. Step-Indexed Concurrent Block & Function WP (`wpBlockConc`, `wpFnConc`) -/

section
variable {Prop_ : Type} (A : V4Arch Prop_) (C : V4ConcLogic Prop_ A.logic)
  (lm : LeakModel) (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)

/-- One basic-block transition step of concurrent WP from `(blkId, args)`. -/
@[expose] def wpBlockConcStep (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (jump : BlockId → List Val → Prop_) (blkId : BlockId) (args : List Val) : Prop_ :=
  C.fupd C.maskTop C.maskTop (match fn.blocks[blkId]? with
    | none => A.logic.pure False
    | some blk => A.stepLeak lm (.blockEntry blkId)
        (wpOpsConc A C lm envCtx cfg ab onExit blk.ops args.reverse fun env' =>
          C.fupd C.maskTop C.maskTop (wpTerm A lm envCtx blkId jump post tailPost blk.term env')))

/-- `wpBlockConcStep` is monotone in `jump`, `post`, `tailPost`, and `onExit`. -/
theorem wpBlockConcStep_mono {jump1 jump2 : BlockId → List Val → Prop_}
    {post1 post2 tailPost1 tailPost2 : List Val → Prop_}
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    (hJump : ∀ b vs, A.logic.Entails (jump1 b vs) (jump2 b vs))
    (hPost : ∀ vs, A.logic.Entails (post1 vs) (post2 vs)) (hTail : ∀ vs, A.logic.Entails (tailPost1 vs) (tailPost2 vs))
    (hExit : ∀ o tr, onExit1 o tr → onExit2 o tr) (blkId : BlockId) (args : List Val) :
    A.logic.Entails (wpBlockConcStep A C lm envCtx cfg fn ab post1 tailPost1 onExit1 jump1 blkId args)
      (wpBlockConcStep A C lm envCtx cfg fn ab post2 tailPost2 onExit2 jump2 blkId args) := by
  unfold wpBlockConcStep; refine C.fupd_mono ?_
  cases fn.blocks[blkId]? with
  | none => exact A.logic.entails_refl _
  | some blk =>
      exact A.stepLeak_mono lm _ (wpOpsConc_mono A C lm envCtx cfg ab hExit blk.ops args.reverse fun env' =>
        C.fupd_mono (wpTerm_mono A lm envCtx blkId hJump hPost hTail blk.term env'))

/-- Guarded coinductive concurrent WP executing `fn` from `(blkId, args)` (Knaster-Tarski greatest
    fixed point of `wpBlockConcStep` with `C.later` on every block transition). -/
@[expose] def wpBlockConc (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (blkId : BlockId) (args : List Val) : Prop_ :=
  A.logic.sepExistsT fun (P : BlockId → List Val → Prop_) =>
    A.logic.sepConj (A.logic.pure (∀ b vs, A.logic.Entails (P b vs)
      (wpBlockConcStep A C lm envCtx cfg fn ab post tailPost onExit (fun b' vs' => C.later (P b' vs')) b vs)))
      (P blkId args)

/-- Whole-function concurrent weakest precondition binding `entryArgs` to `fn.entry`. -/
@[expose] def wpFnConc (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop) (entryArgs : List Val) : Prop_ :=
  wpBlockConc A C lm envCtx cfg fn ab post tailPost onExit fn.entry entryArgs

section
variable (post tailPost : List Val → Prop_)
  (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)

/-- Eliminate a leading `maskTop` fancy update before `wpBlockConcStep`. -/
theorem wpBlockConcStep_fupd_left (jump : BlockId → List Val → Prop_) (blkId : BlockId) (args : List Val) :
    A.logic.Entails (C.fupd C.maskTop C.maskTop (wpBlockConcStep A C lm envCtx cfg fn ab post tailPost onExit jump blkId args))
      (wpBlockConcStep A C lm envCtx cfg fn ab post tailPost onExit jump blkId args) := C.fupd_trans

/-- Lift one sequential `wpBlockStep` directly into `wpBlockConcStep`. -/
theorem wpBlockStep_to_wpBlockConcStep (jump : BlockId → List Val → Prop_) (blkId : BlockId) (args : List Val) :
    A.logic.Entails (wpBlockStep A lm envCtx cfg fn ab post tailPost onExit jump blkId args)
      (wpBlockConcStep A C lm envCtx cfg fn ab post tailPost onExit jump blkId args) := by
  unfold wpBlockStep wpBlockConcStep; refine A.logic.entails_trans ?_ C.fupd_intro
  cases fn.blocks[blkId]? with
  | none => exact A.logic.entails_refl _
  | some blk =>
      exact A.stepLeak_mono lm _ (A.logic.entails_trans (wpOps_to_wpOpsConc A C lm envCtx cfg ab onExit blk.ops args.reverse _)
        (wpOpsConc_mono A C lm envCtx cfg ab (fun _ _ h => h) blk.ops args.reverse fun _ => C.fupd_intro))

/-- Coinduction principle: any guarded post-fixpoint `Inv` of `wpBlockConcStep` entails `wpBlockConc`. -/
theorem wpBlockConc_coind (Inv : BlockId → List Val → Prop_)
    (hStep : ∀ b vs, A.logic.Entails (Inv b vs)
      (wpBlockConcStep A C lm envCtx cfg fn ab post tailPost onExit (fun b' vs' => C.later (Inv b' vs')) b vs))
    (blkId : BlockId) (args : List Val) :
    A.logic.Entails (Inv blkId args) (wpBlockConc A C lm envCtx cfg fn ab post tailPost onExit blkId args) := by
  unfold wpBlockConc
  exact A.logic.entails_trans (A.logic.pure_sepConj_intro_left hStep (A.logic.entails_refl _))
    (A.logic.sepExistsT_intro (fun P : BlockId → List Val → Prop_ => A.logic.sepConj
      (A.logic.pure (∀ b vs, A.logic.Entails (P b vs)
        (wpBlockConcStep A C lm envCtx cfg fn ab post tailPost onExit (fun b' vs' => C.later (P b' vs')) b vs))) (P blkId args)) Inv)

/-- One-step unfolding law for `wpBlockConc`. -/
theorem wpBlockConc_unfold (blkId : BlockId) (args : List Val) :
    A.logic.Entails (wpBlockConc A C lm envCtx cfg fn ab post tailPost onExit blkId args)
      (wpBlockConcStep A C lm envCtx cfg fn ab post tailPost onExit
        (fun b' vs' => C.later (wpBlockConc A C lm envCtx cfg fn ab post tailPost onExit b' vs')) blkId args) :=
  A.logic.sepExistsT_elim fun P => A.logic.pure_sepConj_elim_left fun hStep =>
    A.logic.entails_trans (hStep blkId args) (wpBlockConcStep_mono A C lm envCtx cfg fn ab
      (fun b' vs' => C.later_mono (wpBlockConc_coind A C lm envCtx cfg fn ab post tailPost onExit P hStep b' vs'))
      (fun _ => A.logic.entails_refl _) (fun _ => A.logic.entails_refl _) (fun _ _ h => h) blkId args)

/-- One-step folding law for `wpBlockConc`. -/
theorem wpBlockConc_fold (blkId : BlockId) (args : List Val) :
    A.logic.Entails (wpBlockConcStep A C lm envCtx cfg fn ab post tailPost onExit
        (fun b' vs' => C.later (wpBlockConc A C lm envCtx cfg fn ab post tailPost onExit b' vs')) blkId args)
      (wpBlockConc A C lm envCtx cfg fn ab post tailPost onExit blkId args) :=
  wpBlockConc_coind A C lm envCtx cfg fn ab post tailPost onExit
    (wpBlockConcStep A C lm envCtx cfg fn ab post tailPost onExit
      (fun b' vs' => C.later (wpBlockConc A C lm envCtx cfg fn ab post tailPost onExit b' vs')))
    (fun b vs => wpBlockConcStep_mono A C lm envCtx cfg fn ab
      (fun b' vs' => C.later_mono (wpBlockConc_unfold A C lm envCtx cfg fn ab post tailPost onExit b' vs'))
      (fun _ => A.logic.entails_refl _) (fun _ => A.logic.entails_refl _) (fun _ _ h => h) b vs) blkId args

/-- Exact guarded fixed-point equation for `wpBlockConc`. -/
theorem wpBlockConc_eq_step (blkId : BlockId) (args : List Val) :
    wpBlockConc A C lm envCtx cfg fn ab post tailPost onExit blkId args =
      wpBlockConcStep A C lm envCtx cfg fn ab post tailPost onExit
        (fun b' vs' => C.later (wpBlockConc A C lm envCtx cfg fn ab post tailPost onExit b' vs')) blkId args :=
  A.logic.entails_antisymm (wpBlockConc_unfold A C lm envCtx cfg fn ab post tailPost onExit blkId args)
    (wpBlockConc_fold A C lm envCtx cfg fn ab post tailPost onExit blkId args)

/-- Eliminate a leading `maskTop` fancy update before `wpBlockConc`. -/
theorem wpBlockConc_fupd_left (blkId : BlockId) (args : List Val) :
    A.logic.Entails (C.fupd C.maskTop C.maskTop (wpBlockConc A C lm envCtx cfg fn ab post tailPost onExit blkId args))
      (wpBlockConc A C lm envCtx cfg fn ab post tailPost onExit blkId args) :=
  A.logic.entails_trans (C.fupd_mono (wpBlockConc_unfold A C lm envCtx cfg fn ab post tailPost onExit blkId args))
    (A.logic.entails_trans (wpBlockConcStep_fupd_left A C lm envCtx cfg fn ab post tailPost onExit _ blkId args)
      (wpBlockConc_fold A C lm envCtx cfg fn ab post tailPost onExit blkId args))

/-- Full Iris Löb induction principle for `wpBlockConc`. -/
theorem wpBlockConc_loeb (Inv : BlockId → List Val → Prop_)
    (hStep : ∀ b vs, A.logic.Entails
      (A.logic.sepConj (C.later (A.logic.sepForallT fun b' => A.logic.sepForallT fun vs' =>
        A.logic.sepImp (Inv b' vs') (wpBlockConc A C lm envCtx cfg fn ab post tailPost onExit b' vs'))) (Inv b vs))
      (wpBlockConc A C lm envCtx cfg fn ab post tailPost onExit b vs))
    (blkId : BlockId) (args : List Val) :
    A.logic.Entails (Inv blkId args) (wpBlockConc A C lm envCtx cfg fn ab post tailPost onExit blkId args) := by
  have hG := C.loeb (A.logic.sepForallT_intro fun b => A.logic.sepForallT_intro fun vs => A.logic.sepImp_intro (hStep b vs))
  have hElim := A.logic.sepImp_elim (A.logic.entails_trans hG
    (A.logic.entails_trans (A.logic.sepForallT_elim _ blkId) (A.logic.sepForallT_elim _ args)))
  rwa [A.logic.emp_sepConj] at hElim

/-- Spinlock and CAS retry-loop rule: each invariant step may loop back to `Inv` under `later`
    or exit directly into an already-proved `wpBlockConc`. -/
theorem wpBlockConc_loeb_step (Inv : BlockId → List Val → Prop_)
    (hStep : ∀ b vs, A.logic.Entails (Inv b vs) (wpBlockConcStep A C lm envCtx cfg fn ab post tailPost onExit
      (fun b' vs' => C.later (A.logic.sepOr (Inv b' vs') (wpBlockConc A C lm envCtx cfg fn ab post tailPost onExit b' vs'))) b vs))
    (blkId : BlockId) (args : List Val) :
    A.logic.Entails (Inv blkId args) (wpBlockConc A C lm envCtx cfg fn ab post tailPost onExit blkId args) :=
  A.logic.entails_trans
    (A.logic.sepOr_intro_left (Inv blkId args) (wpBlockConc A C lm envCtx cfg fn ab post tailPost onExit blkId args))
    (wpBlockConc_coind A C lm envCtx cfg fn ab post tailPost onExit
      (fun b vs => A.logic.sepOr (Inv b vs) (wpBlockConc A C lm envCtx cfg fn ab post tailPost onExit b vs))
      (fun b vs => A.logic.sepOr_elim (hStep b vs)
        (A.logic.entails_trans (wpBlockConc_unfold A C lm envCtx cfg fn ab post tailPost onExit b vs)
          (wpBlockConcStep_mono A C lm envCtx cfg fn ab (fun _ _ => C.later_mono (A.logic.sepOr_intro_right _ _))
            (fun _ => A.logic.entails_refl _) (fun _ => A.logic.entails_refl _) (fun _ _ h => h) b vs))) blkId args)

/-- Zero-cost lifting from total-correctness sequential `wpBlockTerm` to concurrent `wpBlockConc`. -/
theorem wpBlockTerm_to_wpBlockConc (blkId : BlockId) (args : List Val) :
    A.logic.Entails (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit blkId args)
      (wpBlockConc A C lm envCtx cfg fn ab post tailPost onExit blkId args) :=
  wpBlockTerm_ind A lm envCtx cfg fn ab post tailPost onExit (wpBlockConc A C lm envCtx cfg fn ab post tailPost onExit)
    (fun b vs => A.logic.entails_trans (wpBlockStep_to_wpBlockConcStep A C lm envCtx cfg fn ab post tailPost onExit _ b vs)
      (A.logic.entails_trans (wpBlockConcStep_mono A C lm envCtx cfg fn ab (fun _ _ => C.later_intro)
        (fun _ => A.logic.entails_refl _) (fun _ => A.logic.entails_refl _) (fun _ _ h => h) b vs)
        (wpBlockConc_fold A C lm envCtx cfg fn ab post tailPost onExit b vs))) blkId args

/-- Eliminate a leading `maskTop` fancy update before `wpFnConc`. -/
theorem wpFnConc_fupd_left (entryArgs : List Val) :
    A.logic.Entails (C.fupd C.maskTop C.maskTop (wpFnConc A C lm envCtx cfg fn ab post tailPost onExit entryArgs))
      (wpFnConc A C lm envCtx cfg fn ab post tailPost onExit entryArgs) :=
  wpBlockConc_fupd_left A C lm envCtx cfg fn ab post tailPost onExit fn.entry entryArgs

/-- Whole-function Löb induction over entry arguments for `wpFnConc`. -/
theorem wpFnConc_loeb (Pre : List Val → Prop_)
    (hStep : ∀ args, A.logic.Entails
      (A.logic.sepConj (C.later (A.logic.sepForallT fun args' =>
        A.logic.sepImp (Pre args') (wpFnConc A C lm envCtx cfg fn ab post tailPost onExit args'))) (Pre args))
      (wpFnConc A C lm envCtx cfg fn ab post tailPost onExit args)) (entryArgs : List Val) :
    A.logic.Entails (Pre entryArgs) (wpFnConc A C lm envCtx cfg fn ab post tailPost onExit entryArgs) := by
  have hG := C.loeb (A.logic.sepForallT_intro fun args => A.logic.sepImp_intro (hStep args))
  have hElim := A.logic.sepImp_elim (A.logic.entails_trans hG (A.logic.sepForallT_elim _ entryArgs))
  rwa [A.logic.emp_sepConj] at hElim

/-- Derive `wpFnConc` from a guarded block invariant `Inv` covering `fn.entry`. -/
theorem wpFnConc_of_block_inv (Inv : BlockId → List Val → Prop_)
    (hStep : ∀ b vs, A.logic.Entails (Inv b vs) (wpBlockConcStep A C lm envCtx cfg fn ab post tailPost onExit
      (fun b' vs' => C.later (A.logic.sepOr (Inv b' vs') (wpBlockConc A C lm envCtx cfg fn ab post tailPost onExit b' vs'))) b vs))
    (entryArgs : List Val) :
    A.logic.Entails (Inv fn.entry entryArgs) (wpFnConc A C lm envCtx cfg fn ab post tailPost onExit entryArgs) :=
  wpBlockConc_loeb_step A C lm envCtx cfg fn ab post tailPost onExit Inv hStep fn.entry entryArgs

/-- Zero-cost lifting from any sequential `wpFnTerm` proof to concurrent `wpFnConc`. -/
theorem wpFnTerm_to_wpFnConc (entryArgs : List Val) :
    A.logic.Entails (wpFnTerm A lm envCtx cfg fn ab post tailPost onExit entryArgs)
      (wpFnConc A C lm envCtx cfg fn ab post tailPost onExit entryArgs) :=
  wpBlockTerm_to_wpBlockConc A C lm envCtx cfg fn ab post tailPost onExit fn.entry entryArgs

end

/-- `wpBlockConc` is monotone in `post`, `tailPost`, and `onExit`. -/
theorem wpBlockConc_mono {post1 post2 tailPost1 tailPost2 : List Val → Prop_}
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    (hPost : ∀ vs, A.logic.Entails (post1 vs) (post2 vs)) (hTail : ∀ vs, A.logic.Entails (tailPost1 vs) (tailPost2 vs))
    (hExit : ∀ o tr, onExit1 o tr → onExit2 o tr) (blkId : BlockId) (args : List Val) :
    A.logic.Entails (wpBlockConc A C lm envCtx cfg fn ab post1 tailPost1 onExit1 blkId args)
      (wpBlockConc A C lm envCtx cfg fn ab post2 tailPost2 onExit2 blkId args) :=
  wpBlockConc_coind A C lm envCtx cfg fn ab post2 tailPost2 onExit2 (wpBlockConc A C lm envCtx cfg fn ab post1 tailPost1 onExit1)
    (fun b vs => A.logic.entails_trans (wpBlockConc_unfold A C lm envCtx cfg fn ab post1 tailPost1 onExit1 b vs)
      (wpBlockConcStep_mono A C lm envCtx cfg fn ab (fun _ _ => A.logic.entails_refl _) hPost hTail hExit b vs)) blkId args

/-- `wpFnConc` is monotone in `post`, `tailPost`, and `onExit`. -/
theorem wpFnConc_mono {post1 post2 tailPost1 tailPost2 : List Val → Prop_}
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    (hPost : ∀ vs, A.logic.Entails (post1 vs) (post2 vs)) (hTail : ∀ vs, A.logic.Entails (tailPost1 vs) (tailPost2 vs))
    (hExit : ∀ o tr, onExit1 o tr → onExit2 o tr) (entryArgs : List Val) :
    A.logic.Entails (wpFnConc A C lm envCtx cfg fn ab post1 tailPost1 onExit1 entryArgs)
      (wpFnConc A C lm envCtx cfg fn ab post2 tailPost2 onExit2 entryArgs) :=
  wpBlockConc_mono A C lm envCtx cfg fn ab hPost hTail hExit fn.entry entryArgs

end

end ProofLib.V4
