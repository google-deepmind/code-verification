/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.MtWpUnified
public import ProofLib.Arm64.Core.MtWorldBridge
public import ProofLib.Arm64.Core.MtInvariants
public import ProofLib.Core.ModelCore
public import ProofLib.Arm64.Core.ModelSyscalls
import ProofLib.Arm64.Core.Model
import Iris.Algebra.OFE
import Iris.BI.DerivedLaws
import Iris.Instances.UPred.Instance

/-!
# Unified SC Concurrency Bridge & Single-Thread Step Lifter (`ProofLib.Core.MtWp`)

- **Layer / Role**: Internal unified Iris WP bridge (`ProofLib:Core`, untrusted).
- **Purpose**: Connects `ProofLib.Core.MtWpUnified` (the single SC concurrency program logic) to
  the sealed `AtomSep.SepProp` layer (`ProofLib.Logic.Core`) and lifts all single-threaded
  `ProofLib.Core.Model*` instruction and syscall rules into `{Extra}`-polymorphic
  `MtWpUnified.wpOneStepModeStop`:
  1. `mtWp`, `wpOneStepMt`, `wpOneStep`: thin erased-trace / exclusive-monitor wrappers directly
     over `MtWpUnified.wpStop` and `MtWpUnified.wpOneStepModeStop .div` (inheriting `£ 1` later
     credits via `wpOneStep_lc_step` / `wpOneStep_inv_lc`, Slot-13 `ExclMonUR`, `SpawnUR`, and
     `MtAdequacyUnified`).
  2. `{Extra}`-polymorphic, `WpMode`-polymorphic master single-thread-to-multi-thread lifter
     `wpOneStepModeStop_of_world_step` (plus `wpOneStep_of_world_step`), lifting every
     non-threading AArch64 instruction and Linux syscall from `ProofLib.Core.Model*` directly into
     `MtWpUnified.wpOneStepModeStop` at arbitrary mask `E`.
  3. Unified dual-mode execution anchor `UnifiedExecAt` (`ownMode .total → SingleExecAt` and
     `ownMode .conc → MtExecAt`, where `MtExecAt` targets `MtWpUnified.wpStop`).
-/

public section

local stepindex Nat

namespace AtomSep.MtIris

open AsmCore AsmCore.Process Arm64 Arm64.Process
open Iris Iris.OFE Iris.ORA Iris.BI

/-! ## 1. `Timeless` Instances & BI Helpers -/

theorem mt_sep_pure_elim_l {φ : Prop} {P Q : MtIProp} (h : φ → P ⊢ Q) :
    iprop(⌜φ⌝ ∗ P) ⊢ Q :=
  (Iris.BI.and_intro Iris.BI.sep_elim_left Iris.BI.sep_elim_right).trans
    (Iris.BI.pure_elim_left h)

theorem mt_sep_pure_intro_l {φ : Prop} {P Q : MtIProp} (h : φ) (hPQ : P ⊢ Q) :
    P ⊢ iprop(⌜φ⌝ ∗ Q) :=
  Iris.BI.emp_sep.mpr.trans (Iris.BI.sep_mono (Iris.BI.pure_intro h) hPQ)

theorem mt_sep_pure_intro_r {φ : Prop} {P Q : MtIProp} (h : φ) (hPQ : P ⊢ Q) :
    P ⊢ iprop(Q ∗ ⌜φ⌝) :=
  (mt_sep_pure_intro_l h hPQ).trans Iris.BI.sep_comm.mp


/-! ## 2. Unified `MtWpUnified`-Backed Wrappers (`mtWp`, `wpOneStepMt`, `wpOneStep`) -/

/-- Lift a `ProcessOutcome → Prop` exit postcondition into `MtWpUnified`'s `TermOutcome`
    (disallowing OOM). -/
@[expose] def exitedOnly (onExit : ProcessOutcome → Prop)
    (_ms : MtState) (term : TermOutcome) (_tr : List Arm64.Effect) : Prop :=
  match term with
  | .exited out => onExit out
  | .oom _ => False

/-- Erased-trace & exclusive-monitor-polymorphic specialization of `MtWpUnified.wpStop`
    backing sealed `AtomSep.MtWp`. -/
def mtWp (onExit : ProcessOutcome → Prop) (tid : Tid) (E : CoPset) (pc : BitVec 64) : MtIProp :=
  iprop(erasedTrace -∗ (∃ r : ExclRes, exclMonAt tid r) -∗
    wpStop (Extra := DefaultExtra) Program.pureMem (termStop (exitedOnly onExit)) tid E pc)

/-- General single-step atomic WP modality `wpOneStepMt`, backed directly by
    `MtWpUnified.wpOneStepModeStop .div` (supporting non-blocking steps, blocking `FUTEX_WAIT`,
    Slot-13 `exclMonAt`, and `£ 1` later credits). -/
def wpOneStepMt (onExit : ProcessOutcome → Prop) (tid : Tid) (E : CoPset) (pc : BitVec 64)
    (Post : ThreadNextU → MtIProp) : MtIProp :=
  iprop(erasedTrace -∗ (∃ r : ExclRes, exclMonAt tid r) -∗
    wpOneStepModeStop (Extra := DefaultExtra) .div Program.pureMem
      (termStop (exitedOnly onExit))
      (wpStop (Extra := DefaultExtra) Program.pureMem (termStop (exitedOnly onExit)))
      tid E pc (fun tn => match tn with
        | .done => Post .done
        | .runnable pc' => iprop((∃ r' : ExclRes, exclMonAt tid r') ∗ Post (.runnable pc'))
        | .blocked pc' rb' => iprop((∃ r' : ExclRes, exclMonAt tid r') ∗ Post (.blocked pc' rb'))))

/-- Non-blocking single-step atomic WP modality `wpOneStep`, backed directly by
    `MtWpUnified.wpOneStepModeStop .div`. -/
def wpOneStep (onExit : ProcessOutcome → Prop) (tid : Tid) (E : CoPset) (pc : BitVec 64)
    (Post : Option (BitVec 64) → MtIProp) : MtIProp :=
  wpOneStepMt onExit tid E pc (fun tn =>
    match tn with
    | .done => Post none
    | .runnable pc' => Post (some pc')
    | .blocked _ _ => iprop(⌜False⌝))

/-- Direct 1-line bridge from `mtWp` to `MtWpUnified.wpStop (Extra := DefaultExtra)`. -/
theorem mtWp_to_wpStop {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {r : ExclRes} :
    iprop(mtWp onExit tid E pc ∗ erasedTrace ∗ exclMonAt tid r) ⊢
      wpStop (Extra := DefaultExtra) Program.pureMem (termStop (exitedOnly onExit)) tid E pc := by
  unfold mtWp
  refine Iris.BI.sep_assoc.mpr.trans ?_
  refine (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) (Iris.BI.exists_intro r)).trans ?_
  exact Iris.BI.wand_elim .rfl

/-- Direct 1-line bridge from `MtWpUnified.wpStop (Extra := DefaultExtra)` to `mtWp`. -/
theorem wpStop_to_mtWp {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset} {pc : BitVec 64} :
    wpStop (Extra := DefaultExtra) Program.pureMem (termStop (exitedOnly onExit)) tid E pc ⊢
      mtWp onExit tid E pc := by
  unfold mtWp
  exact Iris.BI.wand_intro (Iris.BI.wand_intro (Iris.BI.sep_elim_left.trans Iris.BI.sep_elim_left))

private theorem swap3_mt {Extra : Nat → Iris.GFunctor} {A B C : MtIPropFor Extra} :
    iprop((A ∗ B) ∗ C) ⊢ iprop((A ∗ C) ∗ B) :=
  Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp).trans Iris.BI.sep_assoc.mpr)

private theorem dup_erasedTrace {Extra : Nat → Iris.GFunctor} :
    erasedTrace (Extra := Extra) ⊢ iprop(erasedTrace ∗ erasedTrace) :=
  Iris.BI.persistent_sep_dup_mp

theorem wpOneStepMt_to_wp {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset} {pc : BitVec 64} :
    wpOneStepMt onExit tid E pc (fun tn =>
      match tn with
      | .done => iprop(emp)
      | .runnable pc' => mtWp onExit tid E pc'
      | .blocked pc' rb' =>
        iprop(ownMtFrag (atTid tid (fragRegs { rb' with x0 := 0#64 })) -∗ mtWp onExit tid E (pc' + 4#64))) ⊢
      mtWp onExit tid E pc := by
  unfold wpOneStepMt mtWp
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  let body : MtIProp :=
    iprop(erasedTrace -∗ (∃ r : ExclRes, exclMonAt tid r) -∗
      wpOneStepModeStop (Extra := DefaultExtra) .div Program.pureMem
        (termStop (exitedOnly onExit))
        (wpStop (Extra := DefaultExtra) Program.pureMem (termStop (exitedOnly onExit)))
        tid E pc (fun tn => match tn with
          | .done => iprop(emp)
          | .runnable pc' => iprop((∃ r' : ExclRes, exclMonAt tid r') ∗
              (erasedTrace -∗ (∃ r : ExclRes, exclMonAt tid r) -∗
                wpStop (Extra := DefaultExtra) Program.pureMem (termStop (exitedOnly onExit)) tid E pc'))
          | .blocked pc' rb' => iprop((∃ r' : ExclRes, exclMonAt tid r') ∗
              (ownMtFrag (atTid tid (fragRegs { rb' with x0 := 0#64 })) -∗
                erasedTrace -∗ (∃ r : ExclRes, exclMonAt tid r) -∗
                wpStop (Extra := DefaultExtra) Program.pureMem (termStop (exitedOnly onExit)) tid E (pc' + 4#64)))))
  have hdup : iprop((body ∗ erasedTrace) ∗ (∃ r : ExclRes, exclMonAt tid r)) ⊢
      iprop(((body ∗ erasedTrace) ∗ (∃ r : ExclRes, exclMonAt tid r)) ∗ erasedTrace) := by
    refine (Iris.BI.sep_mono (Iris.BI.sep_mono .rfl dup_erasedTrace) .rfl).trans ?_
    refine (Iris.BI.sep_mono Iris.BI.sep_assoc.mpr .rfl).trans swap3_mt
  refine hdup.trans ?_
  refine (Iris.BI.sep_mono ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)) .rfl).trans ?_
  refine wpOneStepModeStop_frame_r.trans ?_
  conv => rhs; rw [wpStop_unfold, wpPreModeStop_eq]
  refine wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn => ?_
  cases tn with
  | done => rw [threadContOf_done]; exact Iris.BI.affine
  | runnable pc' =>
    rw [threadContOf_runnable]
    refine (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans ?_
    refine swap3_mt.trans ?_
    exact (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)
  | blocked pc' rb' =>
    rw [threadContOf_blocked_div]
    apply Iris.BI.wand_intro
    refine swap3_mt.trans ?_
    refine (Iris.BI.sep_mono (Iris.BI.sep_assoc.mp.trans
      (Iris.BI.sep_mono .rfl (Iris.BI.wand_elim .rfl))) .rfl).trans ?_
    refine (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans ?_
    refine swap3_mt.trans ?_
    exact (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)

theorem wpOneStepMt_mono {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {Post1 Post2 : ThreadNextU → MtIProp} (h : ∀ tn, Post1 tn ⊢ Post2 tn) :
    wpOneStepMt onExit tid E pc Post1 ⊢ wpOneStepMt onExit tid E pc Post2 := by
  unfold wpOneStepMt
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  refine ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)).trans ?_
  refine wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn => ?_
  cases tn with
  | done => exact h .done
  | runnable pc' => exact Iris.BI.sep_mono .rfl (h (.runnable pc'))
  | blocked pc' rb' => exact Iris.BI.sep_mono .rfl (h (.blocked pc' rb'))

theorem wpOneStep_to_wp {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset} {pc : BitVec 64} :
    wpOneStep onExit tid E pc (fun opc => match opc with | some pc' => mtWp onExit tid E pc' | none => iprop(emp)) ⊢
      mtWp onExit tid E pc := by
  refine (wpOneStepMt_mono fun tn => ?_).trans wpOneStepMt_to_wp
  cases tn with
  | done => exact .rfl
  | runnable _ => exact .rfl
  | blocked _ _ => exact Iris.BI.pure_elim' False.elim

theorem wpOneStep_mono {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {Post1 Post2 : Option (BitVec 64) → MtIProp} (h : ∀ opc, Post1 opc ⊢ Post2 opc) :
    wpOneStep onExit tid E pc Post1 ⊢ wpOneStep onExit tid E pc Post2 := by
  refine wpOneStepMt_mono fun tn => ?_
  cases tn with
  | done => exact h none
  | runnable pc' => exact h (some pc')
  | blocked _ _ => exact .rfl

theorem wpOneStepMt_frame_r {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {Post : ThreadNextU → MtIProp} {R : MtIProp} :
    iprop(wpOneStepMt onExit tid E pc Post ∗ R) ⊢
      wpOneStepMt onExit tid E pc (fun tn => iprop(Post tn ∗ R)) := by
  unfold wpOneStepMt
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  refine ((Iris.BI.sep_mono swap3_mt .rfl).trans swap3_mt).trans ?_
  refine (Iris.BI.sep_mono ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)) .rfl).trans ?_
  refine wpOneStepModeStop_frame_r.trans (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn => ?_)
  cases tn with
  | done => exact .rfl
  | runnable _ => exact Iris.BI.sep_assoc.mp
  | blocked _ _ => exact Iris.BI.sep_assoc.mp

theorem wpOneStep_frame_r {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {Post : Option (BitVec 64) → MtIProp} {R : MtIProp} :
    iprop(wpOneStep onExit tid E pc Post ∗ R) ⊢
      wpOneStep onExit tid E pc (fun opc => iprop(Post opc ∗ R)) := by
  refine wpOneStepMt_frame_r.trans (wpOneStepMt_mono fun tn => ?_)
  cases tn with
  | done => exact .rfl
  | runnable _ => exact .rfl
  | blocked _ _ => exact Iris.BI.sep_elim_left

theorem wpOneStepMt_fupd_open {onExit : ProcessOutcome → Prop} {tid : Tid}
    {E1 E2 : CoPset} {pc : BitVec 64} {Post : ThreadNextU → MtIProp} :
    iprop(|={E1,E2}=> wpOneStepMt onExit tid E2 pc (fun tn => iprop(|={E2,E1}=> Post tn))) ⊢
      wpOneStepMt onExit tid E1 pc Post := by
  unfold wpOneStepMt
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  refine ((Iris.BI.sep_mono fupd_frame_r .rfl).trans fupd_frame_r).trans ?_
  refine (fupd_mono ?_).trans wpOneStepModeStop_fupd_open
  refine ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)).trans ?_
  refine wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn => ?_
  cases tn with
  | done => exact .rfl
  | runnable _ => exact fupd_frame_l
  | blocked _ _ => exact fupd_frame_l

theorem wpOneStep_fupd_open {onExit : ProcessOutcome → Prop} {tid : Tid}
    {E1 E2 : CoPset} {pc : BitVec 64} {Post : Option (BitVec 64) → MtIProp} :
    iprop(|={E1,E2}=> wpOneStep onExit tid E2 pc (fun opc => iprop(|={E2,E1}=> Post opc))) ⊢
      wpOneStep onExit tid E1 pc Post := by
  refine (fupd_mono (wpOneStepMt_mono fun tn => ?_)).trans wpOneStepMt_fupd_open
  cases tn with
  | done => exact .rfl
  | runnable _ => exact .rfl
  | blocked _ _ => exact Iris.BI.pure_elim' False.elim

theorem fupd_wpOneStepMt {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {Post : ThreadNextU → MtIProp} :
    iprop(|={E,E}=> wpOneStepMt onExit tid E pc Post) ⊢ wpOneStepMt onExit tid E pc Post :=
  (fupd_mono (wpOneStepMt_mono fun _ => fupd_intro)).trans wpOneStepMt_fupd_open

theorem fupd_wpOneStep {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {Post : Option (BitVec 64) → MtIProp} :
    iprop(|={E,E}=> wpOneStep onExit tid E pc Post) ⊢ wpOneStep onExit tid E pc Post :=
  (fupd_mono (wpOneStep_mono fun _ => fupd_intro)).trans wpOneStep_fupd_open

theorem fupd_mtWp {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset} {pc : BitVec 64} :
    iprop(|={E,E}=> mtWp onExit tid E pc) ⊢ mtWp onExit tid E pc := by
  unfold mtWp
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  refine ((Iris.BI.sep_mono fupd_frame_r .rfl).trans fupd_frame_r).trans ?_
  refine (fupd_mono ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl))).trans ?_
  rw [← wpModeStop_div]
  exact wpModeStop_fupd (m := .div)

theorem bupd_mtWp {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset} {pc : BitVec 64} :
    iprop(|==> mtWp onExit tid E pc) ⊢ mtWp onExit tid E pc :=
  bupd_fupd.trans fupd_mtWp

/-- Lift any `.tot` `wpOneStepModeStop` into `wpOneStepMt` while minting one later credit `£ 1`
    directly into the postcondition! -/
theorem wpOneStepMt_of_tot_lc {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {Post : ThreadNextU → MtIProp} :
    iprop(erasedTrace -∗ (∃ r : ExclRes, exclMonAt tid r) -∗
      wpOneStepModeStop (Extra := DefaultExtra) .tot Program.pureMem
        (termStop (exitedOnly onExit))
        (wpStop (Extra := DefaultExtra) Program.pureMem (termStop (exitedOnly onExit)))
        tid E pc (fun tn => match tn with
          | .done => iprop((£ 1 : MtIProp) -∗ Post .done)
          | .runnable pc' => iprop((£ 1 : MtIProp) -∗ (∃ r' : ExclRes, exclMonAt tid r') ∗ Post (.runnable pc'))
          | .blocked pc' rb' => iprop((£ 1 : MtIProp) -∗ (∃ r' : ExclRes, exclMonAt tid r') ∗ Post (.blocked pc' rb')))) ⊢
      wpOneStepMt onExit tid E pc Post := by
  unfold wpOneStepMt
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  refine ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)).trans ?_
  refine (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn => ?_).trans wpOneStepModeStop_tot_to_div_lc
  cases tn <;> exact .rfl

/-- Open an arbitrary impredicative Iris invariant `inv N I` (`N ⊆ E`) around a `wpOneStepMt` step. -/
theorem wpOneStepMt_inv {onExit : ProcessOutcome → Prop} {tid : Tid} {N E : CoPset} {pc : BitVec 64}
    (hsub : N ⊆ E) (I : MtIProp) {Post : ThreadNextU → MtIProp} :
    iprop(inv N I ∗
          (▷ I -∗ wpOneStepMt onExit tid (E \ N) pc (fun tn => iprop(▷ I ∗ Post tn)))) ⊢
      wpOneStepMt onExit tid E pc Post := by
  refine ((Iris.BI.sep_mono (inv_acc N E hsub I) .rfl).trans fupd_frame_r).trans ?_
  refine (fupd_mono ?_).trans wpOneStepMt_fupd_open
  have h1 :
      iprop((▷ I ∗ (▷ I -∗ |={E \ N,E}=> emp)) ∗
            (▷ I -∗ wpOneStepMt onExit tid (E \ N) pc (fun tn => iprop(▷ I ∗ Post tn)))) ⊢
        iprop(wpOneStepMt onExit tid (E \ N) pc (fun tn => iprop(▷ I ∗ Post tn)) ∗
              (▷ I -∗ |={E \ N,E}=> emp)) := by
    refine (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans (Iris.BI.sep_assoc.mp.trans ?_)
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))).trans ?_
    exact Iris.BI.sep_comm.mp
  refine h1.trans (wpOneStepMt_frame_r.trans (wpOneStepMt_mono fun tn => ?_))
  have h2 :
      iprop((▷ I ∗ Post tn) ∗ (▷ I -∗ |={E \ N,E}=> emp)) ⊢
        iprop((|={E \ N,E}=> emp) ∗ Post tn) := by
    refine (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans (Iris.BI.sep_assoc.mp.trans ?_)
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))).trans ?_
    exact Iris.BI.sep_comm.mp
  exact h2.trans (fupd_frame_r.trans (fupd_mono Iris.BI.emp_sep.mp))

/-- Open a timeless impredicative Iris invariant `inv N I` (`N ⊆ E`) around a `wpOneStepMt` step. -/
theorem wpOneStepMt_inv_timeless {onExit : ProcessOutcome → Prop} {tid : Tid} {N E : CoPset}
    {pc : BitVec 64} (hsub : N ⊆ E) (I : MtIProp) [Iris.BI.Timeless I] {Post : ThreadNextU → MtIProp} :
    iprop(inv N I ∗
          (I -∗ wpOneStepMt onExit tid (E \ N) pc (fun tn => iprop(I ∗ Post tn)))) ⊢
      wpOneStepMt onExit tid E pc Post := by
  refine ((Iris.BI.sep_mono (inv_acc_timeless N E hsub I) .rfl).trans fupd_frame_r).trans ?_
  refine (fupd_mono ?_).trans wpOneStepMt_fupd_open
  have h1 :
      iprop((I ∗ (I -∗ |={E \ N,E}=> emp)) ∗
            (I -∗ wpOneStepMt onExit tid (E \ N) pc (fun tn => iprop(I ∗ Post tn)))) ⊢
        iprop(wpOneStepMt onExit tid (E \ N) pc (fun tn => iprop(I ∗ Post tn)) ∗
              (I -∗ |={E \ N,E}=> emp)) := by
    refine (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans (Iris.BI.sep_assoc.mp.trans ?_)
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))).trans ?_
    exact Iris.BI.sep_comm.mp
  refine h1.trans (wpOneStepMt_frame_r.trans (wpOneStepMt_mono fun tn => ?_))
  have h2 :
      iprop((I ∗ Post tn) ∗ (I -∗ |={E \ N,E}=> emp)) ⊢
        iprop((|={E \ N,E}=> emp) ∗ Post tn) := by
    refine (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans (Iris.BI.sep_assoc.mp.trans ?_)
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))).trans ?_
    exact Iris.BI.sep_comm.mp
  exact h2.trans (fupd_frame_r.trans (fupd_mono Iris.BI.emp_sep.mp))

/-- Open an arbitrary (possibly non-timeless) impredicative Iris invariant `inv N I` (`N ⊆ E`)
    by spending one later credit `£ 1` via `inv_acc_lc`, stripping `▷` before the step. -/
theorem wpOneStepMt_inv_lc {onExit : ProcessOutcome → Prop} {tid : Tid} {N E : CoPset}
    {pc : BitVec 64} (hsub : N ⊆ E) (I : MtIProp) {Post : ThreadNextU → MtIProp} :
    iprop(inv N I ∗ (£ 1 : MtIProp) ∗
          (I -∗ wpOneStepMt onExit tid (E \ N) pc (fun tn => iprop(I ∗ Post tn)))) ⊢
      wpOneStepMt onExit tid E pc Post := by
  refine Iris.BI.sep_assoc.mpr.trans ?_
  refine ((Iris.BI.sep_mono (inv_acc_lc N E hsub I) .rfl).trans fupd_frame_r).trans ?_
  refine (fupd_mono ?_).trans wpOneStepMt_fupd_open
  have h1 :
      iprop((I ∗ (I -∗ |={E \ N,E}=> emp)) ∗
            (I -∗ wpOneStepMt onExit tid (E \ N) pc (fun tn => iprop(I ∗ Post tn)))) ⊢
        iprop(wpOneStepMt onExit tid (E \ N) pc (fun tn => iprop(I ∗ Post tn)) ∗
              (I -∗ |={E \ N,E}=> emp)) := by
    refine (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans (Iris.BI.sep_assoc.mp.trans ?_)
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))).trans ?_
    exact Iris.BI.sep_comm.mp
  refine h1.trans (wpOneStepMt_frame_r.trans (wpOneStepMt_mono fun tn => ?_))
  have h2 :
      iprop((I ∗ Post tn) ∗ (I -∗ |={E \ N,E}=> emp)) ⊢
        iprop((|={E \ N,E}=> emp) ∗ Post tn) := by
    refine (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans (Iris.BI.sep_assoc.mp.trans ?_)
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))).trans ?_
    exact Iris.BI.sep_comm.mp
  exact h2.trans (fupd_frame_r.trans (fupd_mono Iris.BI.emp_sep.mp))

theorem wpOneStep_inv {onExit : ProcessOutcome → Prop} {tid : Tid} {N E : CoPset} {pc : BitVec 64}
    (hsub : N ⊆ E) (I : MtIProp) {Post : Option (BitVec 64) → MtIProp} :
    iprop(inv N I ∗
          (▷ I -∗ wpOneStep onExit tid (E \ N) pc (fun opc => iprop(▷ I ∗ Post opc)))) ⊢
      wpOneStep onExit tid E pc Post := by
  refine (Iris.BI.sep_mono .rfl (Iris.BI.wand_mono .rfl (wpOneStepMt_mono fun tn => ?_))).trans
    (wpOneStepMt_inv hsub I)
  cases tn with
  | done => exact .rfl
  | runnable _ => exact .rfl
  | blocked _ _ => exact Iris.BI.pure_elim' False.elim

theorem wpOneStep_inv_timeless {onExit : ProcessOutcome → Prop} {tid : Tid} {N E : CoPset}
    {pc : BitVec 64} (hsub : N ⊆ E) (I : MtIProp) [Iris.BI.Timeless I] {Post : Option (BitVec 64) → MtIProp} :
    iprop(inv N I ∗
          (I -∗ wpOneStep onExit tid (E \ N) pc (fun opc => iprop(I ∗ Post opc)))) ⊢
      wpOneStep onExit tid E pc Post := by
  refine (Iris.BI.sep_mono .rfl (Iris.BI.wand_mono .rfl (wpOneStepMt_mono fun tn => ?_))).trans
    (wpOneStepMt_inv_timeless hsub I)
  cases tn with
  | done => exact .rfl
  | runnable _ => exact .rfl
  | blocked _ _ => exact Iris.BI.pure_elim' False.elim

theorem wpOneStep_inv_lc {onExit : ProcessOutcome → Prop} {tid : Tid} {N E : CoPset}
    {pc : BitVec 64} (hsub : N ⊆ E) (I : MtIProp) {Post : Option (BitVec 64) → MtIProp} :
    iprop(inv N I ∗ (£ 1 : MtIProp) ∗
          (I -∗ wpOneStep onExit tid (E \ N) pc (fun opc => iprop(I ∗ Post opc)))) ⊢
      wpOneStep onExit tid E pc Post := by
  refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.wand_mono .rfl (wpOneStepMt_mono fun tn => ?_)))).trans
    (wpOneStepMt_inv_lc hsub I)
  cases tn with
  | done => exact .rfl
  | runnable _ => exact .rfl
  | blocked _ _ => exact Iris.BI.pure_elim' False.elim

theorem mt_loeb {P : MtIProp} (h : iprop(▷ P) ⊢ P) : (iprop(emp) : MtIProp) ⊢ P :=
  mtU_loeb h

theorem mt_loeb_pers {P : MtIProp} (h : iprop(▷ □ P) ⊢ P) : (iprop(emp) : MtIProp) ⊢ iprop(□ P) :=
  mt_loeb (Iris.BI.intuitionistically_intro h)

theorem mtWp_loeb {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {P : BitVec 64 → MtIProp}
    (h : iprop(▷ (∀ pc, P pc -∗ mtWp onExit tid E pc)) ⊢
         iprop(∀ pc, P pc -∗ mtWp onExit tid E pc)) :
    ∀ pc, P pc ⊢ mtWp onExit tid E pc := by
  have hall : (iprop(emp) : MtIProp) ⊢ iprop(∀ pc, P pc -∗ mtWp onExit tid E pc) := mt_loeb h
  intro pc
  exact Iris.BI.emp_sep.mpr.trans
    ((Iris.BI.sep_mono (hall.trans (Iris.BI.forall_elim pc)) .rfl).trans (Iris.BI.wand_elim .rfl))

theorem mtWp_loeb_at {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {P : MtIProp}
    (h : iprop(▷ (P -∗ mtWp onExit tid E pc)) ⊢ iprop(P -∗ mtWp onExit tid E pc)) :
    P ⊢ mtWp onExit tid E pc := by
  have h1 : (iprop(emp) : MtIProp) ⊢ iprop(P -∗ mtWp onExit tid E pc) := mt_loeb h
  exact Iris.BI.emp_sep.mpr.trans ((Iris.BI.sep_mono h1 .rfl).trans (Iris.BI.wand_elim .rfl))

theorem wpOneStepMt_later_frame {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {Post : ThreadNextU → MtIProp} {R : MtIProp} :
    iprop(wpOneStepMt onExit tid E pc Post ∗ ▷ R) ⊢
      wpOneStepMt onExit tid E pc (fun tn => iprop(Post tn ∗ R)) := by
  unfold wpOneStepMt
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  refine ((Iris.BI.sep_mono swap3_mt .rfl).trans swap3_mt).trans ?_
  refine (Iris.BI.sep_mono ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)) .rfl).trans ?_
  refine wpOneStepModeStop_div_later_frame.trans (wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn => ?_)
  cases tn with
  | done => exact .rfl
  | runnable _ => exact Iris.BI.sep_assoc.mp
  | blocked _ _ => exact Iris.BI.sep_assoc.mp

theorem wpOneStep_later_frame {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {Post : Option (BitVec 64) → MtIProp} {R : MtIProp} :
    iprop(wpOneStep onExit tid E pc Post ∗ ▷ R) ⊢
      wpOneStep onExit tid E pc (fun opc => iprop(Post opc ∗ R)) := by
  refine wpOneStepMt_later_frame.trans (wpOneStepMt_mono fun tn => ?_)
  cases tn with
  | done => exact .rfl
  | runnable _ => exact .rfl
  | blocked _ _ => exact Iris.BI.sep_elim_left

theorem mtWp_mono_onExit {onExit1 onExit2 : ProcessOutcome → Prop}
    (himp : ∀ o, onExit1 o → onExit2 o) (tid : Tid) (E : CoPset) (pc : BitVec 64) :
    mtWp onExit1 tid E pc ⊢ mtWp onExit2 tid E pc := by
  unfold mtWp
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  refine ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)).trans ?_
  refine wpStop_mono (fun ms tr ⟨term, ht, hex⟩ => ⟨term, ht, ?_⟩) tid E pc
  cases term with
  | exited out => exact himp out hex
  | oom _ => exact hex

/-- Perform a state-preserving basic update against `ownMtStateAuth ms` inside `mtWp`. -/
theorem mtWp_bupd_state {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {P : MtIProp}
    (h : ∀ ms : GhostMtState,
      iprop(ownMtStateAuth ms ∗ P) ⊢ |==> iprop(ownMtStateAuth ms ∗ mtWp onExit tid E pc)) :
    P ⊢ mtWp onExit tid E pc := by
  unfold mtWp
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  refine wpStop_observe_state fun ms => ?_
  have h1 : ∀ A B C D : MtIProp,
      iprop(A ∗ ((B ∗ C) ∗ D)) ⊢ iprop(((A ∗ B) ∗ C) ∗ D) := fun A B C D => by
    calc iprop(A ∗ ((B ∗ C) ∗ D))
        ⊢ iprop((A ∗ (B ∗ C)) ∗ D) := Iris.BI.sep_assoc.mpr
      _ ⊢ iprop(((A ∗ B) ∗ C) ∗ D) := Iris.BI.sep_mono Iris.BI.sep_assoc.mpr .rfl
  refine (h1 _ _ _ _).trans ?_
  refine (Iris.BI.sep_mono (Iris.BI.sep_mono (h ms) .rfl) .rfl).trans ?_
  refine (Iris.BI.sep_mono Iris.bupd_frame_right .rfl).trans (Iris.bupd_frame_right.trans (Iris.BIUpdate.mono ?_))
  unfold mtWp
  have h2 : ∀ A W C D : MtIProp,
      iprop(((A ∗ (C -∗ D -∗ W)) ∗ C) ∗ D) ⊢ iprop(A ∗ W) := fun A W C D => by
    calc iprop(((A ∗ (C -∗ D -∗ W)) ∗ C) ∗ D)
        ⊢ iprop((A ∗ ((C -∗ D -∗ W) ∗ C)) ∗ D) := Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl
      _ ⊢ iprop((A ∗ (D -∗ W)) ∗ D) := Iris.BI.sep_mono (Iris.BI.sep_mono .rfl (Iris.BI.wand_elim .rfl)) .rfl
      _ ⊢ iprop(A ∗ ((D -∗ W) ∗ D)) := Iris.BI.sep_assoc.mp
      _ ⊢ iprop(A ∗ W) := Iris.BI.sep_mono .rfl (Iris.BI.wand_elim .rfl)
  exact h2 _ _ _ _

/-- Observe the authoritative `GhostMtState` inside `mtWp` without unfolding the WP core. -/
theorem mtWp_observe_state {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {P : MtIProp}
    (h : ∀ ms : GhostMtState, iprop(ownMtStateAuth ms ∗ P) ⊢ iprop(ownMtStateAuth ms ∗ mtWp onExit tid E pc)) :
    P ⊢ mtWp onExit tid E pc :=
  mtWp_bupd_state fun ms => (h ms).trans Iris.BIUpdate.intro

/-- Concurrent WP with a pure memory precondition `Pmem ms.shared.mem` observed on the first step
    (backed directly by `MtWpUnified.wpOneStepModeStopMem`). -/
def mtWpMem (onExit : ProcessOutcome → Prop) (tid : Tid) (pc : BitVec 64)
    (Pmem : Memory → Prop) : MtIProp :=
  iprop(erasedTrace -∗ (∃ r : ExclRes, exclMonAt tid r) -∗
    wpOneStepModeStopMem (Extra := DefaultExtra) .div Program.pureMem
      (termStop (exitedOnly onExit))
      (wpStop (Extra := DefaultExtra) Program.pureMem (termStop (exitedOnly onExit)))
      tid ⊤ pc Pmem
      (fun tn => threadContOf .div (wpStop (Extra := DefaultExtra) Program.pureMem (termStop (exitedOnly onExit))) tid ⊤ tn))

theorem mtWpMem_true_to_mtWp {onExit : ProcessOutcome → Prop} {tid : Tid} {pc : BitVec 64} :
    mtWpMem onExit tid pc (fun _ => True) ⊢ mtWp onExit tid ⊤ pc := by
  unfold mtWpMem mtWp
  refine Iris.BI.wand_mono .rfl (Iris.BI.wand_mono .rfl ?_)
  conv => rhs; rw [wpStop_unfold, wpPreModeStop_eq]
  exact wpOneStepModeStopMem_true_to_base

theorem mtWpMem_bupd {onExit : ProcessOutcome → Prop} {tid : Tid} {pc : BitVec 64}
    {Pmem : Memory → Prop} :
    (|==> mtWpMem onExit tid pc Pmem) ⊢ mtWpMem onExit tid pc Pmem := by
  unfold mtWpMem
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  refine ((Iris.BI.sep_mono Iris.bupd_frame_right .rfl).trans Iris.bupd_frame_right).trans ?_
  refine (Iris.BIUpdate.mono ?_).trans wpOneStepModeStopMem_bupd_left
  exact (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)

theorem mtWpMem_bupd_state {onExit : ProcessOutcome → Prop} {tid : Tid} {pc : BitVec 64}
    {Pmem Pmem' : Memory → Prop} {P : MtIProp}
    (h : ∀ ms : GhostMtState, Pmem ms.shared.mem →
      iprop(ownMtStateAuth ms ∗ P) ⊢
        |==> iprop(ownMtStateAuth ms ∗ ⌜Pmem' ms.shared.mem⌝ ∗ mtWpMem onExit tid pc Pmem')) :
    P ⊢ mtWpMem onExit tid pc Pmem := by
  unfold mtWpMem
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  refine wpOneStepModeStopMem_bupd_state (Pmem' := Pmem') fun ms hPm => ?_
  have h1 : ∀ A B C D : MtIProp,
      iprop(A ∗ ((B ∗ C) ∗ D)) ⊢ iprop(((A ∗ B) ∗ C) ∗ D) := fun A B C D => by
    calc iprop(A ∗ ((B ∗ C) ∗ D))
        ⊢ iprop((A ∗ (B ∗ C)) ∗ D) := Iris.BI.sep_assoc.mpr
      _ ⊢ iprop(((A ∗ B) ∗ C) ∗ D) := Iris.BI.sep_mono Iris.BI.sep_assoc.mpr .rfl
  refine (h1 _ _ _ _).trans ?_
  refine (Iris.BI.sep_mono (Iris.BI.sep_mono (h ms hPm) .rfl) .rfl).trans ?_
  refine (Iris.BI.sep_mono Iris.bupd_frame_right .rfl).trans (Iris.bupd_frame_right.trans (Iris.BIUpdate.mono ?_))
  unfold mtWpMem
  have h2 : ∀ A Q W C D : MtIProp,
      iprop(((A ∗ Q ∗ (C -∗ D -∗ W)) ∗ C) ∗ D) ⊢ iprop(A ∗ Q ∗ W) := fun A Q W C D => by
    calc iprop(((A ∗ Q ∗ (C -∗ D -∗ W)) ∗ C) ∗ D)
        ⊢ iprop((A ∗ (Q ∗ ((C -∗ D -∗ W) ∗ C))) ∗ D) :=
            Iris.BI.sep_mono (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp)) .rfl
      _ ⊢ iprop((A ∗ (Q ∗ (D -∗ W))) ∗ D) :=
            Iris.BI.sep_mono (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.wand_elim .rfl))) .rfl
      _ ⊢ iprop(A ∗ (Q ∗ ((D -∗ W) ∗ D))) :=
            Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp)
      _ ⊢ iprop(A ∗ Q ∗ W) := Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.wand_elim .rfl))
  exact h2 _ _ _ _ _

/-- Perform a state-preserving basic update against `ownMtStateAuth ms` inside `wpOneStepMt`. -/
theorem wpOneStepMt_bupd_state {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {P : MtIProp} {Post : ThreadNextU → MtIProp}
    (h : ∀ ms : GhostMtState,
      iprop(ownMtStateAuth ms ∗ P) ⊢ |==> iprop(ownMtStateAuth ms ∗ wpOneStepMt onExit tid E pc Post)) :
    P ⊢ wpOneStepMt onExit tid E pc Post := by
  unfold wpOneStepMt
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  refine wpOneStepModeStop_bupd_state fun ms => ?_
  have h1 : ∀ A B C D : MtIProp,
      iprop(A ∗ ((B ∗ C) ∗ D)) ⊢ iprop(((A ∗ B) ∗ C) ∗ D) := fun A B C D => by
    calc iprop(A ∗ ((B ∗ C) ∗ D))
        ⊢ iprop((A ∗ (B ∗ C)) ∗ D) := Iris.BI.sep_assoc.mpr
      _ ⊢ iprop(((A ∗ B) ∗ C) ∗ D) := Iris.BI.sep_mono Iris.BI.sep_assoc.mpr .rfl
  refine (h1 _ _ _ _).trans ?_
  refine (Iris.BI.sep_mono (Iris.BI.sep_mono (h ms) .rfl) .rfl).trans ?_
  refine ((Iris.BI.sep_mono Iris.bupd_frame_right .rfl).trans Iris.bupd_frame_right).trans (Iris.BIUpdate.mono ?_)
  unfold wpOneStepMt
  have h2 : ∀ A W C D : MtIProp,
      iprop(((A ∗ (C -∗ D -∗ W)) ∗ C) ∗ D) ⊢ iprop(A ∗ W) := fun A W C D => by
    calc iprop(((A ∗ (C -∗ D -∗ W)) ∗ C) ∗ D)
        ⊢ iprop((A ∗ ((C -∗ D -∗ W) ∗ C)) ∗ D) := Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl
      _ ⊢ iprop((A ∗ (D -∗ W)) ∗ D) := Iris.BI.sep_mono (Iris.BI.sep_mono .rfl (Iris.BI.wand_elim .rfl)) .rfl
      _ ⊢ iprop(A ∗ ((D -∗ W) ∗ D)) := Iris.BI.sep_assoc.mp
      _ ⊢ iprop(A ∗ W) := Iris.BI.sep_mono .rfl (Iris.BI.wand_elim .rfl)
  exact h2 _ _ _ _

/-- Derive any `wpOneStep` when `P` contradicts the authoritative `GhostMtState` (e.g. non-discarded `tpidr`). -/
theorem wpOneStep_of_state_false {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {P : MtIProp} {Post : Option (BitVec 64) → MtIProp}
    (h : ∀ ms : GhostMtState, iprop(ownMtStateAuth ms ∗ P) ⊢ (⌜False⌝ : MtIProp)) :
    P ⊢ wpOneStep onExit tid E pc Post := by
  refine wpOneStepMt_bupd_state fun ms => ?_
  exact (h ms).trans (Iris.BI.pure_elim' False.elim)

/-- Mint persistent `tpidrOwn .discarded tp` (`ownMtFrag (atTid tid (fragTpidr .discard tp))`)
    on demand for any thread `tid` inside `mtWp` by reading `ts.tpidrEl0` from `MtStateInterpStop`. -/
theorem mtWp_open_tpidr_discarded {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {P : MtIProp}
    (h : ∀ tp : BitVec 64,
      iprop(P ∗ ownMtFrag (atTid tid (fragTpidr .discard tp))) ⊢ mtWp onExit tid E pc) :
    P ⊢ mtWp onExit tid E pc := by
  unfold mtWp
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  refine wpStop_open_tpidr_discarded fun tp => ?_
  have hre : ∀ A B C D : MtIProp,
      iprop(((A ∗ B) ∗ C) ∗ D) ⊢ iprop(((A ∗ D) ∗ B) ∗ C) := fun A B C D => by
    calc iprop(((A ∗ B) ∗ C) ∗ D)
        ⊢ iprop((A ∗ B) ∗ (C ∗ D)) := Iris.BI.sep_assoc.mp
      _ ⊢ iprop((A ∗ B) ∗ (D ∗ C)) := Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp
      _ ⊢ iprop(((A ∗ B) ∗ D) ∗ C) := Iris.BI.sep_assoc.mpr
      _ ⊢ iprop(((A ∗ D) ∗ B) ∗ C) := Iris.BI.sep_mono swap3_mt .rfl
  refine (hre _ _ _ _).trans ?_
  refine (Iris.BI.sep_mono (Iris.BI.sep_mono (h tp) .rfl) .rfl).trans ?_
  unfold mtWp
  exact (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)

/-! ## 3. Master Single-Thread-to-Multi-Thread Step Lifter (`wpOneStep_of_world_step`) -/

/-- Whether an instruction is an exclusive-store (`STXR` / `STXP`), handled by the dedicated
    LL/SC step rules with step-indexed failure fuel. -/
def isExclStoreInstr : Instr → Bool
  | .stxr .. => true
  | .stxp .. => true
  | _ => false

/-- Whether an instruction is an exclusive-load (`LDXR` / `LDXP`), handled by the dedicated
    LL/SC step rules that install a per-thread `concExclMonAtFrag` reservation. -/
def isExclLoadInstr : Instr → Bool
  | .ldxr .. => true
  | .ldxp .. => true
  | _ => false

/-- Whether an instruction writes `PSTATE.DIT` (`MSR DIT, #imm` or `MSR DIT, Xt`), which requires
    per-thread `ditOwnAt` ownership in `MtWorld` rather than plain `WorldUR` lifting. -/
def isDitWriteInstr : Instr → Bool
  | .msrDitImm _ => true
  | .sysReg false sysreg _ => sysreg == 0x5a15#15
  | _ => false

/-- Whether a Linux AArch64 syscall number is handled directly by `MtSvcStep` rather than
    unconditionally delegated to `prog.svc`. -/
def isMtSpecialSyscall (nr : BitVec 64) : Bool :=
  nr == SYS_CLONE || nr == SYS_EXIT || nr == SYS_EXIT_GROUP ||
  nr == SYS_GETTID || nr == SYS_SET_TID_ADDRESS || nr == SYS_FUTEX ||
  nr == SYS_TKILL || nr == SYS_TGKILL || nr == SYS_RT_SIGRETURN

/-- True when `SYS_rt_sigaction` arguments would flush pending `SIGABRT` (`act ≠ 0`,
    `signum = SIGABRT`, readable `act`, and `act.handler = SIG_IGN`), which on Linux clears
    `SIGABRT` across all threads in the thread group rather than only the calling thread. -/
@[expose] def isMtRtSigactionSigabrtIgnFlush (s : Arm64.State) : Bool :=
  let signum := (s.readReg64 Reg.x0).truncate 32
  let act := s.readReg64 Reg.x1
  act != 0#64 && signum == LINUX_SIGABRT && s.mem.canRead act 32 && s.mem.read64 act == SIG_IGN

/-- Whether a Linux AArch64 `SVC #0` in state `s` is handled specially by `MtSvcStep`
    (either an unconditionally special threading/signal syscall or `SYS_rt_sigaction` flushing
    pending `SIGABRT` via `SIG_IGN`). Non-`SIGABRT` ignored-signal flushes preserve all states
    under `MtSigStateInv` + `sharedSigPending = 0` and are handled transparently by
    `mtStep_nonSpecial_inv`. -/
def isMtSpecialSvc (s : State) : Bool :=
  isMtSpecialSyscall (s.readReg64 Reg.x8) ||
  (s.readReg64 Reg.x8 == SYS_RT_SIGACTION && isMtRtSigactionSigabrtIgnFlush s)

/-- True iff `(inst, s)` is a non-threading, non-exclusive-load/store, non-`MSR DIT` instruction or
    non-threading syscall whose multi-threaded transition in `MtStep Program.pureMem` delegates
    directly to `Arm64.Step Program.pureMem` via `MtState.applyThreadSingle` with
    `newMon = none ∨ newMon = ts.exclMon`. -/
def IsNonMtSpecialInst (inst : Instr) (s : State) : Prop :=
  (inst ≠ .system false 0#16 ∧ isExclStoreInstr inst = false ∧ isDitWriteInstr inst = false ∧
   isExclLoadInstr inst = false) ∨
  (inst = .system false 0#16 ∧ isMtSpecialSvc s = false)

private theorem dit_ite {p : Prop} [Decidable p] {a b : State} {d : Bool}
    (ha : a.dit = d) (hb : b.dit = d) :
    (if p then a else b).dit = d := by
  split <;> assumption

private theorem dit_ite_bool {b : Bool} {t f : State} {d : Bool}
    (ht : t.dit = d) (hf : f.dit = d) :
    (if b = true then t else f).dit = d := by
  cases b <;> assumption

private theorem dit_option {α : Type} {o : Option α} {n : State} {f : α → State} {d : Bool}
    (hn : n.dit = d) (hf : ∀ x, (f x).dit = d) :
    (match o with | none => n | some x => f x).dit = d := by
  cases o with
  | none => exact hn
  | some x => exact hf x

private theorem dit_except {ε α : Type} {e : Except ε α} {fe : ε → State} {fo : α → State} {d : Bool}
    (he : ∀ x, (fe x).dit = d) (ho : ∀ x, (fo x).dit = d) :
    (match e with | .error x => fe x | .ok x => fo x).dit = d := by
  cases e with
  | error x => exact he x
  | ok x => exact ho x

private theorem dit_applyWb {s : State} {wb : Option (Reg × BitVec 64)} {d : Bool}
    (hs : s.dit = d) :
    (match wb with | some (r, v) => s.writeReg64 r v | none => s).dit = d := by
  cases wb <;> exact hs

private theorem applySimdResult_dit (s : State) (rd : BitVec 5) (r : Except String (BitVec 128)) :
    (applySimdResult s rd r).dit = s.dit := by
  cases r <;> rfl

private theorem applySimdSatResult_dit (s : State) (rd : BitVec 5)
    (r : Except String (BitVec 128)) (satFlags : Option (BitVec 32)) :
    (applySimdSatResult s rd r satFlags).dit = s.dit := by
  cases r <;> cases satFlags <;> rfl

private theorem execLdN_goRegs_dit (zt : BitVec 5) (loadOneReg : Nat → Option (BitVec 2048)) :
    ∀ (rem r : Nat) (cur s' : State),
      Sve.execLdN.goRegs zt loadOneReg rem r cur = some s' →
      s'.dit = cur.dit
  | 0, _, _, _, h => by cases h; rfl
  | k + 1, r, cur, s', h => by
    unfold Sve.execLdN.goRegs at h
    cases hl : loadOneReg r with
    | none => rw [hl] at h; cases h
    | some zVal =>
      rw [hl] at h
      exact execLdN_goRegs_dit zt loadOneReg k (r + 1) (cur.writeZReg (zt + BitVec.ofNat 5 r) zVal) s' h

private theorem execLdN_dit (nreg : Nat) (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : State) :
    (Sve.execLdN nreg es pg zt addr s).dit = s.dit := by
  dsimp only [Sve.execLdN]
  cases h : Sve.execLdN.goRegs zt _ nreg 0 s with
  | none => rfl
  | some s' => exact execLdN_goRegs_dit zt _ nreg 0 s s' h

private theorem execSveMemOrCtrl?_dit (op : SveInstr) (s s' : State)
    (h : Sve.execMemOrCtrl? op s = some s') : s'.dit = s.dit := by
  cases op <;> (
    dsimp only [Sve.execMemOrCtrl?] at h
    repeat' (first
      | (cases h
         try dsimp only [Sve.execLd1Normal, Sve.execLd1, Sve.execSt1, Sve.execLd1rq, Sve.execStN]
         repeat' (first | rfl | exact execLdN_dit _ _ _ _ _ _ | split)
         done)
      | (split at h)))

private theorem execSveArith?_dit (op : SveInstr) (s s' : State)
    (h : Sve.execArith? op s = some s') : s'.dit = s.dit := by
  cases op <;> (
    dsimp only [Sve.execArith?] at h
    repeat' (first
      | (cases h; first | rfl | (split <;> rfl) | done)
      | (split at h)))

private theorem execSveFp?_dit (op : SveInstr) (s s' : State)
    (h : Sve.execFp? op s = some s') : s'.dit = s.dit := by
  cases op <;> (
    dsimp only [Sve.execFp?] at h
    repeat' (first
      | (cases h; first | rfl | (split <;> rfl) | done)
      | (split at h)))

private theorem execSveInst_dit (op : SveInstr) (s : State) :
    (execSveInst op s).dit = s.dit := by
  unfold execSveInst
  split
  · rfl
  · split
    · rfl
    · cases h1 : Sve.execMemOrCtrl? op s with
      | some s' => exact execSveMemOrCtrl?_dit op s s' h1
      | none =>
        cases h2 : Sve.execArith? op s with
        | some s' => exact execSveArith?_dit op s s' h2
        | none =>
          cases h3 : Sve.execFp? op s with
          | some s' => exact execSveFp?_dit op s s' h3
          | none => rfl

private theorem simdLoadRegsUntag_dit (untag : BitVec 64 → BitVec 64) (sz : SimdMemSize)
    (m : Memory) :
    ∀ (n : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State),
      (simdLoadRegsUntag untag sz m n vt ea s).dit = s.dit
  | 0, _, _, _ => rfl
  | n + 1, vt, ea, _ =>
    simdLoadRegsUntag_dit untag sz m n (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes) _

/-- Every non-`MSR DIT` instruction preserves `s.dit` under `execInstPure`. -/
theorem execInstPure_dit_of_not_ditWrite {inst : Instr} (hndit : isDitWriteInstr inst = false)
    (s : State) : (execInstPure inst s).dit = s.dit := by
  cases inst
  case msrDitImm _ => simp [isDitWriteInstr] at hndit
  case sysReg isRead sysreg rt =>
    dsimp only [execInstPure]
    split
    · split <;> rfl
    · split
      · split <;> rfl
      · split
        · split <;> (first | rfl | (split <;> rfl))
        · split
          · split <;> rfl
          · split
            · split <;> rfl
            · split
              · split <;> rfl
              · split
                · cases isRead with
                  | true => split <;> rfl
                  | false =>
                    simp only [isDitWriteInstr] at hndit
                    rename_i hsr
                    rw [hsr] at hndit
                    cases hndit
                · rfl
  case simdLdSt1Multi isLoad q _size nregs rn postIdx rm vt =>
    dsimp only [execInstPure]
    refine dit_ite rfl (dit_ite rfl (dit_ite ?_ ?_))
    · refine dit_ite rfl ?_
      cases postIdx <;> exact simdLoadRegsUntag_dit _ _ s.mem nregs vt _ s
    · refine dit_ite rfl ?_
      cases postIdx <;> rfl
  case simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt =>
    dsimp only [execInstPure]
    refine dit_ite rfl (dit_ite rfl (dit_ite ?_ ?_))
    · refine dit_ite rfl ?_
      cases postIdx <;> (repeat' (first | rfl | split))
    · refine dit_ite rfl ?_
      cases postIdx <;> rfl
  case simdLdStMulti isLoad q size selem rn postIdx rm vt =>
    dsimp only [execInstPure]
    refine dit_ite rfl (dit_ite rfl (dit_ite ?_ ?_))
    · refine dit_ite rfl ?_
      cases postIdx <;> (repeat' (first | rfl | split))
    · refine dit_ite rfl ?_
      cases postIdx <;> rfl
  all_goals
    dsimp only [execInstPure, execLdr, execLdrLit, execStr, execLdp, execStp,
      execAddSubImm, execLogicalImm, execMoveWide, execBitfield,
      execLogicalShift, execAddSubShift, execAddSubExt, execAddSubCarry,
      execCondCompare, execCondSelect, execDataProc1, execDataProc2, execDataProc3]
    repeat (first
      | rfl
      | exact dit_applyWb rfl
      | exact applySimdResult_dit _ _ _
      | exact applySimdSatResult_dit _ _ _ _
      | exact execSveInst_dit _ _
      | (with_reducible apply dit_ite)
      | (with_reducible apply dit_ite_bool)
      | (with_reducible apply dit_option)
      | (with_reducible apply dit_except)
      | (intro _; try rfl)
      | split)

private theorem dispatch_dit_eq {table : List (BitVec 64 × Arm64.Syscall.SyscallRel)}
    (ht : ∀ p ∈ table, ∀ s s', p.2 s s' → s'.dit = s.dit)
    {s s' : State} (hd : Arm64.Syscall.dispatch table s s') : s'.dit = s.dit := by
  unfold Arm64.Syscall.dispatch at hd
  cases hf : table.find? (·.1 == s.readReg64 Reg.x8) with
  | none => rw [hf] at hd; subst hd; rfl
  | some p =>
    rw [hf] at hd
    exact ht p (List.mem_of_find?_eq_some hf) s s' hd

private theorem dit_of_applySyscallResult {s s' : State} {r : AsmCore.SyscallResult}
    (h : s' = Arm64.applySyscallResult s r) : s'.dit = s.dit := by
  subst h; rfl

private theorem elim_rel_exists {α : Type} {P : α → Prop} {R : Prop}
    (h : ∃ x, P x) (k : ∀ x, P x → R) : R := by
  obtain ⟨x, hx⟩ := h; exact k x hx

private theorem elim_rel_and {P Q R : Prop} (h : P ∧ Q) (k : Q → R) : R := k h.2

private theorem elim_rel_or {P Q R : Prop} (h : P ∨ Q) (kp : P → R) (kq : Q → R) : R :=
  h.elim kp kq

private theorem elim_rel_ite {c : Prop} [Decidable c] {a b R : Prop}
    (h : if c then a else b) (ha : a → R) (hb : b → R) : R := by
  split at h
  · exact ha h
  · exact hb h

private theorem execMmapRel_dit (s s' : State) (h : Arm64.execMmapRel s s') : s'.dit = s.dit := by
  unfold Arm64.execMmapRel AsmCore.execMmapRel at h
  dsimp only at h
  repeat' (first
    | exact dit_of_applySyscallResult h
    | (refine elim_rel_ite h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_or h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_exists h fun _ h => ?_)
    | (refine elim_rel_and h fun h => ?_)
    | (split at h))

private theorem execMremapRel_dit (s s' : State) (h : Arm64.execMremapRel s s') : s'.dit = s.dit := by
  unfold Arm64.execMremapRel AsmCore.execMremapRel at h
  dsimp only at h
  repeat' (first
    | exact dit_of_applySyscallResult h
    | (refine elim_rel_ite h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_or h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_exists h fun _ h => ?_)
    | (refine elim_rel_and h fun h => ?_)
    | (split at h))

private theorem execClockGettimeRel_dit (s s' : State) (h : Arm64.execClockGettimeRel s s') :
    s'.dit = s.dit := by
  unfold Arm64.execClockGettimeRel AsmCore.execClockGettimeRel at h
  dsimp only at h
  repeat (first
    | exact dit_of_applySyscallResult h
    | (refine elim_rel_exists h fun _ h => ?_)
    | (split at h))

private theorem execGetrandomRel_dit (s s' : State) (h : Arm64.execGetrandomRel s s') :
    s'.dit = s.dit := by
  unfold Arm64.execGetrandomRel AsmCore.execGetrandomRel at h
  dsimp only at h
  repeat (first
    | exact dit_of_applySyscallResult h
    | (refine elim_rel_or h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_exists h fun _ h => ?_)
    | (refine elim_rel_and h fun h => ?_)
    | (split at h))

private theorem execSchedGetaffinityRel_dit (s s' : State) (h : Arm64.execSchedGetaffinityRel s s') :
    s'.dit = s.dit := by
  unfold Arm64.execSchedGetaffinityRel Arm64.liftRel AsmCore.execSchedGetaffinityRel at h
  dsimp only at h
  repeat (first
    | exact dit_of_applySyscallResult h
    | (refine elim_rel_or h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_exists h fun _ h => ?_)
    | (refine elim_rel_and h fun h => ?_)
    | (split at h))

private theorem execPread64Rel_dit (s s' : State) (h : Arm64.execPread64Rel s s') :
    s'.dit = s.dit := by
  unfold Arm64.execPread64Rel AsmCore.execPread64Rel at h
  dsimp only at h
  repeat' (first
    | exact dit_of_applySyscallResult h
    | (refine elim_rel_ite h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_or h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_exists h fun _ h => ?_)
    | (refine elim_rel_and h fun h => ?_)
    | (split at h))

private theorem execGetdents64Rel_dit (s s' : State) (h : Arm64.execGetdents64Rel s s') :
    s'.dit = s.dit := by
  unfold Arm64.execGetdents64Rel AsmCore.execGetdents64Rel at h
  dsimp only at h
  repeat' (first
    | exact dit_of_applySyscallResult h
    | (refine elim_rel_ite h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_or h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_exists h fun _ h => ?_)
    | (refine elim_rel_and h fun h => ?_)
    | (split at h))

private theorem execReadlinkatRel_dit (s s' : State) (h : Arm64.execReadlinkatRel s s') :
    s'.dit = s.dit := by
  unfold Arm64.execReadlinkatRel AsmCore.execReadlinkatRel at h
  dsimp only at h
  repeat' (first
    | exact dit_of_applySyscallResult h
    | (refine elim_rel_ite h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_or h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_exists h fun _ h => ?_)
    | (refine elim_rel_and h fun h => ?_)
    | (split at h))

private theorem execPpollRel_dit (s s' : State) (h : Arm64.execPpollRel s s') :
    s'.dit = s.dit := by
  unfold Arm64.execPpollRel AsmCore.execPpollRel at h
  dsimp only at h
  repeat' (first
    | exact dit_of_applySyscallResult h
    | (refine elim_rel_ite h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_or h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_exists h fun _ h => ?_)
    | (refine elim_rel_and h fun h => ?_)
    | (split at h))

private theorem execEpollPwaitRel_dit (s s' : State) (h : Arm64.execEpollPwaitRel s s') :
    s'.dit = s.dit := by
  unfold Arm64.execEpollPwaitRel AsmCore.execEpollPwaitRel AsmCore.ValidEpollDelivery at h
  dsimp only at h
  repeat' (first
    | exact dit_of_applySyscallResult h
    | (refine elim_rel_ite h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_or h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_exists h fun _ h => ?_)
    | (refine elim_rel_and h fun h => ?_)
    | (split at h))

private theorem execConnectRel_dit (s s' : State) (h : Arm64.execConnectRel s s') :
    s'.dit = s.dit := by
  unfold Arm64.execConnectRel AsmCore.execConnectRel at h
  dsimp only at h
  repeat' (first
    | exact dit_of_applySyscallResult h
    | (refine elim_rel_ite h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_or h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_exists h fun _ h => ?_)
    | (refine elim_rel_and h fun h => ?_)
    | (split at h))

private theorem execSendtoRel_dit (s s' : State) (h : Arm64.execSendtoRel s s') :
    s'.dit = s.dit := by
  unfold Arm64.execSendtoRel AsmCore.execSendtoRel at h
  dsimp only at h
  repeat' (first
    | exact dit_of_applySyscallResult h
    | (refine elim_rel_ite h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_or h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_exists h fun _ h => ?_)
    | (refine elim_rel_and h fun h => ?_)
    | (split at h))

private theorem execRecvfromRel_dit (s s' : State) (h : Arm64.execRecvfromRel s s') :
    s'.dit = s.dit := by
  unfold Arm64.execRecvfromRel AsmCore.execRecvfromRel at h
  dsimp only at h
  repeat' (first
    | exact dit_of_applySyscallResult h
    | (refine elim_rel_ite h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_or h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_exists h fun _ h => ?_)
    | (refine elim_rel_and h fun h => ?_)
    | (split at h))

private theorem execGetsockoptRel_dit (s s' : State) (h : Arm64.execGetsockoptRel s s') :
    s'.dit = s.dit := by
  unfold Arm64.execGetsockoptRel AsmCore.execGetsockoptRel at h
  dsimp only at h
  repeat' (first
    | exact dit_of_applySyscallResult h
    | (refine elim_rel_ite h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_or h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_exists h fun _ h => ?_)
    | (refine elim_rel_and h fun h => ?_)
    | (split at h))

private theorem execShutdownRel_dit (s s' : State) (h : Arm64.execShutdownRel s s') :
    s'.dit = s.dit := by
  unfold Arm64.execShutdownRel AsmCore.execShutdownRel at h
  dsimp only at h
  repeat' (first
    | exact dit_of_applySyscallResult h
    | (refine elim_rel_ite h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_or h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_exists h fun _ h => ?_)
    | (refine elim_rel_and h fun h => ?_)
    | (split at h))

private theorem execReadRel_dit (s s' : State) (h : Arm64.execReadRel s s') : s'.dit = s.dit := by
  unfold Arm64.execReadRel AsmCore.execReadRel at h
  dsimp only at h
  repeat' (first
    | exact dit_of_applySyscallResult h
    | (refine elim_rel_ite h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_or h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_exists h fun _ h => ?_)
    | (refine elim_rel_and h fun h => ?_)
    | (split at h))

private theorem execMadviseRel_dit (s s' : State) (h : Arm64.liftRel AsmCore.execMadviseRel s s') :
    s'.dit = s.dit := by
  unfold Arm64.liftRel AsmCore.execMadviseRel at h
  dsimp only at h
  repeat' (first
    | exact dit_of_applySyscallResult h
    | (refine elim_rel_ite h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_or h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_exists h fun _ h => ?_)
    | (refine elim_rel_and h fun h => ?_)
    | (split at h))

private theorem execPrctlRel_dit (s s' : State) (h : Arm64.liftRel AsmCore.execPrctlRel s s') :
    s'.dit = s.dit := by
  unfold Arm64.liftRel AsmCore.execPrctlRel at h
  dsimp only at h
  repeat' (first
    | exact dit_of_applySyscallResult h
    | (refine elim_rel_ite h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_or h (fun h => ?_) (fun h => ?_))
    | (refine elim_rel_exists h fun _ h => ?_)
    | (refine elim_rel_and h fun h => ?_)
    | (split at h))

private theorem execMprotect_dit (s s' : State) (h : SvcRel.ofFn Arm64.execMprotect s s') :
    s'.dit = s.dit := by
  subst h
  unfold Arm64.execMprotect
  dsimp only
  split <;> rfl

private theorem svcDit_nil : ∀ p ∈ ([] : List (BitVec 64 × Arm64.Syscall.SyscallRel)),
    ∀ s s', p.2 s s' → s'.dit = s.dit := fun _ h => nomatch h

private theorem svcDit_cons {nr : BitVec 64} {rel : Arm64.Syscall.SyscallRel}
    {rest : List (BitVec 64 × Arm64.Syscall.SyscallRel)}
    (h1 : ∀ s s', rel s s' → s'.dit = s.dit)
    (h2 : ∀ p ∈ rest, ∀ s s', p.2 s s' → s'.dit = s.dit) :
    ∀ p ∈ (nr, rel) :: rest, ∀ s s', p.2 s s' → s'.dit = s.dit := by
  intro p hp s s' hr
  cases hp with
  | head => exact h1 s s' hr
  | tail _ hmem => exact h2 p hmem s s' hr

private theorem svcDit_append {xs ys : List (BitVec 64 × Arm64.Syscall.SyscallRel)}
    (hx : ∀ p ∈ xs, ∀ s s', p.2 s s' → s'.dit = s.dit)
    (hy : ∀ p ∈ ys, ∀ s s', p.2 s s' → s'.dit = s.dit) :
    ∀ p ∈ xs ++ ys, ∀ s s', p.2 s s' → s'.dit = s.dit := by
  intro p hp
  cases List.mem_append.mp hp with
  | inl h => exact hx p h
  | inr h => exact hy p h

private theorem svcDit_ofApply {f : State → AsmCore.SyscallResult} :
    ∀ s s', SvcRel.ofFn (fun st => Arm64.applySyscallResult st (f st)) s s' → s'.dit = s.dit :=
  fun _ _ h => by subst h; rfl

private theorem svcDit_overrideEntry {nr : BitVec 64} {h : Arm64.Syscall.SyscallRel}
    {t : List (BitVec 64 × Arm64.Syscall.SyscallRel)}
    (hh : ∀ s s', h s s' → s'.dit = s.dit)
    (ht : ∀ p ∈ t, ∀ s s', p.2 s s' → s'.dit = s.dit) :
    ∀ p ∈ AsmCore.Syscall.overrideEntry nr h t, ∀ s s', p.2 s s' → s'.dit = s.dit := by
  induction t with
  | nil => exact fun _ hp => nomatch hp
  | cons hd tl ih =>
    intro p hp
    cases hp with
    | head =>
      dsimp only []
      split
      · exact hh
      · exact ht hd (List.Mem.head tl)
    | tail _ hmem =>
      exact ih (fun q hq => ht q (List.Mem.tail hd hq)) p hmem

/-- Every relational `Syscall.standard` transition preserves `s.dit`. -/
theorem evalSvcRel_standard_dit {s s' : State} (hsvc : evalSvcRel Arm64.Syscall.standard s s') :
    s'.dit = s.dit := by
  rcases hsvc with ⟨sRaw, sve', hsRaw, _, _, rfl⟩
  change sRaw.dit = s.dit
  refine dispatch_dit_eq (table := Arm64.Syscall.standardTable) ?_ hsRaw
  refine svcDit_append (svcDit_append (svcDit_append (svcDit_append (svcDit_append
    (svcDit_append (svcDit_append (svcDit_append (svcDit_append ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · -- stdioTable
    exact svcDit_cons execReadRel_dit <| svcDit_cons svcDit_ofApply <|
      svcDit_cons svcDit_ofApply <| svcDit_cons svcDit_ofApply <|
      svcDit_cons svcDit_ofApply <| svcDit_cons svcDit_ofApply svcDit_nil
  · -- fileIoOnlyTable
    repeat (first
      | refine svcDit_cons svcDit_ofApply ?_
      | refine svcDit_cons execPread64Rel_dit ?_
      | refine svcDit_cons execGetdents64Rel_dit ?_
      | refine svcDit_cons execReadlinkatRel_dit ?_
      | exact svcDit_nil)
  · -- pollTable
    exact svcDit_cons execPpollRel_dit svcDit_nil
  · -- eventpollTable
    exact svcDit_cons svcDit_ofApply <| svcDit_cons svcDit_ofApply <|
      svcDit_cons svcDit_ofApply <| svcDit_cons execEpollPwaitRel_dit svcDit_nil
  · -- allocTable
    exact svcDit_overrideEntry execMprotect_dit <|
      svcDit_cons svcDit_ofApply <| svcDit_cons svcDit_ofApply <|
      svcDit_cons execMremapRel_dit <| svcDit_cons execMmapRel_dit <|
      svcDit_cons svcDit_ofApply <| svcDit_cons execMadviseRel_dit svcDit_nil
  · -- signalsTable
    exact svcDit_cons svcDit_ofApply <| svcDit_cons svcDit_ofApply <|
      svcDit_cons svcDit_ofApply <| svcDit_cons svcDit_ofApply <|
      svcDit_cons svcDit_ofApply svcDit_nil
  · -- timeTable
    exact svcDit_cons execClockGettimeRel_dit svcDit_nil
  · -- randomTable
    exact svcDit_cons execGetrandomRel_dit svcDit_nil
  · -- miscTable
    exact svcDit_cons svcDit_ofApply <| svcDit_cons svcDit_ofApply <|
      svcDit_cons execSchedGetaffinityRel_dit <| svcDit_cons svcDit_ofApply <|
      svcDit_cons execPrctlRel_dit <| svcDit_cons svcDit_ofApply <|
      svcDit_cons svcDit_ofApply svcDit_nil
  · -- netTable
    exact svcDit_cons svcDit_ofApply <| svcDit_cons execConnectRel_dit <|
      svcDit_cons execSendtoRel_dit <| svcDit_cons execRecvfromRel_dit <|
      svcDit_cons svcDit_ofApply <| svcDit_cons execGetsockoptRel_dit <|
      svcDit_cons execShutdownRel_dit svcDit_nil

/-- Every non-`MSR DIT` instruction preserves `s.dit` under `execInst`. -/
theorem execInst_dit_of_not_ditWrite {inst : Instr} (hndit : isDitWriteInstr inst = false)
    {s s' : State} (hexec : (execInst inst s).Rel s') : s'.dit = s.dit := by
  have hcore : ∀ (st st' : State), (execInstCore inst st).Rel st' → st'.dit = st.dit := by
    intro st st' hc
    unfold execInstCore at hc
    split at hc
    · dsimp only at hc
      split at hc
      · cases hc; rfl
      · split at hc
        · cases hc; rfl
        · rcases hc with ⟨_, rfl⟩; rfl
    · cases hc
      exact execInstPure_dit_of_not_ditWrite hndit st
  unfold execInst at hexec
  cases hmp : s.sve.pendingMovprfx with
  | none =>
    simp only [hmp] at hexec
    exact hcore s s' hexec
  | some mp =>
    simp only [hmp] at hexec
    split at hexec
    · exact hcore { s with sve := { s.sve with pendingMovprfx := none } } s' hexec
    · cases hexec; rfl

/-- Every `Step Program.pureMem` transition on an `IsNonMtSpecialInst` instruction preserves `s.dit`. -/
theorem step_pureMem_dit_of_isNonMtSpecialInst {s s' : State} {inst : Instr}
    (hfetch : Program.pureMem.fetchMem s.mem s.pc = some inst)
    (hns : IsNonMtSpecialInst inst s)
    (hstep : Step Program.pureMem s s') :
    s'.dit = s.dit := by
  cases hstep with
  | exec _ hf _ hexec =>
    have hfm := AtomSep.fetchMem_of_fetchState hf
    rw [hfetch] at hfm; cases hfm
    rcases hns with ⟨_, _, hndit, _⟩ | ⟨rfl, _⟩
    · exact execInst_dit_of_not_ditWrite hndit hexec
    · exact execInst_dit_of_not_ditWrite rfl hexec
  | exec_svc _ _ _ hsvc =>
    exact evalSvcRel_standard_dit hsvc
  | exec_svc_movprfx _ _ _ => rfl
  | halt_unmapped _ _ => rfl

private theorem mem_ite {p : Prop} [Decidable p] {a b : State} {m : Memory}
    (ha : a.mem = m) (hb : b.mem = m) :
    (if p then a else b).mem = m := by
  split <;> assumption

private theorem mem_ite_bool {b : Bool} {t f : State} {m : Memory}
    (ht : t.mem = m) (hf : f.mem = m) :
    (if b = true then t else f).mem = m := by
  cases b <;> assumption

private theorem mem_option {α : Type} {o : Option α} {n : State} {f : α → State} {m : Memory}
    (hn : n.mem = m) (hf : ∀ x, (f x).mem = m) :
    (match o with | none => n | some x => f x).mem = m := by
  cases o with
  | none => exact hn
  | some x => exact hf x

private theorem mem_except {ε α : Type} {e : Except ε α} {fe : ε → State} {fo : α → State} {m : Memory}
    (he : ∀ x, (fe x).mem = m) (ho : ∀ x, (fo x).mem = m) :
    (match e with | .error x => fe x | .ok x => fo x).mem = m := by
  cases e with
  | error x => exact he x
  | ok x => exact ho x

private theorem mem_applyWb {s : State} {wb : Option (Reg × BitVec 64)} {m : Memory}
    (hs : s.mem = m) :
    (match wb with | some (r, v) => s.writeReg64 r v | none => s).mem = m := by
  cases wb <;> exact hs

private theorem applySimdResult_mem (s : State) (rd : BitVec 5) (r : Except String (BitVec 128)) :
    (applySimdResult s rd r).mem = s.mem := by
  cases r <;> rfl

private theorem applySimdSatResult_mem (s : State) (rd : BitVec 5)
    (r : Except String (BitVec 128)) (satFlags : Option (BitVec 32)) :
    (applySimdSatResult s rd r satFlags).mem = s.mem := by
  cases r <;> cases satFlags <;> rfl

private theorem simdLoadRegsUntag_mem (untag : BitVec 64 → BitVec 64) (sz : SimdMemSize)
    (m : Memory) :
    ∀ (n : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State),
      (simdLoadRegsUntag untag sz m n vt ea s).mem = s.mem
  | 0, _, _, _ => rfl
  | n + 1, vt, ea, _ =>
    simdLoadRegsUntag_mem untag sz m n (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes) _

/-- Every instruction with `instrMayWriteMem inst = false` preserves `s.mem` under `execInstPure`. -/
theorem execInstPure_mem_eq_of_not_mayWrite {inst : Instr} (hnowr : instrMayWriteMem inst = false)
    (s : State) : (execInstPure inst s).mem = s.mem := by
  cases inst
  case str _ _ _ _ _ | stp _ _ _ _ _ _ | stnp _ _ _ _ _ | dcZva _
    | stxr _ _ _ _ _ | stxp _ _ _ _ _ _ | cas _ _ _ _ _ _ | casp _ _ _ _ _ _ | atomicRmw _ _ _ _ _ _ _
    | strSimd _ _ _ _ | stpSimd _ _ _ _ _ | stnpSimd _ _ _ _ | st1SinglePost _ _ _ _ _ | sve _ =>
    simp [instrMayWriteMem] at hnowr
  case ldarStlr _ isLoad _ _ =>
    cases isLoad with
    | false => simp [instrMayWriteMem] at hnowr
    | true =>
      dsimp only [execInstPure]
      simp only [↓reduceIte]
      repeat (first | rfl | (with_reducible apply mem_ite_bool) | split)
  case ldapurStlur _ opc _ _ _ =>
    have hopc : (opc == 0#2) = false := by simpa [instrMayWriteMem] using hnowr
    dsimp only [execInstPure]
    simp only [hopc, Bool.false_eq_true, ↓reduceIte]
    repeat (first | rfl | (with_reducible apply mem_ite_bool) | split)
  case simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt =>
    cases isLoad with
    | false => simp [instrMayWriteMem] at hnowr
    | true =>
      dsimp only [execInstPure]
      simp only [↓reduceIte]
      repeat' (first | rfl | (with_reducible apply mem_ite) | (with_reducible apply mem_ite_bool) | (with_reducible apply mem_option) | (intro _; try rfl) | split)
  case simdLdStSingle isLoad _ postIdx _ _ _ _ _ _ _ =>
    cases isLoad with
    | false => simp [instrMayWriteMem] at hnowr
    | true =>
      dsimp only [execInstPure]
      simp only [↓reduceIte]
      refine mem_ite rfl (mem_ite rfl (mem_ite rfl ?_))
      cases postIdx <;> (repeat' (first | rfl | split))
  case simdLdSt1Multi isLoad _ _ nregs _ postIdx _ vt =>
    cases isLoad with
    | false => simp [instrMayWriteMem] at hnowr
    | true =>
      dsimp only [execInstPure]
      simp only [↓reduceIte]
      refine mem_ite rfl (mem_ite rfl (mem_ite rfl ?_))
      cases postIdx <;> exact simdLoadRegsUntag_mem _ _ s.mem nregs vt _ s
  case simdLdStMulti isLoad _ _ _ _ postIdx _ _ =>
    cases isLoad with
    | false => simp [instrMayWriteMem] at hnowr
    | true =>
      dsimp only [execInstPure]
      simp only [↓reduceIte]
      refine mem_ite rfl (mem_ite rfl (mem_ite rfl ?_))
      cases postIdx <;> (repeat' (first | rfl | split))
  all_goals
    dsimp only [execInstPure, execLdr, execLdrLit, execLdp,
      execAddSubImm, execLogicalImm, execMoveWide, execBitfield,
      execLogicalShift, execAddSubShift, execAddSubExt, execAddSubCarry,
      execCondCompare, execCondSelect, execDataProc1, execDataProc2, execDataProc3]
    repeat (first
      | rfl
      | exact mem_applyWb rfl
      | exact applySimdResult_mem _ _ _
      | exact applySimdSatResult_mem _ _ _ _
      | (with_reducible apply mem_ite)
      | (with_reducible apply mem_ite_bool)
      | (with_reducible apply mem_option)
      | (with_reducible apply mem_except)
      | (intro _; try rfl)
      | split)

/-- Every instruction with `instrMayWriteMem inst = false` preserves `s.mem` under `execInst`. -/
theorem execInst_mem_eq_of_not_mayWrite {inst : Instr} (hnowr : instrMayWriteMem inst = false)
    {s s' : State} (hexec : (execInst inst s).Rel s') : s'.mem = s.mem := by
  have hcore : ∀ (st st' : State), (execInstCore inst st).Rel st' → st'.mem = st.mem := by
    intro st st' hc
    unfold execInstCore at hc
    split at hc
    · dsimp only at hc
      split at hc
      · cases hc; rfl
      · split at hc
        · cases hc; rfl
        · rcases hc with ⟨_, rfl⟩; rfl
    · cases hc
      exact execInstPure_mem_eq_of_not_mayWrite hnowr st
  unfold execInst at hexec
  cases hmp : s.sve.pendingMovprfx with
  | none =>
    simp only [hmp] at hexec
    exact hcore s s' hexec
  | some mp =>
    simp only [hmp] at hexec
    split at hexec
    · exact hcore { s with sve := { s.sve with pendingMovprfx := none } } s' hexec
    · cases hexec; rfl

/-- Every non-`LDXR`/`LDXP` instruction either clears `exclMon` to `none` or preserves `s.exclMon`
    under `execInst`. -/
theorem execInst_exclMon_none_or_eq {inst : Instr} (hnld : isExclLoadInstr inst = false)
    {s s' : State} (hexec : (execInst inst s).Rel s') :
    s'.exclMon = none ∨ s'.exclMon = s.exclMon := by
  have hnldU : isExclLoadInstrU inst = false := by
    cases inst <;> exact hnld
  have hcore : ∀ (st st' : State), (execInstCore inst st).Rel st' →
      st'.exclMon = none ∨ st'.exclMon = st.exclMon := by
    intro st st' hc
    unfold execInstCore at hc
    split at hc
    · dsimp only at hc
      split at hc
      · cases hc; exact Or.inr rfl
      · split at hc
        · cases hc; exact Or.inr rfl
        · rcases hc with ⟨_, rfl⟩; exact Or.inr rfl
    · cases hc
      exact execInstPure_exclMon_none_or_eq inst st hnldU
  unfold execInst at hexec
  cases hmp : s.sve.pendingMovprfx with
  | none =>
    simp only [hmp] at hexec
    exact hcore s s' hexec
  | some mp =>
    simp only [hmp] at hexec
    split at hexec
    · exact hcore { s with sve := { s.sve with pendingMovprfx := none } } s' hexec
    · cases hexec; exact Or.inr rfl

theorem applyThreadExec_nonExclStore {ms : MtState} {tid : Tid} {ts : ThreadState} {inst : Instr}
    {s' : State} (hnst : isExclStoreInstr inst = false)
    (hexec : (execInst inst (ms.toThreadSingle ts)).Rel s') :
    ∃ (newMon : Option ExclMonitor) (invOthers : Bool),
      applyThreadExec ms tid ts inst s' =
        ms.applyThreadSingle tid ts s' newMon invOthers ∧
      newMon = s'.exclMon ∧
      (invOthers = false → s'.mem = ms.shared.mem) := by
  unfold applyThreadExec
  cases inst with
  | stxr _ _ _ _ _ => simp [isExclStoreInstr] at hnst
  | stxp _ _ _ _ _ _ => simp [isExclStoreInstr] at hnst
  | _ =>
    exact ⟨s'.exclMon, instrMayWriteMem _, rfl, rfl,
      fun hnowr => execInst_mem_eq_of_not_mayWrite hnowr hexec⟩

theorem execThreadPure_nonExclStore {ms : MtState} {tid : Tid} {ts : ThreadState} {inst : Instr}
    (hnst : isExclStoreInstr inst = false) :
    ∃ (newMon : Option ExclMonitor) (invOthers : Bool),
      execThreadPure ms tid ts inst =
        ms.applyThreadSingle tid ts (execInstPure inst (ms.toThreadSingle ts)) newMon invOthers ∧
      (invOthers = false → (execInstPure inst (ms.toThreadSingle ts)).mem = ms.shared.mem) := by
  unfold execThreadPure applyThreadExec
  cases inst with
  | stxr _ _ _ _ _ => simp [isExclStoreInstr] at hnst
  | stxp _ _ _ _ _ _ => simp [isExclStoreInstr] at hnst
  | _ =>
    exact ⟨_, instrMayWriteMem _, rfl, fun hnowr => execInstPure_mem_eq_of_not_mayWrite hnowr _⟩

private theorem memChangedOnRange_self (m : Memory) (addr : BitVec 64) :
    ∀ n, ThreadState.memChangedOnRange m m addr n = false
  | 0 => rfl
  | n + 1 => by
    unfold ThreadState.memChangedOnRange
    simp [memChangedOnRange_self m (addr + 1#64) n]

private theorem invalidateOtherMonitors_self (threads : Tid → Option ThreadState) (tid : Tid) (m : Memory) :
    MtState.invalidateOtherMonitors threads tid m m = threads := by
  funext t
  unfold MtState.invalidateOtherMonitors
  by_cases h : (t == tid) = true
  · simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    cases threads t with
    | none => rfl
    | some ts =>
      simp only [Option.map_some, Option.some.injEq]
      unfold ThreadState.invalidateExclMonIfChanged
      cases hmon : ts.exclMon with
      | none => cases ts; simp at hmon; subst hmon; rfl
      | some mon => cases ts; simp [memChangedOnRange_self] at hmon ⊢; subst hmon; rfl

private theorem clearIgnoredPending_eq_of_masked (sa : BitVec 32 → SigAction)
    (newMask pending : BitVec 64) (hmask : (pending &&& ~~~newMask) = 0#64) :
    clearIgnoredPending sa newMask pending = pending := by
  unfold clearIgnoredPending
  suffices ∀ (xs : List Nat) (acc : BitVec 64), (acc &&& ~~~newMask) = 0#64 →
      xs.foldl (fun a i =>
        let sig := BitVec.ofNat 32 (i + 1)
        let bit := sigMaskBit sig
        if (newMask &&& bit) == 0#64 && isSigIgnoredByAction sig (sa sig) then a &&& ~~~bit else a) acc = acc by
    exact this (List.range 31) pending hmask
  intro xs
  induction xs with
  | nil => intro acc _; rfl
  | cons x xs ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    split
    · rename_i hcond
      have hzero : (newMask &&& sigMaskBit (BitVec.ofNat 32 (x + 1))) = 0#64 :=
        beq_iff_eq.mp (Bool.and_eq_true_iff.mp hcond).1
      have heq : acc &&& ~~~sigMaskBit (BitVec.ofNat 32 (x + 1)) = acc := by
        apply BitVec.eq_of_getElem_eq; intro j hj
        have h1 := congrArg (fun v : BitVec 64 => v[j]'hj) hacc
        have h2 := congrArg (fun v : BitVec 64 => v[j]'hj) hzero
        simp [BitVec.getElem_and, BitVec.getElem_not] at h1 h2 ⊢
        cases hbj : ((sigMaskBit (BitVec.ofNat 32 (x + 1)))[j]'hj) <;> simp_all
      rw [heq]
      exact ih acc hacc
    · exact ih acc hacc

private theorem asmc_execRtSigprocmask_mem_frozen (abi : SyscallAbi) (args : SyscallArgs)
    (mem : Memory) (os : LinuxOsState) (a : BitVec 64) (hf : (mem.perm a).frozen = true) :
    (AsmCore.execRtSigprocmask abi args mem os).mem.cells a = mem.cells a := by
  unfold AsmCore.execRtSigprocmask
  dsimp only
  by_cases h1 : (args.a3 != 8#64) = true
  · simp only [h1, ↓reduceIte, SyscallResult.retVal]
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : (args.a1 != 0#64 && !decide (args.a1.toNat + 8 ≤ abi.userVaLimit.toNat)) = true
  · simp only [h2, ↓reduceIte, SyscallResult.retVal]
  simp only [h2, Bool.false_eq_true, ↓reduceIte]
  by_cases h3 : (args.a1 != 0#64 && !mem.allPerm (·.r) args.a1 8) = true
  · simp only [h3, ↓reduceIte, SyscallResult.retVal]
  simp only [h3, Bool.false_eq_true, ↓reduceIte]
  by_cases h4 : (args.a1 != 0#64 && !mem.canRead args.a1 8) = true
  · simp only [h4, ↓reduceIte, SyscallResult.trap]
  simp only [h4, Bool.false_eq_true, ↓reduceIte]
  by_cases h5 : (args.a1 != 0#64 && args.a0.truncate 32 != 0#32 &&
      args.a0.truncate 32 != 1#32 && args.a0.truncate 32 != 2#32) = true
  · simp only [h5, ↓reduceIte, SyscallResult.retVal]
  simp only [h5, Bool.false_eq_true, ↓reduceIte]
  have hmem2 : (if args.a2 == 0#64 then (mem, 0#64)
      else if !decide (args.a2.toNat + 8 ≤ abi.userVaLimit.toNat) || !mem.canWrite args.a2 8 then
        (mem, EFAULT_RET)
      else (mem.writeBytes args.a2 (leBytes64 os.sigMask), 0#64)).1.cells a = mem.cells a := by
    by_cases ha : (args.a2 == 0#64) = true
    · simp only [ha, ↓reduceIte]
    simp only [ha, Bool.false_eq_true, ↓reduceIte]
    by_cases hb : (!decide (args.a2.toNat + 8 ≤ abi.userVaLimit.toNat) || !mem.canWrite args.a2 8) = true
    · simp only [hb, ↓reduceIte]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have hcw : mem.canWrite args.a2 8 = true := by
      cases h : mem.canWrite args.a2 8
      · exfalso; apply hb; simp [h]
      · rfl
    exact AtomSep.writeBytes_preserves_frozen (by simpa [leBytes64] using hcw) a hf
  let os1 :=
    if args.a1 == 0#64 then os
    else os.setSigMask
      ((if args.a0.truncate 32 == 0#32 then os.sigMask ||| mem.read64 args.a1
        else if args.a0.truncate 32 == 1#32 then os.sigMask &&& ~~~mem.read64 args.a1
        else mem.read64 args.a1) &&& ~~~SIG_UNBLOCKABLE_MASK)
  let deliverable := os1.sigPending &&& ~~~os1.sigMask
  by_cases hpf : (args.a2 != 0#64 && decide (args.a2.toNat + 8 ≤ abi.userVaLimit.toNat) &&
      mem.canWrite args.a2 1 && !mem.canWrite args.a2 8) = true
  · simp only [hpf, ↓reduceIte, SyscallResult.trap]
  simp only [hpf, Bool.false_eq_true, ↓reduceIte]
  by_cases hd0 : (deliverable == 0#64) = true
  · dsimp only [deliverable, os1] at hd0; simp only [hd0, ↓reduceIte, SyscallResult.retVal]; exact hmem2
  dsimp only [deliverable, os1] at hd0; simp only [hd0, Bool.false_eq_true, ↓reduceIte]
  by_cases hda : (deliverable == SIGABRT_MASK) = true
  · dsimp only [deliverable, os1] at hda; simp only [hda, ↓reduceIte]
    let disp := ((os1.setSigPending (os1.sigPending &&& ~~~SIGABRT_MASK)).getSigAction LINUX_SIGABRT).handler
    by_cases hdfl : (disp == SIG_DFL) = true
    · dsimp only [disp, os1] at hdfl; simp only [hdfl, ↓reduceIte]; exact hmem2
    dsimp only [disp, os1] at hdfl; simp only [hdfl, Bool.false_eq_true, ↓reduceIte]
    by_cases hign : (disp == SIG_IGN) = true
    · dsimp only [disp, os1] at hign; simp only [hign, ↓reduceIte, SyscallResult.retVal]; exact hmem2
    dsimp only [disp, os1] at hign; simp only [hign, Bool.false_eq_true, ↓reduceIte]; exact hmem2
  · dsimp only [deliverable, os1] at hda; simp only [hda, Bool.false_eq_true, ↓reduceIte]; exact hmem2

private theorem execRtSigprocmask_mem_preserves_frozen (s : State) (a : BitVec 64)
    (hf : (s.mem.perm a).frozen = true) :
    (Arm64.execRtSigprocmask s).mem.cells a = s.mem.cells a :=
  asmc_execRtSigprocmask_mem_frozen Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os a hf

private theorem evalSvcRel_rt_sigprocmask_iff (s s' : State)
    (hx8 : s.readReg64 Reg.x8 = SYS_RT_SIGPROCMASK) :
    evalSvcRel Program.pureMem.svc s s' ↔
      ∃ sve' : SveState, sve'.vlLen = s.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
        s' = { Arm64.execRtSigprocmask s with exclMon := none, sve := sve' } := by
  have hfind : Syscall.standardTable.find? (·.1 == SYS_RT_SIGPROCMASK) =
      some (SYS_RT_SIGPROCMASK, SvcRel.ofFn Arm64.execRtSigprocmask) := rfl
  have hwrap : wrapSvcState s (Arm64.execRtSigprocmask s) = { Arm64.execRtSigprocmask s with exclMon := none } := by
    refine wrapSvcState_eq_of_preserves_frozen
      (execRtSigprocmask_mem_preserves_frozen s)
      (by unfold Arm64.execRtSigprocmask Arm64.applySyscallResult; rfl)
      (fun _ _ h => by unfold Arm64.execRtSigprocmask Arm64.applySyscallResult; exact h)
      (by unfold Arm64.execRtSigprocmask Arm64.applySyscallResult; rfl)
  constructor
  · rintro ⟨sRaw, sve', hsraw, hlen, hmp, rfl⟩
    have hdet : sRaw = Arm64.execRtSigprocmask s :=
      syscall_standard_of_det_fn hx8 hfind hsraw
    subst hdet
    exact ⟨sve', hlen, hmp, by rw [hwrap]⟩
  · rintro ⟨sve', hlen, hmp, rfl⟩
    have hstd : Syscall.standard s (Arm64.execRtSigprocmask s) := by
      unfold Syscall.standard Arm64.Syscall.dispatch
      rw [hx8, hfind]; rfl
    exact ⟨Arm64.execRtSigprocmask s, sve', hstd, hlen, hmp, by rw [hwrap]⟩

private theorem execRtSigprocmask_dit (s : State) : (Arm64.execRtSigprocmask s).dit = s.dit := by
  unfold Arm64.execRtSigprocmask Arm64.applySyscallResult; rfl

private theorem mtRtSigprocmaskStep_progress {ms : MtState} {tid : Tid} {ts : ThreadState}
    (hnomp : ts.sve.pendingMovprfx = none)
    (hx8 : (ms.toThreadSingle ts).readReg64 Reg.x8 = SYS_RT_SIGPROCMASK) :
    ∃ ms', MtRtSigprocmaskStep Program.pureMem ms tid ts ms' := by
  unfold MtRtSigprocmaskStep
  by_cases h0 : (ms.shared.sharedSigPending == 0#64 &&
      (ts.sigPending &&& ~~~SIGABRT_MASK) == 0#64 &&
      ((ts.sigPending &&& SIGABRT_MASK) == 0#64 ||
       (ms.shared.sigActions LINUX_SIGABRT).handler == SIG_DFL ||
       (ms.shared.sigActions LINUX_SIGABRT).handler == SIG_IGN)) = true
  · dsimp only; simp only [h0, ↓reduceIte]
    exact ⟨_, _, (evalSvcRel_rt_sigprocmask_iff _ _ hx8).mpr ⟨ts.sve, rfl, hnomp, rfl⟩, rfl⟩
  dsimp only; simp only [h0, Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : (ts.regs.read 3#5 != 8#64) = true
  · simp only [h1, ↓reduceIte]; exact ⟨_, ts.sve, rfl, hnomp, rfl⟩
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : (ts.regs.read 1#5 != 0#64 && !decide ((ts.regs.read 1#5).toNat + 8 ≤ USER_VA_LIMIT)) = true
  · simp only [h2, ↓reduceIte]; exact ⟨_, ts.sve, rfl, hnomp, rfl⟩
  simp only [h2, Bool.false_eq_true, ↓reduceIte]
  by_cases h3 : (ts.regs.read 1#5 != 0#64 && !ms.shared.mem.allPerm (·.r) (ts.regs.read 1#5) 8) = true
  · simp only [h3, ↓reduceIte]; exact ⟨_, ts.sve, rfl, hnomp, rfl⟩
  simp only [h3, Bool.false_eq_true, ↓reduceIte]
  by_cases h4 : (ts.regs.read 1#5 != 0#64 && !ms.shared.mem.canRead (ts.regs.read 1#5) 8) = true
  · simp only [h4, ↓reduceIte]; exact ⟨_, rfl⟩
  simp only [h4, Bool.false_eq_true, ↓reduceIte]
  by_cases h5 : (ts.regs.read 1#5 != 0#64 && (ts.regs.read 0#5).truncate 32 != 0#32 &&
      (ts.regs.read 0#5).truncate 32 != 1#32 && (ts.regs.read 0#5).truncate 32 != 2#32) = true
  · simp only [h5, ↓reduceIte]; exact ⟨_, ts.sve, rfl, hnomp, rfl⟩
  simp only [h5, Bool.false_eq_true, ↓reduceIte]
  by_cases hpf : (ts.regs.read 2#5 != 0#64 && decide ((ts.regs.read 2#5).toNat + 8 ≤ USER_VA_LIMIT) &&
      ms.shared.mem.canWrite (ts.regs.read 2#5) 1 && !ms.shared.mem.canWrite (ts.regs.read 2#5) 8) = true
  · simp only [hpf, ↓reduceIte]; exact ⟨_, rfl⟩
  simp only [hpf, Bool.false_eq_true, ↓reduceIte]
  let newMask :=
    if ts.regs.read 1#5 == 0#64 then ts.sigMask
    else
      ((if (ts.regs.read 0#5).truncate 32 == 0#32 then ts.sigMask ||| ms.shared.mem.read64 (ts.regs.read 1#5)
        else if (ts.regs.read 0#5).truncate 32 == 1#32 then ts.sigMask &&& ~~~ms.shared.mem.read64 (ts.regs.read 1#5)
        else ms.shared.mem.read64 (ts.regs.read 1#5)) &&& ~~~SIG_UNBLOCKABLE_MASK)
  let pending1 := clearIgnoredPending ms.shared.sigActions newMask ts.sigPending
  by_cases hrt : ((((pending1 ||| ms.shared.sharedSigPending) &&& ~~~newMask) &&& ~~~POSIX_STD_SIG_MASK) != 0#64) = true
  · dsimp only [pending1, newMask] at hrt
    simp only [hrt, ↓reduceIte]; exact ⟨_, rfl⟩
  · dsimp only [pending1, newMask] at hrt
    simp only [hrt, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, ts.sve, rfl, hnomp, rfl⟩

/-- Update `tid`'s `futexBitset` (and `futexPrivate`) field in `ms` without changing any other
    thread or shared field. -/
def mtSetThreadFutexBitset (ms : MtState) (tid : Tid) (fb : BitVec 32) (fp : Bool := false) : MtState :=
  { ms with
    threads := fun t =>
      if t == tid then (ms.threads t).map ({ · with futexBitset := fb, futexPrivate := fp })
      else ms.threads t }

private theorem mtRtSigprocmaskStep_inv_of_ok {ms ms' : MtState} {tid : Tid} {ts : ThreadState}
    (hsh : ms.shared.sharedSigPending = 0#64)
    (habrt : (ts.sigPending &&& ~~~SIGABRT_MASK) = 0#64)
    (hrun : ts.status = .Running)
    (hawake : ts.futexWait = none)
    (hx8 : (ms.toThreadSingle ts).readReg64 Reg.x8 = SYS_RT_SIGPROCMASK)
    (hok : (Arm64.execRtSigprocmask (ms.toThreadSingle ts)).status = .Running ∨
      ∃ sig, (Arm64.execRtSigprocmask (ms.toThreadSingle ts)).status = .Signaled sig)
    (hstep : MtRtSigprocmaskStep Program.pureMem ms tid ts ms') :
    ∃ s', evalSvcRel Program.pureMem.svc (ms.toThreadSingle ts) s' ∧
      ∃ preserveFb : Bool,
        (preserveFb = true → s'.status = .Running) ∧
        ms' = if preserveFb then
          mtSetThreadFutexBitset (ms.applyThreadSingle tid ts s' none true) tid ts.futexBitset ts.futexPrivate
        else
          ms.applyThreadSingle tid ts s' none true := by
  unfold MtRtSigprocmaskStep at hstep
  dsimp only at hstep
  by_cases hleg : (ms.shared.sharedSigPending == 0#64 &&
      (ts.sigPending &&& ~~~SIGABRT_MASK) == 0#64 &&
      ((ts.sigPending &&& SIGABRT_MASK) == 0#64 ||
       (ms.shared.sigActions LINUX_SIGABRT).handler == SIG_DFL ||
       (ms.shared.sigActions LINUX_SIGABRT).handler == SIG_IGN)) = true
  · simp only [hleg, ↓reduceIte] at hstep
    rcases hstep with ⟨s', heval, hms'⟩
    exact ⟨s', heval, false, (fun h => by cases h), hms'⟩
  · simp only [hleg, Bool.false_eq_true, ↓reduceIte] at hstep
    have hshB : (ms.shared.sharedSigPending == 0#64) = true := beq_iff_eq.mpr hsh
    have habrtB : ((ts.sigPending &&& ~~~SIGABRT_MASK) == 0#64) = true := beq_iff_eq.mpr habrt
    have hcustom : ((ts.sigPending &&& SIGABRT_MASK) == 0#64 ||
        (ms.shared.sigActions LINUX_SIGABRT).handler == SIG_DFL ||
        (ms.shared.sigActions LINUX_SIGABRT).handler == SIG_IGN) = false := by
      cases hc : ((ts.sigPending &&& SIGABRT_MASK) == 0#64 ||
          (ms.shared.sigActions LINUX_SIGABRT).handler == SIG_DFL ||
          (ms.shared.sigActions LINUX_SIGABRT).handler == SIG_IGN)
      · rfl
      · exfalso; apply hleg; simp [hshB, habrtB, hc]
    have hndfl : ((ms.shared.sigActions LINUX_SIGABRT).handler == SIG_DFL) = false := by
      simp only [Bool.or_eq_false_iff] at hcustom; exact hcustom.1.2
    have hnign : ((ms.shared.sigActions LINUX_SIGABRT).handler == SIG_IGN) = false := by
      simp only [Bool.or_eq_false_iff] at hcustom; exact hcustom.2
    have happly_ret : ∀ (mem2 : Memory) (mask2 pend2 : BitVec 64) (ret2 : BitVec 64)
        (hsame_or_inv : mem2 = ms.shared.mem ∨
          (ts.regs.read 2#5 != 0#64 && ret2 == 0#64) = true),
        (∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
          ms' = ({ ms with
            shared := { ms.shared with mem := mem2 },
            threads := (if ts.regs.read 2#5 != 0#64 && ret2 == 0#64 then
                MtState.invalidateOtherMonitors ms.threads tid ms.shared.mem mem2
              else ms.threads) } : MtState).setThread tid
            ({ ts with
              regs := ts.regs.write 0#5 ret2,
              pc := ts.pc + 4#64,
              sigMask := mask2,
              sigPending := pend2,
              exclMon := none,
              sve := sve' } : ThreadState)) →
        (∃ s', (∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
            s' = { Arm64.applySyscallResult (ms.toThreadSingle ts)
              (SyscallResult.retVal mem2
                { (ms.toThreadSingle ts).os with sigMask := mask2, sigPending := pend2 } ret2) with
              exclMon := none, sve := sve' }) ∧
          s'.status = .Running ∧
          ms' = mtSetThreadFutexBitset (ms.applyThreadSingle tid ts s' none true) tid ts.futexBitset ts.futexPrivate) := by
      rintro mem2 mask2 pend2 ret2 hsame_or_inv ⟨sve', hlen, hmp, rfl⟩
      have h0ne31 : (0#5 == 31#5) = false := rfl
      refine ⟨_, ⟨sve', hlen, hmp, rfl⟩, ?_, ?_⟩
      · unfold Arm64.applySyscallResult SyscallResult.retVal MtState.toThreadSingle; dsimp only; exact hrun
      · unfold mtSetThreadFutexBitset MtState.applyThreadSingle MtState.setThread
          Arm64.applySyscallResult SyscallResult.retVal MtState.toThreadSingle CpuState.writeReg64
          SharedLinuxState.updateFromLinuxOs SharedLinuxState.toLinuxOsState
          MtState.invalidateOtherMonitors
        dsimp only [Reg.x0]
        simp only [hrun, ↓reduceIte]
        congr 1
        funext t
        by_cases ht : (t == tid) = true
        · simp only [ht, ↓reduceIte, Option.map_some, Option.some.injEq]
          cases ts; simp only at hawake; subst hawake; rfl
        · simp only [ht, Bool.false_eq_true, ↓reduceIte]
          rcases hsame_or_inv with rfl | hinv
          · have hself : ∀ (o : Option ThreadState),
                o.map (ThreadState.invalidateExclMonIfChanged ms.shared.mem ms.shared.mem) = o := fun o => by
              cases o with
              | none => rfl
              | some ts0 =>
                simp only [Option.map_some, Option.some.injEq]
                cases ts0 with
                | mk _ _ _ _ _ _ _ _ _ _ _ _ em _ _ _ _ _ _ _ _ =>
                  cases em <;> simp [ThreadState.invalidateExclMonIfChanged, memChangedOnRange_self]
            simp only [hself, ite_self]
          · simp only [hinv, ht, Bool.false_eq_true, ↓reduceIte]
    have happly_mtRetVal : ∀ (ret2 : BitVec 64),
        mtRetVal ms tid ts ret2 ms' →
        ∃ s', (∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
            s' = { Arm64.applySyscallResult (ms.toThreadSingle ts)
              (SyscallResult.retVal ms.shared.mem (ms.toThreadSingle ts).os ret2) with
              exclMon := none, sve := sve' }) ∧
          s'.status = .Running ∧
          ms' = mtSetThreadFutexBitset (ms.applyThreadSingle tid ts s' none true) tid ts.futexBitset ts.futexPrivate := fun ret2 hmr => by
      have hsame : ({ ms with
          shared := { ms.shared with mem := ms.shared.mem },
          threads := (if ts.regs.read 2#5 != 0#64 && ret2 == 0#64 then
              MtState.invalidateOtherMonitors ms.threads tid ms.shared.mem ms.shared.mem
            else ms.threads) } : MtState) = ms := by
        rw [invalidateOtherMonitors_self, ite_self]
      apply happly_ret ms.shared.mem ts.sigMask ts.sigPending ret2 (Or.inl rfl)
      rw [hsame]; exact hmr
    have hx0 : (ms.toThreadSingle ts).readReg64 Reg.x0 = ts.regs.read 0#5 := rfl
    have hx1 : (ms.toThreadSingle ts).readReg64 Reg.x1 = ts.regs.read 1#5 := rfl
    have hx2 : (ms.toThreadSingle ts).readReg64 Reg.x2 = ts.regs.read 2#5 := rfl
    have hx3 : (ms.toThreadSingle ts).readReg64 Reg.x3 = ts.regs.read 3#5 := rfl
    have hfinish : ∀ (h_ex : ∃ s', (∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
        s' = { Arm64.execRtSigprocmask (ms.toThreadSingle ts) with exclMon := none, sve := sve' }) ∧
        s'.status = .Running ∧
        ms' = mtSetThreadFutexBitset (ms.applyThreadSingle tid ts s' none true) tid ts.futexBitset ts.futexPrivate),
        ∃ s', evalSvcRel Program.pureMem.svc (ms.toThreadSingle ts) s' ∧
          ∃ preserveFb : Bool, (preserveFb = true → s'.status = .Running) ∧
            ms' = if preserveFb then
              mtSetThreadFutexBitset (ms.applyThreadSingle tid ts s' none true) tid ts.futexBitset ts.futexPrivate
            else ms.applyThreadSingle tid ts s' none true := by
      rintro ⟨s', hev, hst, hms'⟩
      exact ⟨s', (evalSvcRel_rt_sigprocmask_iff _ _ hx8).mpr hev, true, fun _ => hst, hms'⟩
    refine hfinish ?_
    unfold Arm64.execRtSigprocmask AsmCore.execRtSigprocmask Arm64.arm64Args Arm64.arm64Abi at hok ⊢
    have hvaLim : (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT := by decide
    simp only [hx0, hx1, hx2, hx3, hvaLim] at hok ⊢
    dsimp only [MtState.toThreadSingle, SharedLinuxState.toLinuxOsState] at hok ⊢
    by_cases h1 : (ts.regs.read 3#5 != 8#64) = true
    · simp only [h1, ↓reduceIte] at hstep ⊢
      exact happly_mtRetVal (-EINVAL) hstep
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at hstep hok ⊢
    by_cases h2 : (ts.regs.read 1#5 != 0#64 && !decide ((ts.regs.read 1#5).toNat + 8 ≤ USER_VA_LIMIT)) = true
    · simp only [h2, ↓reduceIte] at hstep ⊢
      exact happly_mtRetVal EFAULT_RET hstep
    simp only [h2, Bool.false_eq_true, ↓reduceIte] at hstep hok ⊢
    by_cases h3 : (ts.regs.read 1#5 != 0#64 && !ms.shared.mem.allPerm (·.r) (ts.regs.read 1#5) 8) = true
    · simp only [h3, ↓reduceIte] at hstep ⊢
      exact happly_mtRetVal EFAULT_RET hstep
    simp only [h3, Bool.false_eq_true, ↓reduceIte] at hstep hok ⊢
    by_cases h4 : (ts.regs.read 1#5 != 0#64 && !ms.shared.mem.canRead (ts.regs.read 1#5) 8) = true
    · simp only [h4, ↓reduceIte, SyscallResult.trap] at hok
      rcases hok with hok | ⟨_, hok⟩ <;> cases hok
    simp only [h4, Bool.false_eq_true, ↓reduceIte] at hstep hok ⊢
    by_cases h5 : (ts.regs.read 1#5 != 0#64 && (ts.regs.read 0#5).truncate 32 != 0#32 &&
        (ts.regs.read 0#5).truncate 32 != 1#32 && (ts.regs.read 0#5).truncate 32 != 2#32) = true
    · simp only [h5, ↓reduceIte] at hstep ⊢
      exact happly_mtRetVal (-EINVAL) hstep
    simp only [h5, Bool.false_eq_true, ↓reduceIte] at hstep hok ⊢
    by_cases hpf : (ts.regs.read 2#5 != 0#64 && decide ((ts.regs.read 2#5).toNat + 8 ≤ USER_VA_LIMIT) &&
        ms.shared.mem.canWrite (ts.regs.read 2#5) 1 && !ms.shared.mem.canWrite (ts.regs.read 2#5) 8) = true
    · simp only [hpf, ↓reduceIte, SyscallResult.trap] at hok
      rcases hok with hok | ⟨_, hok⟩ <;> cases hok
    simp only [hpf, Bool.false_eq_true, ↓reduceIte] at hstep hok ⊢
    let newMask : BitVec 64 :=
      if ts.regs.read 1#5 == 0#64 then ts.sigMask
      else
        let m := ms.shared.mem.read64 (ts.regs.read 1#5)
        (if (ts.regs.read 0#5).truncate 32 == 0#32 then ts.sigMask ||| m
         else if (ts.regs.read 0#5).truncate 32 == 1#32 then ts.sigMask &&& ~~~m
         else m) &&& ~~~SIG_UNBLOCKABLE_MASK
    have hdeliv0 : (ts.sigPending &&& ~~~newMask) = 0#64 := by
      have hos1_mask : (if ts.regs.read 1#5 == 0#64 then
          ms.shared.toLinuxOsState ts.sigAltStack ts.sigMask ts.sigPending
        else
          (ms.shared.toLinuxOsState ts.sigAltStack ts.sigMask ts.sigPending).setSigMask
            ((if (ts.regs.read 0#5).truncate 32 == 0#32 then ts.sigMask ||| ms.shared.mem.read64 (ts.regs.read 1#5)
              else if (ts.regs.read 0#5).truncate 32 == 1#32 then ts.sigMask &&& ~~~ms.shared.mem.read64 (ts.regs.read 1#5)
              else ms.shared.mem.read64 (ts.regs.read 1#5)) &&& ~~~SIG_UNBLOCKABLE_MASK)).sigMask = newMask := by
        cases hset : (ts.regs.read 1#5 == 0#64) <;> simp [newMask, hset, LinuxOsState.setSigMask,
          SharedLinuxState.toLinuxOsState]
      have hos1_pend : (if ts.regs.read 1#5 == 0#64 then
          ms.shared.toLinuxOsState ts.sigAltStack ts.sigMask ts.sigPending
        else
          (ms.shared.toLinuxOsState ts.sigAltStack ts.sigMask ts.sigPending).setSigMask
            ((if (ts.regs.read 0#5).truncate 32 == 0#32 then ts.sigMask ||| ms.shared.mem.read64 (ts.regs.read 1#5)
              else if (ts.regs.read 0#5).truncate 32 == 1#32 then ts.sigMask &&& ~~~ms.shared.mem.read64 (ts.regs.read 1#5)
              else ms.shared.mem.read64 (ts.regs.read 1#5)) &&& ~~~SIG_UNBLOCKABLE_MASK)).sigPending = ts.sigPending := by
        cases hset : (ts.regs.read 1#5 == 0#64) <;> simp [LinuxOsState.setSigMask,
          SharedLinuxState.toLinuxOsState]
      by_cases hd0 : ((ts.sigPending &&& ~~~newMask) == 0#64) = true
      · exact beq_iff_eq.mp hd0
      · exfalso
        have hd_eq : (if ts.regs.read 1#5 == 0#64 then
            ms.shared.toLinuxOsState ts.sigAltStack ts.sigMask ts.sigPending
          else
            (ms.shared.toLinuxOsState ts.sigAltStack ts.sigMask ts.sigPending).setSigMask
              ((if (ts.regs.read 0#5).truncate 32 == 0#32 then ts.sigMask ||| ms.shared.mem.read64 (ts.regs.read 1#5)
                else if (ts.regs.read 0#5).truncate 32 == 1#32 then ts.sigMask &&& ~~~ms.shared.mem.read64 (ts.regs.read 1#5)
                else ms.shared.mem.read64 (ts.regs.read 1#5)) &&& ~~~SIG_UNBLOCKABLE_MASK)).sigPending &&&
          ~~~(if ts.regs.read 1#5 == 0#64 then
            ms.shared.toLinuxOsState ts.sigAltStack ts.sigMask ts.sigPending
          else
            (ms.shared.toLinuxOsState ts.sigAltStack ts.sigMask ts.sigPending).setSigMask
              ((if (ts.regs.read 0#5).truncate 32 == 0#32 then ts.sigMask ||| ms.shared.mem.read64 (ts.regs.read 1#5)
                else if (ts.regs.read 0#5).truncate 32 == 1#32 then ts.sigMask &&& ~~~ms.shared.mem.read64 (ts.regs.read 1#5)
                else ms.shared.mem.read64 (ts.regs.read 1#5)) &&& ~~~SIG_UNBLOCKABLE_MASK)).sigMask =
            ts.sigPending &&& ~~~newMask := by
          rw [hos1_mask, hos1_pend]
        have hget : ∀ os0 : LinuxOsState, os0.sigActions = ms.shared.sigActions →
            (os0.setSigPending (os0.sigPending &&& ~~~SIGABRT_MASK)).getSigAction LINUX_SIGABRT =
              ms.shared.sigActions LINUX_SIGABRT := fun os0 h => by
          simp [LinuxOsState.getSigAction, LinuxOsState.setSigPending, h]
        have hos1_sa : (if ts.regs.read 1#5 == 0#64 then
            ms.shared.toLinuxOsState ts.sigAltStack ts.sigMask ts.sigPending
          else
            (ms.shared.toLinuxOsState ts.sigAltStack ts.sigMask ts.sigPending).setSigMask
              ((if (ts.regs.read 0#5).truncate 32 == 0#32 then ts.sigMask ||| ms.shared.mem.read64 (ts.regs.read 1#5)
                else if (ts.regs.read 0#5).truncate 32 == 1#32 then ts.sigMask &&& ~~~ms.shared.mem.read64 (ts.regs.read 1#5)
                else ms.shared.mem.read64 (ts.regs.read 1#5)) &&& ~~~SIG_UNBLOCKABLE_MASK)).sigActions =
            ms.shared.sigActions := by
          cases hset : (ts.regs.read 1#5 == 0#64) <;> simp [LinuxOsState.setSigMask,
            SharedLinuxState.toLinuxOsState]
        simp only [hd_eq, hd0, Bool.false_eq_true, ↓reduceIte] at hok
        by_cases hda : ((ts.sigPending &&& ~~~newMask) == SIGABRT_MASK) = true
        · simp only [hda, ↓reduceIte, hget _ hos1_sa, hndfl, hnign, Bool.false_eq_true] at hok
          rcases hok with hok | ⟨_, hok⟩ <;> cases hok
        · simp only [hda, Bool.false_eq_true, ↓reduceIte] at hok
          rcases hok with hok | ⟨_, hok⟩ <;> cases hok
    have hpend1 : clearIgnoredPending ms.shared.sigActions newMask ts.sigPending = ts.sigPending :=
      clearIgnoredPending_eq_of_masked ms.shared.sigActions newMask ts.sigPending hdeliv0
    have hrt0 : (((ts.sigPending ||| ms.shared.sharedSigPending) &&& ~~~newMask) &&& ~~~POSIX_STD_SIG_MASK) = 0#64 := by
      rw [hsh, BitVec.or_zero, hdeliv0, BitVec.zero_and]
    have hos1_eq : (if ts.regs.read 1#5 == 0#64 then
          ms.shared.toLinuxOsState ts.sigAltStack ts.sigMask ts.sigPending
        else
          (ms.shared.toLinuxOsState ts.sigAltStack ts.sigMask ts.sigPending).setSigMask
            ((if (ts.regs.read 0#5).truncate 32 == 0#32 then ts.sigMask ||| ms.shared.mem.read64 (ts.regs.read 1#5)
              else if (ts.regs.read 0#5).truncate 32 == 1#32 then ts.sigMask &&& ~~~ms.shared.mem.read64 (ts.regs.read 1#5)
              else ms.shared.mem.read64 (ts.regs.read 1#5)) &&& ~~~SIG_UNBLOCKABLE_MASK)) =
        { (ms.toThreadSingle ts).os with sigMask := newMask, sigPending := ts.sigPending } := by
      cases hset : (ts.regs.read 1#5 == 0#64) <;>
        simp [newMask, hset, LinuxOsState.setSigMask, MtState.toThreadSingle, SharedLinuxState.toLinuxOsState]
    have hdelivB : ((ts.sigPending &&& ~~~newMask) == 0#64) = true := beq_iff_eq.mpr hdeliv0
    have hnm_eq : (if ts.regs.read 1#5 == 0#64 then ts.sigMask
        else
          (if (ts.regs.read 0#5).truncate 32 == 0#32 then ts.sigMask ||| ms.shared.mem.read64 (ts.regs.read 1#5)
           else if (ts.regs.read 0#5).truncate 32 == 1#32 then ts.sigMask &&& ~~~ms.shared.mem.read64 (ts.regs.read 1#5)
           else ms.shared.mem.read64 (ts.regs.read 1#5)) &&& ~~~SIG_UNBLOCKABLE_MASK) = newMask := rfl
    simp only [hnm_eq, hpend1, hrt0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hstep
    simp only [hos1_eq, hdelivB, ↓reduceIte]
    by_cases hold0 : (ts.regs.read 2#5 == 0#64) = true
    · simp only [hold0, ↓reduceIte] at hstep ⊢
      exact happly_ret ms.shared.mem newMask ts.sigPending 0#64 (Or.inl rfl) hstep
    · simp only [hold0, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      by_cases hwr : (!decide ((ts.regs.read 2#5).toNat + 8 ≤ USER_VA_LIMIT) ||
          !ms.shared.mem.canWrite (ts.regs.read 2#5) 8) = true
      · simp only [hwr, ↓reduceIte] at hstep ⊢
        exact happly_ret ms.shared.mem newMask ts.sigPending EFAULT_RET (Or.inl rfl) hstep
      · simp only [hwr, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        exact happly_ret (ms.shared.mem.writeBytes (ts.regs.read 2#5) (leBytes64 ts.sigMask))
          newMask ts.sigPending 0#64 (Or.inr (by simp [bne, Bool.eq_false_iff.mpr hold0])) hstep

private theorem pending_and_not_sigMaskBit_of_ne_sigabrt {p : BitVec 64} {signum : BitVec 32}
    (hp : (p &&& ~~~SIGABRT_MASK) = 0#64) (hne : signum ≠ LINUX_SIGABRT) :
    p &&& ~~~sigMaskBit signum = p := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hpi := congrArg (fun v : BitVec 64 => v.getLsbD i) hp
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
    decide_eq_true hi, Bool.true_and, Bool.and_eq_false_iff, Bool.not_eq_false'] at hpi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true hi, Bool.true_and]
  by_cases hget : p.getLsbD i = true
  · rcases hpi with hf | habrt
    · exact absurd hget (by simp [hf])
    · have hi5 : i = 5 := by
        have hdec : ∀ k : Fin 64, (0x20#64 : BitVec 64).getLsbD k.val = true → k.val = 5 := by decide
        exact hdec ⟨i, hi⟩ habrt
      subst hi5
      have hbit5 : (sigMaskBit signum).getLsbD 5 = false := by
        unfold sigMaskBit
        by_cases hr : 1 ≤ signum.toNat ∧ signum.toNat ≤ 64
        · simp only [decide_eq_true hr, ↓reduceIte]
          have hne6 : signum.toNat ≠ 6 := fun h6 => hne (by
            apply BitVec.eq_of_toNat_eq; simpa [LINUX_SIGABRT] using h6)
          have hlt64 : decide (5 < 64) = true := by decide
          simp only [BitVec.getLsbD_shiftLeft, hlt64, Bool.true_and]
          by_cases hle : signum.toNat - 1 ≤ 5
          · have hpos : 5 - (signum.toNat - 1) ≠ 0 := by omega
            simp [BitVec.getLsbD_one, hpos]
          · simp [hle]
        · simp [decide_eq_false hr]
      rw [hget, hbit5]; rfl
  · simp [Bool.eq_false_iff.mpr hget]

private theorem mtRtSigactionFlushStep_eq_applyThreadSingle {ms ms' : MtState} {tid : Tid}
    {ts : ThreadState}
    (hts : ms.threads tid = some ts)
    (hrun : ts.status = .Running)
    (hsh : ms.shared.sharedSigPending = 0#64)
    (hall_abrt : ∀ t tts, ms.threads t = some tts → tts.status = .Running →
      (tts.sigPending &&& ~~~SIGABRT_MASK) = 0#64)
    (hnr : (ms.toThreadSingle ts).readReg64 Reg.x8 = SYS_RT_SIGACTION)
    (hflush : isMtRtSigactionFlush (ms.toThreadSingle ts) = true)
    (hnot_abrt_ign : isMtRtSigactionSigabrtIgnFlush (ms.toThreadSingle ts) = false)
    (hsvc : MtRtSigactionFlushStep Program.pureMem ms tid ts ms') :
    ∃ s', evalSvcRel Program.pureMem.svc (ms.toThreadSingle ts) s' ∧
      ms' = ms.applyThreadSingle tid ts s' none true := by
  obtain ⟨s', heval, hms'⟩ := hsvc
  refine ⟨s', heval, ?_⟩
  have hne_abrt : (ts.regs.read 0#5).truncate 32 ≠ LINUX_SIGABRT := by
    intro heq
    unfold isMtRtSigactionFlush at hflush
    unfold isMtRtSigactionSigabrtIgnFlush at hnot_abrt_ign
    dsimp only [MtState.toThreadSingle, CpuState.readReg64, Reg.x0, Reg.x1, Reg.x3] at hflush hnot_abrt_ign
    simp only [show (0#5 == 31#5) = false by decide, show (1#5 == 31#5) = false by decide,
      show (3#5 == 31#5) = false by decide, Bool.false_eq_true, ↓reduceIte] at hflush hnot_abrt_ign
    rw [heq] at hflush hnot_abrt_ign
    simp only [Bool.and_eq_true, Bool.and_eq_false_iff] at hflush hnot_abrt_ign
    obtain ⟨⟨⟨⟨⟨⟨_, hact⟩, _⟩, hcr⟩, _⟩, _⟩, hign⟩ := hflush
    have hhandler_ign : (ms.shared.mem.read64 (ts.regs.read 1#5) == SIG_IGN) = true := by
      unfold isSigIgnoredByAction defaultSigDisposition at hign
      have hdfl : ((LINUX_SIGABRT == LINUX_SIGCHLD || LINUX_SIGABRT == LINUX_SIGCONT ||
          LINUX_SIGABRT == LINUX_SIGURG || LINUX_SIGABRT == LINUX_SIGWINCH) = false) := by decide
      have hstp : ((LINUX_SIGABRT == LINUX_SIGSTOP || LINUX_SIGABRT == LINUX_SIGTSTP ||
          LINUX_SIGABRT == LINUX_SIGTTIN || LINUX_SIGABRT == LINUX_SIGTTOU) = false) := by decide
      simp only [hdfl, hstp, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true] at hign
      rcases hign with ⟨_, h | ⟨_, hbad⟩⟩
      · exact h
      · exfalso; revert hbad; decide
    have hbeq_self : (LINUX_SIGABRT == LINUX_SIGABRT) = true := by decide
    rcases hnot_abrt_ign with ((hf | hf) | hf)
    · rcases hf with hf | hf
      · exact absurd hact (by rw [hf]; decide)
      · exact absurd hbeq_self (by rw [hf]; decide)
    · exact absurd hcr (by rw [hf]; decide)
    · exact absurd hhandler_ign (by rw [hf]; decide)
  have hs'_sp : s'.os.sigPending = ts.sigPending := by
    rcases heval with ⟨sRaw, sve', hsRaw, _, _, rfl⟩
    have hdet : sRaw = Arm64.execRtSigaction (ms.toThreadSingle ts) :=
      syscall_standard_of_det_fn hnr
        (show Syscall.standardTable.find? (·.1 == SYS_RT_SIGACTION) =
            some (SYS_RT_SIGACTION, SvcRel.ofFn Arm64.execRtSigaction) from rfl)
        hsRaw
    subst hdet
    change (Arm64.execRtSigaction (ms.toThreadSingle ts)).os.sigPending = ts.sigPending
    have hcore : ∀ (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
        (mem : Memory) (os : LinuxOsState),
        args.a0.truncate 32 ≠ LINUX_SIGABRT →
        (AsmCore.execRtSigaction abi args mem os).os.sigPending = os.sigPending := by
      intro abi args mem os hne
      unfold AsmCore.execRtSigaction
      have hne_b : (args.a0.truncate 32 == LINUX_SIGABRT) = false := beq_false_of_ne hne
      have hite : ∀ {c : Prop} [Decidable c] {a b : AsmCore.SyscallResult},
          a.os.sigPending = os.sigPending → b.os.sigPending = os.sigPending →
          (if c then a else b).os.sigPending = os.sigPending := by
        intro c _ a b ha hb; split <;> assumption
      dsimp only
      refine hite rfl (hite rfl (hite rfl (hite rfl (hite rfl ?_))))
      have hos1 :
          (if args.a1 == 0#64 then os
           else
             let handler := mem.read64 args.a1
             let osAct := os.setSigAction (args.a0.truncate 32)
               { handler := handler, flags := mem.read64 (args.a1 + 8#64) &&& abi.uapiSaFlags,
                 restorer := mem.read64 (args.a1 + 16#64),
                 mask := mem.read64 (args.a1 + 24#64) &&& ~~~SIG_UNBLOCKABLE_MASK }
             if (args.a0.truncate 32 == LINUX_SIGABRT && handler == SIG_IGN) = true then
               osAct.setSigPending (osAct.sigPending &&& ~~~SIGABRT_MASK)
             else osAct).sigPending = os.sigPending := by
        split
        · rfl
        · simp only [hne_b, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
      exact hite hos1 (hite hos1 (hite (hite hos1 hos1) hos1))
    have harg0 : ((Arm64.arm64Args (ms.toThreadSingle ts)).a0).truncate 32 ≠ LINUX_SIGABRT := by
      simpa [Arm64.arm64Args, MtState.toThreadSingle, CpuState.readReg64, Reg.x0,
        show (0#5 == 31#5) = false by decide] using hne_abrt
    unfold Arm64.execRtSigaction
    exact hcore _ _ _ _ harg0
  have hs'_abrt : (s'.os.sigPending &&& ~~~SIGABRT_MASK) = 0#64 := by
    rw [hs'_sp]; exact hall_abrt tid ts hts hrun
  rw [hms']
  dsimp only []
  have hsh1 : (ms.applyThreadSingle tid ts s' none true).shared.sharedSigPending = 0#64 := hsh
  apply MtState.ext
  · apply SharedState.ext <;> try rfl
    simp [hsh1]
  · funext t
    dsimp only []
    have hth : (ms.applyThreadSingle tid ts s' none true).threads t =
        (if t == tid then
          some { regs := s'.regs, vregs := s'.vregs, sp := s'.sp, pc := s'.pc, pstate := s'.pstate,
                 tpidrEl0 := s'.tpidrEl0, fpsr := s'.fpsr, fpcr := s'.fpcr, tbi0 := s'.tbi0, dit := s'.dit,
                 exclFails := s'.exclFails, sve := s'.sve, exclMon := none, status := s'.status,
                 sigAltStack := s'.os.sigAltStack, sigMask := s'.os.sigMask, sigPending := s'.os.sigPending,
                 clearChildTid := ts.clearChildTid, futexWait := none, sigTrampolineDepth := ts.sigTrampolineDepth }
         else (ms.threads t).map (ThreadState.invalidateExclMonIfChanged ms.shared.mem s'.mem)) := by
      unfold MtState.applyThreadSingle MtState.invalidateOtherMonitors
      by_cases ht : t = tid <;> simp [ht]
    rw [hth]
    by_cases ht : t = tid
    · subst ht
      simp only [beq_self_eq_true, ↓reduceIte, Option.map_some]
      congr 1
      split
      · apply ThreadState.ext <;> try rfl
        exact pending_and_not_sigMaskBit_of_ne_sigabrt hs'_abrt hne_abrt
      · rfl
    · have htb : (t == tid) = false := beq_false_of_ne ht
      simp only [htb, Bool.false_eq_true, ↓reduceIte]
      cases hmt : ms.threads t with
      | none => rfl
      | some tts =>
        simp only [Option.map_some]
        congr 1
        split
        · rename_i htrun
          have htrun' : tts.status = .Running := by
            cases hst : tts.status <;>
              (simp [ThreadState.invalidateExclMonIfChanged, hst] at htrun ⊢; try cases htrun)
          apply ThreadState.ext <;> try rfl
          exact pending_and_not_sigMaskBit_of_ne_sigabrt (hall_abrt t tts hmt htrun') hne_abrt
        · rfl

theorem mtStep_nonSpecial_inv {ms ms' : MtState} {tid : Tid} {ts : ThreadState} {inst : Instr}
    (hva : UserVaMapped ms.shared.mem)
    (hdeliv : ∀ sig, isDeliverableSig ms ts sig = false)
    (hsh : ms.shared.sharedSigPending = 0#64)
    (hmono : ms.shared.monoNs = none)
    (hall_abrt : ∀ t tts, ms.threads t = some tts → tts.status = .Running →
      (tts.sigPending &&& ~~~SIGABRT_MASK) = 0#64)
    (hspm_ok : inst = .system false 0#16 → (ms.toThreadSingle ts).readReg64 Reg.x8 = SYS_RT_SIGPROCMASK →
      (Arm64.execRtSigprocmask (ms.toThreadSingle ts)).status = .Running ∨
      ∃ sig, (Arm64.execRtSigprocmask (ms.toThreadSingle ts)).status = .Signaled sig)
    (hts : ms.threads tid = some ts)
    (hawake : ts.futexWait = none)
    (hfetch : Program.pureMem.fetchMem ms.shared.mem ts.pc = some inst)
    (hns : IsNonMtSpecialInst inst (ms.toThreadSingle ts))
    (hstep : MtStep Program.pureMem ms tid ms') :
    ∃ (s' : State) (newMon : Option ExclMonitor) (invOthers : Bool) (preserveFb : Bool),
      Step Program.pureMem (ms.toThreadSingle ts) s' ∧
      ms' = (if preserveFb then
              mtSetThreadFutexBitset (ms.applyThreadSingle tid ts s' newMon invOthers) tid ts.futexBitset ts.futexPrivate
            else
              ms.applyThreadSingle tid ts s' newMon invOthers) ∧
      (preserveFb = true → s'.status = .Running) ∧
      (newMon = none ∨ newMon = ts.exclMon) ∧
      (invOthers = false → s'.mem = ms.shared.mem) := by
  cases hstep with
  | exec _ hts' hrun _ hfet hnsvc hexec =>
    rw [hts] at hts'; cases hts'
    have hfm : Program.pureMem.fetchMem ms.shared.mem ts.pc = some _ :=
      AtomSep.fetchMem_of_fetchState hfet
    rw [hfetch] at hfm; cases hfm
    rcases hns with ⟨_, hnst, _, hnld⟩ | ⟨hsvc, _⟩
    · obtain ⟨newMon, invOthers, heq, hmon_eq, hmem⟩ :=
        applyThreadExec_nonExclStore (ms := ms) (tid := tid) (ts := ts) hnst hexec
      have hnewMon : newMon = none ∨ newMon = ts.exclMon := by
        rw [hmon_eq]
        exact execInst_exclMon_none_or_eq hnld hexec
      exact ⟨_, newMon, invOthers, false,
        Step.exec hrun hfet hnsvc hexec, heq, (fun h => by cases h), hnewMon, hmem⟩
    · exact absurd hsvc hnsvc
  | exec_svc _ hts' hrun _ hfet hnomp hsvc =>
    rw [hts] at hts'; cases hts'
    have hfm : Program.pureMem.fetchMem ms.shared.mem ts.pc = some (.system false 0#16) :=
      AtomSep.fetchMem_of_fetchState hfet
    rw [hfetch] at hfm; cases hfm
    rcases hns with ⟨hnsvc, _, _, _⟩ | ⟨_, hnsp⟩
    · exact absurd rfl hnsvc
    · unfold MtSvcStep at hsvc
      simp only [isMtSpecialSvc, isMtSpecialSyscall, Bool.or_eq_false_iff] at hnsp
      rcases hnsp with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hnot_clone, hnot_exit⟩, hnot_exitg⟩, hnot_gettid⟩, hnot_settid⟩, hnot_futex⟩, hnot_tkill⟩, hnot_tgkill⟩, hnot_sigret⟩, hnot_rtsig_abrt⟩
      simp only [Program.pureMem, Program.pureWithSvc, hnot_clone, hnot_exit, hnot_exitg, hnot_gettid, hnot_settid,
        hnot_futex, hnot_tkill, hnot_tgkill, hnot_sigret, hmono, Option.isSome_none,
        Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hsvc
      by_cases hspm : ((ms.toThreadSingle ts).readReg64 Reg.x8 == SYS_RT_SIGPROCMASK) = true
      · simp only [hspm, ↓reduceIte] at hsvc
        have hx8 : (ms.toThreadSingle ts).readReg64 Reg.x8 = SYS_RT_SIGPROCMASK := beq_iff_eq.mp hspm
        obtain ⟨s', heval, preserveFb, hfb_run, hms'⟩ :=
          mtRtSigprocmaskStep_inv_of_ok hsh (hall_abrt tid ts hts hrun) hrun hawake hx8 (hspm_ok rfl hx8) hsvc
        exact ⟨s', none, true, preserveFb, Step.exec_svc hrun hfet hnomp heval, hms', hfb_run, Or.inl rfl,
          fun h => absurd h (by decide)⟩
      · simp only [hspm, Bool.false_eq_true, ↓reduceIte] at hsvc
        by_cases hrtsig : ((ms.toThreadSingle ts).readReg64 Reg.x8 == SYS_RT_SIGACTION &&
            isMtRtSigactionFlush (ms.toThreadSingle ts)) = true
        · simp only [hrtsig, ↓reduceIte] at hsvc
          have ⟨hnr_b, hfl⟩ := Bool.and_eq_true_iff.mp hrtsig
          have hnr : (ms.toThreadSingle ts).readReg64 Reg.x8 = SYS_RT_SIGACTION := beq_iff_eq.mp hnr_b
          have hnot_abrt : isMtRtSigactionSigabrtIgnFlush (ms.toThreadSingle ts) = false := by
            simp only [hnr_b, Bool.true_and] at hnot_rtsig_abrt; exact hnot_rtsig_abrt
          obtain ⟨s', heval, hms'⟩ :=
            mtRtSigactionFlushStep_eq_applyThreadSingle hts hrun hsh hall_abrt hnr hfl hnot_abrt hsvc
          exact ⟨s', none, true, false, Step.exec_svc hrun hfet hnomp heval, hms', (fun h => by cases h), Or.inl rfl,
            fun h => absurd h (by decide)⟩
        · simp only [hrtsig, Bool.false_eq_true, ↓reduceIte] at hsvc
          obtain ⟨s', heval, hms'⟩ := hsvc
          exact ⟨s', none, true, false, Step.exec_svc hrun hfet hnomp heval, hms', (fun h => by cases h), Or.inl rfl,
            fun h => absurd h (by decide)⟩
  | exec_svc_movprfx _ hts' hrun _ hfet hmp =>
    rw [hts] at hts'; cases hts'
    exact ⟨(ms.toThreadSingle ts).setStatus (.Exception "CONSTRAINED UNPREDICTABLE MOVPRFX"),
      ts.exclMon, false, false, Step.exec_svc_movprfx hrun hfet hmp, rfl, (fun h => by cases h), Or.inr rfl, fun _ => rfl⟩
  | halt_unmapped _ hts' hrun _ _ hfet =>
    rw [hts] at hts'; cases hts'
    exact ⟨{ ms.toThreadSingle ts with status := .Halted }, ts.exclMon, false, false,
      Step.halt_unmapped hrun hfet, rfl, (fun h => by cases h), Or.inr rfl, fun _ => rfl⟩
  | deliver_sig _ _ hts' _ _ _ hsig' _ =>
    rw [hts] at hts'; cases hts'; rw [hdeliv _] at hsig'; cases hsig'
  | exec_rt_sigreturn_trampoline _ _ hts' _ _ _ hpc' _ =>
    rw [hts] at hts'; cases hts'; exact absurd hpc' (fetchMem_ne_kernelRtSigreturn hva hfetch)
  | futex_signal_wake _ _ hts' _ hwait _ _ =>
    rw [hts] at hts'; cases hts'; rw [hawake] at hwait; cases hwait
  | futex_spurious_wake _ hts' _ hwait _ _ =>
    rw [hts] at hts'; cases hts'
    rw [hawake] at hwait; cases hwait
  | futex_deadlock_stutter _ hts' _ hwait _ _ =>
    rw [hts] at hts'; cases hts'
    rw [hawake] at hwait; cases hwait

theorem mtStep_nonSpecial_progress {ms : MtState} {tid : Tid} {ts : ThreadState} {inst : Instr}
    (hva : UserVaMapped ms.shared.mem)
    (hmono : ms.shared.monoNs = none)
    (hge : ms.shared.groupExit = none)
    (hts : ms.threads tid = some ts)
    (hrun : ts.status = .Running)
    (hawake : ts.futexWait = none)
    (hfetch : Program.pureMem.fetchMem ms.shared.mem ts.pc = some inst)
    (hns : IsNonMtSpecialInst inst (ms.toThreadSingle ts))
    (hsingle : ∃ s', Step Program.pureMem (ms.toThreadSingle ts) s') :
    ∃ ms', MtStep Program.pureMem ms tid ms' := by
  cases hfet : Program.pureMem.fetchState (ms.toThreadSingle ts) with
  | none =>
    exact ⟨_, MtStep.halt_unmapped hge hts hrun hawake
      (fun _ _ => fetchMem_ne_kernelRtSigreturn hva hfetch) hfet⟩
  | some inst' =>
    have hfm : Program.pureMem.fetchMem ms.shared.mem ts.pc = some inst' :=
      AtomSep.fetchMem_of_fetchState hfet
    rw [hfetch] at hfm; cases hfm
    obtain ⟨s', hst⟩ := hsingle
    rcases hns with ⟨hnsvc, _, _, _⟩ | ⟨hsvc, hnsp⟩
    · cases hst with
      | exec _ hf _ hexec =>
        rw [hfet] at hf; cases hf
        exact ⟨_, MtStep.exec hge hts hrun hawake hfet hnsvc hexec⟩
      | exec_svc _ hf _ _ =>
        rw [hfet] at hf; cases hf
        exact absurd rfl hnsvc
      | exec_svc_movprfx _ hf _ =>
        rw [hfet] at hf; cases hf
        exact absurd rfl hnsvc
      | halt_unmapped _ hf =>
        rw [hfet] at hf; cases hf
    · subst hsvc
      cases hst with
      | exec _ hf hnsvc =>
        rw [hfet] at hf; cases hf
        exact absurd rfl hnsvc
      | halt_unmapped _ hf =>
        rw [hfet] at hf; cases hf
      | exec_svc_movprfx _ _ hmp =>
        exact ⟨_, MtStep.exec_svc_movprfx hge hts hrun hawake hfet hmp⟩
      | exec_svc _ _ hnomp heval =>
        simp only [isMtSpecialSvc, isMtSpecialSyscall, Bool.or_eq_false_iff] at hnsp
        rcases hnsp with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hnot_clone, hnot_exit⟩, hnot_exitg⟩, hnot_gettid⟩, hnot_settid⟩, hnot_futex⟩, hnot_tkill⟩, hnot_tgkill⟩, hnot_sigret⟩, hnot_rtsig⟩
        by_cases hspm : ((ms.toThreadSingle ts).readReg64 Reg.x8 == SYS_RT_SIGPROCMASK) = true
        · have hx8 : (ms.toThreadSingle ts).readReg64 Reg.x8 = SYS_RT_SIGPROCMASK := beq_iff_eq.mp hspm
          obtain ⟨ms', hstep_spm⟩ := mtRtSigprocmaskStep_progress hnomp hx8
          refine ⟨ms', MtStep.exec_svc hge hts hrun hawake hfet hnomp ?_⟩
          unfold MtSvcStep
          simp only [Program.pureMem, Program.pureWithSvc, hnot_clone, hnot_exit, hnot_exitg, hnot_gettid, hnot_settid,
            hnot_futex, hnot_tgkill, Bool.false_eq_true, hspm, ↓reduceIte]
          exact hstep_spm
        · by_cases hrtsig : ((ms.toThreadSingle ts).readReg64 Reg.x8 == SYS_RT_SIGACTION &&
              isMtRtSigactionFlush (ms.toThreadSingle ts)) = true
          · let bit := sigMaskBit ((ts.regs.read 0#5).truncate 32)
            let ms1 := ms.applyThreadSingle tid ts s' none true
            let ms' : MtState := {
              shared := { ms1.shared with sharedSigPending := ms1.shared.sharedSigPending &&& ~~~bit }
              threads := fun t => (ms1.threads t).map fun tts =>
                if tts.status == .Running then { tts with sigPending := tts.sigPending &&& ~~~bit } else tts
            }
            refine ⟨ms', MtStep.exec_svc hge hts hrun hawake hfet hnomp ?_⟩
            unfold MtSvcStep
            simp only [Program.pureMem, Program.pureWithSvc, hnot_clone, hnot_exit, hnot_exitg, hnot_gettid, hnot_settid,
              hnot_futex, hnot_tgkill, hnot_sigret, hrtsig, Bool.false_eq_true, hspm, ↓reduceIte]
            exact ⟨s', heval, rfl⟩
          · refine ⟨ms.applyThreadSingle tid ts s' none true, MtStep.exec_svc hge hts hrun hawake hfet hnomp ?_⟩
            unfold MtSvcStep
            simp only [Program.pureMem, Program.pureWithSvc, hnot_clone, hnot_exit, hnot_exitg, hnot_gettid, hnot_settid,
              hnot_futex, hnot_tkill, hnot_tgkill, hnot_sigret, hrtsig, hmono, Option.isSome_none,
              Bool.and_false, Bool.false_eq_true, hspm, ↓reduceIte]
            exact ⟨s', heval, rfl⟩

private theorem ownMtStateAuth_setThread_futexBitset {Extra : Nat → Iris.GFunctor}
    {ms : GhostMtState} {tid : Tid} {ts : ThreadState} {fb : BitVec 32} {fp : Bool}
    (hts : ms.threads tid = some ts) :
    ownMtStateAuth (Extra := Extra) ms ⊢
      |==> ownMtStateAuth (ms.setThread tid { ts with futexBitset := fb, futexPrivate := fp }) := by
  have hunit_ent : (ownMtStateAuth (Extra := Extra) ms : MtIPropFor Extra) ⊢
      iprop(ownMtStateAuth ms ∗ ownMtFrag {}) :=
    Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl (by rw [ownMtFrag_unit]))
  have hagree : iprop(ownMtStateAuth (Extra := Extra) ms ∗ ownMtFrag {}) ⊢
      ⌜UserVaMapped ms.shared.mem ∧ MtSigStateInv ms⌝ :=
    (ownMtStateAuth_frag_agree ms {}).trans (Iris.BI.pure_mono fun ⟨hva, hsig, _⟩ => ⟨hva, hsig⟩)
  refine hunit_ent.trans ((Iris.BI.and_intro hagree .rfl).trans
    (Iris.BI.pure_elim_left fun ⟨hva, hsig⟩ => ?_))
  have hth : ∀ t, (ms.setThread tid { ts with futexBitset := fb, futexPrivate := fp }).threads t =
      if t == tid then some { ts with futexBitset := fb, futexPrivate := fp } else ms.threads t :=
    fun t => GhostMtState.threads_setThread ms tid _ t
  have hsig' : MtSigStateInv (ms.setThread tid { ts with futexBitset := fb, futexPrivate := fp }) := by
    refine ⟨hsig.1, fun t ts0 ht0 => ?_⟩
    rw [hth] at ht0
    by_cases h : t = tid
    · subst h; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht0
      subst ht0; exact hsig.2 t ts hts
    · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte] at ht0
      exact hsig.2 t ts0 ht0
  have hupd := ownMtStateAuth_update_alloc (Extra := Extra)
    (ms := ms) (ms' := ms.setThread tid { ts with futexBitset := fb, futexPrivate := fp }) (f' := {})
    hva hsig'
    (fun f_frame _ _ hrel => by
      have hunit : ({} : MtMachineFrag) • f_frame = f_frame := UORA.unit_left_id
      rw [hunit]
      refine ⟨fun t hne => ?_, hrel.2.1,
        (linuxMemRel_eq_of_sharedOnly (os1 := ms.toLinuxOsState)
          (os2 := (ms.setThread tid { ts with futexBitset := fb, futexPrivate := fp }).toLinuxOsState)
          rfl rfl rfl rfl rfl rfl hrel.2.1).mp hrel.2.2.1,
        hrel.2.2.2.1, hrel.2.2.2.2.1, hrel.2.2.2.2.2⟩
      obtain ⟨ts0, hts0, htr0⟩ := hrel.1 t hne
      rw [hth]
      by_cases h : t = tid
      · subst h; rw [hts] at hts0; cases hts0
        exact ⟨{ ts with futexBitset := fb, futexPrivate := fp }, by simp, htr0⟩
      · exact ⟨ts0, by simp [h, hts0], htr0⟩)
    (hdit' := fun ff hdit => by
      have hunit : ({} : MtMachineFrag) • ff = ff := UORA.unit_left_id
      rw [hunit]
      exact mtDitRel_of_threads_dit_eq hdit fun t ts0 ht0 => by
        rw [hth]
        by_cases h : t = tid
        · subst h; rw [hts] at ht0; cases ht0; exact ⟨{ ts with futexBitset := fb, futexPrivate := fp }, by simp, rfl⟩
        · exact ⟨ts0, by simp [h, ht0], rfl⟩)
    (hfpcr' := fun hfpcr t ts0 ht0 => by
      rw [hth] at ht0
      by_cases h : t = tid
      · subst h; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht0
        subst ht0; exact hfpcr t ts hts
      · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte] at ht0
        exact hfpcr t ts0 ht0)
    (hmov' := fun hmov t ts0 ht0 => by
      rw [hth] at ht0
      by_cases h : t = tid
      · subst h; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht0
        subst ht0; exact hmov t ts hts
      · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte] at ht0
        exact hmov t ts0 ht0)
    (hhw' := fun ff _ hhw => by
      have hunit : ({} : MtMachineFrag) • ff = ff := UORA.unit_left_id
      rw [hunit]
      exact mtHwMonRel_conc_of_shared_eq (ms := ms)
        (ms' := ms.setThread tid { ts with futexBitset := fb, futexPrivate := fp }) rfl rfl (fun t ts0 ht0 => by
        rw [hth] at ht0
        by_cases h : t = tid
        · subst h; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht0
          subst ht0; exact Or.inr ⟨ts, hts, rfl⟩
        · simp only [beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte] at ht0
          exact Or.inr ⟨ts0, ht0, rfl⟩) hhw)
  exact (Iris.BI.sep_elim_left.trans hupd).trans (Iris.BIUpdate.mono Iris.BI.sep_elim_left)


/-- Master `{Extra}`-polymorphic single-thread-to-multi-thread lifter into `.tot`
    `MtWpUnified.wpOneStepModeStop`: lifts ANY single-threaded `ProofLib.Core.Model*` transition
    on `WorldUR` (`StateInterp`) for any non-threading instruction or non-threading syscall into
    `MtWpUnified.wpOneStepModeStop .tot` at arbitrary mask `E` and arbitrary `{Extra}`. -/
theorem wpOneStepModeStopMem_of_world_step_tot {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {childWp : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {word : BitVec 32} {inst : Instr} {r : ExclRes} {Pmem : Memory → Prop}
    {P : Iris.UPred WorldUR} {Q : BitVec 64 → Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hns_of_P : ∀ ms ts,
      ms.threads tid = some ts → ts.status = .Running → ts.pc = pc → Pmem ms.shared.mem →
      iprop(ownMtStateAuth (Extra := Extra) ms ∗
            ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
            liftTidUPredFor tid P) ⊢
        ⌜IsNonMtSpecialInst inst (ms.toThreadSingle ts) ∧
         (∃ s', Step Program.pureMem (ms.toThreadSingle ts) s')⌝)
    (hstep : ∀ s : State, s.status = .Running → s.pc = pc → Pmem s.mem →
      Program.pureMem.fetchState s = some inst →
      ∀ s' : State, Step Program.pureMem s s' →
      iprop(StateInterp s ∗ iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P)) ⊢
        |==> iprop(∃ nextPc : BitVec 64, ⌜s'.status = .Running ∧ s'.pc = nextPc⌝ ∗
              StateInterp s' ∗ Q nextPc))
    (hQ_tp : ∀ nextPc, WorldNoTpidrOwn (Q nextPc)) :
    iprop(erasedTrace (Extra := Extra) ∗ exclMonAt tid r ∗
          ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗ liftTidUPredFor tid P) ⊢
      wpOneStepModeStopMem (Extra := Extra) .tot Program.pureMem stop childWp tid E pc Pmem
        (fun tn => iprop(∃ nextPc : BitVec 64, ⌜tn = .runnable nextPc⌝ ∗
                         exclMonAt tid none ∗ liftTidUPredFor tid (Q nextPc))) := by
  refine wpOneStepModeStopMem_intro_running (m := .tot) fun ms os ts tr hwf hPm hge hl hrun hpc_eq hawake => ?_
  have hts : ms.threads tid = some ts := GhostMtState.threads_of_lthreads hl
  have hos : ms.osTid tid = some os := GhostMtState.osTid_of_lthreads hl
  have hts_ms : ms.ms.threads os = some ts := ((mtStateWfU_coupled hwf).2.1 tid os ts hl hrun).2.2
  -- Group `(ownMtStateAuth ms ∗ codeAt ∗ P)` to extract pure side conditions (`fetchState`, `hns`, `hprog`)
  have hgroup :
      iprop((erasedTrace (Extra := Extra) ∗ exclMonAt tid r ∗
             ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗ liftTidUPredFor tid P) ∗
            ownMtStateAuth ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
            (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗ ownExclMonAuth ms) ⊢
        iprop((ownMtStateAuth ms ∗ ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
               liftTidUPredFor tid P) ∗
              (ownSpawnAuth (mtIsMultiThreaded ms) ∗
               (erasedTrace ∗ (∃ rem : Nat, ownTraceChanAuth tr rem)) ∗
               blockedRegsPoolU ms (ms.nextTid - 1) ∗
               (ownExclMonAuth ms ∗ exclMonAt tid r))) := by
    have hre : ∀ A B C D E' F G H I : MtIPropFor Extra,
        iprop((A ∗ B ∗ C ∗ D) ∗ E' ∗ F ∗ G ∗ H ∗ I) ⊢
          iprop((E' ∗ C ∗ D) ∗ (F ∗ (A ∗ G) ∗ H ∗ (I ∗ B))) := fun A B C D E' F G H I => by
      calc iprop((A ∗ B ∗ C ∗ D) ∗ E' ∗ F ∗ G ∗ H ∗ I)
          ⊢ iprop(((A ∗ B) ∗ (C ∗ D)) ∗ (E' ∗ (F ∗ (G ∗ (H ∗ I))))) :=
              Iris.BI.sep_mono Iris.BI.sep_assoc.mpr .rfl
        _ ⊢ iprop((C ∗ D) ∗ ((A ∗ B) ∗ (E' ∗ (F ∗ (G ∗ (H ∗ I)))))) :=
              (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp
        _ ⊢ iprop((C ∗ D) ∗ (E' ∗ ((A ∗ B) ∗ (F ∗ (G ∗ (H ∗ I)))))) :=
              Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp))
        _ ⊢ iprop((E' ∗ C ∗ D) ∗ ((A ∗ B) ∗ (F ∗ (G ∗ (H ∗ I))))) :=
              Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl)
        _ ⊢ iprop((E' ∗ C ∗ D) ∗ (F ∗ ((A ∗ B) ∗ (G ∗ (H ∗ I))))) :=
              Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp))
        _ ⊢ iprop((E' ∗ C ∗ D) ∗ (F ∗ (A ∗ (B ∗ (G ∗ (H ∗ I)))))) :=
              Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp)
        _ ⊢ iprop((E' ∗ C ∗ D) ∗ (F ∗ (A ∗ (G ∗ (B ∗ (H ∗ I)))))) :=
              Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
                (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp))))
        _ ⊢ iprop((E' ∗ C ∗ D) ∗ (F ∗ ((A ∗ G) ∗ (B ∗ (H ∗ I))))) :=
              Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr)
        _ ⊢ iprop((E' ∗ C ∗ D) ∗ (F ∗ ((A ∗ G) ∗ (H ∗ (B ∗ I))))) :=
              Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
                (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp))))
        _ ⊢ iprop((E' ∗ C ∗ D) ∗ (F ∗ (A ∗ G) ∗ H ∗ (I ∗ B))) :=
              Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp)))
    exact hre _ _ _ _ _ _ _ _ _
  refine hgroup.trans ?_
  have hP_pure :
      iprop(ownMtStateAuth (Extra := Extra) ms ∗ ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
            liftTidUPredFor tid P) ⊢
        ⌜UserVaMapped ms.shared.mem ∧ MtSigStateInv ms ∧ MtMovprfxInv ms ∧
         Program.pureMem.fetchState (ms.toThreadSingle ts) = some inst ∧
         IsNonMtSpecialInst inst (ms.toThreadSingle ts) ∧
         (∃ s', Step Program.pureMem (ms.toThreadSingle ts) s')⌝ := by
    have hleft :
        iprop(ownMtStateAuth (Extra := Extra) ms ∗ ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
              liftTidUPredFor tid P) ⊢
          ⌜UserVaMapped ms.shared.mem ∧ MtSigStateInv ms ∧ MtMovprfxInv ms ∧
           Program.pureMem.fetchState (ms.toThreadSingle ts) = some inst⌝ := by
      refine (Iris.BI.sep_assoc.mpr.trans Iris.BI.sep_elim_left).trans ?_
      refine ((Iris.BI.and_intro (ownMtStateAuth_frag_agree ms _)
        (Iris.BI.sep_elim_left.trans (ownMtStateAuth_movprfxInv ms))).trans Iris.BI.pure_and.mp).trans
        (Iris.BI.pure_mono fun ⟨⟨hva, hsig, hrel⟩, hmov_mt⟩ => ?_)
      have hsingle_rel : MachineRelProp (ms.toThreadSingle ts) (fragCodeAt pc (leBytes32 word) • {}) := by
        have h1 := (mtMachineRelProp_threadSingle_iff hts _).mp hrel
        have h2 : MachineRelProp (ms.toThreadSingle ts) (fragCodeAt pc (leBytes32 word)) := by
          simpa [projectTid_atTid] using h1.2.1
        have hunit : ({} : MachineFrag) = UORA.unit := rfl
        rw [hunit, ORA.comm.trans UORA.unit_left_id]
        exact h2
      exact ⟨hva, hsig, hmov_mt, AtomSep.fetchState_of_fragCodeAt_word hpc_eq halign hdec hsingle_rel⟩
    refine ((Iris.BI.and_intro hleft (hns_of_P ms ts hts hrun hpc_eq hPm)).trans Iris.BI.pure_and.mp).trans
      (Iris.BI.pure_mono fun ⟨⟨hva, hsig, hmov_mt, hfs⟩, hns, hprog⟩ => ⟨hva, hsig, hmov_mt, hfs, hns, hprog⟩)
  refine (Iris.BI.sep_mono ((Iris.BI.and_intro hP_pure .rfl).trans
    (Iris.BI.pure_elim_left fun h => mtU_sep_pure_intro_l h .rfl)) .rfl).trans ?_
  refine Iris.BI.sep_assoc.mp.trans (mtU_sep_pure_elim_l fun ⟨hva, hsig, hmov_mt, hfetchState, hns, hprog⟩ => ?_)
  have hfetch : Program.pureMem.fetchMem ms.shared.mem ts.pc = some inst :=
    AtomSep.fetchMem_of_fetchState hfetchState
  by_cases hspm_ok : inst = .system false 0#16 →
      (ms.toThreadSingle ts).readReg64 Reg.x8 = SYS_RT_SIGPROCMASK →
      (Arm64.execRtSigprocmask (ms.toThreadSingle ts)).status = .Running ∨
      ∃ sig, (Arm64.execRtSigprocmask (ms.toThreadSingle ts)).status = .Signaled sig
  case neg =>
    have hsvc_spm : inst = .system false 0#16 ∧
        (ms.toThreadSingle ts).readReg64 Reg.x8 = SYS_RT_SIGPROCMASK ∧
        (Arm64.execRtSigprocmask (ms.toThreadSingle ts)).status ≠ .Running := by
      by_cases hi : inst = .system false 0#16
      · by_cases hx8 : (ms.toThreadSingle ts).readReg64 Reg.x8 = SYS_RT_SIGPROCMASK
        · refine ⟨hi, hx8, fun hr => hspm_ok (fun _ _ => Or.inl hr)⟩
        · exact False.elim (hspm_ok (fun _ h => absurd h hx8))
      · exact False.elim (hspm_ok (fun h _ => absurd h hi))
    rcases hsvc_spm with ⟨rfl, hx8, hnot_run⟩
    let s0 : State := { Arm64.execRtSigprocmask (ms.toThreadSingle ts) with exclMon := none, sve := ts.sve }
    have hnomp : ts.sve.pendingMovprfx = none := hmov_mt tid ts hts
    have hst0 : Step Program.pureMem (ms.toThreadSingle ts) s0 :=
      Step.exec_svc hrun hfetchState hnomp
        ((evalSvcRel_rt_sigprocmask_iff _ _ hx8).mpr ⟨ts.sve, rfl, hnomp, rfl⟩)
    have hprog_spm : ∃ ms'_raw, MtStep Program.pureMem ms.ms os ms'_raw := by
      obtain ⟨ms'_raw, hstep_spm⟩ := mtRtSigprocmaskStep_progress (ms := ms.ms) (tid := os) hnomp hx8
      refine ⟨ms'_raw, MtStep.exec_svc hge hts_ms hrun hawake hfetchState hnomp ?_⟩
      unfold MtSvcStep
      have h1 : (SYS_RT_SIGPROCMASK == SYS_CLONE) = false := by decide
      have h2 : (SYS_RT_SIGPROCMASK == SYS_EXIT) = false := by decide
      have h3 : (SYS_RT_SIGPROCMASK == SYS_EXIT_GROUP) = false := by decide
      have h4 : (SYS_RT_SIGPROCMASK == SYS_GETTID) = false := by decide
      have h5 : (SYS_RT_SIGPROCMASK == SYS_SET_TID_ADDRESS) = false := by decide
      have h6 : (SYS_RT_SIGPROCMASK == SYS_FUTEX) = false := by decide
      have h7 : (SYS_RT_SIGPROCMASK == SYS_TGKILL) = false := by decide
      simp only [Program.pureMem, Program.pureWithSvc, hx8, h1, h2, h3, h4, h5, h6, h7,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      exact hstep_spm
    refine mtU_sep_pure_intro_l hprog_spm ?_
    refine Iris.BI.forall_intro fun _ => Iris.BI.wand_intro ?_
    refine Iris.BI.sep_elim_left.trans ?_
    have hstep0 :
        iprop(StateInterp (ms.toThreadSingle ts) ∗
              iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P)) ⊢
          |==> iprop(StateInterp s0 ∗ (⌜False⌝ : Iris.UPred WorldUR)) := by
      refine (hstep (ms.toThreadSingle ts) hrun hpc_eq hPm hfetchState s0 hst0).trans
        (Iris.BIUpdate.mono (Iris.BI.exists_elim fun _ => ?_))
      refine (Iris.BI.and_intro Iris.BI.sep_elim_left Iris.BI.sep_elim_right).trans
        (Iris.BI.pure_elim_left fun ⟨hs0_run, _⟩ => False.elim (hnot_run hs0_run))
    have hlift0 :
        iprop(ownMtStateAuth (Extra := Extra) ms ∗ ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
              liftTidUPredFor tid P) ⊢
          iprop(ownMtStateAuth ms ∗
                liftTidUPredFor tid iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P)) := by
      refine Iris.BI.sep_mono .rfl ?_
      rw [← liftTidUPredFor_ownFrag tid (fragCodeAt pc (leBytes32 word))]
      exact liftTidUPredFor_sep_of_sep tid _ _
    have hfalse_bupd :
        iprop((ownMtStateAuth (Extra := Extra) ms ∗ ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
               liftTidUPredFor tid P) ∗
              (ownSpawnAuth (mtIsMultiThreaded ms) ∗
               (erasedTrace ∗ (∃ rem : Nat, ownTraceChanAuth tr rem)) ∗
               blockedRegsPoolU ms (ms.nextTid - 1) ∗
               (ownExclMonAuth ms ∗ exclMonAt tid r))) ⊢
          |==> (⌜False⌝ : MtIPropFor Extra) := by
      refine Iris.BI.sep_elim_left.trans (hlift0.trans ?_)
      refine (mtState_bupd_of_world_bupdFor (newMon := none) (invOthers := true) hts
        (execRtSigprocmask_dit _) (Or.inl rfl) (worldNoTpidrOwn_pure False) hstep0).trans
        (Iris.BIUpdate.mono ?_)
      exact Iris.BI.sep_elim_right.trans (liftTidUPredFor_pure tid False).mp
    simp only [laterMode_tot]
    exact hfalse_bupd.trans (Iris.BIUpdate.mono (Iris.BI.pure_elim' False.elim))
  case pos =>
  have hsh : ms.ms.shared.sharedSigPending = 0#64 := mtStateWfU_sharedSigPending hwf
  have hmono : ms.ms.shared.monoNs = none := mtStateWfU_monoNs hwf
  have hall_abrt : ∀ t tts, ms.ms.threads t = some tts → tts.status = .Running →
      (tts.sigPending &&& ~~~SIGABRT_MASK) = 0#64 := fun t tts ht htrun => by
    obtain ⟨lt, hlt⟩ := (mtStateWfU_coupled hwf).2.2.2 t tts ht htrun
    exact (hsig.2 lt tts (by simp [GhostMtState.threads, hlt])).2
  have hdeliv : ∀ sig, isDeliverableSig ms.ms ts sig = false := fun _ =>
    isDeliverableSig_eq_false_of_inv hsig hwf hts
  refine mtU_sep_pure_intro_l (mtStep_nonSpecial_progress hva hmono hge hts_ms hrun hawake hfetch hns hprog) ?_
  refine Iris.BI.forall_intro fun ms'_raw => Iris.BI.wand_intro ?_
  refine Iris.BI.sep_comm.mp.trans (mtU_sep_pure_elim_l fun hmt => ?_)
  obtain ⟨s', newMon, invOthers, preserveFb, hst_single, hms'_eq, _, hnewMon, hmem_ro⟩ :=
    mtStep_nonSpecial_inv hva hdeliv hsh hmono hall_abrt hspm_ok hts_ms hawake hfetch hns hmt
  let ms' := ms.applyThreadSingle tid ts s' newMon invOthers
  have hstep_world :
      iprop(StateInterp (ms.toThreadSingle ts) ∗
            iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P)) ⊢
        |==> iprop(StateInterp s' ∗
             (∃ nextPc : BitVec 64, ⌜s'.status = .Running ∧ s'.pc = nextPc⌝ ∗ Q nextPc)) := by
    have hraw := hstep (ms.toThreadSingle ts) hrun hpc_eq hPm hfetchState s' hst_single
    refine hraw.trans (Iris.BIUpdate.mono (Iris.BI.exists_elim fun nextPc => ?_))
    refine Iris.BI.sep_assoc.mpr.trans ?_
    refine (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans ?_
    refine Iris.BI.sep_assoc.mp.trans ?_
    exact Iris.BI.sep_mono .rfl (Iris.BI.exists_intro_trans nextPc .rfl)
  have hlift_pre :
      iprop(ownMtStateAuth (Extra := Extra) ms ∗ ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
            liftTidUPredFor tid P) ⊢
        iprop(ownMtStateAuth ms ∗
              liftTidUPredFor tid iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P)) := by
    refine Iris.BI.sep_mono .rfl ?_
    rw [← liftTidUPredFor_ownFrag tid (fragCodeAt pc (leBytes32 word))]
    exact liftTidUPredFor_sep_of_sep tid _ _
  have hQ_ex_tp : WorldNoTpidrOwn
      iprop(∃ nextPc : BitVec 64, ⌜s'.status = .Running ∧ s'.pc = nextPc⌝ ∗ Q nextPc) :=
    @worldNoTpidrOwn_exists _ _ fun nextPc =>
      @worldNoTpidrOwn_sep _ _ (worldNoTpidrOwn_pure _) (hQ_tp nextPc)
  have hdit_eq : s'.dit = ts.dit :=
    step_pureMem_dit_of_isNonMtSpecialInst hfetch hns hst_single
  have hbupd_state :
      iprop(ownMtStateAuth (Extra := Extra) ms ∗ ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
            liftTidUPredFor tid P) ⊢
        |==> iprop(ownMtStateAuth ms' ∗
             (∃ nextPc : BitVec 64, ⌜s'.status = .Running ∧ s'.pc = nextPc⌝ ∗
              liftTidUPredFor tid (Q nextPc))) := by
    refine (hlift_pre.trans
      (mtState_bupd_of_world_bupdFor (newMon := newMon) (invOthers := invOthers) hts hdit_eq hnewMon hQ_ex_tp hstep_world)).trans ?_
    refine Iris.BIUpdate.mono (Iris.BI.sep_mono .rfl ?_)
    exact (liftTidUPredFor_exists tid _).mp.trans (Iris.BI.exists_elim fun nextPc =>
      (liftTidUPredFor_pure_sep tid _ _).trans (Iris.BI.exists_intro_trans nextPc .rfl))
  have hbupd_tr :
      iprop(erasedTrace (Extra := Extra) ∗ (∃ rem : Nat, ownTraceChanAuth tr rem)) ⊢
        |==> iprop((∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects Program.pureMem ms.ms os ms'_raw) rem') ∗
                   erasedTrace) := by
    have htc := traceChanStep_erased (Extra := Extra) (mtStepEffects Program.pureMem ms.ms os ms'_raw)
    rw [traceChanStep_eq] at htc
    exact (Iris.BI.sep_exists_left (PROP := MtIPropFor Extra)).mp.trans (Iris.BI.exists_elim fun rem =>
      Iris.BI.sep_comm.mp.trans (htc tr rem))
  have hbupd_excl :
      iprop(ownExclMonAuth (Extra := Extra) ms ∗ exclMonAt tid r) ⊢
        |==> iprop(ownExclMonAuth ms' ∗ exclMonAt tid none) :=
    exclMon_step_apply hmem_ro
  -- Combine all three `|==>` updates
  have hcomb_bupd : ∀ A B C D E' : MtIPropFor Extra,
      iprop((|==> A) ∗ B ∗ (|==> C) ∗ D ∗ (|==> E')) ⊢ |==> iprop(A ∗ B ∗ C ∗ D ∗ E') := fun A B C D E' => by
    have hcde : iprop((|==> C) ∗ D ∗ (|==> E')) ⊢ |==> iprop(C ∗ D ∗ E') :=
      ((Iris.BI.sep_mono .rfl Iris.bupd_frame_left).trans Iris.bupd_frame_right).trans
        ((Iris.BIUpdate.mono Iris.bupd_frame_left).trans Iris.BIUpdate.trans)
    have hbcde : iprop(B ∗ (|==> C) ∗ D ∗ (|==> E')) ⊢ |==> iprop(B ∗ C ∗ D ∗ E') :=
      (Iris.BI.sep_mono .rfl hcde).trans Iris.bupd_frame_left
    exact ((Iris.BI.sep_mono .rfl hbcde).trans Iris.bupd_frame_right).trans
      ((Iris.BIUpdate.mono Iris.bupd_frame_left).trans Iris.BIUpdate.trans)
  refine (Iris.BI.sep_mono hbupd_state
    (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono hbupd_tr (Iris.BI.sep_mono .rfl hbupd_excl)))).trans ?_
  simp only [laterMode_tot]
  refine (hcomb_bupd _ _ _ _ _).trans (Iris.BIUpdate.mono ?_ |>.trans Iris.BIUpdate.trans)
  -- Unpack `∃ nextPc, ⌜s'.status = .Running ∧ s'.pc = nextPc⌝ ∗ liftTidUPredFor tid (Q nextPc)`
  refine (Iris.BI.sep_mono (Iris.BI.sep_exists_left (PROP := MtIPropFor Extra)).mp .rfl).trans ?_
  refine (Iris.BI.sep_exists_right (PROP := MtIPropFor Extra)).mp.trans (Iris.BI.exists_elim fun nextPc => ?_)
  have hpull : ∀ A B C : MtIPropFor Extra, ∀ φ : Prop,
      iprop((A ∗ (⌜φ⌝ ∗ B)) ∗ C) ⊢ iprop(⌜φ⌝ ∗ ((A ∗ B) ∗ C)) := fun A B C φ => by
    calc iprop((A ∗ (⌜φ⌝ ∗ B)) ∗ C)
        ⊢ iprop(((A ∗ ⌜φ⌝) ∗ B) ∗ C) := Iris.BI.sep_mono Iris.BI.sep_assoc.mpr .rfl
      _ ⊢ iprop(((⌜φ⌝ ∗ A) ∗ B) ∗ C) := Iris.BI.sep_mono (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl) .rfl
      _ ⊢ iprop((⌜φ⌝ ∗ (A ∗ B)) ∗ C) := Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl
      _ ⊢ iprop(⌜φ⌝ ∗ ((A ∗ B) ∗ C)) := Iris.BI.sep_assoc.mp
  refine (hpull _ _ _ _).trans (mtU_sep_pure_elim_l fun ⟨hst', hpc'⟩ => ?_)
  have hge' : ms'.shared.groupExit = none := by
    dsimp only [ms', GhostMtState.shared, GhostMtState.applyThreadSingle, MtState.applyThreadSingle]
    simp [hst', hge]
  have hwf' : MtStateWfU ms' :=
    mtStateWfU_applyThreadSingle hwf hts hrun (fun _ => Or.inl hst') (fun _ _ _ => trivial) (fun _ _ => hst')
  have hts' : ∃ ts', ms'.threads tid = some ts' ∧ ts'.status = .Running ∧
      ts'.pc = nextPc ∧ ts'.futexWait = none := by
    refine ⟨{ regs := s'.regs, vregs := s'.vregs, sp := s'.sp, pc := s'.pc, pstate := s'.pstate,
              tpidrEl0 := s'.tpidrEl0, fpsr := s'.fpsr, fpcr := s'.fpcr, tbi0 := s'.tbi0, dit := s'.dit, exclFails := s'.exclFails,
              sve := s'.sve, exclMon := newMon, status := s'.status,
              sigAltStack := s'.os.sigAltStack, sigMask := s'.os.sigMask, sigPending := s'.os.sigPending,
              clearChildTid := ts.clearChildTid, futexWait := none,
              sigTrampolineDepth := ts.sigTrampolineDepth }, ?_, hst', hpc', rfl⟩
    exact GhostMtState.threads_applyThreadSingle_self ms tid ts s' newMon invOthers
  obtain ⟨ts', hts'_eq, hts'_run, hts'_pc, hts'_fw⟩ := hts'
  let msF : GhostMtState := if preserveFb then ms'.setThread tid { ts' with futexBitset := ts.futexBitset, futexPrivate := ts.futexPrivate } else ms'
  have hmsF_false : preserveFb = false → msF = ms' := fun h => by simp [msF, h]
  have hmsF_true : preserveFb = true → msF = ms'.setThread tid { ts' with futexBitset := ts.futexBitset, futexPrivate := ts.futexPrivate } := fun h => by
    simp [msF, h]
  have hmsF_ms : msF.ms = ms'_raw := by
    rw [hms'_eq]
    cases hfb : preserveFb
    · rw [hmsF_false hfb]
      dsimp only [ms', GhostMtState.applyThreadSingle, Bool.false_eq_true, ↓reduceIte]; simp [hos]
    · rw [hmsF_true hfb]
      dsimp only [↓reduceIte, GhostMtState.setThread]
      have hos' : ms'.osTid tid = some os := by
        dsimp only [ms', GhostMtState.osTid, GhostMtState.applyThreadSingle]
        cases invOthers <;> simp [GhostMtState.invalidateOtherLMonitors, hl]
      rw [hos']; dsimp only [Option.getD]
      have hms'_eq_raw : ms'.ms = ms.ms.applyThreadSingle os ts s' newMon invOthers := by
        simp [ms', GhostMtState.applyThreadSingle, hos]
      rw [hms'_eq_raw]
      unfold MtState.setThread mtSetThreadFutexBitset
      congr 1; funext t
      by_cases ht : (t == os) = true
      · simp only [ht, ↓reduceIte]
        have ht_eq : t = os := beq_iff_eq.mp ht
        rw [ht_eq]
        have hself : (ms.ms.applyThreadSingle os ts s' newMon invOthers).threads os = some ts' := by
          have h1 := GhostMtState.threads_applyThreadSingle_self ms tid ts s' newMon invOthers
          rw [hts'_eq] at h1; cases h1
          unfold MtState.applyThreadSingle; cases invOthers <;> simp [MtState.invalidateOtherMonitors]
        simp [hself]
      · simp only [ht, Bool.false_eq_true, ↓reduceIte]
  have hmsF_step : GhostMtStepRel ms msF tid := by
    cases hfb : preserveFb
    · rw [hmsF_false hfb]; exact ghostMtStepRel_applyThreadSingle ms tid ts s' newMon invOthers
    · rw [hmsF_true hfb]
      have hbase := ghostMtStepRel_applyThreadSingle ms tid ts s' newMon invOthers
      refine ⟨hbase.1, fun t hne hlt => ?_⟩
      rw [GhostMtState.threads_setThread, beq_false_of_ne hne]; exact hbase.2 t hne hlt
  have hgeF : msF.shared.groupExit = none := by
    cases hfb : preserveFb
    · rw [hmsF_false hfb]; exact hge'
    · rw [hmsF_true hfb]; exact hge'
  have hwfF : MtStateWfU msF := by
    cases hfb : preserveFb
    · rw [hmsF_false hfb]; exact hwf'
    · rw [hmsF_true hfb]
      exact mtStateWfU_setThread hwf' hts'_eq hts'_run hts'_fw
        (fun hnem => hwf'.2.2.2.2.1 tid ts' hnem hts'_eq) (fun _ _ => hts'_run)
        (hwf'.2.2.2.2.2.2.2.2.1 tid ts' hts'_eq)
  have hprocF : msF.procStatus = .Running := by
    simp [GhostMtState.procStatus, MtState.procStatus, SharedLinuxState.procStatus, hgeF]
  have hnextTidF : msF.nextTid = ms.nextTid := by
    cases hfb : preserveFb
    · rw [hmsF_false hfb]; rfl
    · rw [hmsF_true hfb]; rfl
  have hmultiF : mtIsMultiThreaded msF = mtIsMultiThreaded ms := by
    cases hfb : preserveFb
    · rw [hmsF_false hfb]; rfl
    · rw [hmsF_true hfb]; rfl
  have htn : threadNextU msF tid = .runnable nextPc := by
    cases hfb : preserveFb
    · rw [hmsF_false hfb, threadNextU_eq, hge', hts'_eq]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hts'_run, hts'_pc, hts'_fw]; rfl
    · rw [hmsF_true hfb, threadNextU_eq]
      have hge1 : (ms'.setThread tid { ts' with futexBitset := ts.futexBitset, futexPrivate := ts.futexPrivate }).shared.groupExit = none := hge'
      have hth : (ms'.setThread tid { ts' with futexBitset := ts.futexBitset, futexPrivate := ts.futexPrivate }).threads tid =
          some { ts' with futexBitset := ts.futexBitset, futexPrivate := ts.futexPrivate } := by
        rw [GhostMtState.threads_setThread]; simp
      rw [hge1, hth]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hts'_run, hts'_pc, hts'_fw]; rfl
  have hbp : blockedRegsPoolU (Extra := Extra) msF (msF.nextTid - 1) =
      blockedRegsPoolU ms (ms.nextTid - 1) := by
    rw [hnextTidF]
    cases hfb : preserveFb
    · rw [hmsF_false hfb]; exact blockedRegsPoolU_applyThreadSingle hts hawake
    · rw [hmsF_true hfb]
      exact Eq.trans
        (blockedRegsPoolU_congr fun t _ _ => by
          rw [blockedRegOfThreadU_eq, blockedRegOfThreadU_eq, GhostMtState.threads_setThread]
          by_cases ht : (t == tid) = true
          · have hteq : t = tid := beq_iff_eq.mp ht
            rw [hteq, hts'_eq]
            simp only [beq_self_eq_true, ↓reduceIte, hts'_fw, Option.isSome_none, Bool.and_false, Bool.false_eq_true]
          · simp only [ht, Bool.false_eq_true, ↓reduceIte]; rfl)
        (blockedRegsPoolU_applyThreadSingle hts hawake)
  have hwok : (iprop(emp) : MtIPropFor Extra) ⊢ wokenRegsPoolU ms msF tid (ms.nextTid - 1) := by
    cases hfb : preserveFb
    · rw [hmsF_false hfb]; exact wokenRegsPoolU_applyThreadSingle
    · rw [hmsF_true hfb]
      refine wokenRegsPoolU_trivial fun t _ _ hne => ?_
      simp only [wokenRegOfThreadU_eq, hne, ↓reduceIte, GhostMtState.threads_setThread,
        beq_false_of_ne hne, Bool.false_eq_true, ms',
        GhostMtState.threads_applyThreadSingle_ne ms tid ts s' newMon invOthers hne]
      cases hprev : ms.threads t with
      | none => simp
      | some ts0 =>
        cases invOthers with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases ts0.futexWait <;> simp
        | true =>
          have hfw_inv : (ThreadState.invalidateExclMonIfChanged ms.shared.mem s'.mem ts0).futexWait = ts0.futexWait := by
            unfold ThreadState.invalidateExclMonIfChanged
            cases ts0.exclMon with
            | none => rfl
            | some _ => split <;> rfl
          simp only [↓reduceIte, Option.map_some, hfw_inv]
          cases ts0.futexWait <;> simp
  have hite : (if msF.nextTid > ms.nextTid then threadContU .tot childWp msF ms.nextTid ⊤
      else iprop(emp)) = iprop(emp) := by
    rw [hnextTidF]; simp
  have hbupd_msF : ownMtStateAuth (Extra := Extra) ms' ⊢ |==> ownMtStateAuth msF := by
    cases hfb : preserveFb
    · rw [hmsF_false hfb]; exact Iris.BIUpdate.intro
    · rw [hmsF_true hfb]; exact ownMtStateAuth_setThread_futexBitset hts'_eq
  have hbupd_emF : ownExclMonAuth (Extra := Extra) ms' ⊢ |==> ownExclMonAuth msF := by
    cases hfb : preserveFb
    · rw [hmsF_false hfb]; exact Iris.BIUpdate.intro
    · rw [hmsF_true hfb]
      exact exclMon_step_ro rfl (Nat.le_refl _) (fun t ts0 ht0 => by
        rw [GhostMtState.threads_setThread] at ht0
        by_cases ht : (t == tid) = true
        · have hteq : t = tid := beq_iff_eq.mp ht
          subst hteq; simp only [ht, ↓reduceIte, Option.some.injEq] at ht0
          subst ht0; exact Or.inr ⟨ts', hts'_eq, rfl⟩
        · simp only [ht, Bool.false_eq_true, ↓reduceIte] at ht0
          exact Or.inr ⟨ts0, ht0, rfl⟩)
  have hlift_msF :
      iprop((ownMtStateAuth (Extra := Extra) ms' ∗ liftTidUPredFor tid (Q nextPc)) ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗
            ((∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects Program.pureMem ms.ms os ms'_raw) rem') ∗
             erasedTrace) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗
            (ownExclMonAuth ms' ∗ exclMonAt tid none)) ⊢
        |==> iprop((ownMtStateAuth (Extra := Extra) msF ∗ liftTidUPredFor tid (Q nextPc)) ∗
                   ownSpawnAuth (mtIsMultiThreaded ms) ∗
                   ((∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects Program.pureMem ms.ms os ms'_raw) rem') ∗
                    erasedTrace) ∗
                   blockedRegsPoolU ms (ms.nextTid - 1) ∗
                   (ownExclMonAuth msF ∗ exclMonAt tid none)) := by
    have h1 : iprop(ownMtStateAuth (Extra := Extra) ms' ∗ liftTidUPredFor tid (Q nextPc)) ⊢
        |==> iprop(ownMtStateAuth msF ∗ liftTidUPredFor tid (Q nextPc)) :=
      (Iris.BI.sep_mono hbupd_msF .rfl).trans Iris.bupd_frame_right
    have h2 : iprop(ownExclMonAuth (Extra := Extra) ms' ∗ exclMonAt tid none) ⊢
        |==> iprop(ownExclMonAuth msF ∗ exclMonAt tid none) :=
      (Iris.BI.sep_mono hbupd_emF .rfl).trans Iris.bupd_frame_right
    refine (Iris.BI.sep_mono h1 (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl h2)))).trans ?_
    have hpullR : ∀ A B C D E' : MtIPropFor Extra,
        iprop((|==> A) ∗ B ∗ C ∗ D ∗ (|==> E')) ⊢ |==> iprop(A ∗ B ∗ C ∗ D ∗ E') := fun A B C D E' => by
      have hde : iprop(D ∗ |==> E') ⊢ |==> iprop(D ∗ E') := Iris.bupd_frame_left
      have hcde : iprop(C ∗ D ∗ |==> E') ⊢ |==> iprop(C ∗ D ∗ E') :=
        (Iris.BI.sep_mono .rfl hde).trans Iris.bupd_frame_left
      have hbcde : iprop(B ∗ C ∗ D ∗ |==> E') ⊢ |==> iprop(B ∗ C ∗ D ∗ E') :=
        (Iris.BI.sep_mono .rfl hcde).trans Iris.bupd_frame_left
      exact ((Iris.BI.sep_mono .rfl hbcde).trans Iris.bupd_frame_right).trans
        ((Iris.BIUpdate.mono Iris.bupd_frame_left).trans Iris.BIUpdate.trans)
    exact hpullR _ _ _ _ _
  refine hlift_msF.trans (Iris.BIUpdate.mono ?_)
  refine Iris.BI.exists_intro_trans msF ?_
  refine mtU_sep_pure_intro_l ⟨hmsF_ms, hmsF_step⟩ ?_
  change _ ⊢ iprop(MtStateInterpStop Program.pureMem stop msF (tr ++ mtStepEffects Program.pureMem ms.ms os ms'_raw) ∗
    (∃ nextPc, ⌜threadNextU msF tid = ThreadNextU.runnable nextPc⌝ ∗ exclMonAt tid none ∗ liftTidUPredFor tid (Q nextPc)) ∗
    wokenRegsPoolU ms msF tid (ms.nextTid - 1) ∗
    (if msF.nextTid > ms.nextTid then threadContU .tot childWp msF ms.nextTid ⊤ else iprop(emp)))
  rw [htn, hite]
  -- Assemble `MtStateInterpStop ∗ Post ∗ wokenRegsPoolU ∗ emp`
  have hpack :
      iprop((ownMtStateAuth (Extra := Extra) msF ∗ liftTidUPredFor tid (Q nextPc)) ∗
            ownSpawnAuth (mtIsMultiThreaded ms) ∗
            ((∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects Program.pureMem ms.ms os ms'_raw) rem') ∗
             erasedTrace) ∗
            blockedRegsPoolU ms (ms.nextTid - 1) ∗
            (ownExclMonAuth msF ∗ exclMonAt tid none)) ⊢
        iprop((ownMtStateAuth msF ∗ ownSpawnAuth (mtIsMultiThreaded msF) ∗
               (∃ rem' : Nat, ownTraceChanAuth (tr ++ mtStepEffects Program.pureMem ms.ms os ms'_raw) rem') ∗
               (if msF.shared.groupExit.isNone then blockedRegsPoolU msF (msF.nextTid - 1) else iprop(emp)) ∗
               (if msF.shared.groupExit.isNone then ownExclMonAuth msF else iprop(emp))) ∗
              (exclMonAt tid none ∗ liftTidUPredFor tid (Q nextPc))) := by
    rw [hmultiF, hgeF, Option.isNone_none, hbp]
    simp only [↓reduceIte]
    have hre : ∀ A Qp S T Er B Em Ex : MtIPropFor Extra,
        iprop((A ∗ Qp) ∗ S ∗ (T ∗ Er) ∗ B ∗ (Em ∗ Ex)) ⊢
          iprop((A ∗ S ∗ T ∗ B ∗ Em) ∗ (Ex ∗ Qp)) := fun A Qp S T Er B Em Ex => by
      have hd : iprop(T ∗ Er) ⊢ T := Iris.BI.sep_elim_left
      refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono hd .rfl))).trans ?_
      calc iprop((A ∗ Qp) ∗ S ∗ T ∗ B ∗ (Em ∗ Ex))
          ⊢ iprop(A ∗ (Qp ∗ (S ∗ (T ∗ (B ∗ (Em ∗ Ex)))))) := Iris.BI.sep_assoc.mp
        _ ⊢ iprop(A ∗ (S ∗ (Qp ∗ (T ∗ (B ∗ (Em ∗ Ex)))))) :=
              Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp))
        _ ⊢ iprop(A ∗ (S ∗ (T ∗ (Qp ∗ (B ∗ (Em ∗ Ex)))))) :=
              Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp)))
        _ ⊢ iprop(A ∗ (S ∗ (T ∗ (B ∗ (Qp ∗ (Em ∗ Ex)))))) :=
              Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp))))
        _ ⊢ iprop(A ∗ (S ∗ (T ∗ (B ∗ (Em ∗ (Ex ∗ Qp)))))) :=
              Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
                (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans
                  (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp)))))))
        _ ⊢ iprop((A ∗ S ∗ T ∗ B ∗ Em) ∗ (Ex ∗ Qp)) := by
              refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr))).trans ?_
              refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr)).trans ?_
              refine (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr).trans Iris.BI.sep_assoc.mpr
    exact hre _ _ _ _ _ _ _ _
  refine hpack.trans ?_
  refine Iris.BI.sep_mono (mtStateInterpStop_intro hwfF (Or.inl hprocF)) ?_
  refine Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono ?_ ?_)
  · exact Iris.BI.exists_intro_trans nextPc (mtU_sep_pure_intro_l rfl .rfl)
  · exact Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono hwok .rfl)

theorem wpOneStepModeStop_of_world_step_tot {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {childWp : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {word : BitVec 32} {inst : Instr} {r : ExclRes}
    {P : Iris.UPred WorldUR} {Q : BitVec 64 → Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hns_of_P : ∀ ms ts,
      ms.threads tid = some ts → ts.status = .Running → ts.pc = pc →
      iprop(ownMtStateAuth (Extra := Extra) ms ∗
            ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
            liftTidUPredFor tid P) ⊢
        ⌜IsNonMtSpecialInst inst (ms.toThreadSingle ts) ∧
         (∃ s', Step Program.pureMem (ms.toThreadSingle ts) s')⌝)
    (hstep : ∀ s : State, s.status = .Running → s.pc = pc →
      Program.pureMem.fetchState s = some inst →
      ∀ s' : State, Step Program.pureMem s s' →
      iprop(StateInterp s ∗ iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P)) ⊢
        |==> iprop(∃ nextPc : BitVec 64, ⌜s'.status = .Running ∧ s'.pc = nextPc⌝ ∗
              StateInterp s' ∗ Q nextPc))
    (hQ_tp : ∀ nextPc, WorldNoTpidrOwn (Q nextPc)) :
    iprop(erasedTrace (Extra := Extra) ∗ exclMonAt tid r ∗
          ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗ liftTidUPredFor tid P) ⊢
      wpOneStepModeStop (Extra := Extra) .tot Program.pureMem stop childWp tid E pc
        (fun tn => iprop(∃ nextPc : BitVec 64, ⌜tn = .runnable nextPc⌝ ∗
                         exclMonAt tid none ∗ liftTidUPredFor tid (Q nextPc))) :=
  (wpOneStepModeStopMem_of_world_step_tot (Pmem := fun _ => True) halign hdec
    (fun ms ts hts hrun hpc _ => hns_of_P ms ts hts hrun hpc)
    (fun s hrun hpc _ => hstep s hrun hpc) hQ_tp).trans wpOneStepModeStopMem_true_to_base

/-- Step `mtWpMem` by one non-MT-special world transition assuming `Pmem s.mem`. -/
theorem mtWpMem_of_world_step {onExit : ProcessOutcome → Prop} {tid : Tid} {pc : BitVec 64}
    {word : BitVec 32} {inst : Instr} {Pmem : Memory → Prop}
    {P : Iris.UPred WorldUR} {Q : BitVec 64 → Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hns_of_P : ∀ ms ts,
      ms.threads tid = some ts → ts.status = .Running → ts.pc = pc → Pmem ms.shared.mem →
      iprop(ownMtStateAuth (Extra := DefaultExtra) ms ∗
            ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
            liftTidUPredFor tid P) ⊢
        ⌜IsNonMtSpecialInst inst (ms.toThreadSingle ts) ∧
         (∃ s', Step Program.pureMem (ms.toThreadSingle ts) s')⌝)
    (hstep : ∀ s : State, s.status = .Running → s.pc = pc → Pmem s.mem →
      Program.pureMem.fetchState s = some inst →
      ∀ s' : State, Step Program.pureMem s s' →
      iprop(StateInterp s ∗ iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P)) ⊢
        |==> iprop(∃ nextPc : BitVec 64, ⌜s'.status = .Running ∧ s'.pc = nextPc⌝ ∗
              StateInterp s' ∗ Q nextPc))
    (hQ_tp : ∀ nextPc, WorldNoTpidrOwn (Q nextPc)) :
    iprop((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗ liftTidUPredFor tid P) ∗
          (∀ nextPc, liftTidUPredFor tid (Q nextPc) -∗ mtWp onExit tid ⊤ nextPc)) ⊢
      mtWpMem onExit tid pc Pmem := by
  unfold mtWpMem
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  refine (Iris.BI.sep_exists_left (PROP := MtIProp)).mp.trans (Iris.BI.exists_elim fun r => ?_)
  have hdup : erasedTrace (Extra := DefaultExtra) ⊢ iprop(erasedTrace ∗ erasedTrace) :=
    Iris.BI.persistent_sep_dup_mp
  have hprep :
      Iris.BI.BIBase.Entails (PROP := MtIProp)
        iprop((((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗ liftTidUPredFor tid P) ∗
                (∀ nextPc, liftTidUPredFor tid (Q nextPc) -∗ mtWp onExit tid ⊤ nextPc)) ∗
               erasedTrace) ∗ exclMonAt tid r)
        iprop((erasedTrace ∗ exclMonAt tid r ∗
               ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗ liftTidUPredFor tid P) ∗
              ((∀ nextPc, liftTidUPredFor tid (Q nextPc) -∗ mtWp onExit tid ⊤ nextPc) ∗ erasedTrace)) := by
    refine (Iris.BI.sep_mono (Iris.BI.sep_mono .rfl hdup) .rfl).trans ?_
    have hperm : ∀ A B K E1 E2 Ex : MtIProp,
        iprop((((A ∗ B) ∗ K) ∗ (E1 ∗ E2)) ∗ Ex) ⊢ iprop((E1 ∗ Ex ∗ A ∗ B) ∗ (K ∗ E2)) :=
      fun A B K E1 E2 Ex => by
        calc iprop((((A ∗ B) ∗ K) ∗ (E1 ∗ E2)) ∗ Ex)
            ⊢ iprop(((A ∗ B) ∗ K) ∗ ((E1 ∗ E2) ∗ Ex)) := Iris.BI.sep_assoc.mp
          _ ⊢ iprop(((A ∗ B) ∗ K) ∗ ((E1 ∗ Ex) ∗ E2)) :=
                Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp).trans Iris.BI.sep_assoc.mpr))
          _ ⊢ iprop(((E1 ∗ Ex) ∗ E2) ∗ ((A ∗ B) ∗ K)) := Iris.BI.sep_comm.mp
          _ ⊢ iprop((E1 ∗ Ex) ∗ (E2 ∗ ((A ∗ B) ∗ K))) := Iris.BI.sep_assoc.mp
          _ ⊢ iprop((E1 ∗ Ex) ∗ ((A ∗ B) ∗ (K ∗ E2))) :=
                Iris.BI.sep_mono .rfl (Iris.BI.sep_comm.mp.trans Iris.BI.sep_assoc.mp)
          _ ⊢ iprop(((E1 ∗ Ex) ∗ (A ∗ B)) ∗ (K ∗ E2)) := Iris.BI.sep_assoc.mpr
          _ ⊢ iprop((E1 ∗ Ex ∗ A ∗ B) ∗ (K ∗ E2)) := Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl
    exact hperm _ _ _ _ _ _
  refine hprep.trans ?_
  refine (Iris.BI.sep_mono ((wpOneStepModeStopMem_of_world_step_tot (Extra := DefaultExtra)
    (stop := termStop (exitedOnly onExit))
    (childWp := wpStop (Extra := DefaultExtra) Program.pureMem (termStop (exitedOnly onExit)))
    (E := ⊤) (Pmem := Pmem) halign hdec hns_of_P hstep hQ_tp).trans wpOneStepModeStopMem_tot_to_div) .rfl).trans ?_
  refine wpOneStepModeStopMem_frame_r.trans (wpOneStepModeStopMem_mono fun tn => ?_)
  refine (Iris.BI.sep_exists_right (PROP := MtIProp)).mp.trans (Iris.BI.exists_elim fun nextPc => ?_)
  refine Iris.BI.sep_assoc.mp.trans (mtU_sep_pure_elim_l fun htn => ?_)
  subst htn
  rw [threadContOf_runnable]
  have hfeed :
      Iris.BI.BIBase.Entails (PROP := MtIProp)
        iprop((exclMonAt tid none ∗ liftTidUPredFor tid (Q nextPc)) ∗
              ((∀ nextPc, liftTidUPredFor tid (Q nextPc) -∗ mtWp onExit tid ⊤ nextPc) ∗ erasedTrace))
        iprop(mtWp onExit tid ⊤ nextPc ∗ erasedTrace ∗ (∃ r' : ExclRes, exclMonAt tid r')) := by
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono (Iris.BI.forall_elim (PROP := MtIProp) nextPc) .rfl)).trans ?_
    have hperm : ∀ X Qp W Er : MtIProp,
        iprop((X ∗ Qp) ∗ (W ∗ Er)) ⊢ iprop((W ∗ Qp) ∗ (Er ∗ X)) := fun X Qp W Er => by
      calc iprop((X ∗ Qp) ∗ (W ∗ Er))
          ⊢ iprop((W ∗ Er) ∗ (X ∗ Qp)) := Iris.BI.sep_comm.mp
        _ ⊢ iprop(W ∗ (Er ∗ (X ∗ Qp))) := Iris.BI.sep_assoc.mp
        _ ⊢ iprop(W ∗ ((Er ∗ X) ∗ Qp)) := Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr
        _ ⊢ iprop(W ∗ (Qp ∗ (Er ∗ X))) := Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp
        _ ⊢ iprop((W ∗ Qp) ∗ (Er ∗ X)) := Iris.BI.sep_assoc.mpr
    exact (hperm _ _ _ _).trans (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl)
      (Iris.BI.sep_mono .rfl (Iris.BI.exists_intro none)))
  refine hfeed.trans ?_
  unfold mtWp
  exact Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl))

/-- `{Extra}`-polymorphic, `WpMode`-polymorphic single-thread-to-multi-thread step lifter into
    `MtWpUnified.wpOneStepModeStop` (supports both `.tot` and `.div`). -/
theorem wpOneStepModeStop_of_world_step {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {stop : MtState → List Arm64.Effect → Prop} {childWp : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {word : BitVec 32} {inst : Instr} {r : ExclRes}
    {P : Iris.UPred WorldUR} {Q : BitVec 64 → Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hns_of_P : ∀ ms ts,
      ms.threads tid = some ts → ts.status = .Running → ts.pc = pc →
      iprop(ownMtStateAuth (Extra := Extra) ms ∗
            ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
            liftTidUPredFor tid P) ⊢
        ⌜IsNonMtSpecialInst inst (ms.toThreadSingle ts) ∧
         (∃ s', Step Program.pureMem (ms.toThreadSingle ts) s')⌝)
    (hstep : ∀ s : State, s.status = .Running → s.pc = pc →
      Program.pureMem.fetchState s = some inst →
      ∀ s' : State, Step Program.pureMem s s' →
      iprop(StateInterp s ∗ iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P)) ⊢
        |==> iprop(∃ nextPc : BitVec 64, ⌜s'.status = .Running ∧ s'.pc = nextPc⌝ ∗
              StateInterp s' ∗ Q nextPc))
    (hQ_tp : ∀ nextPc, WorldNoTpidrOwn (Q nextPc)) :
    iprop(erasedTrace (Extra := Extra) ∗ exclMonAt tid r ∗
          ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗ liftTidUPredFor tid P) ⊢
      wpOneStepModeStop (Extra := Extra) m Program.pureMem stop childWp tid E pc
        (fun tn => iprop(∃ nextPc : BitVec 64, ⌜tn = .runnable nextPc⌝ ∗
                         exclMonAt tid none ∗ liftTidUPredFor tid (Q nextPc))) :=
  (wpOneStepModeStop_of_world_step_tot halign hdec hns_of_P hstep hQ_tp).trans
    wpOneStepModeStop_tot_to_mode

/-- `{Extra}`-polymorphic `.div` single-thread-to-multi-thread step lifter minting one later
    credit `£ 1` directly into the postcondition via `wpOneStepModeStop_tot_to_div_lc`! -/
theorem wpOneStepModeStop_of_world_step_div_lc {Extra : Nat → Iris.GFunctor}
    {stop : MtState → List Arm64.Effect → Prop} {childWp : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {word : BitVec 32} {inst : Instr} {r : ExclRes}
    {P : Iris.UPred WorldUR} {Q : BitVec 64 → Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hns_of_P : ∀ ms ts,
      ms.threads tid = some ts → ts.status = .Running → ts.pc = pc →
      iprop(ownMtStateAuth (Extra := Extra) ms ∗
            ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
            liftTidUPredFor tid P) ⊢
        ⌜IsNonMtSpecialInst inst (ms.toThreadSingle ts) ∧
         (∃ s', Step Program.pureMem (ms.toThreadSingle ts) s')⌝)
    (hstep : ∀ s : State, s.status = .Running → s.pc = pc →
      Program.pureMem.fetchState s = some inst →
      ∀ s' : State, Step Program.pureMem s s' →
      iprop(StateInterp s ∗ iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P)) ⊢
        |==> iprop(∃ nextPc : BitVec 64, ⌜s'.status = .Running ∧ s'.pc = nextPc⌝ ∗
              StateInterp s' ∗ Q nextPc))
    (hQ_tp : ∀ nextPc, WorldNoTpidrOwn (Q nextPc)) :
    iprop(erasedTrace (Extra := Extra) ∗ exclMonAt tid r ∗
          ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗ liftTidUPredFor tid P) ⊢
      wpOneStepModeStop (Extra := Extra) .div Program.pureMem stop childWp tid E pc
        (fun tn => iprop((£ 1 : MtIPropFor Extra) ∗
                         ∃ nextPc : BitVec 64, ⌜tn = .runnable nextPc⌝ ∗
                         exclMonAt tid none ∗ liftTidUPredFor tid (Q nextPc))) := by
  refine Iris.BI.Entails.trans ?_ wpOneStepModeStop_tot_to_div_lc
  refine (wpOneStepModeStop_of_world_step_tot (stop := stop) (childWp := childWp) (E := E)
    halign hdec hns_of_P hstep hQ_tp).trans ?_
  exact wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun _ => Iris.BI.wand_intro Iris.BI.sep_comm.mp

/-- Single-step lifter into `wpOneStep` minting one later credit `£ 1` in the postcondition. -/
theorem wpOneStep_of_world_step_lc {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {word : BitVec 32} {inst : Instr}
    {P : Iris.UPred WorldUR} {Q : BitVec 64 → Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hns_of_P : ∀ ms ts,
      ms.threads tid = some ts → ts.status = .Running → ts.pc = pc →
      (iprop(ownMtStateAuth ms ∗ ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
            liftTidUPred tid P) : MtIProp) ⊢
        ⌜IsNonMtSpecialInst inst (ms.toThreadSingle ts) ∧
         (∃ s', Step Program.pureMem (ms.toThreadSingle ts) s')⌝)
    (hstep : ∀ s : State, s.status = .Running → s.pc = pc →
      Program.pureMem.fetchState s = some inst →
      ∀ s' : State, Step Program.pureMem s s' →
      iprop(StateInterp s ∗ iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P)) ⊢
        |==> iprop(∃ nextPc : BitVec 64, ⌜s'.status = .Running ∧ s'.pc = nextPc⌝ ∗
              StateInterp s' ∗ Q nextPc))
    (hQ_tp : ∀ nextPc, WorldNoTpidrOwn (Q nextPc)) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗ liftTidUPred tid P) ⊢
      wpOneStep onExit tid E pc
        (fun opc => iprop((£ 1 : MtIProp) ∗ ∃ nextPc : BitVec 64, ⌜opc = some nextPc⌝ ∗ liftTidUPred tid (Q nextPc))) := by
  unfold wpOneStep wpOneStepMt
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  refine (Iris.BI.sep_exists_left (PROP := MtIProp)).mp.trans (Iris.BI.exists_elim fun r => ?_)
  have hre :
      (iprop(((ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗ liftTidUPred tid P) ∗ erasedTrace) ∗
            exclMonAt tid r) : MtIProp) ⊢
        iprop(erasedTrace ∗ exclMonAt tid r ∗
              ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗ liftTidUPred tid P) := by
    refine (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans ?_
    exact Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp)
  refine hre.trans ((wpOneStepModeStop_of_world_step_div_lc
    (stop := termStop (exitedOnly onExit))
    (childWp := wpStop (Extra := DefaultExtra) Program.pureMem (termStop (exitedOnly onExit)))
    (E := E) halign hdec hns_of_P hstep hQ_tp).trans ?_)
  refine wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn => ?_
  refine (Iris.BI.sep_exists_left (PROP := MtIProp)).mp.trans (Iris.BI.exists_elim fun nextPc => ?_)
  refine (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp)).trans ?_
  refine mt_sep_pure_elim_l fun htn => ?_
  subst htn
  -- Goal: `(£ 1 ∗ (exclMonAt tid none ∗ liftTidUPred tid (Q nextPc))) ⊢ (∃ r', exclMonAt tid r') ∗ (£ 1 ∗ ∃ np, ⌜some nextPc = some np⌝ ∗ liftTidUPred tid (Q np))`
  refine (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp)).trans ?_
  exact Iris.BI.sep_mono (Iris.BI.exists_intro none)
    (Iris.BI.sep_mono .rfl (Iris.BI.exists_intro_trans nextPc (mt_sep_pure_intro_l rfl .rfl)))

/-- Backward-compatible single-step lifter into `wpOneStep` (discarding the minted `£ 1`). -/
theorem wpOneStep_of_world_step {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {word : BitVec 32} {inst : Instr}
    {P : Iris.UPred WorldUR} {Q : BitVec 64 → Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hns_of_P : ∀ ms ts,
      ms.threads tid = some ts → ts.status = .Running → ts.pc = pc →
      (iprop(ownMtStateAuth ms ∗ ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗
            liftTidUPred tid P) : MtIProp) ⊢
        ⌜IsNonMtSpecialInst inst (ms.toThreadSingle ts) ∧
         (∃ s', Step Program.pureMem (ms.toThreadSingle ts) s')⌝)
    (hstep : ∀ s : State, s.status = .Running → s.pc = pc →
      Program.pureMem.fetchState s = some inst →
      ∀ s' : State, Step Program.pureMem s s' →
      iprop(StateInterp s ∗ iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P)) ⊢
        |==> iprop(∃ nextPc : BitVec 64, ⌜s'.status = .Running ∧ s'.pc = nextPc⌝ ∗
              StateInterp s' ∗ Q nextPc))
    (hQ_tp : ∀ nextPc, WorldNoTpidrOwn (Q nextPc)) :
    iprop(ownMtFrag (atTid tid (fragCodeAt pc (leBytes32 word))) ∗ liftTidUPred tid P) ⊢
      wpOneStep onExit tid E pc
        (fun opc => iprop(∃ nextPc : BitVec 64, ⌜opc = some nextPc⌝ ∗ liftTidUPred tid (Q nextPc))) :=
  (wpOneStep_of_world_step_lc halign hdec hns_of_P hstep hQ_tp).trans
    (wpOneStep_mono fun _ => Iris.BI.sep_elim_right)

/-! ## 4. Unified Dual-Mode Execution Anchor (`UnifiedExecAt`) -/

/-- Re-export of single-threaded `Program.pureMem` progress for downstream `MtSteps` without
    exposing `ProofLib.Core.Model`. -/
theorem step_pureMem_exists_of_running {s : State} (hrun : s.status = .Running) :
    ∃ s', Step Program.pureMem s s' :=
  AtomSep.step_pureMem_exists_of_running hrun

/-- Re-export of the AArch64 `SVC #0` encoding word for downstream `MtSteps` without exposing
    `ProofLib.Core.Model`. -/
abbrev svc0Word : BitVec 32 := 0xd4000001#32

theorem decode_svc0Word : Arm64.decode svc0Word = some (.system false 0#16) := rfl

theorem fetchMem_of_fragCodeAt_word {s : State} {pc : BitVec 64} {word : BitVec 32}
    {inst : Instr} {bf : MachineFrag}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hrel : MachineRelProp s (fragCodeAt pc (leBytes32 word) • bf)) :
    Program.pureMem.fetchMem s.mem pc = some inst :=
  AtomSep.fetchMem_of_fragCodeAt_word halign hdec hrel

theorem execInstPure_userVaMapped (inst : Instr) {s : State}
    (hva : UserVaMapped s.mem) :
    UserVaMapped (execInstPure inst s).mem :=
  AtomSep.execInstPure_userVaMapped inst hva

theorem machineRelProp_setMem_writeBytes_uninit {s : State} {ea : BitVec 64}
    {newBs : List (BitVec 8)} {bf : MachineFrag}
    (hrel : MachineRelProp s (fragPtsToUninit ea newBs.length • bf)) :
    MachineRelProp (s.setMem (s.mem.writeBytes ea newBs)) (fragPtsTo ea (.own 1) newBs • bf) :=
  AtomSep.machineRelProp_setMem_writeBytes_uninit hrel

theorem wrapSvcState_eq_of_preserves_frozen {s sRaw : State}
    (hmem : ∀ a, (s.mem.perm a).frozen = true → sRaw.mem.cells a = s.mem.cells a)
    (htpidr : sRaw.tpidrEl0 = s.tpidrEl0)
    (hic : ∀ a, (s.mem.perm a).frozen = true → s.icache a = .synced →
      sRaw.icache a = .synced := by intro _ _ h; exact h)
    (hcpu : sRaw.cpu = s.cpu := by rfl) :
    wrapSvcState s sRaw = { sRaw with exclMon := none } :=
  AtomSep.wrapSvcState_eq_of_preserves_frozen hmem htpidr hic hcpu

theorem machineRelProp_update_regs {s s' : State} {rb rb' : MachineRegs} {bf : MachineFrag}
    (hrb' : MachineRegs.ofState s' = rb')
    (hmem : s'.mem = s.mem)
    (htpidr : s'.tpidrEl0 = s.tpidrEl0)
    (hbrk : s'.brkStart = s.brkStart ∧ s'.brk = s.brk)
    (hphys : s'.physMemAvail = s.physMemAvail)
    (hfs : s'.fs = s.fs)
    (htrace : s'.trace = s.trace)
    (hsa : s'.sigActions = s.sigActions)
    (hsas : s'.sigAltStack = s.sigAltStack)
    (hexcl : s'.exclFails = s.exclFails)
    (hrel : MachineRelProp s (fragRegs rb • bf))
    (hsm : s'.sigMask = s.sigMask := by rfl)
    (hsp : s'.sigPending = s.sigPending := by rfl)
    (hic : ∀ a, (s.icache a).rank ≤ (s'.icache a).rank := by intro _; exact Nat.le_refl _)
    (hstk : s'.os.isStackByte = s.os.isStackByte := by rfl) :
    MachineRelProp s' (fragRegs rb' • bf) :=
  AtomSep.machineRelProp_update_regs hrb' hmem htpidr hbrk hphys hfs htrace hsa hsas hexcl hrel hsm hsp hic hstk

/-- Direct `ModelCore` spelling of `ExecAtRaw`, definitionally equal to
    `ExecAtRawCore arm64ModelArch` without exposing `ProofLib.Core.Model`. -/
abbrev ExecAtRawArm64 (onExit : ProcessOutcome → Prop) (pc : BitVec 64) :
    Iris.UPred WorldUR :=
  iprop((∀ (box : DiscreteVal (StopPredMonCore State)) (horizon : Option Nat)
      (tr : List State) (mon : Bool) (s : State),
    ⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s⌝ -∗
    StateInterpTraceHMonCore arm64LinuxCpuView RegWidth box.val horizon tr mon s -∗
    |==> ⌜SafeRunTraceMonCore (fun s : State => s.status) (fun s : State => s.os)
            (Step Program.pureMem) (arm64ExclMonReady Program.pureMem)
            (arm64ExclMonNext Program.pureMem) onExit
            (addHorizonMonCore box.val horizon) mon tr s⌝) ∧
    ((∀ (oomBox : DiscreteVal (Bool → State → Prop))
        (dmBox : DiscreteVal (BitVec 64 → Option DataCellUR)) (mon : Bool) (s : State),
      ⌜s.status = .Running ∧ s.pc = pc⌝ -∗
      StateInterpOomMonCore arm64LinuxCpuView RegWidth true mon s -∗
      (StopTraceInterpOomMonCore arm64LinuxCpuView RegWidth oomBox.val dmBox.val ∗
        ownFragCore arm64LinuxCpuView RegWidth (fragDataMemCore dmBox.val)) -∗
      |==> ⌜SafeRunOomInvOrMonCore (fun s : State => s.status) (fun s : State => s.os)
              (Step Program.pureMem) (arm64ExclMonReady Program.pureMem)
              (arm64ExclMonNext Program.pureMem) onExit oomBox.val
              (fun s_pre => DataMemRel s_pre.mem dmBox.val) mon s⌝) ∧
     (∀ (box : DiscreteVal (StopPredMonCore State)) (horizon : Option Nat)
        (tr : List State) (mon : Bool) (s : State),
      ⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s⌝ -∗
      StateInterpTraceHOomMonCore arm64LinuxCpuView RegWidth box.val horizon tr mon s -∗
      |==> ⌜SafeRunTraceOomMonCore (fun s : State => s.status) (fun s : State => s.os)
              (Step Program.pureMem) (arm64ExclMonReady Program.pureMem)
              (arm64ExclMonNext Program.pureMem) onExit
              (addHorizonMonCore (oomRelaxStopMonCore (fun s : State => s.status) (fun s : State => s.os)
                (Step Program.pureMem) (arm64ExclMonReady Program.pureMem)
                (arm64ExclMonNext Program.pureMem) onExit box.val) horizon) mon tr s⌝)))

/-- Single-threaded total-correctness execution anchor lifted into `MtIProp`. -/
def SingleExecAt (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (tid : Tid) : MtIProp :=
  iprop(⌜tid = mainTid⌝ -∗ liftTidUPred mainTid (ExecAtRawArm64 onExit pc))

/-- Multi-threaded concurrent Iris execution anchor at thread `tid` and program counter `pc`. -/
def MtExecAt (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (tid : Tid) : MtIProp :=
  mtWp onExit tid ⊤ pc

/-- Unified dual-mode execution anchor powering `AtomSep.ExecAt`:
    - Under `ownMode .total`, denotes full total correctness (`Arm64.Process.ElfRunsTo`) via `SingleExecAt`.
    - Under `ownMode .conc`, denotes multi-threaded Iris concurrent weakest precondition (`MtExecAt`). -/
def UnifiedExecAt (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (tid : Tid) : MtIProp :=
  iprop((ownMode .total -∗ SingleExecAt onExit pc tid) ∧ (ownMode .conc -∗ MtExecAt onExit pc tid))

/-- Project `UnifiedExecAt` directly to concurrent `MtExecAt` (valid under `ownMode .conc`). -/
theorem unifiedExecAt_to_mtExecAt {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {tid : Tid} :
    iprop(ownMode .conc ∗ UnifiedExecAt onExit pc tid) ⊢ MtExecAt onExit pc tid :=
  (Iris.BI.sep_mono .rfl Iris.BI.and_elim_r).trans (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))

/-- Project `UnifiedExecAt` directly to single-threaded `SingleExecAt` (valid under `ownMode .total`). -/
theorem unifiedExecAt_to_singleExecAt {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {tid : Tid} :
    iprop(ownMode .total ∗ UnifiedExecAt onExit pc tid) ⊢ SingleExecAt onExit pc tid :=
  (Iris.BI.sep_mono .rfl Iris.BI.and_elim_l).trans (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))

theorem auth_clash_world {n : Nat} {w w1 w2 : WorldUR} {s : State} {allowOom mon : Bool}
    (hne : w.1.auth ≠ none)
    (hv2 : ✓{n} ((w • w1) • w2))
    (hauth : (●V (DiscreteVal.mk (s, allowOom, mon)) : MachineUR) ≼ₒ{n} w2.1) : False := by
  obtain ⟨ca, hca⟩ := OrdIncN.ordN_incN hauth
  have hca_eq : w2.1 = (●V (DiscreteVal.mk (s, allowOom, mon)) : MachineUR) • ca :=
    Iris.OFE.Discrete.discrete_0 (hca.le (Nat.zero_le _))
  have h1 : ((w • w1) • w2).1 =
      (●V (DiscreteVal.mk (s, allowOom, mon)) : MachineUR) • (w.1 • (w1.1 • ca)) := by
    change (w.1 • w1.1) • w2.1 = _
    rw [hca_eq]
    simp only [ORA.assoc]
    rw [ORA.comm (x := w.1 • w1.1), ORA.assoc]
  have hv_all : ✓{n} ((●V (DiscreteVal.mk (s, allowOom, mon)) : MachineUR) • (w.1 • (w1.1 • ca))) := by
    rw [← h1]; exact hv2.1
  have hrest_none : (w.1 • (w1.1 • ca)).auth = none :=
    view_auth_one_op_auth_none hv_all
  have hrest_auth : ORA.op w.1.auth (w1.1 • ca).auth = none := hrest_none
  cases hw : w.1.auth with
  | none => exact hne hw
  | some p =>
    cases hr : (w1.1 • ca).auth with
    | none => rw [hw, hr] at hrest_auth; cases hrest_auth
    | some q => rw [hw, hr] at hrest_auth; cases hrest_auth

theorem world_op_auth_eq_of_stateInterpOom {n : Nat} {w0 w1 w2 : WorldUR}
    {s : State} {allowOom mon : Bool}
    (hv12 : ✓{n} (w0 • (w1 • w2)))
    (hauth : (●V (DiscreteVal.mk (s, allowOom, mon)) : MachineUR) ≼ₒ{n} w2.1) :
    (w1 • w2).1.auth = some (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk (s, allowOom, mon))) := by
  obtain ⟨ca, hca⟩ := OrdIncN.ordN_incN hauth
  have hca_eq : w2.1 = (●V (DiscreteVal.mk (s, allowOom, mon)) : MachineUR) • ca :=
    Iris.OFE.Discrete.discrete_0 (hca.le (Nat.zero_le _))
  have h1 : (w1 • w2).1 = (●V (DiscreteVal.mk (s, allowOom, mon)) : MachineUR) • (w1.1 • ca) := by
    change w1.1 • w2.1 = _
    rw [hca_eq]
    simp only [ORA.assoc]
    rw [ORA.comm (x := w1.1)]
  have hv_w12 : ✓{n} (w1 • w2).1 := ORA.validN_op_right hv12.1
  rw [h1] at hv_w12 ⊢
  have hrest_none : (w1.1 • ca).auth = none := view_auth_one_op_auth_none hv_w12
  change ORA.op (some (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk (s, allowOom, mon)))) (w1.1 • ca).auth = _
  rw [hrest_none]; rfl

/-- `ExecAtRawArm64` is `AuthVacuous` because `StateInterpOom` owns full machine authority (`Dfrac.own 1`). -/
theorem authVacuous_execAtRaw (onExit : ProcessOutcome → Prop) (pc : BitVec 64) :
    AuthVacuous (ExecAtRawArm64 onExit pc) := by
  rw [authVacuous_iff]
  intro n w hne
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨box, rfl⟩ _ ⟨horizon, rfl⟩ _ ⟨tr, rfl⟩ _ ⟨mon, rfl⟩ _ ⟨s, rfl⟩ m1 w1 _ _ _ m2 w2 _ hv2 hst
    exfalso
    rcases hst with ⟨wa, wb, hord_w2, hauth, _⟩
    have hauth2 : (●V (DiscreteVal.mk (s, false, mon)) : MachineUR) ≼ₒ{m2} w2.1 := by
      have h1 : ((●V (DiscreteVal.mk (s, false, mon)), UORA.unit, UORA.unit) : WorldUR) ≼ₒ{m2} w2 :=
        ORA.ordN_trans hauth (ORA.ordN_trans (Iris.Ordered.ordN_of_ord _ (Iris.IncOrd.inc_ord ⟨wb, rfl⟩)) hord_w2)
      exact h1.1
    exact auth_clash_world hne hv2 hauth2
  · rintro _ ⟨oomBox, rfl⟩ _ ⟨dmBox, rfl⟩ _ ⟨mon, rfl⟩ _ ⟨s, rfl⟩ m1 w1 _ _ _ m2 w2 _ hv2 hst m3 w3 _ hv3 _
    exfalso
    have hauth2 : (●V (DiscreteVal.mk (s, true, mon)) : MachineUR) ≼ₒ{m2} w2.1 := hst.1
    exact auth_clash_world hne hv2 hauth2
  · rintro _ ⟨box, rfl⟩ _ ⟨horizon, rfl⟩ _ ⟨tr, rfl⟩ _ ⟨mon, rfl⟩ _ ⟨s, rfl⟩ m1 w1 _ _ _ m2 w2 _ hv2 hst
    exfalso
    rcases hst with ⟨wa, wb, hord_w2, hauth, _⟩
    have hauth2 : (●V (DiscreteVal.mk (s, true, mon)) : MachineUR) ≼ₒ{m2} w2.1 := by
      have h1 : ((●V (DiscreteVal.mk (s, true, mon)), UORA.unit, UORA.unit) : WorldUR) ≼ₒ{m2} w2 :=
        ORA.ordN_trans hauth (ORA.ordN_trans (Iris.Ordered.ordN_of_ord _ (Iris.IncOrd.inc_ord ⟨wb, rfl⟩)) hord_w2)
      exact h1.1
    exact auth_clash_world hne hv2 hauth2

/-- `bupd` on `MtIPropFor Extra` absorbs cleanly into `liftTidUPredFor tid (ExecAtRawArm64 onExit pc)`. -/
theorem bupd_liftTidUPred_execAtRaw {Extra : Nat → Iris.GFunctor}
    (tid : Tid) (onExit : ProcessOutcome → Prop) (pc : BitVec 64) :
    iprop(|==> liftTidUPredFor (Extra := Extra) tid (ExecAtRawArm64 onExit pc)) ⊢
      liftTidUPredFor (Extra := Extra) tid (ExecAtRawArm64 onExit pc) := by
  intro n r hbupd
  rw [liftTidUPredFor_holds_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨box, rfl⟩ _ ⟨horizon, rfl⟩ _ ⟨tr, rfl⟩ _ ⟨mon, rfl⟩ _ ⟨s, rfl⟩ m1 w1 hle1 hv1 hcond m2 w2 hle2 hv2 hst
    let w1' : WorldUR := w1
    let w2' : WorldUR := w2
    have hv12 : ✓{m2} (projTidWorld tid r.val • (w1' • w2')) := by
      have h2 : ✓{m2} ((projTidWorld tid r.val • w1') • w2') := hv2
      rwa [← ORA.assoc] at h2
    have hauth2 : (●V (DiscreteVal.mk (s, false, mon)) : MachineUR) ≼ₒ{m2} w2'.1 := by
      rcases hst with ⟨wa, wb, hord_w2, hauth, _⟩
      exact (ORA.ordN_trans hauth (ORA.ordN_trans (Iris.Ordered.ordN_of_ord _ (Iris.IncOrd.inc_ord ⟨wb, rfl⟩)) hord_w2)).1
    have hw2_auth : (w1' • w2').1.auth = some (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk (s, false, mon))) :=
      world_op_auth_eq_of_stateInterpOom hv12 hauth2
    have hle21 : m2 ≤ n := Nat.le_trans hle2 hle1
    obtain ⟨rf, hrf_v, hrf_proj⟩ :=
      exists_mt_frame_of_world_auth tid (ORA.validN_of_le hle21 r.property) hv12 hw2_auth
    obtain ⟨r', hr'_v, hr'_exec⟩ := hbupd m2 rf hle21 hrf_v
    rw [liftTidUPredFor_holds_iff] at hr'_exec
    have hv_r'12 : ✓{m2} ((projTidWorld tid r' • w1') • w2') := by
      have h1 : ✓{m2} (projTidWorld tid r' • (w1' • w2')) := by
        have h0 := projTidWorld_validN tid hr'_v
        rwa [projTidWorld_op, hrf_proj] at h0
      rwa [ORA.assoc] at h1
    have hv_r'1 : ✓{m2} (projTidWorld tid r' • w1') := ORA.validN_op_left hv_r'12
    have hsafe :=
      hr'_exec.1 _ ⟨box, rfl⟩ _ ⟨horizon, rfl⟩ _ ⟨tr, rfl⟩ _ ⟨mon, rfl⟩ _ ⟨s, rfl⟩
        m2 w1' (Nat.le_refl m2) hv_r'1 hcond m2 w2' (Nat.le_refl m2) hv_r'12 hst
    obtain ⟨_, _, hphi⟩ :=
      hsafe m2 UORA.unit (Nat.le_refl m2) (by rw [ORA.comm, UORA.unit_left_id]; exact hv_r'12)
    intro k wf hlek hvwf
    exact ⟨(projTidWorld tid r.val • w1') • w2', hvwf, hphi⟩
  · rintro _ ⟨oomBox, rfl⟩ _ ⟨dmBox, rfl⟩ _ ⟨mon, rfl⟩ _ ⟨s, rfl⟩ m1 w1 hle1 hv1 hcond m2 w2 hle2 hv2 hst m3 w3 hle3 hv3 hst3
    let w1' : WorldUR := w1
    let w2' : WorldUR := w2
    let w3' : WorldUR := w3
    have hv123 : ✓{m3} (projTidWorld tid r.val • ((w1' • w2') • w3')) := by
      have h3 : ✓{m3} (((projTidWorld tid r.val • w1') • w2') • w3') := hv3
      rwa [← ORA.assoc (x := projTidWorld tid r.val), ← ORA.assoc (x := projTidWorld tid r.val)] at h3
    have hv_comb : ✓{m3} (projTidWorld tid r.val • ((w1' • w3') • w2')) := by
      have heq : (w1' • w2') • w3' = (w1' • w3') • w2' := by
        rw [← ORA.assoc, ORA.comm (x := w2') (y := w3'), ORA.assoc]
      rwa [← heq]
    have hst_m3' : (StateInterpOomMon true mon s).holds m3 ⟨w2', ORA.validN_op_right (ORA.validN_op_left hv3)⟩ :=
      (StateInterpOomMon true mon s).mono hst (ORA.ordN_refl _) hle3
    have hauth2 : (●V (DiscreteVal.mk (s, true, mon)) : MachineUR) ≼ₒ{m3} w2'.1 := hst_m3'.1
    have hw2_auth : ((w1' • w3') • w2').1.auth = some (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk (s, true, mon))) :=
      world_op_auth_eq_of_stateInterpOom hv_comb hauth2
    have hle31 : m3 ≤ n := Nat.le_trans hle3 (Nat.le_trans hle2 hle1)
    obtain ⟨rf, hrf_v, hrf_proj⟩ :=
      exists_mt_frame_of_world_auth tid (ORA.validN_of_le hle31 r.property) hv_comb hw2_auth
    obtain ⟨r', hr'_v, hr'_exec⟩ := hbupd m3 rf hle31 hrf_v
    rw [liftTidUPredFor_holds_iff] at hr'_exec
    have hv_r'123 : ✓{m3} (((projTidWorld tid r' • w1') • w2') • w3') := by
      have h0 := projTidWorld_validN tid hr'_v
      rw [projTidWorld_op, hrf_proj] at h0
      have heq : (w1' • w3') • w2' = (w1' • w2') • w3' := by
        rw [← ORA.assoc, ORA.comm (x := w3') (y := w2'), ORA.assoc]
      rw [heq, ORA.assoc, ORA.assoc] at h0
      exact h0
    have hv_r'12 : ✓{m3} ((projTidWorld tid r' • w1') • w2') := ORA.validN_op_left hv_r'123
    have hv_r'1 : ✓{m3} (projTidWorld tid r' • w1') := ORA.validN_op_left hv_r'12
    have hst_m3 : (StateInterpOomMon true mon s).holds m3 ⟨w2', ORA.validN_op_right hv_r'12⟩ :=
      (StateInterpOomMon true mon s).mono hst (ORA.ordN_refl _) hle3
    have hsafe :=
      hr'_exec.2.1 _ ⟨oomBox, rfl⟩ _ ⟨dmBox, rfl⟩ _ ⟨mon, rfl⟩ _ ⟨s, rfl⟩
        m3 w1' (Nat.le_refl m3) hv_r'1 hcond
        m3 w2' (Nat.le_refl m3) hv_r'12 hst_m3
        m3 w3' (Nat.le_refl m3) hv_r'123 hst3
    obtain ⟨_, _, hphi⟩ :=
      hsafe m3 UORA.unit (Nat.le_refl m3) (by rw [ORA.comm, UORA.unit_left_id]; exact hv_r'123)
    intro k wf hlek hvwf
    exact ⟨((projTidWorld tid r.val • w1') • w2') • w3', hvwf, hphi⟩
  · rintro _ ⟨box, rfl⟩ _ ⟨horizon, rfl⟩ _ ⟨tr, rfl⟩ _ ⟨mon, rfl⟩ _ ⟨s, rfl⟩ m1 w1 hle1 hv1 hcond m2 w2 hle2 hv2 hst
    let w1' : WorldUR := w1
    let w2' : WorldUR := w2
    have hv12 : ✓{m2} (projTidWorld tid r.val • (w1' • w2')) := by
      have h2 : ✓{m2} ((projTidWorld tid r.val • w1') • w2') := hv2
      rwa [← ORA.assoc] at h2
    have hauth2 : (●V (DiscreteVal.mk (s, true, mon)) : MachineUR) ≼ₒ{m2} w2'.1 := by
      rcases hst with ⟨wa, wb, hord_w2, hauth, _⟩
      exact (ORA.ordN_trans hauth (ORA.ordN_trans (Iris.Ordered.ordN_of_ord _ (Iris.IncOrd.inc_ord ⟨wb, rfl⟩)) hord_w2)).1
    have hw2_auth : (w1' • w2').1.auth = some (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk (s, true, mon))) :=
      world_op_auth_eq_of_stateInterpOom hv12 hauth2
    have hle21 : m2 ≤ n := Nat.le_trans hle2 hle1
    obtain ⟨rf, hrf_v, hrf_proj⟩ :=
      exists_mt_frame_of_world_auth tid (ORA.validN_of_le hle21 r.property) hv12 hw2_auth
    obtain ⟨r', hr'_v, hr'_exec⟩ := hbupd m2 rf hle21 hrf_v
    rw [liftTidUPredFor_holds_iff] at hr'_exec
    have hv_r'12 : ✓{m2} ((projTidWorld tid r' • w1') • w2') := by
      have h1 : ✓{m2} (projTidWorld tid r' • (w1' • w2')) := by
        have h0 := projTidWorld_validN tid hr'_v
        rwa [projTidWorld_op, hrf_proj] at h0
      rwa [ORA.assoc] at h1
    have hv_r'1 : ✓{m2} (projTidWorld tid r' • w1') := ORA.validN_op_left hv_r'12
    have hsafe :=
      hr'_exec.2.2 _ ⟨box, rfl⟩ _ ⟨horizon, rfl⟩ _ ⟨tr, rfl⟩ _ ⟨mon, rfl⟩ _ ⟨s, rfl⟩
        m2 w1' (Nat.le_refl m2) hv_r'1 hcond m2 w2' (Nat.le_refl m2) hv_r'12 hst
    obtain ⟨_, _, hphi⟩ :=
      hsafe m2 UORA.unit (Nat.le_refl m2) (by rw [ORA.comm, UORA.unit_left_id]; exact hv_r'12)
    intro k wf hlek hvwf
    exact ⟨(projTidWorld tid r.val • w1') • w2', hvwf, hphi⟩

theorem unifiedExecAt_bupd {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {tid : Tid} :
    iprop(|==> UnifiedExecAt onExit pc tid) ⊢ UnifiedExecAt onExit pc tid := by
  refine Iris.BI.and_intro ?_ ?_
  · apply Iris.BI.wand_intro
    refine Iris.bupd_frame_right.trans ?_
    refine (Iris.BIUpdate.mono (Iris.BI.sep_comm.mp.trans unifiedExecAt_to_singleExecAt)).trans ?_
    unfold SingleExecAt
    apply Iris.BI.wand_intro
    refine Iris.bupd_frame_right.trans ?_
    refine (Iris.BIUpdate.mono (Iris.BI.wand_elim .rfl)).trans ?_
    exact bupd_liftTidUPred_execAtRaw mainTid onExit pc
  · apply Iris.BI.wand_intro
    refine Iris.bupd_frame_right.trans ?_
    refine (Iris.BIUpdate.mono (Iris.BI.sep_comm.mp.trans unifiedExecAt_to_mtExecAt)).trans bupd_mtWp

private theorem execAtRawArm64_mono {onExit1 onExit2 : ProcessOutcome → Prop}
    (himp : ∀ o, onExit1 o → onExit2 o) (pc : BitVec 64) :
    ExecAtRawArm64 onExit1 pc ⊢ ExecAtRawArm64 onExit2 pc := by
  let Body1 := ExecAtRawArm64 onExit1 pc
  refine Iris.BI.and_intro ?_ (Iris.BI.and_intro ?_ ?_)
  · refine Iris.BI.forall_intro fun box => Iris.BI.forall_intro fun horizon =>
      Iris.BI.forall_intro fun tr => Iris.BI.forall_intro fun mon =>
      Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    have hb1 : Body1 ⊢ iprop(⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s⌝ -∗
        StateInterpTraceHMonCore arm64LinuxCpuView RegWidth box.val horizon tr mon s -∗
        |==> ⌜SafeRunTraceMonCore (fun s : State => s.status) (fun s : State => s.os)
                (Step Program.pureMem) (arm64ExclMonReady Program.pureMem)
                (arm64ExclMonNext Program.pureMem) onExit1
                (addHorizonMonCore box.val horizon) mon tr s⌝) := by
      dsimp only [Body1]
      exact Iris.BI.and_elim_l.trans
        (((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
          (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim mon)).trans (Iris.BI.forall_elim s))
    have h1 :
        iprop((Body1 ∗ ⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s⌝) ∗
          StateInterpTraceHMonCore arm64LinuxCpuView RegWidth box.val horizon tr mon s) ⊢
        iprop(|==> ⌜SafeRunTraceMonCore (fun s : State => s.status) (fun s : State => s.os)
                (Step Program.pureMem) (arm64ExclMonReady Program.pureMem)
                (arm64ExclMonNext Program.pureMem) onExit1
                (addHorizonMonCore box.val horizon) mon tr s⌝) :=
      (Iris.BI.sep_mono (Iris.BI.sep_mono hb1 .rfl) .rfl).trans
        ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl))
    exact h1.trans (Iris.BIUpdate.mono (Iris.BI.pure_mono (SafeRunTraceMonCore.mono_exit himp)))
  · refine Iris.BI.forall_intro fun oomBox => Iris.BI.forall_intro fun dmBox =>
      Iris.BI.forall_intro fun mon => Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    have hb1 : Body1 ⊢ iprop(⌜s.status = .Running ∧ s.pc = pc⌝ -∗
        StateInterpOomMonCore arm64LinuxCpuView RegWidth true mon s -∗
        (StopTraceInterpOomMonCore arm64LinuxCpuView RegWidth oomBox.val dmBox.val ∗
          ownFragCore arm64LinuxCpuView RegWidth (fragDataMemCore dmBox.val)) -∗
        |==> ⌜SafeRunOomInvOrMonCore (fun s : State => s.status) (fun s : State => s.os)
                (Step Program.pureMem) (arm64ExclMonReady Program.pureMem)
                (arm64ExclMonNext Program.pureMem) onExit1 oomBox.val
                (fun s_pre => DataMemRel s_pre.mem dmBox.val) mon s⌝) := by
      dsimp only [Body1]
      exact (Iris.BI.and_elim_r.trans Iris.BI.and_elim_l).trans
        ((((Iris.BI.forall_elim oomBox).trans (Iris.BI.forall_elim dmBox)).trans
          (Iris.BI.forall_elim mon)).trans (Iris.BI.forall_elim s))
    have h1 :
        iprop(((Body1 ∗ ⌜s.status = .Running ∧ s.pc = pc⌝) ∗
          StateInterpOomMonCore arm64LinuxCpuView RegWidth true mon s) ∗
          (StopTraceInterpOomMonCore arm64LinuxCpuView RegWidth oomBox.val dmBox.val ∗
            ownFragCore arm64LinuxCpuView RegWidth (fragDataMemCore dmBox.val))) ⊢
        iprop(|==> ⌜SafeRunOomInvOrMonCore (fun s : State => s.status) (fun s : State => s.os)
                (Step Program.pureMem) (arm64ExclMonReady Program.pureMem)
                (arm64ExclMonNext Program.pureMem) onExit1 oomBox.val
                (fun s_pre => DataMemRel s_pre.mem dmBox.val) mon s⌝) :=
      (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono hb1 .rfl) .rfl) .rfl).trans
        ((Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl) .rfl).trans
          ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)))
    exact h1.trans (Iris.BIUpdate.mono (Iris.BI.pure_mono (SafeRunOomInvOrMonCore.mono_exit himp)))
  · refine Iris.BI.forall_intro fun box => Iris.BI.forall_intro fun horizon =>
      Iris.BI.forall_intro fun tr => Iris.BI.forall_intro fun mon =>
      Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    have hb1 : Body1 ⊢ iprop(⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s⌝ -∗
        StateInterpTraceHOomMonCore arm64LinuxCpuView RegWidth box.val horizon tr mon s -∗
        |==> ⌜SafeRunTraceOomMonCore (fun s : State => s.status) (fun s : State => s.os)
                (Step Program.pureMem) (arm64ExclMonReady Program.pureMem)
                (arm64ExclMonNext Program.pureMem) onExit1
                (addHorizonMonCore (oomRelaxStopMonCore (fun s : State => s.status) (fun s : State => s.os)
                  (Step Program.pureMem) (arm64ExclMonReady Program.pureMem)
                  (arm64ExclMonNext Program.pureMem) onExit1 box.val) horizon) mon tr s⌝) := by
      dsimp only [Body1]
      exact (Iris.BI.and_elim_r.trans Iris.BI.and_elim_r).trans
        (((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
          (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim mon)).trans (Iris.BI.forall_elim s))
    have h1 :
        iprop((Body1 ∗ ⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s⌝) ∗
          StateInterpTraceHOomMonCore arm64LinuxCpuView RegWidth box.val horizon tr mon s) ⊢
        iprop(|==> ⌜SafeRunTraceOomMonCore (fun s : State => s.status) (fun s : State => s.os)
                (Step Program.pureMem) (arm64ExclMonReady Program.pureMem)
                (arm64ExclMonNext Program.pureMem) onExit1
                (addHorizonMonCore (oomRelaxStopMonCore (fun s : State => s.status) (fun s : State => s.os)
                  (Step Program.pureMem) (arm64ExclMonReady Program.pureMem)
                  (arm64ExclMonNext Program.pureMem) onExit1 box.val) horizon) mon tr s⌝) :=
      (Iris.BI.sep_mono (Iris.BI.sep_mono hb1 .rfl) .rfl).trans
        ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl))
    exact h1.trans (Iris.BIUpdate.mono (Iris.BI.pure_mono fun h =>
      (h.mono_exit himp).mono_stop fun _ _ _ hs =>
        hs.elim (fun hr => Or.inl (oomRelaxStopMonCore_mono_exit himp hr)) Or.inr))

theorem unifiedExecAt_mono {onExit1 onExit2 : ProcessOutcome → Prop}
    (himp : ∀ o, onExit1 o → onExit2 o) (pc : BitVec 64) (tid : Tid) :
    UnifiedExecAt onExit1 pc tid ⊢ UnifiedExecAt onExit2 pc tid := by
  refine Iris.BI.and_intro ?_ ?_
  · apply Iris.BI.wand_intro
    refine (Iris.BI.sep_comm.mp.trans unifiedExecAt_to_singleExecAt).trans ?_
    unfold SingleExecAt
    apply Iris.BI.wand_intro
    exact (Iris.BI.wand_elim .rfl).trans (liftTidUPred_mono mainTid (execAtRawArm64_mono himp pc))
  · apply Iris.BI.wand_intro
    exact (Iris.BI.sep_comm.mp.trans unifiedExecAt_to_mtExecAt).trans (mtWp_mono_onExit himp tid ⊤ pc)

/-- Bind a single atomic `wpOneStep` into a full `mtWp` continuation! -/
theorem wpOneStep_bind_mtWp {onExit : ProcessOutcome → Prop} {tid : Tid} {E : CoPset}
    {pc : BitVec 64} {Post : Option (BitVec 64) → MtIProp} :
    iprop(wpOneStep onExit tid E pc Post ∗
          (∀ opc, Post opc -∗ match opc with | some pc' => mtWp onExit tid E pc' | none => iprop(emp))) ⊢
      mtWp onExit tid E pc := by
  refine wpOneStep_frame_r.trans ((wpOneStep_mono fun opc => ?_).trans wpOneStep_to_wp)
  exact (Iris.BI.sep_mono .rfl (Iris.BI.forall_elim opc)).trans
    (Iris.BI.sep_comm.mp.trans (Iris.BI.wand_elim .rfl))

/-! ## 5. Definitional Equation Lemmas for Downstream Internal Modules (`MtSteps`, `MtAdequacy`) -/


theorem mtWp_eq (onExit : ProcessOutcome → Prop) (tid : Tid) (E : CoPset) (pc : BitVec 64) :
    mtWp onExit tid E pc =
      iprop(erasedTrace -∗ (∃ r : ExclRes, exclMonAt tid r) -∗
        wpStop (Extra := DefaultExtra) Program.pureMem (termStop (exitedOnly onExit)) tid E pc) := by
  unfold mtWp; rfl

theorem wpOneStepMt_eq (onExit : ProcessOutcome → Prop) (tid : Tid) (E : CoPset) (pc : BitVec 64)
    (Post : ThreadNextU → MtIProp) :
    wpOneStepMt onExit tid E pc Post =
      iprop(erasedTrace -∗ (∃ r : ExclRes, exclMonAt tid r) -∗
        wpOneStepModeStop (Extra := DefaultExtra) .div Program.pureMem
          (termStop (exitedOnly onExit))
          (wpStop (Extra := DefaultExtra) Program.pureMem (termStop (exitedOnly onExit)))
          tid E pc (fun tn => match tn with
            | .done => Post .done
            | .runnable pc' => iprop((∃ r' : ExclRes, exclMonAt tid r') ∗ Post (.runnable pc'))
            | .blocked pc' rb' => iprop((∃ r' : ExclRes, exclMonAt tid r') ∗ Post (.blocked pc' rb')))) := by
  unfold wpOneStepMt; rfl

theorem wpOneStep_eq (onExit : ProcessOutcome → Prop) (tid : Tid) (E : CoPset) (pc : BitVec 64)
    (Post : Option (BitVec 64) → MtIProp) :
    wpOneStep onExit tid E pc Post =
      wpOneStepMt onExit tid E pc (fun tn =>
        match tn with
        | .done => Post none
        | .runnable pc' => Post (some pc')
        | .blocked _ _ => iprop(⌜False⌝)) := by
  unfold wpOneStep; rfl

theorem isExclStoreInstr_eq (inst : Instr) :
    isExclStoreInstr inst =
      (match inst with | .stxr .. | .stxp .. => true | _ => false) := by
  unfold isExclStoreInstr; rfl

theorem isExclLoadInstr_eq (inst : Instr) :
    isExclLoadInstr inst =
      (match inst with | .ldxr .. | .ldxp .. => true | _ => false) := by
  unfold isExclLoadInstr; rfl

theorem isDitWriteInstr_eq (inst : Instr) :
    isDitWriteInstr inst =
      (match inst with
       | .msrDitImm _ => true
       | .sysReg false sysreg _ => sysreg == 0x5a15#15
       | _ => false) := by
  unfold isDitWriteInstr; rfl

theorem isMtSpecialSyscall_eq (nr : BitVec 64) :
    isMtSpecialSyscall nr =
      (nr == SYS_CLONE || nr == SYS_EXIT || nr == SYS_EXIT_GROUP ||
       nr == SYS_GETTID || nr == SYS_SET_TID_ADDRESS || nr == SYS_FUTEX ||
       nr == SYS_TKILL || nr == SYS_TGKILL || nr == SYS_RT_SIGRETURN) := by
  unfold isMtSpecialSyscall; rfl

theorem isMtSpecialSvc_eq (s : State) :
    isMtSpecialSvc s =
      (isMtSpecialSyscall (s.readReg64 Reg.x8) ||
       (s.readReg64 Reg.x8 == SYS_RT_SIGACTION && isMtRtSigactionSigabrtIgnFlush s)) := by
  unfold isMtSpecialSvc; rfl

theorem isNonMtSpecialInst_eq (inst : Instr) (s : State) :
    IsNonMtSpecialInst inst s =
      ((inst ≠ .system false 0#16 ∧ isExclStoreInstr inst = false ∧ isDitWriteInstr inst = false ∧
        isExclLoadInstr inst = false) ∨
       (inst = .system false 0#16 ∧ isMtSpecialSvc s = false)) := by
  unfold IsNonMtSpecialInst; rfl

theorem singleExecAt_eq (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (tid : Tid) :
    SingleExecAt onExit pc tid =
      iprop(⌜tid = mainTid⌝ -∗ liftTidUPred mainTid (ExecAtRawArm64 onExit pc)) := by
  unfold SingleExecAt; rfl

theorem mtExecAt_eq (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (tid : Tid) :
    MtExecAt onExit pc tid = mtWp onExit tid ⊤ pc := by
  unfold MtExecAt; rfl

theorem unifiedExecAt_eq (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (tid : Tid) :
    UnifiedExecAt onExit pc tid =
      iprop((ownMode .total -∗ SingleExecAt onExit pc tid) ∧ (ownMode .conc -∗ MtExecAt onExit pc tid)) := by
  unfold UnifiedExecAt; rfl

end AtomSep.MtIris

