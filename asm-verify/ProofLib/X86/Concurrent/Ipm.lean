/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Concurrent.Wp
public meta import Lean
import Iris.BI.DerivedLaws
import Iris.BI.DerivedLawsLater

/-!
# Native Iris Proof Mode Tactics for x86-64 SC Concurrency (`ProofLib.X86.Concurrent.Ipm`)

- **Layer / Role**: Untrusted verification infrastructure (`ProofLib.X86:Proof`, zero `Arm64` imports).
- **Purpose**: Provides a fast, deterministic, zero-`Qq` Iris Proof Mode (MT-IPM) directly over
  `X86MtIPropFor Extra` (`Iris.IProp (X86MtGF Extra)`):
  1. **Open modality typeclasses** (`MtIsExcept0`, `MtElimModal`) covering `|==>`, `|={E1,E2}=>`,
     `◇`, timeless `▷`, and `£ 1 ∗ ▷` across `|==>`, `|={E1,E2}=>`, `wpOneStepStop`, and `wpStop`.
  2. **Balanced named hypothesis environment (`MtEnv`, `MtEnvsEntails`)** with `O(log n)` pull,
     split, later-stripping, and Iris-style pretty-printing.
  3. **Core sequent tactics**: `mt_start`, `mt_stop`, `mt_intro`, `mt_intros`, `mt_clear`,
     `mt_dup`, `mt_rename`, `mt_exact`, `mt_assumption`.
  4. **Separating conjunction & framing**: `mt_split`, `mt_split_l`/`mt_splitl`,
     `mt_split_r`/`mt_splitr`, `mt_frame`, `mt_combine`, `mt_sep_assoc`.
  5. **Existentials, disjunctions, pure facts, universal/wand elimination**: `mt_exists`,
     `mt_cases`, `mt_pure`, `mt_pure_intro`, `mt_apply`, `mt_specialize`.
  6. **Modalities, invariants, & WP framing**: `mt_mod`, `mt_mod_intro`/`mt_modintro`, `mt_next`,
     `mt_loeb`, `mt_inv`, `mt_inv_alloc`, `mt_wp_frame`.
-/

set_option autoImplicit false

public section

local stepindex Nat

/-- Display syntax categories for Iris-style `MtEnvsEntails` proof states. -/
declare_syntax_cat mtIpmPersLine
declare_syntax_cat mtIpmSpatLine
syntax "□ " ident " : " term : mtIpmPersLine
syntax ident " : " term : mtIpmSpatLine
syntax (name := mtIpmGoalView)
  "MT-IPM" (ppLine mtIpmPersLine)* ppLine "────────────────────────"
  (ppLine mtIpmSpatLine)* ppLine "⊢ " term : term

/-- Pattern syntax for `mt_start`, `mt_intro`, `mt_intros`, and `mt_cases`. -/
declare_syntax_cat mtPat
syntax ident : mtPat
syntax "_" : mtPat
syntax "#" ident : mtPat
syntax "%" ident : mtPat
syntax "⟨" mtPat ", " mtPat "⟩" : mtPat
syntax "(" mtPat " | " mtPat ")" : mtPat

/-- Specialization argument syntax for `mt_specialize`. -/
declare_syntax_cat mtSpecArg
syntax ident : mtSpecArg
syntax "%" term:max : mtSpecArg

syntax (name := mtStartTac) "mt_start" (" as " mtPat)? : tactic
syntax (name := mtStopTac) "mt_stop" : tactic
syntax (name := mtIntroTac) "mt_intro" (colGt mtPat)+ : tactic
syntax (name := mtIntrosTac) "mt_intros" (colGt mtPat)* : tactic
syntax (name := mtClearTac) "mt_clear" (colGt ident)+ : tactic
syntax (name := mtDupTac) "mt_dup" colGt ident " as " ident : tactic
syntax (name := mtDupPersTac) "mt_dup" colGt ident " as " "#" ident : tactic
syntax (name := mtRenameArrowTac) "mt_rename" colGt ident " => " ident : tactic
syntax (name := mtRenameToTac) "mt_rename" colGt ident " to " ident : tactic
syntax (name := mtRenameBareTac) "mt_rename" colGt ident colGt ident : tactic
syntax (name := mtExactTac) "mt_exact" colGt ident : tactic
syntax (name := mtAssumptionTac) "mt_assumption" : tactic
syntax (name := mtSplitTac) "mt_split" : tactic
syntax (name := mtSplitLTac) "mt_split_l" " [" ident,* "]" : tactic
syntax (name := mtSplitLAliasTac) "mt_splitl" " [" ident,* "]" : tactic
syntax (name := mtSplitRTac) "mt_split_r" " [" ident,* "]" : tactic
syntax (name := mtSplitRAliasTac) "mt_splitr" " [" ident,* "]" : tactic
syntax (name := mtFrameTac) "mt_frame" (" [" ident,* "]")? : tactic
syntax (name := mtCombineTac) "mt_combine" colGt ident colGt ident " as " ident : tactic
syntax (name := mtSepAssocTac) "mt_sep_assoc" (colGt ident)? : tactic
syntax (name := mtExistsTac) "mt_exists" colGt term,+ : tactic
syntax (name := mtCasesTac) "mt_cases" colGt ident " as " mtPat : tactic
syntax (name := mtPureTac) "mt_pure" (colGt ident " as " ident)? : tactic
syntax (name := mtPureIntroTac) "mt_pure_intro" : tactic
syntax (name := mtApplyTac) "mt_apply" colGt term : tactic
syntax (name := mtSpecializeWithTac) "mt_specialize" colGt ident " with " (colGt mtSpecArg)+ : tactic
syntax (name := mtSpecializeTac) "mt_specialize" colGt ident (colGt mtSpecArg)+ : tactic
syntax (name := mtModTac) "mt_mod" colGt ident (" using " ident)? (" as " ident)? : tactic
syntax (name := mtModIntroTac) "mt_mod_intro" : tactic
syntax (name := mtModIntroAliasTac) "mt_modintro" : tactic
syntax (name := mtNextTac) "mt_next" : tactic
syntax (name := mtLoebTac) "mt_loeb" (" as " ident)? : tactic
syntax (name := mtInvTac) "mt_inv" colGt ident (" using " ident)? " as " ident (", " ident)? : tactic
syntax (name := mtInvAllocGoalTac) "mt_inv_alloc" : tactic
syntax (name := mtInvAllocHypTac) "mt_inv_alloc" colGt term:max colGt ident " as " ident : tactic
syntax (name := mtInvAllocWithTac) "mt_inv_alloc" colGt term:max " with " ident " as " ident : tactic
syntax (name := mtWpFrameTac) "mt_wp_frame" (" [" ident,* "]")? : tactic
syntax (name := mtWpFrameOneTac) "mt_wp_frame" colGt ident : tactic

namespace X86.Concurrent

open AsmCore X86 X86.Process
open Iris Iris.BI Iris.BIFUpdate

/-! ## 1. Base Algebraic Equalities & WP Helpers -/

section BaseLaws

variable {Extra : ExtraGF}

/-- Antisymmetry on `X86MtIPropFor Extra` via `BiEntails.to_eq`. -/
theorem mtIProp_antisymm {P Q : X86MtIPropFor Extra} (h1 : P ⊢ Q) (h2 : Q ⊢ P) : P = Q :=
  Iris.BI.BiEntails.to_eq ⟨h1, h2⟩

theorem mtIProp_eq_of_bientails {P Q : X86MtIPropFor Extra} (h : P ⊣⊢ Q) : P = Q :=
  Iris.BI.BiEntails.to_eq h

theorem mt_sep_assoc_eq (A B C : X86MtIPropFor Extra) :
    iprop((A ∗ B) ∗ C) = iprop(A ∗ (B ∗ C)) :=
  mtIProp_eq_of_bientails sep_assoc

theorem mt_sep_comm_eq (A B : X86MtIPropFor Extra) :
    iprop(A ∗ B) = iprop(B ∗ A) :=
  mtIProp_eq_of_bientails sep_comm

theorem mt_emp_sep_eq (A : X86MtIPropFor Extra) :
    iprop(emp ∗ A) = A :=
  mtIProp_eq_of_bientails emp_sep

theorem mt_sep_emp_eq (A : X86MtIPropFor Extra) :
    iprop(A ∗ emp) = A :=
  mtIProp_eq_of_bientails sep_emp

theorem mt_pers_emp_eq :
    (iprop(□ emp) : X86MtIPropFor Extra) = iprop(emp) :=
  mtIProp_eq_of_bientails intuitionistically_emp

theorem mt_pers_sep_eq (A B : X86MtIPropFor Extra) :
    iprop(□ (A ∗ B)) = iprop(□ A ∗ □ B) :=
  mtIProp_antisymm
    ((and_intro (intuitionistically_mono sep_elim_left)
      (intuitionistically_mono sep_elim_right)).trans persistent_and_sep_mp)
    intuitionistically_sep_mpr

theorem mt_pers_dup_eq (A : X86MtIPropFor Extra) :
    iprop(□ A) = iprop(□ A ∗ □ A) :=
  mtIProp_eq_of_bientails intuitionistically_sep_idem.symm

theorem mt_pers_idem_eq (A : X86MtIPropFor Extra) :
    iprop(□ □ A) = iprop(□ A) :=
  mtIProp_eq_of_bientails intuitionistically_idem

private theorem ipm_sep_pure_elim_l {φ : Prop} {P Q : X86MtIPropFor Extra}
    (h : φ → P ⊢ Q) : iprop(⌜φ⌝ ∗ P) ⊢ Q :=
  (and_intro sep_elim_left sep_elim_right).trans (pure_elim_left h)

theorem bupd_wpOneStepStop {prog : X86.Program}
    {stop always : MtState → List X86.Effect → Prop} {cpuPre : CpuProfile → Prop}
    {childWp : WpCarrier Extra} {tid : Tid} {E : CoPset} {rip : BitVec 64}
    {Post : ThreadNext → X86MtIPropFor Extra} :
    iprop(|==> wpOneStepStop prog stop childWp tid E rip Post always cpuPre) ⊢
      wpOneStepStop prog stop childWp tid E rip Post always cpuPre :=
  bupd_fupd.trans fupd_wpOneStepStop

theorem wpOneStepStop_fupd_post {prog : X86.Program}
    {stop always : MtState → List X86.Effect → Prop} {cpuPre : CpuProfile → Prop}
    {childWp : WpCarrier Extra} {tid : Tid} {E : CoPset} {rip : BitVec 64}
    {Post : ThreadNext → X86MtIPropFor Extra} :
    wpOneStepStop prog stop childWp tid E rip (fun tn => iprop(|={E, E}=> Post tn)) always cpuPre ⊢
      wpOneStepStop prog stop childWp tid E rip Post always cpuPre :=
  fupd_intro.trans wpOneStepStop_fupd_open

theorem wpStop_fold {prog : X86.Program}
    {stop always : MtState → List X86.Effect → Prop} {cpuPre : CpuProfile → Prop}
    {tid : Tid} {E : CoPset} {rip : BitVec 64} :
    wpOneStepStop (Extra := Extra) prog stop (wpStopCarrier prog stop always cpuPre) tid E rip
      (threadContOf (wpStopCarrier prog stop always cpuPre) tid E) always cpuPre ⊢
      wpStop prog stop tid E rip always cpuPre := by
  rw [wpStop_unfold, wpPreStop_eq]

theorem wpOneStepStop_inv_fupd {prog : X86.Program}
    {stop always : MtState → List X86.Effect → Prop} {cpuPre : CpuProfile → Prop}
    {childWp : WpCarrier Extra} {tid : Tid} {N : X86.Concurrent.Namespace} {E : CoPset} {rip : BitVec 64}
    {I : X86MtIPropFor Extra} {Post : ThreadNext → X86MtIPropFor Extra}
    (hsub : N.mask ⊆ E) :
    iprop(inv N I ∗
      (▷ I -∗ wpOneStepStop prog stop childWp tid (E \ N.mask) rip
        (fun tn => iprop(|={E \ N.mask, E \ N.mask}=> (▷ I ∗ Post tn))) always cpuPre)) ⊢
      wpOneStepStop prog stop childWp tid E rip Post always cpuPre :=
  (sep_mono .rfl (wand_mono .rfl wpOneStepStop_fupd_post)).trans (wpOneStepStop_inv hsub)

theorem wpOneStepStop_inv_timeless_fupd {prog : X86.Program}
    {stop always : MtState → List X86.Effect → Prop} {cpuPre : CpuProfile → Prop}
    {childWp : WpCarrier Extra} {tid : Tid} {N : X86.Concurrent.Namespace} {E : CoPset} {rip : BitVec 64}
    {I : X86MtIPropFor Extra} [Timeless I] {Post : ThreadNext → X86MtIPropFor Extra}
    (hsub : N.mask ⊆ E) :
    iprop(inv N I ∗
      (I -∗ wpOneStepStop prog stop childWp tid (E \ N.mask) rip
        (fun tn => iprop(|={E \ N.mask, E \ N.mask}=> (I ∗ Post tn))) always cpuPre)) ⊢
      wpOneStepStop prog stop childWp tid E rip Post always cpuPre :=
  (sep_mono .rfl (wand_mono .rfl wpOneStepStop_fupd_post)).trans (wpOneStepStop_inv_timeless hsub)

theorem wpOneStepStop_inv_lc_fupd {prog : X86.Program}
    {stop always : MtState → List X86.Effect → Prop} {cpuPre : CpuProfile → Prop}
    {childWp : WpCarrier Extra} {tid : Tid} {N : X86.Concurrent.Namespace} {E : CoPset} {rip : BitVec 64}
    {I : X86MtIPropFor Extra} {Post : ThreadNext → X86MtIPropFor Extra}
    (hsub : N.mask ⊆ E) :
    iprop(inv N I ∗ (£ 1 : X86MtIPropFor Extra) ∗
      (I -∗ wpOneStepStop prog stop childWp tid (E \ N.mask) rip
        (fun tn => iprop(|={E \ N.mask, E \ N.mask}=> (I ∗ Post tn))) always cpuPre)) ⊢
      wpOneStepStop prog stop childWp tid E rip Post always cpuPre :=
  (sep_mono .rfl (sep_mono .rfl (wand_mono .rfl wpOneStepStop_fupd_post))).trans
    (wpOneStepStop_inv_lc hsub)

end BaseLaws

/-! ## 2. Open Modality Elimination Typeclasses (`MtIsExcept0`, `MtElimModal`) -/

section ModalityClasses

variable {Extra : ExtraGF}

/-- Goals that absorb `◇` (`except0`). Unlocks automatic timeless `▷` elimination. -/
class MtIsExcept0 (Q : X86MtIPropFor Extra) : Prop where
  is_except0 : iprop(◇ Q) ⊢ Q

instance instMtIsExcept0Except0 (Q : X86MtIPropFor Extra) : MtIsExcept0 iprop(◇ Q) where
  is_except0 := except0_idem.mp

instance instMtIsExcept0Later (Q : X86MtIPropFor Extra) : MtIsExcept0 iprop(▷ Q) where
  is_except0 := except0_later

instance instMtIsExcept0Fupd (E1 E2 : CoPset) (Q : X86MtIPropFor Extra) :
    MtIsExcept0 iprop(|={E1, E2}=> Q) where
  is_except0 := except0_fupd_elim

instance instMtIsExcept0Bupd (Q : X86MtIPropFor Extra) [h : MtIsExcept0 Q] :
    MtIsExcept0 iprop(|==> Q) where
  is_except0 := except0_bupd.trans (BIUpdate.mono h.is_except0)

instance instMtIsExcept0Wand (P Q : X86MtIPropFor Extra) [h : MtIsExcept0 Q] :
    MtIsExcept0 iprop(P -∗ Q) where
  is_except0 := wand_intro <|
    ((sep_mono .rfl except0_intro).trans except0_sep.mpr).trans
      ((except0_mono wand_elim_left).trans h.is_except0)

instance instMtIsExcept0Forall {α : Sort _} (Φ : α → X86MtIPropFor Extra)
    [h : ∀ x, MtIsExcept0 (Φ x)] :
    MtIsExcept0 iprop(∀ x, Φ x) where
  is_except0 := forall_intro fun x => (except0_mono (forall_elim x)).trans (h x).is_except0

private theorem isExcept0_of_fupd {E : CoPset} {Q : X86MtIPropFor Extra}
    (hf : iprop(|={E, E}=> Q) ⊢ Q) : iprop(◇ Q) ⊢ Q :=
  ((except0_mono fupd_intro).trans except0_fupd_elim).trans hf

instance instMtIsExcept0WpStop {prog stop always cpuPre tid E rip} :
    MtIsExcept0 (wpStop (Extra := Extra) prog stop tid E rip always cpuPre) where
  is_except0 := isExcept0_of_fupd wpStop_fupd

instance instMtIsExcept0WpOneStepStop {prog stop always cpuPre childWp tid E rip Post} :
    MtIsExcept0 (wpOneStepStop (Extra := Extra) prog stop childWp tid E rip Post always cpuPre) where
  is_except0 := isExcept0_of_fupd fupd_wpOneStepStop

/-- Eliminate modality `P` to `P'` while transforming goal `Q` to `Q'`. -/
class MtElimModal (P : X86MtIPropFor Extra) (P' : outParam (X86MtIPropFor Extra))
    (Q : X86MtIPropFor Extra) (Q' : outParam (X86MtIPropFor Extra)) : Prop where
  elim_modal : ∀ {R : X86MtIPropFor Extra}, (iprop(P' ∗ R) ⊢ Q') → (iprop(P ∗ R) ⊢ Q)

private theorem elimModal_bupd_of {P Q : X86MtIPropFor Extra} (hb : iprop(|==> Q) ⊢ Q) :
    MtElimModal iprop(|==> P) P Q Q where
  elim_modal h := (BIUpdate.frame_right.trans (BIUpdate.mono h)).trans hb

private theorem elimModal_fupd_same_of {E : CoPset} {P Q : X86MtIPropFor Extra}
    (hf : iprop(|={E, E}=> Q) ⊢ Q) :
    MtElimModal iprop(|={E, E}=> P) P Q Q where
  elim_modal h := (fupd_frame_r.trans (fupd_mono h)).trans hf

-- `|==>` elimination
instance instMtElimModalBupdBupd (P Q : X86MtIPropFor Extra) :
    MtElimModal iprop(|==> P) P iprop(|==> Q) iprop(|==> Q) :=
  elimModal_bupd_of BIUpdate.trans

instance instMtElimModalBupdFupd (E1 E2 : CoPset) (P Q : X86MtIPropFor Extra) :
    MtElimModal iprop(|==> P) P iprop(|={E1, E2}=> Q) iprop(|={E1, E2}=> Q) where
  elim_modal h :=
    ((sep_mono bupd_fupd .rfl).trans fupd_frame_r).trans ((fupd_mono h).trans fupd_trans)

instance instMtElimModalBupdWpStop {prog stop always cpuPre tid E rip} (P : X86MtIPropFor Extra) :
    MtElimModal iprop(|==> P) P
      (wpStop (Extra := Extra) prog stop tid E rip always cpuPre)
      (wpStop prog stop tid E rip always cpuPre) :=
  elimModal_bupd_of bupd_wpStop

instance instMtElimModalBupdWpOneStepStop {prog stop always cpuPre childWp tid E rip Post}
    (P : X86MtIPropFor Extra) :
    MtElimModal iprop(|==> P) P
      (wpOneStepStop (Extra := Extra) prog stop childWp tid E rip Post always cpuPre)
      (wpOneStepStop prog stop childWp tid E rip Post always cpuPre) :=
  elimModal_bupd_of bupd_wpOneStepStop

-- `|={E1,E2}=>` elimination (same-mask instances have higher priority than mask-changing)
instance (priority := default + 20) instMtElimModalFupdFupd
    (E1 E2 E3 : CoPset) (P Q : X86MtIPropFor Extra) :
    MtElimModal iprop(|={E1, E2}=> P) P iprop(|={E1, E3}=> Q) iprop(|={E2, E3}=> Q) where
  elim_modal h := (fupd_frame_r.trans (fupd_mono h)).trans fupd_trans

instance instMtElimModalFupdWpStop {prog stop always cpuPre tid E rip} (P : X86MtIPropFor Extra) :
    MtElimModal iprop(|={E, E}=> P) P
      (wpStop (Extra := Extra) prog stop tid E rip always cpuPre)
      (wpStop prog stop tid E rip always cpuPre) :=
  elimModal_fupd_same_of wpStop_fupd

instance (priority := default + 20) instMtElimModalFupdWpOneStepStopSame
    {prog stop always cpuPre childWp tid E rip Post} (P : X86MtIPropFor Extra) :
    MtElimModal iprop(|={E, E}=> P) P
      (wpOneStepStop (Extra := Extra) prog stop childWp tid E rip Post always cpuPre)
      (wpOneStepStop prog stop childWp tid E rip Post always cpuPre) :=
  elimModal_fupd_same_of fupd_wpOneStepStop

instance instMtElimModalFupdWpOneStepStopOpen
    {prog stop always cpuPre childWp tid E1 E2 rip Post} (P : X86MtIPropFor Extra) :
    MtElimModal iprop(|={E1, E2}=> P) P
      (wpOneStepStop (Extra := Extra) prog stop childWp tid E1 rip Post always cpuPre)
      (wpOneStepStop prog stop childWp tid E2 rip
        (fun tn => iprop(|={E2, E1}=> Post tn)) always cpuPre) where
  elim_modal h := (fupd_frame_r.trans (fupd_mono h)).trans wpOneStepStop_fupd_open

-- `◇` and timeless `▷` elimination
instance (priority := low) instMtElimModalExcept0 (P Q : X86MtIPropFor Extra) [hQ : MtIsExcept0 Q] :
    MtElimModal iprop(◇ P) P Q Q where
  elim_modal h :=
    ((sep_mono .rfl except0_intro).trans except0_sep.mpr).trans
      ((except0_mono h).trans hQ.is_except0)

instance (priority := low) instMtElimModalTimeless (P Q : X86MtIPropFor Extra)
    [Timeless P] [hQ : MtIsExcept0 Q] :
    MtElimModal iprop(▷ P) P Q Q where
  elim_modal h :=
    (sep_mono Timeless.timeless .rfl).trans ((instMtElimModalExcept0 P Q).elim_modal h)

-- `£ 1 ∗ ▷ P` elimination via `lc_fupd_elim_later`
instance instMtElimModalLcLaterFupd (E1 E2 : CoPset) (P Q : X86MtIPropFor Extra) :
    MtElimModal iprop((£ 1 : X86MtIPropFor Extra) ∗ ▷ P) P
      iprop(|={E1, E2}=> Q) iprop(|={E1, E2}=> Q) where
  elim_modal h :=
    (sep_mono (lc_fupd_elim_later (E := E1)) .rfl).trans
      ((instMtElimModalFupdFupd E1 E1 E2 P Q).elim_modal h)

instance instMtElimModalLcLaterWpStop {prog stop always cpuPre tid E rip} (P : X86MtIPropFor Extra) :
    MtElimModal iprop((£ 1 : X86MtIPropFor Extra) ∗ ▷ P) P
      (wpStop (Extra := Extra) prog stop tid E rip always cpuPre)
      (wpStop prog stop tid E rip always cpuPre) where
  elim_modal h :=
    (sep_mono (lc_fupd_elim_later (E := E)) .rfl).trans
      ((instMtElimModalFupdWpStop P).elim_modal h)

instance instMtElimModalLcLaterWpOneStepStop {prog stop always cpuPre childWp tid E rip Post}
    (P : X86MtIPropFor Extra) :
    MtElimModal iprop((£ 1 : X86MtIPropFor Extra) ∗ ▷ P) P
      (wpOneStepStop (Extra := Extra) prog stop childWp tid E rip Post always cpuPre)
      (wpOneStepStop prog stop childWp tid E rip Post always cpuPre) where
  elim_modal h :=
    (sep_mono (lc_fupd_elim_later (E := E)) .rfl).trans
      ((instMtElimModalFupdWpOneStepStopSame P).elim_modal h)

-- Propagation under wands (low priority)
instance (priority := low - 10) instMtElimModalWand
    (P P' A Q Q' : X86MtIPropFor Extra) [h : MtElimModal P P' Q Q'] :
    MtElimModal P P' iprop(A -∗ Q) iprop(A -∗ Q') where
  elim_modal {R} hcont :=
    wand_intro <| by
      rw [mt_sep_assoc_eq]
      exact h.elim_modal (by rw [← mt_sep_assoc_eq]; exact wand_elim hcont)

end ModalityClasses

/-! ## 3. Balanced Named Hypothesis Environment (`MtEnv` & `MtEnvsEntails`) -/

/-- Named balanced binary tree of `X86MtIPropFor Extra` hypotheses. -/
inductive MtEnv (Extra : ExtraGF) where
  | empty
  | leaf (name : String) (P : X86MtIPropFor Extra)
  | node (l r : MtEnv Extra)

/-- Separating-conjunction interpretation of an `MtEnv`. -/
@[expose] def MtEnv.interp {Extra : ExtraGF} : MtEnv Extra → X86MtIPropFor Extra
  | .empty => iprop(emp)
  | .leaf _ P => P
  | .node l r => iprop(l.interp ∗ r.interp)

/-- Iris Proof Mode judgment over `X86MtIPropFor Extra`:
    persistent context `□ Δp` and spatial context `Δs` entail `Q`. -/
@[expose] def MtEnvsEntails {Extra : ExtraGF}
    (Δp Δs : MtEnv Extra) (Q : X86MtIPropFor Extra) : Prop :=
  iprop(□ Δp.interp ∗ Δs.interp) ⊢ Q

section EnvRules

variable {Extra : ExtraGF}

-- `O(log n)` pull / join / split / stripLater lemmas on `MtEnv`
theorem MtEnv.pull_leaf (name : String) (P : X86MtIPropFor Extra) :
    (MtEnv.leaf name P).interp = iprop(P ∗ (MtEnv.empty (Extra := Extra)).interp) :=
  (mt_sep_emp_eq P).symm

theorem MtEnv.pull_node_left {l l' r : MtEnv Extra} {P : X86MtIPropFor Extra}
    (h : l.interp = iprop(P ∗ l'.interp)) :
    (MtEnv.node l r).interp = iprop(P ∗ (MtEnv.node l' r).interp) := by
  simp only [MtEnv.interp, h, mt_sep_assoc_eq]

theorem MtEnv.pull_node_left_empty {l r : MtEnv Extra} {P : X86MtIPropFor Extra}
    (h : l.interp = iprop(P ∗ (MtEnv.empty (Extra := Extra)).interp)) :
    (MtEnv.node l r).interp = iprop(P ∗ r.interp) := by
  simp only [MtEnv.interp, h, mt_sep_emp_eq]

theorem MtEnv.pull_node_right {l r r' : MtEnv Extra} {P : X86MtIPropFor Extra}
    (h : r.interp = iprop(P ∗ r'.interp)) :
    (MtEnv.node l r).interp = iprop(P ∗ (MtEnv.node l r').interp) := by
  simp only [MtEnv.interp, h]
  rw [← mt_sep_assoc_eq, mt_sep_comm_eq l.interp P, mt_sep_assoc_eq]

theorem MtEnv.pull_node_right_empty {l r : MtEnv Extra} {P : X86MtIPropFor Extra}
    (h : r.interp = iprop(P ∗ (MtEnv.empty (Extra := Extra)).interp)) :
    (MtEnv.node l r).interp = iprop(P ∗ l.interp) := by
  simp only [MtEnv.interp, h, mt_sep_emp_eq, mt_sep_comm_eq]

theorem MtEnv.join_empty_left (r : MtEnv Extra) :
    r.interp = iprop((MtEnv.empty (Extra := Extra)).interp ∗ r.interp) :=
  (mt_emp_sep_eq r.interp).symm

theorem MtEnv.join_empty_right (l : MtEnv Extra) :
    l.interp = iprop(l.interp ∗ (MtEnv.empty (Extra := Extra)).interp) :=
  (mt_sep_emp_eq l.interp).symm

theorem MtEnv.join_node (l r : MtEnv Extra) :
    (MtEnv.node l r).interp = iprop(l.interp ∗ r.interp) := rfl

theorem MtEnv.split_empty :
    (MtEnv.empty (Extra := Extra)).interp =
      iprop((MtEnv.empty (Extra := Extra)).interp ∗ (MtEnv.empty (Extra := Extra)).interp) :=
  (mt_emp_sep_eq _).symm

theorem MtEnv.split_leaf_left (name : String) (P : X86MtIPropFor Extra) :
    (MtEnv.leaf name P).interp =
      iprop((MtEnv.leaf name P).interp ∗ (MtEnv.empty (Extra := Extra)).interp) :=
  (mt_sep_emp_eq P).symm

theorem MtEnv.split_leaf_right (name : String) (P : X86MtIPropFor Extra) :
    (MtEnv.leaf name P).interp =
      iprop((MtEnv.empty (Extra := Extra)).interp ∗ (MtEnv.leaf name P).interp) :=
  (mt_emp_sep_eq P).symm

theorem MtEnv.split_node_clean {l l1 l2 r r1 r2 leftE rightE : MtEnv Extra}
    (hl : l.interp = iprop(l1.interp ∗ l2.interp))
    (hr : r.interp = iprop(r1.interp ∗ r2.interp))
    (h1 : leftE.interp = iprop(l1.interp ∗ r1.interp))
    (h2 : rightE.interp = iprop(l2.interp ∗ r2.interp)) :
    (MtEnv.node l r).interp = iprop(leftE.interp ∗ rightE.interp) := by
  simp only [MtEnv.interp, hl, hr, h1, h2]
  rw [mt_sep_assoc_eq, ← mt_sep_assoc_eq l2.interp r1.interp r2.interp,
    mt_sep_comm_eq l2.interp r1.interp, mt_sep_assoc_eq, ← mt_sep_assoc_eq]

theorem MtEnv.stripLater_empty :
    (MtEnv.empty (Extra := Extra)).interp ⊢ iprop(▷ (MtEnv.empty (Extra := Extra)).interp) :=
  later_intro

theorem MtEnv.stripLater_leaf_later (name : String) (P : X86MtIPropFor Extra) :
    (MtEnv.leaf name iprop(▷ P)).interp ⊢ iprop(▷ (MtEnv.leaf name P).interp) :=
  .rfl

theorem MtEnv.stripLater_leaf_keep (name : String) (P : X86MtIPropFor Extra) :
    (MtEnv.leaf name P).interp ⊢ iprop(▷ (MtEnv.leaf name P).interp) :=
  later_intro

theorem MtEnv.stripLater_node {l l' r r' : MtEnv Extra}
    (hl : l.interp ⊢ iprop(▷ l'.interp)) (hr : r.interp ⊢ iprop(▷ r'.interp)) :
    (MtEnv.node l r).interp ⊢ iprop(▷ (MtEnv.node l' r').interp) :=
  (sep_mono hl hr).trans later_sep.mpr

-- Entry, Exit & Structural `MtEnvsEntails` rules
theorem MtEnvsEntails.start_emp {Q : X86MtIPropFor Extra}
    (h : MtEnvsEntails .empty .empty Q) : (iprop(emp) : X86MtIPropFor Extra) ⊢ Q := by
  unfold MtEnvsEntails MtEnv.interp at h
  rw [mt_pers_emp_eq, mt_emp_sep_eq] at h
  exact h

theorem MtEnvsEntails.start_entails {P Q : X86MtIPropFor Extra} (name : String)
    (h : MtEnvsEntails .empty (.leaf name P) Q) : P ⊢ Q := by
  unfold MtEnvsEntails MtEnv.interp at h
  rw [mt_pers_emp_eq, mt_emp_sep_eq] at h
  exact h

theorem MtEnvsEntails.stop_emp_emp {Q : X86MtIPropFor Extra}
    (h : (iprop(emp) : X86MtIPropFor Extra) ⊢ Q) : MtEnvsEntails .empty .empty Q := by
  unfold MtEnvsEntails MtEnv.interp; rw [mt_pers_emp_eq, mt_emp_sep_eq]; exact h

theorem MtEnvsEntails.stop_emp_spatial {Δs : MtEnv Extra} {Q : X86MtIPropFor Extra}
    (h : Δs.interp ⊢ Q) : MtEnvsEntails .empty Δs Q := by
  unfold MtEnvsEntails; rw [MtEnv.interp, mt_pers_emp_eq, mt_emp_sep_eq]; exact h

theorem MtEnvsEntails.stop_pers_emp {Δp : MtEnv Extra} {Q : X86MtIPropFor Extra}
    (h : iprop(□ Δp.interp) ⊢ Q) : MtEnvsEntails Δp .empty Q := by
  unfold MtEnvsEntails; rw [MtEnv.interp, mt_sep_emp_eq]; exact h

theorem MtEnvsEntails.stop_full {Δp Δs : MtEnv Extra} {Q : X86MtIPropFor Extra}
    (h : iprop(□ Δp.interp ∗ Δs.interp) ⊢ Q) : MtEnvsEntails Δp Δs Q := h

theorem MtEnvsEntails.emp_intro {Δp Δs : MtEnv Extra} :
    MtEnvsEntails Δp Δs iprop(emp) :=
  true_intro.trans true_emp.mp

theorem MtEnvsEntails.pure_intro {Δp Δs : MtEnv Extra} {φ : Prop} (hφ : φ) :
    MtEnvsEntails Δp Δs iprop(⌜φ⌝) :=
  Iris.BI.pure_intro hφ

theorem MtEnvsEntails.intro_wand {Δp Δs Δs' : MtEnv Extra} {P Q : X86MtIPropFor Extra}
    (hjoin : Δs'.interp = iprop(P ∗ Δs.interp))
    (h : MtEnvsEntails Δp Δs' Q) :
    MtEnvsEntails Δp Δs iprop(P -∗ Q) := by
  unfold MtEnvsEntails at h ⊢
  apply wand_intro
  rw [mt_sep_assoc_eq, mt_sep_comm_eq Δs.interp P, ← hjoin]
  exact h

theorem MtEnvsEntails.intro_wand_pers {Δp Δp' Δs : MtEnv Extra} {P Q : X86MtIPropFor Extra}
    [hp : Persistent P]
    (hjoin : Δp'.interp = iprop(P ∗ Δp.interp))
    (h : MtEnvsEntails Δp' Δs Q) :
    MtEnvsEntails Δp Δs iprop(P -∗ Q) := by
  unfold MtEnvsEntails at h ⊢
  apply wand_intro
  have hpBox : P ⊢ iprop(□ P) := and_intro (true_intro.trans true_emp.mp) hp.persistent
  refine (sep_mono .rfl hpBox).trans ?_
  rw [mt_sep_assoc_eq, mt_sep_comm_eq Δs.interp iprop(□ P), ← mt_sep_assoc_eq,
    mt_sep_comm_eq iprop(□ Δp.interp) iprop(□ P), ← mt_pers_sep_eq, ← hjoin]
  exact h

theorem MtEnvsEntails.intro_wand_box {Δp Δp' Δs : MtEnv Extra} {P Q : X86MtIPropFor Extra}
    (hjoin : Δp'.interp = iprop(P ∗ Δp.interp))
    (h : MtEnvsEntails Δp' Δs Q) :
    MtEnvsEntails Δp Δs iprop(□ P -∗ Q) := by
  unfold MtEnvsEntails at h ⊢
  apply wand_intro
  rw [mt_sep_assoc_eq, mt_sep_comm_eq Δs.interp iprop(□ P), ← mt_sep_assoc_eq,
    mt_sep_comm_eq iprop(□ Δp.interp) iprop(□ P), ← mt_pers_sep_eq, ← hjoin]
  exact h

theorem MtEnvsEntails.intro_wand_discard {Δp Δs : MtEnv Extra} {P Q : X86MtIPropFor Extra}
    (h : MtEnvsEntails Δp Δs Q) :
    MtEnvsEntails Δp Δs iprop(P -∗ Q) :=
  wand_intro (sep_elim_left.trans h)

theorem MtEnvsEntails.intro_wand_pure {Δp Δs : MtEnv Extra} {φ : Prop} {Q : X86MtIPropFor Extra}
    (h : φ → MtEnvsEntails Δp Δs Q) :
    MtEnvsEntails Δp Δs iprop(⌜φ⌝ -∗ Q) :=
  wand_intro (sep_comm.mp.trans (ipm_sep_pure_elim_l h))

theorem MtEnvsEntails.intro_imp_pure {Δp Δs : MtEnv Extra} {φ : Prop} {Q : X86MtIPropFor Extra}
    (h : φ → MtEnvsEntails Δp Δs Q) :
    MtEnvsEntails Δp Δs iprop(⌜φ⌝ → Q) :=
  imp_intro (and_comm.mp.trans (pure_elim_left h))

theorem MtEnvsEntails.intro_forall {Δp Δs : MtEnv Extra} {α : Sort _} {Φ : α → X86MtIPropFor Extra}
    (h : ∀ x, MtEnvsEntails Δp Δs (Φ x)) :
    MtEnvsEntails Δp Δs iprop(∀ x, Φ x) :=
  forall_intro h

theorem MtEnvsEntails.exists_intro {Δp Δs : MtEnv Extra} {α : Sort _}
    {Φ : α → X86MtIPropFor Extra} (x : α) (h : MtEnvsEntails Δp Δs (Φ x)) :
    MtEnvsEntails Δp Δs iprop(∃ y, Φ y) :=
  h.trans (Iris.BI.exists_intro x)

theorem MtEnvsEntails.exact_spatial {Δp Δs Δs' : MtEnv Extra} {P Q : X86MtIPropFor Extra}
    (hpull : Δs.interp = iprop(P ∗ Δs'.interp)) (hle : P ⊢ Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails
  rw [hpull]
  exact (sep_elim_right.trans sep_elim_left).trans hle

theorem MtEnvsEntails.exact_pers {Δp Δp' Δs : MtEnv Extra} {P Q : X86MtIPropFor Extra}
    (hpull : Δp.interp = iprop(P ∗ Δp'.interp)) (hle : P ⊢ Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails
  rw [hpull, mt_pers_sep_eq]
  exact ((sep_elim_left.trans sep_elim_left).trans intuitionistically_elim).trans hle

theorem MtEnvsEntails.split_sep {Δp Δs Δs1 Δs2 : MtEnv Extra} {Q1 Q2 : X86MtIPropFor Extra}
    (hsplit : Δs.interp = iprop(Δs1.interp ∗ Δs2.interp))
    (h1 : MtEnvsEntails Δp Δs1 Q1) (h2 : MtEnvsEntails Δp Δs2 Q2) :
    MtEnvsEntails Δp Δs iprop(Q1 ∗ Q2) := by
  unfold MtEnvsEntails at h1 h2 ⊢
  rw [mt_pers_dup_eq Δp.interp, hsplit]
  have hre : iprop((□ Δp.interp ∗ □ Δp.interp) ∗ (Δs1.interp ∗ Δs2.interp)) =
      iprop((□ Δp.interp ∗ Δs1.interp) ∗ (□ Δp.interp ∗ Δs2.interp)) := by
    conv =>
      lhs
      rw [mt_sep_assoc_eq, ← mt_sep_assoc_eq iprop(□ Δp.interp) Δs1.interp Δs2.interp,
        mt_sep_comm_eq iprop(□ Δp.interp) Δs1.interp,
        mt_sep_assoc_eq Δs1.interp iprop(□ Δp.interp) Δs2.interp, ← mt_sep_assoc_eq]
  rw [hre]
  exact sep_mono h1 h2

theorem MtEnvsEntails.split_and {Δp Δs : MtEnv Extra} {Q1 Q2 : X86MtIPropFor Extra}
    (h1 : MtEnvsEntails Δp Δs Q1) (h2 : MtEnvsEntails Δp Δs Q2) :
    MtEnvsEntails Δp Δs iprop(Q1 ∧ Q2) :=
  and_intro h1 h2

theorem MtEnvsEntails.frame_spatial {Δp Δs Δs' : MtEnv Extra} {P Q : X86MtIPropFor Extra}
    (hpull : Δs.interp = iprop(P ∗ Δs'.interp))
    (h : MtEnvsEntails Δp Δs' Q) :
    MtEnvsEntails Δp Δs iprop(P ∗ Q) := by
  unfold MtEnvsEntails at h ⊢
  rw [hpull, ← mt_sep_assoc_eq, mt_sep_comm_eq iprop(□ Δp.interp) P, mt_sep_assoc_eq]
  exact sep_mono .rfl h

theorem MtEnvsEntails.frame_pers {Δp Δp' Δs : MtEnv Extra} {P Q : X86MtIPropFor Extra}
    (hpull : Δp.interp = iprop(P ∗ Δp'.interp))
    (h : MtEnvsEntails Δp Δs Q) :
    MtEnvsEntails Δp Δs iprop(P ∗ Q) := by
  unfold MtEnvsEntails at h ⊢
  have hp : iprop(□ Δp.interp) ⊢ P := by
    rw [hpull, mt_pers_sep_eq]
    exact sep_elim_left.trans intuitionistically_elim
  rw [mt_pers_dup_eq Δp.interp, mt_sep_assoc_eq]
  exact sep_mono hp h

theorem MtEnvsEntails.goal_pull_here_l (A B : X86MtIPropFor Extra) :
    iprop(A ∗ B) = iprop(A ∗ B) := rfl

theorem MtEnvsEntails.goal_pull_here_r (A B : X86MtIPropFor Extra) :
    iprop(A ∗ B) = iprop(B ∗ A) := mt_sep_comm_eq A B

theorem MtEnvsEntails.goal_pull_in_l {A B T R : X86MtIPropFor Extra} (h : A = iprop(T ∗ R)) :
    iprop(A ∗ B) = iprop(T ∗ (R ∗ B)) := by rw [h, mt_sep_assoc_eq]

theorem MtEnvsEntails.goal_pull_in_r {A B T R : X86MtIPropFor Extra} (h : B = iprop(T ∗ R)) :
    iprop(A ∗ B) = iprop(T ∗ (A ∗ R)) := by
  rw [h, ← mt_sep_assoc_eq, mt_sep_comm_eq A T, mt_sep_assoc_eq]

theorem MtEnvsEntails.rewrite_goal {Δp Δs : MtEnv Extra} {Q1 Q2 : X86MtIPropFor Extra}
    (heq : Q1 = Q2) (h : MtEnvsEntails Δp Δs Q2) :
    MtEnvsEntails Δp Δs Q1 := heq ▸ h

theorem MtEnvsEntails.rewrite_spatial {Δp Δs Δs' Δs'' : MtEnv Extra}
    {P1 P2 Q : X86MtIPropFor Extra}
    (heq : P1 = P2)
    (hpull : Δs.interp = iprop(P1 ∗ Δs'.interp))
    (hjoin : Δs''.interp = iprop(P2 ∗ Δs'.interp))
    (h : MtEnvsEntails Δp Δs'' Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢; rw [hpull, heq, ← hjoin]; exact h

theorem MtEnvsEntails.rewrite_pers {Δp Δp' Δp'' Δs : MtEnv Extra}
    {P1 P2 Q : X86MtIPropFor Extra}
    (heq : P1 = P2)
    (hpull : Δp.interp = iprop(P1 ∗ Δp'.interp))
    (hjoin : Δp''.interp = iprop(P2 ∗ Δp'.interp))
    (h : MtEnvsEntails Δp'' Δs Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢; rw [hpull, heq, ← hjoin]; exact h

theorem MtEnvsEntails.drop_spatial {Δp Δs Δs' : MtEnv Extra} {P Q : X86MtIPropFor Extra}
    (hpull : Δs.interp = iprop(P ∗ Δs'.interp))
    (h : MtEnvsEntails Δp Δs' Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢; rw [hpull]; exact (sep_mono .rfl sep_elim_right).trans h

theorem MtEnvsEntails.drop_pers {Δp Δp' Δs : MtEnv Extra} {P Q : X86MtIPropFor Extra}
    (hpull : Δp.interp = iprop(P ∗ Δp'.interp))
    (h : MtEnvsEntails Δp' Δs Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢; rw [hpull, mt_pers_sep_eq]
  exact (sep_mono sep_elim_right .rfl).trans h

theorem MtEnvsEntails.rename_spatial {Δp Δs Δs' Δs'' : MtEnv Extra} {P Q : X86MtIPropFor Extra}
    (hpull : Δs.interp = iprop(P ∗ Δs'.interp))
    (hjoin : Δs''.interp = iprop(P ∗ Δs'.interp))
    (h : MtEnvsEntails Δp Δs'' Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢; rw [hpull, ← hjoin]; exact h

theorem MtEnvsEntails.rename_pers {Δp Δp' Δp'' Δs : MtEnv Extra} {P Q : X86MtIPropFor Extra}
    (hpull : Δp.interp = iprop(P ∗ Δp'.interp))
    (hjoin : Δp''.interp = iprop(P ∗ Δp'.interp))
    (h : MtEnvsEntails Δp'' Δs Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢; rw [hpull, ← hjoin]; exact h

theorem MtEnvsEntails.dup_pers {Δp Δp1 Δp' Δs : MtEnv Extra} {P Q : X86MtIPropFor Extra}
    (hpull : Δp.interp = iprop(P ∗ Δp1.interp))
    (hjoin : Δp'.interp = iprop(P ∗ Δp.interp))
    (h : MtEnvsEntails Δp' Δs Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  have hp : iprop(□ Δp.interp) ⊢ iprop(□ P) := by
    rw [hpull, mt_pers_sep_eq]; exact sep_elim_left
  rw [mt_pers_dup_eq Δp.interp]
  refine (sep_mono (sep_mono hp .rfl) .rfl).trans ?_
  rw [← mt_pers_sep_eq, ← hjoin]; exact h

theorem MtEnvsEntails.dup_pers_to_spatial {Δp Δp1 Δs Δs' : MtEnv Extra} {P Q : X86MtIPropFor Extra}
    (hpull : Δp.interp = iprop(P ∗ Δp1.interp))
    (hjoin : Δs'.interp = iprop(P ∗ Δs.interp))
    (h : MtEnvsEntails Δp Δs' Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  have hp : iprop(□ Δp.interp) ⊢ P := by
    rw [hpull, mt_pers_sep_eq]; exact sep_elim_left.trans intuitionistically_elim
  rw [mt_pers_dup_eq Δp.interp]
  refine (sep_mono (sep_mono .rfl hp) .rfl).trans ?_
  rw [mt_sep_assoc_eq, ← hjoin]; exact h

theorem MtEnvsEntails.dup_spatial_pers_to_spatial {Δp Δs Δs1 Δs' : MtEnv Extra}
    {P Q : X86MtIPropFor Extra} [hp : Persistent P]
    (hpull : Δs.interp = iprop(P ∗ Δs1.interp))
    (hjoin : Δs'.interp = iprop(P ∗ Δs.interp))
    (h : MtEnvsEntails Δp Δs' Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  have hdup : P ⊢ iprop(P ∗ P) :=
    (and_intro .rfl .rfl).trans persistent_and_sep_mp
  have hs : Δs.interp ⊢ Δs'.interp := by
    rw [hjoin, hpull, ← mt_sep_assoc_eq]
    exact sep_mono hdup .rfl
  exact (sep_mono .rfl hs).trans h

theorem MtEnvsEntails.dup_spatial_pers_to_pers {Δp Δp' Δs Δs1 : MtEnv Extra}
    {P Q : X86MtIPropFor Extra} [hp : Persistent P]
    (hpull : Δs.interp = iprop(P ∗ Δs1.interp))
    (hjoin : Δp'.interp = iprop(P ∗ Δp.interp))
    (h : MtEnvsEntails Δp' Δs Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  have hpBox : P ⊢ iprop(□ P) := and_intro (true_intro.trans true_emp.mp) hp.persistent
  have hdup : P ⊢ iprop(□ P ∗ P) :=
    (and_intro hpBox .rfl).trans persistent_and_sep_mp
  have hs : Δs.interp ⊢ iprop(□ P ∗ Δs.interp) := by
    rw [hpull, ← mt_sep_assoc_eq]; exact sep_mono hdup .rfl
  refine (sep_mono .rfl hs).trans ?_
  rw [← mt_sep_assoc_eq, mt_sep_comm_eq iprop(□ Δp.interp) iprop(□ P),
    ← mt_pers_sep_eq, ← hjoin]
  exact h

-- Combine two hypotheses into `P1 ∗ P2`
theorem MtEnvsEntails.combine_spatial_spatial {Δp Δs Δs1 Δs2 Δs' : MtEnv Extra}
    {P1 P2 Q : X86MtIPropFor Extra}
    (hpull1 : Δs.interp = iprop(P1 ∗ Δs1.interp))
    (hpull2 : Δs1.interp = iprop(P2 ∗ Δs2.interp))
    (hjoin : Δs'.interp = iprop((P1 ∗ P2) ∗ Δs2.interp))
    (h : MtEnvsEntails Δp Δs' Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  rw [hpull1, hpull2, ← mt_sep_assoc_eq P1 P2 Δs2.interp, ← hjoin]
  exact h

theorem MtEnvsEntails.combine_spatial_pers {Δp Δp1 Δs Δs1 Δs' : MtEnv Extra}
    {P1 P2 Q : X86MtIPropFor Extra}
    (hpull1 : Δs.interp = iprop(P1 ∗ Δs1.interp))
    (hpull2 : Δp.interp = iprop(P2 ∗ Δp1.interp))
    (hjoin : Δs'.interp = iprop((P1 ∗ P2) ∗ Δs1.interp))
    (h : MtEnvsEntails Δp Δs' Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  have hp2 : iprop(□ Δp.interp) ⊢ P2 := by
    rw [hpull2, mt_pers_sep_eq]; exact sep_elim_left.trans intuitionistically_elim
  rw [hpull1, mt_pers_dup_eq Δp.interp]
  refine (sep_mono (sep_mono .rfl hp2) .rfl).trans ?_
  rw [mt_sep_assoc_eq, ← mt_sep_assoc_eq P2 P1 Δs1.interp, mt_sep_comm_eq P2 P1, ← hjoin]
  exact h

theorem MtEnvsEntails.combine_pers_spatial {Δp Δp1 Δs Δs1 Δs' : MtEnv Extra}
    {P1 P2 Q : X86MtIPropFor Extra}
    (hpull1 : Δp.interp = iprop(P1 ∗ Δp1.interp))
    (hpull2 : Δs.interp = iprop(P2 ∗ Δs1.interp))
    (hjoin : Δs'.interp = iprop((P1 ∗ P2) ∗ Δs1.interp))
    (h : MtEnvsEntails Δp Δs' Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  have hp1 : iprop(□ Δp.interp) ⊢ P1 := by
    rw [hpull1, mt_pers_sep_eq]; exact sep_elim_left.trans intuitionistically_elim
  rw [hpull2, mt_pers_dup_eq Δp.interp]
  refine (sep_mono (sep_mono .rfl hp1) .rfl).trans ?_
  rw [mt_sep_assoc_eq, ← mt_sep_assoc_eq P1 P2 Δs1.interp, ← hjoin]
  exact h

theorem MtEnvsEntails.combine_pers_pers {Δp Δp1 Δp2 Δp' Δs : MtEnv Extra}
    {P1 P2 Q : X86MtIPropFor Extra}
    (hpull1 : Δp.interp = iprop(P1 ∗ Δp1.interp))
    (hpull2 : Δp.interp = iprop(P2 ∗ Δp2.interp))
    (hjoin : Δp'.interp = iprop((P1 ∗ P2) ∗ Δp.interp))
    (h : MtEnvsEntails Δp' Δs Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  have hp1 : iprop(□ Δp.interp) ⊢ iprop(□ P1) := by
    rw [hpull1, mt_pers_sep_eq]; exact sep_elim_left
  have hp2 : iprop(□ Δp.interp) ⊢ iprop(□ P2) := by
    rw [hpull2, mt_pers_sep_eq]; exact sep_elim_left
  have hp12 : iprop(□ Δp.interp) ⊢ iprop(□ (P1 ∗ P2)) := by
    rw [mt_pers_dup_eq Δp.interp, mt_pers_sep_eq]; exact sep_mono hp1 hp2
  rw [mt_pers_dup_eq Δp.interp]
  refine (sep_mono (sep_mono hp12 .rfl) .rfl).trans ?_
  rw [← mt_pers_sep_eq, ← hjoin]; exact h

-- Modalities, Next, & Löb
theorem MtEnvsEntails.elim_modal_spatial {Δp Δs Δs' Δs'' : MtEnv Extra}
    {P P' Q Q' : X86MtIPropFor Extra} [hm : MtElimModal P P' Q Q']
    (hpull : Δs.interp = iprop(P ∗ Δs'.interp))
    (hjoin : Δs''.interp = iprop(P' ∗ Δs'.interp))
    (h : MtEnvsEntails Δp Δs'' Q') :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  rw [hpull, ← mt_sep_assoc_eq, mt_sep_comm_eq iprop(□ Δp.interp) P, mt_sep_assoc_eq]
  refine hm.elim_modal ?_
  rw [← mt_sep_assoc_eq, mt_sep_comm_eq P' iprop(□ Δp.interp), mt_sep_assoc_eq, ← hjoin]
  exact h

theorem MtEnvsEntails.elim_modal_pers {Δp Δp' Δs Δs'' : MtEnv Extra}
    {P P' Q Q' : X86MtIPropFor Extra} [hm : MtElimModal P P' Q Q']
    (hpull : Δp.interp = iprop(P ∗ Δp'.interp))
    (hjoin : Δs''.interp = iprop(P' ∗ Δs.interp))
    (h : MtEnvsEntails Δp Δs'' Q') :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  have hp : iprop(□ Δp.interp) ⊢ P := by
    rw [hpull, mt_pers_sep_eq]; exact sep_elim_left.trans intuitionistically_elim
  rw [mt_pers_dup_eq Δp.interp, mt_sep_assoc_eq]
  refine (sep_mono hp .rfl).trans (hm.elim_modal ?_)
  rw [← mt_sep_assoc_eq, mt_sep_comm_eq P' iprop(□ Δp.interp), mt_sep_assoc_eq, ← hjoin]
  exact h

theorem MtEnvsEntails.elim_lc_later_spatial {Δp Δs Δs1 Δs2 Δs'' : MtEnv Extra}
    {P Q Q' : X86MtIPropFor Extra}
    [hm : MtElimModal iprop((£ 1 : X86MtIPropFor Extra) ∗ ▷ P) P Q Q']
    (hpullLc : Δs.interp = iprop((£ 1 : X86MtIPropFor Extra) ∗ Δs1.interp))
    (hpullP : Δs1.interp = iprop(▷ P ∗ Δs2.interp))
    (hjoin : Δs''.interp = iprop(P ∗ Δs2.interp))
    (h : MtEnvsEntails Δp Δs'' Q') :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  rw [hpullLc, hpullP, ← mt_sep_assoc_eq iprop((£ 1 : X86MtIPropFor Extra)) iprop(▷ P) Δs2.interp,
    ← mt_sep_assoc_eq, mt_sep_comm_eq iprop(□ Δp.interp), mt_sep_assoc_eq]
  refine hm.elim_modal ?_
  rw [← mt_sep_assoc_eq, mt_sep_comm_eq P iprop(□ Δp.interp), mt_sep_assoc_eq, ← hjoin]
  exact h

theorem MtEnvsEntails.elim_lc_later_pers {Δp Δp' Δs Δs1 Δs'' : MtEnv Extra}
    {P Q Q' : X86MtIPropFor Extra}
    [hm : MtElimModal iprop((£ 1 : X86MtIPropFor Extra) ∗ ▷ P) P Q Q']
    (hpullLc : Δs.interp = iprop((£ 1 : X86MtIPropFor Extra) ∗ Δs1.interp))
    (hpullP : Δp.interp = iprop(▷ P ∗ Δp'.interp))
    (hjoin : Δs''.interp = iprop(P ∗ Δs1.interp))
    (h : MtEnvsEntails Δp Δs'' Q') :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  have hp : iprop(□ Δp.interp) ⊢ iprop(▷ P) := by
    rw [hpullP, mt_pers_sep_eq]; exact sep_elim_left.trans intuitionistically_elim
  rw [hpullLc, mt_pers_dup_eq Δp.interp]
  have hre : iprop((□ Δp.interp ∗ □ Δp.interp) ∗ ((£ 1 : X86MtIPropFor Extra) ∗ Δs1.interp)) ⊢
      iprop(((£ 1 : X86MtIPropFor Extra) ∗ ▷ P) ∗ (□ Δp.interp ∗ Δs1.interp)) := by
    refine (sep_mono (sep_mono hp .rfl) .rfl).trans ?_
    rw [mt_sep_assoc_eq iprop(▷ P), ← mt_sep_assoc_eq iprop(□ Δp.interp),
      mt_sep_comm_eq iprop(□ Δp.interp) iprop((£ 1 : X86MtIPropFor Extra)),
      mt_sep_assoc_eq iprop((£ 1 : X86MtIPropFor Extra)),
      ← mt_sep_assoc_eq iprop(▷ P) iprop((£ 1 : X86MtIPropFor Extra)),
      mt_sep_comm_eq iprop(▷ P) iprop((£ 1 : X86MtIPropFor Extra))]
  refine hre.trans (hm.elim_modal ?_)
  rw [← mt_sep_assoc_eq, mt_sep_comm_eq P iprop(□ Δp.interp), mt_sep_assoc_eq, ← hjoin]
  exact h

theorem MtEnvsEntails.modintro_bupd {Δp Δs : MtEnv Extra} {Q : X86MtIPropFor Extra}
    (h : MtEnvsEntails Δp Δs Q) : MtEnvsEntails Δp Δs iprop(|==> Q) :=
  h.trans BIUpdate.intro

theorem MtEnvsEntails.modintro_fupd {Δp Δs : MtEnv Extra} {E : CoPset} {Q : X86MtIPropFor Extra}
    (h : MtEnvsEntails Δp Δs Q) : MtEnvsEntails Δp Δs iprop(|={E, E}=> Q) :=
  h.trans fupd_intro

theorem MtEnvsEntails.modintro_pers {Δp Δs : MtEnv Extra} {Q : X86MtIPropFor Extra}
    (h : MtEnvsEntails Δp .empty Q) : MtEnvsEntails Δp Δs iprop(□ Q) := by
  unfold MtEnvsEntails at h ⊢
  rw [MtEnv.interp, mt_sep_emp_eq] at h
  exact sep_elim_left.trans (intuitionistically_intro h)

theorem MtEnvsEntails.modintro_except0 {Δp Δs : MtEnv Extra} {Q : X86MtIPropFor Extra}
    (h : MtEnvsEntails Δp Δs Q) : MtEnvsEntails Δp Δs iprop(◇ Q) :=
  h.trans except0_intro

theorem MtEnvsEntails.next_later {Δp Δp' Δs Δs' : MtEnv Extra} {Q : X86MtIPropFor Extra}
    (hp : Δp.interp ⊢ iprop(▷ Δp'.interp))
    (hs : Δs.interp ⊢ iprop(▷ Δs'.interp))
    (h : MtEnvsEntails Δp' Δs' Q) :
    MtEnvsEntails Δp Δs iprop(▷ Q) := by
  unfold MtEnvsEntails at h ⊢
  have hp' : iprop(□ Δp.interp) ⊢ iprop(▷ □ Δp'.interp) :=
    (intuitionistically_mono hp).trans later_intuitionistically_2
  exact ((sep_mono hp' hs).trans later_sep.mpr).trans (later_mono h)

theorem MtEnvsEntails.loeb {Δp Δp' Δs : MtEnv Extra} {Q : X86MtIPropFor Extra}
    (hjoin : Δp'.interp = iprop(▷ (Δs.interp -∗ Q) ∗ Δp.interp))
    (h : MtEnvsEntails Δp' Δs Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  have hmain : (iprop(emp) : X86MtIPropFor Extra) ⊢ iprop(□ (□ Δp.interp -∗ Δs.interp -∗ Q)) := by
    refine mt_loeb_pers (P := iprop(□ Δp.interp -∗ Δs.interp -∗ Q)) ?_
    apply wand_intro; apply wand_intro
    have hstep : iprop(▷ □ (□ Δp.interp -∗ Δs.interp -∗ Q) ∗ □ Δp.interp) ⊢
        iprop(□ ▷ (Δs.interp -∗ Q)) := by
      have h1 : iprop(▷ □ (□ Δp.interp -∗ Δs.interp -∗ Q) ∗ □ Δp.interp) ⊢
          iprop(▷ (□ (□ Δp.interp -∗ Δs.interp -∗ Q) ∗ □ Δp.interp)) :=
        (sep_mono .rfl later_intro).trans later_sep.mpr
      have h2 : iprop(□ (□ Δp.interp -∗ Δs.interp -∗ Q) ∗ □ Δp.interp) ⊢
          iprop(□ (Δs.interp -∗ Q)) := by
        refine (sep_mono .rfl intuitionistically_idem.mpr).trans ?_
        rw [← mt_pers_sep_eq]
        exact intuitionistically_mono wand_elim_left
      have h3 : iprop(▷ □ (Δs.interp -∗ Q)) ⊢ iprop(□ ▷ (Δs.interp -∗ Q)) :=
        and_intro (true_intro.trans true_emp.mp) ((later_mono and_elim_r).trans later_persistently.mp)
      exact (h1.trans (later_mono h2)).trans h3
    have hdupL : iprop((▷ □ (□ Δp.interp -∗ Δs.interp -∗ Q) ∗ □ Δp.interp) ∗ Δs.interp) ⊢
        iprop(((▷ □ (□ Δp.interp -∗ Δs.interp -∗ Q) ∗ □ Δp.interp) ∗ □ Δp.interp) ∗ Δs.interp) :=
      sep_mono ((sep_mono .rfl intuitionistically_sep_idem.mpr).trans sep_assoc.mpr) .rfl
    refine hdupL.trans ((sep_mono (sep_mono hstep .rfl) .rfl).trans ?_)
    rw [← mt_pers_sep_eq, ← hjoin]
    exact h
  exact (emp_sep.mpr.trans (sep_mono (hmain.trans intuitionistically_elim) .rfl)).trans
    (sep_assoc.mpr.trans ((sep_mono wand_elim_left .rfl).trans wand_elim_left))

theorem MtEnvsEntails.loeb_emp {Δp Δp' : MtEnv Extra} {Q : X86MtIPropFor Extra}
    (hjoin : Δp'.interp = iprop(▷ Q ∗ Δp.interp))
    (h : MtEnvsEntails Δp' .empty Q) :
    MtEnvsEntails Δp .empty Q := by
  refine MtEnvsEntails.loeb (Δp' := .node (.leaf "_" iprop(▷ (iprop(emp) -∗ Q))) Δp) rfl ?_
  unfold MtEnvsEntails at h ⊢
  change iprop(□ (▷ (emp -∗ Q) ∗ Δp.interp) ∗ emp) ⊢ Q
  rw [mt_pers_sep_eq]
  have hconv : iprop(□ ▷ (emp -∗ Q)) ⊢ iprop(□ ▷ Q) :=
    intuitionistically_mono (later_mono (emp_sep.mpr.trans (sep_comm.mp.trans wand_elim_left)))
  refine (sep_mono (sep_mono hconv .rfl) .rfl).trans ?_
  rw [← mt_pers_sep_eq, ← hjoin]
  exact h

-- Destructuring (`mt_cases`)
theorem MtEnvsEntails.cases_sep_spatial {Δp Δs Δs' Δs'' : MtEnv Extra}
    {A B Q : X86MtIPropFor Extra}
    (hpull : Δs.interp = iprop((A ∗ B) ∗ Δs'.interp))
    (hjoin : Δs''.interp = iprop((A ∗ B) ∗ Δs'.interp))
    (h : MtEnvsEntails Δp Δs'' Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢; rw [hpull, ← hjoin]; exact h

theorem MtEnvsEntails.cases_sep_pers {Δp Δp' Δp'' Δs : MtEnv Extra}
    {A B Q : X86MtIPropFor Extra}
    (hpull : Δp.interp = iprop((A ∗ B) ∗ Δp'.interp))
    (hjoin : Δp''.interp = iprop((A ∗ B) ∗ Δp'.interp))
    (h : MtEnvsEntails Δp'' Δs Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢; rw [hpull, ← hjoin]; exact h

theorem MtEnvsEntails.cases_and_spatial {Δp Δs Δs' Δs'' : MtEnv Extra}
    {A B Q : X86MtIPropFor Extra}
    (hpull : Δs.interp = iprop((A ∧ B) ∗ Δs'.interp))
    (hjoinL : Δs''.interp = iprop(A ∗ Δs'.interp))
    (h : MtEnvsEntails Δp Δs'' Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢; rw [hpull]
  exact (sep_mono .rfl (sep_mono and_elim_l .rfl)).trans (by rw [← hjoinL]; exact h)

theorem MtEnvsEntails.cases_and_spatial_r {Δp Δs Δs' Δs'' : MtEnv Extra}
    {A B Q : X86MtIPropFor Extra}
    (hpull : Δs.interp = iprop((A ∧ B) ∗ Δs'.interp))
    (hjoinR : Δs''.interp = iprop(B ∗ Δs'.interp))
    (h : MtEnvsEntails Δp Δs'' Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢; rw [hpull]
  exact (sep_mono .rfl (sep_mono and_elim_r .rfl)).trans (by rw [← hjoinR]; exact h)

theorem MtEnvsEntails.cases_and_pers {Δp Δp' Δp'' Δs : MtEnv Extra}
    {A B Q : X86MtIPropFor Extra}
    (hpull : Δp.interp = iprop((A ∧ B) ∗ Δp'.interp))
    (hjoin : Δp''.interp = iprop((A ∗ B) ∗ Δp'.interp))
    (h : MtEnvsEntails Δp'' Δs Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  have hconv : iprop(□ (A ∧ B)) ⊢ iprop(□ (A ∗ B)) := by
    rw [mt_pers_sep_eq]
    exact (and_intro (intuitionistically_mono and_elim_l)
      (intuitionistically_mono and_elim_r)).trans persistent_and_sep_mp
  rw [hpull, mt_pers_sep_eq]
  refine (sep_mono (sep_mono hconv .rfl) .rfl).trans ?_
  rw [← mt_pers_sep_eq, ← hjoin]; exact h

theorem MtEnvsEntails.cases_exists_spatial {Δp Δs Δs' : MtEnv Extra} {α : Sort _}
    {Φ : α → X86MtIPropFor Extra} {Q : X86MtIPropFor Extra} (name : String)
    (hpull : Δs.interp = iprop((∃ x, Φ x) ∗ Δs'.interp))
    (h : ∀ x, MtEnvsEntails Δp (.node (.leaf name (Φ x)) Δs') Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  rw [hpull, ← mt_sep_assoc_eq, mt_sep_comm_eq iprop(□ Δp.interp) iprop(∃ x, Φ x), mt_sep_assoc_eq]
  refine (sep_mono (Iris.BI.exists_elim fun x => wand_intro ?_) .rfl).trans wand_elim_left
  rw [← mt_sep_assoc_eq, mt_sep_comm_eq (Φ x) iprop(□ Δp.interp), mt_sep_assoc_eq]
  exact h x

theorem MtEnvsEntails.cases_exists_pers {Δp Δp' Δs : MtEnv Extra} {α : Sort _}
    {Φ : α → X86MtIPropFor Extra} {Q : X86MtIPropFor Extra} (name : String)
    (hpull : Δp.interp = iprop((∃ x, Φ x) ∗ Δp'.interp))
    (h : ∀ x, MtEnvsEntails (.node (.leaf name (Φ x)) Δp') Δs Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  rw [hpull, mt_pers_sep_eq, mt_sep_assoc_eq]
  refine (sep_mono (intuitionistically_exists.mp.trans
    (Iris.BI.exists_elim fun x => wand_intro ?_)) .rfl).trans wand_elim_left
  rw [← mt_sep_assoc_eq, ← mt_pers_sep_eq]
  exact h x

theorem MtEnvsEntails.cases_pure_spatial {Δp Δs Δs' : MtEnv Extra} {φ : Prop}
    {Q : X86MtIPropFor Extra}
    (hpull : Δs.interp = iprop(⌜φ⌝ ∗ Δs'.interp))
    (h : φ → MtEnvsEntails Δp Δs' Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  rw [hpull, ← mt_sep_assoc_eq, mt_sep_comm_eq iprop(□ Δp.interp) iprop(⌜φ⌝), mt_sep_assoc_eq]
  exact ipm_sep_pure_elim_l h

theorem MtEnvsEntails.cases_pure_pers {Δp Δp' Δs : MtEnv Extra} {φ : Prop}
    {Q : X86MtIPropFor Extra}
    (hpull : Δp.interp = iprop(⌜φ⌝ ∗ Δp'.interp))
    (h : φ → MtEnvsEntails Δp' Δs Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  rw [hpull, mt_pers_sep_eq, mt_sep_assoc_eq]
  exact (sep_mono intuitionistically_elim .rfl).trans (ipm_sep_pure_elim_l h)

theorem MtEnvsEntails.cases_or_spatial {Δp Δs Δs' Δs1 Δs2 : MtEnv Extra}
    {A B Q : X86MtIPropFor Extra}
    (hpull : Δs.interp = iprop((A ∨ B) ∗ Δs'.interp))
    (h1 : Δs1.interp = iprop(A ∗ Δs'.interp))
    (h2 : Δs2.interp = iprop(B ∗ Δs'.interp))
    (hl : MtEnvsEntails Δp Δs1 Q) (hr : MtEnvsEntails Δp Δs2 Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at hl hr ⊢
  rw [hpull, ← mt_sep_assoc_eq, mt_sep_comm_eq iprop(□ Δp.interp) iprop(A ∨ B), mt_sep_assoc_eq]
  refine (sep_mono (or_elim (wand_intro ?_) (wand_intro ?_)) .rfl).trans wand_elim_left
  · rw [← mt_sep_assoc_eq, mt_sep_comm_eq A iprop(□ Δp.interp), mt_sep_assoc_eq, ← h1]; exact hl
  · rw [← mt_sep_assoc_eq, mt_sep_comm_eq B iprop(□ Δp.interp), mt_sep_assoc_eq, ← h2]; exact hr

theorem MtEnvsEntails.cases_or_pers {Δp Δp' Δp1 Δp2 Δs : MtEnv Extra}
    {A B Q : X86MtIPropFor Extra}
    (hpull : Δp.interp = iprop((A ∨ B) ∗ Δp'.interp))
    (h1 : Δp1.interp = iprop(A ∗ Δp'.interp))
    (h2 : Δp2.interp = iprop(B ∗ Δp'.interp))
    (hl : MtEnvsEntails Δp1 Δs Q) (hr : MtEnvsEntails Δp2 Δs Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at hl hr ⊢
  rw [hpull, mt_pers_sep_eq, mt_sep_assoc_eq]
  refine (sep_mono (intuitionistically_or.mp.trans (or_elim (wand_intro ?_) (wand_intro ?_))) .rfl).trans
    wand_elim_left
  · rw [← mt_sep_assoc_eq, ← mt_pers_sep_eq, ← h1]; exact hl
  · rw [← mt_sep_assoc_eq, ← mt_pers_sep_eq, ← h2]; exact hr

theorem MtEnvsEntails.cases_pers_of_spatial {Δp Δp' Δs Δs' : MtEnv Extra}
    {P Q : X86MtIPropFor Extra} [hp : Persistent P]
    (hpull : Δs.interp = iprop(P ∗ Δs'.interp))
    (hjoin : Δp'.interp = iprop(P ∗ Δp.interp))
    (h : MtEnvsEntails Δp' Δs' Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  rw [hpull]
  have hpBox : P ⊢ iprop(□ P) := and_intro (true_intro.trans true_emp.mp) hp.persistent
  refine (sep_mono .rfl (sep_mono hpBox .rfl)).trans ?_
  rw [← mt_sep_assoc_eq, mt_sep_comm_eq iprop(□ Δp.interp) iprop(□ P),
    ← mt_pers_sep_eq, ← hjoin]
  exact h

theorem MtEnvsEntails.cases_box_of_spatial {Δp Δp' Δs Δs' : MtEnv Extra}
    {P Q : X86MtIPropFor Extra}
    (hpull : Δs.interp = iprop(□ P ∗ Δs'.interp))
    (hjoin : Δp'.interp = iprop(P ∗ Δp.interp))
    (h : MtEnvsEntails Δp' Δs' Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  rw [hpull, ← mt_sep_assoc_eq, mt_sep_comm_eq iprop(□ Δp.interp) iprop(□ P),
    ← mt_pers_sep_eq, ← hjoin]
  exact h

-- Wand & Forall specialization / application rules
theorem MtEnvsEntails.spec_wand_spatial_spatial {Δp Δs Δs1 Δs2 Δs' : MtEnv Extra}
    {A B Q : X86MtIPropFor Extra}
    (hpullW : Δs.interp = iprop((A -∗ B) ∗ Δs1.interp))
    (hpullA : Δs1.interp = iprop(A ∗ Δs2.interp))
    (hjoin : Δs'.interp = iprop(B ∗ Δs2.interp))
    (h : MtEnvsEntails Δp Δs' Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  rw [hpullW, hpullA, ← mt_sep_assoc_eq iprop(A -∗ B) A Δs2.interp]
  exact (sep_mono .rfl (sep_mono wand_elim_left .rfl)).trans (by rw [← hjoin]; exact h)

theorem MtEnvsEntails.spec_wand_spatial_pers {Δp Δp' Δs Δs1 Δs' : MtEnv Extra}
    {A B Q : X86MtIPropFor Extra}
    (hpullW : Δs.interp = iprop((A -∗ B) ∗ Δs1.interp))
    (hpullA : Δp.interp = iprop(A ∗ Δp'.interp))
    (hjoin : Δs'.interp = iprop(B ∗ Δs1.interp))
    (h : MtEnvsEntails Δp Δs' Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  have hA : iprop(□ Δp.interp) ⊢ A := by
    rw [hpullA, mt_pers_sep_eq]; exact sep_elim_left.trans intuitionistically_elim
  rw [hpullW, mt_pers_dup_eq Δp.interp]
  refine (sep_mono (sep_mono .rfl hA) .rfl).trans ?_
  rw [mt_sep_assoc_eq, ← mt_sep_assoc_eq A iprop(A -∗ B) Δs1.interp]
  exact (sep_mono .rfl (sep_mono wand_elim_right .rfl)).trans (by rw [← hjoin]; exact h)

theorem MtEnvsEntails.spec_wand_pers_spatial {Δp Δp' Δs Δs1 Δs' : MtEnv Extra}
    {A B Q : X86MtIPropFor Extra}
    (hpullW : Δp.interp = iprop((A -∗ B) ∗ Δp'.interp))
    (hpullA : Δs.interp = iprop(A ∗ Δs1.interp))
    (hjoin : Δs'.interp = iprop(B ∗ Δs1.interp))
    (h : MtEnvsEntails Δp Δs' Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  have hW : iprop(□ Δp.interp) ⊢ iprop(A -∗ B) := by
    rw [hpullW, mt_pers_sep_eq]; exact sep_elim_left.trans intuitionistically_elim
  rw [hpullA, mt_pers_dup_eq Δp.interp]
  refine (sep_mono (sep_mono .rfl hW) .rfl).trans ?_
  rw [mt_sep_assoc_eq, ← mt_sep_assoc_eq iprop(A -∗ B) A Δs1.interp]
  exact (sep_mono .rfl (sep_mono wand_elim_left .rfl)).trans (by rw [← hjoin]; exact h)

theorem MtEnvsEntails.spec_wand_pers_pers {Δp Δp1 Δp2 Δs Δs' : MtEnv Extra}
    {A B Q : X86MtIPropFor Extra}
    (hpullW : Δp.interp = iprop((A -∗ B) ∗ Δp1.interp))
    (hpullA : Δp.interp = iprop(A ∗ Δp2.interp))
    (hjoin : Δs'.interp = iprop(B ∗ Δs.interp))
    (h : MtEnvsEntails Δp Δs' Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  have hW : iprop(□ Δp.interp) ⊢ iprop(A -∗ B) := by
    rw [hpullW, mt_pers_sep_eq]; exact sep_elim_left.trans intuitionistically_elim
  have hA : iprop(□ Δp.interp) ⊢ A := by
    rw [hpullA, mt_pers_sep_eq]; exact sep_elim_left.trans intuitionistically_elim
  have hB : iprop(□ Δp.interp) ⊢ B := by
    rw [mt_pers_dup_eq Δp.interp]; exact (sep_mono hW hA).trans wand_elim_left
  rw [mt_pers_dup_eq Δp.interp]
  refine (sep_mono (sep_mono .rfl hB) .rfl).trans ?_
  rw [mt_sep_assoc_eq, ← hjoin]
  exact h

theorem MtEnvsEntails.spec_forall_spatial {Δp Δs Δs1 Δs' : MtEnv Extra}
    {α : Sort _} {Φ : α → X86MtIPropFor Extra} {Q : X86MtIPropFor Extra}
    (x : α)
    (hpull : Δs.interp = iprop((∀ y, Φ y) ∗ Δs1.interp))
    (hjoin : Δs'.interp = iprop(Φ x ∗ Δs1.interp))
    (h : MtEnvsEntails Δp Δs' Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  rw [hpull]
  exact (sep_mono .rfl (sep_mono (forall_elim x) .rfl)).trans (by rw [← hjoin]; exact h)

theorem MtEnvsEntails.spec_forall_pers {Δp Δp1 Δs Δs' : MtEnv Extra}
    {α : Sort _} {Φ : α → X86MtIPropFor Extra} {Q : X86MtIPropFor Extra}
    (x : α)
    (hpull : Δp.interp = iprop((∀ y, Φ y) ∗ Δp1.interp))
    (hjoin : Δs'.interp = iprop(Φ x ∗ Δs.interp))
    (h : MtEnvsEntails Δp Δs' Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  have hF : iprop(□ Δp.interp) ⊢ Φ x := by
    rw [hpull, mt_pers_sep_eq]
    exact sep_elim_left.trans (intuitionistically_elim.trans (forall_elim x))
  rw [mt_pers_dup_eq Δp.interp]
  refine (sep_mono (sep_mono .rfl hF) .rfl).trans ?_
  rw [mt_sep_assoc_eq, ← hjoin]
  exact h

theorem MtEnvsEntails.apply_entails {Δp Δs : MtEnv Extra} {P Q : X86MtIPropFor Extra}
    (hle : P ⊢ Q) (h : MtEnvsEntails Δp Δs P) :
    MtEnvsEntails Δp Δs Q :=
  h.trans hle

theorem MtEnvsEntails.apply_wand_spatial {Δp Δs Δs' : MtEnv Extra} {A Q : X86MtIPropFor Extra}
    (hpull : Δs.interp = iprop((A -∗ Q) ∗ Δs'.interp))
    (h : MtEnvsEntails Δp Δs' A) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  rw [hpull, ← mt_sep_assoc_eq, mt_sep_comm_eq iprop(□ Δp.interp) iprop(A -∗ Q), mt_sep_assoc_eq]
  exact (sep_mono .rfl h).trans wand_elim_left

theorem MtEnvsEntails.apply_wand_pers {Δp Δp' Δs : MtEnv Extra} {A Q : X86MtIPropFor Extra}
    (hpull : Δp.interp = iprop((A -∗ Q) ∗ Δp'.interp))
    (h : MtEnvsEntails Δp Δs A) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  have hW : iprop(□ Δp.interp) ⊢ iprop(A -∗ Q) := by
    rw [hpull, mt_pers_sep_eq]; exact sep_elim_left.trans intuitionistically_elim
  rw [mt_pers_dup_eq Δp.interp, mt_sep_assoc_eq]
  exact (sep_mono hW h).trans wand_elim_left

-- Persistent borrowing for invariant opening
theorem MtEnvsEntails.borrow_pers {Δp Δp' Δs : MtEnv Extra} {P : X86MtIPropFor Extra}
    (hpull : Δp.interp = iprop(P ∗ Δp'.interp)) :
    iprop(□ Δp.interp ∗ Δs.interp) ⊢ iprop(P ∗ (□ Δp.interp ∗ Δs.interp)) := by
  have hp : iprop(□ Δp.interp) ⊢ P := by
    rw [hpull, mt_pers_sep_eq]; exact sep_elim_left.trans intuitionistically_elim
  conv => lhs; rw [mt_pers_dup_eq Δp.interp, mt_sep_assoc_eq]
  exact sep_mono hp .rfl

theorem MtEnvsEntails.borrow_spatial_pers {Δp Δs Δs' : MtEnv Extra} {P : X86MtIPropFor Extra}
    [hp : Persistent P] (hpull : Δs.interp = iprop(P ∗ Δs'.interp)) :
    iprop(□ Δp.interp ∗ Δs.interp) ⊢ iprop(P ∗ (□ Δp.interp ∗ Δs.interp)) := by
  have hdup : P ⊢ iprop(P ∗ P) := (and_intro .rfl .rfl).trans persistent_and_sep_mp
  have hs : Δs.interp ⊢ iprop(P ∗ Δs.interp) := by
    rw [hpull, ← mt_sep_assoc_eq]; exact sep_mono hdup .rfl
  refine (sep_mono .rfl hs).trans ?_
  rw [← mt_sep_assoc_eq, mt_sep_comm_eq iprop(□ Δp.interp) P, mt_sep_assoc_eq]

-- Invariant opening & allocation rules (`mt_inv`, `mt_inv_alloc`)
theorem MtEnvsEntails.inv_fupd_open {Δp Δs Δs' : MtEnv Extra} {N : Namespace} {E1 E2 : CoPset}
    {I Q : X86MtIPropFor Extra}
    (hinv : iprop(□ Δp.interp ∗ Δs.interp) ⊢ iprop(inv N I ∗ (□ Δp.interp ∗ Δs.interp)))
    (hsub : N.mask ⊆ E1)
    (hjoin : Δs'.interp = iprop((▷ I ∗ (▷ I -∗ |={E1 \ N.mask, E1}=> emp)) ∗ Δs.interp))
    (h : MtEnvsEntails Δp Δs' iprop(|={E1 \ N.mask, E2}=> Q)) :
    MtEnvsEntails Δp Δs iprop(|={E1, E2}=> Q) := by
  unfold MtEnvsEntails at h ⊢
  refine hinv.trans (((sep_mono (inv_open N E1 hsub I) .rfl).trans fupd_frame_r).trans ?_)
  refine (fupd_mono ?_).trans fupd_trans
  rw [← mt_sep_assoc_eq, mt_sep_comm_eq _ iprop(□ Δp.interp), mt_sep_assoc_eq]
  change iprop(□ Δp.interp ∗ ((▷ I ∗ (▷ I -∗ |={E1 \ N.mask, E1}=> emp)) ∗ Δs.interp)) ⊢
    iprop(|={E1 \ N.mask, E2}=> Q)
  rw [← hjoin]; exact h

theorem MtEnvsEntails.inv_fupd_open_timeless {Δp Δs Δs' : MtEnv Extra} {N : Namespace}
    {E1 E2 : CoPset} {I Q : X86MtIPropFor Extra} [Timeless I]
    (hinv : iprop(□ Δp.interp ∗ Δs.interp) ⊢ iprop(inv N I ∗ (□ Δp.interp ∗ Δs.interp)))
    (hsub : N.mask ⊆ E1)
    (hjoin : Δs'.interp = iprop((I ∗ (I -∗ |={E1 \ N.mask, E1}=> emp)) ∗ Δs.interp))
    (h : MtEnvsEntails Δp Δs' iprop(|={E1 \ N.mask, E2}=> Q)) :
    MtEnvsEntails Δp Δs iprop(|={E1, E2}=> Q) := by
  unfold MtEnvsEntails at h ⊢
  refine hinv.trans (((sep_mono (inv_open_timeless N E1 hsub I) .rfl).trans fupd_frame_r).trans ?_)
  refine (fupd_mono ?_).trans fupd_trans
  rw [← mt_sep_assoc_eq, mt_sep_comm_eq _ iprop(□ Δp.interp), mt_sep_assoc_eq]
  change iprop(□ Δp.interp ∗ ((I ∗ (I -∗ |={E1 \ N.mask, E1}=> emp)) ∗ Δs.interp)) ⊢
    iprop(|={E1 \ N.mask, E2}=> Q)
  rw [← hjoin]; exact h

theorem MtEnvsEntails.inv_fupd_open_lc {Δp Δs Δs1 Δs' : MtEnv Extra} {N : Namespace}
    {E1 E2 : CoPset} {I Q : X86MtIPropFor Extra}
    (hinv : iprop(□ Δp.interp ∗ Δs1.interp) ⊢ iprop(inv N I ∗ (□ Δp.interp ∗ Δs1.interp)))
    (hpullLc : Δs.interp = iprop((£ 1 : X86MtIPropFor Extra) ∗ Δs1.interp))
    (hsub : N.mask ⊆ E1)
    (hjoin : Δs'.interp = iprop((I ∗ (I -∗ |={E1 \ N.mask, E1}=> emp)) ∗ Δs1.interp))
    (h : MtEnvsEntails Δp Δs' iprop(|={E1 \ N.mask, E2}=> Q)) :
    MtEnvsEntails Δp Δs iprop(|={E1, E2}=> Q) := by
  unfold MtEnvsEntails at h ⊢
  rw [hpullLc, ← mt_sep_assoc_eq, mt_sep_comm_eq iprop(□ Δp.interp) iprop((£ 1 : X86MtIPropFor Extra)),
    mt_sep_assoc_eq]
  refine (sep_mono .rfl hinv).trans ?_
  rw [← mt_sep_assoc_eq, mt_sep_comm_eq iprop((£ 1 : X86MtIPropFor Extra)) iprop(inv N I)]
  refine ((sep_mono (inv_open_lc N E1 hsub I) .rfl).trans fupd_frame_r).trans ?_
  refine (fupd_mono ?_).trans fupd_trans
  rw [← mt_sep_assoc_eq, mt_sep_comm_eq _ iprop(□ Δp.interp), mt_sep_assoc_eq]
  change iprop(□ Δp.interp ∗ ((I ∗ (I -∗ |={E1 \ N.mask, E1}=> emp)) ∗ Δs1.interp)) ⊢
    iprop(|={E1 \ N.mask, E2}=> Q)
  rw [← hjoin]; exact h

theorem MtEnvsEntails.inv_wpOneStep_open {Δp Δs Δs' : MtEnv Extra}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop} {childWp : WpCarrier Extra}
    {tid : Tid} {N : X86.Concurrent.Namespace} {E : CoPset} {rip : BitVec 64}
    {I : X86MtIPropFor Extra} {Post : ThreadNext → X86MtIPropFor Extra}
    (hinv : iprop(□ Δp.interp ∗ Δs.interp) ⊢ iprop(inv N I ∗ (□ Δp.interp ∗ Δs.interp)))
    (hsub : N.mask ⊆ E)
    (hjoin : Δs'.interp = iprop(▷ I ∗ Δs.interp))
    (h : MtEnvsEntails Δp Δs'
      (wpOneStepStop prog stop childWp tid (E \ N.mask) rip
        (fun tn => iprop(|={E \ N.mask, E \ N.mask}=> (▷ I ∗ Post tn))) always cpuPre)) :
    MtEnvsEntails Δp Δs (wpOneStepStop prog stop childWp tid E rip Post always cpuPre) := by
  unfold MtEnvsEntails at h ⊢
  refine hinv.trans ((sep_mono .rfl (wand_intro ?_)).trans (wpOneStepStop_inv_fupd hsub))
  rw [mt_sep_assoc_eq, mt_sep_comm_eq Δs.interp iprop(▷ I), ← hjoin]; exact h

theorem MtEnvsEntails.inv_wpOneStep_open_timeless {Δp Δs Δs' : MtEnv Extra}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop} {childWp : WpCarrier Extra}
    {tid : Tid} {N : X86.Concurrent.Namespace} {E : CoPset} {rip : BitVec 64}
    {I : X86MtIPropFor Extra} [Timeless I] {Post : ThreadNext → X86MtIPropFor Extra}
    (hinv : iprop(□ Δp.interp ∗ Δs.interp) ⊢ iprop(inv N I ∗ (□ Δp.interp ∗ Δs.interp)))
    (hsub : N.mask ⊆ E)
    (hjoin : Δs'.interp = iprop(I ∗ Δs.interp))
    (h : MtEnvsEntails Δp Δs'
      (wpOneStepStop prog stop childWp tid (E \ N.mask) rip
        (fun tn => iprop(|={E \ N.mask, E \ N.mask}=> (I ∗ Post tn))) always cpuPre)) :
    MtEnvsEntails Δp Δs (wpOneStepStop prog stop childWp tid E rip Post always cpuPre) := by
  unfold MtEnvsEntails at h ⊢
  refine hinv.trans ((sep_mono .rfl (wand_intro ?_)).trans (wpOneStepStop_inv_timeless_fupd hsub))
  rw [mt_sep_assoc_eq, mt_sep_comm_eq Δs.interp I, ← hjoin]; exact h

theorem MtEnvsEntails.inv_wpOneStep_open_lc {Δp Δs Δs1 Δs' : MtEnv Extra}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop} {childWp : WpCarrier Extra}
    {tid : Tid} {N : X86.Concurrent.Namespace} {E : CoPset} {rip : BitVec 64}
    {I : X86MtIPropFor Extra} {Post : ThreadNext → X86MtIPropFor Extra}
    (hinv : iprop(□ Δp.interp ∗ Δs1.interp) ⊢ iprop(inv N I ∗ (□ Δp.interp ∗ Δs1.interp)))
    (hpullLc : Δs.interp = iprop((£ 1 : X86MtIPropFor Extra) ∗ Δs1.interp))
    (hsub : N.mask ⊆ E)
    (hjoin : Δs'.interp = iprop(I ∗ Δs1.interp))
    (h : MtEnvsEntails Δp Δs'
      (wpOneStepStop prog stop childWp tid (E \ N.mask) rip
        (fun tn => iprop(|={E \ N.mask, E \ N.mask}=> (I ∗ Post tn))) always cpuPre)) :
    MtEnvsEntails Δp Δs (wpOneStepStop prog stop childWp tid E rip Post always cpuPre) := by
  unfold MtEnvsEntails at h ⊢
  rw [hpullLc, ← mt_sep_assoc_eq, mt_sep_comm_eq iprop(□ Δp.interp) iprop((£ 1 : X86MtIPropFor Extra)),
    mt_sep_assoc_eq]
  refine (sep_mono .rfl hinv).trans ?_
  rw [← mt_sep_assoc_eq, mt_sep_comm_eq iprop((£ 1 : X86MtIPropFor Extra)) iprop(inv N I),
    mt_sep_assoc_eq]
  refine (sep_mono .rfl (sep_mono .rfl (wand_intro ?_))).trans (wpOneStepStop_inv_lc_fupd hsub)
  rw [mt_sep_assoc_eq, mt_sep_comm_eq Δs1.interp I, ← hjoin]; exact h

theorem MtEnvsEntails.fold_wpStop {Δp Δs : MtEnv Extra}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop} {tid : Tid} {E : CoPset} {rip : BitVec 64}
    (h : MtEnvsEntails Δp Δs
      (wpOneStepStop prog stop (wpStopCarrier prog stop always cpuPre) tid E rip
        (threadContOf (wpStopCarrier prog stop always cpuPre) tid E) always cpuPre)) :
    MtEnvsEntails Δp Δs (wpStop prog stop tid E rip always cpuPre) :=
  h.trans wpStop_fold

theorem MtEnvsEntails.inv_alloc_goal {Δp Δs : MtEnv Extra} {N : Namespace} {E : CoPset}
    {P : X86MtIPropFor Extra} (h : MtEnvsEntails Δp Δs P) :
    MtEnvsEntails Δp Δs iprop(|={E, E}=> inv N P) :=
  h.trans (inv_alloc_now N E P)

theorem MtEnvsEntails.inv_alloc_spatial {Δp Δp' Δs Δs' : MtEnv Extra} {N : Namespace} {E : CoPset}
    {P Q Q' : X86MtIPropFor Extra}
    [hm : MtElimModal iprop(|={E, E}=> inv N P) (inv N P) Q Q']
    (hpull : Δs.interp = iprop(P ∗ Δs'.interp))
    (hjoin : Δp'.interp = iprop(inv N P ∗ Δp.interp))
    (h : MtEnvsEntails Δp' Δs' Q') :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  rw [hpull, ← mt_sep_assoc_eq, mt_sep_comm_eq iprop(□ Δp.interp) P, mt_sep_assoc_eq]
  refine (sep_mono (inv_alloc_now N E P) .rfl).trans (hm.elim_modal ?_)
  have hpBox : inv N P ⊢ iprop(□ inv N P) :=
    and_intro (true_intro.trans true_emp.mp) (instPersistentInv N P).persistent
  refine (sep_mono hpBox .rfl).trans ?_
  rw [← mt_sep_assoc_eq, ← mt_pers_sep_eq, ← hjoin]
  exact h

theorem MtEnvsEntails.inv_alloc_later_spatial {Δp Δp' Δs Δs' : MtEnv Extra} {N : Namespace}
    {E : CoPset} {P Q Q' : X86MtIPropFor Extra}
    [hm : MtElimModal iprop(|={E, E}=> inv N P) (inv N P) Q Q']
    (hpull : Δs.interp = iprop(▷ P ∗ Δs'.interp))
    (hjoin : Δp'.interp = iprop(inv N P ∗ Δp.interp))
    (h : MtEnvsEntails Δp' Δs' Q') :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  rw [hpull, ← mt_sep_assoc_eq, mt_sep_comm_eq iprop(□ Δp.interp) iprop(▷ P), mt_sep_assoc_eq]
  refine (sep_mono (inv_alloc N E P) .rfl).trans (hm.elim_modal ?_)
  have hpBox : inv N P ⊢ iprop(□ inv N P) :=
    and_intro (true_intro.trans true_emp.mp) (instPersistentInv N P).persistent
  refine (sep_mono hpBox .rfl).trans ?_
  rw [← mt_sep_assoc_eq, ← mt_pers_sep_eq, ← hjoin]
  exact h

-- WP framing rules (`mt_wp_frame`)
theorem MtEnvsEntails.wp_frame_spatial {Δp Δs Δs' : MtEnv Extra}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop} {childWp : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {rip : BitVec 64}
    {Post : ThreadNext → X86MtIPropFor Extra} {R : X86MtIPropFor Extra}
    (hpull : Δs.interp = iprop(R ∗ Δs'.interp))
    (h : MtEnvsEntails Δp Δs'
      (wpOneStepStop prog stop childWp tid E rip (fun tn => iprop(R -∗ Post tn)) always cpuPre)) :
    MtEnvsEntails Δp Δs (wpOneStepStop prog stop childWp tid E rip Post always cpuPre) := by
  unfold MtEnvsEntails at h ⊢
  rw [hpull, ← mt_sep_assoc_eq, mt_sep_comm_eq iprop(□ Δp.interp) R, mt_sep_assoc_eq,
    mt_sep_comm_eq R]
  refine (sep_mono h .rfl).trans (wpOneStepStop_frame_r.trans ?_)
  exact wpOneStepStop_mono (fun _ _ _ => .rfl) fun _ => wand_elim_left

theorem MtEnvsEntails.wp_later_frame_spatial {Δp Δs Δs' : MtEnv Extra}
    {prog : X86.Program} {stop always : MtState → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop} {childWp : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {rip : BitVec 64}
    {Post : ThreadNext → X86MtIPropFor Extra} {R : X86MtIPropFor Extra}
    (hpull : Δs.interp = iprop(▷ R ∗ Δs'.interp))
    (h : MtEnvsEntails Δp Δs'
      (wpOneStepStop prog stop childWp tid E rip (fun tn => iprop(R -∗ Post tn)) always cpuPre)) :
    MtEnvsEntails Δp Δs (wpOneStepStop prog stop childWp tid E rip Post always cpuPre) := by
  unfold MtEnvsEntails at h ⊢
  rw [hpull, ← mt_sep_assoc_eq, mt_sep_comm_eq iprop(□ Δp.interp) iprop(▷ R), mt_sep_assoc_eq,
    mt_sep_comm_eq iprop(▷ R)]
  refine (sep_mono h .rfl).trans (wpOneStepStop_later_frame_r.trans ?_)
  exact wpOneStepStop_mono (fun _ _ _ => .rfl) fun _ => wand_elim_left

end EnvRules

end X86.Concurrent

end

/-! ## 4. Metaprogramming Engine, Pretty-Printer, & Tactics -/

public meta section

set_option autoImplicit false

namespace X86.Concurrent.IpmMeta

open Lean Meta Elab Tactic PrettyPrinter Delaborator SubExpr
open X86.Concurrent

/-- Pretty-printer for `MtEnv` entries. -/
private partial def delabMtEnvEntries : DelabM (Array (Name × Term)) := do
  let e ← getExpr
  match e.getAppFnArgs with
  | (``MtEnv.empty, #[_]) => return #[]
  | (``MtEnv.leaf, #[_, nameExpr, _]) =>
    let nm := match nameExpr with
      | .lit (.strVal s) => Name.mkSimple s
      | _ => Name.mkSimple "H"
    let pStx ← withNaryArg 2 delab
    return #[(nm, pStx)]
  | (``MtEnv.node, #[_, _, _]) =>
    let ls ← withNaryArg 1 delabMtEnvEntries
    let rs ← withNaryArg 2 delabMtEnvEntries
    return ls ++ rs
  | _ =>
    let pStx ← delab
    return #[(Name.mkSimple "?", pStx)]

@[app_delab X86.Concurrent.MtEnvsEntails]
def delabMtEnvsEntails : Delab := do
  let e ← getExpr
  guard <| e.isAppOfArity ``MtEnvsEntails 4
  let pers ← withNaryArg 1 delabMtEnvEntries
  let spat ← withNaryArg 2 delabMtEnvEntries
  let qStx ← withNaryArg 3 delab
  let mut pLines : Array (TSyntax `mtIpmPersLine) := #[]
  for (nm, pStx) in pers do
    let id := mkIdent nm
    pLines := pLines.push (← `(mtIpmPersLine| □ $id:ident : $pStx))
  let mut sLines : Array (TSyntax `mtIpmSpatLine) := #[]
  for (nm, pStx) in spat do
    let id := mkIdent nm
    sLines := sLines.push (← `(mtIpmSpatLine| $id:ident : $pStx))
  `(term| MT-IPM $pLines* ──────────────────────── $sLines* ⊢ $qStx)

/-! ### Expression Recognizers & `MtEnv` Tree Combinators -/

def parseMtEnvsEntails? (ty : Expr) : MetaM (Option (Expr × Expr × Expr × Expr)) := do
  let ty := (← instantiateMVars ty).consumeMData
  match ty.getAppFnArgs with
  | (``MtEnvsEntails, #[extra, Δp, Δs, q]) => return some (extra, Δp, Δs, q)
  | _ => return none

def isSep? (e : Expr) : Option (Expr × Expr) :=
  match e.consumeMData.getAppFnArgs with
  | (``Iris.BI.BIBase.sep, #[_, _, a, b]) => some (a, b)
  | _ => none

def isWand? (e : Expr) : Option (Expr × Expr) :=
  match e.consumeMData.getAppFnArgs with
  | (``Iris.BI.BIBase.wand, #[_, _, a, b]) => some (a, b)
  | _ => none

def isImp? (e : Expr) : Option (Expr × Expr) :=
  match e.consumeMData.getAppFnArgs with
  | (``Iris.BI.BIBase.imp, #[_, _, a, b]) => some (a, b)
  | _ => none

def isAnd? (e : Expr) : Option (Expr × Expr) :=
  match e.consumeMData.getAppFnArgs with
  | (``Iris.BI.BIBase.and, #[_, _, a, b]) => some (a, b)
  | _ => none

def isOr? (e : Expr) : Option (Expr × Expr) :=
  match e.consumeMData.getAppFnArgs with
  | (``Iris.BI.BIBase.or, #[_, _, a, b]) => some (a, b)
  | _ => none

def isPure? (e : Expr) : Option Expr :=
  match e.consumeMData.getAppFnArgs with
  | (``Iris.BI.BIBase.pure, #[_, _, φ]) => some φ
  | _ => none

def isEmp? (e : Expr) : Bool :=
  match e.consumeMData.getAppFnArgs with
  | (``Iris.BI.BIBase.emp, #[_, _]) => true
  | _ => false

def isBox? (e : Expr) : Option Expr :=
  match e.consumeMData.getAppFnArgs with
  | (``Iris.BI.intuitionistically, #[_, _, p]) => some p
  | _ => none

def isLater? (e : Expr) : Option Expr :=
  match e.consumeMData.getAppFnArgs with
  | (``Iris.BI.BIBase.later, #[_, _, p]) => some p
  | _ => none

def isExcept0? (e : Expr) : Option Expr :=
  match e.consumeMData.getAppFnArgs with
  | (``Iris.BI.BIBase.except0, #[_, _, p]) => some p
  | _ => none

def isBupd? (e : Expr) : Option Expr :=
  match e.consumeMData.getAppFnArgs with
  | (``Iris.BUpd.bupd, #[_, _, p]) => some p
  | _ => none

def isFupd? (e : Expr) : Option (Expr × Expr × Expr) :=
  match e.consumeMData.getAppFnArgs with
  | (``Iris.FUpd.fupd, #[_, _, e1, e2, p]) => some (e1, e2, p)
  | (``X86.Concurrent.fupd, #[_, e1, e2, p]) => some (e1, e2, p)
  | _ => none

def isForall? (e : Expr) : Option (Expr × Expr) :=
  match e.consumeMData.getAppFnArgs with
  | (``Iris.BI.BIBase.forall, #[_, _, α, Φ]) => some (α, Φ)
  | _ => none

def isExists? (e : Expr) : Option (Expr × Expr) :=
  match e.consumeMData.getAppFnArgs with
  | (``Iris.BI.BIBase.exists, #[_, _, α, Φ]) => some (α, Φ)
  | _ => none

def isInv? (e : Expr) : Option (Expr × Expr) :=
  match e.consumeMData.getAppFnArgs with
  | (``X86.Concurrent.inv, #[_, n, p]) => some (n, p)
  | _ => none

def mkMtEnvEmpty (extra : Expr) : Expr :=
  mkApp (mkConst ``MtEnv.empty) extra

def mkMtEnvLeaf (extra : Expr) (name : String) (p : Expr) : Expr :=
  mkAppN (mkConst ``MtEnv.leaf) #[extra, mkStrLit name, p]

def mkMtEnvNode (extra l r : Expr) : Expr :=
  mkAppN (mkConst ``MtEnv.node) #[extra, l, r]

def joinEnvClean (extra l r : Expr) : Expr × Expr :=
  if l.isAppOfArity ``MtEnv.empty 1 then
    (r, mkAppN (mkConst ``MtEnv.join_empty_left) #[extra, r])
  else if r.isAppOfArity ``MtEnv.empty 1 then
    (l, mkAppN (mkConst ``MtEnv.join_empty_right) #[extra, l])
  else
    (mkMtEnvNode extra l r, mkAppN (mkConst ``MtEnv.join_node) #[extra, l, r])

def addLeafClean (extra : Expr) (name : String) (p : Expr) (env : Expr) : Expr × Expr :=
  joinEnvClean extra (mkMtEnvLeaf extra name p) env

/-- `O(log n)` pull of the first leaf matching `pred name P`. -/
partial def pullEnvBy? (extra env : Expr) (pred : String → Expr → MetaM Bool) :
    MetaM (Option (String × Expr × Expr × Expr)) := do
  let env ← whnfR env
  match env.getAppFnArgs with
  | (``MtEnv.empty, #[_]) => return none
  | (``MtEnv.leaf, #[_, nameExpr, p]) =>
    let nm := match nameExpr with | .lit (.strVal s) => s | _ => "?"
    if ← pred nm p then
      return some (nm, p, mkMtEnvEmpty extra,
        mkAppN (mkConst ``MtEnv.pull_leaf) #[extra, nameExpr, p])
    else
      return none
  | (``MtEnv.node, #[_, l, r]) =>
    if let some (nm, p, l', hl) ← pullEnvBy? extra l pred then
      if l'.isAppOfArity ``MtEnv.empty 1 then
        return some (nm, p, r,
          mkAppN (mkConst ``MtEnv.pull_node_left_empty) #[extra, l, r, p, hl])
      else
        return some (nm, p, mkMtEnvNode extra l' r,
          mkAppN (mkConst ``MtEnv.pull_node_left) #[extra, l, l', r, p, hl])
    else if let some (nm, p, r', hr) ← pullEnvBy? extra r pred then
      if r'.isAppOfArity ``MtEnv.empty 1 then
        return some (nm, p, l,
          mkAppN (mkConst ``MtEnv.pull_node_right_empty) #[extra, l, r, p, hr])
      else
        return some (nm, p, mkMtEnvNode extra l r',
          mkAppN (mkConst ``MtEnv.pull_node_right) #[extra, l, r, r', p, hr])
    else
      return none
  | _ => return none

def pullEnvName? (extra env : Expr) (target : String) :
    MetaM (Option (Expr × Expr × Expr)) := do
  match ← pullEnvBy? extra env (fun n _ => pure (n == target)) with
  | some (_, p, env', prf) => return some (p, env', prf)
  | none => return none

/-- Partition `env` into `(leftEnv, rightEnv, proof : env.interp = leftEnv.interp ∗ rightEnv.interp)`. -/
partial def splitEnvBy (extra env : Expr) (inLeft : String → Bool) :
    MetaM (Expr × Expr × Expr) := do
  let env ← whnfR env
  match env.getAppFnArgs with
  | (``MtEnv.empty, #[_]) =>
    let e := mkMtEnvEmpty extra
    return (e, e, mkApp (mkConst ``MtEnv.split_empty) extra)
  | (``MtEnv.leaf, #[_, nameExpr, p]) =>
    let nm := match nameExpr with | .lit (.strVal s) => s | _ => "?"
    let e := mkMtEnvEmpty extra
    if inLeft nm then
      return (env, e, mkAppN (mkConst ``MtEnv.split_leaf_left) #[extra, nameExpr, p])
    else
      return (e, env, mkAppN (mkConst ``MtEnv.split_leaf_right) #[extra, nameExpr, p])
  | (``MtEnv.node, #[_, l, r]) =>
    let (l1, l2, hl) ← splitEnvBy extra l inLeft
    let (r1, r2, hr) ← splitEnvBy extra r inLeft
    let (leftE, h1) := joinEnvClean extra l1 r1
    let (rightE, h2) := joinEnvClean extra l2 r2
    let prf := mkAppN (mkConst ``MtEnv.split_node_clean)
      #[extra, l, l1, l2, r, r1, r2, leftE, rightE, hl, hr, h1, h2]
    return (leftE, rightE, prf)
  | _ =>
    let e := mkMtEnvEmpty extra
    return (env, e, mkAppN (mkConst ``MtEnv.join_empty_right) #[extra, env])

/-- Strip one outer `▷` from every `▷ P` leaf in `env` (`O(n)`). -/
partial def stripLaterEnv (extra env : Expr) : MetaM (Expr × Expr) := do
  let env ← whnfR env
  match env.getAppFnArgs with
  | (``MtEnv.empty, #[_]) =>
    return (env, mkApp (mkConst ``MtEnv.stripLater_empty) extra)
  | (``MtEnv.leaf, #[_, nameExpr, p]) =>
    let p ← instantiateMVars p
    if let some inner := isLater? p then
      let nm := match nameExpr with | .lit (.strVal s) => s | _ => "?"
      return (mkMtEnvLeaf extra nm inner,
        mkAppN (mkConst ``MtEnv.stripLater_leaf_later) #[extra, nameExpr, inner])
    else
      return (env, mkAppN (mkConst ``MtEnv.stripLater_leaf_keep) #[extra, nameExpr, p])
  | (``MtEnv.node, #[_, l, r]) =>
    let (l', hl) ← stripLaterEnv extra l
    let (r', hr) ← stripLaterEnv extra r
    return (mkMtEnvNode extra l' r',
      mkAppN (mkConst ``MtEnv.stripLater_node) #[extra, l, l', r, r', hl, hr])
  | _ =>
    return (env, ← mkAppM ``Iris.BI.later_intro #[mkAppN (mkConst ``MtEnv.interp) #[extra, env]])

def mkPropTy (extra : Expr) : Expr :=
  mkApp (mkConst ``X86.Concurrent.X86MtIPropFor) extra

def mkSepHead (extra : Expr) : MetaM Expr :=
  mkAppOptM ``Iris.BI.BIBase.sep #[some (mkPropTy extra), none]

def mkEntailsRfl (extra p : Expr) : MetaM Expr :=
  mkAppOptM ``Iris.BI.BIBase.Entails.rfl #[some (mkPropTy extra), none, some p]

def mkLc1 (extra : Expr) : MetaM Expr :=
  mkAppOptM ``Iris.LaterCredits.lc #[some (mkPropTy extra), none, some (mkNatLit 1)]

def atomsMatch (a b : Expr) : MetaM Bool := do
  if ← withTransparency .reducible (isDefEq a b) then return true
  isDefEq a b

/-- Right-associate nested `∗` and drop `emp` units, returning `(e', proof : e = e')`. -/
partial def normSepAssoc (extra e : Expr) : MetaM (Expr × Expr) := do
  let e ← instantiateMVars e
  let some (a, b) := isSep? e
    | return (e, ← mkEqRefl e)
  let (a', ha) ← normSepAssoc extra a
  let (b', hb) ← normSepAssoc extra b
  let sepHead ← mkSepHead extra
  let e1 ← mkAppM ``Iris.BI.BIBase.sep #[a', b']
  let h1 ← mkEqTrans (← mkCongrFun (← mkCongrArg sepHead ha) b) (← mkCongrArg (mkApp sepHead a') hb)
  if isEmp? a' then
    let h2 := mkAppN (mkConst ``mt_emp_sep_eq) #[extra, b']
    return (b', ← mkEqTrans h1 h2)
  if isEmp? b' then
    let h2 := mkAppN (mkConst ``mt_sep_emp_eq) #[extra, a']
    return (a', ← mkEqTrans h1 h2)
  if let some (x, y) := isSep? a' then
    let hAssoc := mkAppN (mkConst ``mt_sep_assoc_eq) #[extra, x, y, b']
    let yb ← mkAppM ``Iris.BI.BIBase.sep #[y, b']
    let (yb', hyb) ← normSepAssoc extra yb
    let res ← mkAppM ``Iris.BI.BIBase.sep #[x, yb']
    let h3 ← mkCongrArg (mkApp sepHead x) hyb
    return (res, ← mkEqTrans h1 (← mkEqTrans hAssoc h3))
  return (e1, h1)

/-- Collect existing hypothesis names from an `MtEnv` for fresh name generation. -/
partial def collectEnvNames (env : Expr) : MetaM (Array String) := do
  let env ← whnfR env
  match env.getAppFnArgs with
  | (``MtEnv.leaf, #[_, nameExpr, _]) =>
    return #[match nameExpr with | .lit (.strVal s) => s | _ => "?"]
  | (``MtEnv.node, #[_, l, r]) =>
    return (← collectEnvNames l) ++ (← collectEnvNames r)
  | _ => return #[]

def freshHypName (Δp Δs : Expr) (base : String := "H") : MetaM String := do
  let used := (← collectEnvNames Δp) ++ (← collectEnvNames Δs)
  if !used.contains base then return base
  for i in List.range 256 do
    let cand := s!"{base}{i}"
    if !used.contains cand then return cand
  return s!"{base}_fresh"

/-- Pull first leaf matching `target` from `Δp` (preferred) or `Δs`. -/
def findMatchingHyp? (extra Δp Δs target : Expr) (onlyNames? : Option (Array String) := none) :
    MetaM (Option (Bool × Expr × Expr × Expr)) := do
  let allowed (n : String) : Bool :=
    match onlyNames? with | none => true | some ns => ns.contains n
  if let some (_, p, rem, hpull) ← pullEnvBy? extra Δp (fun n p => do
      if !allowed n then return false
      atomsMatch p target) then
    return some (true, p, rem, hpull)
  if let some (_, p, rem, hpull) ← pullEnvBy? extra Δs (fun n p => do
      if !allowed n then return false
      atomsMatch p target) then
    return some (false, p, rem, hpull)
  return none

/-- Borrow a persistent atom `P` (via `Δp` or persistent leaf in `Δs`) without consuming it. -/
def borrowPersistentAtom? (extra Δp Δs : Expr) (pred : String → Expr → MetaM Bool) :
    MetaM (Option (Expr × Expr)) := do
  if let some (_, p, rem, hpull) ← pullEnvBy? extra Δp pred then
    let prf := mkAppN (mkConst ``MtEnvsEntails.borrow_pers) #[extra, Δp, rem, Δs, p, hpull]
    return some (p, prf)
  if let some (_, p, rem, hpull) ← pullEnvBy? extra Δs pred then
    let persTy ← mkAppM ``Iris.BI.Persistent #[p]
    if let some inst ← synthInstance? persTy then
      let prf := mkAppN (mkConst ``MtEnvsEntails.borrow_spatial_pers)
        #[extra, Δp, Δs, rem, p, inst, hpull]
      return some (p, prf)
  return none

/-- Extract `Extra` from `X86MtIPropFor Extra`, `X86MtIProp`, or unfolded `Iris.IProp`/`Iris.UPred`. -/
def extractExtra? (propTy : Expr) : MetaM (Option Expr) := do
  let check (ty : Expr) : MetaM (Option Expr) := do
    match ty.consumeMData.getAppFnArgs with
    | (``X86.Concurrent.X86MtIPropFor, #[extra]) => return some extra
    | (``X86.Concurrent.X86MtIProp, #[]) => return some (mkConst ``X86.Concurrent.emptyExtra)
    | (``Iris.IProp, #[gf]) =>
      match (← whnfR gf).consumeMData.getAppFnArgs with
      | (``X86.Concurrent.X86MtGF, #[extra]) => return some extra
      | _ => return none
    | (``Iris.UPred, #[_, _, m]) =>
      match (← whnfR m).consumeMData.getAppFnArgs with
      | (``Iris.IResUR, #[gf]) =>
        match (← whnfR gf).consumeMData.getAppFnArgs with
        | (``X86.Concurrent.X86MtGF, #[extra]) => return some extra
        | _ => return none
      | _ => return none
    | _ => return none
  if let some e ← check propTy then return some e
  check (← whnfR propTy)

/-- Enter `MtEnvsEntails` from `P ⊢ Q` (or `emp ⊢ Q`). -/
def ensureMtIpmGoal (mvarId : MVarId) (initName : String := "H") :
    MetaM (MVarId × Option String) := mvarId.withContext do
  let ty := (← instantiateMVars (← mvarId.getType)).consumeMData
  if (← parseMtEnvsEntails? ty).isSome then
    return (mvarId, none)
  let tyR ← whnfR ty
  match tyR.getAppFnArgs with
  | (``Iris.BI.BIBase.Entails, #[propTy, _, p, q]) =>
    let some extra ← extractExtra? propTy
      | throwError "mt_start: goal carrier `{propTy}` is not `X86MtIPropFor Extra`"
    if isEmp? p then
      let lem := mkAppN (mkConst ``MtEnvsEntails.start_emp) #[extra, q]
      let [g] ← mvarId.apply lem | throwError "mt_start: unexpected subgoals for emp ⊢ Q"
      return (g, none)
    else
      let lem := mkAppN (mkConst ``MtEnvsEntails.start_entails) #[extra, p, q, mkStrLit initName]
      let [g] ← mvarId.apply lem | throwError "mt_start: unexpected subgoals for P ⊢ Q"
      return (g, some initName)
  | _ => throwError "mt_start: expected `P ⊢ Q` over `X86MtIPropFor Extra`, got `{ty}`"

/-- Try discharging a pure side-condition goal (`N.mask ⊆ E`, `rfl`, etc.). -/
def trySolveSideCond (g : MVarId) : TacticM Bool := do
  let saved ← saveState
  try
    let rest ← Tactic.run g do
      evalTactic (← `(tactic| first
        | rfl
        | assumption
        | exact X86.Concurrent.Namespace.sub_top _
        | exact X86.Concurrent.nsLeft_sub _
        | exact X86.Concurrent.nsRight_sub _
        | exact X86.Concurrent.nsChild_sub _ _
        | exact X86.Concurrent.nsRight_sub_diff_nsLeft _
        | decide
        | omega
        | simp))
    if rest.isEmpty then return true
    restoreState saved
    return false
  catch _ =>
    restoreState saved
    return false

/-! ### Framing Engine (`mt_frame`) -/

private partial def pullFrameableConjunct? (extra Q : Expr) (canFrame : Expr → TacticM Bool) :
    TacticM (Option (Expr × Expr × Expr)) := do
  let Q ← instantiateMVars Q
  if let some (a, b) := isSep? Q then
    if ← canFrame a then
      return some (a, b, mkAppN (mkConst ``MtEnvsEntails.goal_pull_here_l) #[extra, a, b])
    if let some (t, r, h) ← pullFrameableConjunct? extra a canFrame then
      let rb ← mkAppM ``Iris.BI.BIBase.sep #[r, b]
      return some (t, rb, mkAppN (mkConst ``MtEnvsEntails.goal_pull_in_l) #[extra, a, b, t, r, h])
    if ← canFrame b then
      return some (b, a, mkAppN (mkConst ``MtEnvsEntails.goal_pull_here_r) #[extra, a, b])
    if let some (t, r, h) ← pullFrameableConjunct? extra b canFrame then
      let ar ← mkAppM ``Iris.BI.BIBase.sep #[a, r]
      return some (t, ar, mkAppN (mkConst ``MtEnvsEntails.goal_pull_in_r) #[extra, a, b, t, r, h])
  return none

partial def mtFrameCore (mvarId : MVarId) (onlyNames? : Option (Array String) := none) :
    TacticM (List MVarId) := mvarId.withContext do
  let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← mvarId.getType)
    | return [mvarId]
  let Q ← instantiateMVars Q
  if isEmp? Q then
    let _ ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.emp_intro) #[extra, Δp, Δs])
    return []
  if let some (isPers, p, rem, hpull) ← findMatchingHyp? extra Δp Δs Q onlyNames? then
    let rflPrf ← mkEntailsRfl extra p
    let prf := if isPers then
      mkAppN (mkConst ``MtEnvsEntails.exact_pers) #[extra, Δp, rem, Δs, p, Q, hpull, rflPrf]
    else
      mkAppN (mkConst ``MtEnvsEntails.exact_spatial) #[extra, Δp, Δs, rem, p, Q, hpull, rflPrf]
    let _ ← mvarId.apply prf
    return []
  if (isSep? Q).isSome then
    let canFrame (t : Expr) : TacticM Bool := do
      if isEmp? t then return false
      return (← findMatchingHyp? extra Δp Δs t onlyNames?).isSome
    if let some (t, r, hpullQ) ← pullFrameableConjunct? extra Q canFrame then
      let some (isPers, p, rem, hpullH) ← findMatchingHyp? extra Δp Δs t onlyNames?
        | return [mvarId]
      let tr ← mkAppM ``Iris.BI.BIBase.sep #[t, r]
      let [g1] ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.rewrite_goal)
          #[extra, Δp, Δs, Q, tr, hpullQ])
        | return [mvarId]
      let frameLem := if isPers then
        mkAppN (mkConst ``MtEnvsEntails.frame_pers) #[extra, Δp, rem, Δs, p, r, hpullH]
      else
        mkAppN (mkConst ``MtEnvsEntails.frame_spatial) #[extra, Δp, Δs, rem, p, r, hpullH]
      let [g2] ← g1.apply frameLem | return [g1]
      return ← mtFrameCore g2 onlyNames?
  return [mvarId]

/-! ### Pattern Destructuring (`mt_cases`) & Introduction (`mt_intro` / `mt_intros`) -/

partial def mtCasesCore (mvarId : MVarId) (hName : String) (pat : TSyntax `mtPat) :
    TacticM (List MVarId) := mvarId.withContext do
  let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← mvarId.getType)
    | throwError "mt_cases: goal is not in `MtEnvsEntails` form (run `mt_start` first)"
  match pat with
  | `(mtPat| _) =>
    if let some (p, Δs', hpull) ← pullEnvName? extra Δs hName then
      return ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.drop_spatial)
        #[extra, Δp, Δs, Δs', p, Q, hpull])
    else if let some (p, Δp', hpull) ← pullEnvName? extra Δp hName then
      return ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.drop_pers)
        #[extra, Δp, Δp', Δs, p, Q, hpull])
    return [mvarId]
  | `(mtPat| $id:ident) =>
    let newNm := id.getId.toString
    if newNm == hName then return [mvarId]
    if let some (p, Δs', hpull) ← pullEnvName? extra Δs hName then
      let (Δs'', hjoin) := addLeafClean extra newNm p Δs'
      return ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.rename_spatial)
        #[extra, Δp, Δs, Δs', Δs'', p, Q, hpull, hjoin])
    else if let some (p, Δp', hpull) ← pullEnvName? extra Δp hName then
      let (Δp'', hjoin) := addLeafClean extra newNm p Δp'
      return ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.rename_pers)
        #[extra, Δp, Δp', Δp'', Δs, p, Q, hpull, hjoin])
    return [mvarId]
  | `(mtPat| #$id:ident) =>
    let newNm := id.getId.toString
    if let some (p, Δs', hpull) ← pullEnvName? extra Δs hName then
      if let some inner := isBox? p then
        let (Δp', hjoin) := addLeafClean extra newNm inner Δp
        return ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.cases_box_of_spatial)
          #[extra, Δp, Δp', Δs, Δs', inner, Q, hpull, hjoin])
      else
        let persTy ← mkAppM ``Iris.BI.Persistent #[p]
        let some inst ← synthInstance? persTy
          | throwError "mt_cases #{newNm}: `{p}` is not `Persistent`"
        let (Δp', hjoin) := addLeafClean extra newNm p Δp
        return ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.cases_pers_of_spatial)
          #[extra, Δp, Δp', Δs, Δs', p, Q, inst, hpull, hjoin])
    else if let some (p, Δp', hpull) ← pullEnvName? extra Δp hName then
      if newNm == hName then return [mvarId]
      let (Δp'', hjoin) := addLeafClean extra newNm p Δp'
      return ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.rename_pers)
        #[extra, Δp, Δp', Δp'', Δs, p, Q, hpull, hjoin])
    else
      throwError "mt_cases: hypothesis `{hName}` not found"
  | `(mtPat| %$id:ident) =>
    if let some (p, Δs', hpull) ← pullEnvName? extra Δs hName then
      let some φ := isPure? p | throwError "mt_cases %{id}: `{hName}` is not pure `⌜φ⌝`"
      let [g] ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.cases_pure_spatial)
        #[extra, Δp, Δs, Δs', φ, Q, hpull]) | throwError "mt_cases: unexpected subgoals"
      let (_, g') ← g.intro id.getId
      return [g']
    else if let some (p, Δp', hpull) ← pullEnvName? extra Δp hName then
      let some φ := isPure? p | throwError "mt_cases %{id}: `{hName}` is not pure `⌜φ⌝`"
      let [g] ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.cases_pure_pers)
        #[extra, Δp, Δp', Δs, φ, Q, hpull]) | throwError "mt_cases: unexpected subgoals"
      let (_, g') ← g.intro id.getId
      return [g']
    else
      throwError "mt_cases: hypothesis `{hName}` not found"
  | `(mtPat| ⟨$p1:mtPat, $p2:mtPat⟩) =>
    let mkFreshName (p : TSyntax `mtPat) (fallback : String) : String :=
      match p with | `(mtPat| $id:ident) => id.getId.toString | _ => fallback
    if let some (p, Δs', hpull) ← pullEnvName? extra Δs hName then
      if let some (a, b) := isSep? p then
        let n1 := mkFreshName p1 (hName ++ "_1")
        let n2 := mkFreshName p2 (hName ++ "_2")
        let (Δs12, h12) := joinEnvClean extra (mkMtEnvLeaf extra n1 a) (mkMtEnvLeaf extra n2 b)
        let (Δs'', hjoin0) := joinEnvClean extra Δs12 Δs'
        let sepHead ← mkSepHead extra
        let hjoin ← mkEqTrans hjoin0
          (← mkCongrFun (← mkCongrArg sepHead h12) (mkAppN (mkConst ``MtEnv.interp) #[extra, Δs']))
        let [g] ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.cases_sep_spatial)
          #[extra, Δp, Δs, Δs', Δs'', a, b, Q, hpull, hjoin])
          | throwError "mt_cases: unexpected subgoals"
        let gs1 ← match p1 with | `(mtPat| $_:ident) => pure [g] | _ => mtCasesCore g n1 p1
        let mut out := #[]
        for g1 in gs1 do
          let gs2 ← match p2 with | `(mtPat| $_:ident) => pure [g1] | _ => mtCasesCore g1 n2 p2
          out := out ++ gs2.toArray
        return out.toList
      else if let some (a, b) := isAnd? p then
        match p1 with
        | `(mtPat| _) =>
          let n2 := mkFreshName p2 (hName ++ "_2")
          let (Δs'', hjoin) := addLeafClean extra n2 b Δs'
          let [g] ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.cases_and_spatial_r)
            #[extra, Δp, Δs, Δs', Δs'', a, b, Q, hpull, hjoin])
            | throwError "mt_cases: unexpected subgoals"
          match p2 with | `(mtPat| $_:ident) => return [g] | _ => return ← mtCasesCore g n2 p2
        | _ =>
          match p2 with
          | `(mtPat| _) =>
            let n1 := mkFreshName p1 (hName ++ "_1")
            let (Δs'', hjoin) := addLeafClean extra n1 a Δs'
            let [g] ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.cases_and_spatial)
              #[extra, Δp, Δs, Δs', Δs'', a, b, Q, hpull, hjoin])
              | throwError "mt_cases: unexpected subgoals"
            match p1 with | `(mtPat| $_:ident) => return [g] | _ => return ← mtCasesCore g n1 p1
          | _ =>
            throwError "mt_cases ⟨_, _⟩: spatial `∧` can only project one side (`⟨h, _⟩` or `⟨_, h⟩`)"
      else if let some (α, Φ) := isExists? p then
        let xId : Name := match p1 with
          | `(mtPat| %$id:ident) => id.getId
          | `(mtPat| $id:ident) => id.getId
          | _ => `x
        let n2 := mkFreshName p2 hName
        let lem ← mkAppOptM ``MtEnvsEntails.cases_exists_spatial
          #[some extra, some Δp, some Δs, some Δs', some α, some Φ, some Q, some (mkStrLit n2),
            some hpull]
        let [g] ← mvarId.apply lem | throwError "mt_cases: unexpected subgoals"
        let (_, g1) ← g.intro xId
        match p2 with | `(mtPat| $_:ident) => return [g1] | _ => return ← mtCasesCore g1 n2 p2
      else
        throwError "mt_cases ⟨_, _⟩: `{hName}` has type `{p}` (expected `∗`, `∧`, or `∃`)"
    else if let some (p, Δp', hpull) ← pullEnvName? extra Δp hName then
      if let some (a, b) := isSep? p then
        let n1 := mkFreshName p1 (hName ++ "_1")
        let n2 := mkFreshName p2 (hName ++ "_2")
        let (Δp12, h12) := joinEnvClean extra (mkMtEnvLeaf extra n1 a) (mkMtEnvLeaf extra n2 b)
        let (Δp'', hjoin0) := joinEnvClean extra Δp12 Δp'
        let sepHead ← mkSepHead extra
        let hjoin ← mkEqTrans hjoin0
          (← mkCongrFun (← mkCongrArg sepHead h12) (mkAppN (mkConst ``MtEnv.interp) #[extra, Δp']))
        let [g] ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.cases_sep_pers)
          #[extra, Δp, Δp', Δp'', Δs, a, b, Q, hpull, hjoin])
          | throwError "mt_cases: unexpected subgoals"
        let gs1 ← match p1 with | `(mtPat| $_:ident) => pure [g] | _ => mtCasesCore g n1 p1
        let mut out := #[]
        for g1 in gs1 do
          let gs2 ← match p2 with | `(mtPat| $_:ident) => pure [g1] | _ => mtCasesCore g1 n2 p2
          out := out ++ gs2.toArray
        return out.toList
      else if let some (a, b) := isAnd? p then
        let n1 := mkFreshName p1 (hName ++ "_1")
        let n2 := mkFreshName p2 (hName ++ "_2")
        let (Δp12, h12) := joinEnvClean extra (mkMtEnvLeaf extra n1 a) (mkMtEnvLeaf extra n2 b)
        let (Δp'', hjoin0) := joinEnvClean extra Δp12 Δp'
        let sepHead ← mkSepHead extra
        let hjoin ← mkEqTrans hjoin0
          (← mkCongrFun (← mkCongrArg sepHead h12) (mkAppN (mkConst ``MtEnv.interp) #[extra, Δp']))
        let [g] ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.cases_and_pers)
          #[extra, Δp, Δp', Δp'', Δs, a, b, Q, hpull, hjoin])
          | throwError "mt_cases: unexpected subgoals"
        let gs1 ← match p1 with | `(mtPat| $_:ident) => pure [g] | _ => mtCasesCore g n1 p1
        let mut out := #[]
        for g1 in gs1 do
          let gs2 ← match p2 with | `(mtPat| $_:ident) => pure [g1] | _ => mtCasesCore g1 n2 p2
          out := out ++ gs2.toArray
        return out.toList
      else if let some (α, Φ) := isExists? p then
        let xId : Name := match p1 with
          | `(mtPat| %$id:ident) => id.getId
          | `(mtPat| $id:ident) => id.getId
          | _ => `x
        let n2 := mkFreshName p2 hName
        let lem ← mkAppOptM ``MtEnvsEntails.cases_exists_pers
          #[some extra, some Δp, some Δp', some Δs, some α, some Φ, some Q, some (mkStrLit n2),
            some hpull]
        let [g] ← mvarId.apply lem | throwError "mt_cases: unexpected subgoals"
        let (_, g1) ← g.intro xId
        match p2 with | `(mtPat| $_:ident) => return [g1] | _ => return ← mtCasesCore g1 n2 p2
      else
        throwError "mt_cases ⟨_, _⟩: persistent `{hName}` has type `{p}` (expected `∗`, `∧`, or `∃`)"
    else
      throwError "mt_cases: hypothesis `{hName}` not found"
  | `(mtPat| ($p1:mtPat | $p2:mtPat)) =>
    let mkFreshName (p : TSyntax `mtPat) (fallback : String) : String :=
      match p with | `(mtPat| $id:ident) => id.getId.toString | _ => fallback
    if let some (p, Δs', hpull) ← pullEnvName? extra Δs hName then
      let some (a, b) := isOr? p | throwError "mt_cases (_ | _): `{hName}` is not a disjunction `∨`"
      let n1 := mkFreshName p1 (hName ++ "_l")
      let n2 := mkFreshName p2 (hName ++ "_r")
      let (Δs1, h1) := addLeafClean extra n1 a Δs'
      let (Δs2, h2) := addLeafClean extra n2 b Δs'
      let [gl, gr] ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.cases_or_spatial)
        #[extra, Δp, Δs, Δs', Δs1, Δs2, a, b, Q, hpull, h1, h2])
        | throwError "mt_cases: unexpected subgoals for `∨`"
      let gls ← match p1 with | `(mtPat| $_:ident) => pure [gl] | _ => mtCasesCore gl n1 p1
      let grs ← match p2 with | `(mtPat| $_:ident) => pure [gr] | _ => mtCasesCore gr n2 p2
      return gls ++ grs
    else if let some (p, Δp', hpull) ← pullEnvName? extra Δp hName then
      let some (a, b) := isOr? p | throwError "mt_cases (_ | _): persistent `{hName}` is not `∨`"
      let n1 := mkFreshName p1 (hName ++ "_l")
      let n2 := mkFreshName p2 (hName ++ "_r")
      let (Δp1, h1) := addLeafClean extra n1 a Δp'
      let (Δp2, h2) := addLeafClean extra n2 b Δp'
      let [gl, gr] ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.cases_or_pers)
        #[extra, Δp, Δp', Δp1, Δp2, Δs, a, b, Q, hpull, h1, h2])
        | throwError "mt_cases: unexpected subgoals for `∨`"
      let gls ← match p1 with | `(mtPat| $_:ident) => pure [gl] | _ => mtCasesCore gl n1 p1
      let grs ← match p2 with | `(mtPat| $_:ident) => pure [gr] | _ => mtCasesCore gr n2 p2
      return gls ++ grs
    else
      throwError "mt_cases: hypothesis `{hName}` not found"
  | _ => throwError "mt_cases: unsupported pattern"

def mtIntroOne (mvarId : MVarId) (pat : TSyntax `mtPat) : TacticM (List MVarId) :=
  mvarId.withContext do
    let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← mvarId.getType)
      | throwError "mt_intro: goal is not in `MtEnvsEntails` form (run `mt_start` first)"
    let Q ← instantiateMVars Q
    match pat with
    | `(mtPat| %$id:ident) =>
      if let some (α, Φ) := isForall? Q then
        let lem ← mkAppOptM ``MtEnvsEntails.intro_forall
          #[some extra, some Δp, some Δs, some α, some Φ]
        let [g] ← mvarId.apply lem | throwError "mt_intro: unexpected subgoals for `∀`"
        let (_, g') ← g.intro id.getId
        return [g']
      else if let some (a, b) := isWand? Q then
        let some φ := isPure? a | throwError "mt_intro %{id}: wand premise `{a}` is not pure `⌜φ⌝`"
        let [g] ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.intro_wand_pure)
          #[extra, Δp, Δs, φ, b]) | throwError "mt_intro: unexpected subgoals"
        let (_, g') ← g.intro id.getId
        return [g']
      else if let some (a, b) := isImp? Q then
        let some φ := isPure? a | throwError "mt_intro %{id}: imp premise `{a}` is not pure `⌜φ⌝`"
        let [g] ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.intro_imp_pure)
          #[extra, Δp, Δs, φ, b]) | throwError "mt_intro: unexpected subgoals"
        let (_, g') ← g.intro id.getId
        return [g']
      else
        throwError "mt_intro %{id}: expected `∀`, `⌜φ⌝ -∗`, or `⌜φ⌝ →`, got `{Q}`"
    | `(mtPat| _) =>
      let some (a, b) := isWand? Q | throwError "mt_intro _: expected wand `-∗`, got `{Q}`"
      return ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.intro_wand_discard)
        #[extra, Δp, Δs, a, b])
    | `(mtPat| #$id:ident) =>
      let some (a, b) := isWand? Q | throwError "mt_intro #{id}: expected wand `-∗`, got `{Q}`"
      let nm := id.getId.toString
      if let some inner := isBox? a then
        let (Δp', hjoin) := addLeafClean extra nm inner Δp
        return ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.intro_wand_box)
          #[extra, Δp, Δp', Δs, inner, b, hjoin])
      else
        let persTy ← mkAppM ``Iris.BI.Persistent #[a]
        let some inst ← synthInstance? persTy
          | throwError "mt_intro #{id}: `{a}` is not `Persistent`"
        let (Δp', hjoin) := addLeafClean extra nm a Δp
        return ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.intro_wand_pers)
          #[extra, Δp, Δp', Δs, a, b, inst, hjoin])
    | `(mtPat| $id:ident) =>
      let some (a, b) := isWand? Q | throwError "mt_intro {id}: expected wand `-∗`, got `{Q}`"
      let nm := id.getId.toString
      let (Δs', hjoin) := addLeafClean extra nm a Δs
      return ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.intro_wand)
        #[extra, Δp, Δs, Δs', a, b, hjoin])
    | _ =>
      let some (a, b) := isWand? Q | throwError "mt_intro: expected wand `-∗`, got `{Q}`"
      let tmp := "__mt_intro_tmp"
      let (Δs', hjoin) := addLeafClean extra tmp a Δs
      let [g] ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.intro_wand)
        #[extra, Δp, Δs, Δs', a, b, hjoin]) | throwError "mt_intro: unexpected subgoals"
      mtCasesCore g tmp pat

/-! ### Core Engines (`mt_mod`, `mt_next`, `mt_inv`, `mt_inv_alloc`, `mt_wp_frame`) -/

def mtNextCore (mvarId : MVarId) : TacticM (List MVarId) := mvarId.withContext do
  let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← mvarId.getType)
    | throwError "mt_next: goal is not in `MtEnvsEntails` form"
  let some qInner := isLater? (← instantiateMVars Q)
    | throwError "mt_next: goal `{Q}` is not a later `▷ Q`"
  let (Δp', hp) ← stripLaterEnv extra Δp
  let (Δs', hs) ← stripLaterEnv extra Δs
  return ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.next_later)
    #[extra, Δp, Δp', Δs, Δs', qInner, hp, hs])

def mtModCore (mvarId : MVarId) (hName outName : String) (lcName? : Option String := none) :
    TacticM (List MVarId) := mvarId.withContext do
  let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← mvarId.getType)
    | throwError "mt_mod: goal is not in `MtEnvsEntails` form"
  let propTy := mkPropTy extra
  if let some lcNm := lcName? then
    let some (_, Δs1, hpullLc) ← pullEnvName? extra Δs lcNm
      | throwError "mt_mod using {lcNm}: spatial hypothesis `{lcNm}` not found"
    if let some (pRaw, Δs2, hpullP) ← pullEnvName? extra Δs1 hName then
      let some pInner := isLater? pRaw
        | throwError "mt_mod using {lcNm}: `{hName}` has type `{pRaw}`, expected `▷ P`"
      let lcLater ← mkAppM ``Iris.BI.BIBase.sep #[← mkLc1 extra, pRaw]
      let q' ← mkFreshExprMVar propTy
      let modalTy ← mkAppOptM ``MtElimModal #[some extra, some lcLater, some pInner, some Q, some q']
      let some inst ← synthInstance? modalTy
        | throwError "mt_mod using {lcNm}: cannot eliminate `£ 1 ∗ ▷ P` into goal `{Q}`"
      let q' ← instantiateMVars q'
      let (Δs'', hjoin) := addLeafClean extra outName pInner Δs2
      return ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.elim_lc_later_spatial)
        #[extra, Δp, Δs, Δs1, Δs2, Δs'', pInner, Q, q', inst, hpullLc, hpullP, hjoin])
    else if let some (pRaw, Δp', hpullP) ← pullEnvName? extra Δp hName then
      let some pInner := isLater? pRaw
        | throwError "mt_mod using {lcNm}: persistent `{hName}` has type `{pRaw}`, expected `▷ P`"
      let lcLater ← mkAppM ``Iris.BI.BIBase.sep #[← mkLc1 extra, pRaw]
      let q' ← mkFreshExprMVar propTy
      let modalTy ← mkAppOptM ``MtElimModal #[some extra, some lcLater, some pInner, some Q, some q']
      let some inst ← synthInstance? modalTy
        | throwError "mt_mod using {lcNm}: cannot eliminate `£ 1 ∗ ▷ P` into goal `{Q}`"
      let q' ← instantiateMVars q'
      let (Δs'', hjoin) := addLeafClean extra outName pInner Δs1
      return ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.elim_lc_later_pers)
        #[extra, Δp, Δp', Δs, Δs1, Δs'', pInner, Q, q', inst, hpullLc, hpullP, hjoin])
    else
      throwError "mt_mod: hypothesis `{hName}` not found"
  else
    if let some (pRaw, Δs', hpull) ← pullEnvName? extra Δs hName then
      let p' ← mkFreshExprMVar propTy
      let q' ← mkFreshExprMVar propTy
      let modalTy ← mkAppOptM ``MtElimModal #[some extra, some pRaw, some p', some Q, some q']
      let some inst ← synthInstance? modalTy
        | throwError "mt_mod: cannot eliminate `{pRaw}` into goal `{Q}`"
      let p' ← instantiateMVars p'
      let q' ← instantiateMVars q'
      let (Δs'', hjoin) := addLeafClean extra outName p' Δs'
      return ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.elim_modal_spatial)
        #[extra, Δp, Δs, Δs', Δs'', pRaw, p', Q, q', inst, hpull, hjoin])
    else if let some (pRaw, Δp', hpull) ← pullEnvName? extra Δp hName then
      let p' ← mkFreshExprMVar propTy
      let q' ← mkFreshExprMVar propTy
      let modalTy ← mkAppOptM ``MtElimModal #[some extra, some pRaw, some p', some Q, some q']
      let some inst ← synthInstance? modalTy
        | throwError "mt_mod: cannot eliminate persistent `{pRaw}` into goal `{Q}`"
      let p' ← instantiateMVars p'
      let q' ← instantiateMVars q'
      let (Δs'', hjoin) := addLeafClean extra outName p' Δs
      return ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.elim_modal_pers)
        #[extra, Δp, Δp', Δs, Δs'', pRaw, p', Q, q', inst, hpull, hjoin])
    else
      throwError "mt_mod: hypothesis `{hName}` not found"

def mtInvCore (mvarId : MVarId) (hInvName hIName : String)
    (hCloseName? lcName? : Option String := none) : TacticM (List MVarId) := do
  -- Auto-unfold `wpStop` into `wpOneStepStop` before opening the invariant.
  let mvarId ← mvarId.withContext do
    let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← mvarId.getType)
      | throwError "mt_inv: goal is not in `MtEnvsEntails` form"
    match (← instantiateMVars Q).consumeMData.getAppFnArgs with
    | (``X86.Concurrent.wpStop, #[_, prog, stop, tid, e, rip, always, cpuPre]) =>
      let [g] ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.fold_wpStop)
          #[extra, Δp, Δs, prog, stop, always, cpuPre, tid, e, rip])
        | throwError "mt_inv: failed to unfold wpStop"
      pure g
    | _ => pure mvarId
  mvarId.withContext do
    let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← mvarId.getType)
      | throwError "mt_inv: internal error"
    let Q ← instantiateMVars Q
    let (ΔsBase, pullLc?) ← match lcName? with
      | some lcNm =>
        let some (_, Δs1, hpullLc) ← pullEnvName? extra Δs lcNm
          | throwError "mt_inv using {lcNm}: spatial hypothesis `{lcNm}` not found"
        pure (Δs1, some hpullLc)
      | none => pure (Δs, none)
    let some (pInv, hinvPrf) ← borrowPersistentAtom? extra Δp ΔsBase
        (fun n _ => pure (n == hInvName))
      | throwError "mt_inv: persistent invariant `{hInvName}` not found"
    let some (nsExpr, iProp) := isInv? (← instantiateMVars pInv)
      | throwError "mt_inv: `{hInvName}` has type `{pInv}`, expected `inv N I`"
    let nMask ← mkAppM ``Namespace.mask #[nsExpr]
    if let some (e1, e2, qBody) := isFupd? Q then
      let closeNm := hCloseName?.getD (hIName ++ "_close")
      let diffE ← mkAppM ``SDiff.sdiff #[e1, nMask]
      let empP ← mkAppOptM ``Iris.BI.BIBase.emp #[some (mkPropTy extra), none]
      let closeFupd ← mkAppM ``Iris.FUpd.fupd #[diffE, e1, empP]
      let subTy ← mkAppM ``HasSubset.Subset #[nMask, e1]
      let subMVar ← mkFreshExprMVar subTy
      let extraSub : List MVarId := if ← trySolveSideCond subMVar.mvarId! then [] else [subMVar.mvarId!]
      match pullLc? with
      | some hpullLc =>
        let closeWand ← mkAppM ``Iris.BI.BIBase.wand #[iProp, closeFupd]
        let (Δs12, h12) := joinEnvClean extra (mkMtEnvLeaf extra hIName iProp) (mkMtEnvLeaf extra closeNm closeWand)
        let (Δs', hjoin0) := joinEnvClean extra Δs12 ΔsBase
        let hjoin ← mkEqTrans hjoin0
          (← mkCongrFun (← mkCongrArg (← mkSepHead extra) h12) (mkAppN (mkConst ``MtEnv.interp) #[extra, ΔsBase]))
        return extraSub ++ (← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.inv_fupd_open_lc)
          #[extra, Δp, Δs, ΔsBase, Δs', nsExpr, e1, e2, iProp, qBody, hinvPrf, hpullLc, subMVar, hjoin]))
      | none =>
        let timelessTy ← mkAppM ``Iris.BI.Timeless #[iProp]
        if let some tlInst ← synthInstance? timelessTy then
          let closeWand ← mkAppM ``Iris.BI.BIBase.wand #[iProp, closeFupd]
          let (Δs12, h12) := joinEnvClean extra (mkMtEnvLeaf extra hIName iProp) (mkMtEnvLeaf extra closeNm closeWand)
          let (Δs', hjoin0) := joinEnvClean extra Δs12 ΔsBase
          let hjoin ← mkEqTrans hjoin0
            (← mkCongrFun (← mkCongrArg (← mkSepHead extra) h12) (mkAppN (mkConst ``MtEnv.interp) #[extra, ΔsBase]))
          return extraSub ++ (← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.inv_fupd_open_timeless)
            #[extra, Δp, ΔsBase, Δs', nsExpr, e1, e2, iProp, qBody, tlInst, hinvPrf, subMVar, hjoin]))
        else
          let laterI ← mkAppM ``Iris.BI.BIBase.later #[iProp]
          let closeWand ← mkAppM ``Iris.BI.BIBase.wand #[laterI, closeFupd]
          let (Δs12, h12) := joinEnvClean extra (mkMtEnvLeaf extra hIName laterI) (mkMtEnvLeaf extra closeNm closeWand)
          let (Δs', hjoin0) := joinEnvClean extra Δs12 ΔsBase
          let hjoin ← mkEqTrans hjoin0
            (← mkCongrFun (← mkCongrArg (← mkSepHead extra) h12) (mkAppN (mkConst ``MtEnv.interp) #[extra, ΔsBase]))
          return extraSub ++ (← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.inv_fupd_open)
            #[extra, Δp, ΔsBase, Δs', nsExpr, e1, e2, iProp, qBody, hinvPrf, subMVar, hjoin]))
    else if let (``X86.Concurrent.wpOneStepStop,
        #[_, prog, stop, childWp, tid, e, rip, post, always, cpuPre]) := Q.getAppFnArgs then
      let subTy ← mkAppM ``HasSubset.Subset #[nMask, e]
      let subMVar ← mkFreshExprMVar subTy
      let extraSub : List MVarId := if ← trySolveSideCond subMVar.mvarId! then [] else [subMVar.mvarId!]
      match pullLc? with
      | some hpullLc =>
        let (Δs', hjoin) := addLeafClean extra hIName iProp ΔsBase
        return extraSub ++ (← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.inv_wpOneStep_open_lc)
          #[extra, Δp, Δs, ΔsBase, Δs', prog, stop, always, cpuPre, childWp, tid, nsExpr, e, rip,
            iProp, post, hinvPrf, hpullLc, subMVar, hjoin]))
      | none =>
        let timelessTy ← mkAppM ``Iris.BI.Timeless #[iProp]
        if let some tlInst ← synthInstance? timelessTy then
          let (Δs', hjoin) := addLeafClean extra hIName iProp ΔsBase
          return extraSub ++ (← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.inv_wpOneStep_open_timeless)
            #[extra, Δp, ΔsBase, Δs', prog, stop, always, cpuPre, childWp, tid, nsExpr, e, rip,
              iProp, tlInst, post, hinvPrf, subMVar, hjoin]))
        else
          let laterI ← mkAppM ``Iris.BI.BIBase.later #[iProp]
          let (Δs', hjoin) := addLeafClean extra hIName laterI ΔsBase
          return extraSub ++ (← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.inv_wpOneStep_open)
            #[extra, Δp, ΔsBase, Δs', prog, stop, always, cpuPre, childWp, tid, nsExpr, e, rip,
              iProp, post, hinvPrf, subMVar, hjoin]))
    else
      throwError "mt_inv: unsupported goal `{Q}` (expected fupd, `wpOneStepStop`, or `wpStop`)"

def mtInvAllocHypCore (mvarId : MVarId) (nsStx : Term) (hName invName : String) :
    TacticM (List MVarId) := mvarId.withContext do
  let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← mvarId.getType)
    | throwError "mt_inv_alloc: goal is not in `MtEnvsEntails` form"
  let nsExpr ← elabTerm nsStx (some (mkConst ``X86.Concurrent.Namespace))
  let some (pRaw, Δs', hpull) ← pullEnvName? extra Δs hName
    | throwError "mt_inv_alloc: spatial hypothesis `{hName}` not found"
  let pRaw ← instantiateMVars pRaw
  let Q ← instantiateMVars Q
  let eMask ← if let some (e1, _, _) := isFupd? Q then pure e1
    else match Q.consumeMData.getAppFnArgs with
    | (``X86.Concurrent.wpStop, #[_, _, _, _, e, _, _, _]) => pure e
    | (``X86.Concurrent.wpOneStepStop, #[_, _, _, _, _, e, _, _, _, _]) => pure e
    | _ => mkFreshExprMVar (mkConst ``CoPset)
  let (isLater, pBody) := match isLater? pRaw with
    | some inner => (true, inner)
    | none => (false, pRaw)
  let invP := mkAppN (mkConst ``X86.Concurrent.inv) #[extra, nsExpr, pBody]
  let fupdInv ← mkAppM ``Iris.FUpd.fupd #[eMask, eMask, invP]
  let q' ← mkFreshExprMVar (mkPropTy extra)
  let modalTy ← mkAppOptM ``MtElimModal #[some extra, some fupdInv, some invP, some Q, some q']
  let some inst ← synthInstance? modalTy
    | throwError "mt_inv_alloc: cannot eliminate fancy-update invariant allocation into goal `{Q}`"
  let q' ← instantiateMVars q'
  let (Δp', hjoin) := addLeafClean extra invName invP Δp
  let lemName := if isLater then ``MtEnvsEntails.inv_alloc_later_spatial
    else ``MtEnvsEntails.inv_alloc_spatial
  return ← mvarId.apply (mkAppN (mkConst lemName)
    #[extra, Δp, Δp', Δs, Δs', nsExpr, eMask, pBody, Q, q', inst, hpull, hjoin])

def mtWpFrameOneCore (mvarId : MVarId) (hName : String) : TacticM (List MVarId) :=
  mvarId.withContext do
    let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← mvarId.getType)
      | throwError "mt_wp_frame: goal is not in `MtEnvsEntails` form"
    let Q ← instantiateMVars Q
    let some (pRaw, Δs', hpull) ← pullEnvName? extra Δs hName
      | throwError "mt_wp_frame: spatial hypothesis `{hName}` not found"
    match Q.consumeMData.getAppFnArgs with
    | (``X86.Concurrent.wpOneStepStop,
        #[_, prog, stop, childWp, tid, e, rip, post, always, cpuPre]) =>
      if let some inner := isLater? (← instantiateMVars pRaw) then
        return ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.wp_later_frame_spatial)
          #[extra, Δp, Δs, Δs', prog, stop, always, cpuPre, childWp, tid, e, rip, post, inner, hpull])
      else
        return ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.wp_frame_spatial)
          #[extra, Δp, Δs, Δs', prog, stop, always, cpuPre, childWp, tid, e, rip, post, pRaw, hpull])
    | (``X86.Concurrent.wpStop, _) =>
      return ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.drop_spatial)
        #[extra, Δp, Δs, Δs', pRaw, Q, hpull])
    | _ =>
      throwError "mt_wp_frame: goal `{Q}` is not `wpOneStepStop` or `wpStop`"

/-! ### Tactic Elaborators -/

elab_rules : tactic
  | `(tactic| mt_start $[as $pat]?) => do
    let g ← getMainGoal
    let (initNm, isSimpleIdent) := match pat with
      | some p => match p with
        | `(mtPat| $id:ident) => (id.getId.toString, true)
        | _ => ("H", false)
      | none => ("H", true)
    let (g', created?) ← ensureMtIpmGoal g initNm
    match pat, created? with
    | some p, some nm =>
      if isSimpleIdent then replaceMainGoal [g']
      else replaceMainGoal (← mtCasesCore g' nm p)
    | _, _ => replaceMainGoal [g']

  | `(tactic| mt_stop) => do
    let mvarId ← getMainGoal
    mvarId.withContext do
      let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← mvarId.getType)
        | throwError "mt_stop: goal is not in `MtEnvsEntails` form"
      let pEmpty := Δp.isAppOfArity ``MtEnv.empty 1
      let sEmpty := Δs.isAppOfArity ``MtEnv.empty 1
      let lem := if pEmpty && sEmpty then
          mkAppN (mkConst ``MtEnvsEntails.stop_emp_emp) #[extra, Q]
        else if pEmpty then
          mkAppN (mkConst ``MtEnvsEntails.stop_emp_spatial) #[extra, Δs, Q]
        else if sEmpty then
          mkAppN (mkConst ``MtEnvsEntails.stop_pers_emp) #[extra, Δp, Q]
        else
          mkAppN (mkConst ``MtEnvsEntails.stop_full) #[extra, Δp, Δs, Q]
      replaceMainGoal (← mvarId.apply lem)

  | `(tactic| mt_intro $pats*) => do
    let mut gs := [← getMainGoal]
    for p in pats do
      let mut next := #[]
      for g in gs do
        next := next ++ (← mtIntroOne g p).toArray
      gs := next.toList
    replaceMainGoal gs

  | `(tactic| mt_intros $pats*) => do
    if pats.size > 0 then
      let mut gs := [← getMainGoal]
      for p in pats do
        let mut next := #[]
        for g in gs do
          next := next ++ (← mtIntroOne g p).toArray
        gs := next.toList
      replaceMainGoal gs
    else
      let mut g ← getMainGoal
      for _ in List.range 64 do
        let next? ← g.withContext do
          let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← g.getType) | return none
          let Q ← instantiateMVars Q
          if let some (α, Φ) := isForall? Q then
            let nm := match Φ with | .lam n _ _ _ => n | _ => `x
            let lem ← mkAppOptM ``MtEnvsEntails.intro_forall
              #[some extra, some Δp, some Δs, some α, some Φ]
            let [g1] ← g.apply lem | return none
            let (_, g2) ← g1.intro nm
            return some g2
          else if let some (a, b) := isWand? Q then
            let nm ← freshHypName Δp Δs "H"
            let (Δs', hjoin) := addLeafClean extra nm a Δs
            let [g1] ← g.apply (mkAppN (mkConst ``MtEnvsEntails.intro_wand)
              #[extra, Δp, Δs, Δs', a, b, hjoin]) | return none
            return some g1
          else
            return none
        match next? with
        | some gNext => g := gNext
        | none => break
      replaceMainGoal [g]

  | `(tactic| mt_clear $ids*) => do
    let mut g ← getMainGoal
    for id in ids do
      let nm := id.getId.toString
      let [g'] ← g.withContext do
        let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← g.getType)
          | throwError "mt_clear: goal is not in `MtEnvsEntails` form"
        if let some (p, Δs', hpull) ← pullEnvName? extra Δs nm then
          g.apply (mkAppN (mkConst ``MtEnvsEntails.drop_spatial) #[extra, Δp, Δs, Δs', p, Q, hpull])
        else if let some (p, Δp', hpull) ← pullEnvName? extra Δp nm then
          g.apply (mkAppN (mkConst ``MtEnvsEntails.drop_pers) #[extra, Δp, Δp', Δs, p, Q, hpull])
        else
          throwError "mt_clear: hypothesis `{nm}` not found"
      | throwError "mt_clear: unexpected subgoals"
      g := g'
    replaceMainGoal [g]

  | `(tactic| mt_dup $h:ident as $hNew:ident) => do
    let mvarId ← getMainGoal
    mvarId.withContext do
      let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← mvarId.getType)
        | throwError "mt_dup: goal is not in `MtEnvsEntails` form"
      let nm := h.getId.toString
      let newNm := hNew.getId.toString
      if let some (p, Δp1, hpull) ← pullEnvName? extra Δp nm then
        let (Δs', hjoin) := addLeafClean extra newNm p Δs
        replaceMainGoal (← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.dup_pers_to_spatial)
          #[extra, Δp, Δp1, Δs, Δs', p, Q, hpull, hjoin]))
      else if let some (p, Δs1, hpull) ← pullEnvName? extra Δs nm then
        let persTy ← mkAppM ``Iris.BI.Persistent #[p]
        let some inst ← synthInstance? persTy
          | throwError "mt_dup: spatial hypothesis `{nm} : {p}` is not `Persistent`"
        let (Δs', hjoin) := addLeafClean extra newNm p Δs
        replaceMainGoal (← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.dup_spatial_pers_to_spatial)
          #[extra, Δp, Δs, Δs1, Δs', p, Q, inst, hpull, hjoin]))
      else
        throwError "mt_dup: hypothesis `{nm}` not found"

  | `(tactic| mt_dup $h:ident as #$hNew:ident) => do
    let mvarId ← getMainGoal
    mvarId.withContext do
      let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← mvarId.getType)
        | throwError "mt_dup: goal is not in `MtEnvsEntails` form"
      let nm := h.getId.toString
      let newNm := hNew.getId.toString
      if let some (p, Δp1, hpull) ← pullEnvName? extra Δp nm then
        let (Δp', hjoin) := addLeafClean extra newNm p Δp
        replaceMainGoal (← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.dup_pers)
          #[extra, Δp, Δp1, Δp', Δs, p, Q, hpull, hjoin]))
      else if let some (p, Δs1, hpull) ← pullEnvName? extra Δs nm then
        let persTy ← mkAppM ``Iris.BI.Persistent #[p]
        let some inst ← synthInstance? persTy
          | throwError "mt_dup: spatial hypothesis `{nm} : {p}` is not `Persistent`"
        let (Δp', hjoin) := addLeafClean extra newNm p Δp
        replaceMainGoal (← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.dup_spatial_pers_to_pers)
          #[extra, Δp, Δp', Δs, Δs1, p, Q, inst, hpull, hjoin]))
      else
        throwError "mt_dup: hypothesis `{nm}` not found"

  | `(tactic| mt_rename $h:ident => $hNew:ident) => do
    let pat ← `(mtPat| $hNew:ident)
    replaceMainGoal (← mtCasesCore (← getMainGoal) h.getId.toString pat)
  | `(tactic| mt_rename $h:ident to $hNew:ident) => do
    let pat ← `(mtPat| $hNew:ident)
    replaceMainGoal (← mtCasesCore (← getMainGoal) h.getId.toString pat)
  | `(tactic| mt_rename $h:ident $hNew:ident) => do
    let pat ← `(mtPat| $hNew:ident)
    replaceMainGoal (← mtCasesCore (← getMainGoal) h.getId.toString pat)

  | `(tactic| mt_exact $id:ident) => do
    let mvarId ← getMainGoal
    mvarId.withContext do
      let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← mvarId.getType)
        | throwError "mt_exact: goal is not in `MtEnvsEntails` form"
      let nm := id.getId.toString
      if let some (p, rem, hpull) ← pullEnvName? extra Δp nm then
        unless ← atomsMatch p Q do
          throwError "mt_exact: persistent `{nm} : {p}` does not match goal `{Q}`"
        let rflPrf ← mkEntailsRfl extra p
        let _ ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.exact_pers)
          #[extra, Δp, rem, Δs, p, Q, hpull, rflPrf])
        replaceMainGoal []
      else if let some (p, rem, hpull) ← pullEnvName? extra Δs nm then
        unless ← atomsMatch p Q do
          throwError "mt_exact: spatial `{nm} : {p}` does not match goal `{Q}`"
        let rflPrf ← mkEntailsRfl extra p
        let _ ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.exact_spatial)
          #[extra, Δp, Δs, rem, p, Q, hpull, rflPrf])
        replaceMainGoal []
      else
        throwError "mt_exact: hypothesis `{nm}` not found"

  | `(tactic| mt_assumption) => do
    let mvarId ← getMainGoal
    mvarId.withContext do
      let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← mvarId.getType)
        | throwError "mt_assumption: goal is not in `MtEnvsEntails` form"
      let Q ← instantiateMVars Q
      if isEmp? Q then
        let _ ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.emp_intro) #[extra, Δp, Δs])
        replaceMainGoal []
      else if let some (isPers, p, rem, hpull) ← findMatchingHyp? extra Δp Δs Q then
        let rflPrf ← mkEntailsRfl extra p
        let prf := if isPers then
          mkAppN (mkConst ``MtEnvsEntails.exact_pers) #[extra, Δp, rem, Δs, p, Q, hpull, rflPrf]
        else
          mkAppN (mkConst ``MtEnvsEntails.exact_spatial) #[extra, Δp, Δs, rem, p, Q, hpull, rflPrf]
        let _ ← mvarId.apply prf
        replaceMainGoal []
      else
        throwError "mt_assumption: no hypothesis matches `{Q}`"

  | `(tactic| mt_split) => do
    let mvarId ← getMainGoal
    mvarId.withContext do
      let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← mvarId.getType)
        | throwError "mt_split: goal is not in `MtEnvsEntails` form"
      let Q ← instantiateMVars Q
      if let some (q1, q2) := isAnd? Q then
        replaceMainGoal (← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.split_and)
          #[extra, Δp, Δs, q1, q2]))
      else if let some (q1, q2) := isSep? Q then
        if (isPure? q1).isSome then
          let (e1, e2, hsplit) ← splitEnvBy extra Δs (fun _ => false)
          replaceMainGoal (← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.split_sep)
            #[extra, Δp, Δs, e1, e2, q1, q2, hsplit]))
        else if (isPure? q2).isSome then
          let (e1, e2, hsplit) ← splitEnvBy extra Δs (fun _ => true)
          replaceMainGoal (← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.split_sep)
            #[extra, Δp, Δs, e1, e2, q1, q2, hsplit]))
        else
          throwError "mt_split: use `mt_split_l [...]` or `mt_split_r [...]` for `∗` goals"
      else
        throwError "mt_split: goal `{Q}` is neither `∧` nor `∗`"

  | `(tactic| mt_split_l [ $ids,* ]) => do
    let mvarId ← getMainGoal
    mvarId.withContext do
      let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← mvarId.getType)
        | throwError "mt_split_l: goal is not in `MtEnvsEntails` form"
      let some (q1, q2) := isSep? (← instantiateMVars Q)
        | throwError "mt_split_l: goal `{Q}` is not a separating conjunction `∗`"
      let leftNames := ids.getElems.map (·.getId.toString)
      let (e1, e2, hsplit) ← splitEnvBy extra Δs (fun n => leftNames.contains n)
      replaceMainGoal (← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.split_sep)
        #[extra, Δp, Δs, e1, e2, q1, q2, hsplit]))

  | `(tactic| mt_splitl [ $ids,* ]) => do
    evalTactic (← `(tactic| mt_split_l [ $ids,* ]))

  | `(tactic| mt_split_r [ $ids,* ]) => do
    let mvarId ← getMainGoal
    mvarId.withContext do
      let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← mvarId.getType)
        | throwError "mt_split_r: goal is not in `MtEnvsEntails` form"
      let some (q1, q2) := isSep? (← instantiateMVars Q)
        | throwError "mt_split_r: goal `{Q}` is not a separating conjunction `∗`"
      let rightNames := ids.getElems.map (·.getId.toString)
      let (e1, e2, hsplit) ← splitEnvBy extra Δs (fun n => !rightNames.contains n)
      replaceMainGoal (← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.split_sep)
        #[extra, Δp, Δs, e1, e2, q1, q2, hsplit]))

  | `(tactic| mt_splitr [ $ids,* ]) => do
    evalTactic (← `(tactic| mt_split_r [ $ids,* ]))

  | `(tactic| mt_frame $[ [ $ids,* ] ]?) => do
    let onlyNames? := ids.map fun arr => arr.getElems.map (·.getId.toString)
    replaceMainGoal (← mtFrameCore (← getMainGoal) onlyNames?)

  | `(tactic| mt_combine $h1:ident $h2:ident as $hOut:ident) => do
    let mvarId ← getMainGoal
    mvarId.withContext do
      let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← mvarId.getType)
        | throwError "mt_combine: goal is not in `MtEnvsEntails` form"
      let n1 := h1.getId.toString
      let n2 := h2.getId.toString
      let nOut := hOut.getId.toString
      if let some (p1, Δs1, hpull1) ← pullEnvName? extra Δs n1 then
        if let some (p2, Δs2, hpull2) ← pullEnvName? extra Δs1 n2 then
          let p12 ← mkAppM ``Iris.BI.BIBase.sep #[p1, p2]
          let (Δs', hjoin) := addLeafClean extra nOut p12 Δs2
          replaceMainGoal (← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.combine_spatial_spatial)
            #[extra, Δp, Δs, Δs1, Δs2, Δs', p1, p2, Q, hpull1, hpull2, hjoin]))
        else if let some (p2, Δp1, hpull2) ← pullEnvName? extra Δp n2 then
          let p12 ← mkAppM ``Iris.BI.BIBase.sep #[p1, p2]
          let (Δs', hjoin) := addLeafClean extra nOut p12 Δs1
          replaceMainGoal (← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.combine_spatial_pers)
            #[extra, Δp, Δp1, Δs, Δs1, Δs', p1, p2, Q, hpull1, hpull2, hjoin]))
        else
          throwError "mt_combine: hypothesis `{n2}` not found"
      else if let some (p1, Δp1, hpull1) ← pullEnvName? extra Δp n1 then
        if let some (p2, Δs1, hpull2) ← pullEnvName? extra Δs n2 then
          let p12 ← mkAppM ``Iris.BI.BIBase.sep #[p1, p2]
          let (Δs', hjoin) := addLeafClean extra nOut p12 Δs1
          replaceMainGoal (← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.combine_pers_spatial)
            #[extra, Δp, Δp1, Δs, Δs1, Δs', p1, p2, Q, hpull1, hpull2, hjoin]))
        else if let some (p2, Δp2, hpull2) ← pullEnvName? extra Δp n2 then
          let p12 ← mkAppM ``Iris.BI.BIBase.sep #[p1, p2]
          let (Δp', hjoin) := addLeafClean extra nOut p12 Δp
          replaceMainGoal (← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.combine_pers_pers)
            #[extra, Δp, Δp1, Δp2, Δp', Δs, p1, p2, Q, hpull1, hpull2, hjoin]))
        else
          throwError "mt_combine: hypothesis `{n2}` not found"
      else
        throwError "mt_combine: hypothesis `{n1}` not found"

  | `(tactic| mt_sep_assoc $[$h?:ident]?) => do
    let mvarId ← getMainGoal
    mvarId.withContext do
      let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← mvarId.getType)
        | throwError "mt_sep_assoc: goal is not in `MtEnvsEntails` form"
      match h? with
      | none =>
        let (Q', heq) ← normSepAssoc extra Q
        replaceMainGoal (← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.rewrite_goal)
          #[extra, Δp, Δs, Q, Q', heq]))
      | some h =>
        let nm := h.getId.toString
        if let some (p, Δs', hpull) ← pullEnvName? extra Δs nm then
          let (p', heq) ← normSepAssoc extra p
          let (Δs'', hjoin) := addLeafClean extra nm p' Δs'
          replaceMainGoal (← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.rewrite_spatial)
            #[extra, Δp, Δs, Δs', Δs'', p, p', Q, heq, hpull, hjoin]))
        else if let some (p, Δp', hpull) ← pullEnvName? extra Δp nm then
          let (p', heq) ← normSepAssoc extra p
          let (Δp'', hjoin) := addLeafClean extra nm p' Δp'
          replaceMainGoal (← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.rewrite_pers)
            #[extra, Δp, Δp', Δp'', Δs, p, p', Q, heq, hpull, hjoin]))
        else
          throwError "mt_sep_assoc: hypothesis `{nm}` not found"

  | `(tactic| mt_exists $ts,*) => do
    let mut g ← getMainGoal
    for t in ts.getElems do
      let [g'] ← g.withContext do
        let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← g.getType)
          | throwError "mt_exists: goal is not in `MtEnvsEntails` form"
        let some (α, Φ) := isExists? (← instantiateMVars Q)
          | throwError "mt_exists: goal `{Q}` is not existential `∃`"
        let x ← elabTerm t (some α)
        let lem ← mkAppOptM ``MtEnvsEntails.exists_intro
          #[some extra, some Δp, some Δs, some α, some Φ, some x]
        g.apply lem
      | throwError "mt_exists: unexpected subgoals"
      g := g'
    replaceMainGoal [g]

  | `(tactic| mt_cases $h:ident as $pat:mtPat) => do
    replaceMainGoal (← mtCasesCore (← getMainGoal) h.getId.toString pat)

  | `(tactic| mt_pure) => do
    let mvarId ← getMainGoal
    mvarId.withContext do
      let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← mvarId.getType)
        | throwError "mt_pure: goal is not in `MtEnvsEntails` form"
      let some φ := isPure? (← instantiateMVars Q)
        | throwError "mt_pure: goal `{Q}` is not pure `⌜φ⌝`"
      replaceMainGoal (← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.pure_intro)
        #[extra, Δp, Δs, φ]))

  | `(tactic| mt_pure $h:ident as $hp:ident) => do
    let pat ← `(mtPat| %$hp:ident)
    replaceMainGoal (← mtCasesCore (← getMainGoal) h.getId.toString pat)

  | `(tactic| mt_pure_intro) => do
    evalTactic (← `(tactic| mt_pure))

  | `(tactic| mt_apply $t:term) => do
    let mvarId ← getMainGoal
    mvarId.withContext do
      let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← mvarId.getType)
        | throwError "mt_apply: goal is not in `MtEnvsEntails` form"
      if t.raw.isIdent then
        let nm := t.raw.getId.toString
        if let some (p, rem, hpull) ← pullEnvName? extra Δs nm then
          if let some (a, b) := isWand? (← instantiateMVars p) then
            if ← atomsMatch b Q then
              replaceMainGoal (← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.apply_wand_spatial)
                #[extra, Δp, Δs, rem, a, Q, hpull]))
              return
          else if ← atomsMatch p Q then
            let rflPrf ← mkEntailsRfl extra p
            let _ ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.exact_spatial)
              #[extra, Δp, Δs, rem, p, Q, hpull, rflPrf])
            replaceMainGoal []
            return
        if let some (p, rem, hpull) ← pullEnvName? extra Δp nm then
          if let some (a, b) := isWand? (← instantiateMVars p) then
            if ← atomsMatch b Q then
              replaceMainGoal (← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.apply_wand_pers)
                #[extra, Δp, rem, Δs, a, Q, hpull]))
              return
          else if ← atomsMatch p Q then
            let rflPrf ← mkEntailsRfl extra p
            let _ ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.exact_pers)
              #[extra, Δp, rem, Δs, p, Q, hpull, rflPrf])
            replaceMainGoal []
            return
      let pMVar ← mkFreshExprMVar (mkPropTy extra)
      let expectedTy ← mkAppM ``Iris.BI.BIBase.Entails #[pMVar, Q]
      let prf ← elabTerm t (some expectedTy) <|> elabTerm t none
      let prfTy ← instantiateMVars (← inferType prf)
      match prfTy.consumeMData.getAppFnArgs with
      | (``Iris.BI.BIBase.Entails, #[_, _, p, q']) =>
        if ← isDefEq q' Q then
          let gs ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.apply_entails)
            #[extra, Δp, Δs, p, Q, prf])
          replaceMainGoal gs
        else
          throwError "mt_apply: theorem conclusion `{q'}` does not match goal `{Q}`"
      | _ => throwError "mt_apply: expected IPM hyp or entailment `P ⊢ Q`, got `{prfTy}`"

  | `(tactic| mt_specialize $h:ident with $args*) => do
    let mut g ← getMainGoal
    let nm := h.getId.toString
    for arg in args do
      let [g'] ← g.withContext do
        let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← g.getType)
          | throwError "mt_specialize: goal is not in `MtEnvsEntails` form"
        match arg with
        | `(mtSpecArg| %$t:term) =>
          if let some (p, Δs1, hpull) ← pullEnvName? extra Δs nm then
            let some (α, Φ) := isForall? (← instantiateMVars p)
              | throwError "mt_specialize %{t}: `{nm}` is not a `∀`"
            let x ← elabTerm t (some α)
            let body := (Φ.beta #[x]).consumeMData
            let (Δs', hjoin) := addLeafClean extra nm body Δs1
            let lem ← mkAppOptM ``MtEnvsEntails.spec_forall_spatial
              #[some extra, some Δp, some Δs, some Δs1, some Δs', some α, some Φ, some Q,
                some x, some hpull, some hjoin]
            g.apply lem
          else if let some (p, Δp1, hpull) ← pullEnvName? extra Δp nm then
            let some (α, Φ) := isForall? (← instantiateMVars p)
              | throwError "mt_specialize %{t}: persistent `{nm}` is not a `∀`"
            let x ← elabTerm t (some α)
            let body := (Φ.beta #[x]).consumeMData
            let (Δs', hjoin) := addLeafClean extra nm body Δs
            let lem ← mkAppOptM ``MtEnvsEntails.spec_forall_pers
              #[some extra, some Δp, some Δp1, some Δs, some Δs', some α, some Φ, some Q,
                some x, some hpull, some hjoin]
            g.apply lem
          else
            throwError "mt_specialize: hypothesis `{nm}` not found"
        | `(mtSpecArg| $aId:ident) =>
          let aNm := aId.getId.toString
          if let some (pW, Δs1, hpullW) ← pullEnvName? extra Δs nm then
            let some (a, b) := isWand? (← instantiateMVars pW)
              | throwError "mt_specialize {aNm}: `{nm}` is not a wand `-∗`"
            if let some (pA, Δs2, hpullA) ← pullEnvName? extra Δs1 aNm then
              unless ← atomsMatch pA a do
                throwError "mt_specialize: `{aNm} : {pA}` does not match premise `{a}`"
              let (Δs', hjoin) := addLeafClean extra nm b Δs2
              g.apply (mkAppN (mkConst ``MtEnvsEntails.spec_wand_spatial_spatial)
                #[extra, Δp, Δs, Δs1, Δs2, Δs', a, b, Q, hpullW, hpullA, hjoin])
            else if let some (pA, Δp', hpullA) ← pullEnvName? extra Δp aNm then
              unless ← atomsMatch pA a do
                throwError "mt_specialize: persistent `{aNm} : {pA}` does not match premise `{a}`"
              let (Δs', hjoin) := addLeafClean extra nm b Δs1
              g.apply (mkAppN (mkConst ``MtEnvsEntails.spec_wand_spatial_pers)
                #[extra, Δp, Δp', Δs, Δs1, Δs', a, b, Q, hpullW, hpullA, hjoin])
            else
              throwError "mt_specialize: argument hypothesis `{aNm}` not found"
          else if let some (pW, Δp1, hpullW) ← pullEnvName? extra Δp nm then
            let some (a, b) := isWand? (← instantiateMVars pW)
              | throwError "mt_specialize {aNm}: persistent `{nm}` is not a wand `-∗`"
            if let some (pA, Δs1, hpullA) ← pullEnvName? extra Δs aNm then
              unless ← atomsMatch pA a do
                throwError "mt_specialize: `{aNm} : {pA}` does not match premise `{a}`"
              let (Δs', hjoin) := addLeafClean extra nm b Δs1
              g.apply (mkAppN (mkConst ``MtEnvsEntails.spec_wand_pers_spatial)
                #[extra, Δp, Δp1, Δs, Δs1, Δs', a, b, Q, hpullW, hpullA, hjoin])
            else if let some (pA, Δp2, hpullA) ← pullEnvName? extra Δp aNm then
              unless ← atomsMatch pA a do
                throwError "mt_specialize: persistent `{aNm} : {pA}` does not match premise `{a}`"
              let (Δs', hjoin) := addLeafClean extra nm b Δs
              g.apply (mkAppN (mkConst ``MtEnvsEntails.spec_wand_pers_pers)
                #[extra, Δp, Δp1, Δp2, Δs, Δs', a, b, Q, hpullW, hpullA, hjoin])
            else
              throwError "mt_specialize: argument hypothesis `{aNm}` not found"
          else
            throwError "mt_specialize: hypothesis `{nm}` not found"
        | _ => throwError "mt_specialize: unsupported argument"
      | throwError "mt_specialize: unexpected subgoals"
      g := g'
    replaceMainGoal [g]

  | `(tactic| mt_specialize $h:ident $args*) => do
    evalTactic (← `(tactic| mt_specialize $h:ident with $args*))

  | `(tactic| mt_mod $h:ident $[using $lc]? $[as $out]?) => do
    let hNm := h.getId.toString
    let outNm := match out with | some id => id.getId.toString | none => hNm
    replaceMainGoal (← mtModCore (← getMainGoal) hNm outNm (lc.map (·.getId.toString)))

  | `(tactic| mt_mod_intro) => do
    let mvarId ← getMainGoal
    mvarId.withContext do
      let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← mvarId.getType)
        | throwError "mt_mod_intro: goal is not in `MtEnvsEntails` form"
      let Q ← instantiateMVars Q
      if let some qInner := isBupd? Q then
        replaceMainGoal (← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.modintro_bupd)
          #[extra, Δp, Δs, qInner]))
      else if let some (e1, e2, qInner) := isFupd? Q then
        if ← isDefEq e1 e2 then
          replaceMainGoal (← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.modintro_fupd)
            #[extra, Δp, Δs, e1, qInner]))
        else
          throwError "mt_mod_intro: masks `{e1}` and `{e2}` differ"
      else if let some qInner := isBox? Q then
        replaceMainGoal (← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.modintro_pers)
          #[extra, Δp, Δs, qInner]))
      else if (isLater? Q).isSome then
        replaceMainGoal (← mtNextCore mvarId)
      else if let some qInner := isExcept0? Q then
        replaceMainGoal (← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.modintro_except0)
          #[extra, Δp, Δs, qInner]))
      else
        throwError "mt_mod_intro: goal `{Q}` is not bupd, same-mask fupd, `□`, `▷`, or `◇`"

  | `(tactic| mt_modintro) => do
    evalTactic (← `(tactic| mt_mod_intro))

  | `(tactic| mt_next) => do
    replaceMainGoal (← mtNextCore (← getMainGoal))

  | `(tactic| mt_loeb $[as $ih]?) => do
    let mvarId ← getMainGoal
    mvarId.withContext do
      let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← mvarId.getType)
        | throwError "mt_loeb: goal is not in `MtEnvsEntails` form"
      let ihNm := match ih with | some id => id.getId.toString | none => "IH"
      if Δs.isAppOfArity ``MtEnv.empty 1 then
        let laterQ ← mkAppM ``Iris.BI.BIBase.later #[Q]
        let (Δp', hjoin) := addLeafClean extra ihNm laterQ Δp
        replaceMainGoal (← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.loeb_emp)
          #[extra, Δp, Δp', Q, hjoin]))
      else
        let sInterp := mkAppN (mkConst ``MtEnv.interp) #[extra, Δs]
        let wandQ ← mkAppM ``Iris.BI.BIBase.wand #[sInterp, Q]
        let laterWand ← mkAppM ``Iris.BI.BIBase.later #[wandQ]
        let (Δp', hjoin) := addLeafClean extra ihNm laterWand Δp
        replaceMainGoal (← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.loeb)
          #[extra, Δp, Δp', Δs, Q, hjoin]))

  | `(tactic| mt_inv $hInv:ident $[using $lc]? as $hI:ident $[, $hClose]?) => do
    replaceMainGoal (← mtInvCore (← getMainGoal) hInv.getId.toString hI.getId.toString
      (hClose.map (·.getId.toString)) (lc.map (·.getId.toString)))

  | `(tactic| mt_inv_alloc) => do
    let mvarId ← getMainGoal
    mvarId.withContext do
      let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← mvarId.getType)
        | throwError "mt_inv_alloc: goal is not in `MtEnvsEntails` form"
      let some (e1, e2, qBody) := isFupd? (← instantiateMVars Q)
        | throwError "mt_inv_alloc: goal `{Q}` is not a fancy update `fupd E E (inv N P)`"
      unless ← isDefEq e1 e2 do
        throwError "mt_inv_alloc: masks `{e1}` and `{e2}` differ"
      let some (nsExpr, pBody) := isInv? (← instantiateMVars qBody)
        | throwError "mt_inv_alloc: inner goal `{qBody}` is not `inv N P`"
      replaceMainGoal (← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.inv_alloc_goal)
        #[extra, Δp, Δs, nsExpr, e1, pBody]))

  | `(tactic| mt_inv_alloc $ns:term $h:ident as $hInv:ident) => do
    replaceMainGoal (← mtInvAllocHypCore (← getMainGoal) ns h.getId.toString hInv.getId.toString)

  | `(tactic| mt_inv_alloc $ns:term with $h:ident as $hInv:ident) => do
    replaceMainGoal (← mtInvAllocHypCore (← getMainGoal) ns h.getId.toString hInv.getId.toString)

  | `(tactic| mt_wp_frame $h:ident) => do
    replaceMainGoal (← mtWpFrameOneCore (← getMainGoal) h.getId.toString)

  | `(tactic| mt_wp_frame $[ [ $ids,* ] ]?) => do
    let mut g ← getMainGoal
    let names ← match ids with
      | some arr => pure (arr.getElems.map (·.getId.toString))
      | none =>
        g.withContext do
          let some (_, _, Δs, _) ← parseMtEnvsEntails? (← g.getType)
            | throwError "mt_wp_frame: goal is not in `MtEnvsEntails` form"
          collectEnvNames Δs
    for nm in names do
      let [g'] ← mtWpFrameOneCore g nm
        | throwError "mt_wp_frame: unexpected subgoals"
      g := g'
    replaceMainGoal [g]

end X86.Concurrent.IpmMeta

end

/-! ## 5. Smoke Tests -/

section SmokeTests

local stepindex Nat

open X86.Concurrent X86 X86.Process AsmCore Iris Iris.BI

-- 1. Core context engine: `mt_start`, `mt_intro`, `mt_dup`, `mt_rename`, `mt_clear`, `mt_frame`, `mt_assumption`
private example {Extra : ExtraGF} (P Q R : X86MtIPropFor Extra) :
    (iprop(emp) : X86MtIPropFor Extra) ⊢
      iprop(□ P -∗ Q -∗ R -∗ (P ∗ P ∗ R)) := by
  mt_start
  mt_intro #hP hQ hR
  mt_clear hQ
  mt_rename hR => hR'
  mt_dup hP as hP2
  mt_frame [hP, hP2]
  mt_assumption

-- 2. `mt_intros`, `mt_combine`, `mt_sep_assoc`, `mt_split_l`, `mt_split_r`, `mt_exact`, `mt_stop`
private example {Extra : ExtraGF} (P Q R : X86MtIPropFor Extra) :
    (iprop(emp) : X86MtIPropFor Extra) ⊢
      iprop(P -∗ Q -∗ R -∗ (((P ∗ Q) ∗ R) ∗ emp)) := by
  mt_start
  mt_intros
  mt_sep_assoc
  mt_split_l [H]
  · mt_exact H
  · mt_combine H0 H1 as hQR
    mt_stop
    exact .rfl

-- 3. Existentials, disjunctions, pure facts, universal & wand specialization:
--    `mt_cases`, `mt_pure`, `mt_pure_intro`, `mt_exists`, `mt_specialize`, `mt_apply`
private example {Extra : ExtraGF} (P : Nat → X86MtIPropFor Extra) (Q : X86MtIPropFor Extra) :
    iprop((∃ n : Nat, (⌜n = 1⌝ ∗ P n) ∨ (⌜n = 2⌝ ∗ P n)) ∗ (∀ k, P k -∗ Q)) ⊢
      iprop(∃ m : Nat, ⌜m ≥ 1⌝ ∗ Q) := by
  mt_start as ⟨⟨%n, hDisj⟩, hAll⟩
  mt_cases hDisj as (hL | hR)
  · mt_cases hL as ⟨hEq, hP⟩
    mt_pure hEq as hn
    mt_specialize hAll with %n hP
    mt_exists n
    mt_split
    · mt_pure_intro; omega
    · mt_apply hAll
  · mt_cases hR as ⟨%hn, hP⟩
    mt_specialize hAll %n hP
    mt_exists n
    mt_split_r [hAll]
    · mt_pure; omega
    · mt_exact hAll

-- 4. Modalities & later credits: `mt_mod`, `mt_mod_intro`, `mt_next`
private example {Extra : ExtraGF} {E : CoPset} (P Q : X86MtIPropFor Extra) :
    iprop((£ 1 : X86MtIPropFor Extra) ∗ ▷ P ∗ (P -∗ |==> Q)) ⊢
      iprop(|={E, E}=> ▷ Q) := by
  mt_start as ⟨hLc, ⟨hLater, hK⟩⟩
  mt_mod hLater using hLc as hP
  mt_specialize hK with hP
  mt_mod hK as hQ
  mt_mod_intro
  mt_next
  mt_exact hQ

-- 5. Invariant allocation & opening in fupd: `mt_inv_alloc`, `mt_inv`, `mt_mod_intro`
private example {Extra : ExtraGF} (N : X86.Concurrent.Namespace) (addr : BitVec 64) (v : BitVec 32) :
    ptsTo32 (Extra := Extra) addr (.own 1) v ⊢
      iprop(|={(⊤ : CoPset), (⊤ : CoPset)}=> emp) := by
  mt_start as hPt
  mt_inv_alloc N with hPt as hInv
  mt_inv hInv as hPt', hClose
  mt_specialize hClose with hPt'
  mt_mod hClose
  mt_mod_intro
  mt_assumption

-- 6. Invariant opening with `£ 1` in `wpOneStepStop` + `mt_wp_frame`
private example {Extra : ExtraGF} {prog : X86.Program}
    {stop always : MtState → List X86.Effect → Prop} {cpuPre : CpuProfile → Prop}
    {childWp : WpCarrier Extra} {tid : Tid} {N : X86.Concurrent.Namespace} {E : CoPset} {rip : BitVec 64}
    (hsub : N.mask ⊆ E) (I R : X86MtIPropFor Extra)
    (Post : ThreadNext → X86MtIPropFor Extra) :
    iprop(inv N I ∗ (£ 1 : X86MtIPropFor Extra) ∗ R ∗
      (I -∗ wpOneStepStop prog stop childWp tid (E \ N.mask) rip
        (fun tn => iprop(|={E \ N.mask, E \ N.mask}=> (I ∗ (R -∗ Post tn)))) always cpuPre)) ⊢
      wpOneStepStop prog stop childWp tid E rip Post always cpuPre := by
  mt_start as ⟨#hInv, ⟨hLc, ⟨hR, hK⟩⟩⟩
  mt_inv hInv using hLc as hI
  mt_wp_frame hR
  mt_specialize hK with hI
  mt_apply (wpOneStepStop_mono (fun _ _ _ => .rfl) fun _ =>
    wand_intro (X86.Concurrent.fupd_frame_r.trans (X86.Concurrent.fupd_mono ?_)))
  · mt_exact hK
  · exact sep_assoc.mp.trans (sep_mono .rfl (sep_comm.mp.trans wand_elim_right))

-- 7. Löb induction (`mt_loeb` + `mt_next` + `mt_apply`)
private example {Extra : ExtraGF} (P : X86MtIPropFor Extra) :
    iprop(□ (▷ P -∗ P)) ⊢ P := by
  mt_start as #hStep
  mt_loeb as IH
  mt_apply hStep
  mt_exact IH

-- 8. Invariant opening directly on `wpStop` + timeless auto-strip
private example {Extra : ExtraGF} {prog : X86.Program}
    {stop always : MtState → List X86.Effect → Prop} {cpuPre : CpuProfile → Prop}
    {tid : Tid} {N : X86.Concurrent.Namespace} {E : CoPset} {rip : BitVec 64}
    (hsub : N.mask ⊆ E) (addr : BitVec 64) (v : BitVec 64) :
    iprop(inv N (ptsTo64 (Extra := Extra) addr (.own 1) v) ∗
      (ptsTo64 addr (.own 1) v -∗
        wpOneStepStop prog stop (wpStopCarrier prog stop always cpuPre) tid (E \ N.mask) rip
          (fun tn => iprop(|={E \ N.mask, E \ N.mask}=>
            (ptsTo64 addr (.own 1) v ∗
              threadContOf (wpStopCarrier prog stop always cpuPre) tid E tn)))
          always cpuPre)) ⊢
      wpStop prog stop tid E rip always cpuPre := by
  mt_start as ⟨#hInv, hK⟩
  mt_inv hInv as hPt
  mt_specialize hK with hPt
  mt_exact hK

end SmokeTests
