/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.MtWpUnified
public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Core.IPM.Core
public meta import Lean
import Iris.BI.DerivedLaws
import Iris.BI.DerivedLawsLater

/-!
# Native Iris Proof Mode & Concurrency Tactics (`ProofLib.Arm64.Concurrent.Lib.Ipm`)

- **Layer / Role**: Untrusted AArch64 concurrency proof infrastructure (`Role::Proof`, 0 TCB).
- **Purpose**: Provides a fast, deterministic, zero-`Qq` Iris Proof Mode directly over
  `MtIPropFor Extra` (`Iris.IProp (MtGF Extra)`) together with concurrency-specific tactics:
  1. **Missing `Timeless` / `Persistent` instances** for `ownMtFrag` and `ownMtStateAuth` (other
     core assertions already carry instances in `MtWorld`, `MtInvariants`, `MtWpUnified`, `Steps`).
  2. **Open modality & invariant typeclasses** (`MtIsExcept0`, `MtElimModal`, `MtElimInv`,
     `MtElimInvLc`) covering `|==>`, `|={E,E}=>`, mask-changing `|={E1,E2}=>`, timeless `▷`,
     `◇`, `£ 1 ∗ ▷`, and `inv N I` across `|={E1,E2}=>`, `wpOneStepModeStop`, `wpModeStop`,
     `wpStop`, and `twpStop`.
  3. **Balanced named hypothesis environment (`MtEnv`, `MtEnvsEntails`)** with `O(log n)`
     extraction, splitting, later-stripping, and Iris-style pretty-printing.
  4. **Core IPM tactics**: `mt_start`, `mt_intro`, `mt_frame`, `mt_apply`, `mt_specialize`,
     `mt_split`, `mt_splitl`, `mt_splitr`, `mt_mod`, `mt_modintro`, `mt_inv`, `mt_loeb`,
     `mt_next`, `mt_exists`, `mt_cases`, `mt_pure`, `mt_exact`.
  5. **Curried WP step lemmas & AArch64 stepping tactics**: `wpModeStop_mono_ipm`,
     `wpOneStepModeStop_wand`, `wpModeStop_step_ipm`, `wpStop_step_lc_ipm`,
     `wpStop_step_later_ipm`, `wpModeStop_step_pure_ipm`, `wpStop_step_pure_ipm`,
     `wpStop_step_pure_later_ipm`, `mt_step`, `mt_step_later`, and `mt_steps`.
-/

set_option autoImplicit false

public section

local stepindex Nat

/-- Display syntax categories for clean Iris-style `MtEnvsEntails` proof states. -/
declare_syntax_cat mtIpmPersLine
declare_syntax_cat mtIpmSpatLine
syntax "□ " ident " : " term : mtIpmPersLine
syntax ident " : " term : mtIpmSpatLine
syntax (name := mtIpmGoalView)
  "MT-IPM" (ppLine mtIpmPersLine)* ppLine "────────────────────────"
  (ppLine mtIpmSpatLine)* ppLine "⊢ " term : term

/-- Pattern syntax for `mt_start`, `mt_intro`, and `mt_cases`. -/
declare_syntax_cat mtPat
syntax ident : mtPat
syntax "_" : mtPat
syntax "*" : mtPat
syntax "#" ident : mtPat
syntax "%" ident : mtPat
syntax "⟨" mtPat ", " mtPat "⟩" : mtPat
syntax "(" mtPat " | " mtPat ")" : mtPat

/-- Specialization argument syntax for `mt_specialize`. -/
declare_syntax_cat mtSpecArg
syntax ident : mtSpecArg
syntax "%" term:max : mtSpecArg

syntax (name := mtStartTac) "mt_start" (" as " mtPat)? : tactic
syntax (name := mtIntroTac) "mt_intro" (colGt mtPat)+ : tactic
syntax (name := mtFrameTac) "mt_frame" (" [" ident,* "]")? : tactic
syntax (name := mtExactTac) "mt_exact" colGt ident : tactic
syntax (name := mtPureTac) "mt_pure" (colGt ident " as " ident)? : tactic
syntax (name := mtExistsTac) "mt_exists" colGt term,+ : tactic
syntax (name := mtSplitTac) "mt_split" : tactic
syntax (name := mtSplitLTac) "mt_splitl" " [" ident,* "]" : tactic
syntax (name := mtSplitRTac) "mt_splitr" " [" ident,* "]" : tactic
syntax (name := mtCasesTac) "mt_cases" colGt ident (" as " mtPat)? : tactic
syntax (name := mtCasesWithTac) "mt_cases" colGt ident " with " str : tactic
syntax (name := mtModTac) "mt_mod" colGt ident (" using " ident)? (" as " ident)? : tactic
syntax (name := mtModIntroTac) "mt_modintro" : tactic
syntax (name := mtInvTac) "mt_inv" colGt ident (" using " ident)? " as " ident (", " ident)? : tactic
syntax (name := mtInvStarTac) "mt_inv" colGt ident (" using " ident)? " as " "*" (", " ident)? : tactic
syntax (name := mtLoebTac) "mt_loeb" " as " ident : tactic
syntax (name := mtNextTac) "mt_next" : tactic
syntax (name := mtApplyTac) "mt_apply" colGt term : tactic
syntax (name := mtSpecializeTac) "mt_specialize" colGt ident " with " (colGt mtSpecArg)+ : tactic
syntax (name := mtStepTac) "mt_step" (" using " term)? (" with " ident)? : tactic
syntax (name := mtStepLaterTac) "mt_step_later" (" using " term)? : tactic
syntax (name := mtStepsNTac) "mt_steps " num : tactic
syntax (name := mtStepsTac) "mt_steps" : tactic

/-- Propagate `iprop(...)` inside self-naming `"h" ∷ P` / `named "h" P` wrappers. -/
macro_rules
  | `(iprop($n ∷ $P)) => ``(AtomSep.IPM.named $n iprop($P))
  | `(iprop(AtomSep.IPM.named $n $P)) => ``(AtomSep.IPM.named $n iprop($P))
  | `(iprop(named $n $P)) => ``(AtomSep.IPM.named $n iprop($P))

namespace ProofLib.Arm64.Concurrent.Lib.Ipm

open _root_.Arm64 _root_.Arm64.Process AsmCore
open AtomSep.MtIris
open AtomSep (DiscreteVal MachineRegs)
open ProofLib.Arm64.Concurrent.Lib
open Iris Iris.BI Iris.BIFUpdate

/-! ## 1. Missing Instances & Leibniz Antisymmetry -/

section BaseLaws

variable {Extra : Nat → Iris.GFunctor}

instance instPersistentNamed (name : String) (P : MtIPropFor Extra) [h : Iris.BI.Persistent P] :
    Iris.BI.Persistent (AtomSep.IPM.named name P) := h

instance instTimelessNamed (name : String) (P : MtIPropFor Extra) [h : Iris.BI.Timeless P] :
    Iris.BI.Timeless (AtomSep.IPM.named name P) := h

instance instPersistentOwnMtFragCoreId (f : MtMachineFrag) [Iris.ORA.CoreId f] :
    Persistent (ownMtFrag (Extra := Extra) f) where
  persistent := (ownMtFrag_coreId_pers f).trans and_elim_r

/-- Leibniz antisymmetry on `MtIPropFor Extra` (since `UPred` is a Leibniz subtype). -/
theorem mtIProp_antisymm {P Q : MtIPropFor Extra} (h1 : P ⊢ Q) (h2 : Q ⊢ P) : P = Q := by
  apply Iris.UPred.ext
  funext n x
  exact propext ⟨fun hp => h1 n x hp, fun hq => h2 n x hq⟩

theorem mtIProp_eq_of_bientails {P Q : MtIPropFor Extra} (h : P ⊣⊢ Q) : P = Q :=
  mtIProp_antisymm h.mp h.mpr

theorem mt_sep_assoc_eq (A B C : MtIPropFor Extra) :
    iprop((A ∗ B) ∗ C) = iprop(A ∗ (B ∗ C)) :=
  mtIProp_eq_of_bientails sep_assoc

theorem mt_sep_comm_eq (A B : MtIPropFor Extra) :
    iprop(A ∗ B) = iprop(B ∗ A) :=
  mtIProp_eq_of_bientails sep_comm

theorem mt_emp_sep_eq (A : MtIPropFor Extra) :
    iprop(emp ∗ A) = A :=
  mtIProp_eq_of_bientails emp_sep

theorem mt_sep_emp_eq (A : MtIPropFor Extra) :
    iprop(A ∗ emp) = A :=
  mtIProp_eq_of_bientails sep_emp

theorem mt_pers_emp_eq :
    (iprop(□ emp) : MtIPropFor Extra) = iprop(emp) :=
  mtIProp_eq_of_bientails intuitionistically_emp

theorem mt_pers_sep_eq (A B : MtIPropFor Extra) :
    iprop(□ (A ∗ B)) = iprop(□ A ∗ □ B) :=
  mtIProp_antisymm
    (and_intro (intuitionistically_mono sep_elim_left) (intuitionistically_mono sep_elim_right) |>.trans
      persistent_and_sep_mp)
    (intuitionistically_sep_mpr)

theorem mt_pers_dup_eq (A : MtIPropFor Extra) :
    iprop(□ A) = iprop(□ A ∗ □ A) :=
  mtIProp_eq_of_bientails intuitionistically_sep_idem.symm

theorem mt_pers_idem_eq (A : MtIPropFor Extra) :
    iprop(□ □ A) = iprop(□ A) :=
  mtIProp_eq_of_bientails intuitionistically_idem

theorem twpStop_fupd {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} :
    iprop(|={E, E}=> twpStop (Extra := Extra) prog stop tid E pc) ⊢
      twpStop prog stop tid E pc := by
  rw [← wpModeStop_tot]; exact wpModeStop_fupd

theorem bupd_twpStop {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} :
    iprop(|==> twpStop (Extra := Extra) prog stop tid E pc) ⊢
      twpStop prog stop tid E pc := by
  rw [← wpModeStop_tot]; exact bupd_wpModeStop

theorem bupd_wpOneStepModeStop {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {Post : ThreadNextU → MtIPropFor Extra} :
    iprop(|==> wpOneStepModeStop m prog stop W tid E pc Post) ⊢
      wpOneStepModeStop m prog stop W tid E pc Post :=
  bupd_fupd.trans fupd_wpOneStepModeStop

theorem bupd_wpOneStepMode {m : WpMode} {prog : Arm64.Program}
    {Φ : MtState → TermOutcome → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {Post : ThreadNextU → MtIPropFor Extra} :
    iprop(|==> wpOneStepMode m prog Φ W tid E pc Post) ⊢
      wpOneStepMode m prog Φ W tid E pc Post :=
  bupd_fupd.trans fupd_wpOneStepMode

theorem wpOneStepModeStop_fupd_post {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {Post : ThreadNextU → MtIPropFor Extra} :
    wpOneStepModeStop m prog stop W tid E pc (fun tn => iprop(|={E, E}=> Post tn)) ⊢
      wpOneStepModeStop m prog stop W tid E pc Post :=
  AtomSep.MtIris.fupd_intro.trans wpOneStepModeStop_fupd_open

end BaseLaws

/-! ## 2. Open Modality & Invariant Elimination Typeclasses -/

section ModalityClasses

variable {Extra : Nat → Iris.GFunctor}

/-- Goals that absorb `◇` (`except0`). Unlocks automatic timeless `▷` elimination. -/
class MtIsExcept0 (Q : MtIPropFor Extra) : Prop where
  is_except0 : iprop(◇ Q) ⊢ Q

instance instMtIsExcept0Except0 (Q : MtIPropFor Extra) : MtIsExcept0 iprop(◇ Q) where
  is_except0 := except0_idem.mp

instance instMtIsExcept0Later (Q : MtIPropFor Extra) : MtIsExcept0 iprop(▷ Q) where
  is_except0 := except0_later

instance instMtIsExcept0Fupd (E1 E2 : CoPset) (Q : MtIPropFor Extra) :
    MtIsExcept0 iprop(|={E1, E2}=> Q) where
  is_except0 := except0_fupd_elim

instance instMtIsExcept0Bupd (Q : MtIPropFor Extra) [h : MtIsExcept0 Q] :
    MtIsExcept0 iprop(|==> Q) where
  is_except0 := except0_bupd.trans (BIUpdate.mono h.is_except0)

instance instMtIsExcept0Wand (P Q : MtIPropFor Extra) [h : MtIsExcept0 Q] :
    MtIsExcept0 iprop(P -∗ Q) where
  is_except0 := wand_intro <|
    ((sep_mono .rfl except0_intro).trans except0_sep.mpr).trans
      ((except0_mono wand_elim_left).trans h.is_except0)

instance instMtIsExcept0Forall {α : Sort _} (Φ : α → MtIPropFor Extra) [h : ∀ x, MtIsExcept0 (Φ x)] :
    MtIsExcept0 iprop(∀ x, Φ x) where
  is_except0 := forall_intro fun x => (except0_mono (forall_elim x)).trans (h x).is_except0

private theorem isExcept0_of_fupd {E : CoPset} {Q : MtIPropFor Extra}
    (hf : iprop(|={E, E}=> Q) ⊢ Q) : iprop(◇ Q) ⊢ Q :=
  ((except0_mono AtomSep.MtIris.fupd_intro).trans except0_fupd_elim).trans hf

instance instMtIsExcept0WpModeStop {m prog stop tid E pc} :
    MtIsExcept0 (wpModeStop (Extra := Extra) m prog stop tid E pc) where
  is_except0 := isExcept0_of_fupd wpModeStop_fupd

instance instMtIsExcept0WpStop {prog stop tid E pc} :
    MtIsExcept0 (wpStop (Extra := Extra) prog stop tid E pc) where
  is_except0 := isExcept0_of_fupd wpStop_fupd

instance instMtIsExcept0TwpStop {prog stop tid E pc} :
    MtIsExcept0 (twpStop (Extra := Extra) prog stop tid E pc) where
  is_except0 := isExcept0_of_fupd twpStop_fupd

instance instMtIsExcept0WpOneStepModeStop {m prog stop W tid E pc Post} :
    MtIsExcept0 (wpOneStepModeStop (Extra := Extra) m prog stop W tid E pc Post) where
  is_except0 := isExcept0_of_fupd fupd_wpOneStepModeStop

instance instMtIsExcept0WpMode {m prog Φ tid E pc} :
    MtIsExcept0 (wpMode (Extra := Extra) m prog Φ tid E pc) where
  is_except0 := isExcept0_of_fupd wpMode_fupd

instance instMtIsExcept0WpOneStepMode {m prog Φ W tid E pc Post} :
    MtIsExcept0 (wpOneStepMode (Extra := Extra) m prog Φ W tid E pc Post) where
  is_except0 := isExcept0_of_fupd fupd_wpOneStepMode

/-- Open modality elimination class: turns spatial `P` into `P'` and goal `Q` into `Q'`. -/
class MtElimModal (P : MtIPropFor Extra) (P' : outParam (MtIPropFor Extra))
    (Q : MtIPropFor Extra) (Q' : outParam (MtIPropFor Extra)) : Prop where
  elim_modal : ∀ {R : MtIPropFor Extra}, (iprop(P' ∗ R) ⊢ Q') → (iprop(P ∗ R) ⊢ Q)

private theorem elimModal_bupd_of {P Q : MtIPropFor Extra} (hb : iprop(|==> Q) ⊢ Q) :
    MtElimModal iprop(|==> P) P Q Q where
  elim_modal h := (BIUpdate.frame_right.trans (BIUpdate.mono h)).trans hb

private theorem elimModal_fupd_same_of {E : CoPset} {P Q : MtIPropFor Extra}
    (hf : iprop(|={E, E}=> Q) ⊢ Q) :
    MtElimModal iprop(|={E, E}=> P) P Q Q where
  elim_modal h := (AtomSep.MtIris.fupd_frame_r.trans (AtomSep.MtIris.fupd_mono h)).trans hf

-- `|==>` elimination
instance instMtElimModalBupdBupd (P Q : MtIPropFor Extra) :
    MtElimModal iprop(|==> P) P iprop(|==> Q) iprop(|==> Q) :=
  elimModal_bupd_of BIUpdate.trans

instance instMtElimModalBupdFupd (E1 E2 : CoPset) (P Q : MtIPropFor Extra) :
    MtElimModal iprop(|==> P) P iprop(|={E1, E2}=> Q) iprop(|={E1, E2}=> Q) where
  elim_modal h :=
    ((sep_mono bupd_fupd .rfl).trans AtomSep.MtIris.fupd_frame_r).trans
      ((AtomSep.MtIris.fupd_mono h).trans AtomSep.MtIris.fupd_trans)

instance instMtElimModalBupdWpModeStop {m prog stop tid E pc} (P : MtIPropFor Extra) :
    MtElimModal iprop(|==> P) P
      (wpModeStop (Extra := Extra) m prog stop tid E pc)
      (wpModeStop m prog stop tid E pc) :=
  elimModal_bupd_of bupd_wpModeStop

instance instMtElimModalBupdWpStop {prog stop tid E pc} (P : MtIPropFor Extra) :
    MtElimModal iprop(|==> P) P
      (wpStop (Extra := Extra) prog stop tid E pc)
      (wpStop prog stop tid E pc) :=
  elimModal_bupd_of bupd_wpStop

instance instMtElimModalBupdTwpStop {prog stop tid E pc} (P : MtIPropFor Extra) :
    MtElimModal iprop(|==> P) P
      (twpStop (Extra := Extra) prog stop tid E pc)
      (twpStop prog stop tid E pc) :=
  elimModal_bupd_of bupd_twpStop

instance instMtElimModalBupdWpOneStepModeStop {m prog stop W tid E pc Post} (P : MtIPropFor Extra) :
    MtElimModal iprop(|==> P) P
      (wpOneStepModeStop (Extra := Extra) m prog stop W tid E pc Post)
      (wpOneStepModeStop m prog stop W tid E pc Post) :=
  elimModal_bupd_of bupd_wpOneStepModeStop

instance instMtElimModalBupdWpMode {m prog Φ tid E pc} (P : MtIPropFor Extra) :
    MtElimModal iprop(|==> P) P
      (wpMode (Extra := Extra) m prog Φ tid E pc)
      (wpMode m prog Φ tid E pc) :=
  elimModal_bupd_of bupd_wpMode

instance instMtElimModalBupdWpOneStepMode {m prog Φ W tid E pc Post} (P : MtIPropFor Extra) :
    MtElimModal iprop(|==> P) P
      (wpOneStepMode (Extra := Extra) m prog Φ W tid E pc Post)
      (wpOneStepMode m prog Φ W tid E pc Post) :=
  elimModal_bupd_of bupd_wpOneStepMode

-- `|={E1,E2}=>` elimination (same-mask instances have higher priority than mask-changing!)
instance (priority := default + 20) instMtElimModalFupdFupd (E1 E2 E3 : CoPset) (P Q : MtIPropFor Extra) :
    MtElimModal iprop(|={E1, E2}=> P) P iprop(|={E1, E3}=> Q) iprop(|={E2, E3}=> Q) where
  elim_modal h :=
    (AtomSep.MtIris.fupd_frame_r.trans (AtomSep.MtIris.fupd_mono h)).trans AtomSep.MtIris.fupd_trans

instance instMtElimModalFupdWpModeStop {m prog stop tid E pc} (P : MtIPropFor Extra) :
    MtElimModal iprop(|={E, E}=> P) P
      (wpModeStop (Extra := Extra) m prog stop tid E pc)
      (wpModeStop m prog stop tid E pc) :=
  elimModal_fupd_same_of wpModeStop_fupd

instance instMtElimModalFupdWpStop {prog stop tid E pc} (P : MtIPropFor Extra) :
    MtElimModal iprop(|={E, E}=> P) P
      (wpStop (Extra := Extra) prog stop tid E pc)
      (wpStop prog stop tid E pc) :=
  elimModal_fupd_same_of wpStop_fupd

instance instMtElimModalFupdTwpStop {prog stop tid E pc} (P : MtIPropFor Extra) :
    MtElimModal iprop(|={E, E}=> P) P
      (twpStop (Extra := Extra) prog stop tid E pc)
      (twpStop prog stop tid E pc) :=
  elimModal_fupd_same_of twpStop_fupd

instance (priority := default + 20) instMtElimModalFupdWpOneStepModeStopSame
    {m prog stop W tid E pc Post} (P : MtIPropFor Extra) :
    MtElimModal iprop(|={E, E}=> P) P
      (wpOneStepModeStop (Extra := Extra) m prog stop W tid E pc Post)
      (wpOneStepModeStop m prog stop W tid E pc Post) :=
  elimModal_fupd_same_of fupd_wpOneStepModeStop

instance instMtElimModalFupdWpOneStepModeStopOpen
    {m prog stop W tid E1 E2 pc Post} (P : MtIPropFor Extra) :
    MtElimModal iprop(|={E1, E2}=> P) P
      (wpOneStepModeStop (Extra := Extra) m prog stop W tid E1 pc Post)
      (wpOneStepModeStop m prog stop W tid E2 pc (fun tn => iprop(|={E2, E1}=> Post tn))) where
  elim_modal h :=
    (AtomSep.MtIris.fupd_frame_r.trans (AtomSep.MtIris.fupd_mono h)).trans
      wpOneStepModeStop_fupd_open

instance instMtElimModalFupdWpMode {m prog Φ tid E pc} (P : MtIPropFor Extra) :
    MtElimModal iprop(|={E, E}=> P) P
      (wpMode (Extra := Extra) m prog Φ tid E pc)
      (wpMode m prog Φ tid E pc) :=
  elimModal_fupd_same_of wpMode_fupd

instance (priority := default + 20) instMtElimModalFupdWpOneStepModeSame
    {m prog Φ W tid E pc Post} (P : MtIPropFor Extra) :
    MtElimModal iprop(|={E, E}=> P) P
      (wpOneStepMode (Extra := Extra) m prog Φ W tid E pc Post)
      (wpOneStepMode m prog Φ W tid E pc Post) :=
  elimModal_fupd_same_of fupd_wpOneStepMode

instance instMtElimModalFupdWpOneStepModeOpen
    {m prog Φ W tid E1 E2 pc Post} (P : MtIPropFor Extra) :
    MtElimModal iprop(|={E1, E2}=> P) P
      (wpOneStepMode (Extra := Extra) m prog Φ W tid E1 pc Post)
      (wpOneStepMode m prog Φ W tid E2 pc (fun tn => iprop(|={E2, E1}=> Post tn))) where
  elim_modal h :=
    (AtomSep.MtIris.fupd_frame_r.trans (AtomSep.MtIris.fupd_mono h)).trans
      wpOneStepMode_fupd_open

-- `◇ P` and timeless `▷ P` elimination into any `MtIsExcept0` goal
instance (priority := low) instMtElimModalExcept0 (P Q : MtIPropFor Extra) [hQ : MtIsExcept0 Q] :
    MtElimModal iprop(◇ P) P Q Q where
  elim_modal h :=
    ((sep_mono .rfl except0_intro).trans except0_sep.mpr).trans
      ((except0_mono h).trans hQ.is_except0)

instance (priority := low) instMtElimModalTimeless (P Q : MtIPropFor Extra)
    [Timeless P] [hQ : MtIsExcept0 Q] :
    MtElimModal iprop(▷ P) P Q Q where
  elim_modal h :=
    (sep_mono Timeless.timeless .rfl).trans
      ((instMtElimModalExcept0 P Q).elim_modal h)

-- `£ 1 ∗ ▷ P` elimination via `lc_fupd_elim_later`
private theorem lc_later_to_fupd {E : CoPset} {P : MtIPropFor Extra} :
    iprop((£ 1 : MtIPropFor Extra) ∗ ▷ P) ⊢ iprop(|={E, E}=> P) :=
  wand_elim (wand_entails (Iris.lc_fupd_elim_later (E := E)))

instance instMtElimModalLcLaterFupd (E1 E2 : CoPset) (P Q : MtIPropFor Extra) :
    MtElimModal iprop((£ 1 : MtIPropFor Extra) ∗ ▷ P) P
      iprop(|={E1, E2}=> Q) iprop(|={E1, E2}=> Q) where
  elim_modal h :=
    (sep_mono (lc_later_to_fupd (E := E1)) .rfl).trans
      ((instMtElimModalFupdFupd E1 E1 E2 P Q).elim_modal h)

instance instMtElimModalLcLaterWpModeStop {m prog stop tid E pc} (P : MtIPropFor Extra) :
    MtElimModal iprop((£ 1 : MtIPropFor Extra) ∗ ▷ P) P
      (wpModeStop (Extra := Extra) m prog stop tid E pc)
      (wpModeStop m prog stop tid E pc) where
  elim_modal h :=
    (sep_mono (lc_later_to_fupd (E := E)) .rfl).trans
      ((instMtElimModalFupdWpModeStop P).elim_modal h)

instance instMtElimModalLcLaterWpStop {prog stop tid E pc} (P : MtIPropFor Extra) :
    MtElimModal iprop((£ 1 : MtIPropFor Extra) ∗ ▷ P) P
      (wpStop (Extra := Extra) prog stop tid E pc)
      (wpStop prog stop tid E pc) where
  elim_modal h :=
    (sep_mono (lc_later_to_fupd (E := E)) .rfl).trans
      ((instMtElimModalFupdWpStop P).elim_modal h)

instance instMtElimModalLcLaterTwpStop {prog stop tid E pc} (P : MtIPropFor Extra) :
    MtElimModal iprop((£ 1 : MtIPropFor Extra) ∗ ▷ P) P
      (twpStop (Extra := Extra) prog stop tid E pc)
      (twpStop prog stop tid E pc) where
  elim_modal h :=
    (sep_mono (lc_later_to_fupd (E := E)) .rfl).trans
      ((instMtElimModalFupdTwpStop P).elim_modal h)

instance instMtElimModalLcLaterWpOneStepModeStop {m prog stop W tid E pc Post} (P : MtIPropFor Extra) :
    MtElimModal iprop((£ 1 : MtIPropFor Extra) ∗ ▷ P) P
      (wpOneStepModeStop (Extra := Extra) m prog stop W tid E pc Post)
      (wpOneStepModeStop m prog stop W tid E pc Post) where
  elim_modal h :=
    (sep_mono (lc_later_to_fupd (E := E)) .rfl).trans
      ((instMtElimModalFupdWpOneStepModeStopSame P).elim_modal h)

-- Propagation under wands (low priority)
instance (priority := low - 10) instMtElimModalWand
    (P P' A Q Q' : MtIPropFor Extra) [h : MtElimModal P P' Q Q'] :
    MtElimModal P P' iprop(A -∗ Q) iprop(A -∗ Q') where
  elim_modal {R} hcont :=
    wand_intro <| by
      rw [mt_sep_assoc_eq]
      exact h.elim_modal (by rw [← mt_sep_assoc_eq]; exact wand_elim hcont)

/-- Helper: open `inv N I` around `wpOneStepModeStop` with postcondition fancy update. -/
theorem wpOneStepModeStop_inv_fupd {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {N E : CoPset} {pc : BitVec 64}
    {I : MtIPropFor Extra} {Post : ThreadNextU → MtIPropFor Extra}
    (hsub : N ⊆ E) :
    iprop(inv N I ∗
      (▷ I -∗ wpOneStepModeStop m prog stop W tid (E \ N) pc
        (fun tn => iprop(|={E \ N, E \ N}=> (▷ I ∗ Post tn))))) ⊢
      wpOneStepModeStop m prog stop W tid E pc Post :=
  (sep_mono .rfl (wand_mono .rfl wpOneStepModeStop_fupd_post)).trans
    (wpOneStepModeStop_inv hsub)

/-- Timeless variant of `wpOneStepModeStop_inv_fupd`. -/
theorem wpOneStepModeStop_inv_timeless_fupd {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {N E : CoPset} {pc : BitVec 64}
    {I : MtIPropFor Extra} [Timeless I] {Post : ThreadNextU → MtIPropFor Extra}
    (hsub : N ⊆ E) :
    iprop(inv N I ∗
      (I -∗ wpOneStepModeStop m prog stop W tid (E \ N) pc
        (fun tn => iprop(|={E \ N, E \ N}=> (I ∗ Post tn))))) ⊢
      wpOneStepModeStop m prog stop W tid E pc Post :=
  (sep_mono .rfl (wand_mono .rfl wpOneStepModeStop_fupd_post)).trans
    (wpOneStepModeStop_inv_timeless hsub)

/-- Later-credit (`£ 1`) variant of `wpOneStepModeStop_inv_fupd` for non-timeless `I`. -/
theorem wpOneStepModeStop_inv_lc_fupd {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {N E : CoPset} {pc : BitVec 64}
    {I : MtIPropFor Extra} {Post : ThreadNextU → MtIPropFor Extra}
    (hsub : N ⊆ E) :
    iprop(inv N I ∗ (£ 1 : MtIPropFor Extra) ∗
      (I -∗ wpOneStepModeStop m prog stop W tid (E \ N) pc
        (fun tn => iprop(|={E \ N, E \ N}=> (I ∗ Post tn))))) ⊢
      wpOneStepModeStop m prog stop W tid E pc Post :=
  (sep_mono .rfl (sep_mono .rfl (wand_mono .rfl wpOneStepModeStop_fupd_post))).trans
    (wpOneStepModeStop_inv_lc hsub)

end ModalityClasses

/-! ## 3. Curried IPM-Friendly Weakest-Precondition Lemmas -/

section WpIpmLemmas

variable {Extra : Nat → Iris.GFunctor}
variable {prog : Arm64.Program} {stop stop1 stop2 : MtState → List Arm64.Effect → Prop}

theorem wpModeStop_mono_ipm {m : WpMode} {tid : Tid} {E : CoPset} {pc : BitVec 64}
    (hstop : ∀ ms tr, stop1 ms tr → stop2 ms tr) :
    (iprop(emp) : MtIPropFor Extra) ⊢
      iprop(wpModeStop m prog stop1 tid E pc -∗ wpModeStop m prog stop2 tid E pc) :=
  wand_intro (emp_sep.mp.trans (wpModeStop_mono hstop tid E pc))

theorem wpOneStepModeStop_wand {m : WpMode} {W : WpCarrier Extra}
    {tid : Tid} {E : CoPset} {pc : BitVec 64}
    {Post1 Post2 : ThreadNextU → MtIPropFor Extra} :
    wpOneStepModeStop m prog stop W tid E pc Post1 ⊢
      iprop((∀ tn, Post1 tn -∗ Post2 tn) -∗ wpOneStepModeStop m prog stop W tid E pc Post2) :=
  wand_intro <| wpOneStepModeStop_frame_r.trans <|
    wpOneStepModeStop_mono (fun _ _ _ => .rfl) fun tn =>
      (sep_mono .rfl (forall_elim tn)).trans wand_elim_right

theorem wpModeStop_step_ipm {m : WpMode} {tid : Tid} {E : CoPset} {pc pc' : BitVec 64}
    {A B : MtIPropFor Extra}
    (hstep : A ⊢ wpOneStepModeStop .tot prog stop (wpModeStop m prog stop) tid E pc
      (fun tn => iprop(⌜tn = .runnable pc'⌝ ∗ B))) :
    (iprop(emp) : MtIPropFor Extra) ⊢
      iprop(A -∗ (B -∗ wpModeStop m prog stop tid E pc') -∗ wpModeStop m prog stop tid E pc) :=
  wand_intro <| emp_sep.mp.trans <| wand_intro <|
    wpModeStop_step_run hstep .rfl wand_elim_right

private theorem sep_wand2_elim {A B C : MtIPropFor Extra} :
    iprop(A ∗ B ∗ (A -∗ B -∗ C)) ⊢ C := by
  rw [mt_sep_comm_eq B, ← mt_sep_assoc_eq]
  exact (sep_mono wand_elim_right .rfl).trans wand_elim_left

theorem wpStop_step_lc_ipm {tid : Tid} {E : CoPset} {pc pc' : BitVec 64}
    {A B : MtIPropFor Extra}
    (hstep : A ⊢ wpOneStepModeStop .tot prog stop (wpStop prog stop) tid E pc
      (fun tn => iprop(⌜tn = .runnable pc'⌝ ∗ B))) :
    (iprop(emp) : MtIPropFor Extra) ⊢
      iprop(A -∗ ((£ 1 : MtIPropFor Extra) -∗ B -∗ wpStop prog stop tid E pc') -∗
        wpStop prog stop tid E pc) :=
  wand_intro <| emp_sep.mp.trans <| wand_intro <|
    wpStop_step_run_lc hstep .rfl sep_wand2_elim

theorem wpStop_step_later_ipm {tid : Tid} {E : CoPset} {pc pc' : BitVec 64}
    {A B : MtIPropFor Extra}
    (hstep : A ⊢ wpOneStepModeStop .tot prog stop (wpStop prog stop) tid E pc
      (fun tn => iprop(⌜tn = .runnable pc'⌝ ∗ B))) :
    (iprop(emp) : MtIPropFor Extra) ⊢
      iprop(A -∗ ▷ ((£ 1 : MtIPropFor Extra) -∗ B -∗ wpStop prog stop tid E pc') -∗
        wpStop prog stop tid E pc) :=
  wand_intro <| emp_sep.mp.trans <| wand_intro <|
    wpStop_step_run_later (L := iprop((£ 1 : MtIPropFor Extra) -∗ B -∗ wpStop prog stop tid E pc'))
      (R := iprop(emp)) hstep (sep_mono .rfl sep_emp.mpr)
      (by rw [mt_sep_emp_eq]; exact sep_wand2_elim)

theorem wpModeStop_step_pure_ipm {m : WpMode} {tid : Tid} {E : CoPset}
    {pc pc' : BitVec 64} {word : BitVec 32} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (heval : evalPureWord? pc word rb = some (pc', rb')) :
    (iprop(emp) : MtIPropFor Extra) ⊢
      iprop(codeWord pc word -∗ regsOwnAt tid rb -∗ erasedTrace -∗
        (regsOwnAt tid rb' -∗ wpModeStop m prog stop tid E pc') -∗
        wpModeStop m prog stop tid E pc) :=
  wand_intro <| emp_sep.mp.trans <| wand_intro <| wand_intro <| wand_intro <|
    wpModeStop_step_run (wpOneStep_evalPureWord halign heval)
      (sep_mono (sep_assoc.mp) .rfl) wand_elim_right

theorem wpStop_step_pure_ipm {tid : Tid} {E : CoPset}
    {pc pc' : BitVec 64} {word : BitVec 32} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (heval : evalPureWord? pc word rb = some (pc', rb')) :
    (iprop(emp) : MtIPropFor Extra) ⊢
      iprop(codeWord pc word -∗ regsOwnAt tid rb -∗ erasedTrace -∗
        ((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb' -∗ wpStop prog stop tid E pc') -∗
        wpStop prog stop tid E pc) :=
  wand_intro <| emp_sep.mp.trans <| wand_intro <| wand_intro <| wand_intro <|
    wpStop_step_run_lc (wpOneStep_evalPureWord halign heval)
      (sep_mono (sep_assoc.mp) .rfl) sep_wand2_elim

theorem wpStop_step_pure_later_ipm {tid : Tid} {E : CoPset}
    {pc pc' : BitVec 64} {word : BitVec 32} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (heval : evalPureWord? pc word rb = some (pc', rb')) :
    (iprop(emp) : MtIPropFor Extra) ⊢
      iprop(codeWord pc word -∗ regsOwnAt tid rb -∗ erasedTrace -∗
        ▷ ((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb' -∗ wpStop prog stop tid E pc') -∗
        wpStop prog stop tid E pc) :=
  wand_intro <| emp_sep.mp.trans <| wand_intro <| wand_intro <| wand_intro <|
    wpStop_step_run_later
      (L := iprop((£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rb' -∗ wpStop prog stop tid E pc'))
      (R := iprop(emp)) (wpOneStep_evalPureWord halign heval)
      (sep_mono (sep_assoc.mp) sep_emp.mpr)
      (by rw [mt_sep_emp_eq]; exact sep_wand2_elim)

end WpIpmLemmas

/-! ## 4. Balanced Named Hypothesis Environment (`MtEnv` & `MtEnvsEntails`) -/

/-- Named balanced binary tree of `MtIPropFor Extra` hypotheses. -/
inductive MtEnv (Extra : Nat → Iris.GFunctor) where
  | empty
  | leaf (name : String) (P : MtIPropFor Extra)
  | node (l r : MtEnv Extra)

/-- Separating-conjunction interpretation of an `MtEnv`. -/
@[expose] def MtEnv.interp {Extra : Nat → Iris.GFunctor} : MtEnv Extra → MtIPropFor Extra
  | .empty => iprop(emp)
  | .leaf _ P => P
  | .node l r => iprop(l.interp ∗ r.interp)

/-- Iris Proof Mode judgment over `MtIPropFor Extra`:
    persistent context `□ Δp` and spatial context `Δs` entail `Q`. -/
@[expose] def MtEnvsEntails {Extra : Nat → Iris.GFunctor}
    (Δp Δs : MtEnv Extra) (Q : MtIPropFor Extra) : Prop :=
  iprop(□ Δp.interp ∗ Δs.interp) ⊢ Q

section EnvRules

variable {Extra : Nat → Iris.GFunctor}

-- `O(log n)` pull / join / split lemmas on `MtEnv`
theorem MtEnv.pull_leaf (name : String) (P : MtIPropFor Extra) :
    (MtEnv.leaf name P).interp = iprop(P ∗ (MtEnv.empty (Extra := Extra)).interp) :=
  (mt_sep_emp_eq P).symm

theorem MtEnv.pull_node_left {l l' r : MtEnv Extra} {P : MtIPropFor Extra}
    (h : l.interp = iprop(P ∗ l'.interp)) :
    (MtEnv.node l r).interp = iprop(P ∗ (MtEnv.node l' r).interp) := by
  simp only [MtEnv.interp, h, mt_sep_assoc_eq]

theorem MtEnv.pull_node_left_empty {l r : MtEnv Extra} {P : MtIPropFor Extra}
    (h : l.interp = iprop(P ∗ (MtEnv.empty (Extra := Extra)).interp)) :
    (MtEnv.node l r).interp = iprop(P ∗ r.interp) := by
  simp only [MtEnv.interp, h, mt_sep_emp_eq]

theorem MtEnv.pull_node_right {l r r' : MtEnv Extra} {P : MtIPropFor Extra}
    (h : r.interp = iprop(P ∗ r'.interp)) :
    (MtEnv.node l r).interp = iprop(P ∗ (MtEnv.node l r').interp) := by
  simp only [MtEnv.interp, h]
  rw [← mt_sep_assoc_eq, mt_sep_comm_eq l.interp P, mt_sep_assoc_eq]

theorem MtEnv.pull_node_right_empty {l r : MtEnv Extra} {P : MtIPropFor Extra}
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

theorem MtEnv.split_leaf_left (name : String) (P : MtIPropFor Extra) :
    (MtEnv.leaf name P).interp =
      iprop((MtEnv.leaf name P).interp ∗ (MtEnv.empty (Extra := Extra)).interp) :=
  (mt_sep_emp_eq P).symm

theorem MtEnv.split_leaf_right (name : String) (P : MtIPropFor Extra) :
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

-- `O(n)` later-stripping on `MtEnv` (for `mt_next`)
theorem MtEnv.stripLater_empty :
    (MtEnv.empty (Extra := Extra)).interp ⊢ iprop(▷ (MtEnv.empty (Extra := Extra)).interp) :=
  later_intro

theorem MtEnv.stripLater_leaf_later (name : String) (P : MtIPropFor Extra) :
    (MtEnv.leaf name iprop(▷ P)).interp ⊢ iprop(▷ (MtEnv.leaf name P).interp) :=
  .rfl

theorem MtEnv.stripLater_leaf_keep (name : String) (P : MtIPropFor Extra) :
    (MtEnv.leaf name P).interp ⊢ iprop(▷ (MtEnv.leaf name P).interp) :=
  later_intro

theorem MtEnv.stripLater_node {l l' r r' : MtEnv Extra}
    (hl : l.interp ⊢ iprop(▷ l'.interp)) (hr : r.interp ⊢ iprop(▷ r'.interp)) :
    (MtEnv.node l r).interp ⊢ iprop(▷ (MtEnv.node l' r').interp) :=
  (sep_mono hl hr).trans later_sep.mpr

-- Entry & Structural `MtEnvsEntails` rules
theorem MtEnvsEntails.start_emp {Q : MtIPropFor Extra}
    (h : MtEnvsEntails .empty .empty Q) : (iprop(emp) : MtIPropFor Extra) ⊢ Q := by
  unfold MtEnvsEntails MtEnv.interp at h
  rw [mt_pers_emp_eq, mt_emp_sep_eq] at h
  exact h

theorem MtEnvsEntails.start_entails {P Q : MtIPropFor Extra} (name : String)
    (h : MtEnvsEntails .empty (.leaf name P) Q) : P ⊢ Q := by
  unfold MtEnvsEntails MtEnv.interp at h
  rw [mt_pers_emp_eq, mt_emp_sep_eq] at h
  exact h

theorem MtEnvsEntails.emp_intro {Δp Δs : MtEnv Extra} :
    MtEnvsEntails Δp Δs iprop(emp) :=
  true_intro.trans true_emp.mp

theorem MtEnvsEntails.pure_intro {Δp Δs : MtEnv Extra} {φ : Prop} (hφ : φ) :
    MtEnvsEntails Δp Δs iprop(⌜φ⌝) :=
  Iris.BI.pure_intro hφ

theorem MtEnvsEntails.intro_wand {Δp Δs Δs' : MtEnv Extra} {P Q : MtIPropFor Extra}
    (hjoin : Δs'.interp = iprop(P ∗ Δs.interp))
    (h : MtEnvsEntails Δp Δs' Q) :
    MtEnvsEntails Δp Δs iprop(P -∗ Q) := by
  unfold MtEnvsEntails at h ⊢
  apply wand_intro
  rw [mt_sep_assoc_eq, mt_sep_comm_eq Δs.interp P, ← hjoin]
  exact h

theorem MtEnvsEntails.intro_wand_pers {Δp Δp' Δs : MtEnv Extra} {P Q : MtIPropFor Extra}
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

theorem MtEnvsEntails.intro_wand_box {Δp Δp' Δs : MtEnv Extra} {P Q : MtIPropFor Extra}
    (hjoin : Δp'.interp = iprop(P ∗ Δp.interp))
    (h : MtEnvsEntails Δp' Δs Q) :
    MtEnvsEntails Δp Δs iprop(□ P -∗ Q) := by
  unfold MtEnvsEntails at h ⊢
  apply wand_intro
  rw [mt_sep_assoc_eq, mt_sep_comm_eq Δs.interp iprop(□ P), ← mt_sep_assoc_eq,
    mt_sep_comm_eq iprop(□ Δp.interp) iprop(□ P), ← mt_pers_sep_eq, ← hjoin]
  exact h

theorem MtEnvsEntails.intro_wand_discard {Δp Δs : MtEnv Extra} {P Q : MtIPropFor Extra}
    (h : MtEnvsEntails Δp Δs Q) :
    MtEnvsEntails Δp Δs iprop(P -∗ Q) :=
  wand_intro (sep_elim_left.trans h)

theorem MtEnvsEntails.intro_wand_pure {Δp Δs : MtEnv Extra} {φ : Prop} {Q : MtIPropFor Extra}
    (h : φ → MtEnvsEntails Δp Δs Q) :
    MtEnvsEntails Δp Δs iprop(⌜φ⌝ -∗ Q) :=
  wand_intro (sep_comm.mp.trans (mtU_sep_pure_elim_l h))

theorem MtEnvsEntails.intro_imp_pure {Δp Δs : MtEnv Extra} {φ : Prop} {Q : MtIPropFor Extra}
    (h : φ → MtEnvsEntails Δp Δs Q) :
    MtEnvsEntails Δp Δs iprop(⌜φ⌝ → Q) :=
  imp_intro (and_comm.mp.trans (pure_elim_left h))

theorem MtEnvsEntails.intro_forall {Δp Δs : MtEnv Extra} {α : Sort _} {Φ : α → MtIPropFor Extra}
    (h : ∀ x, MtEnvsEntails Δp Δs (Φ x)) :
    MtEnvsEntails Δp Δs iprop(∀ x, Φ x) :=
  forall_intro h

theorem MtEnvsEntails.exists_intro {Δp Δs : MtEnv Extra} {α : Sort _}
    {Φ : α → MtIPropFor Extra} (x : α) (h : MtEnvsEntails Δp Δs (Φ x)) :
    MtEnvsEntails Δp Δs iprop(∃ y, Φ y) :=
  h.trans (Iris.BI.exists_intro x)

theorem MtEnvsEntails.exact_spatial {Δp Δs Δs' : MtEnv Extra} {P Q : MtIPropFor Extra}
    (hpull : Δs.interp = iprop(P ∗ Δs'.interp)) (h : P ⊢ Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails
  rw [hpull]
  exact sep_elim_right.trans (sep_elim_left.trans h)

theorem MtEnvsEntails.exact_pers {Δp Δp' Δs : MtEnv Extra} {P Q : MtIPropFor Extra}
    (hpull : Δp.interp = iprop(P ∗ Δp'.interp)) (h : P ⊢ Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails
  rw [hpull, mt_pers_sep_eq]
  exact sep_elim_left.trans (sep_elim_left.trans (intuitionistically_elim.trans h))

theorem MtEnvsEntails.split_sep {Δp Δs Δs1 Δs2 : MtEnv Extra} {Q1 Q2 : MtIPropFor Extra}
    (hsplit : Δs.interp = iprop(Δs1.interp ∗ Δs2.interp))
    (h1 : MtEnvsEntails Δp Δs1 Q1) (h2 : MtEnvsEntails Δp Δs2 Q2) :
    MtEnvsEntails Δp Δs iprop(Q1 ∗ Q2) := by
  unfold MtEnvsEntails at h1 h2 ⊢
  rw [hsplit, mt_pers_dup_eq Δp.interp]
  rw [mt_sep_assoc_eq, ← mt_sep_assoc_eq iprop(□ Δp.interp) Δs1.interp Δs2.interp,
    mt_sep_comm_eq iprop(□ Δp.interp) Δs1.interp, mt_sep_assoc_eq, ← mt_sep_assoc_eq]
  exact sep_mono h1 h2

theorem MtEnvsEntails.split_and {Δp Δs : MtEnv Extra} {Q1 Q2 : MtIPropFor Extra}
    (h1 : MtEnvsEntails Δp Δs Q1) (h2 : MtEnvsEntails Δp Δs Q2) :
    MtEnvsEntails Δp Δs iprop(Q1 ∧ Q2) :=
  and_intro h1 h2

theorem MtEnvsEntails.frame_spatial {Δp Δs Δs' : MtEnv Extra} {P Q : MtIPropFor Extra}
    (hpull : Δs.interp = iprop(P ∗ Δs'.interp))
    (h : MtEnvsEntails Δp Δs' Q) :
    MtEnvsEntails Δp Δs iprop(P ∗ Q) := by
  unfold MtEnvsEntails at h ⊢
  rw [hpull, ← mt_sep_assoc_eq, mt_sep_comm_eq iprop(□ Δp.interp) P, mt_sep_assoc_eq]
  exact sep_mono .rfl h

theorem MtEnvsEntails.frame_pers {Δp Δp' Δs : MtEnv Extra} {P Q : MtIPropFor Extra}
    (hpull : Δp.interp = iprop(P ∗ Δp'.interp))
    (h : MtEnvsEntails Δp Δs Q) :
    MtEnvsEntails Δp Δs iprop(P ∗ Q) := by
  unfold MtEnvsEntails at h ⊢
  rw [mt_pers_dup_eq Δp.interp, mt_sep_assoc_eq]
  have hp : iprop(□ Δp.interp) ⊢ P := by
    rw [hpull, mt_pers_sep_eq]
    exact sep_elim_left.trans intuitionistically_elim
  exact sep_mono hp h

theorem MtEnvsEntails.goal_pull_here_l (A B : MtIPropFor Extra) :
    iprop(A ∗ B) = iprop(A ∗ B) := rfl

theorem MtEnvsEntails.goal_pull_here_r (A B : MtIPropFor Extra) :
    iprop(A ∗ B) = iprop(B ∗ A) := mt_sep_comm_eq A B

theorem MtEnvsEntails.goal_pull_in_l {A B T R : MtIPropFor Extra} (h : A = iprop(T ∗ R)) :
    iprop(A ∗ B) = iprop(T ∗ (R ∗ B)) := by rw [h, mt_sep_assoc_eq]

theorem MtEnvsEntails.goal_pull_in_r {A B T R : MtIPropFor Extra} (h : B = iprop(T ∗ R)) :
    iprop(A ∗ B) = iprop(T ∗ (A ∗ R)) := by
  rw [h, ← mt_sep_assoc_eq, mt_sep_comm_eq A T, mt_sep_assoc_eq]

theorem MtEnvsEntails.rewrite_goal {Δp Δs : MtEnv Extra} {Q1 Q2 : MtIPropFor Extra}
    (heq : Q1 = Q2) (h : MtEnvsEntails Δp Δs Q2) :
    MtEnvsEntails Δp Δs Q1 := heq ▸ h

theorem MtEnvsEntails.elim_modal_spatial {Δp Δs Δs' Δs'' : MtEnv Extra}
    {P P' Q Q' : MtIPropFor Extra} [hm : MtElimModal P P' Q Q']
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
    {P P' Q Q' : MtIPropFor Extra} [hm : MtElimModal P P' Q Q']
    (hpull : Δp.interp = iprop(P ∗ Δp'.interp))
    (hjoin : Δs''.interp = iprop(P' ∗ Δs.interp))
    (h : MtEnvsEntails Δp Δs'' Q') :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  have hp : iprop(□ Δp.interp) ⊢ P := by
    rw [hpull, mt_pers_sep_eq]
    exact sep_elim_left.trans intuitionistically_elim
  rw [mt_pers_dup_eq Δp.interp, mt_sep_assoc_eq]
  refine (sep_mono hp .rfl).trans (hm.elim_modal ?_)
  rw [← mt_sep_assoc_eq, mt_sep_comm_eq P' iprop(□ Δp.interp), mt_sep_assoc_eq, ← hjoin]
  exact h

theorem MtEnvsEntails.elim_lc_later_spatial {Δp Δs Δs1 Δs2 Δs'' : MtEnv Extra}
    {P Q Q' : MtIPropFor Extra}
    [hm : MtElimModal iprop((£ 1 : MtIPropFor Extra) ∗ ▷ P) P Q Q']
    (hpullLc : Δs.interp = iprop((£ 1 : MtIPropFor Extra) ∗ Δs1.interp))
    (hpullP : Δs1.interp = iprop(▷ P ∗ Δs2.interp))
    (hjoin : Δs''.interp = iprop(P ∗ Δs2.interp))
    (h : MtEnvsEntails Δp Δs'' Q') :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  rw [hpullLc, hpullP, ← mt_sep_assoc_eq iprop((£ 1 : MtIPropFor Extra)) iprop(▷ P) Δs2.interp,
    ← mt_sep_assoc_eq, mt_sep_comm_eq iprop(□ Δp.interp), mt_sep_assoc_eq]
  refine hm.elim_modal ?_
  rw [← mt_sep_assoc_eq, mt_sep_comm_eq P iprop(□ Δp.interp), mt_sep_assoc_eq, ← hjoin]
  exact h

theorem MtEnvsEntails.elim_lc_later_pers {Δp Δp' Δs Δs1 Δs'' : MtEnv Extra}
    {P Q Q' : MtIPropFor Extra}
    [hm : MtElimModal iprop((£ 1 : MtIPropFor Extra) ∗ ▷ P) P Q Q']
    (hpullLc : Δs.interp = iprop((£ 1 : MtIPropFor Extra) ∗ Δs1.interp))
    (hpullP : Δp.interp = iprop(▷ P ∗ Δp'.interp))
    (hjoin : Δs''.interp = iprop(P ∗ Δs1.interp))
    (h : MtEnvsEntails Δp Δs'' Q') :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  have hp : iprop(□ Δp.interp) ⊢ iprop(▷ P) := by
    rw [hpullP, mt_pers_sep_eq]
    exact sep_elim_left.trans intuitionistically_elim
  rw [hpullLc, mt_pers_dup_eq Δp.interp]
  have hre : iprop((□ Δp.interp ∗ □ Δp.interp) ∗ ((£ 1 : MtIPropFor Extra) ∗ Δs1.interp)) ⊢
      iprop(((£ 1 : MtIPropFor Extra) ∗ ▷ P) ∗ (□ Δp.interp ∗ Δs1.interp)) := by
    refine (sep_mono (sep_mono hp .rfl) .rfl).trans ?_
    rw [mt_sep_assoc_eq iprop(▷ P), ← mt_sep_assoc_eq iprop(□ Δp.interp),
      mt_sep_comm_eq iprop(□ Δp.interp) iprop((£ 1 : MtIPropFor Extra)),
      mt_sep_assoc_eq iprop((£ 1 : MtIPropFor Extra)),
      ← mt_sep_assoc_eq iprop(▷ P) iprop((£ 1 : MtIPropFor Extra)),
      mt_sep_comm_eq iprop(▷ P) iprop((£ 1 : MtIPropFor Extra))]
  refine hre.trans (hm.elim_modal ?_)
  rw [← mt_sep_assoc_eq, mt_sep_comm_eq P iprop(□ Δp.interp), mt_sep_assoc_eq, ← hjoin]
  exact h

theorem MtEnvsEntails.modintro_bupd {Δp Δs : MtEnv Extra} {Q : MtIPropFor Extra}
    (h : MtEnvsEntails Δp Δs Q) :
    MtEnvsEntails Δp Δs iprop(|==> Q) :=
  h.trans BIUpdate.intro

theorem MtEnvsEntails.modintro_fupd {Δp Δs : MtEnv Extra} {E : CoPset} {Q : MtIPropFor Extra}
    (h : MtEnvsEntails Δp Δs Q) :
    MtEnvsEntails Δp Δs iprop(|={E, E}=> Q) :=
  h.trans AtomSep.MtIris.fupd_intro

theorem MtEnvsEntails.modintro_pers {Δp Δs : MtEnv Extra} {Q : MtIPropFor Extra}
    (h : MtEnvsEntails Δp .empty Q) :
    MtEnvsEntails Δp Δs iprop(□ Q) := by
  unfold MtEnvsEntails at h ⊢
  rw [MtEnv.interp, mt_sep_emp_eq] at h
  exact sep_elim_left.trans (intuitionistically_intro h)

theorem MtEnvsEntails.modintro_except0 {Δp Δs : MtEnv Extra} {Q : MtIPropFor Extra}
    (h : MtEnvsEntails Δp Δs Q) :
    MtEnvsEntails Δp Δs iprop(◇ Q) :=
  h.trans except0_intro

theorem MtEnvsEntails.next_later {Δp Δp' Δs Δs' : MtEnv Extra} {Q : MtIPropFor Extra}
    (hp : Δp.interp ⊢ iprop(▷ Δp'.interp))
    (hs : Δs.interp ⊢ iprop(▷ Δs'.interp))
    (h : MtEnvsEntails Δp' Δs' Q) :
    MtEnvsEntails Δp Δs iprop(▷ Q) := by
  unfold MtEnvsEntails at h ⊢
  have hp' : iprop(□ Δp.interp) ⊢ iprop(▷ □ Δp'.interp) :=
    (intuitionistically_mono hp).trans later_intuitionistically_2
  exact ((sep_mono hp' hs).trans later_sep.mpr).trans (later_mono h)

theorem MtEnvsEntails.loeb {Δp Δp' Δs : MtEnv Extra} {Q : MtIPropFor Extra}
    (hjoin : Δp'.interp = iprop(▷ (Δs.interp -∗ Q) ∗ Δp.interp))
    (h : MtEnvsEntails Δp' Δs Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  have hmain : (iprop(emp) : MtIPropFor Extra) ⊢ iprop(□ (□ Δp.interp -∗ Δs.interp -∗ Q)) := by
    refine mtU_loeb_pers (P := iprop(□ Δp.interp -∗ Δs.interp -∗ Q)) ?_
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

theorem MtEnvsEntails.loeb_emp {Δp Δp' : MtEnv Extra} {Q : MtIPropFor Extra}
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

theorem MtEnvsEntails.cases_sep_spatial {Δp Δs Δs' Δs'' : MtEnv Extra}
    {A B Q : MtIPropFor Extra}
    (hpull : Δs.interp = iprop((A ∗ B) ∗ Δs'.interp))
    (hjoin : Δs''.interp = iprop((A ∗ B) ∗ Δs'.interp))
    (h : MtEnvsEntails Δp Δs'' Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢; rw [hpull, ← hjoin]; exact h

theorem MtEnvsEntails.cases_sep_pers {Δp Δp' Δp'' Δs : MtEnv Extra}
    {A B Q : MtIPropFor Extra}
    (hpull : Δp.interp = iprop((A ∗ B) ∗ Δp'.interp))
    (hjoin : Δp''.interp = iprop((A ∗ B) ∗ Δp'.interp))
    (h : MtEnvsEntails Δp'' Δs Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢; rw [hpull, ← hjoin]; exact h

theorem MtEnvsEntails.cases_and_spatial {Δp Δs Δs' Δs'' : MtEnv Extra}
    {A B Q : MtIPropFor Extra}
    (hpull : Δs.interp = iprop((A ∧ B) ∗ Δs'.interp))
    (hjoinL : Δs''.interp = iprop(A ∗ Δs'.interp))
    (h : MtEnvsEntails Δp Δs'' Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  rw [hpull]
  exact (sep_mono .rfl (sep_mono and_elim_l .rfl)).trans (by rw [← hjoinL]; exact h)

theorem MtEnvsEntails.cases_and_spatial_r {Δp Δs Δs' Δs'' : MtEnv Extra}
    {A B Q : MtIPropFor Extra}
    (hpull : Δs.interp = iprop((A ∧ B) ∗ Δs'.interp))
    (hjoinR : Δs''.interp = iprop(B ∗ Δs'.interp))
    (h : MtEnvsEntails Δp Δs'' Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  rw [hpull]
  exact (sep_mono .rfl (sep_mono and_elim_r .rfl)).trans (by rw [← hjoinR]; exact h)

theorem MtEnvsEntails.cases_and_pers {Δp Δp' Δp'' Δs : MtEnv Extra}
    {A B Q : MtIPropFor Extra}
    (hpull : Δp.interp = iprop((A ∧ B) ∗ Δp'.interp))
    (hjoin : Δp''.interp = iprop((A ∗ B) ∗ Δp'.interp))
    (h : MtEnvsEntails Δp'' Δs Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  have hconv : iprop(□ (A ∧ B)) ⊢ iprop(□ (A ∗ B)) := by
    rw [mt_pers_sep_eq]
    exact (and_intro (intuitionistically_mono and_elim_l) (intuitionistically_mono and_elim_r)).trans
      persistent_and_sep_mp
  rw [hpull, mt_pers_sep_eq]
  refine (sep_mono (sep_mono hconv .rfl) .rfl).trans ?_
  rw [← mt_pers_sep_eq, ← hjoin]
  exact h

theorem MtEnvsEntails.drop_spatial {Δp Δs Δs' : MtEnv Extra} {P Q : MtIPropFor Extra}
    (hpull : Δs.interp = iprop(P ∗ Δs'.interp))
    (h : MtEnvsEntails Δp Δs' Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  rw [hpull]
  exact (sep_mono .rfl sep_elim_right).trans h

theorem MtEnvsEntails.rename_spatial {Δp Δs Δs' Δs'' : MtEnv Extra} {P Q : MtIPropFor Extra}
    (hpull : Δs.interp = iprop(P ∗ Δs'.interp))
    (hjoin : Δs''.interp = iprop(P ∗ Δs'.interp))
    (h : MtEnvsEntails Δp Δs'' Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢; rw [hpull, ← hjoin]; exact h

theorem MtEnvsEntails.drop_pers {Δp Δp' Δs : MtEnv Extra} {P Q : MtIPropFor Extra}
    (hpull : Δp.interp = iprop(P ∗ Δp'.interp))
    (h : MtEnvsEntails Δp' Δs Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  rw [hpull, mt_pers_sep_eq]
  exact (sep_mono sep_elim_right .rfl).trans h

theorem MtEnvsEntails.rename_pers {Δp Δp' Δp'' Δs : MtEnv Extra} {P Q : MtIPropFor Extra}
    (hpull : Δp.interp = iprop(P ∗ Δp'.interp))
    (hjoin : Δp''.interp = iprop(P ∗ Δp'.interp))
    (h : MtEnvsEntails Δp'' Δs Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢; rw [hpull, ← hjoin]; exact h

theorem MtEnvsEntails.cases_box_pers {Δp Δp' Δp'' Δs : MtEnv Extra} {P Q : MtIPropFor Extra}
    (hpull : Δp.interp = iprop((□ P) ∗ Δp'.interp))
    (hjoin : Δp''.interp = iprop(P ∗ Δp'.interp))
    (h : MtEnvsEntails Δp'' Δs Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  rw [hpull, mt_pers_sep_eq, mt_pers_idem_eq, ← mt_pers_sep_eq, ← hjoin]
  exact h

theorem MtEnvsEntails.cases_exists_spatial {Δp Δs Δs' : MtEnv Extra} {α : Sort _}
    {Φ : α → MtIPropFor Extra} {Q : MtIPropFor Extra} (name : String)
    (hpull : Δs.interp = iprop((∃ x, Φ x) ∗ Δs'.interp))
    (h : ∀ x, MtEnvsEntails Δp (.node (.leaf name (Φ x)) Δs') Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  rw [hpull, ← mt_sep_assoc_eq, mt_sep_comm_eq iprop(□ Δp.interp) iprop(∃ x, Φ x), mt_sep_assoc_eq]
  refine (sep_mono (Iris.BI.exists_elim fun x => wand_intro ?_) .rfl).trans wand_elim_left
  rw [← mt_sep_assoc_eq, mt_sep_comm_eq (Φ x) iprop(□ Δp.interp), mt_sep_assoc_eq]
  exact h x

theorem MtEnvsEntails.cases_exists_pers {Δp Δp' Δs : MtEnv Extra} {α : Sort _}
    {Φ : α → MtIPropFor Extra} {Q : MtIPropFor Extra} (name : String)
    (hpull : Δp.interp = iprop((∃ x, Φ x) ∗ Δp'.interp))
    (h : ∀ x, MtEnvsEntails (.node (.leaf name (Φ x)) Δp') Δs Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  rw [hpull, mt_pers_sep_eq, mt_sep_assoc_eq]
  refine (sep_mono (intuitionistically_exists.mp.trans (Iris.BI.exists_elim fun x => wand_intro ?_)) .rfl).trans
    wand_elim_left
  rw [← mt_sep_assoc_eq, ← mt_pers_sep_eq]
  exact h x

theorem MtEnvsEntails.cases_pure_spatial {Δp Δs Δs' : MtEnv Extra} {φ : Prop} {Q : MtIPropFor Extra}
    (hpull : Δs.interp = iprop(⌜φ⌝ ∗ Δs'.interp))
    (h : φ → MtEnvsEntails Δp Δs' Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  rw [hpull, ← mt_sep_assoc_eq, mt_sep_comm_eq iprop(□ Δp.interp) iprop(⌜φ⌝), mt_sep_assoc_eq]
  exact mtU_sep_pure_elim_l h

theorem MtEnvsEntails.cases_pure_pers {Δp Δp' Δs : MtEnv Extra} {φ : Prop} {Q : MtIPropFor Extra}
    (hpull : Δp.interp = iprop(⌜φ⌝ ∗ Δp'.interp))
    (h : φ → MtEnvsEntails Δp' Δs Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  rw [hpull, mt_pers_sep_eq, mt_sep_assoc_eq]
  exact (sep_mono intuitionistically_elim .rfl).trans (mtU_sep_pure_elim_l h)

theorem MtEnvsEntails.cases_or_spatial {Δp Δs Δs' Δs1 Δs2 : MtEnv Extra}
    {A B Q : MtIPropFor Extra}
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

theorem MtEnvsEntails.cases_pers_of_spatial {Δp Δp' Δs Δs' : MtEnv Extra}
    {P Q : MtIPropFor Extra} [hp : Persistent P]
    (hpull : Δs.interp = iprop(P ∗ Δs'.interp))
    (hjoin : Δp'.interp = iprop(P ∗ Δp.interp))
    (h : MtEnvsEntails Δp' Δs' Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  rw [hpull]
  have hpBox : P ⊢ iprop(□ P) := and_intro (true_intro.trans true_emp.mp) hp.persistent
  refine (sep_mono .rfl (sep_mono hpBox .rfl)).trans ?_
  rw [← mt_sep_assoc_eq, mt_sep_comm_eq iprop(□ Δp.interp) iprop(□ P), ← mt_pers_sep_eq, ← hjoin]
  exact h

theorem MtEnvsEntails.cases_box_of_spatial {Δp Δp' Δs Δs' : MtEnv Extra}
    {P Q : MtIPropFor Extra}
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
    {A B Q : MtIPropFor Extra}
    (hpullW : Δs.interp = iprop((A -∗ B) ∗ Δs1.interp))
    (hpullA : Δs1.interp = iprop(A ∗ Δs2.interp))
    (hjoin : Δs'.interp = iprop(B ∗ Δs2.interp))
    (h : MtEnvsEntails Δp Δs' Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  rw [hpullW, hpullA, ← mt_sep_assoc_eq iprop(A -∗ B) A Δs2.interp]
  exact (sep_mono .rfl (sep_mono wand_elim_left .rfl)).trans (by rw [← hjoin]; exact h)

theorem MtEnvsEntails.spec_wand_spatial_pers {Δp Δp' Δs Δs1 Δs' : MtEnv Extra}
    {A B Q : MtIPropFor Extra}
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
    {A B Q : MtIPropFor Extra}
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
    {A B Q : MtIPropFor Extra}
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
    {α : Sort _} {Φ : α → MtIPropFor Extra} {Q : MtIPropFor Extra}
    (x : α)
    (hpull : Δs.interp = iprop((∀ y, Φ y) ∗ Δs1.interp))
    (hjoin : Δs'.interp = iprop(Φ x ∗ Δs1.interp))
    (h : MtEnvsEntails Δp Δs' Q) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  rw [hpull]
  exact (sep_mono .rfl (sep_mono (forall_elim x) .rfl)).trans (by rw [← hjoin]; exact h)

theorem MtEnvsEntails.spec_forall_pers {Δp Δp1 Δs Δs' : MtEnv Extra}
    {α : Sort _} {Φ : α → MtIPropFor Extra} {Q : MtIPropFor Extra}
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

theorem MtEnvsEntails.apply_entails {Δp Δs : MtEnv Extra} {P Q : MtIPropFor Extra}
    (hle : P ⊢ Q) (h : MtEnvsEntails Δp Δs P) :
    MtEnvsEntails Δp Δs Q :=
  h.trans hle

theorem MtEnvsEntails.apply_wand_spatial {Δp Δs Δs' : MtEnv Extra} {A Q : MtIPropFor Extra}
    (hpull : Δs.interp = iprop((A -∗ Q) ∗ Δs'.interp))
    (h : MtEnvsEntails Δp Δs' A) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  rw [hpull, ← mt_sep_assoc_eq, mt_sep_comm_eq iprop(□ Δp.interp) iprop(A -∗ Q), mt_sep_assoc_eq]
  exact (sep_mono .rfl h).trans wand_elim_left

theorem MtEnvsEntails.apply_wand_pers {Δp Δp' Δs : MtEnv Extra} {A Q : MtIPropFor Extra}
    (hpull : Δp.interp = iprop((A -∗ Q) ∗ Δp'.interp))
    (h : MtEnvsEntails Δp Δs A) :
    MtEnvsEntails Δp Δs Q := by
  unfold MtEnvsEntails at h ⊢
  have hW : iprop(□ Δp.interp) ⊢ iprop(A -∗ Q) := by
    rw [hpull, mt_pers_sep_eq]; exact sep_elim_left.trans intuitionistically_elim
  rw [mt_pers_dup_eq Δp.interp, mt_sep_assoc_eq]
  exact (sep_mono hW h).trans wand_elim_left

-- Invariant opening rules for `mt_inv`
theorem MtEnvsEntails.inv_fupd_open {Δp Δs Δs' : MtEnv Extra} {N E1 E2 : CoPset}
    {I Q : MtIPropFor Extra}
    (hinv : iprop(□ Δp.interp ∗ Δs.interp) ⊢ iprop(inv N I ∗ (□ Δp.interp ∗ Δs.interp)))
    (hsub : N ⊆ E1)
    (hjoin : Δs'.interp = iprop((▷ I ∗ (▷ I -∗ |={E1 \ N, E1}=> emp)) ∗ Δs.interp))
    (h : MtEnvsEntails Δp Δs' iprop(|={E1 \ N, E2}=> Q)) :
    MtEnvsEntails Δp Δs iprop(|={E1, E2}=> Q) := by
  unfold MtEnvsEntails at h ⊢
  refine hinv.trans ((sep_mono (inv_acc N E1 hsub I) .rfl).trans AtomSep.MtIris.fupd_frame_r |>.trans ?_)
  refine (AtomSep.MtIris.fupd_mono ?_).trans AtomSep.MtIris.fupd_trans
  rw [← mt_sep_assoc_eq, mt_sep_comm_eq _ iprop(□ Δp.interp), mt_sep_assoc_eq]
  change iprop(□ Δp.interp ∗ ((▷ I ∗ (▷ I -∗ |={E1 \ N, E1}=> emp)) ∗ Δs.interp)) ⊢
    iprop(|={E1 \ N, E2}=> Q)
  rw [← hjoin]
  exact h

theorem MtEnvsEntails.inv_fupd_open_timeless {Δp Δs Δs' : MtEnv Extra} {N E1 E2 : CoPset}
    {I Q : MtIPropFor Extra} [Timeless I]
    (hinv : iprop(□ Δp.interp ∗ Δs.interp) ⊢ iprop(inv N I ∗ (□ Δp.interp ∗ Δs.interp)))
    (hsub : N ⊆ E1)
    (hjoin : Δs'.interp = iprop((I ∗ (I -∗ |={E1 \ N, E1}=> emp)) ∗ Δs.interp))
    (h : MtEnvsEntails Δp Δs' iprop(|={E1 \ N, E2}=> Q)) :
    MtEnvsEntails Δp Δs iprop(|={E1, E2}=> Q) := by
  unfold MtEnvsEntails at h ⊢
  refine hinv.trans ((sep_mono (inv_acc_timeless N E1 hsub I) .rfl).trans
    AtomSep.MtIris.fupd_frame_r |>.trans ?_)
  refine (AtomSep.MtIris.fupd_mono ?_).trans AtomSep.MtIris.fupd_trans
  rw [← mt_sep_assoc_eq, mt_sep_comm_eq _ iprop(□ Δp.interp), mt_sep_assoc_eq]
  change iprop(□ Δp.interp ∗ ((I ∗ (I -∗ |={E1 \ N, E1}=> emp)) ∗ Δs.interp)) ⊢
    iprop(|={E1 \ N, E2}=> Q)
  rw [← hjoin]
  exact h

theorem MtEnvsEntails.inv_fupd_open_lc {Δp Δs Δs1 Δs' : MtEnv Extra} {N E1 E2 : CoPset}
    {I Q : MtIPropFor Extra}
    (hinv : iprop(□ Δp.interp ∗ Δs1.interp) ⊢ iprop(inv N I ∗ (□ Δp.interp ∗ Δs1.interp)))
    (hpullLc : Δs.interp = iprop((£ 1 : MtIPropFor Extra) ∗ Δs1.interp))
    (hsub : N ⊆ E1)
    (hjoin : Δs'.interp = iprop((I ∗ (I -∗ |={E1 \ N, E1}=> emp)) ∗ Δs1.interp))
    (h : MtEnvsEntails Δp Δs' iprop(|={E1 \ N, E2}=> Q)) :
    MtEnvsEntails Δp Δs iprop(|={E1, E2}=> Q) := by
  unfold MtEnvsEntails at h ⊢
  rw [hpullLc, ← mt_sep_assoc_eq, mt_sep_comm_eq iprop(□ Δp.interp) iprop((£ 1 : MtIPropFor Extra)),
    mt_sep_assoc_eq]
  refine (sep_mono .rfl hinv).trans ?_
  rw [← mt_sep_assoc_eq, mt_sep_comm_eq iprop((£ 1 : MtIPropFor Extra)) iprop(inv N I)]
  refine ((sep_mono (inv_acc_lc N E1 hsub I) .rfl).trans AtomSep.MtIris.fupd_frame_r).trans ?_
  refine (AtomSep.MtIris.fupd_mono ?_).trans AtomSep.MtIris.fupd_trans
  rw [← mt_sep_assoc_eq, mt_sep_comm_eq _ iprop(□ Δp.interp), mt_sep_assoc_eq]
  change iprop(□ Δp.interp ∗ ((I ∗ (I -∗ |={E1 \ N, E1}=> emp)) ∗ Δs1.interp)) ⊢
    iprop(|={E1 \ N, E2}=> Q)
  rw [← hjoin]
  exact h

theorem MtEnvsEntails.inv_wpOneStep_open {Δp Δs Δs' : MtEnv Extra}
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {N E : CoPset} {pc : BitVec 64}
    {I : MtIPropFor Extra} {Post : ThreadNextU → MtIPropFor Extra}
    (hinv : iprop(□ Δp.interp ∗ Δs.interp) ⊢ iprop(inv N I ∗ (□ Δp.interp ∗ Δs.interp)))
    (hsub : N ⊆ E)
    (hjoin : Δs'.interp = iprop(▷ I ∗ Δs.interp))
    (h : MtEnvsEntails Δp Δs'
      (wpOneStepModeStop m prog stop W tid (E \ N) pc
        (fun tn => iprop(|={E \ N, E \ N}=> (▷ I ∗ Post tn))))) :
    MtEnvsEntails Δp Δs (wpOneStepModeStop m prog stop W tid E pc Post) := by
  unfold MtEnvsEntails at h ⊢
  refine hinv.trans ((sep_mono .rfl (wand_intro ?_)).trans (wpOneStepModeStop_inv_fupd hsub))
  rw [mt_sep_assoc_eq, mt_sep_comm_eq Δs.interp iprop(▷ I), ← hjoin]
  exact h

theorem MtEnvsEntails.inv_wpOneStep_open_timeless {Δp Δs Δs' : MtEnv Extra}
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {N E : CoPset} {pc : BitVec 64}
    {I : MtIPropFor Extra} [Timeless I] {Post : ThreadNextU → MtIPropFor Extra}
    (hinv : iprop(□ Δp.interp ∗ Δs.interp) ⊢ iprop(inv N I ∗ (□ Δp.interp ∗ Δs.interp)))
    (hsub : N ⊆ E)
    (hjoin : Δs'.interp = iprop(I ∗ Δs.interp))
    (h : MtEnvsEntails Δp Δs'
      (wpOneStepModeStop m prog stop W tid (E \ N) pc
        (fun tn => iprop(|={E \ N, E \ N}=> (I ∗ Post tn))))) :
    MtEnvsEntails Δp Δs (wpOneStepModeStop m prog stop W tid E pc Post) := by
  unfold MtEnvsEntails at h ⊢
  refine hinv.trans ((sep_mono .rfl (wand_intro ?_)).trans (wpOneStepModeStop_inv_timeless_fupd hsub))
  rw [mt_sep_assoc_eq, mt_sep_comm_eq Δs.interp I, ← hjoin]
  exact h

theorem MtEnvsEntails.inv_wpOneStep_open_lc {Δp Δs Δs1 Δs' : MtEnv Extra}
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {W : WpCarrier Extra} {tid : Tid} {N E : CoPset} {pc : BitVec 64}
    {I : MtIPropFor Extra} {Post : ThreadNextU → MtIPropFor Extra}
    (hinv : iprop(□ Δp.interp ∗ Δs1.interp) ⊢ iprop(inv N I ∗ (□ Δp.interp ∗ Δs1.interp)))
    (hpullLc : Δs.interp = iprop((£ 1 : MtIPropFor Extra) ∗ Δs1.interp))
    (hsub : N ⊆ E)
    (hjoin : Δs'.interp = iprop(I ∗ Δs1.interp))
    (h : MtEnvsEntails Δp Δs'
      (wpOneStepModeStop m prog stop W tid (E \ N) pc
        (fun tn => iprop(|={E \ N, E \ N}=> (I ∗ Post tn))))) :
    MtEnvsEntails Δp Δs (wpOneStepModeStop m prog stop W tid E pc Post) := by
  unfold MtEnvsEntails at h ⊢
  rw [hpullLc, ← mt_sep_assoc_eq, mt_sep_comm_eq iprop(□ Δp.interp) iprop((£ 1 : MtIPropFor Extra)),
    mt_sep_assoc_eq]
  refine (sep_mono .rfl hinv).trans ?_
  rw [← mt_sep_assoc_eq, mt_sep_comm_eq iprop((£ 1 : MtIPropFor Extra)) iprop(inv N I),
    mt_sep_assoc_eq]
  refine (sep_mono .rfl (sep_mono .rfl (wand_intro ?_))).trans (wpOneStepModeStop_inv_lc_fupd hsub)
  rw [mt_sep_assoc_eq, mt_sep_comm_eq Δs1.interp I, ← hjoin]
  exact h

theorem MtEnvsEntails.borrow_pers {Δp Δp' Δs : MtEnv Extra} {P : MtIPropFor Extra}
    (hpull : Δp.interp = iprop(P ∗ Δp'.interp)) :
    iprop(□ Δp.interp ∗ Δs.interp) ⊢ iprop(P ∗ (□ Δp.interp ∗ Δs.interp)) := by
  have hp : iprop(□ Δp.interp) ⊢ P := by
    rw [hpull, mt_pers_sep_eq]; exact sep_elim_left.trans intuitionistically_elim
  conv => lhs; rw [mt_pers_dup_eq Δp.interp, mt_sep_assoc_eq]
  exact sep_mono hp .rfl

theorem MtEnvsEntails.borrow_spatial_pers {Δp Δs Δs' : MtEnv Extra} {P : MtIPropFor Extra}
    [hp : Persistent P] (hpull : Δs.interp = iprop(P ∗ Δs'.interp)) :
    iprop(□ Δp.interp ∗ Δs.interp) ⊢ iprop(P ∗ (□ Δp.interp ∗ Δs.interp)) := by
  rw [hpull]
  have hdup : P ⊢ iprop(P ∗ P) :=
    (and_intro .rfl .rfl).trans (persistent_and_sep_mp (P := P))
  refine (sep_mono .rfl (sep_mono hdup .rfl)).trans ?_
  rw [mt_sep_assoc_eq P P Δs'.interp, ← mt_sep_assoc_eq iprop(□ Δp.interp) P,
    mt_sep_comm_eq iprop(□ Δp.interp) P, mt_sep_assoc_eq]

-- Pure instruction stepping rules directly on `MtEnvsEntails` (for `mt_step` / `mt_step_later`)
theorem MtEnvsEntails.step_pure_wpModeStop {Δp Δs ΔsRest Δs' : MtEnv Extra}
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc pc' : BitVec 64} {word : BitVec 32} {rb rb' : MachineRegs}
    (hcode : iprop(□ Δp.interp ∗ Δs.interp) ⊢ iprop(codeWord pc word ∗ (□ Δp.interp ∗ Δs.interp)))
    (herased : iprop(□ Δp.interp ∗ Δs.interp) ⊢ iprop(erasedTrace ∗ (□ Δp.interp ∗ Δs.interp)))
    (hpullR : Δs.interp = iprop(regsOwnAt tid rb ∗ ΔsRest.interp))
    (hjoinR : Δs'.interp = iprop(regsOwnAt tid rb' ∗ ΔsRest.interp))
    (halign : pc.toNat % 4 = 0)
    (heval : evalPureWord? pc word rb = some (pc', rb'))
    (hcont : MtEnvsEntails Δp Δs' (wpModeStop m prog stop tid E pc')) :
    MtEnvsEntails Δp Δs (wpModeStop m prog stop tid E pc) := by
  unfold MtEnvsEntails at hcont ⊢
  refine wpModeStop_step_run (wpOneStep_evalPureWord halign heval)
    (R := iprop(□ Δp.interp ∗ ΔsRest.interp)) ?_ ?_
  · refine hcode.trans ((sep_mono .rfl herased).trans ?_)
    rw [hpullR]
    have hre : iprop(codeWord pc word ∗ erasedTrace ∗ (□ Δp.interp ∗ (regsOwnAt tid rb ∗ ΔsRest.interp))) ⊢
        iprop((codeWord pc word ∗ regsOwnAt tid rb ∗ erasedTrace) ∗ (□ Δp.interp ∗ ΔsRest.interp)) := by
      rw [← mt_sep_assoc_eq iprop(□ Δp.interp) (regsOwnAt tid rb),
        mt_sep_comm_eq iprop(□ Δp.interp) (regsOwnAt tid rb),
        mt_sep_assoc_eq (regsOwnAt tid rb),
        ← mt_sep_assoc_eq erasedTrace (regsOwnAt tid rb),
        mt_sep_comm_eq erasedTrace (regsOwnAt tid rb),
        mt_sep_assoc_eq (regsOwnAt tid rb),
        ← mt_sep_assoc_eq (codeWord pc word),
        ← mt_sep_assoc_eq (codeWord pc word)]
      exact sep_assoc.mpr
    exact hre
  · rw [← mt_sep_assoc_eq, mt_sep_comm_eq (regsOwnAt tid rb') iprop(□ Δp.interp),
      mt_sep_assoc_eq, ← hjoinR]
    exact hcont

theorem MtEnvsEntails.step_pure_wpStop_later {Δp Δs ΔsRest : MtEnv Extra}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc pc' : BitVec 64} {word : BitVec 32} {rb rb' : MachineRegs}
    (hcode : iprop(□ Δp.interp ∗ Δs.interp) ⊢ iprop(codeWord pc word ∗ (□ Δp.interp ∗ Δs.interp)))
    (herased : iprop(□ Δp.interp ∗ Δs.interp) ⊢ iprop(erasedTrace ∗ (□ Δp.interp ∗ Δs.interp)))
    (hpullR : Δs.interp = iprop(regsOwnAt tid rb ∗ ΔsRest.interp))
    (halign : pc.toNat % 4 = 0)
    (heval : evalPureWord? pc word rb = some (pc', rb'))
    (hcont : MtEnvsEntails Δp ΔsRest
      iprop(▷ (regsOwnAt tid rb' -∗ (£ 1 : MtIPropFor Extra) -∗ wpStop prog stop tid E pc'))) :
    MtEnvsEntails Δp Δs (wpStop prog stop tid E pc) := by
  unfold MtEnvsEntails at hcont ⊢
  refine wpStop_step_run_later
    (L := iprop(regsOwnAt tid rb' -∗ (£ 1 : MtIPropFor Extra) -∗ wpStop prog stop tid E pc'))
    (R := iprop(emp)) (wpOneStep_evalPureWord halign heval) ?_ ?_
  · refine hcode.trans ((sep_mono .rfl herased).trans ?_)
    rw [hpullR]
    have hre : iprop(codeWord pc word ∗ erasedTrace ∗ (□ Δp.interp ∗ (regsOwnAt tid rb ∗ ΔsRest.interp))) ⊢
        iprop((codeWord pc word ∗ regsOwnAt tid rb ∗ erasedTrace) ∗
          (□ Δp.interp ∗ ΔsRest.interp) ∗ emp) := by
      rw [mt_sep_emp_eq, ← mt_sep_assoc_eq iprop(□ Δp.interp) (regsOwnAt tid rb),
        mt_sep_comm_eq iprop(□ Δp.interp) (regsOwnAt tid rb),
        mt_sep_assoc_eq (regsOwnAt tid rb),
        ← mt_sep_assoc_eq erasedTrace (regsOwnAt tid rb),
        mt_sep_comm_eq erasedTrace (regsOwnAt tid rb),
        mt_sep_assoc_eq (regsOwnAt tid rb),
        ← mt_sep_assoc_eq (codeWord pc word),
        ← mt_sep_assoc_eq (codeWord pc word)]
      exact sep_assoc.mpr
    exact hre.trans (sep_mono .rfl (sep_mono hcont .rfl))
  · rw [mt_sep_emp_eq, mt_sep_comm_eq iprop((£ 1 : MtIPropFor Extra))]
    exact (sep_mono wand_elim_right .rfl).trans wand_elim_left

theorem MtEnvsEntails.step_pure_wpStop_auto {Δp Δp' Δs ΔsRest ΔsRest' Δs' : MtEnv Extra}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc pc' : BitVec 64} {word : BitVec 32} {rb rb' : MachineRegs}
    (hcode : iprop(□ Δp.interp ∗ Δs.interp) ⊢ iprop(codeWord pc word ∗ (□ Δp.interp ∗ Δs.interp)))
    (herased : iprop(□ Δp.interp ∗ Δs.interp) ⊢ iprop(erasedTrace ∗ (□ Δp.interp ∗ Δs.interp)))
    (hpullR : Δs.interp = iprop(regsOwnAt tid rb ∗ ΔsRest.interp))
    (hstripP : Δp.interp ⊢ iprop(▷ Δp'.interp))
    (hstripS : ΔsRest.interp ⊢ iprop(▷ ΔsRest'.interp))
    (hjoinR : Δs'.interp = iprop(regsOwnAt tid rb' ∗ ΔsRest'.interp))
    (halign : pc.toNat % 4 = 0)
    (heval : evalPureWord? pc word rb = some (pc', rb'))
    (hcont : MtEnvsEntails Δp' Δs' (wpStop prog stop tid E pc')) :
    MtEnvsEntails Δp Δs (wpStop prog stop tid E pc) :=
  MtEnvsEntails.step_pure_wpStop_later hcode herased hpullR halign heval <|
    MtEnvsEntails.next_later hstripP hstripS <|
      MtEnvsEntails.intro_wand hjoinR <|
        MtEnvsEntails.intro_wand_discard hcont

theorem MtEnvsEntails.step_pure_wpStop_with_lc {Δp Δp' Δs ΔsRest ΔsRest' Δs1 Δs2 : MtEnv Extra}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc pc' : BitVec 64} {word : BitVec 32} {rb rb' : MachineRegs}
    (hcode : iprop(□ Δp.interp ∗ Δs.interp) ⊢ iprop(codeWord pc word ∗ (□ Δp.interp ∗ Δs.interp)))
    (herased : iprop(□ Δp.interp ∗ Δs.interp) ⊢ iprop(erasedTrace ∗ (□ Δp.interp ∗ Δs.interp)))
    (hpullR : Δs.interp = iprop(regsOwnAt tid rb ∗ ΔsRest.interp))
    (hstripP : Δp.interp ⊢ iprop(▷ Δp'.interp))
    (hstripS : ΔsRest.interp ⊢ iprop(▷ ΔsRest'.interp))
    (hjoin1 : Δs1.interp = iprop(regsOwnAt tid rb' ∗ ΔsRest'.interp))
    (hjoin2 : Δs2.interp = iprop((£ 1 : MtIPropFor Extra) ∗ Δs1.interp))
    (halign : pc.toNat % 4 = 0)
    (heval : evalPureWord? pc word rb = some (pc', rb'))
    (hcont : MtEnvsEntails Δp' Δs2 (wpStop prog stop tid E pc')) :
    MtEnvsEntails Δp Δs (wpStop prog stop tid E pc) :=
  MtEnvsEntails.step_pure_wpStop_later hcode herased hpullR halign heval <|
    MtEnvsEntails.next_later hstripP hstripS <|
      MtEnvsEntails.intro_wand hjoin1 <|
        MtEnvsEntails.intro_wand hjoin2 hcont

theorem MtEnvsEntails.borrow_codeWords_pers {Δp Δp' Δs : MtEnv Extra}
    {base pc : BitVec 64} {ws : List (BitVec 32)} {w : BitVec 32} (i : Nat)
    (hpull : Δp.interp = iprop(codeWords base ws ∗ Δp'.interp))
    (hget : ws[i]? = some w) (haddr : pc = base + BitVec.ofNat 64 (4 * i)) :
    iprop(□ Δp.interp ∗ Δs.interp) ⊢ iprop(codeWord pc w ∗ (□ Δp.interp ∗ Δs.interp)) :=
  (MtEnvsEntails.borrow_pers hpull).trans (sep_mono (codeWords_lookup i hget haddr) .rfl)

theorem MtEnvsEntails.borrow_codeWords_spatial {Δp Δs Δs' : MtEnv Extra}
    {base pc : BitVec 64} {ws : List (BitVec 32)} {w : BitVec 32} (i : Nat)
    (hpull : Δs.interp = iprop(codeWords base ws ∗ Δs'.interp))
    (hget : ws[i]? = some w) (haddr : pc = base + BitVec.ofNat 64 (4 * i)) :
    iprop(□ Δp.interp ∗ Δs.interp) ⊢ iprop(codeWord pc w ∗ (□ Δp.interp ∗ Δs.interp)) :=
  (MtEnvsEntails.borrow_spatial_pers hpull).trans (sep_mono (codeWords_lookup i hget haddr) .rfl)

theorem MtEnvsEntails.fold_wpModeStop {Δp Δs : MtEnv Extra}
    {m : WpMode} {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64}
    (h : MtEnvsEntails Δp Δs (wpOneStepModeStop m prog stop (wpModeStop m prog stop) tid E pc
      (threadContOf m (wpModeStop m prog stop) tid E))) :
    MtEnvsEntails Δp Δs (wpModeStop m prog stop tid E pc) :=
  h.trans wpModeStop_fold

theorem MtEnvsEntails.fold_wpStop {Δp Δs : MtEnv Extra}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64}
    (h : MtEnvsEntails Δp Δs (wpOneStepModeStop .div prog stop (wpStop prog stop) tid E pc
      (threadContOf .div (wpStop prog stop) tid E))) :
    MtEnvsEntails Δp Δs (wpStop prog stop tid E pc) :=
  h.trans wpStop_fold

theorem MtEnvsEntails.fold_twpStop {Δp Δs : MtEnv Extra}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64}
    (h : MtEnvsEntails Δp Δs (wpOneStepModeStop .tot prog stop (twpStop prog stop) tid E pc
      (threadContOf .tot (twpStop prog stop) tid E))) :
    MtEnvsEntails Δp Δs (twpStop prog stop tid E pc) := by
  rw [← wpModeStop_tot] at h ⊢
  exact h.trans wpModeStop_fold

theorem MtEnvsEntails.step_pure_twpStop {Δp Δs ΔsRest Δs' : MtEnv Extra}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc pc' : BitVec 64} {word : BitVec 32} {rb rb' : MachineRegs}
    (hcode : iprop(□ Δp.interp ∗ Δs.interp) ⊢ iprop(codeWord pc word ∗ (□ Δp.interp ∗ Δs.interp)))
    (herased : iprop(□ Δp.interp ∗ Δs.interp) ⊢ iprop(erasedTrace ∗ (□ Δp.interp ∗ Δs.interp)))
    (hpullR : Δs.interp = iprop(regsOwnAt tid rb ∗ ΔsRest.interp))
    (hjoinR : Δs'.interp = iprop(regsOwnAt tid rb' ∗ ΔsRest.interp))
    (halign : pc.toNat % 4 = 0)
    (heval : evalPureWord? pc word rb = some (pc', rb'))
    (hcont : MtEnvsEntails Δp Δs' (twpStop prog stop tid E pc')) :
    MtEnvsEntails Δp Δs (twpStop prog stop tid E pc) := by
  rw [← wpModeStop_tot] at hcont ⊢
  exact MtEnvsEntails.step_pure_wpModeStop hcode herased hpullR hjoinR halign heval hcont

end EnvRules

end ProofLib.Arm64.Concurrent.Lib.Ipm

end

/-! ## 5. Metaprogramming Engine, Pretty-Printer, & Tactics -/

public meta section

set_option autoImplicit false

/-- Propagate `iprop(...)` inside self-naming `"h" ∷ P` / `named "h" P` wrappers. -/
macro_rules
  | `(iprop($n ∷ $P)) => ``(AtomSep.IPM.named $n iprop($P))
  | `(iprop(AtomSep.IPM.named $n $P)) => ``(AtomSep.IPM.named $n iprop($P))
  | `(iprop(named $n $P)) => ``(AtomSep.IPM.named $n iprop($P))

namespace ProofLib.Arm64.Concurrent.Lib.Ipm.Meta

open Lean Meta Elab Tactic PrettyPrinter Delaborator SubExpr
open ProofLib.Arm64.Concurrent.Lib.Ipm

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

@[app_delab ProofLib.Arm64.Concurrent.Lib.Ipm.MtEnvsEntails]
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
  | (``Iris.BI.BIBase.intuitionistically, #[_, _, p]) => some p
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
  | (``AtomSep.MtIris.fupd, #[_, e1, e2, p]) => some (e1, e2, p)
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
  | (``AtomSep.MtIris.inv, #[_, n, p]) => some (n, p)
  | _ => none

/-! ### Self-Naming Proposition (`named`, `"h" ∷ P`) Helpers for MT-IPM -/

def mtIsNamed? (e : Expr) : Option (Option String × Expr) :=
  match e.consumeMData.getAppFnArgs with
  | (``AtomSep.IPM.named, #[_, nmExpr, body]) =>
    let nm? := match nmExpr.consumeMData with
      | .lit (.strVal s) => some s
      | _ => none
    some (nm?, body)
  | _ => none

partial def mtStripHeadNamed (e : Expr) : Expr :=
  match mtIsNamed? e with
  | some (_, body) => mtStripHeadNamed body
  | none => e

def mtContainsNamed (e : Expr) : Bool :=
  (e.find? fun sub => sub.isConstOf ``AtomSep.IPM.named).isSome

/-- True when `e` exposes a `named` wrapper through top-level `∗` / `∃` nodes. -/
partial def mtHasTopNamed (e : Expr) : Bool :=
  let e := e.consumeMData
  if (mtIsNamed? e).isSome then true
  else if let some (a, b) := isSep? e then
    mtHasTopNamed a || mtHasTopNamed b
  else if let some (_, Φ) := isExists? e then
    match Φ.consumeMData with
    | .lam _ _ body _ => mtHasTopNamed body
    | _ => false
  else false

/-- Strip `named` across top-level connectives of a goal `Q` without entering `-∗` premises
    (`rfl`-erasable, `O(1)` no-op if `named` is absent). -/
partial def mtStripSepTreeNamed (e : Expr) : Expr :=
  if !mtContainsNamed e then e
  else
    let e0 := mtStripHeadNamed e
    let fn := e0.consumeMData.getAppFn
    match e0.consumeMData.getAppFnArgs with
    | (``Iris.BI.BIBase.sep, #[prop, bi, a, b]) =>
      let a' := mtStripSepTreeNamed a
      let b' := mtStripSepTreeNamed b
      if a' == a && b' == b then e0 else mkAppN fn #[prop, bi, a', b']
    | (``Iris.BI.BIBase.and, #[prop, bi, a, b]) =>
      let a' := mtStripSepTreeNamed a
      let b' := mtStripSepTreeNamed b
      if a' == a && b' == b then e0 else mkAppN fn #[prop, bi, a', b']
    | (``Iris.BI.BIBase.or, #[prop, bi, a, b]) =>
      let a' := mtStripSepTreeNamed a
      let b' := mtStripSepTreeNamed b
      if a' == a && b' == b then e0 else mkAppN fn #[prop, bi, a', b']
    | (``Iris.BI.BIBase.intuitionistically, #[prop, bi, p]) =>
      let p' := mtStripSepTreeNamed p
      if p' == p then e0 else mkAppN fn #[prop, bi, p']
    | (``Iris.BI.BIBase.later, #[prop, bi, p]) =>
      let p' := mtStripSepTreeNamed p
      if p' == p then e0 else mkAppN fn #[prop, bi, p']
    | (``Iris.BI.BIBase.except0, #[prop, bi, p]) =>
      let p' := mtStripSepTreeNamed p
      if p' == p then e0 else mkAppN fn #[prop, bi, p']
    | (``Iris.BUpd.bupd, #[prop, inst, p]) =>
      let p' := mtStripSepTreeNamed p
      if p' == p then e0 else mkAppN fn #[prop, inst, p']
    | (``Iris.FUpd.fupd, #[prop, inst, e1, e2, p]) =>
      let p' := mtStripSepTreeNamed p
      if p' == p then e0 else mkAppN fn #[prop, inst, e1, e2, p']
    | (``AtomSep.MtIris.fupd, #[ex, e1, e2, p]) =>
      let p' := mtStripSepTreeNamed p
      if p' == p then e0 else mkAppN fn #[ex, e1, e2, p']
    | _ => e0

/-- Strip top-level `named` wrappers from `Q` in `MtEnvsEntails Δp Δs Q` via `replaceTargetDefEq`
    (`0` kernel proof terms, `O(1)` no-op when `named` is absent). -/
def mtStripGoalNamed (mvarId : MVarId) : MetaM MVarId := mvarId.withContext do
  let some (extra, Δp, Δs, Q0) ← parseMtEnvsEntails? (← mvarId.getType) | return mvarId
  let Q ← instantiateMVars Q0
  if !mtContainsNamed Q then return mvarId
  let Q' := mtStripSepTreeNamed Q
  if Q' == Q then return mvarId
  mvarId.replaceTargetDefEq (mkAppN (mkConst ``MtEnvsEntails) #[extra, Δp, Δs, Q'])

private partial def collectMtEnvNames (env : Expr) (acc : Std.HashSet String) : Std.HashSet String :=
  match env.consumeMData.getAppFnArgs with
  | (``MtEnv.leaf, #[_, nameExpr, _]) =>
    match nameExpr.consumeMData with
    | .lit (.strVal s) => acc.insert s
    | _ => acc
  | (``MtEnv.node, #[_, l, r]) => collectMtEnvNames r (collectMtEnvNames l acc)
  | _ => acc

private def freshMtName (Δp Δs : Expr) (base : String := "H") : String :=
  let used := collectMtEnvNames Δs (collectMtEnvNames Δp {})
  if !used.contains base then base
  else
    let rec go (k : Nat) : Nat → String
      | 0 => base ++ "_fresh"
      | fuel + 1 =>
        let cand := s!"{base}_{k}"
        if used.contains cand then go (k + 1) fuel else cand
    go 1 4096

private inductive MtNamedTag where
  | drop
  | pure (name : String)
  | pers (name : String)
  | spatial (name : String)
  | auto (name : String)

private def parseMtNamedTag (raw : String) (pfx? : Option String := none) : MtNamedTag :=
  let withPfx (s : String) : String :=
    if s.isEmpty || s == "_" then s
    else match pfx? with | some pf => pf ++ s | none => s
  if raw == "_" then .drop
  else if raw.startsWith "%" then .pure (withPfx (raw.drop 1).toString)
  else if raw.startsWith "#" then .pers (withPfx (raw.drop 1).toString)
  else if raw.startsWith "!" then .spatial (withPfx (raw.drop 1).toString)
  else .auto (withPfx raw)

private def mtUnfoldInvariantOnce? (e : Expr) : MetaM (Option Expr) := do
  let some fnNm := e.consumeMData.getAppFn.constName? | return none
  let isProtected :=
    fnNm == ``AtomSep.IPM.named ||
    fnNm == ``Iris.BI.BIBase.sep || fnNm == ``Iris.BI.BIBase.and ||
    fnNm == ``Iris.BI.BIBase.or || fnNm == ``Iris.BI.BIBase.wand ||
    fnNm == ``Iris.BI.BIBase.imp || fnNm == ``Iris.BI.BIBase.pure ||
    fnNm == ``Iris.BI.BIBase.emp || fnNm == ``Iris.BI.BIBase.intuitionistically ||
    fnNm == ``Iris.BI.BIBase.later || fnNm == ``Iris.BI.BIBase.except0 ||
    fnNm == ``Iris.BI.BIBase.exists || fnNm == ``Iris.BI.BIBase.forall ||
    fnNm == ``Iris.BUpd.bupd || fnNm == ``Iris.FUpd.fupd ||
    fnNm == ``AtomSep.MtIris.inv || fnNm == ``AtomSep.MtIris.regsOwnAt ||
    fnNm == ``AtomSep.MtIris.exclMonAt || fnNm == ``AtomSep.MtIris.erasedTrace ||
    fnNm == ``AtomSep.MtIris.wpStop || fnNm == ``AtomSep.MtIris.wpModeStop ||
    fnNm == ``AtomSep.MtIris.twpStop || fnNm == ``ProofLib.Arm64.Concurrent.Lib.codeWord ||
    fnNm == ``ProofLib.Arm64.Concurrent.Lib.codeWords ||
    fnNm == ``ProofLib.Arm64.Concurrent.Lib.ptsTo32 ||
    fnNm == `ProofLib.Arm64.Concurrent.Lib.ptsTo64 ||
    fnNm == `ProofLib.Arm64.Concurrent.Lib.ptsTo8
  if isProtected then return none
  try
    let some u ← unfoldDefinition? e | return none
    let u' ← whnfR u
    if u' != e then return some u' else return none
  catch _ => return none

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

/-- `O(log n)` pull of the first leaf matching `pred name P`.
    Returns `(name, P, env', proof : env.interp = P ∗ env'.interp)`. -/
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

def mkEntailsRfl (extra p : Expr) : MetaM Expr :=
  mkAppOptM ``Iris.BI.BIBase.Entails.rfl
    #[some (mkApp (mkConst ``AtomSep.MtIris.MtIPropFor) extra), none, some p]

def mkLc1 (extra : Expr) : MetaM Expr :=
  mkAppOptM ``Iris.LaterCredits.lc
    #[some (mkApp (mkConst ``AtomSep.MtIris.MtIPropFor) extra), none, some (mkNatLit 1)]

def atomsMatch (a b : Expr) : MetaM Bool := do
  let a := mtStripHeadNamed a
  let b := mtStripHeadNamed b
  if ← withTransparency .reducible (isDefEq a b) then return true
  isDefEq a b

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

/-- Extract `Extra` from `MtIPropFor Extra` (or unfolded `Iris.IProp` / `Iris.UPred`). -/
def extractExtra? (propTy : Expr) : MetaM (Option Expr) := do
  let check (ty : Expr) : MetaM (Option Expr) := do
    match ty.consumeMData.getAppFnArgs with
    | (``AtomSep.MtIris.MtIPropFor, #[extra]) => return some extra
    | (``Iris.IProp, #[gf]) =>
      match (← whnfR gf).consumeMData.getAppFnArgs with
      | (``AtomSep.MtIris.MtGF, #[extra]) => return some extra
      | _ => return none
    | (``Iris.UPred, #[_, _, m]) =>
      match (← whnfR m).consumeMData.getAppFnArgs with
      | (``Iris.IResUR, #[gf]) =>
        match (← whnfR gf).consumeMData.getAppFnArgs with
        | (``AtomSep.MtIris.MtGF, #[extra]) => return some extra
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
      | throwError "mt_start: goal carrier `{propTy}` is not `MtIPropFor Extra`"
    if isEmp? p then
      let lem := mkAppN (mkConst ``MtEnvsEntails.start_emp) #[extra, q]
      let [g] ← mvarId.apply lem | throwError "mt_start: unexpected subgoals for emp ⊢ Q"
      return (g, none)
    else
      let lem := mkAppN (mkConst ``MtEnvsEntails.start_entails) #[extra, p, q, mkStrLit initName]
      let [g] ← mvarId.apply lem | throwError "mt_start: unexpected subgoals for P ⊢ Q"
      return (g, some initName)
  | _ => throwError "mt_start: expected `P ⊢ Q` over `MtIPropFor Extra`, got `{ty}`"

/-- Try discharging a pure side-condition goal (`N ⊆ E`, `pc.toNat % 4 = 0`, `rfl`, etc.). -/
def trySolveSideCond (g : MVarId) : TacticM Bool := do
  let saved ← saveState
  try
    let rest ← Tactic.run g do
      evalTactic (← `(tactic| first | rfl | assumption | decide | omega | bv_omega | simp))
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
    TacticM (List MVarId) := do
  let mvarId ← mtStripGoalNamed mvarId
  mvarId.withContext do
  let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← mvarId.getType)
    | return [mvarId]
  let Q ← instantiateMVars Q
  if isEmp? Q then
    let _ ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.emp_intro) #[extra, Δp, Δs])
    return []
  -- Direct exact match on full goal
  if let some (isPers, p, rem, hpull) ← findMatchingHyp? extra Δp Δs Q onlyNames? then
    let rflPrf ← mkEntailsRfl extra p
    let prf := if isPers then
      mkAppN (mkConst ``MtEnvsEntails.exact_pers) #[extra, Δp, rem, Δs, p, Q, hpull, rflPrf]
    else
      mkAppN (mkConst ``MtEnvsEntails.exact_spatial) #[extra, Δp, Δs, rem, p, Q, hpull, rflPrf]
    let _ ← mvarId.apply prf
    return []
  -- Pull any frameable conjunct from a `∗` goal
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
      let prf := if isPers then
        mkAppN (mkConst ``MtEnvsEntails.frame_pers) #[extra, Δp, rem, Δs, p, r, hpullH]
      else
        mkAppN (mkConst ``MtEnvsEntails.frame_spatial) #[extra, Δp, Δs, rem, p, r, hpullH]
      let [g2] ← g1.apply prf | return [g1]
      return ← mtFrameCore g2 onlyNames?
  return [mvarId]

/-! ### Recursive Pattern Destruction (`mt_cases` & `mt_intro`) -/

def mkSepHead (extra : Expr) : MetaM Expr :=
  mkAppOptM ``Iris.BI.BIBase.sep #[some (mkApp (mkConst ``AtomSep.MtIris.MtIPropFor) extra), none]

/-- Recursively unpack a spatial or persistent MT-IPM hypothesis using embedded `"h" ∷ P` names
    (`emp`, `∗`, `∃`, and `named` tags `"_"`, `"%h"`, `"#h"`, `"!h"`, and auto-routed `"h"`).
    Stops recursion at named leaves so `"hSub" ∷ SubInv` stays intact as `hSub : SubInv`. -/
partial def mtUnpackNamedCore (mvarId : MVarId) (hName : String)
    (pfx? : Option String := none) (allowUnfold : Bool := true) :
    TacticM (List MVarId) := mvarId.withContext do
  let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← mvarId.getType)
    | throwError "mt_cases: goal is not in `MtEnvsEntails` form (run `mt_start` first)"
  -- Spatial hypothesis path
  if let some (p0, Δs', hpull) ← pullEnvName? extra Δs hName then
    let p0 ← instantiateMVars p0
    let rec goSpat (p : Expr) (didUnfold : Bool) : TacticM (List MVarId) := do
      if let some (tag?, body) := mtIsNamed? p then
        let rawTag := tag?.getD (if hName.startsWith "__" then "H" else hName)
        match parseMtNamedTag rawTag pfx? with
        | .drop =>
          let lem := mkAppN (mkConst ``MtEnvsEntails.drop_spatial) #[extra, Δp, Δs, Δs', p0, Q, hpull]
          return ← mvarId.apply lem
        | .pure nmStr =>
          let some φ := isPure? body
            | throwError "mt_cases: `%{nmStr}` expects `⌜φ⌝`, got `{body}`"
          let lem := mkAppN (mkConst ``MtEnvsEntails.cases_pure_spatial)
            #[extra, Δp, Δs, Δs', φ, Q, hpull]
          let [g] ← mvarId.apply lem | throwError "mt_cases: unexpected subgoals"
          let leanNm := if nmStr.isEmpty || nmStr == "_" then `_ else Name.mkSimple nmStr
          let (_, g') ← g.intro leanNm
          return [g']
        | .pers nmStr =>
          let target := freshMtName Δp Δs' (if nmStr.isEmpty || nmStr == "_" then "H" else nmStr)
          if let some inner := isBox? body then
            let (Δp', hjoin) := addLeafClean extra target inner Δp
            let lem := mkAppN (mkConst ``MtEnvsEntails.cases_box_of_spatial)
              #[extra, Δp, Δp', Δs, Δs', inner, Q, hpull, hjoin]
            return ← mvarId.apply lem
          else
            let persTy ← mkAppM ``Iris.BI.Persistent #[body]
            let some inst ← synthInstance? persTy
              | throwError "mt_cases #{nmStr}: `{body}` is not `Persistent`"
            let (Δp', hjoin) := addLeafClean extra target body Δp
            let lem := mkAppN (mkConst ``MtEnvsEntails.cases_pers_of_spatial)
              #[extra, Δp, Δp', Δs, Δs', body, Q, inst, hpull, hjoin]
            return ← mvarId.apply lem
        | .spatial nmStr =>
          let target := freshMtName Δp Δs' (if nmStr.isEmpty || nmStr == "_" then "H" else nmStr)
          let (Δs'', hjoin) := addLeafClean extra target body Δs'
          let lem := mkAppN (mkConst ``MtEnvsEntails.rename_spatial)
            #[extra, Δp, Δs, Δs', Δs'', body, Q, hpull, hjoin]
          return ← mvarId.apply lem
        | .auto nmStr =>
          if let some φ := isPure? body then
            let lem := mkAppN (mkConst ``MtEnvsEntails.cases_pure_spatial)
              #[extra, Δp, Δs, Δs', φ, Q, hpull]
            let [g] ← mvarId.apply lem | throwError "mt_cases: unexpected subgoals"
            let leanNm := if nmStr.isEmpty || nmStr == "_" then `_ else Name.mkSimple nmStr
            let (_, g') ← g.intro leanNm
            return [g']
          else if let some inner := isBox? body then
            let target := freshMtName Δp Δs' (if nmStr.isEmpty || nmStr == "_" then "H" else nmStr)
            let (Δp', hjoin) := addLeafClean extra target inner Δp
            let lem := mkAppN (mkConst ``MtEnvsEntails.cases_box_of_spatial)
              #[extra, Δp, Δp', Δs, Δs', inner, Q, hpull, hjoin]
            return ← mvarId.apply lem
          else
            let persTy ← mkAppM ``Iris.BI.Persistent #[body]
            if let some inst ← synthInstance? persTy then
              let target := freshMtName Δp Δs' (if nmStr.isEmpty || nmStr == "_" then "H" else nmStr)
              let (Δp', hjoin) := addLeafClean extra target body Δp
              let lem := mkAppN (mkConst ``MtEnvsEntails.cases_pers_of_spatial)
                #[extra, Δp, Δp', Δs, Δs', body, Q, inst, hpull, hjoin]
              return ← mvarId.apply lem
            else
              let target := freshMtName Δp Δs' (if nmStr.isEmpty || nmStr == "_" then "H" else nmStr)
              let (Δs'', hjoin) := addLeafClean extra target body Δs'
              let lem := mkAppN (mkConst ``MtEnvsEntails.rename_spatial)
                #[extra, Δp, Δs, Δs', Δs'', body, Q, hpull, hjoin]
              return ← mvarId.apply lem
      if isEmp? p then
        let lem := mkAppN (mkConst ``MtEnvsEntails.drop_spatial) #[extra, Δp, Δs, Δs', p0, Q, hpull]
        return ← mvarId.apply lem
      if let some (a, b) := isSep? p then
        let n1 := freshMtName Δp Δs' "__mt_nu"
        let (ΔsTmp, _) := addLeafClean extra n1 a Δs'
        let n2 := freshMtName Δp ΔsTmp "__mt_nu"
        let (Δs12, h12) := joinEnvClean extra (mkMtEnvLeaf extra n1 a) (mkMtEnvLeaf extra n2 b)
        let (Δs'', hjoin0) := joinEnvClean extra Δs12 Δs'
        let sepHead ← mkSepHead extra
        let hjoin ← mkEqTrans hjoin0
          (← mkCongrFun (← mkCongrArg sepHead h12) (mkAppN (mkConst ``MtEnv.interp) #[extra, Δs']))
        let lem := mkAppN (mkConst ``MtEnvsEntails.cases_sep_spatial)
          #[extra, Δp, Δs, Δs', Δs'', a, b, Q, hpull, hjoin]
        let [g] ← mvarId.apply lem | throwError "mt_cases: unexpected subgoals"
        let gs1 ← mtUnpackNamedCore g n1 pfx? false
        let mut out := #[]
        for g1 in gs1 do
          out := out ++ (← mtUnpackNamedCore g1 n2 pfx? false).toArray
        return out.toList
      if let some (α, Φ) := isExists? p then
        let bName := match Φ.consumeMData with
          | .lam bn _ _ _ => if bn.isAnonymous || bn.hasMacroScopes then `x else bn
          | _ => `x
        let lem ← mkAppOptM ``MtEnvsEntails.cases_exists_spatial
          #[some extra, some Δp, some Δs, some Δs', some α, some Φ, some Q, some (mkStrLit hName),
            some hpull]
        let [g] ← mvarId.apply lem | throwError "mt_cases: unexpected subgoals"
        let (_, g1) ← g.intro bName
        return ← mtUnpackNamedCore g1 hName pfx? false
      if let some φ := isPure? p then
        let lem := mkAppN (mkConst ``MtEnvsEntails.cases_pure_spatial)
          #[extra, Δp, Δs, Δs', φ, Q, hpull]
        let [g] ← mvarId.apply lem | throwError "mt_cases: unexpected subgoals"
        let base := if hName.startsWith "__" || hName == "H" then `h else Name.mkSimple hName
        let (_, g') ← g.intro base
        return [g']
      if let some inner := isBox? p then
        let base := if hName.startsWith "__" then "H" else hName
        let target := freshMtName Δp Δs' base
        let (Δp', hjoin) := addLeafClean extra target inner Δp
        let lem := mkAppN (mkConst ``MtEnvsEntails.cases_box_of_spatial)
          #[extra, Δp, Δp', Δs, Δs', inner, Q, hpull, hjoin]
        return ← mvarId.apply lem
      let persTy ← mkAppM ``Iris.BI.Persistent #[p]
      if let some inst ← synthInstance? persTy then
        let base := if hName.startsWith "__" then "H" else hName
        let target := freshMtName Δp Δs' base
        let (Δp', hjoin) := addLeafClean extra target p Δp
        let lem := mkAppN (mkConst ``MtEnvsEntails.cases_pers_of_spatial)
          #[extra, Δp, Δp', Δs, Δs', p, Q, inst, hpull, hjoin]
        return ← mvarId.apply lem
      if allowUnfold && !didUnfold then
        if let some p' ← mtUnfoldInvariantOnce? p then
          return ← goSpat p' true
      if hName.startsWith "__" then
        let target := freshMtName Δp Δs' "H"
        let (Δs'', hjoin) := addLeafClean extra target p0 Δs'
        let lem := mkAppN (mkConst ``MtEnvsEntails.rename_spatial)
          #[extra, Δp, Δs, Δs', Δs'', p0, Q, hpull, hjoin]
        return ← mvarId.apply lem
      return [mvarId]
    return ← goSpat p0 false
  -- Persistent hypothesis path
  else if let some (p0, Δp', hpull) ← pullEnvName? extra Δp hName then
    let p0 ← instantiateMVars p0
    let rec goPers (p : Expr) (didUnfold : Bool) : TacticM (List MVarId) := do
      if let some (tag?, body) := mtIsNamed? p then
        let rawTag := tag?.getD (if hName.startsWith "__" then "H" else hName)
        match parseMtNamedTag rawTag pfx? with
        | .drop =>
          let lem := mkAppN (mkConst ``MtEnvsEntails.drop_pers) #[extra, Δp, Δp', Δs, p0, Q, hpull]
          return ← mvarId.apply lem
        | .pure nmStr =>
          let some φ := isPure? body
            | throwError "mt_cases: `%{nmStr}` expects `⌜φ⌝`, got `{body}`"
          let lem := mkAppN (mkConst ``MtEnvsEntails.cases_pure_pers)
            #[extra, Δp, Δp', Δs, φ, Q, hpull]
          let [g] ← mvarId.apply lem | throwError "mt_cases: unexpected subgoals"
          let leanNm := if nmStr.isEmpty || nmStr == "_" then `_ else Name.mkSimple nmStr
          let (_, g') ← g.intro leanNm
          return [g']
        | .pers nmStr | .spatial nmStr | .auto nmStr =>
          if let some φ := isPure? body then
            let lem := mkAppN (mkConst ``MtEnvsEntails.cases_pure_pers)
              #[extra, Δp, Δp', Δs, φ, Q, hpull]
            let [g] ← mvarId.apply lem | throwError "mt_cases: unexpected subgoals"
            let leanNm := if nmStr.isEmpty || nmStr == "_" then `_ else Name.mkSimple nmStr
            let (_, g') ← g.intro leanNm
            return [g']
          else if let some inner := isBox? body then
            let target := freshMtName Δp' Δs (if nmStr.isEmpty || nmStr == "_" then "H" else nmStr)
            let (Δp'', hjoin) := addLeafClean extra target inner Δp'
            let lem := mkAppN (mkConst ``MtEnvsEntails.cases_box_pers)
              #[extra, Δp, Δp', Δp'', Δs, inner, Q, hpull, hjoin]
            return ← mvarId.apply lem
          else
            let target := freshMtName Δp' Δs (if nmStr.isEmpty || nmStr == "_" then "H" else nmStr)
            let (Δp'', hjoin) := addLeafClean extra target body Δp'
            let lem := mkAppN (mkConst ``MtEnvsEntails.rename_pers)
              #[extra, Δp, Δp', Δp'', Δs, body, Q, hpull, hjoin]
            return ← mvarId.apply lem
      if isEmp? p then
        let lem := mkAppN (mkConst ``MtEnvsEntails.drop_pers) #[extra, Δp, Δp', Δs, p0, Q, hpull]
        return ← mvarId.apply lem
      if let some (a, b) := isSep? p then
        let n1 := freshMtName Δp' Δs "__mt_nu"
        let (ΔpTmp, _) := addLeafClean extra n1 a Δp'
        let n2 := freshMtName ΔpTmp Δs "__mt_nu"
        let (Δp12, h12) := joinEnvClean extra (mkMtEnvLeaf extra n1 a) (mkMtEnvLeaf extra n2 b)
        let (Δp'', hjoin0) := joinEnvClean extra Δp12 Δp'
        let sepHead ← mkSepHead extra
        let hjoin ← mkEqTrans hjoin0
          (← mkCongrFun (← mkCongrArg sepHead h12) (mkAppN (mkConst ``MtEnv.interp) #[extra, Δp']))
        let lem := mkAppN (mkConst ``MtEnvsEntails.cases_sep_pers)
          #[extra, Δp, Δp', Δp'', Δs, a, b, Q, hpull, hjoin]
        let [g] ← mvarId.apply lem | throwError "mt_cases: unexpected subgoals"
        let gs1 ← mtUnpackNamedCore g n1 pfx? false
        let mut out := #[]
        for g1 in gs1 do
          out := out ++ (← mtUnpackNamedCore g1 n2 pfx? false).toArray
        return out.toList
      if let some (a, b) := isAnd? p then
        let n1 := freshMtName Δp' Δs "__mt_nu"
        let (ΔpTmp, _) := addLeafClean extra n1 a Δp'
        let n2 := freshMtName ΔpTmp Δs "__mt_nu"
        let (Δp12, h12) := joinEnvClean extra (mkMtEnvLeaf extra n1 a) (mkMtEnvLeaf extra n2 b)
        let (Δp'', hjoin0) := joinEnvClean extra Δp12 Δp'
        let sepHead ← mkSepHead extra
        let hjoin ← mkEqTrans hjoin0
          (← mkCongrFun (← mkCongrArg sepHead h12) (mkAppN (mkConst ``MtEnv.interp) #[extra, Δp']))
        let lem := mkAppN (mkConst ``MtEnvsEntails.cases_and_pers)
          #[extra, Δp, Δp', Δp'', Δs, a, b, Q, hpull, hjoin]
        let [g] ← mvarId.apply lem | throwError "mt_cases: unexpected subgoals"
        let gs1 ← mtUnpackNamedCore g n1 pfx? false
        let mut out := #[]
        for g1 in gs1 do
          out := out ++ (← mtUnpackNamedCore g1 n2 pfx? false).toArray
        return out.toList
      if let some (α, Φ) := isExists? p then
        let bName := match Φ.consumeMData with
          | .lam bn _ _ _ => if bn.isAnonymous || bn.hasMacroScopes then `x else bn
          | _ => `x
        let lem ← mkAppOptM ``MtEnvsEntails.cases_exists_pers
          #[some extra, some Δp, some Δp', some Δs, some α, some Φ, some Q, some (mkStrLit hName),
            some hpull]
        let [g] ← mvarId.apply lem | throwError "mt_cases: unexpected subgoals"
        let (_, g1) ← g.intro bName
        return ← mtUnpackNamedCore g1 hName pfx? false
      if let some φ := isPure? p then
        let lem := mkAppN (mkConst ``MtEnvsEntails.cases_pure_pers)
          #[extra, Δp, Δp', Δs, φ, Q, hpull]
        let [g] ← mvarId.apply lem | throwError "mt_cases: unexpected subgoals"
        let base := if hName.startsWith "__" || hName == "H" then `h else Name.mkSimple hName
        let (_, g') ← g.intro base
        return [g']
      if allowUnfold && !didUnfold then
        if let some p' ← mtUnfoldInvariantOnce? p then
          return ← goPers p' true
      if hName.startsWith "__" then
        let target := freshMtName Δp' Δs "H"
        let (Δp'', hjoin) := addLeafClean extra target p0 Δp'
        let lem := mkAppN (mkConst ``MtEnvsEntails.rename_pers)
          #[extra, Δp, Δp', Δp'', Δs, p0, Q, hpull, hjoin]
        return ← mvarId.apply lem
      return [mvarId]
    return ← goPers p0 false
  else
    throwError "mt_cases: hypothesis `{hName}` not found"

/-- Destruct hypothesis `hName` (in `Δp` or `Δs`) according to `pat`. -/
partial def mtCasesCore (mvarId : MVarId) (hName : String) (pat : TSyntax `mtPat) :
    TacticM (List MVarId) := mvarId.withContext do
  let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← mvarId.getType)
    | throwError "mt_cases: goal is not in `MtEnvsEntails` form (run `mt_start` first)"
  match pat with
  | `(mtPat| *) =>
    return ← mtUnpackNamedCore mvarId hName none true
  | `(mtPat| _) =>
    if let some (p, Δs', hpull) ← pullEnvName? extra Δs hName then
      let lem := mkAppN (mkConst ``MtEnvsEntails.drop_spatial) #[extra, Δp, Δs, Δs', p, Q, hpull]
      return ← mvarId.apply lem
    return [mvarId]
  | `(mtPat| $id:ident) =>
    let newNm := id.getId.toString
    if let some (p, Δs', hpull) ← pullEnvName? extra Δs hName then
      let pClean := mtStripHeadNamed p
      if newNm == hName && pClean == p then return [mvarId]
      let (Δs'', hjoin) := addLeafClean extra newNm pClean Δs'
      let lem := mkAppN (mkConst ``MtEnvsEntails.rename_spatial)
        #[extra, Δp, Δs, Δs', Δs'', pClean, Q, hpull, hjoin]
      return ← mvarId.apply lem
    return [mvarId]
  | `(mtPat| #$id:ident) =>
    let newNm := id.getId.toString
    if let some (p0, Δs', hpull) ← pullEnvName? extra Δs hName then
      let p := mtStripHeadNamed p0
      if let some inner := isBox? p then
        let (Δp', hjoin) := addLeafClean extra newNm inner Δp
        let lem := mkAppN (mkConst ``MtEnvsEntails.cases_box_of_spatial)
          #[extra, Δp, Δp', Δs, Δs', inner, Q, hpull, hjoin]
        return ← mvarId.apply lem
      else
        let persTy ← mkAppM ``Iris.BI.Persistent #[p]
        let some inst ← synthInstance? persTy
          | throwError "mt_cases #{newNm}: `{p}` is not `Persistent`"
        let (Δp', hjoin) := addLeafClean extra newNm p Δp
        let lem := mkAppN (mkConst ``MtEnvsEntails.cases_pers_of_spatial)
          #[extra, Δp, Δp', Δs, Δs', p, Q, inst, hpull, hjoin]
        return ← mvarId.apply lem
    else if (← pullEnvName? extra Δp hName).isSome then
      return [mvarId]
    else
      throwError "mt_cases: hypothesis `{hName}` not found"
  | `(mtPat| %$id:ident) =>
    if let some (p0, Δs', hpull) ← pullEnvName? extra Δs hName then
      let p := mtStripHeadNamed p0
      let some φ := isPure? p | throwError "mt_cases %{id}: `{hName}` is not pure `⌜φ⌝`"
      let lem := mkAppN (mkConst ``MtEnvsEntails.cases_pure_spatial) #[extra, Δp, Δs, Δs', φ, Q, hpull]
      let [g] ← mvarId.apply lem | throwError "mt_cases: unexpected subgoals"
      let (_, g') ← g.intro id.getId
      return [g']
    else if let some (p0, Δp', hpull) ← pullEnvName? extra Δp hName then
      let p := mtStripHeadNamed p0
      let some φ := isPure? p | throwError "mt_cases %{id}: `{hName}` is not pure `⌜φ⌝`"
      let lem := mkAppN (mkConst ``MtEnvsEntails.cases_pure_pers) #[extra, Δp, Δp', Δs, φ, Q, hpull]
      let [g] ← mvarId.apply lem | throwError "mt_cases: unexpected subgoals"
      let (_, g') ← g.intro id.getId
      return [g']
    else
      throwError "mt_cases: hypothesis `{hName}` not found"
  | `(mtPat| ⟨$p1:mtPat, $p2:mtPat⟩) =>
    let mkFreshName (p : TSyntax `mtPat) (fallback : String) : String :=
      match p with
      | `(mtPat| $id:ident) => id.getId.toString
      | _ => fallback
    if let some (p0, Δs', hpull) ← pullEnvName? extra Δs hName then
      let p := mtStripHeadNamed p0
      if let some (a, b) := isSep? p then
        let n1 := mkFreshName p1 (hName ++ "_1")
        let n2 := mkFreshName p2 (hName ++ "_2")
        let aClean := match p1 with | `(mtPat| $_:ident) => mtStripHeadNamed a | _ => a
        let bClean := match p2 with | `(mtPat| $_:ident) => mtStripHeadNamed b | _ => b
        let (Δs12, h12) := joinEnvClean extra (mkMtEnvLeaf extra n1 aClean) (mkMtEnvLeaf extra n2 bClean)
        let (Δs'', hjoin0) := joinEnvClean extra Δs12 Δs'
        let sepHead ← mkSepHead extra
        let hjoin ← mkEqTrans hjoin0
          (← mkCongrFun (← mkCongrArg sepHead h12) (mkAppN (mkConst ``MtEnv.interp) #[extra, Δs']))
        let lem := mkAppN (mkConst ``MtEnvsEntails.cases_sep_spatial)
          #[extra, Δp, Δs, Δs', Δs'', aClean, bClean, Q, hpull, hjoin]
        let [g] ← mvarId.apply lem | throwError "mt_cases: unexpected subgoals"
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
        let lem ← mkAppOptM ``MtEnvsEntails.cases_exists_spatial
          #[some extra, some Δp, some Δs, some Δs', some α, some Φ, some Q, some (mkStrLit n2),
            some hpull]
        let [g] ← mvarId.apply lem | throwError "mt_cases: unexpected subgoals"
        let (_, g1) ← g.intro xId
        match p2 with
        | `(mtPat| $_:ident) => return [g1]
        | _ => return ← mtCasesCore g1 n2 p2
      else
        throwError "mt_cases ⟨_, _⟩: `{hName}` has type `{p}` (expected `∗` or `∃`)"
    else if let some (p0, Δp', hpull) ← pullEnvName? extra Δp hName then
      let p := mtStripHeadNamed p0
      if let some (a, b) := isSep? p then
        let n1 := mkFreshName p1 (hName ++ "_1")
        let n2 := mkFreshName p2 (hName ++ "_2")
        let aClean := match p1 with | `(mtPat| $_:ident) => mtStripHeadNamed a | _ => a
        let bClean := match p2 with | `(mtPat| $_:ident) => mtStripHeadNamed b | _ => b
        let (Δp12, h12) := joinEnvClean extra (mkMtEnvLeaf extra n1 aClean) (mkMtEnvLeaf extra n2 bClean)
        let (Δp'', hjoin0) := joinEnvClean extra Δp12 Δp'
        let sepHead ← mkSepHead extra
        let hjoin ← mkEqTrans hjoin0
          (← mkCongrFun (← mkCongrArg sepHead h12) (mkAppN (mkConst ``MtEnv.interp) #[extra, Δp']))
        let lem := mkAppN (mkConst ``MtEnvsEntails.cases_sep_pers)
          #[extra, Δp, Δp', Δp'', Δs, aClean, bClean, Q, hpull, hjoin]
        let [g] ← mvarId.apply lem | throwError "mt_cases: unexpected subgoals"
        let gs1 ← match p1 with | `(mtPat| $_:ident) => pure [g] | _ => mtCasesCore g n1 p1
        let mut out := #[]
        for g1 in gs1 do
          let gs2 ← match p2 with | `(mtPat| $_:ident) => pure [g1] | _ => mtCasesCore g1 n2 p2
          out := out ++ gs2.toArray
        return out.toList
      else if let some (a, b) := isAnd? p then
        let n1 := mkFreshName p1 (hName ++ "_1")
        let n2 := mkFreshName p2 (hName ++ "_2")
        let aClean := match p1 with | `(mtPat| $_:ident) => mtStripHeadNamed a | _ => a
        let bClean := match p2 with | `(mtPat| $_:ident) => mtStripHeadNamed b | _ => b
        let (Δp12, h12) := joinEnvClean extra (mkMtEnvLeaf extra n1 aClean) (mkMtEnvLeaf extra n2 bClean)
        let (Δp'', hjoin0) := joinEnvClean extra Δp12 Δp'
        let sepHead ← mkSepHead extra
        let hjoin ← mkEqTrans hjoin0
          (← mkCongrFun (← mkCongrArg sepHead h12) (mkAppN (mkConst ``MtEnv.interp) #[extra, Δp']))
        let lem := mkAppN (mkConst ``MtEnvsEntails.cases_and_pers)
          #[extra, Δp, Δp', Δp'', Δs, aClean, bClean, Q, hpull, hjoin]
        let [g] ← mvarId.apply lem | throwError "mt_cases: unexpected subgoals"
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
        match p2 with
        | `(mtPat| $_:ident) => return [g1]
        | _ => return ← mtCasesCore g1 n2 p2
      else
        throwError "mt_cases ⟨_, _⟩: persistent `{hName}` has type `{p}` (expected `∗`, `∧`, or `∃`)"
    else
      throwError "mt_cases: hypothesis `{hName}` not found"
  | `(mtPat| ($p1:mtPat | $p2:mtPat)) =>
    let some (p0, Δs', hpull) ← pullEnvName? extra Δs hName
      | throwError "mt_cases ( | ): spatial hypothesis `{hName}` not found"
    let p := mtStripHeadNamed p0
    let some (a, b) := isOr? p | throwError "mt_cases ( | ): `{hName}` is not a disjunction `∨`"
    let n1 := match p1 with | `(mtPat| $id:ident) => id.getId.toString | _ => hName
    let n2 := match p2 with | `(mtPat| $id:ident) => id.getId.toString | _ => hName
    let aClean := match p1 with | `(mtPat| $_:ident) => mtStripHeadNamed a | _ => a
    let bClean := match p2 with | `(mtPat| $_:ident) => mtStripHeadNamed b | _ => b
    let (Δs1, h1) := addLeafClean extra n1 aClean Δs'
    let (Δs2, h2) := addLeafClean extra n2 bClean Δs'
    let lem := mkAppN (mkConst ``MtEnvsEntails.cases_or_spatial)
      #[extra, Δp, Δs, Δs', Δs1, Δs2, aClean, bClean, Q, hpull, h1, h2]
    let [gl, gr] ← mvarId.apply lem | throwError "mt_cases: unexpected subgoals"
    let gs1 ← match p1 with | `(mtPat| $_:ident) => pure [gl] | _ => mtCasesCore gl n1 p1
    let gs2 ← match p2 with | `(mtPat| $_:ident) => pure [gr] | _ => mtCasesCore gr n2 p2
    return gs1 ++ gs2
  | _ => throwError "mt_cases: unsupported pattern"

/-- Introduce one pattern `pat` from goal `Q` (`∀`, `-∗`, `→`). -/
partial def mtIntroOne (mvarId : MVarId) (pat : TSyntax `mtPat) : TacticM (List MVarId) :=
  mvarId.withContext do
    let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← mvarId.getType)
      | throwError "mt_intro: goal is not in `MtEnvsEntails` form (run `mt_start` first)"
    let Q := mtStripHeadNamed (← instantiateMVars Q)
    match pat with
    | `(mtPat| %$id:ident) =>
      if let some (α, Φ) := isForall? Q then
        let lem ← mkAppOptM ``MtEnvsEntails.intro_forall
          #[some extra, some Δp, some Δs, some α, some Φ]
        let [g] ← mvarId.apply lem | throwError "mt_intro: unexpected subgoals"
        let (_, g') ← g.intro id.getId
        return [g']
      else if let some (a0, b) := isWand? Q then
        let a := mtStripHeadNamed a0
        let some φ := isPure? a | throwError "mt_intro %{id}: wand premise `{a}` is not pure `⌜φ⌝`"
        let lem := mkAppN (mkConst ``MtEnvsEntails.intro_wand_pure) #[extra, Δp, Δs, φ, b]
        let [g] ← mvarId.apply lem | throwError "mt_intro: unexpected subgoals"
        let (_, g') ← g.intro id.getId
        return [g']
      else if let some (a0, b) := isImp? Q then
        let a := mtStripHeadNamed a0
        let some φ := isPure? a | throwError "mt_intro %{id}: imp premise `{a}` is not pure `⌜φ⌝`"
        let lem := mkAppN (mkConst ``MtEnvsEntails.intro_imp_pure) #[extra, Δp, Δs, φ, b]
        let [g] ← mvarId.apply lem | throwError "mt_intro: unexpected subgoals"
        let (_, g') ← g.intro id.getId
        return [g']
      else
        throwError "mt_intro %{id}: expected `∀`, `⌜φ⌝ -∗`, or `⌜φ⌝ →`, got `{Q}`"
    | `(mtPat| _) =>
      let some (a, b) := isWand? Q | throwError "mt_intro _: expected wand `-∗`, got `{Q}`"
      let lem := mkAppN (mkConst ``MtEnvsEntails.intro_wand_discard) #[extra, Δp, Δs, a, b]
      return ← mvarId.apply lem
    | `(mtPat| #$id:ident) =>
      let some (a0, b) := isWand? Q | throwError "mt_intro #{id}: expected wand `-∗`, got `{Q}`"
      let a := mtStripHeadNamed a0
      let nm := id.getId.toString
      if let some inner := isBox? a then
        let (Δp', hjoin) := addLeafClean extra nm inner Δp
        let lem := mkAppN (mkConst ``MtEnvsEntails.intro_wand_box)
          #[extra, Δp, Δp', Δs, inner, b, hjoin]
        return ← mvarId.apply lem
      else
        let persTy ← mkAppM ``Iris.BI.Persistent #[a]
        let some inst ← synthInstance? persTy
          | throwError "mt_intro #{id}: `{a}` is not `Persistent`"
        let (Δp', hjoin) := addLeafClean extra nm a Δp
        let lem := mkAppN (mkConst ``MtEnvsEntails.intro_wand_pers)
          #[extra, Δp, Δp', Δs, a, b, inst, hjoin]
        return ← mvarId.apply lem
    | `(mtPat| $id:ident) =>
      let some (a0, b) := isWand? Q | throwError "mt_intro {id}: expected wand `-∗`, got `{Q}`"
      let a := mtStripHeadNamed a0
      let nm := id.getId.toString
      let (Δs', hjoin) := addLeafClean extra nm a Δs
      let lem := mkAppN (mkConst ``MtEnvsEntails.intro_wand) #[extra, Δp, Δs, Δs', a, b, hjoin]
      return ← mvarId.apply lem
    | _ =>
      let some (a, b) := isWand? Q | throwError "mt_intro: expected wand `-∗`, got `{Q}`"
      let tmp := "__mt_intro_tmp"
      let (Δs', hjoin) := addLeafClean extra tmp a Δs
      let lem := mkAppN (mkConst ``MtEnvsEntails.intro_wand) #[extra, Δp, Δs, Δs', a, b, hjoin]
      let [g] ← mvarId.apply lem | throwError "mt_intro: unexpected subgoals"
      mtCasesCore g tmp pat

/-! ### Core Tactic Implementations (`mt_mod`, `mt_inv`, `mt_loeb`, `mt_next`, `mt_apply`, `mt_specialize`, `mt_step`) -/

def mtModCore (mvarId : MVarId) (hName : String) (outName : String)
    (lcName? : Option String := none) : TacticM (List MVarId) := mvarId.withContext do
  let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← mvarId.getType)
    | throwError "mt_mod: goal is not in `MtEnvsEntails` form"
  if let some lcNm := lcName? then
    let some (_, Δs1, hpullLc) ← pullEnvName? extra Δs lcNm
      | throwError "mt_mod using {lcNm}: spatial hypothesis `{lcNm}` not found"
    if let some (pRaw, Δs2, hpullP) ← pullEnvName? extra Δs1 hName then
      let some pInner := isLater? pRaw
        | throwError "mt_mod using {lcNm}: `{hName}` has type `{pRaw}`, expected `▷ P`"
      let lc1 ← mkLc1 extra
      let lcLater ← mkAppM ``Iris.BI.BIBase.sep #[lc1, pRaw]
      let q' ← mkFreshExprMVar (mkApp (mkConst ``AtomSep.MtIris.MtIPropFor) extra)
      let modalTy ← mkAppOptM ``MtElimModal #[some extra, some lcLater, some pInner, some Q, some q']
      let some inst ← synthInstance? modalTy
        | throwError "mt_mod using {lcNm}: cannot eliminate `£ 1 ∗ ▷ P` into goal `{Q}`"
      let q' ← instantiateMVars q'
      let (Δs'', hjoin) := addLeafClean extra outName pInner Δs2
      let lem := mkAppN (mkConst ``MtEnvsEntails.elim_lc_later_spatial)
        #[extra, Δp, Δs, Δs1, Δs2, Δs'', pInner, Q, q', inst, hpullLc, hpullP, hjoin]
      return ← mvarId.apply lem
    else if let some (pRaw, Δp', hpullP) ← pullEnvName? extra Δp hName then
      let some pInner := isLater? pRaw
        | throwError "mt_mod using {lcNm}: persistent `{hName}` has type `{pRaw}`, expected `▷ P`"
      let lc1 ← mkLc1 extra
      let lcLater ← mkAppM ``Iris.BI.BIBase.sep #[lc1, pRaw]
      let q' ← mkFreshExprMVar (mkApp (mkConst ``AtomSep.MtIris.MtIPropFor) extra)
      let modalTy ← mkAppOptM ``MtElimModal #[some extra, some lcLater, some pInner, some Q, some q']
      let some inst ← synthInstance? modalTy
        | throwError "mt_mod using {lcNm}: cannot eliminate `£ 1 ∗ ▷ P` into goal `{Q}`"
      let q' ← instantiateMVars q'
      let (Δs'', hjoin) := addLeafClean extra outName pInner Δs1
      let lem := mkAppN (mkConst ``MtEnvsEntails.elim_lc_later_pers)
        #[extra, Δp, Δp', Δs, Δs1, Δs'', pInner, Q, q', inst, hpullLc, hpullP, hjoin]
      return ← mvarId.apply lem
    else
      throwError "mt_mod: hypothesis `{hName}` not found"
  else
    let propTy := mkApp (mkConst ``AtomSep.MtIris.MtIPropFor) extra
    if let some (p, Δs', hpull) ← pullEnvName? extra Δs hName then
      let p' ← mkFreshExprMVar propTy
      let q' ← mkFreshExprMVar propTy
      let modalTy ← mkAppOptM ``MtElimModal #[some extra, some p, some p', some Q, some q']
      let some inst ← synthInstance? modalTy
        | throwError "mt_mod: cannot eliminate `{p}` into `{Q}`"
      let p' ← instantiateMVars p'
      let q' ← instantiateMVars q'
      let (Δs'', hjoin) := addLeafClean extra outName p' Δs'
      let lem := mkAppN (mkConst ``MtEnvsEntails.elim_modal_spatial)
        #[extra, Δp, Δs, Δs', Δs'', p, p', Q, q', inst, hpull, hjoin]
      return ← mvarId.apply lem
    else if let some (p, Δp', hpull) ← pullEnvName? extra Δp hName then
      let p' ← mkFreshExprMVar propTy
      let q' ← mkFreshExprMVar propTy
      let modalTy ← mkAppOptM ``MtElimModal #[some extra, some p, some p', some Q, some q']
      let some inst ← synthInstance? modalTy
        | throwError "mt_mod: cannot eliminate persistent `{p}` into `{Q}`"
      let p' ← instantiateMVars p'
      let q' ← instantiateMVars q'
      let (Δs'', hjoin) := addLeafClean extra outName p' Δs
      let lem := mkAppN (mkConst ``MtEnvsEntails.elim_modal_pers)
        #[extra, Δp, Δp', Δs, Δs'', p, p', Q, q', inst, hpull, hjoin]
      return ← mvarId.apply lem
    else
      throwError "mt_mod: hypothesis `{hName}` not found"

def mtNextCore (mvarId : MVarId) : TacticM (List MVarId) := mvarId.withContext do
  let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← mvarId.getType)
    | throwError "mt_next: goal is not in `MtEnvsEntails` form"
  let some qInner := isLater? (← instantiateMVars Q)
    | throwError "mt_next: goal `{Q}` is not of the form `▷ Q'`"
  let (Δp', hp) ← stripLaterEnv extra Δp
  let (Δs', hs) ← stripLaterEnv extra Δs
  let lem := mkAppN (mkConst ``MtEnvsEntails.next_later) #[extra, Δp, Δp', Δs, Δs', qInner, hp, hs]
  mvarId.apply lem

def mtInvCore (mvarId : MVarId) (hInvName : String) (hIName : String)
    (hCloseName? : Option String) (lcName? : Option String) : TacticM (List MVarId) :=
  mvarId.withContext do
    let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← mvarId.getType)
      | throwError "mt_inv: goal is not in `MtEnvsEntails` form"
    let Q ← instantiateMVars Q
    -- Automatically fold `wpModeStop` / `wpStop` / `twpStop` into `wpOneStepModeStop`!
    let mvarId ← match Q.getAppFnArgs with
      | (``AtomSep.MtIris.wpModeStop, #[_, m, prog, stop, tid, e, pc]) =>
        let [g] ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.fold_wpModeStop)
            #[extra, Δp, Δs, m, prog, stop, tid, e, pc])
          | throwError "mt_inv: failed to fold wpModeStop"
        pure g
      | (``AtomSep.MtIris.wpStop, #[_, prog, stop, tid, e, pc]) =>
        let [g] ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.fold_wpStop)
            #[extra, Δp, Δs, prog, stop, tid, e, pc])
          | throwError "mt_inv: failed to fold wpStop"
        pure g
      | (``AtomSep.MtIris.twpStop, #[_, prog, stop, tid, e, pc]) =>
        let [g] ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.fold_twpStop)
            #[extra, Δp, Δs, prog, stop, tid, e, pc])
          | throwError "mt_inv: failed to fold twpStop"
        pure g
      | _ => pure mvarId
    mvarId.withContext do
      let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← mvarId.getType)
        | throwError "mt_inv: internal error"
      let Q ← instantiateMVars Q
      -- If `using hLc`, pull `£ 1` first so `hinv` borrows against `Δs1`.
      let (ΔsBase, pullLc?) ← match lcName? with
        | some lcNm =>
          let some (_, Δs1, hpullLc) ← pullEnvName? extra Δs lcNm
            | throwError "mt_inv using {lcNm}: spatial hypothesis `{lcNm}` not found"
          pure (Δs1, some hpullLc)
        | none => pure (Δs, none)
      let some (pInv, hinvPrf) ← borrowPersistentAtom? extra Δp ΔsBase
          (fun n _ => pure (n == hInvName))
        | throwError "mt_inv: persistent invariant `{hInvName}` not found"
      let some (nMask, iProp) := isInv? (← instantiateMVars pInv)
        | throwError "mt_inv: `{hInvName}` has type `{pInv}`, expected `inv N I`"
      -- Case A: Goal is `|={E1, E2}=> Q'`
      if let some (e1, e2, qBody) := isFupd? Q then
        let closeNm := hCloseName?.getD (hIName ++ "_close")
        let diffE ← mkAppM ``SDiff.sdiff #[e1, nMask]
        let empP ← mkAppOptM ``Iris.BI.BIBase.emp #[some (mkApp (mkConst ``AtomSep.MtIris.MtIPropFor) extra), none]
        let closeFupd ← mkAppM ``Iris.FUpd.fupd #[diffE, e1, empP]
        let subTy ← mkAppM ``HasSubset.Subset #[nMask, e1]
        let subMVar ← mkFreshExprMVar subTy
        let subSolved ← trySolveSideCond subMVar.mvarId!
        let extraSub : List MVarId := if subSolved then [] else [subMVar.mvarId!]
        match pullLc? with
        | some hpullLc =>
          let closeWand ← mkAppM ``Iris.BI.BIBase.wand #[iProp, closeFupd]
          let (Δs12, h12) := joinEnvClean extra (mkMtEnvLeaf extra hIName iProp) (mkMtEnvLeaf extra closeNm closeWand)
          let (Δs', hjoin0) := joinEnvClean extra Δs12 ΔsBase
          let sepHead ← mkSepHead extra
          let hjoin ← mkEqTrans hjoin0
            (← mkCongrFun (← mkCongrArg sepHead h12) (mkAppN (mkConst ``MtEnv.interp) #[extra, ΔsBase]))
          let lem := mkAppN (mkConst ``MtEnvsEntails.inv_fupd_open_lc)
            #[extra, Δp, Δs, ΔsBase, Δs', nMask, e1, e2, iProp, qBody, hinvPrf, hpullLc, subMVar, hjoin]
          return extraSub ++ (← mvarId.apply lem)
        | none =>
          let timelessTy ← mkAppM ``Iris.BI.Timeless #[iProp]
          if let some tlInst ← synthInstance? timelessTy then
            let closeWand ← mkAppM ``Iris.BI.BIBase.wand #[iProp, closeFupd]
            let (Δs12, h12) := joinEnvClean extra (mkMtEnvLeaf extra hIName iProp) (mkMtEnvLeaf extra closeNm closeWand)
            let (Δs', hjoin0) := joinEnvClean extra Δs12 ΔsBase
            let sepHead ← mkSepHead extra
            let hjoin ← mkEqTrans hjoin0
              (← mkCongrFun (← mkCongrArg sepHead h12) (mkAppN (mkConst ``MtEnv.interp) #[extra, ΔsBase]))
            let lem := mkAppN (mkConst ``MtEnvsEntails.inv_fupd_open_timeless)
              #[extra, Δp, ΔsBase, Δs', nMask, e1, e2, iProp, qBody, tlInst, hinvPrf, subMVar, hjoin]
            return extraSub ++ (← mvarId.apply lem)
          else
            let laterI ← mkAppM ``Iris.BI.BIBase.later #[iProp]
            let closeWand ← mkAppM ``Iris.BI.BIBase.wand #[laterI, closeFupd]
            let (Δs12, h12) := joinEnvClean extra (mkMtEnvLeaf extra hIName laterI) (mkMtEnvLeaf extra closeNm closeWand)
            let (Δs', hjoin0) := joinEnvClean extra Δs12 ΔsBase
            let sepHead ← mkSepHead extra
            let hjoin ← mkEqTrans hjoin0
              (← mkCongrFun (← mkCongrArg sepHead h12) (mkAppN (mkConst ``MtEnv.interp) #[extra, ΔsBase]))
            let lem := mkAppN (mkConst ``MtEnvsEntails.inv_fupd_open)
              #[extra, Δp, ΔsBase, Δs', nMask, e1, e2, iProp, qBody, hinvPrf, subMVar, hjoin]
            return extraSub ++ (← mvarId.apply lem)
      -- Case B: Goal is `wpOneStepModeStop m prog stop W tid E pc Post`
      else if let (``AtomSep.MtIris.wpOneStepModeStop, #[_, m, prog, stop, w, tid, e, pc, post]) :=
          Q.getAppFnArgs then
        let subTy ← mkAppM ``HasSubset.Subset #[nMask, e]
        let subMVar ← mkFreshExprMVar subTy
        let subSolved ← trySolveSideCond subMVar.mvarId!
        let extraSub : List MVarId := if subSolved then [] else [subMVar.mvarId!]
        match pullLc? with
        | some hpullLc =>
          let (Δs', hjoin) := addLeafClean extra hIName iProp ΔsBase
          let lem := mkAppN (mkConst ``MtEnvsEntails.inv_wpOneStep_open_lc)
            #[extra, Δp, Δs, ΔsBase, Δs', m, prog, stop, w, tid, nMask, e, pc, iProp, post,
              hinvPrf, hpullLc, subMVar, hjoin]
          return extraSub ++ (← mvarId.apply lem)
        | none =>
          let timelessTy ← mkAppM ``Iris.BI.Timeless #[iProp]
          if let some tlInst ← synthInstance? timelessTy then
            let (Δs', hjoin) := addLeafClean extra hIName iProp ΔsBase
            let lem := mkAppN (mkConst ``MtEnvsEntails.inv_wpOneStep_open_timeless)
              #[extra, Δp, ΔsBase, Δs', m, prog, stop, w, tid, nMask, e, pc, iProp, tlInst, post,
                hinvPrf, subMVar, hjoin]
            return extraSub ++ (← mvarId.apply lem)
          else
            let laterI ← mkAppM ``Iris.BI.BIBase.later #[iProp]
            let (Δs', hjoin) := addLeafClean extra hIName laterI ΔsBase
            let lem := mkAppN (mkConst ``MtEnvsEntails.inv_wpOneStep_open)
              #[extra, Δp, ΔsBase, Δs', m, prog, stop, w, tid, nMask, e, pc, iProp, post,
                hinvPrf, subMVar, hjoin]
            return extraSub ++ (← mvarId.apply lem)
      else
        throwError "mt_inv: unsupported goal `{Q}` (expected fupd, `wpOneStepModeStop`, `wpModeStop`, `wpStop`, or `twpStop`)"

/-! ### Pure AArch64 Stepping Engine (`mt_step` / `mt_step_later` / `mt_steps`) -/

private partial def extractExprList (e : Expr) : MetaM (List Expr) := do
  let e ← whnf e
  match e.getAppFnArgs with
  | (``List.nil, _) => return []
  | (``List.cons, #[_, hd, tl]) => return hd :: (← extractExprList tl)
  | _ => return []

private partial def tryCodeWordsIn (extra Δp Δs pc : Expr) (isPers : Bool) (env : Expr) :
    TacticM (Option (Expr × Expr)) := do
  let env ← whnfR env
  match env.getAppFnArgs with
  | (``MtEnv.leaf, #[_, nameExpr, p]) =>
    match p.consumeMData.getAppFnArgs with
    | (``ProofLib.Arm64.Concurrent.Lib.codeWords, #[_, base, ws]) =>
      let words ← extractExprList (← whnf ws)
      let nm := match nameExpr with | .lit (.strVal s) => s | _ => "?"
      for idx in List.range words.length do
        let w := words[idx]!
        let off ← mkAppM ``BitVec.ofNat #[mkNatLit 64, mkNatLit (4 * idx)]
        let expectedPc ← mkAppM ``HAdd.hAdd #[base, off]
        let eqTy ← mkEq pc expectedPc
        let eqMVar ← mkFreshExprMVar eqTy
        if ← trySolveSideCond eqMVar.mvarId! then
          let some (_, rem, hpull) ← pullEnvName? extra (if isPers then Δp else Δs) nm | continue
          let getEqTy ← mkEq (← mkAppM ``GetElem?.getElem? #[ws, mkNatLit idx]) (← mkAppM ``Option.some #[w])
          let getMVar ← mkFreshExprMVar getEqTy
          if ← trySolveSideCond getMVar.mvarId! then
            let prf := if isPers then
              mkAppN (mkConst ``MtEnvsEntails.borrow_codeWords_pers)
                #[extra, Δp, rem, Δs, base, pc, ws, w, mkNatLit idx, hpull, getMVar, eqMVar]
            else
              mkAppN (mkConst ``MtEnvsEntails.borrow_codeWords_spatial)
                #[extra, Δp, Δs, rem, base, pc, ws, w, mkNatLit idx, hpull, getMVar, eqMVar]
            return some (w, prf)
      return none
    | _ => return none
  | (``MtEnv.node, #[_, l, r]) =>
    if let some res ← tryCodeWordsIn extra Δp Δs pc isPers l then return some res
    tryCodeWordsIn extra Δp Δs pc isPers r
  | _ => return none

/-- Find a `codeWord pc word` (or `codeWords base ws` at `pc = base + 4*i`) in `Δp` or `Δs`,
    returning `(word, proof : □ Δp ∗ Δs ⊢ codeWord pc word ∗ (□ Δp ∗ Δs))`. -/
private def findCodeWordForPc? (extra Δp Δs pc : Expr) : TacticM (Option (Expr × Expr)) := do
  -- 1. Direct `codeWord pc' w` match
  let matchCodeWord (_ : String) (p : Expr) : MetaM Bool := do
    match p.consumeMData.getAppFnArgs with
    | (``ProofLib.Arm64.Concurrent.Lib.codeWord, #[_, pc', _]) =>
      withTransparency .reducible <| isDefEq pc pc'
    | _ => return false
  if let some (p, prf) ← borrowPersistentAtom? extra Δp Δs matchCodeWord then
    match p.consumeMData.getAppFnArgs with
    | (``ProofLib.Arm64.Concurrent.Lib.codeWord, #[_, _, w]) => return some (w, prf)
    | _ => pure ()
  -- 2. Try `codeWords base ws` with literal list `ws`
  if let some res ← tryCodeWordsIn extra Δp Δs pc true Δp then return some res
  tryCodeWordsIn extra Δp Δs pc false Δs

/-- Step a single pure AArch64 instruction inside `wpModeStop`, `wpStop`, or `twpStop`.
    When `hevalTerm? = some t`, elaborates `t` as a proof of `evalPureWord? pc word rb = some (pc', rb')`
    (supporting symbolic `CBZ`/`CBNZ`/conditional branches). When `stopBeforeCalls = true`, refuses to
    step `BL`/`BLR` instructions so unbounded `mt_steps` stops cleanly at call boundaries. -/
def mtStepCore (mvarId : MVarId) (keepLater : Bool := false)
    (lcOutName? : Option String := none) (hevalTerm? : Option Term := none)
    (stopBeforeCalls : Bool := false) : TacticM (List MVarId) := mvarId.withContext do
  let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← mvarId.getType)
    | throwError "mt_step: goal is not in `MtEnvsEntails` form (run `mt_start` first)"
  let Q ← instantiateMVars Q
  -- Recognize target WP shape
  let (kind, m?, prog, stop, tid, eMask, pc) ← match Q.getAppFnArgs with
    | (``AtomSep.MtIris.wpModeStop, #[_, m, prog, stop, tid, e, pc]) =>
      pure (`wpModeStop, some m, prog, stop, tid, e, pc)
    | (``AtomSep.MtIris.wpStop, #[_, prog, stop, tid, e, pc]) =>
      pure (`wpStop, none, prog, stop, tid, e, pc)
    | (``AtomSep.MtIris.twpStop, #[_, prog, stop, tid, e, pc]) =>
      pure (`twpStop, none, prog, stop, tid, e, pc)
    | _ => throwError "mt_step: goal `{Q}` is not `wpModeStop`, `wpStop`, or `twpStop`"
  let some (word, hcode) ← findCodeWordForPc? extra Δp Δs pc
    | throwError "mt_step: no matching `codeWord {pc} _` or `codeWords` found in context"
  if stopBeforeCalls then
    let decExpr ← mkAppM ``Arm64.decode #[word]
    let decRed ← whnf decExpr
    match decRed.getAppFnArgs with
    | (``Option.some, #[_, instExpr]) =>
      let instHead := (← whnf instExpr).getAppFn
      if instHead.isConstOf ``Arm64.Instr.bl || instHead.isConstOf ``Arm64.Instr.blr then
        throwError "mt_steps: stopping before call instruction (`BL`/`BLR`)"
    | _ => pure ()
  let some (_, herased) ← borrowPersistentAtom? extra Δp Δs (fun _ p => do
      return p.consumeMData.isAppOf ``AtomSep.MtIris.erasedTrace)
    | throwError "mt_step: `erasedTrace` not found in context"
  let some (regsName, regsP, ΔsRest, hpullR) ← pullEnvBy? extra Δs (fun _ p => do
      match p.consumeMData.getAppFnArgs with
      | (``AtomSep.MtIris.regsOwnAt, #[_, tid', _]) =>
        withTransparency .reducible <| isDefEq tid tid'
      | _ => return false)
    | throwError "mt_step: `regsOwnAt {tid} _` not found in spatial context"
  let (``AtomSep.MtIris.regsOwnAt, #[_, _, rb]) := regsP.consumeMData.getAppFnArgs
    | throwError "mt_step: internal error extracting `regsOwnAt`"
  -- Evaluate `evalPureWord? pc word rb` via explicit proof term or kernel `whnf`
  let evalExpr ← mkAppM ``ProofLib.Arm64.Concurrent.Lib.evalPureWord? #[pc, word, rb]
  let (pc', rb', heval) ← match hevalTerm? with
    | some t =>
      let bv64Ty ← mkAppM ``BitVec #[mkNatLit 64]
      let pc'MV ← mkFreshExprMVar bv64Ty
      let rb'MV ← mkFreshExprMVar (mkConst ``AtomSep.MachineRegs)
      let pairMV ← mkAppM ``Prod.mk #[pc'MV, rb'MV]
      let someMV ← mkAppM ``Option.some #[pairMV]
      let expectedTy ← mkEq evalExpr someMV
      let prf ← elabTerm t (some expectedTy) <|> elabTerm t none
      let prfTy ← instantiateMVars (← inferType prf)
      unless ← isDefEq prfTy expectedTy do
        throwError "mt_step using: term has type `{prfTy}`, expected `evalPureWord? {pc} {word} {rb} = some (pc', rb')`"
      pure (← instantiateMVars pc'MV, ← instantiateMVars rb'MV, prf)
    | none =>
      let evalReduced ← whnf evalExpr
      let (``Option.some, #[_, pairExpr]) := evalReduced.getAppFnArgs
        | throwError "mt_step: `evalPureWord? {pc} {word} {rb}` did not reduce to `some (pc', rb')` (got `{evalReduced}`)"
      let pairExpr ← whnf pairExpr
      let (``Prod.mk, #[_, _, pc', rb']) := pairExpr.getAppFnArgs
        | throwError "mt_step: expected `(pc', rb')`, got `{pairExpr}`"
      pure (pc', rb', ← mkEqRefl evalExpr)
  -- Discharge alignment `pc.toNat % 4 = 0`
  let pcToNat ← mkAppM ``BitVec.toNat #[pc]
  let mod4 ← mkAppM ``HMod.hMod #[pcToNat, mkNatLit 4]
  let alignTy ← mkEq mod4 (mkNatLit 0)
  let alignMVar ← mkFreshExprMVar alignTy
  let alignSolved ← trySolveSideCond alignMVar.mvarId!
  let extraAlignGoals : List MVarId := if alignSolved then [] else [alignMVar.mvarId!]
  let regsNext := mkAppN (mkConst ``AtomSep.MtIris.regsOwnAt) #[extra, tid, rb']
  if kind == `wpStop then
    if keepLater then
      let lem := mkAppN (mkConst ``MtEnvsEntails.step_pure_wpStop_later)
        #[extra, Δp, Δs, ΔsRest, prog, stop, tid, eMask, pc, pc', word, rb, rb',
          hcode, herased, hpullR, alignMVar, heval]
      let gs ← mvarId.apply lem
      return extraAlignGoals ++ gs
    else
      let (Δp', hstripP) ← stripLaterEnv extra Δp
      let (ΔsRest', hstripS) ← stripLaterEnv extra ΔsRest
      match lcOutName? with
      | none =>
        let (Δs', hjoinR) := addLeafClean extra regsName regsNext ΔsRest'
        let lem := mkAppN (mkConst ``MtEnvsEntails.step_pure_wpStop_auto)
          #[extra, Δp, Δp', Δs, ΔsRest, ΔsRest', Δs', prog, stop, tid, eMask, pc, pc', word, rb, rb',
            hcode, herased, hpullR, hstripP, hstripS, hjoinR, alignMVar, heval]
        let gs ← mvarId.apply lem
        return extraAlignGoals ++ gs
      | some lcNm =>
        let lc1 ← mkLc1 extra
        let (Δs1, hjoin1) := addLeafClean extra regsName regsNext ΔsRest'
        let (Δs2, hjoin2) := addLeafClean extra lcNm lc1 Δs1
        let lem := mkAppN (mkConst ``MtEnvsEntails.step_pure_wpStop_with_lc)
          #[extra, Δp, Δp', Δs, ΔsRest, ΔsRest', Δs1, Δs2, prog, stop, tid, eMask, pc, pc', word, rb, rb',
            hcode, herased, hpullR, hstripP, hstripS, hjoin1, hjoin2, alignMVar, heval]
        let gs ← mvarId.apply lem
        return extraAlignGoals ++ gs
  else if kind == `wpModeStop then
    let some m := m? | throwError "mt_step: internal error"
    let (Δs', hjoinR) := addLeafClean extra regsName regsNext ΔsRest
    let lem := mkAppN (mkConst ``MtEnvsEntails.step_pure_wpModeStop)
      #[extra, Δp, Δs, ΔsRest, Δs', m, prog, stop, tid, eMask, pc, pc', word, rb, rb',
        hcode, herased, hpullR, hjoinR, alignMVar, heval]
    let gs ← mvarId.apply lem
    return extraAlignGoals ++ gs
  else
    let (Δs', hjoinR) := addLeafClean extra regsName regsNext ΔsRest
    let lem := mkAppN (mkConst ``MtEnvsEntails.step_pure_twpStop)
      #[extra, Δp, Δs, ΔsRest, Δs', prog, stop, tid, eMask, pc, pc', word, rb, rb',
        hcode, herased, hpullR, hjoinR, alignMVar, heval]
    let gs ← mvarId.apply lem
    return extraAlignGoals ++ gs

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
    | none, some nm =>
      let useNamed ← g'.withContext do
        let some (extra, _, Δs, _) ← parseMtEnvsEntails? (← g'.getType) | return false
        let some (p, _, _) ← pullEnvName? extra Δs nm | return false
        return mtHasTopNamed (← instantiateMVars p)
      if useNamed then
        replaceMainGoal (← mtUnpackNamedCore g' nm none false)
      else
        replaceMainGoal [g']
    | _, _ => replaceMainGoal [g']

  | `(tactic| mt_intro $pats*) => do
    let mut gs := [← getMainGoal]
    for p in pats do
      let mut next := #[]
      for g in gs do
        next := next ++ (← mtIntroOne g p).toArray
      gs := next.toList
    replaceMainGoal gs

  | `(tactic| mt_frame $[ [ $ids,* ] ]?) => do
    let onlyNames? := ids.map fun arr => arr.getElems.map (·.getId.toString)
    replaceMainGoal (← mtFrameCore (← getMainGoal) onlyNames?)

  | `(tactic| mt_exact $id:ident) => do
    let mvarId ← mtStripGoalNamed (← getMainGoal)
    mvarId.withContext do
      let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← mvarId.getType)
        | throwError "mt_exact: goal is not in `MtEnvsEntails` form"
      let nm := id.getId.toString
      if let some (p, rem, hpull) ← pullEnvName? extra Δp nm then
        let rflPrf ← mkEntailsRfl extra p
        let _ ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.exact_pers)
          #[extra, Δp, rem, Δs, p, Q, hpull, rflPrf])
        replaceMainGoal []
      else if let some (p, rem, hpull) ← pullEnvName? extra Δs nm then
        let rflPrf ← mkEntailsRfl extra p
        let _ ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.exact_spatial)
          #[extra, Δp, Δs, rem, p, Q, hpull, rflPrf])
        replaceMainGoal []
      else
        throwError "mt_exact: hypothesis `{nm}` not found"

  | `(tactic| mt_pure) => do
    let mvarId ← mtStripGoalNamed (← getMainGoal)
    mvarId.withContext do
      let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← mvarId.getType)
        | throwError "mt_pure: goal is not in `MtEnvsEntails` form"
      let some φ := isPure? (← instantiateMVars Q)
        | throwError "mt_pure: goal `{Q}` is not pure `⌜φ⌝`"
      let gs ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.pure_intro) #[extra, Δp, Δs, φ])
      replaceMainGoal gs

  | `(tactic| mt_pure $h:ident as $hp:ident) => do
    let pat ← `(mtPat| %$hp:ident)
    replaceMainGoal (← mtCasesCore (← getMainGoal) h.getId.toString pat)

  | `(tactic| mt_exists $ts,*) => do
    let mut g ← getMainGoal
    for t in ts.getElems do
      g ← mtStripGoalNamed g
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

  | `(tactic| mt_split) => do
    let mvarId ← mtStripGoalNamed (← getMainGoal)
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
          throwError "mt_split: use `mt_splitl [...]` or `mt_splitr [...]` for `∗` goals"
      else
        throwError "mt_split: goal `{Q}` is neither `∧` nor pure-guarded `∗`"

  | `(tactic| mt_splitl [ $ids,* ]) => do
    let mvarId ← mtStripGoalNamed (← getMainGoal)
    mvarId.withContext do
      let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← mvarId.getType)
        | throwError "mt_splitl: goal is not in `MtEnvsEntails` form"
      let some (q1, q2) := isSep? (← instantiateMVars Q)
        | throwError "mt_splitl: goal `{Q}` is not a separating conjunction `∗`"
      let leftNames := ids.getElems.map (·.getId.toString)
      let (e1, e2, hsplit) ← splitEnvBy extra Δs (fun n => leftNames.contains n)
      replaceMainGoal (← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.split_sep)
        #[extra, Δp, Δs, e1, e2, q1, q2, hsplit]))

  | `(tactic| mt_splitr [ $ids,* ]) => do
    let mvarId ← mtStripGoalNamed (← getMainGoal)
    mvarId.withContext do
      let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← mvarId.getType)
        | throwError "mt_splitr: goal is not in `MtEnvsEntails` form"
      let some (q1, q2) := isSep? (← instantiateMVars Q)
        | throwError "mt_splitr: goal `{Q}` is not a separating conjunction `∗`"
      let rightNames := ids.getElems.map (·.getId.toString)
      let (e1, e2, hsplit) ← splitEnvBy extra Δs (fun n => !rightNames.contains n)
      replaceMainGoal (← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.split_sep)
        #[extra, Δp, Δs, e1, e2, q1, q2, hsplit]))

  | `(tactic| mt_cases $h:ident as $pat:mtPat) => do
    replaceMainGoal (← mtCasesCore (← getMainGoal) h.getId.toString pat)

  | `(tactic| mt_cases $h:ident with $pfx:str) => do
    replaceMainGoal (← mtUnpackNamedCore (← getMainGoal) h.getId.toString (some pfx.getString) true)

  | `(tactic| mt_cases $h:ident) => do
    replaceMainGoal (← mtUnpackNamedCore (← getMainGoal) h.getId.toString none true)

  | `(tactic| mt_mod $h:ident $[using $lc]? $[as $out]?) => do
    let hNm := h.getId.toString
    let outNm := match out with | some id => id.getId.toString | none => hNm
    let lcNm? := lc.map (·.getId.toString)
    replaceMainGoal (← mtModCore (← getMainGoal) hNm outNm lcNm?)

  | `(tactic| mt_modintro) => do
    let mvarId ← mtStripGoalNamed (← getMainGoal)
    mvarId.withContext do
      let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← mvarId.getType)
        | throwError "mt_modintro: goal is not in `MtEnvsEntails` form"
      let Q ← instantiateMVars Q
      if let some qInner := isBupd? Q then
        replaceMainGoal (← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.modintro_bupd)
          #[extra, Δp, Δs, qInner]))
      else if let some (e1, e2, qInner) := isFupd? Q then
        if ← isDefEq e1 e2 then
          replaceMainGoal (← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.modintro_fupd)
            #[extra, Δp, Δs, e1, qInner]))
        else
          throwError "mt_modintro: masks `{e1}` and `{e2}` differ; cannot introduce mask-changing fupd"
      else if let some qInner := isBox? Q then
        replaceMainGoal (← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.modintro_pers)
          #[extra, Δp, Δs, qInner]))
      else if (isLater? Q).isSome then
        replaceMainGoal (← mtNextCore mvarId)
      else if let some qInner := isExcept0? Q then
        replaceMainGoal (← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.modintro_except0)
          #[extra, Δp, Δs, qInner]))
      else
        throwError "mt_modintro: goal `{Q}` is not bupd, same-mask fupd, `□`, `▷`, or `◇`"

  | `(tactic| mt_inv $hInv:ident $[using $lc]? as $hI:ident $[, $hClose]?) => do
    replaceMainGoal (← mtInvCore (← getMainGoal) hInv.getId.toString hI.getId.toString
      (hClose.map (·.getId.toString)) (lc.map (·.getId.toString)))

  | `(tactic| mt_inv $hInv:ident $[using $lc]? as * $[, $hClose]?) => do
    let bodyTmp := "__mt_inv_body"
    let gs ← mtInvCore (← getMainGoal) hInv.getId.toString bodyTmp
      (hClose.map (·.getId.toString)) (lc.map (·.getId.toString))
    let mut out : List MVarId := []
    for g in gs do
      let hasBody ← g.withContext do
        let some (extra, _, Δs, _) ← parseMtEnvsEntails? (← g.getType) | return false
        return (← pullEnvName? extra Δs bodyTmp).isSome
      if hasBody then
        out := out ++ (← mtUnpackNamedCore g bodyTmp none true)
      else
        out := out ++ [g]
    replaceMainGoal out

  | `(tactic| mt_loeb as $ih:ident) => do
    let mvarId ← getMainGoal
    mvarId.withContext do
      let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← mvarId.getType)
        | throwError "mt_loeb: goal is not in `MtEnvsEntails` form"
      let ihNm := ih.getId.toString
      if Δs.isAppOfArity ``MtEnv.empty 1 then
        let laterQ ← mkAppM ``Iris.BI.BIBase.later #[Q]
        let (Δp', hjoin) := addLeafClean extra ihNm laterQ Δp
        let lem := mkAppN (mkConst ``MtEnvsEntails.loeb_emp) #[extra, Δp, Δp', Q, hjoin]
        replaceMainGoal (← mvarId.apply lem)
      else
        let sInterp := mkAppN (mkConst ``MtEnv.interp) #[extra, Δs]
        let wandQ ← mkAppM ``Iris.BI.BIBase.wand #[sInterp, Q]
        let laterWand ← mkAppM ``Iris.BI.BIBase.later #[wandQ]
        let (Δp', hjoin) := addLeafClean extra ihNm laterWand Δp
        let lem := mkAppN (mkConst ``MtEnvsEntails.loeb) #[extra, Δp, Δp', Δs, Q, hjoin]
        replaceMainGoal (← mvarId.apply lem)

  | `(tactic| mt_next) => do
    replaceMainGoal (← mtNextCore (← getMainGoal))

  | `(tactic| mt_apply $t:term) => do
    let mvarId ← getMainGoal
    mvarId.withContext do
      let some (extra, Δp, Δs, Q) ← parseMtEnvsEntails? (← mvarId.getType)
        | throwError "mt_apply: goal is not in `MtEnvsEntails` form"
      -- 1. Check if `t` is an IPM hypothesis name in `Δp` or `Δs`
      if t.raw.isIdent then
        let nm := t.raw.getId.toString
        if let some (p, rem, hpull) ← pullEnvName? extra Δs nm then
          if let some (a, b) := isWand? (← instantiateMVars p) then
            if ← atomsMatch b Q then
              let lem := mkAppN (mkConst ``MtEnvsEntails.apply_wand_spatial)
                #[extra, Δp, Δs, rem, a, Q, hpull]
              replaceMainGoal (← mvarId.apply lem)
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
              let lem := mkAppN (mkConst ``MtEnvsEntails.apply_wand_pers)
                #[extra, Δp, rem, Δs, a, Q, hpull]
              replaceMainGoal (← mvarId.apply lem)
              return
          else if ← atomsMatch p Q then
            let rflPrf ← mkEntailsRfl extra p
            let _ ← mvarId.apply (mkAppN (mkConst ``MtEnvsEntails.exact_pers)
              #[extra, Δp, rem, Δs, p, Q, hpull, rflPrf])
            replaceMainGoal []
            return
      -- 2. Otherwise elaborate `t` as a Lean theorem `P ⊢ Q`
      let propTy := mkApp (mkConst ``AtomSep.MtIris.MtIPropFor) extra
      let pMVar ← mkFreshExprMVar propTy
      let expectedTy ← mkAppM ``Iris.BI.BIBase.Entails #[pMVar, Q]
      let prf ← elabTerm t (some expectedTy) <|> elabTerm t none
      let prfTy ← instantiateMVars (← inferType prf)
      match prfTy.consumeMData.getAppFnArgs with
      | (``Iris.BI.BIBase.Entails, #[_, _, p, q']) =>
        if ← isDefEq q' Q then
          let lem := mkAppN (mkConst ``MtEnvsEntails.apply_entails) #[extra, Δp, Δs, p, Q, prf]
          replaceMainGoal (← mvarId.apply lem)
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

  | `(tactic| mt_step $[using $ev]? $[with $lc]?) => do
    replaceMainGoal (← mtStepCore (← getMainGoal) false (lc.map (·.getId.toString)) ev false)

  | `(tactic| mt_step_later $[using $ev]?) => do
    replaceMainGoal (← mtStepCore (← getMainGoal) true none ev false)

  | `(tactic| mt_steps $n:num) => do
    let count := n.getNat
    let mut gs := [← getMainGoal]
    for _ in List.range count do
      match gs with
      | g :: rest =>
        let next ← mtStepCore g false none none false
        gs := next ++ rest
      | [] => throwError "mt_steps {count}: no goals remaining"
    replaceMainGoal gs

  | `(tactic| mt_steps) => do
    let mut g ← getMainGoal
    let mut stepped := false
    for _ in List.range 64 do
      let saved ← saveState
      try
        let gs ← mtStepCore g false none none true
        match gs with
        | [g'] =>
          g := g'
          stepped := true
        | _ =>
          restoreState saved
          break
      catch _ =>
        restoreState saved
        break
    unless stepped do
      throwError "mt_steps: could not take any pure AArch64 step from current goal"
    replaceMainGoal [g]

end ProofLib.Arm64.Concurrent.Lib.Ipm.Meta

end

/-! ## 6. Private End-to-End Smoke Tests -/

section SmokeTests

local stepindex Nat

open _root_.Arm64 _root_.Arm64.Process AsmCore
open AtomSep.MtIris
open AtomSep (MachineRegs)
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm
open Iris Iris.BI

-- 1. Core BI proof mode: `mt_start`, `mt_intro`, `mt_cases`, `mt_splitl`, `mt_frame`, `mt_pure`, `mt_exists`, `mt_exact`
private example {Extra : Nat → Iris.GFunctor} (P Q R : MtIPropFor Extra) :
    iprop(emp) ⊢ iprop(□ P -∗ (Q ∗ R) -∗ (P -∗ Q -∗ ∃ n : Nat, ⌜n = 42⌝ ∗ R ∗ P) -∗
      ∃ n : Nat, ⌜n = 42⌝ ∗ R ∗ P) := by
  mt_start
  mt_intro #hP ⟨hQ, hR⟩ hW
  mt_specialize hW with hP hQ
  mt_cases hW as ⟨%n, ⟨%hn, ⟨hR2, hP2⟩⟩⟩
  mt_exists n
  mt_split
  · mt_pure; exact hn
  · mt_splitl [hR2]
    · mt_exact hR2
    · mt_frame

-- 2. Modality elimination: `|==>` and `|={E,E}=>` into `wpModeStop` and mask-changing `|={E1,E2}=>` into `wpOneStepModeStop`
private example {Extra : Nat → Iris.GFunctor} {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset} {pc : BitVec 64}
    (P Q : MtIPropFor Extra) :
    iprop((|==> P) ∗ (|={E, E}=> Q) ∗ (P -∗ Q -∗ wpModeStop m prog stop tid E pc)) ⊢
      wpModeStop m prog stop tid E pc := by
  mt_start as ⟨hB, ⟨hF, hK⟩⟩
  mt_mod hB as hP
  mt_mod hF as hQ
  mt_specialize hK with hP hQ
  mt_exact hK

private example {Extra : Nat → Iris.GFunctor} {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {E1 E2 : CoPset} {pc : BitVec 64}
    (P : MtIPropFor Extra) (Post : ThreadNextU → MtIPropFor Extra) :
    iprop((|={E1, E2}=> P) ∗
      (P -∗ wpOneStepModeStop m prog stop W tid E2 pc (fun tn => iprop(|={E2, E1}=> Post tn)))) ⊢
      wpOneStepModeStop m prog stop W tid E1 pc Post := by
  mt_start as ⟨hOpen, hK⟩
  mt_mod hOpen as hP
  mt_specialize hK with hP
  mt_exact hK

-- 3. `mt_inv` on `wpOneStepModeStop` (both timeless and `£ 1`-assisted non-timeless!)
private example {Extra : Nat → Iris.GFunctor} {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {N E : CoPset} {pc : BitVec 64}
    (hsub : N ⊆ E) (addr : BitVec 64) (v : BitVec 32)
    (Post : ThreadNextU → MtIPropFor Extra) :
    iprop(inv N (ptsTo32 addr (.own 1) v) ∗
      (ptsTo32 addr (.own 1) v -∗
        wpOneStepModeStop m prog stop W tid (E \ N) pc
          (fun tn => iprop(ptsTo32 addr (.own 1) v ∗ Post tn)))) ⊢
      wpOneStepModeStop m prog stop W tid E pc Post := by
  mt_start as ⟨#hInv, hK⟩
  mt_inv hInv as hPt
  mt_specialize hK with hPt
  mt_apply (wpOneStepModeStop_mono (fun _ _ _ => .rfl) (fun _ => AtomSep.MtIris.fupd_intro))
  mt_exact hK

private example {Extra : Nat → Iris.GFunctor} {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {W : WpCarrier Extra}
    {tid : Tid} {N E : CoPset} {pc : BitVec 64}
    (hsub : N ⊆ E) (I : MtIPropFor Extra)
    (Post : ThreadNextU → MtIPropFor Extra) :
    iprop(inv N I ∗ (£ 1 : MtIPropFor Extra) ∗
      (I -∗ wpOneStepModeStop m prog stop W tid (E \ N) pc
        (fun tn => iprop(|={E \ N, E \ N}=> (I ∗ Post tn))))) ⊢
      wpOneStepModeStop m prog stop W tid E pc Post := by
  mt_start as ⟨#hInv, ⟨hLc, hK⟩⟩
  mt_inv hInv using hLc as hI
  mt_specialize hK with hI
  mt_exact hK

-- 4. `mt_mod` spending `£ 1` to strip `▷ P` inside `wpStop`
private example {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset} {pc : BitVec 64}
    (P : MtIPropFor Extra) :
    iprop((£ 1 : MtIPropFor Extra) ∗ ▷ P ∗ (P -∗ wpStop prog stop tid E pc)) ⊢
      wpStop prog stop tid E pc := by
  mt_start as ⟨hLc, ⟨hLater, hK⟩⟩
  mt_mod hLater using hLc as hP
  mt_specialize hK with hP
  mt_exact hK

-- 5. `mt_loeb` + `mt_step_later` + `mt_next` + `mt_steps` on a real AArch64 pure instruction loop!
-- `0x14000000` is `B #0` (branch to self: infinite pure loop), `0xd503201f` is `NOP`, `0x17ffffff` is `B #-4`.
private example {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    (rb : MachineRegs) :
    iprop(codeWords (Extra := Extra) 0x1000#64 [0xd503201f#32, 0x17ffffff#32] ∗
      erasedTrace ∗ regsOwnAt tid rb) ⊢
      wpStop prog stop tid E 0x1000#64 := by
  mt_start as ⟨#hCode, ⟨#hErased, hRegs⟩⟩
  mt_loeb as IH
  mt_step_later
  mt_next
  mt_intro hRegs _
  mt_step
  mt_apply IH
  mt_exact hRegs

-- 6. Multi-instruction straight-line `mt_steps` (`NOP; MOVZ W0, #42` -> `x0 = 42`)
private example {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    (rb : MachineRegs) :
    iprop(codeWords (Extra := Extra) 0x2000#64 [0xd503201f#32, 0x52800540#32] ∗ erasedTrace ∗
      regsOwnAt tid rb ∗
      (regsOwnAt tid { rb with x0 := 42#64 } -∗ wpStop prog stop tid E 0x2008#64)) ⊢
      wpStop prog stop tid E 0x2000#64 := by
  mt_start as ⟨#hCode, ⟨#hErased, ⟨hRegs, hK⟩⟩⟩
  mt_steps
  mt_specialize hK with hRegs
  mt_exact hK

-- 7. `mt_inv` directly on `|={⊤, ⊤}=> Q` (exercises `SDiff.sdiff` mask difference + closing wand)
private example {Extra : Nat → Iris.GFunctor} {N : CoPset} (hsub : N ⊆ (⊤ : CoPset))
    (addr : BitVec 64) (v : BitVec 32) :
    iprop(inv (Extra := Extra) N (ptsTo32 addr (.own 1) v)) ⊢
      iprop(|={(⊤ : CoPset), (⊤ : CoPset)}=> emp) := by
  mt_start as #hInv
  mt_inv hInv as hPt, hClose
  mt_specialize hClose with hPt
  mt_mod hClose
  mt_modintro
  mt_frame

-- 8. Bounded `mt_steps 1` + unbounded `mt_steps` stopping before `BL` (`0x94000010#32`)
private example {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    (rb : MachineRegs) :
    iprop(codeWords (Extra := Extra) 0x3000#64 [0xd503201f#32, 0x94000010#32] ∗ erasedTrace ∗
      regsOwnAt tid rb ∗
      (regsOwnAt tid rb -∗ wpStop prog stop tid E 0x3004#64)) ⊢
      wpStop prog stop tid E 0x3000#64 := by
  mt_start as ⟨#hCode, ⟨#hErased, ⟨hRegs, hK⟩⟩⟩
  mt_steps
  mt_specialize hK with hRegs
  mt_exact hK

private example {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    (rb : MachineRegs) :
    iprop(codeWords (Extra := Extra) 0x3000#64 [0xd503201f#32, 0x52800540#32] ∗ erasedTrace ∗
      regsOwnAt tid rb ∗
      (regsOwnAt tid rb -∗ wpStop prog stop tid E 0x3004#64)) ⊢
      wpStop prog stop tid E 0x3000#64 := by
  mt_start as ⟨#hCode, ⟨#hErased, ⟨hRegs, hK⟩⟩⟩
  mt_steps 1
  mt_specialize hK with hRegs
  mt_exact hK

-- 9. `mt_step using heval` on symbolic `CBZ X0, +8` (`0xb4000040#32`)
private example {Extra : Nat → Iris.GFunctor} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset}
    (rb : MachineRegs) (hx0 : rb.x0 = 0#64) :
    iprop(codeWord (Extra := Extra) 0x4000#64 0xb4000040#32 ∗ erasedTrace ∗
      regsOwnAt tid rb ∗
      (regsOwnAt tid rb -∗ wpStop prog stop tid E 0x4008#64)) ⊢
      wpStop prog stop tid E 0x4000#64 := by
  have heval : evalPureWord? 0x4000#64 0xb4000040#32 rb = some (0x4008#64, rb) := by
    simp [evalPureWord?, Arm64.decode, isPureRegInstr, AtomSep.evalPureInstr?,
      MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
      RegWidth.ofBool, Reg.fromZRBits, hx0]
  mt_start as ⟨#hCode, ⟨#hErased, ⟨hRegs, hK⟩⟩⟩
  mt_step using heval
  mt_specialize hK with hRegs
  mt_exact hK

end SmokeTests


