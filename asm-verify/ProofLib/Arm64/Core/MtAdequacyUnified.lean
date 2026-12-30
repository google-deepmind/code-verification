/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.MtWpUnified
public import ProofLib.Core.ModelCore
public import Arm64.Trusted.Process
import ProofLib.Core.Effects.TheoryCore
import ProofLib.Arm64.Process.MtPhysMem
import ProofLib.Arm64.Core.Model
import Iris.BI.DerivedLaws
import Iris.Instances.UPred.Instance

/-!
# Unified Iris-ARM64 Adequacy Theorems (`ProofLib.Core.MtAdequacyUnified`)

- **Layer / Role**: Internal unified Iris adequacy (`ProofLib:Core`, untrusted, zero Iris in TCB).
- **Purpose**: Bridges the unified mode-parameterized Iris-ARM64 program logic
  (`ProofLib.Core.MtWpUnified`, polymorphic over user-extensible cameras
  `{Extra : Nat → Iris.GFunctor}`) down to the trusted AArch64 operational semantics
  (`Arm64.Trusted.Process`):
  1. **Unified Initial Resource Builder** (`initMtResUDq`, `initMtResU`, `initSingleResU`,
     `initMtResU_validN`, `ownM_initMtResU_entails`).
  2. **Theorem 4.1 — Single-Threaded Total-Correctness Adequacy**:
     `single_twpStop_adequacy_mt`, `single_twpStop_adequacy`, `single_twpStop_adequacy_frac`,
     `single_twp_outcome_adequacy` (`ProcessRunsToOutcome`), `single_twp_processRunsTo_adequacy`
     (`ProcessRunsTo`), `single_twp_elfRunsToOutcome_adequacy` (`ElfRunsToOutcome`), and
     `single_twp_elfRunsTo_adequacy` (`ElfRunsTo`), proved at constant step-index `n = 1` via
     `twpStop_ind` and `fupd_elim_holds`.
  3. **Theorem 4.2 — Multi-Threaded Partial-Correctness Adequacy with `£ 1` Later Credits**:
     `mt_wpGen_adequacy_outcome`, `mt_wp_adequacy_outcome` (`ProcessPartialRunsToOutcome`),
     `mt_wp_adequacy_processPartialRunsTo` (`ProcessPartialRunsTo`),
     `mt_wp_adequacy_elfPartialRunsToOutcome` (`ElfPartialRunsToOutcome`), and
     `mt_wp_adequacy_elfPartialRunsTo` (`ElfPartialRunsTo`), minting `£ 1` per runnable step
     via `ownLc_alloc` while maintaining slack `m - lc ≥ 2 * remaining + 3`.
  4. **Theorem 4.3 — Entry-Point / Function-Level Adequacy**:
     `entryCallStop` and `entryCallOk_adequacy` (`Arm64.Process.EntryCallOk`).
  5. **Theorem 4.4 — Function-Level Constant-Time Adequacy**:
     `single_twpStop_stepsTrace_spec` and `entryCallCt_adequacy` (`Arm64.Process.EntryCallCt`).
  6. **Theorem 4.5a — Whole-ELF Observational Syscall-Trace Equivalence Adequacy**:
     `syscallEquiv_adequacy` (`Arm64.Process.ElfSyscallEquiv`).
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep.MtIris

open AsmCore AsmCore.Process Arm64 Arm64.Process
open Iris Iris.OFE Iris.ORA Iris.BI

private theorem execStatus_beq_running : (ExecStatus.Running == ExecStatus.Running) = true := rfl

theorem loadState_fpcr_u {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : Arm64.State}
    (hload : img.loadState inputs cpu = .ok s0) :
    s0.fpcr = 0#32 :=
  AtomSep.loadState_fpcr hload

theorem loadState_fpcr_of_eq_u {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile}
    {s_load s : Arm64.State}
    (hload : img.loadState inputs cpu = .ok s_load)
    (hfpcr : s.fpcr = s_load.fpcr) :
    s.fpcr = 0#32 := by
  rw [hfpcr, AtomSep.loadState_fpcr hload]

theorem loadState_pendingMovprfx_u {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : Arm64.State}
    (hload : img.loadState inputs cpu = .ok s0) :
    s0.sve.pendingMovprfx = none :=
  AtomSep.loadState_pendingMovprfx hload

theorem loadState_pendingMovprfx_of_eq_u {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile}
    {s_load s : Arm64.State}
    (hload : img.loadState inputs cpu = .ok s_load)
    (hmov : s.sve.pendingMovprfx = s_load.sve.pendingMovprfx) :
    s.sve.pendingMovprfx = none := by
  rw [hmov, AtomSep.loadState_pendingMovprfx hload]

/-! ## 0. Small Reusable BI Rearrangement Helpers -/

private theorem sep_re_init6 {Extra : Nat → Iris.GFunctor}
    (A1 F1 A2 F2 A3 F3 : MtIPropFor Extra) :
    iprop((A1 ∗ F1) ∗ ((A2 ∗ F2) ∗ (A3 ∗ F3))) ⊢
      iprop(A1 ∗ A2 ∗ A3 ∗ F2 ∗ F1 ∗ F3) := by
  calc iprop((A1 ∗ F1) ∗ ((A2 ∗ F2) ∗ (A3 ∗ F3)))
      ⊢ iprop(A1 ∗ (F1 ∗ ((A2 ∗ F2) ∗ (A3 ∗ F3)))) := Iris.BI.sep_assoc.mp
    _ ⊢ iprop(A1 ∗ (((A2 ∗ F2) ∗ (A3 ∗ F3)) ∗ F1)) := Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp
    _ ⊢ iprop(A1 ∗ ((A2 ∗ F2) ∗ ((A3 ∗ F3) ∗ F1))) := Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp
    _ ⊢ iprop(A1 ∗ (A2 ∗ (F2 ∗ ((A3 ∗ F3) ∗ F1)))) := Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp
    _ ⊢ iprop(A1 ∗ (A2 ∗ (((A3 ∗ F3) ∗ F1) ∗ F2))) :=
          Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp)
    _ ⊢ iprop(A1 ∗ (A2 ∗ ((A3 ∗ F3) ∗ (F1 ∗ F2)))) :=
          Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp)
    _ ⊢ iprop(A1 ∗ (A2 ∗ (A3 ∗ (F3 ∗ (F1 ∗ F2))))) :=
          Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp)
    _ ⊢ iprop(A1 ∗ (A2 ∗ (A3 ∗ ((F1 ∗ F2) ∗ F3)))) :=
          Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp))
    _ ⊢ iprop(A1 ∗ (A2 ∗ (A3 ∗ ((F2 ∗ F1) ∗ F3)))) :=
          Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
            (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl)))
    _ ⊢ iprop(A1 ∗ (A2 ∗ (A3 ∗ (F2 ∗ (F1 ∗ F3))))) :=
          Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp))

private theorem sep_re_l6_to_r5 {Extra : Nat → Iris.GFunctor}
    (W A B C S F : MtIPropFor Extra) :
    iprop(((((W ∗ A) ∗ B) ∗ C) ∗ S) ∗ F) ⊢
      iprop(A ∗ B ∗ C ∗ (W ∗ S) ∗ F) := by
  calc iprop(((((W ∗ A) ∗ B) ∗ C) ∗ S) ∗ F)
      ⊢ iprop(((((A ∗ W) ∗ B) ∗ C) ∗ S) ∗ F) :=
        Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono
          Iris.BI.sep_comm.mp .rfl) .rfl) .rfl) .rfl
    _ ⊢ iprop((((A ∗ (W ∗ B)) ∗ C) ∗ S) ∗ F) :=
        Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl) .rfl) .rfl
    _ ⊢ iprop((((A ∗ (B ∗ W)) ∗ C) ∗ S) ∗ F) :=
        Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp) .rfl) .rfl) .rfl
    _ ⊢ iprop(((A ∗ ((B ∗ W) ∗ C)) ∗ S) ∗ F) :=
        Iris.BI.sep_mono (Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl) .rfl
    _ ⊢ iprop(((A ∗ (B ∗ (W ∗ C))) ∗ S) ∗ F) :=
        Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp) .rfl) .rfl
    _ ⊢ iprop(((A ∗ (B ∗ (C ∗ W))) ∗ S) ∗ F) :=
        Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp)) .rfl) .rfl
    _ ⊢ iprop((A ∗ ((B ∗ (C ∗ W)) ∗ S)) ∗ F) :=
        Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl
    _ ⊢ iprop((A ∗ (B ∗ ((C ∗ W) ∗ S))) ∗ F) :=
        Iris.BI.sep_mono (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp) .rfl
    _ ⊢ iprop((A ∗ (B ∗ (C ∗ (W ∗ S)))) ∗ F) :=
        Iris.BI.sep_mono (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp)) .rfl
    _ ⊢ iprop(A ∗ ((B ∗ (C ∗ (W ∗ S))) ∗ F)) := Iris.BI.sep_assoc.mp
    _ ⊢ iprop(A ∗ (B ∗ ((C ∗ (W ∗ S)) ∗ F))) := Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp
    _ ⊢ iprop(A ∗ (B ∗ (C ∗ ((W ∗ S) ∗ F)))) :=
        Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp)

private theorem sep_re_r5_to_l6 {Extra : Nat → Iris.GFunctor}
    (A B C W S F : MtIPropFor Extra) :
    iprop(A ∗ B ∗ C ∗ (W ∗ S) ∗ F) ⊢
      iprop(((((W ∗ A) ∗ B) ∗ C) ∗ S) ∗ F) := by
  calc iprop(A ∗ (B ∗ (C ∗ ((W ∗ S) ∗ F))))
      ⊢ iprop(A ∗ (B ∗ ((C ∗ (W ∗ S)) ∗ F))) :=
        Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr)
    _ ⊢ iprop(A ∗ ((B ∗ (C ∗ (W ∗ S))) ∗ F)) :=
        Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr
    _ ⊢ iprop((A ∗ (B ∗ (C ∗ (W ∗ S)))) ∗ F) := Iris.BI.sep_assoc.mpr
    _ ⊢ iprop((A ∗ (B ∗ ((C ∗ W) ∗ S))) ∗ F) :=
        Iris.BI.sep_mono (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr)) .rfl
    _ ⊢ iprop((A ∗ (B ∗ ((W ∗ C) ∗ S))) ∗ F) :=
        Iris.BI.sep_mono (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl))) .rfl
    _ ⊢ iprop((A ∗ ((B ∗ (W ∗ C)) ∗ S)) ∗ F) :=
        Iris.BI.sep_mono (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr) .rfl
    _ ⊢ iprop((A ∗ (((B ∗ W) ∗ C) ∗ S)) ∗ F) :=
        Iris.BI.sep_mono (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono Iris.BI.sep_assoc.mpr .rfl)) .rfl
    _ ⊢ iprop((A ∗ (((W ∗ B) ∗ C) ∗ S)) ∗ F) :=
        Iris.BI.sep_mono (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl) .rfl)) .rfl
    _ ⊢ iprop(((A ∗ ((W ∗ B) ∗ C)) ∗ S) ∗ F) :=
        Iris.BI.sep_mono Iris.BI.sep_assoc.mpr .rfl
    _ ⊢ iprop((((A ∗ (W ∗ B)) ∗ C) ∗ S) ∗ F) :=
        Iris.BI.sep_mono (Iris.BI.sep_mono Iris.BI.sep_assoc.mpr .rfl) .rfl
    _ ⊢ iprop(((((A ∗ W) ∗ B) ∗ C) ∗ S) ∗ F) :=
        Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono Iris.BI.sep_assoc.mpr .rfl) .rfl) .rfl
    _ ⊢ iprop(((((W ∗ A) ∗ B) ∗ C) ∗ S) ∗ F) :=
        Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl) .rfl) .rfl) .rfl

private theorem sep_re_init_single {Extra : Nat → Iris.GFunctor}
    (A1 A2 A3 U K R : MtIPropFor Extra) :
    iprop(A1 ∗ A2 ∗ A3 ∗ (U ∗ K) ∗ R) ⊢
      iprop((U ∗ R) ∗ ((A1 ∗ A2 ∗ A3) ∗ K)) := by
  calc iprop(A1 ∗ (A2 ∗ (A3 ∗ ((U ∗ K) ∗ R))))
      ⊢ iprop(A1 ∗ (A2 ∗ (A3 ∗ (U ∗ (K ∗ R))))) :=
        Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp))
    _ ⊢ iprop(A1 ∗ (A2 ∗ (A3 ∗ (U ∗ (R ∗ K))))) :=
        Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp)))
    _ ⊢ iprop(A1 ∗ (A2 ∗ (A3 ∗ ((U ∗ R) ∗ K)))) :=
        Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr))
    _ ⊢ iprop((A1 ∗ A2) ∗ (A3 ∗ ((U ∗ R) ∗ K))) := Iris.BI.sep_assoc.mpr
    _ ⊢ iprop(((A1 ∗ A2) ∗ A3) ∗ ((U ∗ R) ∗ K)) := Iris.BI.sep_assoc.mpr
    _ ⊢ iprop((A1 ∗ (A2 ∗ A3)) ∗ ((U ∗ R) ∗ K)) := Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl
    _ ⊢ iprop(((U ∗ R) ∗ K) ∗ (A1 ∗ (A2 ∗ A3))) := Iris.BI.sep_comm.mp
    _ ⊢ iprop((U ∗ R) ∗ (K ∗ (A1 ∗ (A2 ∗ A3)))) := Iris.BI.sep_assoc.mp
    _ ⊢ iprop((U ∗ R) ∗ ((A1 ∗ (A2 ∗ A3)) ∗ K)) := Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp

private theorem sep_or_pull3 {Extra : Nat → Iris.GFunctor}
    (W E L B C F : MtIPropFor Extra) :
    iprop(W ∗ E ∗ L ∗ (B ∨ C) ∗ F) ⊢
      iprop(B ∨ (W ∗ E ∗ L ∗ C ∗ F)) := by
  have hdist : ∀ A P Q R : MtIPropFor Extra,
      iprop(A ∗ ((P ∨ Q) ∗ R)) ⊢ iprop(P ∨ (A ∗ (Q ∗ R))) := fun _ _ _ _ => by
    refine (Iris.BI.sep_mono .rfl Iris.BI.sep_or_right.mp).trans ?_
    refine Iris.BI.sep_or_left.mp.trans ?_
    exact Iris.BI.or_mono (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_left) .rfl
  calc iprop(W ∗ (E ∗ (L ∗ ((B ∨ C) ∗ F))))
      ⊢ iprop((W ∗ E) ∗ (L ∗ ((B ∨ C) ∗ F))) := Iris.BI.sep_assoc.mpr
    _ ⊢ iprop(((W ∗ E) ∗ L) ∗ ((B ∨ C) ∗ F)) := Iris.BI.sep_assoc.mpr
    _ ⊢ iprop(B ∨ (((W ∗ E) ∗ L) ∗ (C ∗ F))) := hdist _ _ _ _
    _ ⊢ iprop(B ∨ ((W ∗ E) ∗ (L ∗ (C ∗ F)))) := Iris.BI.or_mono .rfl Iris.BI.sep_assoc.mp
    _ ⊢ iprop(B ∨ (W ∗ (E ∗ (L ∗ (C ∗ F))))) := Iris.BI.or_mono .rfl Iris.BI.sep_assoc.mp

private theorem sep_feed_lc {Extra : Nat → Iris.GFunctor}
    (Q W E L C R : MtIPropFor Extra) :
    iprop((C -∗ Q) ∗ (W ∗ E ∗ (L ∗ C) ∗ R)) ⊢
      iprop(W ∗ E ∗ L ∗ Q ∗ R) := by
  calc iprop((C -∗ Q) ∗ (W ∗ (E ∗ ((L ∗ C) ∗ R))))
      ⊢ iprop((C -∗ Q) ∗ (W ∗ (E ∗ (L ∗ (C ∗ R))))) :=
        Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp))
    _ ⊢ iprop((C -∗ Q) ∗ ((W ∗ E) ∗ (L ∗ (C ∗ R)))) :=
        Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr
    _ ⊢ iprop((C -∗ Q) ∗ (((W ∗ E) ∗ L) ∗ (C ∗ R))) :=
        Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr
    _ ⊢ iprop((((W ∗ E) ∗ L) ∗ (C ∗ R)) ∗ (C -∗ Q)) := Iris.BI.sep_comm.mp
    _ ⊢ iprop(((W ∗ E) ∗ L) ∗ ((C ∗ R) ∗ (C -∗ Q))) := Iris.BI.sep_assoc.mp
    _ ⊢ iprop(((W ∗ E) ∗ L) ∗ ((C -∗ Q) ∗ (C ∗ R))) := Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp
    _ ⊢ iprop(((W ∗ E) ∗ L) ∗ (((C -∗ Q) ∗ C) ∗ R)) := Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr
    _ ⊢ iprop(((W ∗ E) ∗ L) ∗ (Q ∗ R)) :=
        Iris.BI.sep_mono .rfl (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl)
    _ ⊢ iprop((W ∗ E) ∗ (L ∗ (Q ∗ R))) := Iris.BI.sep_assoc.mp
    _ ⊢ iprop(W ∗ (E ∗ (L ∗ (Q ∗ R)))) := Iris.BI.sep_assoc.mp

private theorem sep_exists_pull3 {Extra : Nat → Iris.GFunctor} {α : Type _}
    (W E L : MtIPropFor Extra) (P : α → MtIPropFor Extra) (F : MtIPropFor Extra) :
    iprop(W ∗ E ∗ L ∗ (∃ a, P a) ∗ F) ⊢
      iprop(∃ a, W ∗ E ∗ L ∗ P a ∗ F) := by
  refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
    Iris.BI.sep_exists_right.mp))).trans ?_
  refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_exists_left.mp)).trans ?_
  refine (Iris.BI.sep_mono .rfl Iris.BI.sep_exists_left.mp).trans ?_
  exact Iris.BI.sep_exists_left.mp

private theorem sep_exists_pull3_holds {Extra : Nat → Iris.GFunctor} {α : Type _}
    {W E L : MtIPropFor Extra} {P : α → MtIPropFor Extra} {F : MtIPropFor Extra}
    {m : Nat} {y : ValidAt (IResUR (MtGF Extra)) m}
    (h : iprop(W ∗ E ∗ L ∗ (∃ a, P a) ∗ F) m y) :
    ∃ a : α, iprop(W ∗ E ∗ L ∗ P a ∗ F) m y := by
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := sep_exists_pull3 W E L P F m y h
  exact ⟨a, ha⟩

/-! ## 1. Unified Initial Resource Builder (`initMtResUDq`, `initMtResU`, `initSingleResU`) -/

/-- Initial valid 4-channel effect-trace camera element with empty trace `[]` and memory-access
    budget `rem`: authoritative `traceChannelsAuth [] rem` paired with active client tokens
    `effChanOwn [] • ctChanOwn [] • syscChanOwn [] • memChanCred rem`. -/
private def initTraceChanElem (rem : Nat) : TraceChannelsUR :=
  traceChannelsAuth [] rem •
    (effChanOwn [] • (ctChanOwn [] • (syscChanOwn [] • memChanCred rem)))

private theorem initTraceChanElem_valid (rem : Nat) : ✓ initTraceChanElem rem := by
  unfold initTraceChanElem traceChannelsAuth effChanOwn ctChanOwn syscChanOwn memChanCred
  unfold injEffChan injCtChan injSyscChan injMemChan
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ✓ (optOutAuth ([] : List Arm64.Effect) •
      (optOutActive [] • (Iris.UORA.unit • (Iris.UORA.unit • Iris.UORA.unit))))
    simp only [UORA.unit_left_id]
    have hr : optOutActive ([] : List Arm64.Effect) • Iris.UORA.unit = optOutActive [] :=
      ORA.comm.trans UORA.unit_left_id
    rw [hr]
    exact (optOutAuth_active_valid_iff ([] : List Arm64.Effect) []).mpr rfl
  · change ✓ (optOutAuth (Arm64.ctTrace? []) •
      (Iris.UORA.unit • (optOutActive (some ([] : List Arm64.Effect)) •
        (Iris.UORA.unit • Iris.UORA.unit))))
    simp only [UORA.unit_left_id]
    have hr : optOutActive (some ([] : List Arm64.Effect)) • Iris.UORA.unit =
        optOutActive (some []) := ORA.comm.trans UORA.unit_left_id
    rw [hr]
    exact (optOutAuth_active_valid_iff (some ([] : List Arm64.Effect)) (some [])).mpr rfl
  · change ✓ (optOutAuth (Arm64.syscallTrace []) •
      (Iris.UORA.unit • (Iris.UORA.unit • (optOutActive ([] : List Arm64.SyscallEvent) •
        Iris.UORA.unit))))
    simp only [UORA.unit_left_id]
    have hr : optOutActive ([] : List Arm64.SyscallEvent) • Iris.UORA.unit = optOutActive [] :=
      ORA.comm.trans UORA.unit_left_id
    rw [hr]
    exact (optOutAuth_active_valid_iff ([] : List Arm64.SyscallEvent) []).mpr rfl
  · change ✓ (memBudgetAuth (Arm64.memAccessBytes []) rem •
      (Iris.UORA.unit • (Iris.UORA.unit • (Iris.UORA.unit • memBudgetCred rem))))
    simp only [UORA.unit_left_id]
    exact (memBudgetAuth_cred_valid_iff 0 rem rem).mpr (Nat.le_refl rem)

/-- Optional initial slot-11 specification-state resource (`specStateAuth msS kS • specStateFrag msS kS`). -/
private def initSpecRes {Extra : Nat → Iris.GFunctor}
    (spec0 : Option (MtState × Nat)) : IResUR (MtGF Extra) :=
  match spec0 with
  | none => UORA.unit
  | some (msS, kS) => resAt (Extra := Extra) 11 SpecStateGName (specStateAuth msS kS • specStateFrag msS kS)

/-- Unified initial Iris global resource parameterized by initial single-thread token fraction
    `dq : Iris.DFrac`, initial later-credit supply `k`, initial memory-access budget `rem`, and
    optional specification state `spec0`:
    - Slots `0, 1, 8`: empty invariant table + full masks + `lcAuth k`.
    - Slot `2`: `●V (.conc, false, ms0) • ◯V f0`.
    - Slot `9`: `spawnAuth false • spawnSingle dq`.
    - Slot `10`: `traceChannelsAuth [] rem • effChanOwn [] • ctChanOwn [] • syscChanOwn [] • memChanCred rem`.
    - Slot `11`: optional `specStateAuth msS kS • specStateFrag msS kS` (or empty).
    - Slots `12, 13+`: empty `GenMap.empty` (free for `savedProp` and arbitrary `Extra` cameras). -/
def initMtResUDq {Extra : Nat → Iris.GFunctor}
    (ms0 : GhostMtState) (f0 : MtMachineFrag) (k rem : Nat) (dq : Iris.DFrac)
    (spec0 : Option (MtState × Nat) := none) : IResUR (MtGF Extra) :=
  (((resAt (Extra := Extra) 0 InvGName (● (GenMap.empty : InvMapFor Extra)) •
     (resAt (Extra := Extra) 1 DisabledMaskGName (CoPsetDisj.set ⊤) •
      resAt (Extra := Extra) 1 MaskGName (CoPsetDisj.set ⊤))) •
    resAt (Extra := Extra) 8 LcGName (lcAuth k)) •
   (resAt (Extra := Extra) 2 MachineGName
      ((●V (DiscreteVal.mk (ExecMode.conc, false, ms0)) : MtMachineUR) • (◯V f0 : MtMachineUR)) •
    (resAt (Extra := Extra) 9 SpawnGName (spawnAuth false • spawnSingle dq) •
     (resAt (Extra := Extra) 10 TraceChanGName (initTraceChanElem rem) •
      (resAt (Extra := Extra) 13 ExclMonGName
        ((●V (DiscreteVal.mk ms0) : ExclMonUR) • (◯V (exclMonSingleton mainTid none) : ExclMonUR)) •
       (resAt (Extra := Extra) 5 ModeGName (some (Iris.toAgree (DiscreteVal.mk ExecMode.conc))) •
        initSpecRes (Extra := Extra) spec0))))))

/-- Unified initial Iris global resource with full single-thread ownership `singleThread (.own 1)`
    (capable of spawning worker threads via `clone` or discarding to `singleThread .discard`). -/
abbrev initMtResU {Extra : Nat → Iris.GFunctor}
    (ms0 : GhostMtState) (f0 : MtMachineFrag) (k rem : Nat)
    (spec0 : Option (MtState × Nat) := none) : IResUR (MtGF Extra) :=
  initMtResUDq ms0 f0 k rem (.own 1) spec0

/-- Unified initial Iris global resource with persistent discarded `singleThread .discard`
    (for single-threaded total-correctness executions). -/
abbrev initSingleResU {Extra : Nat → Iris.GFunctor}
    (ms0 : GhostMtState) (f0 : MtMachineFrag) (k rem : Nat)
    (spec0 : Option (MtState × Nat) := none) : IResUR (MtGF Extra) :=
  initMtResUDq ms0 f0 k rem .discard spec0

private theorem opt_none_op_r {α : Type _} [ORA α] (x : Option α) :
    x • (none : Option α) = x := by
  cases x <;> rfl

private theorem resAt_car_ne {Extra : Nat → Iris.GFunctor} {i j : GType} {γ k : GName}
    {x : SlotElemFor Extra i} (hne : j ≠ i) :
    (resAt (Extra := Extra) i γ x j).car k = none := by
  simp [resAt, hne, GenMap.empty_map_lookup]

private theorem initSpecRes_car_ne {Extra : Nat → Iris.GFunctor}
    (spec0 : Option (MtState × Nat)) {j : GType} (hne : j ≠ 11) (k : GName) :
    (initSpecRes (Extra := Extra) spec0 j).car k = none := by
  cases spec0 with
  | none => rfl
  | some p => exact resAt_car_ne hne

/-- Step-indexed validity of `initMtResUDq` at every `n : Nat`. -/
theorem initMtResUDq_validN {Extra : Nat → Iris.GFunctor}
    {ms0 : GhostMtState} {f0 : MtMachineFrag} {k rem : Nat} {dq : Iris.DFrac}
    {spec0 : Option (MtState × Nat)}
    (hrel : MtMachineViewRel 0 (DiscreteVal.mk (ExecMode.conc, false, ms0)) f0)
    (hdq : ✓ dq) (n : Nat)
    (hnext : mainTid < ms0.nextTid := by decide) :
    ✓{n} initMtResUDq (Extra := Extra) ms0 f0 k rem dq spec0 := by
  let wsatLc : IResUR (MtGF Extra) :=
    (resAt (Extra := Extra) 0 InvGName (● (GenMap.empty : InvMapFor Extra)) •
     (resAt (Extra := Extra) 1 DisabledMaskGName (CoPsetDisj.set ⊤) •
      resAt (Extra := Extra) 1 MaskGName (CoPsetDisj.set ⊤))) •
    resAt (Extra := Extra) 8 LcGName (lcAuth k)
  have hwsat : ∀ j g, ✓{n} ((wsatLc j).car g) :=
    (ORA.valid_iff_validN.mp (wsat_empty_lc_valid (Extra := Extra) k)) n
  have hwsat_none : ∀ j g, j ≠ 0 → j ≠ 1 → j ≠ 8 → (wsatLc j).car g = none := by
    intro j g h0 h1 h8
    change (((resAt (Extra := Extra) 0 InvGName (● (GenMap.empty : InvMapFor Extra)) j).car g •
      ((resAt (Extra := Extra) 1 DisabledMaskGName (CoPsetDisj.set ⊤) j).car g •
       (resAt (Extra := Extra) 1 MaskGName (CoPsetDisj.set ⊤) j).car g)) •
      (resAt (Extra := Extra) 8 LcGName (lcAuth k) j).car g) = none
    rw [resAt_car_ne h0, resAt_car_ne h1, resAt_car_ne h1, resAt_car_ne h8]
    rfl
  intro j g
  change ✓{n}
    (((wsatLc j).car g) •
     (((resAt (Extra := Extra) 2 MachineGName
          ((●V (DiscreteVal.mk (ExecMode.conc, false, ms0)) : MtMachineUR) • (◯V f0 : MtMachineUR)) j).car g) •
      (((resAt (Extra := Extra) 9 SpawnGName (spawnAuth false • spawnSingle dq) j).car g) •
       (((resAt (Extra := Extra) 10 TraceChanGName (initTraceChanElem rem) j).car g) •
        (((resAt (Extra := Extra) 13 ExclMonGName
            ((●V (DiscreteVal.mk ms0) : ExclMonUR) • (◯V (exclMonSingleton mainTid none) : ExclMonUR)) j).car g) •
         (((resAt (Extra := Extra) 5 ModeGName (some (Iris.toAgree (DiscreteVal.mk ExecMode.conc))) j).car g) •
          ((initSpecRes (Extra := Extra) spec0 j).car g)))))))
  by_cases hj2 : j = 2
  · subst hj2
    rw [hwsat_none 2 g (by decide) (by decide) (by decide),
        resAt_car_ne (by decide : (2 : GType) ≠ 9),
        resAt_car_ne (by decide : (2 : GType) ≠ 10),
        resAt_car_ne (by decide : (2 : GType) ≠ 13),
        resAt_car_ne (by decide : (2 : GType) ≠ 5),
        initSpecRes_car_ne spec0 (by decide : (2 : GType) ≠ 11)]
    simp only [opt_none_op_r]
    change ✓{n} ((none : Option MtMachineUR) •
      (GenMap.singleton MachineGName ((●V (DiscreteVal.mk (ExecMode.conc, false, ms0)) : MtMachineUR) • (◯V f0 : MtMachineUR))).car g)
    by_cases hg : g = MachineGName
    · subst hg
      simp only [GenMap.singleton_map_in]
      exact (Iris.View.auth_one_op_frag_validN_iff (R := MtMachineViewRel) (n := n)).mpr hrel
    · simp only [GenMap.singleton_map_none hg]; trivial
  · by_cases hj9 : j = 9
    · subst hj9
      rw [hwsat_none 9 g (by decide) (by decide) (by decide),
          resAt_car_ne (by decide : (9 : GType) ≠ 2),
          resAt_car_ne (by decide : (9 : GType) ≠ 10),
          resAt_car_ne (by decide : (9 : GType) ≠ 13),
          resAt_car_ne (by decide : (9 : GType) ≠ 5),
          initSpecRes_car_ne spec0 (by decide : (9 : GType) ≠ 11)]
      simp only [opt_none_op_r]
      change ✓{n} ((none : Option SpawnUR) • ((none : Option SpawnUR) •
        (GenMap.singleton SpawnGName (spawnAuth false • spawnSingle dq)).car g))
      by_cases hg : g = SpawnGName
      · subst hg
        simp only [GenMap.singleton_map_in]
        exact (spawnAuth_false_single_valid hdq).validN
      · simp only [GenMap.singleton_map_none hg]; trivial
    · by_cases hj10 : j = 10
      · subst hj10
        rw [hwsat_none 10 g (by decide) (by decide) (by decide),
            resAt_car_ne (by decide : (10 : GType) ≠ 2),
            resAt_car_ne (by decide : (10 : GType) ≠ 9),
            resAt_car_ne (by decide : (10 : GType) ≠ 13),
            resAt_car_ne (by decide : (10 : GType) ≠ 5),
            initSpecRes_car_ne spec0 (by decide : (10 : GType) ≠ 11)]
        simp only [opt_none_op_r]
        change ✓{n} ((none : Option TraceChannelsUR) • ((none : Option TraceChannelsUR) •
          ((none : Option TraceChannelsUR) •
           (GenMap.singleton TraceChanGName (initTraceChanElem rem)).car g)))
        by_cases hg : g = TraceChanGName
        · subst hg
          simp only [GenMap.singleton_map_in]
          exact (initTraceChanElem_valid rem).validN
        · simp only [GenMap.singleton_map_none hg]; trivial
      · by_cases hj13 : j = 13
        · subst hj13
          rw [hwsat_none 13 g (by decide) (by decide) (by decide),
              resAt_car_ne (by decide : (13 : GType) ≠ 2),
              resAt_car_ne (by decide : (13 : GType) ≠ 9),
              resAt_car_ne (by decide : (13 : GType) ≠ 10),
              resAt_car_ne (by decide : (13 : GType) ≠ 5),
              initSpecRes_car_ne spec0 (by decide : (13 : GType) ≠ 11)]
          simp only [opt_none_op_r]
          change ✓{n} ((none : Option ExclMonUR) • ((none : Option ExclMonUR) •
            ((none : Option ExclMonUR) • ((none : Option ExclMonUR) •
              (GenMap.singleton ExclMonGName
                ((●V (DiscreteVal.mk ms0) : ExclMonUR) • (◯V (exclMonSingleton mainTid none) : ExclMonUR))).car g))))
          by_cases hg : g = ExclMonGName
          · subst hg
            simp only [GenMap.singleton_map_in]
            exact (exclMon_init_valid hnext).validN
          · simp only [GenMap.singleton_map_none hg]; trivial
        · by_cases hj5 : j = 5
          · subst hj5
            rw [hwsat_none 5 g (by decide) (by decide) (by decide),
                resAt_car_ne (by decide : (5 : GType) ≠ 2),
                resAt_car_ne (by decide : (5 : GType) ≠ 9),
                resAt_car_ne (by decide : (5 : GType) ≠ 10),
                resAt_car_ne (by decide : (5 : GType) ≠ 13),
                initSpecRes_car_ne spec0 (by decide : (5 : GType) ≠ 11)]
            simp only [opt_none_op_r]
            change ✓{n} ((none : Option ExecModeUR) • ((none : Option ExecModeUR) •
              ((none : Option ExecModeUR) • ((none : Option ExecModeUR) •
                ((none : Option ExecModeUR) •
                  (GenMap.singleton ModeGName (some (Iris.toAgree (DiscreteVal.mk ExecMode.conc)))).car g)))))
            by_cases hg : g = ModeGName
            · subst hg
              simp only [GenMap.singleton_map_in]
              exact Iris.Agree.toAgree_validN (n := n) (α := DiscreteVal ExecMode) (a := DiscreteVal.mk ExecMode.conc)
            · simp only [GenMap.singleton_map_none hg]; trivial
          · by_cases hj11 : j = 11
            · subst hj11
              rw [hwsat_none 11 g (by decide) (by decide) (by decide),
                  resAt_car_ne (by decide : (11 : GType) ≠ 2),
                  resAt_car_ne (by decide : (11 : GType) ≠ 9),
                  resAt_car_ne (by decide : (11 : GType) ≠ 10),
                  resAt_car_ne (by decide : (11 : GType) ≠ 13),
                  resAt_car_ne (by decide : (11 : GType) ≠ 5)]
              cases spec0 with
              | none =>
                change ✓{n} ((none : Option SpecStateUR) • ((none : Option SpecStateUR) •
                  ((none : Option SpecStateUR) • ((none : Option SpecStateUR) •
                    ((none : Option SpecStateUR) • ((none : Option SpecStateUR) • (none : Option SpecStateUR)))))))
                trivial
              | some p =>
                rcases p with ⟨msS, kS⟩
                change ✓{n} ((none : Option SpecStateUR) • ((none : Option SpecStateUR) •
                  ((none : Option SpecStateUR) • ((none : Option SpecStateUR) •
                    ((none : Option SpecStateUR) • ((none : Option SpecStateUR) •
                      (GenMap.singleton SpecStateGName (specStateAuth msS kS • specStateFrag msS kS)).car g))))))
                by_cases hg : g = SpecStateGName
                · subst hg
                  simp only [GenMap.singleton_map_in]
                  exact (specState_valid msS kS).validN
                · simp only [GenMap.singleton_map_none hg]; trivial
            · rw [resAt_car_ne hj2, resAt_car_ne hj9, resAt_car_ne hj10, resAt_car_ne hj13,
                  resAt_car_ne hj5, initSpecRes_car_ne spec0 hj11]
              simp only [opt_none_op_r]
              exact hwsat j g

theorem initMtResU_validN {Extra : Nat → Iris.GFunctor}
    {ms0 : GhostMtState} {f0 : MtMachineFrag} {k rem : Nat}
    {spec0 : Option (MtState × Nat)}
    (hrel : MtMachineViewRel 0 (DiscreteVal.mk (ExecMode.conc, false, ms0)) f0) (n : Nat)
    (hnext : mainTid < ms0.nextTid := by decide) :
    ✓{n} initMtResU (Extra := Extra) ms0 f0 k rem spec0 :=
  initMtResUDq_validN hrel Iris.DFrac.valid_own_one n hnext

theorem initSingleResU_validN {Extra : Nat → Iris.GFunctor}
    {ms0 : GhostMtState} {f0 : MtMachineFrag} {k rem : Nat}
    {spec0 : Option (MtState × Nat)}
    (hrel : MtMachineViewRel 0 (DiscreteVal.mk (ExecMode.conc, false, ms0)) f0) (n : Nat)
    (hnext : mainTid < ms0.nextTid := by decide) :
    ✓{n} initSingleResU (Extra := Extra) ms0 f0 k rem spec0 :=
  initMtResUDq_validN hrel Iris.DFrac.valid_discard n hnext

private theorem ownM_initTraceChan_entails {Extra : Nat → Iris.GFunctor} (rem : Nat) :
    (UPred.ownM (M := IResUR (MtGF Extra))
      (resAt (Extra := Extra) 10 TraceChanGName (initTraceChanElem rem)) : MtIPropFor Extra) ⊢
      iprop(ownTraceChanAuth [] rem ∗ effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred rem) := by
  refine (ownM_resAt_to_ownUCMRA 10 TraceChanGName (initTraceChanElem rem)).trans ?_
  unfold initTraceChanElem ownTraceChanAuth effOwn ctOwn syscOwn memCred ownTraceChanRaw
  rw [ownUCMRA_op, ownUCMRA_op, ownUCMRA_op, ownUCMRA_op]

/-- Unpack `UPred.ownM (initMtResUDq ms0 f0 k rem dq none)` including Slot 5 `ownMode .conc`. -/
theorem ownM_initMtResUDq_entails_mode {Extra : Nat → Iris.GFunctor}
    (ms0 : GhostMtState) (f0 : MtMachineFrag) (k rem : Nat) (dq : Iris.DFrac) :
    (UPred.ownM (M := IResUR (MtGF Extra)) (initMtResUDq ms0 f0 k rem dq none) : MtIPropFor Extra) ⊢
      iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth k ∗
            ownMtStateAuth ms0 ∗ ownSpawnAuth false ∗ (ownTraceChanAuth [] rem ∗ ownExclMonAuth ms0) ∗
            singleThread dq ∗ ownMtFrag f0 ∗ (effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred rem) ∗
            exclMonAt mainTid none ∗ ownMode .conc) := by
  unfold initMtResUDq
  refine (UPred.ownM_op _ _).mp.trans ?_
  have hmach :
      (UPred.ownM (M := IResUR (MtGF Extra))
        (resAt (Extra := Extra) 2 MachineGName
          ((●V (DiscreteVal.mk (ExecMode.conc, false, ms0)) : MtMachineUR) • (◯V f0 : MtMachineUR))) :
        MtIPropFor Extra) ⊢
        iprop(ownMtStateAuth ms0 ∗ ownMtFrag f0) := by
    refine (ownM_resAt_to_ownUCMRA 2 MachineGName _).trans ?_
    unfold ownMtStateAuth ownMtFrag ownMachineRaw
    rw [ownUCMRA_op]
  have hspawn :
      (UPred.ownM (M := IResUR (MtGF Extra))
        (resAt (Extra := Extra) 9 SpawnGName (spawnAuth false • spawnSingle dq)) : MtIPropFor Extra) ⊢
        iprop(ownSpawnAuth false ∗ singleThread dq) := by
    refine (ownM_resAt_to_ownUCMRA 9 SpawnGName _).trans ?_
    unfold ownSpawnAuth singleThread ownSpawnRaw
    rw [ownUCMRA_op]
  have hexcl :
      (UPred.ownM (M := IResUR (MtGF Extra))
        (resAt (Extra := Extra) 13 ExclMonGName
          ((●V (DiscreteVal.mk ms0) : ExclMonUR) • (◯V (exclMonSingleton mainTid none) : ExclMonUR))) :
        MtIPropFor Extra) ⊢
        iprop(ownExclMonAuth ms0 ∗ exclMonAt mainTid none) := by
    refine (ownM_resAt_to_ownUCMRA 13 ExclMonGName _).trans ?_
    unfold ownExclMonAuth exclMonAt
    rw [ownUCMRA_op]
  have hmode :
      (UPred.ownM (M := IResUR (MtGF Extra))
        (resAt (Extra := Extra) 5 ModeGName (some (Iris.toAgree (DiscreteVal.mk ExecMode.conc)))) :
        MtIPropFor Extra) ⊢ ownMode .conc :=
    ownM_resAt_to_ownUCMRA 5 ModeGName _
  have htc_em :
      iprop((ownTraceChanAuth (Extra := Extra) [] rem ∗
             (effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred rem)) ∗
            ((ownExclMonAuth ms0 ∗ exclMonAt mainTid none) ∗ ownMode .conc)) ⊢
        iprop((ownTraceChanAuth [] rem ∗ ownExclMonAuth ms0) ∗
              ((effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred rem) ∗ exclMonAt mainTid none ∗ ownMode .conc)) := by
    have hpull2 : ∀ A B C D : MtIPropFor Extra,
        iprop((A ∗ B) ∗ (C ∗ D)) ⊢ iprop((A ∗ C) ∗ (B ∗ D)) := fun _ _ _ _ =>
      Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl
        (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp))).trans
        Iris.BI.sep_assoc.mpr)
    exact (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp).trans (hpull2 _ _ _ _)
  have hright :
      (UPred.ownM (M := IResUR (MtGF Extra))
        (resAt (Extra := Extra) 2 MachineGName
          ((●V (DiscreteVal.mk (ExecMode.conc, false, ms0)) : MtMachineUR) • (◯V f0 : MtMachineUR)) •
         (resAt (Extra := Extra) 9 SpawnGName (spawnAuth false • spawnSingle dq) •
          (resAt (Extra := Extra) 10 TraceChanGName (initTraceChanElem rem) •
           (resAt (Extra := Extra) 13 ExclMonGName
              ((●V (DiscreteVal.mk ms0) : ExclMonUR) • (◯V (exclMonSingleton mainTid none) : ExclMonUR)) •
            (resAt (Extra := Extra) 5 ModeGName (some (Iris.toAgree (DiscreteVal.mk ExecMode.conc))) •
             initSpecRes (Extra := Extra) none))))) : MtIPropFor Extra) ⊢
        iprop(ownMtStateAuth ms0 ∗ ownSpawnAuth false ∗ (ownTraceChanAuth [] rem ∗ ownExclMonAuth ms0) ∗
              singleThread dq ∗ ownMtFrag f0 ∗ (effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred rem) ∗
              exclMonAt mainTid none ∗ ownMode .conc) := by
    refine (UPred.ownM_op _ _).mp.trans ?_
    refine (Iris.BI.sep_mono hmach ((UPred.ownM_op _ _).mp.trans
      (Iris.BI.sep_mono hspawn ((UPred.ownM_op _ _).mp.trans
        ((Iris.BI.sep_mono (ownM_initTraceChan_entails rem)
          ((UPred.ownM_op _ _).mp.trans
            (Iris.BI.sep_mono hexcl ((UPred.ownM_op _ _).mp.trans (Iris.BI.sep_elim_left.trans hmode))))).trans
          htc_em))))).trans ?_
    exact sep_re_init6 _ _ _ _ _ _
  refine (Iris.BI.sep_mono (wsat_empty_with_mask_lc k) hright).trans ?_
  exact Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp)

/-- Unpack `UPred.ownM (initMtResUDq ms0 f0 k rem dq none)` into the separated unified initial
    ownership bundle (including Slot 13 `ownExclMonAuth ms0` and `exclMonAt mainTid none`). -/
theorem ownM_initMtResUDq_entails {Extra : Nat → Iris.GFunctor}
    (ms0 : GhostMtState) (f0 : MtMachineFrag) (k rem : Nat) (dq : Iris.DFrac) :
    (UPred.ownM (M := IResUR (MtGF Extra)) (initMtResUDq ms0 f0 k rem dq none) : MtIPropFor Extra) ⊢
      iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth k ∗
            ownMtStateAuth ms0 ∗ ownSpawnAuth false ∗ (ownTraceChanAuth [] rem ∗ ownExclMonAuth ms0) ∗
            singleThread dq ∗ ownMtFrag f0 ∗ (effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred rem) ∗
            exclMonAt mainTid none) :=
  (ownM_initMtResUDq_entails_mode ms0 f0 k rem dq).trans
    (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
      (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
        (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
          Iris.BI.sep_elim_left)))))))))

/-- Unpack `UPred.ownM (initMtResUDq ms0 f0 k rem dq (some (msS, kS)))` including initial
    specification-state authority and fragment `ownSpecStateAuth msS kS ∗ ownSpecStateFrag msS kS`. -/
theorem ownM_initMtResUDq_spec_entails {Extra : Nat → Iris.GFunctor}
    (ms0 : GhostMtState) (f0 : MtMachineFrag) (k rem : Nat) (dq : Iris.DFrac)
    (msS : MtState) (kS : Nat) :
    (UPred.ownM (M := IResUR (MtGF Extra))
      (initMtResUDq ms0 f0 k rem dq (some (msS, kS))) : MtIPropFor Extra) ⊢
      iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth k ∗
            ownMtStateAuth ms0 ∗ ownSpawnAuth false ∗ (ownTraceChanAuth [] rem ∗ ownExclMonAuth ms0) ∗
            singleThread dq ∗ ownMtFrag f0 ∗ (effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred rem) ∗
            exclMonAt mainTid none ∗
            ownSpecStateAuth msS kS ∗ ownSpecStateFrag msS kS) := by
  have heq : initMtResUDq (Extra := Extra) ms0 f0 k rem dq (some (msS, kS)) =
      initMtResUDq ms0 f0 k rem dq none •
        resAt (Extra := Extra) 11 SpecStateGName (specStateAuth msS kS • specStateFrag msS kS) := by
    unfold initMtResUDq initSpecRes
    have hu : ∀ x : IResUR (MtGF Extra), x • UORA.unit = x := fun x => ORA.comm.trans UORA.unit_left_id
    simp only [hu, ORA.assoc]
  rw [heq]
  refine (UPred.ownM_op _ _).mp.trans ?_
  have hspec :
      (UPred.ownM (M := IResUR (MtGF Extra))
        (resAt (Extra := Extra) 11 SpecStateGName (specStateAuth msS kS • specStateFrag msS kS)) :
        MtIPropFor Extra) ⊢
        iprop(ownSpecStateAuth msS kS ∗ ownSpecStateFrag msS kS) := by
    refine (ownM_resAt_to_ownUCMRA 11 SpecStateGName _).trans ?_
    unfold ownSpecStateAuth ownSpecStateFrag ownSpecStateRaw
    rw [ownUCMRA_op]
  refine (Iris.BI.sep_mono (ownM_initMtResUDq_entails ms0 f0 k rem dq) hspec).trans ?_
  repeat (first | exact .rfl | refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_))

theorem ownM_initMtResU_entails {Extra : Nat → Iris.GFunctor}
    (ms0 : GhostMtState) (f0 : MtMachineFrag) (k rem : Nat) :
    (UPred.ownM (M := IResUR (MtGF Extra)) (initMtResU ms0 f0 k rem none) : MtIPropFor Extra) ⊢
      iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth k ∗
            ownMtStateAuth ms0 ∗ ownSpawnAuth false ∗ (ownTraceChanAuth [] rem ∗ ownExclMonAuth ms0) ∗
            singleThread (.own 1) ∗ ownMtFrag f0 ∗ (effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred rem) ∗
            exclMonAt mainTid none) :=
  ownM_initMtResUDq_entails ms0 f0 k rem (.own 1)

theorem ownM_initSingleResU_entails {Extra : Nat → Iris.GFunctor}
    (ms0 : GhostMtState) (f0 : MtMachineFrag) (k rem : Nat) :
    (UPred.ownM (M := IResUR (MtGF Extra)) (initSingleResU ms0 f0 k rem none) : MtIPropFor Extra) ⊢
      iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth k ∗
            ownMtStateAuth ms0 ∗ ownSpawnAuth false ∗ (ownTraceChanAuth [] rem ∗ ownExclMonAuth ms0) ∗
            singleThread .discard ∗ ownMtFrag f0 ∗ (effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred rem) ∗
            exclMonAt mainTid none) :=
  ownM_initMtResUDq_entails ms0 f0 k rem .discard

/-! ## 2. Theorem 4.1 — Single-Threaded Total-Correctness Adequacy (`twpStop` / `twp`) -/

/-- `MtStepReachesTrace` monotonicity in its stopping predicate. -/
theorem mtStepReachesTrace_mono {prog : Arm64.Program}
    {done1 done2 : MtState → List Arm64.Effect → Prop}
    {ms : MtState} {tr : List Arm64.Effect}
    (h : MtStepReachesTrace prog done1 ms tr)
    (himp : ∀ msf trf, done1 msf trf → done2 msf trf) :
    MtStepReachesTrace prog done2 ms tr := by
  induction h with
  | here hdone => exact .here (himp _ _ hdone)
  | step hrun hprog _ ih => exact .step hrun hprog ih

private theorem blockedRegsPoolU_single_awake {Extra : Nat → Iris.GFunctor}
    {ms : GhostMtState} {ts : ThreadState}
    (hwf : MtStateWfU ms) (hnotmulti : mtIsMultiThreaded ms = false)
    (hts : ms.threads mainTid = some ts) (hfw : ts.futexWait = none) :
    (iprop(emp) : MtIPropFor Extra) ⊢ blockedRegsPoolU ms (ms.nextTid - 1) := by
  have hge2 : 2 ≤ ms.nextTid := hwf.1
  have hle2 : ms.nextTid ≤ 2 := by
    have h : ¬ (ms.nextTid > mainTid + 1) := by simpa [mtIsMultiThreaded] using hnotmulti
    exact Nat.le_of_not_lt h
  have hnt : ms.nextTid - 1 = 1 := by
    have heq : ms.nextTid = 2 := Nat.le_antisymm hle2 hge2
    rw [heq]
  rw [hnt, blockedRegsPoolU_succ, blockedRegsPoolU_zero]
  have h1 : blockedRegOfThreadU (Extra := Extra) ms 1 = iprop(emp) := by
    rw [blockedRegOfThreadU_eq]
    change (match ms.threads mainTid with | some ts => _ | none => _) = iprop(emp)
    simp [hts, hfw]
  rw [h1]
  exact Iris.BI.emp_sep.mpr

private theorem mtStep_has_thread {prog : Arm64.Program} {ms ms' : MtState} {tid : Tid}
    (hstep : MtStep prog ms tid ms') :
    ms.shared.groupExit = none ∧ ∃ ts, ms.threads tid = some ts ∧ ts.status = .Running := by
  cases hstep with
  | exec hge hts hrun _ _ _ _ => exact ⟨hge, _, hts, hrun⟩
  | exec_svc hge hts hrun _ _ _ _ => exact ⟨hge, _, hts, hrun⟩
  | exec_svc_movprfx hge hts hrun _ _ _ => exact ⟨hge, _, hts, hrun⟩
  | halt_unmapped hge hts hrun _ _ _ => exact ⟨hge, _, hts, hrun⟩
  | deliver_sig _ hge hts hrun _ _ _ _ => exact ⟨hge, _, hts, hrun⟩
  | exec_rt_sigreturn_trampoline _ hge hts hrun _ _ _ _ => exact ⟨hge, _, hts, hrun⟩
  | futex_signal_wake _ hge hts hrun _ _ _ => exact ⟨hge, _, hts, hrun⟩
  | futex_spurious_wake hge hts hrun _ _ _ => exact ⟨hge, _, hts, hrun⟩
  | futex_deadlock_stutter hge hts hrun _ _ _ => exact ⟨hge, _, hts, hrun⟩

private theorem mtStep_not_of_groupExit_some {prog : Arm64.Program} {ms ms' : MtState} {tid : Tid}
    {st : ExecStatus} (hge : ms.shared.groupExit = some st) (hstep : MtStep prog ms tid ms') :
    False := by
  have h := (mtStep_has_thread hstep).1
  rw [hge] at h; cases h

private theorem mtStateWfU_only_main_os_of_not_multi {ms : GhostMtState}
    (hwf : MtStateWfU ms) (hnot : mtIsMultiThreaded ms = false)
    {os : Tid} {ts : ThreadState}
    (hts : ms.ms.threads os = some ts) (hrun : ts.status = .Running) :
    os = mainTid := by
  obtain ⟨lt, hl⟩ := (mtStateWfU_coupled hwf).2.2.2 os ts hts hrun
  have hlt_main : lt = mainTid :=
    mtStateWfU_only_main_of_not_multi hwf hnot ((GhostMtState.threads_eq_some_iff ms lt ts).mpr ⟨os, hl⟩)
  subst hlt_main
  exact ((mtStateWfU_coupled hwf).1 mainTid os ts hl).mp rfl

private theorem mtStateWfU_liveOsTid_main {ms : GhostMtState} {ts : ThreadState}
    (hwf : MtStateWfU ms) (hts : ms.threads mainTid = some ts) (hrun : ts.status = .Running) :
    liveOsTid ms mainTid = some mainTid := by
  obtain ⟨os, hl⟩ := (GhostMtState.threads_eq_some_iff ms mainTid ts).mp hts
  have hos : os = mainTid := ((mtStateWfU_coupled hwf).1 mainTid os ts hl).mp rfl
  subst hos
  exact liveOsTid_of_lthreads hl hrun

private theorem mtStateInterpStop_extract_single {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {ms : GhostMtState} {tr : List Arm64.Effect} {dq : Iris.DFrac} :
    iprop(MtStateInterpStop (Extra := Extra) prog stop ms tr ∗ singleThread dq) ⊢
      ⌜MtStateWfU ms ∧ (ms.procStatus = .Running ∨ stop ms.ms tr) ∧ mtIsMultiThreaded ms = false⌝ := by
  rw [mtStateInterpStop_eq]
  have hwf_p :
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
             (∃ rem : Nat, ownTraceChanAuth tr rem) ∗ ⌜MtStateWfU ms⌝ ∗
             ⌜ms.procStatus = .Running ∨ stop ms.ms tr⌝ ∗
             (if ms.shared.groupExit.isNone then blockedRegsPoolU ms (ms.nextTid - 1) else emp) ∗
             (if ms.shared.groupExit.isNone then ownExclMonAuth ms else emp)) ∗
            singleThread dq) ⊢
        ⌜MtStateWfU ms ∧ (ms.procStatus = .Running ∨ stop ms.ms tr)⌝ := by
    refine Iris.BI.sep_elim_left.trans ?_
    refine Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans ?_))
    exact (Iris.BI.and_intro Iris.BI.sep_elim_left
      (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_left)).trans Iris.BI.pure_and.mp
  have hst_p :
      iprop((ownMtStateAuth (Extra := Extra) ms ∗ ownSpawnAuth (mtIsMultiThreaded ms) ∗
             (∃ rem : Nat, ownTraceChanAuth tr rem) ∗ ⌜MtStateWfU ms⌝ ∗
             ⌜ms.procStatus = .Running ∨ stop ms.ms tr⌝ ∗
             (if ms.shared.groupExit.isNone then blockedRegsPoolU ms (ms.nextTid - 1) else emp) ∗
             (if ms.shared.groupExit.isNone then ownExclMonAuth ms else emp)) ∗
            singleThread dq) ⊢
        ⌜mtIsMultiThreaded ms = false⌝ := by
    cases hm : mtIsMultiThreaded ms with
    | false => exact Iris.BI.pure_intro rfl
    | true =>
      have hpair :
          iprop((ownMtStateAuth (Extra := Extra) ms ∗ ownSpawnAuth true ∗
                 (∃ rem : Nat, ownTraceChanAuth tr rem) ∗ ⌜MtStateWfU ms⌝ ∗
                 ⌜ms.procStatus = .Running ∨ stop ms.ms tr⌝ ∗
                 (if ms.shared.groupExit.isNone then blockedRegsPoolU ms (ms.nextTid - 1) else emp) ∗
                 (if ms.shared.groupExit.isNone then ownExclMonAuth ms else emp)) ∗
                singleThread dq) ⊢
            iprop(ownSpawnAuth (Extra := Extra) true ∗ singleThread dq) :=
        Iris.BI.sep_mono (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_left) .rfl
      exact hpair.trans ((spawnAuth_true_single_false dq).trans (Iris.BI.pure_mono False.elim))
  exact (Iris.BI.and_intro hwf_p hst_p).trans
    (Iris.BI.pure_and.mp.trans (Iris.BI.pure_mono fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩))

/-- Inductive carrier for Theorem 4.1 (`single_twpStop_adequacy_mt`): runs at constant step index
    `m ≥ 1` (vacuously true at `m = 0` via `◇`), proving `MtStepReachesTrace prog stop ms.ms tr`. -/
private def singleReachCarrier {Extra : Nat → Iris.GFunctor}
    (prog : Arm64.Program)
    (stop : MtState → List Arm64.Effect → Prop)
    (dq_keep : Iris.DFrac) : WpCarrier Extra :=
  fun tid E pc =>
    iprop(
      ⌜tid = mainTid ∧ E = ⊤⌝ →
      ∀ (ms : GhostMtState) (tr : List Arm64.Effect),
        ⌜ms.shared.groupExit = none⌝ →
        ⌜∃ ts, ms.threads mainTid = some ts ∧ ts.status = .Running ∧ ts.pc = pc ∧ ts.futexWait = none⌝ →
        wsat (Extra := Extra) -∗
        ownE ⊤ -∗
        ownLcAuth 0 -∗
        MtStateInterpStop prog stop ms tr -∗
        singleThread dq_keep -∗
        ◇ ⌜MtStepReachesTrace prog stop ms.ms tr⌝
    )

private theorem singleReachCarrier_step {Extra : Nat → Iris.GFunctor}
    (prog : Arm64.Program)
    (stop : MtState → List Arm64.Effect → Prop)
    (dq_keep : Iris.DFrac)
    (tid : Tid) (E : CoPset) (pc : BitVec 64) :
    wpPreModeStop (Extra := Extra) .tot prog stop (singleReachCarrier prog stop dq_keep) tid E pc ⊢
      singleReachCarrier prog stop dq_keep tid E pc := by
  unfold singleReachCarrier
  refine Iris.BI.imp_intro ?_
  refine Iris.BI.and_comm.mp.trans (Iris.BI.pure_elim_left fun ⟨htid, hE⟩ => ?_)
  subst htid; subst hE
  refine Iris.BI.forall_intro fun ms => Iris.BI.forall_intro fun tr => ?_
  refine Iris.BI.imp_intro ?_
  refine Iris.BI.and_comm.mp.trans (Iris.BI.pure_elim_left fun hge => ?_)
  refine Iris.BI.imp_intro ?_
  refine Iris.BI.and_comm.mp.trans (Iris.BI.pure_elim_left fun ⟨ts, hts, hrun, hpc, hfw⟩ => ?_)
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  intro m x hx
  cases m with
  | zero =>
    exact Or.inl fun k hk => absurd hk (Nat.not_lt_zero k)
  | succ m' =>
    right
    -- Extract `MtStateWfU ms` and `mtIsMultiThreaded ms = false` from `MtStateInterpStop ∗ singleThread dq_keep`
    have hmeta :
        iprop(((((wpPreModeStop (Extra := Extra) .tot prog stop (singleReachCarrier prog stop dq_keep) mainTid ⊤ pc ∗
                  wsat) ∗ ownE ⊤) ∗ ownLcAuth 0) ∗ MtStateInterpStop prog stop ms tr) ∗ singleThread dq_keep) ⊢
          ⌜MtStateWfU ms ∧ (ms.procStatus = .Running ∨ stop ms.ms tr) ∧ mtIsMultiThreaded ms = false⌝ := by
      exact (Iris.BI.sep_mono Iris.BI.sep_elim_right .rfl).trans mtStateInterpStop_extract_single
    obtain ⟨hwf, _, hnotmulti⟩ := hmeta (m' + 1) x hx
    have hlive_main : liveOsTid ms mainTid = some mainTid := mtStateWfU_liveOsTid_main hwf hts hrun
    have hguard : ∀ ts', ms.threads mainTid = some ts' → ts'.status = .Running →
        ts'.pc = pc ∧ ts'.futexWait = none := by
      intro ts' hts' _
      rw [hts] at hts'; cases hts'
      exact ⟨hpc, hfw⟩
    -- Unfold `wpPreModeStop` and apply it to `MtStateInterpStop prog stop ms tr` and `hguard`
    have hprep :
        iprop(((((wpPreModeStop (Extra := Extra) .tot prog stop (singleReachCarrier prog stop dq_keep) mainTid ⊤ pc ∗
                  wsat) ∗ ownE ⊤) ∗ ownLcAuth 0) ∗ MtStateInterpStop prog stop ms tr) ∗ singleThread dq_keep) ⊢
          iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth 0 ∗
            (|={⊤, ∅}=> (
              ⌜stop ms.ms tr⌝ ∨
              (⌜ThreadCanStepOrDoneU prog ms mainTid⌝ ∗
               ∀ (os : Tid) (ms'_raw : MtState),
                 ⌜liveOsTid ms mainTid = some os ∧ MtStep prog ms.ms os ms'_raw⌝ -∗
                 (emp -∗ |={∅, ⊤}=> (∃ ms' : GhostMtState,
                   ⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' mainTid⌝ ∗
                   MtStateInterpStop prog stop ms' (tr ++ mtStepEffects prog ms.ms os ms'_raw) ∗
                   threadContOf .tot (singleReachCarrier prog stop dq_keep) mainTid ⊤ (threadNextU ms' mainTid) ∗
                   wokenRegsPoolU ms ms' mainTid (ms.nextTid - 1) ∗
                   (if ms'.nextTid > ms.nextTid then
                     threadContU .tot (singleReachCarrier prog stop dq_keep) ms' ms.nextTid ⊤
                    else emp)))))) ∗
            singleThread dq_keep) := by
      have happ :
          iprop(wpPreModeStop (Extra := Extra) .tot prog stop (singleReachCarrier prog stop dq_keep) mainTid ⊤ pc ∗
                MtStateInterpStop prog stop ms tr) ⊢
            |={⊤, ∅}=> (
              ⌜stop ms.ms tr⌝ ∨
              (⌜ThreadCanStepOrDoneU prog ms mainTid⌝ ∗
               ∀ (os : Tid) (ms'_raw : MtState),
                 ⌜liveOsTid ms mainTid = some os ∧ MtStep prog ms.ms os ms'_raw⌝ -∗
                 (emp -∗ |={∅, ⊤}=> (∃ ms' : GhostMtState,
                   ⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' mainTid⌝ ∗
                   MtStateInterpStop prog stop ms' (tr ++ mtStepEffects prog ms.ms os ms'_raw) ∗
                   threadContOf .tot (singleReachCarrier prog stop dq_keep) mainTid ⊤ (threadNextU ms' mainTid) ∗
                   wokenRegsPoolU ms ms' mainTid (ms.nextTid - 1) ∗
                   (if ms'.nextTid > ms.nextTid then
                     threadContU .tot (singleReachCarrier prog stop dq_keep) ms' ms.nextTid ⊤
                    else emp))))) := by
        rw [wpPreModeStop_eq, wpOneStepModeStop_eq]
        simp only [laterMode_tot, lcMode_tot]
        refine ((Iris.BI.sep_mono ((Iris.BI.forall_elim (PROP := MtIPropFor Extra) ms).trans
          (Iris.BI.forall_elim tr)) .rfl).trans (Iris.BI.wand_elim .rfl)).trans ?_
        exact (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl (Iris.BI.pure_intro hguard))).trans
          (Iris.BI.wand_elim .rfl)
      exact (sep_re_l6_to_r5 _ _ _ _ _ _).trans
        (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono happ .rfl))))
    obtain ⟨y1, hy1⟩ := fupd_elim_holds (E1 := ⊤) (E2 := ∅) (hprep (m' + 1) x hx)
    -- Case split on `⌜stop ms.ms tr⌝ ∨ ...`
    rcases sep_or_pull3 _ _ _ _ _ _ (m' + 1) y1 hy1 with hstop | hy1R
    · change stop ms.ms tr at hstop
      exact MtStepReachesTrace.here hstop
    · -- Right branch: extract progress and step to every successor `ms'_raw`
      have hcan : ThreadCanStepOrDoneU prog ms mainTid := by
        have he :
            iprop(wsat (Extra := Extra) ∗ ownE ∅ ∗ ownLcAuth 0 ∗
              (⌜ThreadCanStepOrDoneU prog ms mainTid⌝ ∗
               ∀ (os : Tid) (ms'_raw : MtState),
                 ⌜liveOsTid ms mainTid = some os ∧ MtStep prog ms.ms os ms'_raw⌝ -∗
                 (emp -∗ |={∅, ⊤}=> (∃ ms' : GhostMtState,
                   ⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' mainTid⌝ ∗
                   MtStateInterpStop prog stop ms' (tr ++ mtStepEffects prog ms.ms os ms'_raw) ∗
                   threadContOf .tot (singleReachCarrier prog stop dq_keep) mainTid ⊤ (threadNextU ms' mainTid) ∗
                   wokenRegsPoolU ms ms' mainTid (ms.nextTid - 1) ∗
                   (if ms'.nextTid > ms.nextTid then
                     threadContU .tot (singleReachCarrier prog stop dq_keep) ms' ms.nextTid ⊤
                    else emp)))) ∗
              singleThread dq_keep) ⊢
              ⌜ThreadCanStepOrDoneU prog ms mainTid⌝ :=
          Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
            (Iris.BI.sep_elim_left.trans Iris.BI.sep_elim_left)))
        exact he (m' + 1) y1 hy1R
      have hprog : ∃ tid' ms', MtStep prog ms.ms tid' ms' := by
        rw [threadCanStepOrDoneU_eq] at hcan
        rcases hcan with hsome | hnotrun | ⟨os, ms'_raw, _, hst⟩
        · simp [hge] at hsome
        · simp only [hts, ThreadState.isRunnable, hrun, hfw, Option.isNone_none, Bool.and_true] at hnotrun
          exact absurd hnotrun (by decide)
        · exact ⟨os, ms'_raw, hst⟩
      refine MtStepReachesTrace.step ((mtStateWfU_procStatus_running_iff hwf).mpr hge) hprog ?_
      intro tid' ms'_raw hstep
      have htid'_eq : tid' = mainTid := by
        obtain ⟨_, ts', hts', hrun'⟩ := mtStep_has_thread hstep
        exact mtStateWfU_only_main_os_of_not_multi hwf hnotmulti hts' hrun'
      subst htid'_eq
      -- Instantiate the successor wand with `mainTid`, `ms'_raw`, and `⟨hlive_main, hstep⟩`
      have hopen :
          iprop(wsat (Extra := Extra) ∗ ownE ∅ ∗ ownLcAuth 0 ∗
            (⌜ThreadCanStepOrDoneU prog ms mainTid⌝ ∗
             ∀ (os : Tid) (ms2 : MtState),
               ⌜liveOsTid ms mainTid = some os ∧ MtStep prog ms.ms os ms2⌝ -∗
               (emp -∗ |={∅, ⊤}=> (∃ ms' : GhostMtState,
                 ⌜ms'.ms = ms2 ∧ GhostMtStepRel ms ms' mainTid⌝ ∗
                 MtStateInterpStop prog stop ms' (tr ++ mtStepEffects prog ms.ms os ms2) ∗
                 threadContOf .tot (singleReachCarrier prog stop dq_keep) mainTid ⊤ (threadNextU ms' mainTid) ∗
                 wokenRegsPoolU ms ms' mainTid (ms.nextTid - 1) ∗
                 (if ms'.nextTid > ms.nextTid then
                   threadContU .tot (singleReachCarrier prog stop dq_keep) ms' ms.nextTid ⊤
                  else emp)))) ∗
            singleThread dq_keep) ⊢
          iprop(wsat ∗ ownE ∅ ∗ ownLcAuth 0 ∗
            (|={∅, ⊤}=> (∃ ms' : GhostMtState,
              ⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' mainTid⌝ ∗
              MtStateInterpStop prog stop ms' (tr ++ mtStepEffects prog ms.ms mainTid ms'_raw) ∗
              threadContOf .tot (singleReachCarrier prog stop dq_keep) mainTid ⊤ (threadNextU ms' mainTid) ∗
              wokenRegsPoolU ms ms' mainTid (ms.nextTid - 1) ∗
              (if ms'.nextTid > ms.nextTid then
                threadContU .tot (singleReachCarrier prog stop dq_keep) ms' ms.nextTid ⊤
               else emp))) ∗
            singleThread dq_keep) := by
        refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono ?_ .rfl)))
        refine Iris.BI.sep_elim_right.trans ((Iris.BI.forall_elim mainTid).trans ((Iris.BI.forall_elim ms'_raw).trans ?_))
        refine ((Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl (Iris.BI.pure_intro ⟨hlive_main, hstep⟩))).trans
          (Iris.BI.wand_elim .rfl)).trans ?_
        exact Iris.BI.sep_emp.mpr.trans (Iris.BI.wand_elim .rfl)
      obtain ⟨y2, hy2⟩ := fupd_elim_holds (E1 := ∅) (E2 := ⊤) (hopen (m' + 1) y1 hy1R)
      let tr' := tr ++ mtStepEffects prog ms.ms mainTid ms'_raw
      obtain ⟨ms', hy2_ex⟩ := sep_exists_pull3_holds hy2
      have hms'_eq : ms'.ms = ms'_raw := by
        have he :
            iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth 0 ∗
              (⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' mainTid⌝ ∗
               MtStateInterpStop prog stop ms' tr' ∗
               threadContOf .tot (singleReachCarrier prog stop dq_keep) mainTid ⊤ (threadNextU ms' mainTid) ∗
               wokenRegsPoolU ms ms' mainTid (ms.nextTid - 1) ∗
               (if ms'.nextTid > ms.nextTid then
                 threadContU .tot (singleReachCarrier prog stop dq_keep) ms' ms.nextTid ⊤
                else emp)) ∗
              singleThread dq_keep) ⊢ ⌜ms'.ms = ms'_raw⌝ :=
          Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
            (Iris.BI.sep_elim_left.trans (Iris.BI.sep_elim_left.trans (Iris.BI.pure_mono And.left)))))
        exact he (m' + 1) y2 hy2_ex
      have hy2_body :
          iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth 0 ∗
            (MtStateInterpStop prog stop ms' tr' ∗
             threadContOf .tot (singleReachCarrier prog stop dq_keep) mainTid ⊤ (threadNextU ms' mainTid) ∗
             wokenRegsPoolU ms ms' mainTid (ms.nextTid - 1) ∗
             (if ms'.nextTid > ms.nextTid then
               threadContU .tot (singleReachCarrier prog stop dq_keep) ms' ms.nextTid ⊤
              else emp)) ∗
            singleThread dq_keep) (m' + 1) y2 := by
        have hdrop_rel :
            iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth 0 ∗
              (⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' mainTid⌝ ∗
               MtStateInterpStop prog stop ms' tr' ∗
               threadContOf .tot (singleReachCarrier prog stop dq_keep) mainTid ⊤ (threadNextU ms' mainTid) ∗
               wokenRegsPoolU ms ms' mainTid (ms.nextTid - 1) ∗
               (if ms'.nextTid > ms.nextTid then
                 threadContU .tot (singleReachCarrier prog stop dq_keep) ms' ms.nextTid ⊤
                else emp)) ∗
              singleThread dq_keep) ⊢
            iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth 0 ∗
              (MtStateInterpStop prog stop ms' tr' ∗
               threadContOf .tot (singleReachCarrier prog stop dq_keep) mainTid ⊤ (threadNextU ms' mainTid) ∗
               wokenRegsPoolU ms ms' mainTid (ms.nextTid - 1) ∗
               (if ms'.nextTid > ms.nextTid then
                 threadContU .tot (singleReachCarrier prog stop dq_keep) ms' ms.nextTid ⊤
                else emp)) ∗
              singleThread dq_keep) :=
          Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
            (Iris.BI.sep_mono Iris.BI.sep_elim_right .rfl)))
        exact hdrop_rel (m' + 1) y2 hy2_ex
      have hmeta' :
          iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth 0 ∗
            (MtStateInterpStop prog stop ms' tr' ∗
             threadContOf .tot (singleReachCarrier prog stop dq_keep) mainTid ⊤ (threadNextU ms' mainTid) ∗
             wokenRegsPoolU ms ms' mainTid (ms.nextTid - 1) ∗
             (if ms'.nextTid > ms.nextTid then
               threadContU .tot (singleReachCarrier prog stop dq_keep) ms' ms.nextTid ⊤
              else emp)) ∗
            singleThread dq_keep) ⊢
            ⌜MtStateWfU ms' ∧ (ms'.procStatus = .Running ∨ stop ms'.ms tr') ∧ mtIsMultiThreaded ms' = false⌝ := by
        refine Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans ?_))
        exact (Iris.BI.sep_mono Iris.BI.sep_elim_left .rfl).trans mtStateInterpStop_extract_single
      obtain ⟨hwf', hrun_or_stop', _⟩ := hmeta' (m' + 1) y2 hy2_body
      cases hge' : ms'.shared.groupExit with
      | some st =>
        rcases hrun_or_stop' with hrun' | hstop'
        · exfalso
          have hne := (mtStateWfU_procStatus_running_iff hwf').mp hrun'
          rw [hge'] at hne; cases hne
        · rw [hms'_eq] at hstop'
          exact MtStepReachesTrace.here hstop'
      | none =>
        obtain ⟨ts', hts', hrun'⟩ := hwf'.2.2.2.2.2.2.1 hge'
        cases hfw' : ts'.futexWait with
        | some uaddr =>
          exfalso
          have htn : threadNextU ms' mainTid = .blocked ts'.pc (machineRegsOfThread ts') := by
            rw [threadNextU_eq]; simp [hge', hts', hrun', execStatus_beq_running, hfw']
          have hbot :
              iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth 0 ∗
                (MtStateInterpStop prog stop ms' tr' ∗
                 threadContOf .tot (singleReachCarrier prog stop dq_keep) mainTid ⊤ (threadNextU ms' mainTid) ∗
                 wokenRegsPoolU ms ms' mainTid (ms.nextTid - 1) ∗
                 (if ms'.nextTid > ms.nextTid then
                   threadContU .tot (singleReachCarrier prog stop dq_keep) ms' ms.nextTid ⊤
                  else emp)) ∗
                singleThread dq_keep) ⊢ (⌜False⌝ : MtIPropFor Extra) := by
            rw [htn, threadContOf_blocked_tot]
            refine Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
              (Iris.BI.sep_elim_left.trans (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_left))))
          exact hbot (m' + 1) y2 hy2_body
        | none =>
          have htn : threadNextU ms' mainTid = .runnable ts'.pc := by
            rw [threadNextU_eq]; simp [hge', hts', hrun', execStatus_beq_running, hfw']
          have hih :
              iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth 0 ∗
                (MtStateInterpStop prog stop ms' tr' ∗
                 threadContOf .tot (singleReachCarrier prog stop dq_keep) mainTid ⊤ (threadNextU ms' mainTid) ∗
                 wokenRegsPoolU ms ms' mainTid (ms.nextTid - 1) ∗
                 (if ms'.nextTid > ms.nextTid then
                   threadContU .tot (singleReachCarrier prog stop dq_keep) ms' ms.nextTid ⊤
                  else emp)) ∗
                singleThread dq_keep) ⊢
                ◇ ⌜MtStepReachesTrace prog stop ms'.ms tr'⌝ := by
            rw [htn, threadContOf_runnable]
            have hpack :
                iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth 0 ∗
                  (MtStateInterpStop prog stop ms' tr' ∗
                   singleReachCarrier prog stop dq_keep mainTid ⊤ ts'.pc ∗
                   wokenRegsPoolU ms ms' mainTid (ms.nextTid - 1) ∗
                   (if ms'.nextTid > ms.nextTid then
                     threadContU .tot (singleReachCarrier prog stop dq_keep) ms' ms.nextTid ⊤
                    else emp)) ∗
                  singleThread dq_keep) ⊢
                iprop(((((singleReachCarrier prog stop dq_keep mainTid ⊤ ts'.pc ∗ wsat) ∗
                         ownE ⊤) ∗ ownLcAuth 0) ∗ MtStateInterpStop prog stop ms' tr') ∗
                      singleThread dq_keep) := by
              have hdrop :
                  iprop(MtStateInterpStop (Extra := Extra) prog stop ms' tr' ∗
                        singleReachCarrier prog stop dq_keep mainTid ⊤ ts'.pc ∗
                        wokenRegsPoolU ms ms' mainTid (ms.nextTid - 1) ∗
                        (if ms'.nextTid > ms.nextTid then
                          threadContU .tot (singleReachCarrier prog stop dq_keep) ms' ms.nextTid ⊤
                         else emp)) ⊢
                    iprop(singleReachCarrier prog stop dq_keep mainTid ⊤ ts'.pc ∗
                          MtStateInterpStop prog stop ms' tr') :=
                (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_left).trans Iris.BI.sep_comm.mp
              refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
                (Iris.BI.sep_mono hdrop .rfl)))).trans ?_
              exact sep_re_r5_to_l6 _ _ _ _ _ _
            refine hpack.trans ?_
            have happ :
                singleReachCarrier (Extra := Extra) prog stop dq_keep mainTid ⊤ ts'.pc ⊢
                  iprop(wsat -∗ ownE ⊤ -∗ ownLcAuth 0 -∗
                        MtStateInterpStop prog stop ms' tr' -∗ singleThread dq_keep -∗
                        ◇ ⌜MtStepReachesTrace prog stop ms'.ms tr'⌝) := by
              unfold singleReachCarrier
              refine ((Iris.BI.and_intro .rfl (Iris.BI.pure_intro ⟨rfl, rfl⟩)).trans (Iris.BI.imp_elim .rfl)).trans ?_
              refine ((Iris.BI.forall_elim ms').trans (Iris.BI.forall_elim tr')).trans ?_
              refine ((Iris.BI.and_intro .rfl (Iris.BI.pure_intro hge')).trans (Iris.BI.imp_elim .rfl)).trans ?_
              exact (Iris.BI.and_intro .rfl (Iris.BI.pure_intro ⟨ts', hts', hrun', rfl, hfw'⟩)).trans
                (Iris.BI.imp_elim .rfl)
            refine (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono
              (Iris.BI.sep_mono happ .rfl) .rfl) .rfl) .rfl) .rfl).trans ?_
            refine (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono
              (Iris.BI.wand_elim .rfl) .rfl) .rfl) .rfl) .rfl).trans ?_
            refine (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono
              (Iris.BI.wand_elim .rfl) .rfl) .rfl) .rfl).trans ?_
            refine (Iris.BI.sep_mono (Iris.BI.sep_mono
              (Iris.BI.wand_elim .rfl) .rfl) .rfl).trans ?_
            refine (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans ?_
            exact Iris.BI.wand_elim .rfl
          have hreach := except0_elim_holds (hih (m' + 1) y2 hy2_body)
          rw [hms'_eq] at hreach
          exact hreach

/-- **Theorem 4.1 (General Single-Threaded Total-Correctness Adequacy over arbitrary single-threaded
    `ms0`, arbitrary `prog`, arbitrary `stop`, and any valid split `✓ (dq_user • dq_keep)`)**:
    proves `MtStepReachesTrace prog stop ms0.ms []` at constant step-index `n = 1` via `twpStop_ind`. -/
theorem single_twpStop_adequacy_mt {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {ms0 : GhostMtState} {ts0 : ThreadState} {f0 : MtMachineFrag} {rem : Nat}
    {dq_user dq_keep : Iris.DFrac}
    (hdq : ✓ (dq_user • dq_keep))
    (hwf0 : MtStateWfU ms0)
    (hnotmulti0 : mtIsMultiThreaded ms0 = false)
    (hge0 : ms0.shared.groupExit = none)
    (hts0 : ms0.threads mainTid = some ts0)
    (hrun0 : ts0.status = .Running)
    (hfw0 : ts0.futexWait = none)
    (hva0 : UserVaMapped ms0.shared.mem)
    (hsig0 : MtSigStateInv ms0)
    (hrel0 : MtMachineRelProp ms0 f0)
    (hdisc0 : MtTpidrDiscardOnly f0)
    (hdit0 : MtDitRel ms0 f0)
    (htwp : iprop(singleThread dq_user ∗ ownMtFrag f0 ∗ effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred rem) ⊢
      |={⊤,⊤}=> twpStop (Extra := Extra) prog stop mainTid ⊤ ts0.pc)
    (hmon0 : MtExclMonUnknownOnly f0 := by first | assumption | exact mtExclMonUnknownOnly_unit)
    (hfpcr0 : MtFpcrInv ms0 := by
      first
      | assumption
      | (exact (mtFpcrInv_ofSingle_iff _).mpr rfl)
      | (exact (mtFpcrInv_ofSingle_iff _).mpr
          (by apply _root_.AtomSep.MtIris.loadState_fpcr_of_eq_u; (with_reducible assumption); rfl)))
    (hmov0 : MtMovprfxInv ms0 := by
      first
      | assumption
      | (exact (mtMovprfxInv_ofSingle_iff _).mpr rfl)
      | (exact (mtMovprfxInv_ofSingle_iff _).mpr
          (by apply _root_.AtomSep.MtIris.loadState_pendingMovprfx_of_eq_u; (with_reducible assumption); rfl)))
    (hhw0 : MtHwMonRel .conc ms0 f0 := by
      first | assumption | exact mtHwMonRel_unit .conc _) :
    MtStepReachesTrace prog stop ms0.ms [] := by
  have hview0 : MtMachineViewRel 0 (DiscreteVal.mk (ExecMode.conc, false, ms0)) f0 :=
    ⟨hva0, hsig0, hrel0, (fun _ => ⟨hdisc0, hdit0, hmon0⟩), (fun ht => nomatch ht), hfpcr0, hmov0, hhw0⟩
  let x0 : ValidAt (IResUR (MtGF Extra)) 1 :=
    ⟨initMtResUDq ms0 f0 0 rem (dq_user • dq_keep) none,
     initMtResUDq_validN hview0 hdq 1 (Nat.lt_of_lt_of_le (by decide : mainTid < 2) hwf0.1)⟩
  have hsi0 :
      iprop(ownMtStateAuth (Extra := Extra) ms0 ∗ ownSpawnAuth false ∗
            (ownTraceChanAuth [] rem ∗ ownExclMonAuth ms0)) ⊢
        MtStateInterpStop prog stop ms0 [] := by
    have hrun_proc : ms0.procStatus = .Running := (mtStateWfU_procStatus_running_iff hwf0).mpr hge0
    have hintro := mtStateInterpStop_intro (Extra := Extra) (prog := prog) (stop := stop)
      (tr := []) hwf0 (Or.inl hrun_proc)
    rw [hnotmulti0, hge0] at hintro
    simp only [Option.isNone_none, ↓reduceIte] at hintro
    refine Iris.BI.Entails.trans ?_ hintro
    refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_)
    refine (Iris.BI.sep_mono (Iris.BI.exists_intro rem) .rfl).trans ?_
    exact Iris.BI.sep_mono .rfl (Iris.BI.emp_sep.mpr.trans
      (Iris.BI.sep_mono (blockedRegsPoolU_single_awake hwf0 hnotmulti0 hts0 hfw0) .rfl))
  have hinit_ent :
      (UPred.ownM (M := IResUR (MtGF Extra)) (initMtResUDq ms0 f0 0 rem (dq_user • dq_keep) none) :
        MtIPropFor Extra) ⊢
        iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth 0 ∗
          (|={⊤,⊤}=> twpStop (Extra := Extra) prog stop mainTid ⊤ ts0.pc) ∗
          (MtStateInterpStop prog stop ms0 [] ∗ singleThread dq_keep)) := by
    refine (ownM_initMtResUDq_entails ms0 f0 0 rem (dq_user • dq_keep)).trans ?_
    rw [singleThread_op dq_user dq_keep]
    refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_))
    have htwp' :
        iprop(singleThread (Extra := Extra) dq_user ∗ ownMtFrag f0 ∗
              (effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred rem) ∗ exclMonAt mainTid none) ⊢
          |={⊤,⊤}=> twpStop (Extra := Extra) prog stop mainTid ⊤ ts0.pc :=
      (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_left)).trans htwp
    exact (sep_re_init_single _ _ _ _ _ _).trans (Iris.BI.sep_mono htwp' (Iris.BI.sep_mono hsi0 .rfl))
  obtain ⟨x1, hx1⟩ := fupd_elim_holds (E1 := ⊤) (E2 := ⊤) (hinit_ent 1 x0 (ORA.ordN_refl _))
  -- Apply `twpStop_ind` with `singleReachCarrier`
  have hfin :
      iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth 0 ∗
        twpStop prog stop mainTid ⊤ ts0.pc ∗
        (MtStateInterpStop prog stop ms0 [] ∗ singleThread dq_keep)) ⊢
        ◇ ⌜MtStepReachesTrace prog stop ms0.ms []⌝ := by
    have hcar : twpStop (Extra := Extra) prog stop mainTid ⊤ ts0.pc ⊢
        singleReachCarrier prog stop dq_keep mainTid ⊤ ts0.pc :=
      twpStop_ind (singleReachCarrier_step prog stop dq_keep) mainTid ⊤ ts0.pc
    have happ :
        singleReachCarrier (Extra := Extra) prog stop dq_keep mainTid ⊤ ts0.pc ⊢
          iprop(wsat -∗ ownE ⊤ -∗ ownLcAuth 0 -∗
                MtStateInterpStop prog stop ms0 [] -∗ singleThread dq_keep -∗
                ◇ ⌜MtStepReachesTrace prog stop ms0.ms []⌝) := by
      unfold singleReachCarrier
      refine ((Iris.BI.and_intro .rfl (Iris.BI.pure_intro ⟨rfl, rfl⟩)).trans (Iris.BI.imp_elim .rfl)).trans ?_
      refine ((Iris.BI.forall_elim ms0).trans (Iris.BI.forall_elim [])).trans ?_
      refine ((Iris.BI.and_intro .rfl (Iris.BI.pure_intro hge0)).trans (Iris.BI.imp_elim .rfl)).trans ?_
      exact (Iris.BI.and_intro .rfl (Iris.BI.pure_intro ⟨ts0, hts0, hrun0, rfl, hfw0⟩)).trans
        (Iris.BI.imp_elim .rfl)
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr))).trans ?_
    refine (sep_re_r5_to_l6 _ _ _ _ _ _).trans ?_
    refine (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono
      (Iris.BI.sep_mono (hcar.trans happ) .rfl) .rfl) .rfl) .rfl) .rfl).trans ?_
    refine (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono
      (Iris.BI.wand_elim .rfl) .rfl) .rfl) .rfl) .rfl).trans ?_
    refine (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono
      (Iris.BI.wand_elim .rfl) .rfl) .rfl) .rfl).trans ?_
    refine (Iris.BI.sep_mono (Iris.BI.sep_mono
      (Iris.BI.wand_elim .rfl) .rfl) .rfl).trans ?_
    refine (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans ?_
    exact Iris.BI.wand_elim .rfl
  exact except0_elim_holds (hfin 1 x1 hx1)

/-- **Theorem 4.1 (Single-Threaded `twpStop` Adequacy with `singleThread .discard`)**:
    for `MtState.ofSingle s0`, derives `MtStepReachesTrace prog stop (MtState.ofSingle s0) []`. -/
theorem single_twpStop_adequacy {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {s0 : Arm64.State} {f0 : MtMachineFrag} {rem : Nat}
    (hrun : s0.status = .Running)
    (hva : UserVaMapped s0.mem)
    (hsig : SigStateInvCore s0.os)
    (hrel : MtMachineRelProp (GhostMtState.ofSingle s0) f0)
    (hdisc : MtTpidrDiscardOnly f0)
    (hdit : MtDitRel (GhostMtState.ofSingle s0) f0)
    (htwp : iprop(singleThread .discard ∗ ownMtFrag f0 ∗ effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred rem) ⊢
      |={⊤,⊤}=> twpStop (Extra := Extra) prog stop mainTid ⊤ s0.pc)
    (hmon : MtExclMonUnknownOnly f0 := by first | assumption | exact mtExclMonUnknownOnly_unit)
    (hfpcr : s0.fpcr = 0#32 := by
      first
      | assumption
      | rfl
      | (apply _root_.AtomSep.MtIris.loadState_fpcr_of_eq_u; (with_reducible assumption); rfl))
    (hmov : s0.sve.pendingMovprfx = none := by
      first
      | assumption
      | rfl
      | (apply _root_.AtomSep.MtIris.loadState_pendingMovprfx_of_eq_u; (with_reducible assumption); rfl))
    (hhw : MtHwMonRel .conc (GhostMtState.ofSingle s0) f0 := by
      first | assumption | exact mtHwMonRel_unit .conc _) :
    MtStepReachesTrace prog stop (MtState.ofSingle s0) [] :=
  single_twpStop_adequacy_mt (ms0 := GhostMtState.ofSingle s0) (ts0 := ThreadState.ofSingle s0)
    (dq_user := .discard) (dq_keep := .discard)
    (by rw [Iris.DFrac.op_discard]; exact Iris.DFrac.valid_discard)
    (mtStateWfU_ofSingle hrun)
    (by simp [mtIsMultiThreaded, GhostMtState.ofSingle, GhostMtState.nextTid, mainTid])
    (by simp [GhostMtState.ofSingle, GhostMtState.shared, MtState.ofSingle, SharedState.ofSingle, hrun])
    (by simp [GhostMtState.threads_ofSingle])
    hrun
    rfl
    hva
    ((mtSigStateInv_ofSingle_iff s0).mpr hsig)
    hrel hdisc hdit htwp hmon ((mtFpcrInv_ofSingle_iff s0).mpr hfpcr)
    ((mtMovprfxInv_ofSingle_iff s0).mpr hmov) hhw

/-- **Theorem 4.1 (Fractional Single-Threaded `twpStop` Adequacy)**:
    gives the user `singleThread (.own q)` for any strict fraction `q < 1` (`✓ (.own q • .discard)`),
    allowing the user to also discard it to `singleThread .discard` via `St-Discard` while keeping
    single-threadedness enforced throughout adequacy. -/
theorem single_twpStop_adequacy_frac {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {s0 : Arm64.State} {f0 : MtMachineFrag} {rem : Nat} {q : Iris.Qp}
    (hq : ✓ (Iris.DFrac.own q • Iris.DFrac.discard))
    (hrun : s0.status = .Running)
    (hva : UserVaMapped s0.mem)
    (hsig : SigStateInvCore s0.os)
    (hrel : MtMachineRelProp (GhostMtState.ofSingle s0) f0)
    (hdisc : MtTpidrDiscardOnly f0)
    (hdit : MtDitRel (GhostMtState.ofSingle s0) f0)
    (htwp : iprop(singleThread (.own q) ∗ ownMtFrag f0 ∗ effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred rem) ⊢
      |={⊤,⊤}=> twpStop (Extra := Extra) prog stop mainTid ⊤ s0.pc)
    (hmon : MtExclMonUnknownOnly f0 := by first | assumption | exact mtExclMonUnknownOnly_unit)
    (hfpcr : s0.fpcr = 0#32 := by
      first
      | assumption
      | rfl
      | (apply _root_.AtomSep.MtIris.loadState_fpcr_of_eq_u; (with_reducible assumption); rfl))
    (hmov : s0.sve.pendingMovprfx = none := by
      first
      | assumption
      | rfl
      | (apply _root_.AtomSep.MtIris.loadState_pendingMovprfx_of_eq_u; (with_reducible assumption); rfl))
    (hhw : MtHwMonRel .conc (GhostMtState.ofSingle s0) f0 := by
      first | assumption | exact mtHwMonRel_unit .conc _) :
    MtStepReachesTrace prog stop (MtState.ofSingle s0) [] :=
  single_twpStop_adequacy_mt (ms0 := GhostMtState.ofSingle s0) (ts0 := ThreadState.ofSingle s0)
    (dq_user := .own q) (dq_keep := .discard)
    hq
    (mtStateWfU_ofSingle hrun)
    (by simp [mtIsMultiThreaded, GhostMtState.ofSingle, GhostMtState.nextTid, mainTid])
    (by simp [GhostMtState.ofSingle, GhostMtState.shared, MtState.ofSingle, SharedState.ofSingle, hrun])
    (by simp [GhostMtState.threads_ofSingle])
    hrun
    rfl
    hva
    ((mtSigStateInv_ofSingle_iff s0).mpr hsig)
    hrel hdisc hdit htwp hmon ((mtFpcrInv_ofSingle_iff s0).mpr hfpcr)
    ((mtMovprfxInv_ofSingle_iff s0).mpr hmov) hhw

/-- **Theorem 4.1 Corollary (`twp` → `ProcessRunsToOutcome`)**:
    single-threaded total-correctness adequacy for first-class `TermOutcome`. -/
theorem single_twp_outcome_adequacy {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {Φ : TermOutcome → List Arm64.Effect → Prop}
    {s0 : Arm64.State} {f0 : MtMachineFrag} {rem : Nat}
    (hrun : s0.status = .Running)
    (hva : UserVaMapped s0.mem)
    (hsig : SigStateInvCore s0.os)
    (hrel : MtMachineRelProp (GhostMtState.ofSingle s0) f0)
    (hdisc : MtTpidrDiscardOnly f0)
    (hdit : MtDitRel (GhostMtState.ofSingle s0) f0)
    (htwp : iprop(singleThread .discard ∗ ownMtFrag f0 ∗ effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred rem) ⊢
      |={⊤,⊤}=> twp (Extra := Extra) prog Φ mainTid ⊤ s0.pc)
    (hmon : MtExclMonUnknownOnly f0 := by first | assumption | exact mtExclMonUnknownOnly_unit)
    (hfpcr : s0.fpcr = 0#32 := by
      first
      | assumption
      | rfl
      | (apply _root_.AtomSep.MtIris.loadState_fpcr_of_eq_u; (with_reducible assumption); rfl))
    (hmov : s0.sve.pendingMovprfx = none := by
      first
      | assumption
      | rfl
      | (apply _root_.AtomSep.MtIris.loadState_pendingMovprfx_of_eq_u; (with_reducible assumption); rfl))
    (hhw : MtHwMonRel .conc (GhostMtState.ofSingle s0) f0 := by
      first | assumption | exact mtHwMonRel_unit .conc _) :
    Arm64.Process.ProcessRunsToOutcome prog (MtState.ofSingle s0) Φ := by
  rw [twp_eq, twpGen_eq] at htwp
  exact single_twpStop_adequacy hrun hva hsig hrel hdisc hdit htwp hmon hfpcr hmov hhw

/-- **Theorem 4.1 Corollary (`twpGen` → `ProcessRunsTo`)**:
    single-threaded total-correctness adequacy supporting arbitrary state-dependent `oom` and
    `tracePost`. -/
theorem single_twp_processRunsTo_adequacy {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {post : ProcessOutcome → Prop}
    {oom : MtState → Prop}
    {tracePost : ProcessOutcome → List Arm64.Effect → Prop}
    {s0 : Arm64.State} {f0 : MtMachineFrag} {rem : Nat}
    (hrun : s0.status = .Running)
    (hva : UserVaMapped s0.mem)
    (hsig : SigStateInvCore s0.os)
    (hrel : MtMachineRelProp (GhostMtState.ofSingle s0) f0)
    (hdisc : MtTpidrDiscardOnly f0)
    (hdit : MtDitRel (GhostMtState.ofSingle s0) f0)
    (htwp : iprop(singleThread .discard ∗ ownMtFrag f0 ∗ effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred rem) ⊢
      |={⊤,⊤}=> twpGen (Extra := Extra) prog
        (fun ms term tr => match term with
          | .exited out => post out ∧ tracePost out tr
          | .oom _ => oom ms) mainTid ⊤ s0.pc)
    (hmon : MtExclMonUnknownOnly f0 := by first | assumption | exact mtExclMonUnknownOnly_unit)
    (hfpcr : s0.fpcr = 0#32 := by
      first
      | assumption
      | rfl
      | (apply _root_.AtomSep.MtIris.loadState_fpcr_of_eq_u; (with_reducible assumption); rfl))
    (hmov : s0.sve.pendingMovprfx = none := by
      first
      | assumption
      | rfl
      | (apply _root_.AtomSep.MtIris.loadState_pendingMovprfx_of_eq_u; (with_reducible assumption); rfl))
    (hhw : MtHwMonRel .conc (GhostMtState.ofSingle s0) f0 := by
      first | assumption | exact mtHwMonRel_unit .conc _) :
    Arm64.Process.ProcessRunsTo prog (MtState.ofSingle s0) post oom tracePost := by
  rw [twpGen_eq] at htwp
  refine mtStepReachesTrace_mono (single_twpStop_adequacy hrun hva hsig hrel hdisc hdit htwp hmon hfpcr hmov hhw) ?_
  intro msf trf ⟨term, hterm, hΦ⟩
  rcases hterm with ⟨out, hto, rfl⟩ | ⟨hoom, rfl⟩
  · exact Or.inl ⟨out, hto, hΦ⟩
  · exact Or.inr ⟨hoom, hΦ⟩

/-- **Theorem 4.1 Corollary (`twp` → `ProcessRunsTo` with `oom := fun _ => False`)**. -/
theorem single_twp_processRunsTo_noOom_adequacy {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {post : ProcessOutcome → Prop}
    {tracePost : ProcessOutcome → List Arm64.Effect → Prop}
    {s0 : Arm64.State} {f0 : MtMachineFrag} {rem : Nat}
    (hrun : s0.status = .Running)
    (hva : UserVaMapped s0.mem)
    (hsig : SigStateInvCore s0.os)
    (hrel : MtMachineRelProp (GhostMtState.ofSingle s0) f0)
    (hdisc : MtTpidrDiscardOnly f0)
    (hdit : MtDitRel (GhostMtState.ofSingle s0) f0)
    (htwp : iprop(singleThread .discard ∗ ownMtFrag f0 ∗ effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred rem) ⊢
      |={⊤,⊤}=> twp (Extra := Extra) prog
        (fun term tr => match term with
          | .exited out => post out ∧ tracePost out tr
          | .oom _ => False) mainTid ⊤ s0.pc)
    (hmon : MtExclMonUnknownOnly f0 := by first | assumption | exact mtExclMonUnknownOnly_unit)
    (hfpcr : s0.fpcr = 0#32 := by
      first
      | assumption
      | rfl
      | (apply _root_.AtomSep.MtIris.loadState_fpcr_of_eq_u; (with_reducible assumption); rfl))
    (hmov : s0.sve.pendingMovprfx = none := by
      first
      | assumption
      | rfl
      | (apply _root_.AtomSep.MtIris.loadState_pendingMovprfx_of_eq_u; (with_reducible assumption); rfl))
    (hhw : MtHwMonRel .conc (GhostMtState.ofSingle s0) f0 := by
      first | assumption | exact mtHwMonRel_unit .conc _) :
    Arm64.Process.ProcessRunsTo prog (MtState.ofSingle s0) post (fun _ => False) tracePost := by
  rw [twp_eq] at htwp
  exact single_twp_processRunsTo_adequacy hrun hva hsig hrel hdisc hdit htwp hmon hfpcr hmov hhw

private theorem arm64_loadState_of_ok {img : ElfImage} {inputs : ProcessInputs} {s0 : Arm64.State}
    (h : img.loadState inputs = .ok s0) :
    arm64Machine.loadState img inputs = .ok (MtState.ofSingle s0) := by
  change (img.loadState inputs).map MtState.ofSingle = .ok (MtState.ofSingle s0)
  rw [h]; rfl

/-- **Theorem 4.1 Corollary (`twp` → `ElfRunsToOutcome`)**. -/
theorem single_twp_elfRunsToOutcome_adequacy {Extra : Nat → Iris.GFunctor}
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop}
    {Φ : ProcessInputs → TermOutcome → List Arm64.Effect → Prop}
    {prog : Arm64.Program}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hrun : ∀ cpu, cpuPre cpu → ∀ inputs, pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      ∃ (s0 : Arm64.State) (f0 : MtMachineFrag) (rem : Nat),
        img.loadState inputs cpu = .ok s0 ∧
        s0.status = .Running ∧
        UserVaMapped s0.mem ∧
        SigStateInvCore s0.os ∧
        MtMachineRelProp (GhostMtState.ofSingle s0) f0 ∧
        MtTpidrDiscardOnly f0 ∧
        MtDitRel (GhostMtState.ofSingle s0) f0 ∧
        MtExclMonUnknownOnly f0 ∧
        MtHwMonRel .conc (GhostMtState.ofSingle s0) f0 ∧
        (iprop(singleThread .discard ∗ ownMtFrag f0 ∗ effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred rem) ⊢
          |={⊤,⊤}=> twp (Extra := Extra) prog (Φ inputs) mainTid ⊤ s0.pc)) :
    Arm64.Process.ElfRunsToOutcome elfBytes pre Φ prog cpuPre := by
  refine ⟨img, hparse, fun cpu hcpu inputs hpre hauxv => ?_⟩
  obtain ⟨s0, f0, rem, hload, hst, hva, hsig, hrel, hdisc, hdit, hmon, hhw, htwp⟩ := hrun cpu hcpu inputs hpre hauxv
  exact ⟨s0, hload,
    single_twp_outcome_adequacy hst hva hsig hrel hdisc hdit htwp hmon (loadState_fpcr_u hload)
      (loadState_pendingMovprfx_u hload) hhw⟩

/-- **Theorem 4.1 Corollary (`twpGen` → `ElfRunsTo`)**. -/
theorem single_twp_elfRunsTo_adequacy {Extra : Nat → Iris.GFunctor}
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop}
    {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {prog : Arm64.Program}
    {tracePost : ProcessInputs → ProcessOutcome → List Arm64.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hrun : ∀ cpu, cpuPre cpu → ∀ inputs, pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      ∃ (s0 : Arm64.State) (f0 : MtMachineFrag) (rem : Nat),
        img.loadState inputs cpu = .ok s0 ∧
        s0.status = .Running ∧
        UserVaMapped s0.mem ∧
        SigStateInvCore s0.os ∧
        MtMachineRelProp (GhostMtState.ofSingle s0) f0 ∧
        MtTpidrDiscardOnly f0 ∧
        MtDitRel (GhostMtState.ofSingle s0) f0 ∧
        MtExclMonUnknownOnly f0 ∧
        MtHwMonRel .conc (GhostMtState.ofSingle s0) f0 ∧
        (iprop(singleThread .discard ∗ ownMtFrag f0 ∗ effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred rem) ⊢
          |={⊤,⊤}=> twpGen (Extra := Extra) prog
            (fun ms term tr => match term with
              | .exited out => post inputs out ∧ tracePost inputs out tr
              | .oom _ => oom inputs ms) mainTid ⊤ s0.pc)) :
    Arm64.Process.ElfRunsTo elfBytes pre post oom prog tracePost cpuPre := by
  refine ⟨img, hparse, fun cpu hcpu inputs hpre hauxv => ?_⟩
  obtain ⟨s0, f0, rem, hload, hst, hva, hsig, hrel, hdisc, hdit, hmon, hhw, htwp⟩ := hrun cpu hcpu inputs hpre hauxv
  exact ⟨s0, hload,
    single_twp_processRunsTo_adequacy hst hva hsig hrel hdisc hdit htwp hmon (loadState_fpcr_u hload)
      (loadState_pendingMovprfx_u hload) hhw⟩

/-! ## 3. Theorem 4.2 — Multi-Threaded Partial-Correctness Adequacy (`wp` + `£ 1`) -/

/-- Thread-pool separating conjunction over `1 ≤ t ≤ k` for `wpGen prog Φ_exit`. -/
private def threadPoolWpU {Extra : Nat → Iris.GFunctor}
    (prog : Arm64.Program)
    (Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop)
    (ms : GhostMtState) : Nat → MtIPropFor Extra
  | 0 => iprop(emp)
  | k + 1 => iprop(threadPoolWpU prog Φ_exit ms k ∗ threadContU .div (wpGen prog Φ_exit) ms (k + 1) ⊤)

/-- Thread-pool separating conjunction over `1 ≤ t ≤ k` skipping thread `skip`. -/
private def threadPoolWpSkipU {Extra : Nat → Iris.GFunctor}
    (prog : Arm64.Program)
    (Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop)
    (ms : GhostMtState) (skip : Tid) : Nat → MtIPropFor Extra
  | 0 => iprop(emp)
  | k + 1 =>
    iprop(threadPoolWpSkipU prog Φ_exit ms skip k ∗
      (if k + 1 = skip then (iprop(emp) : MtIPropFor Extra)
       else threadContU .div (wpGen prog Φ_exit) ms (k + 1) ⊤))

private theorem threadPoolWpSkipU_eq_of_lt {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {ms : GhostMtState} {skip k : Nat} (hlt : k < skip) :
    threadPoolWpSkipU (Extra := Extra) prog Φ_exit ms skip k = threadPoolWpU prog Φ_exit ms k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have hne : m + 1 ≠ skip := by omega
    change iprop(threadPoolWpSkipU prog Φ_exit ms skip m ∗
        (if m + 1 = skip then (iprop(emp) : MtIPropFor Extra)
         else threadContU .div (wpGen prog Φ_exit) ms (m + 1) ⊤)) =
      iprop(threadPoolWpU prog Φ_exit ms m ∗ threadContU .div (wpGen prog Φ_exit) ms (m + 1) ⊤)
    rw [ih (by omega), ite_eq_right (fun h => absurd h hne)]

private theorem threadPoolWpU_split {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {ms : GhostMtState} {k tid : Nat} (h1 : 1 ≤ tid) (hle : tid ≤ k) :
    threadPoolWpU (Extra := Extra) prog Φ_exit ms k ⊣⊢
      iprop(threadContU .div (wpGen prog Φ_exit) ms tid ⊤ ∗ threadPoolWpSkipU prog Φ_exit ms tid k) := by
  induction k with
  | zero => omega
  | succ m ih =>
    change iprop(threadPoolWpU prog Φ_exit ms m ∗ threadContU .div (wpGen prog Φ_exit) ms (m + 1) ⊤) ⊣⊢
      iprop(threadContU .div (wpGen prog Φ_exit) ms tid ⊤ ∗
        (threadPoolWpSkipU prog Φ_exit ms tid m ∗
          (if m + 1 = tid then (iprop(emp) : MtIPropFor Extra)
           else threadContU .div (wpGen prog Φ_exit) ms (m + 1) ⊤)))
    by_cases heq : m + 1 = tid
    · subst heq
      simp only [↓reduceIte, threadPoolWpSkipU_eq_of_lt (Nat.lt_succ_self m)]
      exact ⟨Iris.BI.sep_comm.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mpr),
             (Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mp).trans Iris.BI.sep_comm.mp⟩
    · simp only [heq, ↓reduceIte]
      have hih := ih (by omega)
      constructor
      · exact (Iris.BI.sep_mono hih.1 .rfl).trans Iris.BI.sep_assoc.mp
      · exact Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono hih.2 .rfl)

private theorem threadPoolWpSkipU_congr {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {ms1 ms2 : GhostMtState} {skip k : Nat}
    (heq : ∀ t, 1 ≤ t → t ≤ k → t ≠ skip → threadNextU ms1 t = threadNextU ms2 t) :
    threadPoolWpSkipU (Extra := Extra) prog Φ_exit ms1 skip k =
      threadPoolWpSkipU prog Φ_exit ms2 skip k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    change iprop(threadPoolWpSkipU prog Φ_exit ms1 skip m ∗
        (if m + 1 = skip then (iprop(emp) : MtIPropFor Extra)
         else threadContU .div (wpGen prog Φ_exit) ms1 (m + 1) ⊤)) =
      iprop(threadPoolWpSkipU prog Φ_exit ms2 skip m ∗
        (if m + 1 = skip then (iprop(emp) : MtIPropFor Extra)
         else threadContU .div (wpGen prog Φ_exit) ms2 (m + 1) ⊤))
    rw [ih (fun t h1 hle hne => heq t h1 (Nat.le_succ_of_le hle) hne)]
    by_cases hskip : m + 1 = skip
    · simp [hskip]
    · simp only [hskip, ↓reduceIte]
      have hpc := heq (m + 1) (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_refl _) hskip
      rw [threadContU_eq, threadContU_eq, hpc]

private theorem threadPoolWpSkipU_step_woken {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {ms ms' : GhostMtState} {tid k : Nat}
    (h : ∀ t, 1 ≤ t → t ≤ k → t ≠ tid →
      iprop(threadContU (Extra := Extra) .div (wpGen prog Φ_exit) ms t ⊤ ∗
            wokenRegOfThreadU ms ms' tid t) ⊢
        threadContU .div (wpGen prog Φ_exit) ms' t ⊤) :
    iprop(threadPoolWpSkipU (Extra := Extra) prog Φ_exit ms tid k ∗ wokenRegsPoolU ms ms' tid k) ⊢
      threadPoolWpSkipU prog Φ_exit ms' tid k := by
  induction k with
  | zero => exact Iris.BI.sep_elim_left
  | succ m ih =>
    rw [wokenRegsPoolU_succ]
    change iprop((threadPoolWpSkipU prog Φ_exit ms tid m ∗
        (if m + 1 = tid then (iprop(emp) : MtIPropFor Extra)
         else threadContU .div (wpGen prog Φ_exit) ms (m + 1) ⊤)) ∗
        (wokenRegsPoolU ms ms' tid m ∗ wokenRegOfThreadU ms ms' tid (m + 1))) ⊢
      iprop(threadPoolWpSkipU prog Φ_exit ms' tid m ∗
        (if m + 1 = tid then (iprop(emp) : MtIPropFor Extra)
         else threadContU .div (wpGen prog Φ_exit) ms' (m + 1) ⊤))
    have hre : ∀ A B C D : MtIPropFor Extra, iprop((A ∗ B) ∗ (C ∗ D)) ⊢ iprop((A ∗ C) ∗ (B ∗ D)) :=
      fun A B C D => by
        calc iprop((A ∗ B) ∗ (C ∗ D))
            ⊢ iprop(A ∗ (B ∗ (C ∗ D))) := Iris.BI.sep_assoc.mp
          _ ⊢ iprop(A ∗ ((C ∗ B) ∗ D)) := Iris.BI.sep_mono .rfl
                (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl))
          _ ⊢ iprop(A ∗ (C ∗ (B ∗ D))) := Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp
          _ ⊢ iprop((A ∗ C) ∗ (B ∗ D)) := Iris.BI.sep_assoc.mpr
    refine (hre _ _ _ _).trans (Iris.BI.sep_mono (ih fun t h1 hle hne =>
      h t h1 (Nat.le_succ_of_le hle) hne) ?_)
    by_cases heq : m + 1 = tid
    · simp only [heq, ↓reduceIte]; exact Iris.BI.sep_elim_left
    · simp only [heq, ↓reduceIte]
      exact h (m + 1) (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_refl _) heq

private theorem blockedRegsPoolU_remove_blocked {Extra : Nat → Iris.GFunctor}
    {ms : GhostMtState} {tid k : Nat} {ts ts' : ThreadState} {uaddr : BitVec 64}
    (h1 : 1 ≤ tid) (hle : tid ≤ k)
    (hts : ms.threads tid = some ts) (hrun : ts.status = .Running)
    (hfw : ts.futexWait = some uaddr) (hfw' : ts'.futexWait = none) :
    blockedRegsPoolU (Extra := Extra) ms k ⊢
      iprop(blockedRegsPoolU (ms.setThread tid ts') k ∗
            ownMtFrag (atTid tid (fragRegs (machineRegsOfThread ts)))) := by
  induction k with
  | zero => omega
  | succ m ih =>
    rw [blockedRegsPoolU_succ, blockedRegsPoolU_succ]
    by_cases heq : m + 1 = tid
    · subst heq
      have hpool_eq : blockedRegsPoolU (Extra := Extra) (ms.setThread (m + 1) ts') m =
          blockedRegsPoolU ms m := by
        refine blockedRegsPoolU_congr fun t _ hlt_m => ?_
        have hne : t ≠ m + 1 := by omega
        rw [blockedRegOfThreadU_eq, blockedRegOfThreadU_eq]
        simp [GhostMtState.threads_setThread, hne]
      have hblk_pre : blockedRegOfThreadU (Extra := Extra) ms (m + 1) =
          ownMtFrag (atTid (m + 1) (fragRegs (machineRegsOfThread ts))) := by
        rw [blockedRegOfThreadU_eq]
        simp [hts, hrun, execStatus_beq_running, hfw]
      have hblk_post : blockedRegOfThreadU (Extra := Extra) (ms.setThread (m + 1) ts') (m + 1) =
          iprop(emp) := by
        rw [blockedRegOfThreadU_eq]
        simp [GhostMtState.threads_setThread, hfw']
      rw [hpool_eq, hblk_pre, hblk_post]
      exact Iris.BI.sep_mono Iris.BI.sep_emp.mpr .rfl
    · have hne : m + 1 ≠ tid := heq
      have hblk_eq : blockedRegOfThreadU (Extra := Extra) (ms.setThread tid ts') (m + 1) =
          blockedRegOfThreadU ms (m + 1) := by
        rw [blockedRegOfThreadU_eq, blockedRegOfThreadU_eq]
        simp [GhostMtState.threads_setThread, hne]
      rw [hblk_eq]
      refine (Iris.BI.sep_mono (ih (by omega)) .rfl).trans ?_
      exact Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp).trans Iris.BI.sep_assoc.mpr)

private theorem threadNextU_of_invalidateExclMon {ms ms' : GhostMtState} {t : Tid}
    (hge : ms.shared.groupExit = none) (hge' : ms'.shared.groupExit = none)
    (hth : ms'.threads t = ms.threads t ∨
      ∃ m1 m2, ms'.threads t = (ms.threads t).map (ThreadState.invalidateExclMonIfChanged m1 m2)) :
    threadNextU ms' t = threadNextU ms t := by
  rw [threadNextU_eq, threadNextU_eq, hge, hge']
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rcases hth with h | ⟨m1, m2, h⟩
  · rw [h]
  · rw [h]
    cases ms.threads t with
    | none => rfl
    | some ts =>
      simp only [Option.map_some, ThreadState.invalidateExclMonIfChanged]
      split <;> rfl

private theorem machineRegsOfThread_write_x0_wakeU (ts : ThreadState) (sve' : SveState) :
    machineRegsOfThread { ts with
        regs := ts.regs.write 0#5 0#64
        pc := ts.pc + 4#64
        futexWait := none
        exclMon := none
        sve := sve' } =
      { machineRegsOfThread ts with x0 := 0#64 } := by
  unfold machineRegsOfThread MachineRegs.ofState MtState.toThreadSingle
  simp [RegFile.read, RegFile.write]

private theorem ghostMtStepRel_other_threadContU {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {ms ms' : GhostMtState} {tid t : Tid}
    (hge : ms.shared.groupExit = none)
    (hge' : ms'.shared.groupExit = none)
    (hrel : GhostMtStepRel ms ms' tid)
    (hne : t ≠ tid) (hlt : t < ms.nextTid) :
    iprop(threadContU (Extra := Extra) .div (wpGen prog Φ_exit) ms t ⊤ ∗
          wokenRegOfThreadU ms ms' tid t) ⊢
      threadContU .div (wpGen prog Φ_exit) ms' t ⊤ := by
  rcases hrel.2 t hne hlt with hsame | hinv | ⟨wts, sve', hwts, hwrun, hwfw, hts'_eq⟩ | ⟨wts, uaddr2, hwts, hwrun, hwfw, hts'_eq⟩
  · rw [threadContU_eq, threadContU_eq, threadNextU_of_invalidateExclMon hge hge' (Or.inl hsame)]
    exact Iris.BI.sep_elim_left
  · rw [threadContU_eq, threadContU_eq, threadNextU_of_invalidateExclMon hge hge' (Or.inr hinv)]
    exact Iris.BI.sep_elim_left
  · obtain ⟨uaddr, hwfw_eq⟩ := Option.isSome_iff_exists.mp hwfw
    have htc_pre : threadContU (Extra := Extra) .div (wpGen prog Φ_exit) ms t ⊤ =
        iprop(ownMtFrag (atTid t (fragRegs { machineRegsOfThread wts with x0 := 0#64 })) -∗
          wpGen prog Φ_exit t ⊤ (wts.pc + 4#64)) := by
      rw [threadContU_eq, threadNextU_eq]
      simp only [hge, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        hwts, hwrun, execStatus_beq_running, hwfw_eq]
      rw [threadContOf_blocked_div]
    have htc_post : threadContU (Extra := Extra) .div (wpGen prog Φ_exit) ms' t ⊤ =
        wpGen prog Φ_exit t ⊤ (wts.pc + 4#64) := by
      rw [threadContU_eq, threadNextU_eq]
      simp only [hge', Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        hts'_eq, hwrun, execStatus_beq_running]
      rw [threadContOf_runnable]
    have hwreg : wokenRegOfThreadU (Extra := Extra) ms ms' tid t =
        ownMtFrag (atTid t (fragRegs { machineRegsOfThread wts with x0 := 0#64 })) := by
      rw [wokenRegOfThreadU_eq]
      simp only [hne, ↓reduceIte, hwts, hts'_eq]
      rw [machineRegsOfThread_write_x0_wakeU wts sve']
      simp [hwrun, execStatus_beq_running, hwfw_eq]
    rw [htc_pre, htc_post, hwreg]
    exact Iris.BI.wand_elim .rfl
  · obtain ⟨uaddr, hwfw_eq⟩ := Option.isSome_iff_exists.mp hwfw
    have htn : threadNextU ms' t = threadNextU ms t := by
      rw [threadNextU_eq, threadNextU_eq]
      simp only [hge, hge', Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        hwts, hts'_eq, hwrun, execStatus_beq_running, hwfw_eq]
      rfl
    rw [threadContU_eq, threadContU_eq, htn]
    exact Iris.BI.sep_elim_left

private theorem later_strip_holdsU {Extra : Nat → Iris.GFunctor}
    {P Q : MtIPropFor Extra} {n : Nat}
    {x : ValidAt (IResUR (MtGF Extra)) (n + 1)}
    (h : iprop(▷ P ∗ Q) (n + 1) x) :
    iprop(P ∗ Q) n ⟨x.val, ORA.validN_of_le (Nat.le_succ n) x.property⟩ := by
  rcases h with ⟨a, b, hord, hP, hQ⟩
  exact ⟨a, b, ORA.ordN_of_ordN_succ hord,
    hP n (Nat.lt_succ_self n),
    Q.mono hQ (ORA.ordN_refl _) (Nat.le_succ n)⟩

private theorem processTerminated_not_running {ms : MtState} {term : TermOutcome}
    (ht : ProcessTerminated ms term) : ms.procStatus ≠ .Running := by
  rcases ht with ⟨out, hto, _⟩ | ⟨hoom, _⟩
  · rcases hto with ⟨_, hst, _⟩ | ⟨_, hst, _⟩
    · change ms.procStatus = _ at hst; simp [hst]
    · change ms.procStatus = _ at hst; simp [hst]
  · change ms.procStatus = _ at hoom; simp [hoom]

/-- Single-step preservation for unified multi-threaded `wpGen` with `£ 1` later-credit minting:
    starting from `(lc, m)` with slack `m - lc ≥ 3`, one `MtStep prog ms tid ms'` either reaches
    `termStop Φ_exit ms' tr'` or yields `(lc', m')` with `m' - lc' ≥ m - lc - 2` holding the
    updated `MtStateInterpU` and `threadPoolWpU`. -/
private theorem mt_wp_adequacy_step {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {ms : GhostMtState} {os : Tid} {ms'_raw : MtState} {tr : List Arm64.Effect} {lc m : Nat}
    {x : ValidAt (IResUR (MtGF Extra)) m}
    (hslack : lc + 3 ≤ m)
    (hstep : MtStep prog ms.ms os ms'_raw)
    (h : iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth lc ∗
               MtStateInterpU prog Φ_exit ms tr ∗
               threadPoolWpU prog Φ_exit ms (ms.nextTid - 1)) m x) :
    (∃ term, ProcessTerminated ms'_raw term ∧ Φ_exit ms'_raw term (tr ++ mtStepEffects prog ms.ms os ms'_raw)) ∨
    (ms'_raw.shared.groupExit = none ∧
      ∃ ms' : GhostMtState, ms'.ms = ms'_raw ∧
      ∃ lc' m', m - lc - 2 ≤ m' - lc' ∧ lc' ≤ m' ∧
      ∃ z : ValidAt (IResUR (MtGF Extra)) m',
        iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth lc' ∗
              MtStateInterpU prog Φ_exit ms' (tr ++ mtStepEffects prog ms.ms os ms'_raw) ∗
              threadPoolWpU prog Φ_exit ms' (ms'.nextTid - 1)) m' z) := by
  have hwf : MtStateWfU ms := by
    have he :
        iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth lc ∗
              MtStateInterpU prog Φ_exit ms tr ∗
              threadPoolWpU prog Φ_exit ms (ms.nextTid - 1)) ⊢ ⌜MtStateWfU ms⌝ := by
      refine Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
        (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_left.trans ?_)))
      rw [mtStateInterpU_eq, mtStateInterpStop_eq]
      exact Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
        (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_left))
    exact he m x h
  have hsig : MtSigStateInv ms := by
    have he :
        iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth lc ∗
              MtStateInterpU prog Φ_exit ms tr ∗
              threadPoolWpU prog Φ_exit ms (ms.nextTid - 1)) ⊢ ⌜MtSigStateInv ms⌝ := by
      refine Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
        (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_left.trans ?_)))
      rw [mtStateInterpU_eq, mtStateInterpStop_eq]
      exact Iris.BI.sep_elim_left.trans
        ((ownMtStateAuth_valid ms).trans (Iris.BI.pure_mono fun h => h.2))
    exact he m x h
  obtain ⟨hge, ts, hts_raw, hrun⟩ := mtStep_has_thread hstep
  obtain ⟨tid, hl⟩ := (mtStateWfU_coupled hwf).2.2.2 os ts hts_raw hrun
  have hts : ms.threads tid = some ts := by simp [GhostMtState.threads, hl]
  have hlive : liveOsTid ms tid = some os := liveOsTid_of_lthreads hl hrun
  obtain ⟨h1, hlt⟩ := mtStateWfU_tid_bounds hwf hts
  have hge2 : 2 ≤ ms.nextTid := hwf.1
  have hle_next : tid ≤ ms.nextTid - 1 := Nat.le_sub_one_of_lt hlt
  let R := threadPoolWpSkipU (Extra := Extra) prog Φ_exit ms tid (ms.nextTid - 1)
  cases hfw : ts.futexWait with
  | some uaddr =>
    -- Blocked in `FUTEX_WAIT`: `mtStepEffects = []`, either `futex_deadlock_stutter` or `futex_spurious_wake`.
    have heff_nil : mtStepEffects prog ms.ms os ms'_raw = [] := by
      simp [mtStepEffects, hts_raw, hfw]
    rw [heff_nil, List.append_nil]
    have hsp : ms'_raw = ms.ms ∨ ∃ sve' : SveState, sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
        ms'_raw = ms.ms.setThread os { ts with
          regs := ts.regs.write 0#5 0#64
          pc := ts.pc + 4#64
          futexWait := none
          exclMon := none
          sve := sve' } := by
      cases hstep with
      | exec _ hts' _ haw _ _ _ => rw [hts_raw] at hts'; cases hts'; rw [hfw] at haw; cases haw
      | exec_svc _ hts' _ haw _ _ _ => rw [hts_raw] at hts'; cases hts'; rw [hfw] at haw; cases haw
      | exec_svc_movprfx _ hts' _ haw _ _ => rw [hts_raw] at hts'; cases hts'; rw [hfw] at haw; cases haw
      | halt_unmapped _ hts' _ haw _ _ => rw [hts_raw] at hts'; cases hts'; rw [hfw] at haw; cases haw
      | deliver_sig _ _ hts' _ haw _ _ _ => rw [hts_raw] at hts'; cases hts'; rw [hfw] at haw; cases haw
      | exec_rt_sigreturn_trampoline _ _ hts' _ haw _ _ _ => rw [hts_raw] at hts'; cases hts'; rw [hfw] at haw; cases haw
      | futex_signal_wake _ _ hts' _ _ hsig' _ =>
        rw [hts_raw] at hts'; cases hts'
        rw [isDeliverableSig_eq_false_of_inv hsig hwf hts] at hsig'; cases hsig'
      | futex_deadlock_stutter _ _ _ _ _ _ => exact Or.inl rfl
      | futex_spurious_wake _ hts' _ _ hsve hsve_mp =>
        rw [hts_raw] at hts'; cases hts'
        exact Or.inr ⟨_, hsve, hsve_mp, rfl⟩
    rcases hsp with hms_eq | ⟨sve', _, hsve_mp, hms_eq⟩
    · exact Or.inr ⟨by rw [hms_eq]; exact hge, ms, hms_eq.symm, lc, m, by omega, by omega, x, h⟩
    -- `futex_spurious_wake`: pure `|==>` update (0 later credits, 0 step-index drop)
    let ts' : ThreadState := {
      ts with
      regs := ts.regs.write 0#5 0#64
      pc := ts.pc + 4#64
      futexWait := none
      exclMon := none
      sve := sve'
    }
    let ms1 : GhostMtState := ms.setThread tid ts'
    have hms1_ms : ms1.ms = ms'_raw := by
      rw [hms_eq]
      simp [ms1, GhostMtState.setThread, GhostMtState.osTid, hl, ts']
    have hge1 : ms1.shared.groupExit = none := hge
    have hts1 : ms1.threads tid = some ts' := by simp [ms1, GhostMtState.threads_setThread]
    have hwf1 : MtStateWfU ms1 :=
      mtStateWfU_setThread hwf hts hrun rfl (fun hne => hwf.2.2.2.2.1 tid ts hne hts) (fun _ _ => hrun)
    have hmulti_eq : mtIsMultiThreaded ms1 = mtIsMultiThreaded ms := rfl
    have hrun1_proc : ms1.procStatus = .Running := (mtStateWfU_procStatus_running_iff hwf1).mpr hge1
    have hrb1 : machineRegsOfThread ts' = { machineRegsOfThread ts with x0 := 0#64 } :=
      machineRegsOfThread_write_x0_wakeU ts sve'
    have htc_pre : threadContU (Extra := Extra) .div (wpGen prog Φ_exit) ms tid ⊤ =
        iprop(ownMtFrag (atTid tid (fragRegs { machineRegsOfThread ts with x0 := 0#64 })) -∗
          wpGen prog Φ_exit tid ⊤ (ts.pc + 4#64)) := by
      rw [threadContU_eq, threadNextU_eq]
      simp only [hge, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        hts, hrun, execStatus_beq_running, hfw]
      rw [threadContOf_blocked_div]
    have htc_post : threadContU (Extra := Extra) .div (wpGen prog Φ_exit) ms1 tid ⊤ =
        wpGen prog Φ_exit tid ⊤ (ts.pc + 4#64) := by
      rw [threadContU_eq, threadNextU_eq]
      simp only [hge1, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        hts1, ts', hrun, execStatus_beq_running]
      rw [threadContOf_runnable]
    have hR_eq : threadPoolWpSkipU (Extra := Extra) prog Φ_exit ms tid (ms.nextTid - 1) =
        threadPoolWpSkipU prog Φ_exit ms1 tid (ms1.nextTid - 1) :=
      threadPoolWpSkipU_congr fun t _ _ hne_t =>
        (threadNextU_of_invalidateExclMon hge hge1 (Or.inl (by simp [ms1, GhostMtState.threads_setThread, hne_t]))).symm
    have hupd :
        iprop(ownMtStateAuth (Extra := Extra) ms ∗
              ownMtFrag (atTid tid (fragRegs (machineRegsOfThread ts)))) ⊢
          |==> iprop(ownMtStateAuth ms1 ∗
                     ownMtFrag (atTid tid (fragRegs { machineRegsOfThread ts with x0 := 0#64 }))) := by
      refine (Iris.BI.and_intro (ownMtStateAuth_frag_agree ms _) .rfl).trans ?_
      refine Iris.BI.pure_elim_left fun ⟨hva, hsig, _⟩ => ?_
      have hsig' : MtSigStateInv ms1 := by
        refine ⟨hsig.1, fun t ts0 ht0 => ?_⟩
        simp only [ms1, GhostMtState.threads_setThread] at ht0
        by_cases ht : t = tid
        · subst ht; simp at ht0; subst ht0; exact hsig.2 t ts hts
        · simp [ht] at ht0; exact hsig.2 t ts0 ht0
      refine ownMtStateAuth_frag_update hva hsig' (fun f_frame _ _ hrel => ?_)
        (fun _ => (mtTpidrDiscardOnly_atTid_iff tid _).mpr trivial)
        (fun f_frame hdit t hne => by
          have hat_none : ∀ f : MachineFrag, ((atTid tid f).threads t).dit = none := by
            intro f; dsimp only [atTid]; split <;> rfl
          have heq' : ((atTid tid (fragRegs { machineRegsOfThread ts with x0 := 0#64 }) • f_frame).threads t).dit =
              (f_frame.threads t).dit := by
            change ((atTid tid _).threads t).dit • (f_frame.threads t).dit = _; rw [hat_none]; rfl
          have heq0 : ((atTid tid (fragRegs (machineRegsOfThread ts)) • f_frame).threads t).dit =
              (f_frame.threads t).dit := by
            change ((atTid tid _).threads t).dit • (f_frame.threads t).dit = _; rw [hat_none]; rfl
          rw [heq'] at hne ⊢
          obtain ⟨ts0, hts0, hd⟩ := hdit t (by rw [heq0]; exact hne)
          rw [heq0] at hd
          by_cases ht : t = tid
          · subst ht; rw [hts] at hts0; cases hts0; exact ⟨ts', hts1, hd⟩
          · exact ⟨ts0, by simp [ms1, GhostMtState.threads_setThread, ht, hts0], hd⟩)
        (hfpcr' := fun hfpcr => mtFpcrInv_setThread hfpcr (hfpcr tid ts hts))
        (hmov' := fun hmov => mtMovprfxInv_setThread hmov hsve_mp)
        (hhw' := fun ff _ hhw => by
          refine mtHwMonRel_conc_preserved_swap (ms := ms) (ms' := ms1)
            (f := atTid tid (fragRegs (machineRegsOfThread ts)))
            (f' := atTid tid (fragRegs { machineRegsOfThread ts with x0 := 0#64 }))
            (fun t => by dsimp only [atTid, toThreadCpu, fragRegs, fragRegsCore]; split <;> rfl)
            (fun t => by dsimp only [atTid, toThreadCpu]; split <;> rfl)
            rfl rfl rfl rfl (fun t ts0 ht0 => ?_) hhw
          by_cases h : t = tid
          · subst h; rw [hts1] at ht0; cases ht0; exact Or.inl rfl
          · rw [show ms1.threads t = ms.threads t by simp [ms1, GhostMtState.threads_setThread, h]] at ht0
            exact Or.inr ⟨ts0, ht0, rfl⟩)
      have hsplit := (mtMachineRelProp_threadSingle_iff hts _).mp hrel
      rw [mtMachineRelProp_threadSingle_iff hts1 _]
      refine ⟨hsplit.1, ?_, fun t hne_t hne_f => ?_,
        by simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_dit] using hsplit.2.2.2.1,
        by simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_exclMon, fragRegs, fragRegsCore] using hsplit.2.2.2.2.1,
        by
          have hhw0 := hsplit.2.2.2.2.2.1
          simp only [projectTid_op, projectTid_atTid] at hhw0 ⊢
          exact hhw0,
        by simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, ThreadCpuFrag.op_concExclMonAddr] using hsplit.2.2.2.2.2.2⟩
      · have hproj_pre := hsplit.2.1
        simp only [projectTid_op, projectTid_atTid] at hproj_pre ⊢
        have hno_regs : (projectTid tid f_frame).regs = none := by
          have hvalid := machineRelProp_valid hproj_pre
            (by simpa [MtMachineFrag.op_threads, atTid, toThreadCpu, projectTid, ThreadCpuFrag.op_exclMon] using hsplit.2.2.2.2.1)
            (by have hhw0 := hsplit.2.2.2.2.2.1; simp only [projectTid_op, projectTid_atTid] at hhw0; exact hhw0)
          cases hr : (projectTid tid f_frame).regs with
          | none => rfl
          | some rx =>
            have h1v := hvalid.1
            have h2v : (fragRegs (machineRegsOfThread ts) • projectTid tid f_frame).regs =
                some (Iris.Excl.excl (DiscreteVal.mk (machineRegsOfThread ts))) • some rx := by
              rw [← hr]; rfl
            rw [h2v] at h1v; exact False.elim h1v
        refine ⟨?_, hproj_pre.2.1, hproj_pre.2.2.1, hproj_pre.2.2.2.1,
                hproj_pre.2.2.2.2.1, hproj_pre.2.2.2.2.2.1, hproj_pre.2.2.2.2.2.2⟩
        have hreg_eq : (fragRegs { machineRegsOfThread ts with x0 := 0#64 } • projectTid tid f_frame).regs =
            some (Iris.Excl.excl (DiscreteVal.mk { machineRegsOfThread ts with x0 := 0#64 })) := by
          have h0 : (fragRegs { machineRegsOfThread ts with x0 := 0#64 } • projectTid tid f_frame).regs =
              ORA.op (some (Iris.Excl.excl (DiscreteVal.mk { machineRegsOfThread ts with x0 := 0#64 })))
                (projectTid tid f_frame).regs := rfl
          rw [h0, hno_regs]; rfl
        rw [hreg_eq]; exact hrb1
      · have htf_eq : (atTid tid (fragRegs { machineRegsOfThread ts with x0 := 0#64 }) • f_frame).threads t =
            f_frame.threads t := by
          simp only [MtMachineFrag.op_threads, atTid, beq_eq_false_iff_ne.mpr hne_t]
          exact UORA.unit_left_id
        have htf_pre : (atTid tid (fragRegs (machineRegsOfThread ts)) • f_frame).threads t = f_frame.threads t := by
          simp only [MtMachineFrag.op_threads, atTid, beq_eq_false_iff_ne.mpr hne_t]
          exact UORA.unit_left_id
        rw [htf_eq] at hne_f ⊢
        obtain ⟨ts0, hts0, htr0⟩ := hsplit.2.2.1 t hne_t (by rw [htf_pre]; exact hne_f)
        rw [htf_pre] at htr0
        exact ⟨ts0, by simp [ms1, GhostMtState.threads_setThread, hne_t, hts0], htr0⟩
    have hbupd :
        iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth lc ∗
              MtStateInterpU prog Φ_exit ms tr ∗
              threadPoolWpU prog Φ_exit ms (ms.nextTid - 1)) ⊢
          |==> iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth lc ∗
                     MtStateInterpU prog Φ_exit ms1 tr ∗
                     threadPoolWpU prog Φ_exit ms1 (ms1.nextTid - 1)) := by
      have hbody :
          iprop(MtStateInterpU (Extra := Extra) prog Φ_exit ms tr ∗
                threadPoolWpU prog Φ_exit ms (ms.nextTid - 1)) ⊢
            |==> iprop(MtStateInterpU prog Φ_exit ms1 tr ∗
                       threadPoolWpU prog Φ_exit ms1 (ms1.nextTid - 1)) := by
        have hupd_em : ownExclMonAuth (Extra := Extra) ms ⊢ |==> ownExclMonAuth ms1 := by
          refine exclMon_step_ro rfl (Nat.le_refl _) fun t ts0 ht0 => ?_
          simp only [ms1, GhostMtState.threads_setThread] at ht0
          by_cases h : (t == tid) = true
          · simp only [h, ↓reduceIte, Option.some.injEq] at ht0
            subst ht0
            exact Or.inl rfl
          · simp only [h, Bool.false_eq_true, ↓reduceIte] at ht0; exact Or.inr ⟨ts0, ht0, rfl⟩
        have hsi_split :
            MtStateInterpU (Extra := Extra) prog Φ_exit ms tr ⊢
              iprop((ownMtStateAuth ms ∗ ownMtFrag (atTid tid (fragRegs (machineRegsOfThread ts)))) ∗
                    ownExclMonAuth ms ∗
                    ownSpawnAuth (mtIsMultiThreaded ms1) ∗ (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
                    blockedRegsPoolU ms1 (ms1.nextTid - 1)) := by
          rw [mtStateInterpU_eq, mtStateInterpStop_eq]
          simp only [hge, Option.isNone_none, ↓reduceIte]
          rw [hmulti_eq]
          have hblk := blockedRegsPoolU_remove_blocked (Extra := Extra) h1 hle_next hts hrun hfw (ts' := ts') rfl
          refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
            (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans (Iris.BI.sep_mono hblk .rfl)))))).trans ?_
          have hre : ∀ A S T B R E : MtIPropFor Extra,
              iprop(A ∗ S ∗ T ∗ (B ∗ R) ∗ E) ⊢ iprop((A ∗ R) ∗ E ∗ S ∗ T ∗ B) := fun A S T B R E => by
            have hsw : ∀ X Y Z : MtIPropFor Extra, iprop(X ∗ Y ∗ Z) ⊢ iprop(Y ∗ X ∗ Z) := fun _ _ _ =>
              Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl |>.trans Iris.BI.sep_assoc.mp)
            calc iprop(A ∗ S ∗ T ∗ (B ∗ R) ∗ E)
                ⊢ iprop(A ∗ S ∗ T ∗ R ∗ E ∗ B) :=
                  Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
                    (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl |>.trans
                      (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp)))))
              _ ⊢ iprop(A ∗ R ∗ S ∗ T ∗ E ∗ B) :=
                  Iris.BI.sep_mono .rfl ((Iris.BI.sep_mono .rfl (hsw T R _)).trans (hsw S R _))
              _ ⊢ iprop((A ∗ R) ∗ (S ∗ T ∗ E ∗ B)) := Iris.BI.sep_assoc.mpr
              _ ⊢ iprop((A ∗ R) ∗ E ∗ S ∗ T ∗ B) :=
                  Iris.BI.sep_mono .rfl ((Iris.BI.sep_mono .rfl (hsw T E B)).trans (hsw S E _))
          exact hre _ _ _ _ _ _
        refine (Iris.BI.sep_mono hsi_split (threadPoolWpU_split h1 hle_next).1).trans ?_
        rw [htc_pre, hR_eq]
        refine Iris.BI.sep_assoc.mp.trans ?_
        have hupd2 :
            iprop((ownMtStateAuth (Extra := Extra) ms ∗ ownMtFrag (atTid tid (fragRegs (machineRegsOfThread ts)))) ∗
                  ownExclMonAuth ms) ⊢
              |==> iprop((ownMtStateAuth ms1 ∗
                          ownMtFrag (atTid tid (fragRegs { machineRegsOfThread ts with x0 := 0#64 }))) ∗
                         ownExclMonAuth ms1) :=
          (Iris.BI.sep_mono hupd hupd_em).trans
            (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono
              (Iris.BI.sep_comm.mp.trans (Iris.BIUpdate.frame_right.trans
                (Iris.BIUpdate.mono Iris.BI.sep_comm.mp))) |>.trans Iris.BIUpdate.trans))
        refine (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp).trans (Iris.BI.sep_assoc.mpr.trans ?_)
        refine (Iris.BI.sep_mono hupd2 .rfl).trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono ?_))
        have hsi1 :
            iprop(ownMtStateAuth (Extra := Extra) ms1 ∗ ownSpawnAuth (mtIsMultiThreaded ms1) ∗
                  (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
                  blockedRegsPoolU ms1 (ms1.nextTid - 1) ∗ ownExclMonAuth ms1) ⊢
              MtStateInterpU prog Φ_exit ms1 tr := by
          have h0 := mtStateInterpU_intro (Extra := Extra) (prog := prog) (Φ_exit := Φ_exit)
            (tr := tr) hwf1 (Or.inl hrun1_proc)
          simpa only [hge1, Option.isNone_none, ↓reduceIte] using h0
        have hre2 :
            iprop(((ownMtStateAuth (Extra := Extra) ms1 ∗
                    ownMtFrag (atTid tid (fragRegs { machineRegsOfThread ts with x0 := 0#64 }))) ∗
                   ownExclMonAuth ms1) ∗
                  ((ownSpawnAuth (mtIsMultiThreaded ms1) ∗ (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
                    blockedRegsPoolU ms1 (ms1.nextTid - 1)) ∗
                   ((ownMtFrag (atTid tid (fragRegs { machineRegsOfThread ts with x0 := 0#64 })) -∗
                      wpGen prog Φ_exit tid ⊤ (ts.pc + 4#64)) ∗
                    threadPoolWpSkipU prog Φ_exit ms1 tid (ms1.nextTid - 1)))) ⊢
              iprop((ownMtStateAuth ms1 ∗ ownSpawnAuth (mtIsMultiThreaded ms1) ∗
                     (∃ rem : Nat, ownTraceChanAuth tr rem) ∗
                     blockedRegsPoolU ms1 (ms1.nextTid - 1) ∗ ownExclMonAuth ms1) ∗
                    (wpGen prog Φ_exit tid ⊤ (ts.pc + 4#64) ∗
                     threadPoolWpSkipU prog Φ_exit ms1 tid (ms1.nextTid - 1))) := by
          have hre_abs : ∀ A F E S T B W R : MtIPropFor Extra,
              iprop(((A ∗ F) ∗ E) ∗ ((S ∗ T ∗ B) ∗ ((F -∗ W) ∗ R))) ⊢
                iprop((A ∗ S ∗ T ∗ B ∗ E) ∗ (W ∗ R)) := fun A F E S T B W R => by
            have hsw : ∀ X Y Z : MtIPropFor Extra, iprop(X ∗ Y ∗ Z) ⊢ iprop(Y ∗ X ∗ Z) := fun _ _ _ =>
              Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl |>.trans Iris.BI.sep_assoc.mp)
            calc iprop(((A ∗ F) ∗ E) ∗ ((S ∗ T ∗ B) ∗ ((F -∗ W) ∗ R)))
                ⊢ iprop((A ∗ E) ∗ (F ∗ ((S ∗ T ∗ B) ∗ ((F -∗ W) ∗ R)))) := by
                  refine (Iris.BI.sep_mono (Iris.BI.sep_assoc.mp.trans
                    (Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp |>.trans Iris.BI.sep_assoc.mpr)) .rfl).trans ?_
                  exact Iris.BI.sep_assoc.mp
              _ ⊢ iprop((A ∗ E) ∗ ((S ∗ T ∗ B) ∗ (F ∗ ((F -∗ W) ∗ R)))) :=
                  Iris.BI.sep_mono .rfl (hsw F _ _)
              _ ⊢ iprop((A ∗ E) ∗ ((S ∗ T ∗ B) ∗ (W ∗ R))) :=
                  Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
                    ((Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl)).trans
                      (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl)))
              _ ⊢ iprop((A ∗ S ∗ T ∗ B ∗ E) ∗ (W ∗ R)) := by
                  refine Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono ?_ .rfl)
                  refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
                  refine Iris.BI.sep_comm.mp.trans ?_
                  exact Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp)
          exact hre_abs _ _ _ _ _ _ _ _
        refine hre2.trans ?_
        rw [← htc_post]
        exact Iris.BI.sep_mono hsi1 (threadPoolWpU_split h1 (by change tid ≤ ms.nextTid - 1; exact hle_next)).2
      have bupd_l : ∀ P Q : MtIPropFor Extra, iprop(P ∗ |==> Q) ⊢ |==> iprop(P ∗ Q) :=
        fun _ _ => Iris.BI.sep_comm.mp.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_comm.mp))
      exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl hbody))).trans
        ((Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (bupd_l _ _))).trans
          ((Iris.BI.sep_mono .rfl (bupd_l _ _)).trans (bupd_l _ _)))
    obtain ⟨z, hz⟩ := bupd_elim_holds (hbupd m x h)
    exact Or.inr ⟨by rw [← hms1_ms]; exact hge1, ms1, hms1_ms, lc, m, by omega, by omega, z, hz⟩
  | none =>
    -- Runnable step of `tid`: open `|={⊤, ∅}=>`, strip `▷`, mint `£ 1`, close `|={∅, ⊤}=>`
    have htc : threadContU (Extra := Extra) .div (wpGen prog Φ_exit) ms tid ⊤ =
        wpGen prog Φ_exit tid ⊤ ts.pc := by
      rw [threadContU_eq, threadNextU_eq]
      simp only [hge, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        hts, hrun, execStatus_beq_running, hfw]
      rw [threadContOf_runnable]
    have hguard : ∀ ts', ms.threads tid = some ts' → ts'.status = .Running →
        ts'.pc = ts.pc ∧ ts'.futexWait = none := by
      intro ts' hts' _
      rw [hts] at hts'; cases hts'
      exact ⟨rfl, hfw⟩
    have hprep :
        iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth lc ∗
              MtStateInterpU prog Φ_exit ms tr ∗
              threadPoolWpU prog Φ_exit ms (ms.nextTid - 1)) ⊢
        iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth lc ∗
          (|={⊤, ∅}=> (
            ⌜termStop Φ_exit ms.ms tr⌝ ∨
            (⌜ThreadCanStepOrDoneU prog ms tid⌝ ∗
             ∀ (os2 : Tid) (ms2 : MtState),
               ⌜liveOsTid ms tid = some os2 ∧ MtStep prog ms.ms os2 ms2⌝ -∗
               ▷ ((£ 1 : MtIPropFor Extra) -∗
                 |={∅, ⊤}=> (∃ ms' : GhostMtState,
                   ⌜ms'.ms = ms2 ∧ GhostMtStepRel ms ms' tid⌝ ∗
                   MtStateInterpU prog Φ_exit ms' (tr ++ mtStepEffects prog ms.ms os2 ms2) ∗
                   threadContU .div (wpGen prog Φ_exit) ms' tid ⊤ ∗
                   wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
                   (if ms'.nextTid > ms.nextTid then
                     threadContU .div (wpGen prog Φ_exit) ms' ms.nextTid ⊤
                    else emp)))))) ∗
          R) := by
      refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_))
      refine (Iris.BI.sep_mono .rfl (threadPoolWpU_split h1 hle_next).1).trans ?_
      rw [htc]
      refine Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono ?_ .rfl)
      refine Iris.BI.sep_comm.mp.trans ?_
      conv => lhs; rw [wpGen_unfold]
      rw [wpPreMode_eq, wpPreModeStop_eq, wpOneStepModeStop_eq]
      simp only [laterMode_div, lcMode_div, mtStateInterpU_eq, threadContU_eq]
      refine ((Iris.BI.sep_mono ((Iris.BI.forall_elim (PROP := MtIPropFor Extra) ms).trans
        (Iris.BI.forall_elim tr)) .rfl).trans (Iris.BI.wand_elim .rfl)).trans ?_
      exact (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl (Iris.BI.pure_intro hguard))).trans
        (Iris.BI.wand_elim .rfl)
    obtain ⟨lc1, hlc1_le, y1, hy1⟩ := fupd_elim_holds_lc_frame (by omega : lc + 1 ≤ m) (hprep m x h)
    let m1 := m - (lc - lc1)
    have hm1_slack : lc1 + 3 ≤ m1 := by omega
    -- Rule out `Left (termStop Φ_exit ms.ms tr)` since `ms.shared.groupExit = none`
    have hnot_term : ¬ termStop Φ_exit ms.ms tr := by
      rintro ⟨term, ht, _⟩
      exact processTerminated_not_running ht ((mtStateWfU_procStatus_running_iff hwf).mpr hge)
    have happ :
        iprop(wsat (Extra := Extra) ∗ ownE ∅ ∗ ownLcAuth lc1 ∗
          (⌜termStop Φ_exit ms.ms tr⌝ ∨
           (⌜ThreadCanStepOrDoneU prog ms tid⌝ ∗
            ∀ (os2 : Tid) (ms2 : MtState),
              ⌜liveOsTid ms tid = some os2 ∧ MtStep prog ms.ms os2 ms2⌝ -∗
              ▷ ((£ 1 : MtIPropFor Extra) -∗
                |={∅, ⊤}=> (∃ ms' : GhostMtState,
                  ⌜ms'.ms = ms2 ∧ GhostMtStepRel ms ms' tid⌝ ∗
                  MtStateInterpU prog Φ_exit ms' (tr ++ mtStepEffects prog ms.ms os2 ms2) ∗
                  threadContU .div (wpGen prog Φ_exit) ms' tid ⊤ ∗
                  wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
                  (if ms'.nextTid > ms.nextTid then
                    threadContU .div (wpGen prog Φ_exit) ms' ms.nextTid ⊤
                   else emp))))) ∗
          R) ⊢
        iprop((▷ ((£ 1 : MtIPropFor Extra) -∗
                |={∅, ⊤}=> (∃ ms' : GhostMtState,
                  ⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' tid⌝ ∗
                  MtStateInterpU prog Φ_exit ms' (tr ++ mtStepEffects prog ms.ms os ms'_raw) ∗
                  threadContU .div (wpGen prog Φ_exit) ms' tid ⊤ ∗
                  wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
                  (if ms'.nextTid > ms.nextTid then
                    threadContU .div (wpGen prog Φ_exit) ms' ms.nextTid ⊤
                   else emp)))) ∗
              (wsat ∗ ownE ∅ ∗ ownLcAuth lc1 ∗ R)) := by
      have hstep_app :
          iprop(⌜termStop Φ_exit ms.ms tr⌝ ∨
           (⌜ThreadCanStepOrDoneU prog ms tid⌝ ∗
            ∀ (os2 : Tid) (ms2 : MtState),
              ⌜liveOsTid ms tid = some os2 ∧ MtStep prog ms.ms os2 ms2⌝ -∗
              ▷ ((£ 1 : MtIPropFor Extra) -∗
                |={∅, ⊤}=> (∃ ms' : GhostMtState,
                  ⌜ms'.ms = ms2 ∧ GhostMtStepRel ms ms' tid⌝ ∗
                  MtStateInterpU prog Φ_exit ms' (tr ++ mtStepEffects prog ms.ms os2 ms2) ∗
                  threadContU .div (wpGen prog Φ_exit) ms' tid ⊤ ∗
                  wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
                  (if ms'.nextTid > ms.nextTid then
                    threadContU .div (wpGen prog Φ_exit) ms' ms.nextTid ⊤
                   else emp))))) ⊢
          iprop(▷ ((£ 1 : MtIPropFor Extra) -∗
                |={∅, ⊤}=> (∃ ms' : GhostMtState,
                  ⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' tid⌝ ∗
                  MtStateInterpU prog Φ_exit ms' (tr ++ mtStepEffects prog ms.ms os ms'_raw) ∗
                  threadContU .div (wpGen prog Φ_exit) ms' tid ⊤ ∗
                  wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
                  (if ms'.nextTid > ms.nextTid then
                    threadContU .div (wpGen prog Φ_exit) ms' ms.nextTid ⊤
                   else emp)))) := by
        refine Iris.BI.or_elim (Iris.BI.pure_elim' fun h => False.elim (hnot_term h)) ?_
        refine Iris.BI.sep_elim_right.trans ((Iris.BI.forall_elim os).trans ((Iris.BI.forall_elim ms'_raw).trans ?_))
        exact (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl (Iris.BI.pure_intro ⟨hlive, hstep⟩))).trans
          (Iris.BI.wand_elim .rfl)
      refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono hstep_app .rfl)))).trans ?_
      calc iprop(wsat ∗ ownE ∅ ∗ ownLcAuth lc1 ∗ _ ∗ R)
          ⊢ iprop((wsat ∗ ownE ∅ ∗ ownLcAuth lc1) ∗ (_ ∗ R)) :=
            (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr).trans Iris.BI.sep_assoc.mpr
        _ ⊢ iprop((_ ∗ R) ∗ (wsat ∗ ownE ∅ ∗ ownLcAuth lc1)) := Iris.BI.sep_comm.mp
        _ ⊢ iprop(_ ∗ (R ∗ (wsat ∗ ownE ∅ ∗ ownLcAuth lc1))) := Iris.BI.sep_assoc.mp
        _ ⊢ iprop(_ ∗ ((wsat ∗ ownE ∅ ∗ ownLcAuth lc1) ∗ R)) := Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp
        _ ⊢ iprop(_ ∗ (wsat ∗ ownE ∅ ∗ ownLcAuth lc1 ∗ R)) :=
            Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp))
    -- Drop 1 step index to strip `▷`
    obtain ⟨m2, hm1_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m - (lc - lc1) ≠ 0)
    have hy2_stripped :
        ∃ y2_pre : ValidAt (IResUR (MtGF Extra)) m2,
          iprop((((£ 1 : MtIPropFor Extra) -∗
                  |={∅, ⊤}=> (∃ ms' : GhostMtState,
                    ⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' tid⌝ ∗
                    MtStateInterpU prog Φ_exit ms' (tr ++ mtStepEffects prog ms.ms os ms'_raw) ∗
                    threadContU .div (wpGen prog Φ_exit) ms' tid ⊤ ∗
                    wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
                    (if ms'.nextTid > ms.nextTid then
                      threadContU .div (wpGen prog Φ_exit) ms' ms.nextTid ⊤
                     else emp)))) ∗
                (wsat ∗ ownE ∅ ∗ ownLcAuth lc1 ∗ R)) m2 y2_pre := by
      have hy1_app := happ (m - (lc - lc1)) y1 hy1
      generalize hm_gen : m - (lc - lc1) = mg at y1 hy1_app hm1_eq
      subst hm1_eq
      exact ⟨_, later_strip_holdsU hy1_app⟩
    obtain ⟨y2_pre, hy2_stripped⟩ := hy2_stripped
    -- Mint `£ 1` via `ownLc_alloc lc1 1` and feed it to `£ 1 -∗ |={∅, ⊤}=> ...`
    have hmint :
        iprop((((£ 1 : MtIPropFor Extra) -∗
                |={∅, ⊤}=> (∃ ms' : GhostMtState,
                  ⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' tid⌝ ∗
                  MtStateInterpU prog Φ_exit ms' (tr ++ mtStepEffects prog ms.ms os ms'_raw) ∗
                  threadContU .div (wpGen prog Φ_exit) ms' tid ⊤ ∗
                  wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
                  (if ms'.nextTid > ms.nextTid then
                    threadContU .div (wpGen prog Φ_exit) ms' ms.nextTid ⊤
                   else emp)))) ∗
              (wsat ∗ ownE ∅ ∗ ownLcAuth lc1 ∗ R)) ⊢
          |==> iprop(wsat ∗ ownE ∅ ∗ ownLcAuth (lc1 + 1) ∗
            (|={∅, ⊤}=> (∃ ms' : GhostMtState,
              ⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' tid⌝ ∗
              MtStateInterpU prog Φ_exit ms' (tr ++ mtStepEffects prog ms.ms os ms'_raw) ∗
              threadContU .div (wpGen prog Φ_exit) ms' tid ⊤ ∗
              wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
              (if ms'.nextTid > ms.nextTid then
                threadContU .div (wpGen prog Φ_exit) ms' ms.nextTid ⊤
               else emp))) ∗
            R) := by
      have bupd_l : ∀ P Q : MtIPropFor Extra, iprop(P ∗ |==> Q) ⊢ |==> iprop(P ∗ Q) :=
        fun _ _ => Iris.BI.sep_comm.mp.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_comm.mp))
      have halloc :
          iprop(wsat (Extra := Extra) ∗ ownE ∅ ∗ ownLcAuth lc1 ∗ R) ⊢
            |==> iprop(wsat ∗ ownE ∅ ∗ (ownLcAuth (lc1 + 1) ∗ (£ 1 : MtIPropFor Extra)) ∗ R) := by
        refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
          ((Iris.BI.sep_mono (ownLc_alloc lc1 1) .rfl).trans Iris.BIUpdate.frame_right))).trans ?_
        exact (Iris.BI.sep_mono .rfl (bupd_l _ _)).trans (bupd_l _ _)
      refine (Iris.BI.sep_mono .rfl halloc).trans ((bupd_l _ _).trans (Iris.BIUpdate.mono ?_))
      exact sep_feed_lc _ _ _ _ _ _
    obtain ⟨y2, hy2⟩ := bupd_elim_holds (hmint m2 _ hy2_stripped)
    -- Close `|={∅, ⊤}=>` with `lc1 + 1` credits at step index `m2`
    have hm2_slack : (lc1 + 1) + 1 ≤ m2 := by omega
    obtain ⟨lc3, hlc3_le, z, hz⟩ := fupd_elim_holds_lc_frame hm2_slack hy2
    let m3 := m2 - (lc1 + 1 - lc3)
    have hm3_slack : m - lc - 2 ≤ m3 - lc3 ∧ lc3 ≤ m3 := by omega
    let tr' := tr ++ mtStepEffects prog ms.ms os ms'_raw
    obtain ⟨ms', hz_ex⟩ := sep_exists_pull3_holds hz
    have ⟨hms'_eq, hstep_rel⟩ : ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' tid := by
      have he :
          iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth lc3 ∗
            (⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' tid⌝ ∗
             MtStateInterpU prog Φ_exit ms' tr' ∗
             threadContU .div (wpGen prog Φ_exit) ms' tid ⊤ ∗
             wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
             (if ms'.nextTid > ms.nextTid then
               threadContU .div (wpGen prog Φ_exit) ms' ms.nextTid ⊤
              else emp)) ∗
            R) ⊢ ⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' tid⌝ :=
        Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
          (Iris.BI.sep_elim_left.trans Iris.BI.sep_elim_left)))
      exact he m3 z hz_ex
    have hz_body :
        iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth lc3 ∗
          (MtStateInterpU prog Φ_exit ms' tr' ∗
           threadContU .div (wpGen prog Φ_exit) ms' tid ⊤ ∗
           wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
           (if ms'.nextTid > ms.nextTid then
             threadContU .div (wpGen prog Φ_exit) ms' ms.nextTid ⊤
            else emp)) ∗
          R) m3 z := by
      have hdrop_rel :
          iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth lc3 ∗
            (⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' tid⌝ ∗
             MtStateInterpU prog Φ_exit ms' tr' ∗
             threadContU .div (wpGen prog Φ_exit) ms' tid ⊤ ∗
             wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
             (if ms'.nextTid > ms.nextTid then
               threadContU .div (wpGen prog Φ_exit) ms' ms.nextTid ⊤
              else emp)) ∗
            R) ⊢
          iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth lc3 ∗
            (MtStateInterpU prog Φ_exit ms' tr' ∗
             threadContU .div (wpGen prog Φ_exit) ms' tid ⊤ ∗
             wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
             (if ms'.nextTid > ms.nextTid then
               threadContU .div (wpGen prog Φ_exit) ms' ms.nextTid ⊤
              else emp)) ∗
            R) :=
        Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
          (Iris.BI.sep_mono Iris.BI.sep_elim_right .rfl)))
      exact hdrop_rel m3 z hz_ex
    cases hge' : ms'.shared.groupExit with
    | some st =>
      left
      have hterm' :
          iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth lc3 ∗
            (MtStateInterpU prog Φ_exit ms' tr' ∗
             threadContU .div (wpGen prog Φ_exit) ms' tid ⊤ ∗
             wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
             (if ms'.nextTid > ms.nextTid then
               threadContU .div (wpGen prog Φ_exit) ms' ms.nextTid ⊤
              else emp)) ∗
            R) ⊢
            ⌜termStop Φ_exit ms'.ms tr'⌝ := by
        refine Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
          (Iris.BI.sep_elim_left.trans (Iris.BI.sep_elim_left.trans ?_))))
        rw [mtStateInterpU_eq, mtStateInterpStop_eq]
        refine Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans ?_))
        refine (Iris.BI.and_intro Iris.BI.sep_elim_left (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_left)).trans ?_
        refine Iris.BI.pure_and.mp.trans (Iris.BI.pure_mono fun ⟨hwf', hrun_or⟩ => ?_)
        rcases hrun_or with hrun' | hstop'
        · exfalso
          have hne := (mtStateWfU_procStatus_running_iff hwf').mp hrun'
          rw [hge'] at hne; cases hne
        · exact hstop'
      have hres : termStop Φ_exit ms'.ms tr' := hterm' m3 z hz_body
      rw [hms'_eq] at hres
      exact hres
    | none =>
      right
      refine ⟨by rw [← hms'_eq]; exact hge', ms', hms'_eq, lc3, m3, hm3_slack.1, hm3_slack.2, z, ?_⟩
      have hR_step :
          iprop(R ∗ wokenRegsPoolU ms ms' tid (ms.nextTid - 1)) ⊢
            threadPoolWpSkipU prog Φ_exit ms' tid (ms.nextTid - 1) :=
        threadPoolWpSkipU_step_woken fun t _ hle_t hne_t =>
          ghostMtStepRel_other_threadContU hge hge' hstep_rel hne_t
            (Nat.lt_of_le_of_lt hle_t (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hge2) (by decide)))
      rcases hstep_rel.1 with hsame | hsucc
      · have hngt : ¬ (ms'.nextTid > ms.nextTid) := by rw [hsame]; exact Nat.lt_irrefl _
        have hre :
            iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth lc3 ∗
              (MtStateInterpU prog Φ_exit ms' tr' ∗
               threadContU .div (wpGen prog Φ_exit) ms' tid ⊤ ∗
               wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
               (if ms'.nextTid > ms.nextTid then
                 threadContU .div (wpGen prog Φ_exit) ms' ms.nextTid ⊤
                else emp)) ∗
              R) ⊢
            iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth lc3 ∗
                  MtStateInterpU prog Φ_exit ms' tr' ∗
                  threadPoolWpU prog Φ_exit ms' (ms'.nextTid - 1)) := by
          rw [ite_eq_right (fun h => absurd h hngt), hsame]
          refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_))
          refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
          refine (Iris.BI.sep_mono (Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mp) .rfl).trans ?_
          refine Iris.BI.sep_assoc.mp.trans ?_
          refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_comm.mp.trans hR_step)).trans ?_
          exact (threadPoolWpU_split h1 hle_next).2
        exact hre m3 z hz_body
      · have hgt : ms'.nextTid > ms.nextTid := hsucc ▸ Nat.lt_succ_self ms.nextTid
        have hpos1 : 1 ≤ ms.nextTid := Nat.le_trans (by decide : 1 ≤ 2) hge2
        have htid_eq : (ms.nextTid - 1) + 1 = ms.nextTid := Nat.sub_add_cancel hpos1
        have hsub_eq : ms'.nextTid - 1 = (ms.nextTid - 1) + 1 := by
          rw [hsucc, Nat.add_sub_cancel, htid_eq]
        have hpool_eq :
            threadPoolWpU (Extra := Extra) prog Φ_exit ms' (ms'.nextTid - 1) =
              iprop(threadPoolWpU prog Φ_exit ms' (ms.nextTid - 1) ∗
                    threadContU .div (wpGen prog Φ_exit) ms' ms.nextTid ⊤) := by
          rw [hsub_eq]
          change iprop(threadPoolWpU prog Φ_exit ms' (ms.nextTid - 1) ∗
                       threadContU .div (wpGen prog Φ_exit) ms' ((ms.nextTid - 1) + 1) ⊤) = _
          rw [htid_eq]
        have hre :
            iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth lc3 ∗
              (MtStateInterpU prog Φ_exit ms' tr' ∗
               threadContU .div (wpGen prog Φ_exit) ms' tid ⊤ ∗
               wokenRegsPoolU ms ms' tid (ms.nextTid - 1) ∗
               (if ms'.nextTid > ms.nextTid then
                 threadContU .div (wpGen prog Φ_exit) ms' ms.nextTid ⊤
                else emp)) ∗
              R) ⊢
            iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth lc3 ∗
                  MtStateInterpU prog Φ_exit ms' tr' ∗
                  threadPoolWpU prog Φ_exit ms' (ms'.nextTid - 1)) := by
          rw [hpool_eq]
          simp only [hgt, ↓reduceIte]
          refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_))
          refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
          calc iprop((_ ∗ (_ ∗ _)) ∗ R)
              ⊢ iprop(_ ∗ ((_ ∗ _) ∗ R)) := Iris.BI.sep_assoc.mp
            _ ⊢ iprop(_ ∗ (_ ∗ (_ ∗ R))) := Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp
            _ ⊢ iprop(_ ∗ (_ ∗ (R ∗ _))) := Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp)
            _ ⊢ iprop(_ ∗ ((_ ∗ R) ∗ _)) := Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr
            _ ⊢ iprop(_ ∗ (threadPoolWpSkipU prog Φ_exit ms' tid (ms.nextTid - 1) ∗ _)) :=
                Iris.BI.sep_mono .rfl (Iris.BI.sep_mono (Iris.BI.sep_comm.mp.trans hR_step) .rfl)
            _ ⊢ iprop((_ ∗ threadPoolWpSkipU prog Φ_exit ms' tid (ms.nextTid - 1)) ∗ _) :=
                Iris.BI.sep_assoc.mpr
            _ ⊢ iprop(threadPoolWpU prog Φ_exit ms' (ms.nextTid - 1) ∗ _) :=
                Iris.BI.sep_mono (threadPoolWpU_split h1 hle_next).2 .rfl
        exact hre m3 z hz_body

/-- Step-counted traced execution helper for Theorem 4.2. -/
private inductive MtStepsTraceN (prog : Arm64.Program) :
    Nat → MtState → MtState → List Arm64.Effect → Prop where
  | refl (ms : MtState) : MtStepsTraceN prog 0 ms ms []
  | step {k : Nat} {ms1 ms2 ms3 : MtState} {tid : Tid} {tr : List Arm64.Effect}
      (h1 : MtStep prog ms1 tid ms2)
      (h2 : MtStepsTraceN prog k ms2 ms3 tr) :
      MtStepsTraceN prog (k + 1) ms1 ms3 (mtStepEffects prog ms1 tid ms2 ++ tr)

private theorem mtStepsTraceN_of_stepsTrace {prog : Arm64.Program} {ms0 ms : MtState}
    {tr : List Arm64.Effect} (h : MtStepsTrace prog ms0 ms tr) :
    ∃ k, MtStepsTraceN prog k ms0 ms tr := by
  induction h with
  | refl => exact ⟨0, .refl _⟩
  | step h1 _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, .step h1 hk⟩

private theorem mt_wp_adequacy_steps {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {k : Nat} {ms0_raw ms_raw : MtState} {tr_rem : List Arm64.Effect}
    (hsteps : MtStepsTraceN prog k ms0_raw ms_raw tr_rem) :
    ∀ (ms0 : GhostMtState), ms0.ms = ms0_raw →
    ∀ (tr_acc : List Arm64.Effect) (lc m : Nat),
      lc + 2 * k + 3 ≤ m →
      (∃ x : ValidAt (IResUR (MtGF Extra)) m,
        iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth lc ∗
              MtStateInterpU prog Φ_exit ms0 tr_acc ∗
              threadPoolWpU prog Φ_exit ms0 (ms0.nextTid - 1)) m x) →
      (∃ term, ProcessTerminated ms_raw term ∧ Φ_exit ms_raw term (tr_acc ++ tr_rem)) ∨
      (ms_raw.shared.groupExit = none ∧
        ∃ ms : GhostMtState, ms.ms = ms_raw ∧
        ∃ lc' m', lc' + 1 ≤ m' ∧
        ∃ z : ValidAt (IResUR (MtGF Extra)) m',
          iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth lc' ∗
                MtStateInterpU prog Φ_exit ms (tr_acc ++ tr_rem) ∗
                threadPoolWpU prog Φ_exit ms (ms.nextTid - 1)) m' z) := by
  induction hsteps with
  | refl ms_raw =>
    intro ms0 hms0 tr_acc lc m hslack ⟨x, hx⟩
    rw [List.append_nil]
    cases hge : ms0.shared.groupExit with
    | some st =>
      left
      have hterm :
          iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth lc ∗
                MtStateInterpU prog Φ_exit ms0 tr_acc ∗
                threadPoolWpU prog Φ_exit ms0 (ms0.nextTid - 1)) ⊢
            ⌜termStop Φ_exit ms0.ms tr_acc⌝ := by
        refine Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
          (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_left.trans ?_)))
        rw [mtStateInterpU_eq, mtStateInterpStop_eq]
        refine Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans ?_))
        refine (Iris.BI.and_intro Iris.BI.sep_elim_left (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_left)).trans ?_
        refine Iris.BI.pure_and.mp.trans (Iris.BI.pure_mono fun ⟨hwf, hrun_or⟩ => ?_)
        rcases hrun_or with hrun | hstop
        · exfalso
          have hne := (mtStateWfU_procStatus_running_iff hwf).mp hrun
          rw [hge] at hne; cases hne
        · exact hstop
      have hres : termStop Φ_exit ms0.ms tr_acc := hterm m x hx
      rw [hms0] at hres
      exact hres
    | none =>
      exact Or.inr ⟨by rw [← hms0]; exact hge, ms0, hms0, lc, m, by omega, x, hx⟩
  | @step k' ms1_raw ms2_raw ms3_raw os tr2 h1 h2 ih =>
    intro ms1 hms1 tr_acc lc m hslack ⟨x, hx⟩
    rw [← List.append_assoc]
    have h1' : MtStep prog ms1.ms os ms2_raw := hms1 ▸ h1
    rcases mt_wp_adequacy_step (by omega : lc + 3 ≤ m) h1' hx with hterm | ⟨_, ms2, hms2, lc', m', hslack', hle', z, hz⟩
    · cases h2 with
      | refl =>
        rw [List.append_nil]
        simpa only [hms1] using Or.inl hterm
      | step hnext _ =>
        exfalso
        obtain ⟨term, ht, _⟩ := hterm
        have hge2 : ms2_raw.shared.groupExit = none := (mtStep_has_thread hnext).1
        exact processTerminated_not_running ht (by simp [MtState.procStatus, SharedLinuxState.procStatus, hge2])
    · have hih := ih ms2 hms2 (tr_acc ++ mtStepEffects prog ms1.ms os ms2_raw) lc' m' (by omega) ⟨z, hz⟩
      simpa only [hms1] using hih

private theorem mt_wpGen_adequacy_outcome_core {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {s0 : Arm64.State} {f0 : MtMachineFrag} {rem : Nat}
    (hrun : s0.status = .Running)
    (hva : UserVaMapped s0.mem)
    (hsig : SigStateInvCore s0.os)
    (hrel : MtMachineRelProp (GhostMtState.ofSingle s0) f0)
    (hdisc : MtTpidrDiscardOnly f0)
    (hdit : MtDitRel (GhostMtState.ofSingle s0) f0)
    (hinit_ent :
      (UPred.ownM (M := IResUR (MtGF Extra))
        (initMtResU (GhostMtState.ofSingle s0) f0 0 rem none) : MtIPropFor Extra) ⊢
        iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth 0 ∗
          (|={⊤,⊤}=> (wpGen (Extra := Extra) prog Φ_exit mainTid ⊤ s0.pc ∗
            MtStateInterpU prog Φ_exit (GhostMtState.ofSingle s0) []))))
    (hmon : MtExclMonUnknownOnly f0 := by first | assumption | exact mtExclMonUnknownOnly_unit)
    (hfpcr : s0.fpcr = 0#32 := by first | assumption | rfl)
    (hmov : s0.sve.pendingMovprfx = none := by
      first
      | assumption
      | rfl
      | (apply _root_.AtomSep.MtIris.loadState_pendingMovprfx_of_eq_u; (with_reducible assumption); rfl))
    (hhw : MtHwMonRel .conc (GhostMtState.ofSingle s0) f0 := by
      first | assumption | exact mtHwMonRel_unit .conc _) :
    ∀ ms' tr, MtStepsTrace prog (MtState.ofSingle s0) ms' tr →
      (∃ o, ProcessTerminated ms' o ∧ Φ_exit ms' o tr) ∨
      (ms'.procStatus = .Running ∧ ∃ ms'', MtStepU prog ms' ms'') := by
  intro ms' tr hstepsTrace
  obtain ⟨k, hstepsN⟩ := mtStepsTraceN_of_stepsTrace hstepsTrace
  let ms0 := GhostMtState.ofSingle s0
  have hge0 : ms0.shared.groupExit = none := by
    simp [ms0, GhostMtState.ofSingle, GhostMtState.shared, MtState.ofSingle, SharedState.ofSingle, hrun]
  have hts0 : ms0.threads mainTid = some (ThreadState.ofSingle s0) := by simp [ms0, GhostMtState.threads_ofSingle]
  have hview0 : MtMachineViewRel 0 (DiscreteVal.mk (ExecMode.conc, false, ms0)) f0 :=
    ⟨hva, (mtSigStateInv_ofSingle_iff s0).mpr hsig, hrel, (fun _ => ⟨hdisc, hdit, hmon⟩),
     (fun ht => nomatch ht), (mtFpcrInv_ofSingle_iff s0).mpr hfpcr,
     (mtMovprfxInv_ofSingle_iff s0).mpr hmov, hhw⟩
  let m0 := 2 * k + 3
  let x0 : ValidAt (IResUR (MtGF Extra)) m0 :=
    ⟨initMtResU ms0 f0 0 rem none,
     initMtResU_validN hview0 m0 (by simp [ms0, GhostMtState.ofSingle, GhostMtState.nextTid, mainTid])⟩
  obtain ⟨lc1, hlc1_le, x1, hx1⟩ := fupd_elim_holds_lc (by omega : 0 + 1 ≤ m0)
    (hinit_ent m0 x0 (ORA.ordN_refl _))
  have hlc1_zero : lc1 = 0 := Nat.le_zero.mp hlc1_le
  subst hlc1_zero
  have htc0 : threadContU (Extra := Extra) .div (wpGen prog Φ_exit) ms0 mainTid ⊤ =
      wpGen prog Φ_exit mainTid ⊤ s0.pc := by
    rw [threadContU_eq, threadNextU_eq]
    simp only [hge0, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      hts0, ThreadState.ofSingle, hrun, execStatus_beq_running]
    rw [threadContOf_runnable]
  have hx1_pool :
      iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth 0 ∗
            MtStateInterpU prog Φ_exit ms0 [] ∗
            threadPoolWpU prog Φ_exit ms0 (ms0.nextTid - 1)) m0 x1 := by
    have hcomb :
        iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth 0 ∗
              wpGen prog Φ_exit mainTid ⊤ s0.pc ∗ MtStateInterpU prog Φ_exit ms0 []) ⊢
        iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth 0 ∗
              MtStateInterpU prog Φ_exit ms0 [] ∗
              threadPoolWpU prog Φ_exit ms0 (ms0.nextTid - 1)) := by
      have hnt : ms0.nextTid - 1 = 1 := rfl
      rw [hnt]
      change iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth 0 ∗
              wpGen prog Φ_exit mainTid ⊤ s0.pc ∗ MtStateInterpU prog Φ_exit ms0 []) ⊢
        iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth 0 ∗
              MtStateInterpU prog Φ_exit ms0 [] ∗
              (emp ∗ threadContU .div (wpGen prog Φ_exit) ms0 mainTid ⊤))
      rw [htc0]
      refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_))
      exact Iris.BI.sep_comm.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.emp_sep.mpr)
    exact hcomb m0 x1 hx1
  rcases mt_wp_adequacy_steps hstepsN ms0 rfl [] 0 m0 (by omega) ⟨x1, hx1_pool⟩ with
    hterm | ⟨hge', g', hg'_ms, lc', m', hslack', z, hz⟩
  · exact Or.inl hterm
  · right
    have hwf' : MtStateWfU g' := by
      have he :
          iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth lc' ∗
                MtStateInterpU prog Φ_exit g' tr ∗
                threadPoolWpU prog Φ_exit g' (g'.nextTid - 1)) ⊢ ⌜MtStateWfU g'⌝ := by
        refine Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
          (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_left.trans ?_)))
        rw [mtStateInterpU_eq, mtStateInterpStop_eq]
        exact Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
          (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_left))
      exact he m' z hz
    have hge'_g : g'.shared.groupExit = none := by rw [GhostMtState.shared, hg'_ms]; exact hge'
    refine ⟨by rw [← hg'_ms]; exact (mtStateWfU_procStatus_running_iff hwf').mpr hge'_g, ?_⟩
    obtain ⟨ts, hts, hrun_m⟩ := hwf'.2.2.2.2.2.2.1 hge'_g
    obtain ⟨h1, hlt⟩ := mtStateWfU_tid_bounds hwf' hts
    have hle_next : mainTid ≤ g'.nextTid - 1 := Nat.le_sub_one_of_lt hlt
    cases hfw : ts.futexWait with
    | some uaddr =>
      obtain ⟨os_m, hl_m⟩ := (GhostMtState.threads_eq_some_iff g' mainTid ts).mp hts
      have hos_m : os_m = mainTid := ((mtStateWfU_coupled hwf').1 mainTid os_m ts hl_m).mp rfl
      subst hos_m
      have hts_raw : ms'.threads mainTid = some ts := by
        rw [← hg'_ms]; exact ((mtStateWfU_coupled hwf').2.1 mainTid mainTid ts hl_m hrun_m).2.2
      exact ⟨_, mainTid, MtStep.futex_spurious_wake (sve' := { ts.sve with pendingMovprfx := none }) hge' hts_raw hrun_m hfw rfl rfl⟩
    | none =>
      have htc_m : threadContU (Extra := Extra) .div (wpGen prog Φ_exit) g' mainTid ⊤ =
          wpGen prog Φ_exit mainTid ⊤ ts.pc := by
        rw [threadContU_eq, threadNextU_eq]
        simp only [hge'_g, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          hts, hrun_m, execStatus_beq_running, hfw]
        rw [threadContOf_runnable]
      have hguard_m : ∀ ts', g'.threads mainTid = some ts' → ts'.status = .Running →
          ts'.pc = ts.pc ∧ ts'.futexWait = none := by
        intro ts' hts' _
        rw [hts] at hts'; cases hts'
        exact ⟨rfl, hfw⟩
      have hprog_fupd :
          iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth lc' ∗
                MtStateInterpU prog Φ_exit g' tr ∗
                threadPoolWpU prog Φ_exit g' (g'.nextTid - 1)) ⊢
          iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth lc' ∗
                (|={⊤, ∅}=> ⌜termStop Φ_exit g'.ms tr ∨ ThreadCanStepOrDoneU prog g' mainTid⌝) ∗
                (iprop(emp) : MtIPropFor Extra)) := by
        refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_))
        refine (Iris.BI.sep_mono .rfl (threadPoolWpU_split h1 hle_next).1).trans ?_
        rw [htc_m]
        refine Iris.BI.sep_assoc.mpr.trans ?_
        refine Iris.BI.sep_mono ?_ (Iris.BI.Affine.affine (PROP := MtIPropFor Extra))
        refine Iris.BI.sep_comm.mp.trans ?_
        conv => lhs; rw [wpGen_unfold]
        rw [wpPreMode_eq, wpPreModeStop_eq, wpOneStepModeStop_eq, mtStateInterpU_eq]
        refine ((Iris.BI.sep_mono ((Iris.BI.forall_elim (PROP := MtIPropFor Extra) g').trans
          (Iris.BI.forall_elim tr)) .rfl).trans (Iris.BI.wand_elim .rfl)).trans ?_
        refine ((Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl (Iris.BI.pure_intro hguard_m))).trans
          (Iris.BI.wand_elim .rfl)).trans ?_
        exact fupd_mono ((Iris.BI.or_mono .rfl Iris.BI.sep_elim_left).trans Iris.BI.pure_or.mpr)
      obtain ⟨lc'', _, z', hz'⟩ := fupd_elim_holds_lc_frame hslack' (hprog_fupd m' z hz)
      have hcan_e :
          iprop(wsat (Extra := Extra) ∗ ownE ∅ ∗ ownLcAuth lc'' ∗
                ⌜termStop Φ_exit g'.ms tr ∨ ThreadCanStepOrDoneU prog g' mainTid⌝ ∗
                (iprop(emp) : MtIPropFor Extra)) ⊢
            ⌜termStop Φ_exit g'.ms tr ∨ ThreadCanStepOrDoneU prog g' mainTid⌝ :=
        Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_left))
      rcases hcan_e _ z' hz' with ⟨term, ht, _⟩ | hcan
      · exact False.elim (processTerminated_not_running ht ((mtStateWfU_procStatus_running_iff hwf').mpr hge'_g))
      · rw [threadCanStepOrDoneU_eq] at hcan
        rcases hcan with hsome | hnotrun | ⟨os_step, ms'', _, hstep⟩
        · simp [hge'_g] at hsome
        · simp only [hts, ThreadState.isRunnable, hrun_m, hfw, Option.isNone_none, Bool.and_true] at hnotrun
          exact absurd hnotrun (by decide)
        · rw [hg'_ms] at hstep
          exact ⟨ms'', os_step, hstep⟩

private theorem mtStateInterpU_ofSingle_init {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {s0 : Arm64.State} (hrun : s0.status = .Running) (rem : Nat) :
    iprop(ownMtStateAuth (Extra := Extra) (GhostMtState.ofSingle s0) ∗
          ownSpawnAuth false ∗ (ownTraceChanAuth [] rem ∗ ownExclMonAuth (GhostMtState.ofSingle s0))) ⊢
      MtStateInterpU prog Φ_exit (GhostMtState.ofSingle s0) [] := by
  let ms0 := GhostMtState.ofSingle s0
  have hwf0 : MtStateWfU ms0 := mtStateWfU_ofSingle hrun
  have hge0 : ms0.shared.groupExit = none := by
    simp [ms0, GhostMtState.ofSingle, GhostMtState.shared, MtState.ofSingle, SharedState.ofSingle, hrun]
  have hintro := mtStateInterpU_intro (Extra := Extra) (prog := prog) (Φ_exit := Φ_exit)
    (tr := []) hwf0 (Or.inl ((mtStateWfU_procStatus_running_iff hwf0).mpr hge0))
  have hm0 : mtIsMultiThreaded ms0 = false := by
    simp [ms0, mtIsMultiThreaded, GhostMtState.ofSingle, GhostMtState.nextTid, mainTid]
  rw [hm0, hge0] at hintro
  simp only [Option.isNone_none, ↓reduceIte] at hintro
  refine Iris.BI.Entails.trans ?_ hintro
  refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_)
  refine (Iris.BI.sep_mono (Iris.BI.exists_intro rem) .rfl).trans ?_
  exact Iris.BI.sep_mono .rfl (Iris.BI.emp_sep.mpr.trans
    (Iris.BI.sep_mono (blockedRegsPoolU_ofSingle s0) .rfl))

/-- **Theorem 4.2 (General Multi-Threaded Partial-Correctness Adequacy for `wpGen`)**:
    with `£ 1` later credits minted on every runnable step and user-extensible `{Extra}`. -/
theorem mt_wpGen_adequacy_outcome {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {s0 : Arm64.State} {f0 : MtMachineFrag} {rem : Nat}
    (hrun : s0.status = .Running)
    (hva : UserVaMapped s0.mem)
    (hsig : SigStateInvCore s0.os)
    (hrel : MtMachineRelProp (GhostMtState.ofSingle s0) f0)
    (hdisc : MtTpidrDiscardOnly f0)
    (hdit : MtDitRel (GhostMtState.ofSingle s0) f0)
    (hwp : iprop(singleThread (.own 1) ∗ ownMtFrag f0 ∗ effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred rem) ⊢
      |={⊤,⊤}=> wpGen (Extra := Extra) prog Φ_exit mainTid ⊤ s0.pc)
    (hmon : MtExclMonUnknownOnly f0 := by first | assumption | exact mtExclMonUnknownOnly_unit)
    (hfpcr : s0.fpcr = 0#32 := by
      first
      | assumption
      | rfl
      | (apply _root_.AtomSep.MtIris.loadState_fpcr_of_eq_u; (with_reducible assumption); rfl))
    (hmov : s0.sve.pendingMovprfx = none := by
      first
      | assumption
      | rfl
      | (apply _root_.AtomSep.MtIris.loadState_pendingMovprfx_of_eq_u; (with_reducible assumption); rfl))
    (hhw : MtHwMonRel .conc (GhostMtState.ofSingle s0) f0 := by
      first | assumption | exact mtHwMonRel_unit .conc _) :
    ∀ ms' tr, MtStepsTrace prog (MtState.ofSingle s0) ms' tr →
      (∃ o, ProcessTerminated ms' o ∧ Φ_exit ms' o tr) ∨
      (ms'.procStatus = .Running ∧ ∃ ms'', MtStepU prog ms' ms'') := by
  refine mt_wpGen_adequacy_outcome_core (Extra := Extra) (rem := rem) hrun hva hsig hrel hdisc hdit ?_ hmon hfpcr hmov hhw
  refine (ownM_initMtResU_entails (GhostMtState.ofSingle s0) f0 0 rem).trans ?_
  refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_))
  have hre : ∀ A1 A2 A3 U : MtIPropFor Extra,
      iprop(A1 ∗ A2 ∗ A3 ∗ U) ⊢ iprop(U ∗ (A1 ∗ A2 ∗ A3)) := fun _ _ _ _ =>
    (Iris.BI.sep_assoc.mpr.trans Iris.BI.sep_assoc.mpr).trans
      (Iris.BI.sep_comm.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp))
  have hwp' :
      iprop(singleThread (Extra := Extra) (.own 1) ∗ ownMtFrag f0 ∗
            (effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred rem) ∗ exclMonAt mainTid none) ⊢
        |={⊤,⊤}=> wpGen (Extra := Extra) prog Φ_exit mainTid ⊤ s0.pc :=
    (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_left)).trans hwp
  exact (hre _ _ _ _).trans
    ((Iris.BI.sep_mono hwp' (mtStateInterpU_ofSingle_init hrun rem)).trans fupd_frame_r)

/-- Discard all four initial trace channels (including full `memCred 0` against `ownTraceChanAuth [] 0`)
    into persistent `erasedTrace` before sealing `MtStateInterpU`. -/
theorem initTraceChan_discard_erased {Extra : Nat → Iris.GFunctor} :
    iprop(ownTraceChanAuth (Extra := Extra) [] 0 ∗
          effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred 0) ⊢
      |==> iprop(ownTraceChanAuth [] 0 ∗ erasedTrace) := by
  have hbupd_sep : ∀ {P Q : MtIPropFor Extra},
      iprop((|==> P) ∗ (|==> Q)) ⊢ |==> iprop(P ∗ Q) := fun {P Q} =>
    Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono
      (Iris.BI.sep_comm.mp.trans (Iris.BIUpdate.frame_right.trans
        (Iris.BIUpdate.mono Iris.BI.sep_comm.mp))) |>.trans Iris.BIUpdate.trans)
  have hre1 : ∀ A E C S M : MtIPropFor Extra,
      iprop(A ∗ E ∗ C ∗ S ∗ M) ⊢ iprop((A ∗ M) ∗ (E ∗ C ∗ S)) := fun _ _ _ _ _ =>
    calc iprop(_ ∗ (_ ∗ (_ ∗ (_ ∗ _))))
        ⊢ iprop(_ ∗ ((_ ∗ (_ ∗ _)) ∗ _)) :=
          Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr |>.trans Iris.BI.sep_assoc.mpr)
      _ ⊢ iprop(_ ∗ (_ ∗ (_ ∗ (_ ∗ _)))) :=
          Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp
      _ ⊢ iprop((_ ∗ _) ∗ (_ ∗ (_ ∗ _))) := Iris.BI.sep_assoc.mpr
  have hre2 : ∀ A M E C S : MtIPropFor Extra,
      iprop((A ∗ M) ∗ (E ∗ C ∗ S)) ⊢ iprop(A ∗ (E ∗ C ∗ S ∗ M)) := fun _ _ _ _ _ =>
    calc iprop((_ ∗ _) ∗ (_ ∗ (_ ∗ _)))
        ⊢ iprop(_ ∗ (_ ∗ (_ ∗ (_ ∗ _)))) := Iris.BI.sep_assoc.mp
      _ ⊢ iprop(_ ∗ ((_ ∗ (_ ∗ _)) ∗ _)) := Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp
      _ ⊢ iprop(_ ∗ (_ ∗ (_ ∗ (_ ∗ _)))) :=
          Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp))
  refine (hre1 _ _ _ _ _).trans ?_
  have hmem := memCred_discard_full (Extra := Extra) [] 0
  have hecs : iprop(effOwn (Extra := Extra) [] ∗ ctOwn [] ∗ syscOwn []) ⊢
      |==> iprop(effIgnored ∗ ctIgnored ∗ syscIgnored) :=
    (Iris.BI.sep_mono (effOwn_discard [])
      ((Iris.BI.sep_mono (ctOwn_discard []) (syscOwn_discard [])).trans hbupd_sep)).trans hbupd_sep
  refine ((Iris.BI.sep_mono hmem hecs).trans hbupd_sep).trans (Iris.BIUpdate.mono ?_)
  rw [erasedTrace_eq]
  exact hre2 _ _ _ _ _

/-- **Theorem 4.2 (erased-trace + LL/SC-monitor `wpGen` adequacy)**: supplies persistent
    `erasedTrace` and thread-1's initial `exclMonAt mainTid none` reservation token. -/
theorem mt_wpGen_adequacy_outcome_erased_excl {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {s0 : Arm64.State} {f0 : MtMachineFrag}
    (hrun : s0.status = .Running)
    (hva : UserVaMapped s0.mem)
    (hsig : SigStateInvCore s0.os)
    (hrel : MtMachineRelProp (GhostMtState.ofSingle s0) f0)
    (hdisc : MtTpidrDiscardOnly f0)
    (hdit : MtDitRel (GhostMtState.ofSingle s0) f0)
    (hwp : iprop(singleThread (.own 1) ∗ ownMtFrag f0 ∗ erasedTrace ∗ exclMonAt mainTid none) ⊢
      |={⊤,⊤}=> wpGen (Extra := Extra) prog Φ_exit mainTid ⊤ s0.pc)
    (hmon : MtExclMonUnknownOnly f0 := by first | assumption | exact mtExclMonUnknownOnly_unit)
    (hfpcr : s0.fpcr = 0#32 := by
      first
      | assumption
      | rfl
      | (apply _root_.AtomSep.MtIris.loadState_fpcr_of_eq_u; (with_reducible assumption); rfl))
    (hmov : s0.sve.pendingMovprfx = none := by
      first
      | assumption
      | rfl
      | (apply _root_.AtomSep.MtIris.loadState_pendingMovprfx_of_eq_u; (with_reducible assumption); rfl))
    (hhw : MtHwMonRel .conc (GhostMtState.ofSingle s0) f0 := by
      first | assumption | exact mtHwMonRel_unit .conc _) :
    ∀ ms' tr, MtStepsTrace prog (MtState.ofSingle s0) ms' tr →
      (∃ o, ProcessTerminated ms' o ∧ Φ_exit ms' o tr) ∨
      (ms'.procStatus = .Running ∧ ∃ ms'', MtStepU prog ms' ms'') := by
  refine mt_wpGen_adequacy_outcome_core (Extra := Extra) (rem := 0) hrun hva hsig hrel hdisc hdit ?_ hmon hfpcr hmov hhw
  refine (ownM_initMtResU_entails (GhostMtState.ofSingle s0) f0 0 0).trans ?_
  refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_))
  have hre1 : ∀ A1 A2 T EM S F C EC : MtIPropFor Extra,
      iprop(A1 ∗ A2 ∗ (T ∗ EM) ∗ S ∗ F ∗ C ∗ EC) ⊢
        iprop((T ∗ C) ∗ ((A1 ∗ A2 ∗ EM) ∗ (S ∗ F ∗ EC))) := fun A1 A2 T EM S F C EC => by
    have hsw : ∀ X Y Z : MtIPropFor Extra, iprop(X ∗ Y ∗ Z) ⊢ iprop(Y ∗ X ∗ Z) := fun _ _ _ =>
      Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl |>.trans Iris.BI.sep_assoc.mp)
    calc iprop(A1 ∗ A2 ∗ (T ∗ EM) ∗ S ∗ F ∗ C ∗ EC)
        ⊢ iprop(A1 ∗ A2 ∗ T ∗ EM ∗ S ∗ F ∗ C ∗ EC) :=
          Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp)
      _ ⊢ iprop(T ∗ A1 ∗ A2 ∗ EM ∗ S ∗ F ∗ C ∗ EC) :=
          (Iris.BI.sep_mono .rfl (hsw _ _ _)).trans (hsw _ _ _)
      _ ⊢ iprop(T ∗ C ∗ (A1 ∗ A2 ∗ EM) ∗ (S ∗ F ∗ EC)) := by
          refine Iris.BI.sep_mono .rfl ?_
          have hc : iprop(A1 ∗ A2 ∗ EM ∗ S ∗ F ∗ C ∗ EC) ⊢ iprop(C ∗ (A1 ∗ A2 ∗ EM) ∗ (S ∗ F ∗ EC)) := by
            have h1 : iprop(S ∗ F ∗ C ∗ EC) ⊢ iprop(C ∗ (S ∗ F ∗ EC)) :=
              (Iris.BI.sep_mono .rfl (hsw _ _ _)).trans (hsw _ _ _)
            refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl h1))).trans ?_
            refine ((Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (hsw _ _ _))).trans
              ((Iris.BI.sep_mono .rfl (hsw _ _ _)).trans (hsw _ _ _))).trans ?_
            refine Iris.BI.sep_mono .rfl ?_
            exact Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl))
          exact hc
      _ ⊢ iprop((T ∗ C) ∗ ((A1 ∗ A2 ∗ EM) ∗ (S ∗ F ∗ EC))) := Iris.BI.sep_assoc.mpr
  have hre2 : ∀ T E A1 A2 EM S F EC : MtIPropFor Extra,
      iprop((T ∗ E) ∗ ((A1 ∗ A2 ∗ EM) ∗ (S ∗ F ∗ EC))) ⊢
        iprop((S ∗ F ∗ E ∗ EC) ∗ (A1 ∗ A2 ∗ (T ∗ EM))) := fun T E A1 A2 EM S F EC => by
    have hsw : ∀ X Y Z : MtIPropFor Extra, iprop(X ∗ Y ∗ Z) ⊢ iprop(Y ∗ X ∗ Z) := fun _ _ _ =>
      Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl |>.trans Iris.BI.sep_assoc.mp)
    have hpull2 : ∀ X1 X2 Y1 Y2 : MtIPropFor Extra,
        iprop((X1 ∗ X2) ∗ (Y1 ∗ Y2)) ⊢ iprop((X1 ∗ Y1) ∗ (X2 ∗ Y2)) := fun _ _ _ _ =>
      Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl (hsw _ _ _)).trans Iris.BI.sep_assoc.mpr)
    refine (Iris.BI.sep_mono Iris.BI.sep_comm.mp Iris.BI.sep_comm.mp).trans ?_
    refine (hpull2 E T (iprop(S ∗ F ∗ EC)) (iprop(A1 ∗ A2 ∗ EM))).trans ?_
    refine Iris.BI.sep_mono ?_ ?_
    · refine (hsw E S _).trans (Iris.BI.sep_mono .rfl (hsw E F EC))
    · refine (hsw T A1 _).trans (Iris.BI.sep_mono .rfl (hsw T A2 EM))
  refine (hre1 _ _ _ _ _ _ _ _).trans ?_
  refine ((Iris.BI.sep_mono initTraceChan_discard_erased .rfl).trans
    (Iris.BIUpdate.frame_right.trans (bupd_fupd (E := ⊤)))).trans ?_
  refine fupd_elim ?_
  refine (hre2 _ _ _ _ _ _ _ _).trans ?_
  exact (Iris.BI.sep_mono hwp (mtStateInterpU_ofSingle_init hrun 0)).trans fupd_frame_r

/-- **Theorem 4.2 (erased-trace + LL/SC-monitor + `ownMode .conc` `wpGen` adequacy)**:
    supplies persistent `ownMode .conc`, `singleThread (.own 1)`, `ownMtFrag f0`, persistent
    `erasedTrace`, and thread-1's initial `exclMonAt mainTid none`. -/
theorem mt_wpGen_adequacy_outcome_erased_excl_mode {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {s0 : Arm64.State} {f0 : MtMachineFrag}
    (hrun : s0.status = .Running)
    (hva : UserVaMapped s0.mem)
    (hsig : SigStateInvCore s0.os)
    (hrel : MtMachineRelProp (GhostMtState.ofSingle s0) f0)
    (hdisc : MtTpidrDiscardOnly f0)
    (hdit : MtDitRel (GhostMtState.ofSingle s0) f0)
    (hwp : iprop(ownMode .conc ∗ singleThread (.own 1) ∗ ownMtFrag f0 ∗ erasedTrace ∗ exclMonAt mainTid none) ⊢
      |={⊤,⊤}=> wpGen (Extra := Extra) prog Φ_exit mainTid ⊤ s0.pc)
    (hmon : MtExclMonUnknownOnly f0 := by first | assumption | exact mtExclMonUnknownOnly_unit)
    (hfpcr : s0.fpcr = 0#32 := by
      first
      | assumption
      | rfl
      | (apply _root_.AtomSep.MtIris.loadState_fpcr_of_eq_u; (with_reducible assumption); rfl))
    (hmov : s0.sve.pendingMovprfx = none := by
      first
      | assumption
      | rfl
      | (apply _root_.AtomSep.MtIris.loadState_pendingMovprfx_of_eq_u; (with_reducible assumption); rfl))
    (hhw : MtHwMonRel .conc (GhostMtState.ofSingle s0) f0 := by
      first | assumption | exact mtHwMonRel_unit .conc _) :
    ∀ ms' tr, MtStepsTrace prog (MtState.ofSingle s0) ms' tr →
      (∃ o, ProcessTerminated ms' o ∧ Φ_exit ms' o tr) ∨
      (ms'.procStatus = .Running ∧ ∃ ms'', MtStepU prog ms' ms'') := by
  refine mt_wpGen_adequacy_outcome_core (Extra := Extra) (rem := 0) hrun hva hsig hrel hdisc hdit ?_ hmon hfpcr hmov hhw
  refine (ownM_initMtResUDq_entails_mode (GhostMtState.ofSingle s0) f0 0 0 (.own 1)).trans ?_
  refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_))
  have hsw : ∀ X Y Z : MtIPropFor Extra, iprop(X ∗ Y ∗ Z) ⊢ iprop(Y ∗ X ∗ Z) := fun _ _ _ =>
    Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans Iris.BI.sep_assoc.mp)
  have hpull2 : ∀ X1 X2 Y1 Y2 : MtIPropFor Extra,
      iprop((X1 ∗ X2) ∗ (Y1 ∗ Y2)) ⊢ iprop((X1 ∗ Y1) ∗ (X2 ∗ Y2)) := fun _ _ _ _ =>
    Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl (hsw _ _ _)).trans Iris.BI.sep_assoc.mpr)
  have hre1 : ∀ A1 A2 T EM S F C EC M : MtIPropFor Extra,
      iprop(A1 ∗ A2 ∗ (T ∗ EM) ∗ S ∗ F ∗ C ∗ EC ∗ M) ⊢
        iprop((T ∗ C) ∗ ((A1 ∗ A2 ∗ EM) ∗ (M ∗ S ∗ F ∗ EC))) := fun A1 A2 T EM S F C EC M => by
    have h1 : iprop(S ∗ F ∗ C ∗ EC ∗ M) ⊢ iprop(C ∗ (M ∗ S ∗ F ∗ EC)) := by
      calc iprop(S ∗ F ∗ C ∗ EC ∗ M)
          ⊢ iprop(S ∗ F ∗ C ∗ M ∗ EC) :=
            Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_comm.mp))
        _ ⊢ iprop(S ∗ F ∗ M ∗ C ∗ EC) := Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (hsw _ _ _))
        _ ⊢ iprop(S ∗ M ∗ F ∗ C ∗ EC) := Iris.BI.sep_mono .rfl (hsw _ _ _)
        _ ⊢ iprop(M ∗ S ∗ F ∗ C ∗ EC) := hsw _ _ _
        _ ⊢ iprop(M ∗ S ∗ C ∗ F ∗ EC) := Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (hsw _ _ _))
        _ ⊢ iprop(M ∗ C ∗ S ∗ F ∗ EC) := Iris.BI.sep_mono .rfl (hsw _ _ _)
        _ ⊢ iprop(C ∗ M ∗ S ∗ F ∗ EC) := hsw _ _ _
    calc iprop(A1 ∗ A2 ∗ (T ∗ EM) ∗ S ∗ F ∗ C ∗ EC ∗ M)
        ⊢ iprop(A1 ∗ A2 ∗ T ∗ EM ∗ C ∗ (M ∗ S ∗ F ∗ EC)) :=
          Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mp.trans
            (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl h1))))
      _ ⊢ iprop(T ∗ A1 ∗ A2 ∗ EM ∗ C ∗ (M ∗ S ∗ F ∗ EC)) :=
          (Iris.BI.sep_mono .rfl (hsw _ _ _)).trans (hsw _ _ _)
      _ ⊢ iprop(T ∗ C ∗ (A1 ∗ A2 ∗ EM) ∗ (M ∗ S ∗ F ∗ EC)) := by
          refine Iris.BI.sep_mono .rfl ?_
          refine ((Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (hsw _ _ _))).trans
            ((Iris.BI.sep_mono .rfl (hsw _ _ _)).trans (hsw _ _ _))).trans ?_
          exact Iris.BI.sep_mono .rfl (Iris.BI.sep_assoc.mpr.trans
            (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl)))
      _ ⊢ iprop((T ∗ C) ∗ ((A1 ∗ A2 ∗ EM) ∗ (M ∗ S ∗ F ∗ EC))) := Iris.BI.sep_assoc.mpr
  have hre2 : ∀ T E A1 A2 EM M S F EC : MtIPropFor Extra,
      iprop((T ∗ E) ∗ ((A1 ∗ A2 ∗ EM) ∗ (M ∗ S ∗ F ∗ EC))) ⊢
        iprop((M ∗ S ∗ F ∗ E ∗ EC) ∗ (A1 ∗ A2 ∗ (T ∗ EM))) := fun T E A1 A2 EM M S F EC => by
    refine (Iris.BI.sep_mono Iris.BI.sep_comm.mp Iris.BI.sep_comm.mp).trans ?_
    refine (hpull2 E T (iprop(M ∗ S ∗ F ∗ EC)) (iprop(A1 ∗ A2 ∗ EM))).trans ?_
    refine Iris.BI.sep_mono ?_ ?_
    · exact (hsw E M _).trans (Iris.BI.sep_mono .rfl ((hsw E S _).trans (Iris.BI.sep_mono .rfl (hsw E F EC))))
    · exact (hsw T A1 _).trans (Iris.BI.sep_mono .rfl (hsw T A2 EM))
  refine (hre1 _ _ _ _ _ _ _ _ _).trans ?_
  refine ((Iris.BI.sep_mono initTraceChan_discard_erased .rfl).trans
    (Iris.BIUpdate.frame_right.trans (bupd_fupd (E := ⊤)))).trans ?_
  refine fupd_elim ?_
  refine (hre2 _ _ _ _ _ _ _ _ _).trans ?_
  exact (Iris.BI.sep_mono hwp (mtStateInterpU_ofSingle_init hrun 0)).trans fupd_frame_r

/-- **Theorem 4.2 (erased-trace `wpGen` adequacy)**: supplies persistent `erasedTrace`
    (including `memCredUnbounded`) by discarding the initial zero-credit memory-access budget
    before sealing `ownTraceChanAuth` inside `MtStateInterpU`. -/
theorem mt_wpGen_adequacy_outcome_erased {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {Φ_exit : MtState → TermOutcome → List Arm64.Effect → Prop}
    {s0 : Arm64.State} {f0 : MtMachineFrag}
    (hrun : s0.status = .Running)
    (hva : UserVaMapped s0.mem)
    (hsig : SigStateInvCore s0.os)
    (hrel : MtMachineRelProp (GhostMtState.ofSingle s0) f0)
    (hdisc : MtTpidrDiscardOnly f0)
    (hdit : MtDitRel (GhostMtState.ofSingle s0) f0)
    (hwp : iprop(singleThread (.own 1) ∗ ownMtFrag f0 ∗ erasedTrace) ⊢
      |={⊤,⊤}=> wpGen (Extra := Extra) prog Φ_exit mainTid ⊤ s0.pc)
    (hmon : MtExclMonUnknownOnly f0 := by first | assumption | exact mtExclMonUnknownOnly_unit)
    (hfpcr : s0.fpcr = 0#32 := by
      first
      | assumption
      | rfl
      | (apply _root_.AtomSep.MtIris.loadState_fpcr_of_eq_u; (with_reducible assumption); rfl))
    (hmov : s0.sve.pendingMovprfx = none := by
      first
      | assumption
      | rfl
      | (apply _root_.AtomSep.MtIris.loadState_pendingMovprfx_of_eq_u; (with_reducible assumption); rfl))
    (hhw : MtHwMonRel .conc (GhostMtState.ofSingle s0) f0 := by
      first | assumption | exact mtHwMonRel_unit .conc _) :
    ∀ ms' tr, MtStepsTrace prog (MtState.ofSingle s0) ms' tr →
      (∃ o, ProcessTerminated ms' o ∧ Φ_exit ms' o tr) ∨
      (ms'.procStatus = .Running ∧ ∃ ms'', MtStepU prog ms' ms'') :=
  mt_wpGen_adequacy_outcome_erased_excl hrun hva hsig hrel hdisc hdit
    ((Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_left)).trans hwp) hmon hfpcr hmov hhw

/-- **Theorem 4.2 (`wp` → `ProcessPartialRunsToOutcome`)**:
    multi-threaded partial-correctness adequacy with `£ 1` later credits and first-class `TermOutcome`. -/
theorem mt_wp_adequacy_outcome {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {Φ : TermOutcome → List Arm64.Effect → Prop}
    {s0 : Arm64.State} {f0 : MtMachineFrag} {rem : Nat}
    (hrun : s0.status = .Running)
    (hva : UserVaMapped s0.mem)
    (hsig : SigStateInvCore s0.os)
    (hrel : MtMachineRelProp (GhostMtState.ofSingle s0) f0)
    (hdisc : MtTpidrDiscardOnly f0)
    (hdit : MtDitRel (GhostMtState.ofSingle s0) f0)
    (hwp : iprop(singleThread (.own 1) ∗ ownMtFrag f0 ∗ effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred rem) ⊢
      |={⊤,⊤}=> wp (Extra := Extra) prog Φ mainTid ⊤ s0.pc)
    (hmon : MtExclMonUnknownOnly f0 := by first | assumption | exact mtExclMonUnknownOnly_unit)
    (hfpcr : s0.fpcr = 0#32 := by
      first
      | assumption
      | rfl
      | (apply _root_.AtomSep.MtIris.loadState_fpcr_of_eq_u; (with_reducible assumption); rfl))
    (hmov : s0.sve.pendingMovprfx = none := by
      first
      | assumption
      | rfl
      | (apply _root_.AtomSep.MtIris.loadState_pendingMovprfx_of_eq_u; (with_reducible assumption); rfl))
    (hhw : MtHwMonRel .conc (GhostMtState.ofSingle s0) f0 := by
      first | assumption | exact mtHwMonRel_unit .conc _) :
    Arm64.Process.ProcessPartialRunsToOutcome prog (MtState.ofSingle s0) Φ := by
  rw [wp_eq] at hwp
  exact mt_wpGen_adequacy_outcome hrun hva hsig hrel hdisc hdit hwp hmon hfpcr hmov hhw

/-- **Theorem 4.2 Corollary (`wpGen` → `ProcessPartialRunsTo`)**. -/
theorem mt_wp_adequacy_processPartialRunsTo {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {post : ProcessOutcome → Prop}
    {oom : MtState → Prop}
    {tracePost : ProcessOutcome → List Arm64.Effect → Prop}
    {s0 : Arm64.State} {f0 : MtMachineFrag} {rem : Nat}
    (hrun : s0.status = .Running)
    (hva : UserVaMapped s0.mem)
    (hsig : SigStateInvCore s0.os)
    (hrel : MtMachineRelProp (GhostMtState.ofSingle s0) f0)
    (hdisc : MtTpidrDiscardOnly f0)
    (hdit : MtDitRel (GhostMtState.ofSingle s0) f0)
    (hwp : iprop(singleThread (.own 1) ∗ ownMtFrag f0 ∗ effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred rem) ⊢
      |={⊤,⊤}=> wpGen (Extra := Extra) prog
        (fun ms term tr => match term with
          | .exited out => post out ∧ tracePost out tr
          | .oom _ => oom ms) mainTid ⊤ s0.pc)
    (hmon : MtExclMonUnknownOnly f0 := by first | assumption | exact mtExclMonUnknownOnly_unit)
    (hfpcr : s0.fpcr = 0#32 := by
      first
      | assumption
      | rfl
      | (apply _root_.AtomSep.MtIris.loadState_fpcr_of_eq_u; (with_reducible assumption); rfl))
    (hmov : s0.sve.pendingMovprfx = none := by
      first
      | assumption
      | rfl
      | (apply _root_.AtomSep.MtIris.loadState_pendingMovprfx_of_eq_u; (with_reducible assumption); rfl))
    (hhw : MtHwMonRel .conc (GhostMtState.ofSingle s0) f0 := by
      first | assumption | exact mtHwMonRel_unit .conc _) :
    Arm64.Process.ProcessPartialRunsTo prog (MtState.ofSingle s0) post oom tracePost := by
  intro ms' tr hsteps
  refine ⟨trivial, ?_⟩
  rcases mt_wpGen_adequacy_outcome hrun hva hsig hrel hdisc hdit hwp hmon hfpcr hmov hhw ms' tr hsteps with
    ⟨term, hterm, hΦ⟩ | hrun'
  · rcases hterm with ⟨out, hto, rfl⟩ | ⟨hoom, rfl⟩
    · exact Or.inl ⟨out, hto, hΦ⟩
    · exact Or.inr (Or.inl ⟨hoom, hΦ⟩)
  · exact Or.inr (Or.inr hrun')

/-- **Theorem 4.2 (erased-trace + LL/SC-monitor `wp` → `ProcessPartialRunsToOutcome`)**. -/
theorem mt_wp_adequacy_outcome_erased_excl {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {Φ : TermOutcome → List Arm64.Effect → Prop}
    {s0 : Arm64.State} {f0 : MtMachineFrag}
    (hrun : s0.status = .Running)
    (hva : UserVaMapped s0.mem)
    (hsig : SigStateInvCore s0.os)
    (hrel : MtMachineRelProp (GhostMtState.ofSingle s0) f0)
    (hdisc : MtTpidrDiscardOnly f0)
    (hdit : MtDitRel (GhostMtState.ofSingle s0) f0)
    (hwp : iprop(singleThread (.own 1) ∗ ownMtFrag f0 ∗ erasedTrace ∗ exclMonAt mainTid none) ⊢
      |={⊤,⊤}=> wp (Extra := Extra) prog Φ mainTid ⊤ s0.pc)
    (hmon : MtExclMonUnknownOnly f0 := by first | assumption | exact mtExclMonUnknownOnly_unit)
    (hfpcr : s0.fpcr = 0#32 := by
      first
      | assumption
      | rfl
      | (apply _root_.AtomSep.MtIris.loadState_fpcr_of_eq_u; (with_reducible assumption); rfl))
    (hmov : s0.sve.pendingMovprfx = none := by
      first
      | assumption
      | rfl
      | (apply _root_.AtomSep.MtIris.loadState_pendingMovprfx_of_eq_u; (with_reducible assumption); rfl))
    (hhw : MtHwMonRel .conc (GhostMtState.ofSingle s0) f0 := by
      first | assumption | exact mtHwMonRel_unit .conc _) :
    Arm64.Process.ProcessPartialRunsToOutcome prog (MtState.ofSingle s0) Φ := by
  rw [wp_eq] at hwp
  exact mt_wpGen_adequacy_outcome_erased_excl hrun hva hsig hrel hdisc hdit hwp hmon hfpcr hmov hhw

/-- **Theorem 4.2 (erased-trace `wp` → `ProcessPartialRunsToOutcome`)**. -/
theorem mt_wp_adequacy_outcome_erased {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {Φ : TermOutcome → List Arm64.Effect → Prop}
    {s0 : Arm64.State} {f0 : MtMachineFrag}
    (hrun : s0.status = .Running)
    (hva : UserVaMapped s0.mem)
    (hsig : SigStateInvCore s0.os)
    (hrel : MtMachineRelProp (GhostMtState.ofSingle s0) f0)
    (hdisc : MtTpidrDiscardOnly f0)
    (hdit : MtDitRel (GhostMtState.ofSingle s0) f0)
    (hwp : iprop(singleThread (.own 1) ∗ ownMtFrag f0 ∗ erasedTrace) ⊢
      |={⊤,⊤}=> wp (Extra := Extra) prog Φ mainTid ⊤ s0.pc)
    (hmon : MtExclMonUnknownOnly f0 := by first | assumption | exact mtExclMonUnknownOnly_unit)
    (hfpcr : s0.fpcr = 0#32 := by
      first
      | assumption
      | rfl
      | (apply _root_.AtomSep.MtIris.loadState_fpcr_of_eq_u; (with_reducible assumption); rfl))
    (hmov : s0.sve.pendingMovprfx = none := by
      first
      | assumption
      | rfl
      | (apply _root_.AtomSep.MtIris.loadState_pendingMovprfx_of_eq_u; (with_reducible assumption); rfl))
    (hhw : MtHwMonRel .conc (GhostMtState.ofSingle s0) f0 := by
      first | assumption | exact mtHwMonRel_unit .conc _) :
    Arm64.Process.ProcessPartialRunsToOutcome prog (MtState.ofSingle s0) Φ := by
  rw [wp_eq] at hwp
  exact mt_wpGen_adequacy_outcome_erased hrun hva hsig hrel hdisc hdit hwp hmon hfpcr hmov hhw

/-- **Theorem 4.2 Corollary (erased-trace + LL/SC-monitor `wpGen` → `ProcessPartialRunsTo`)**. -/
theorem mt_wp_adequacy_processPartialRunsTo_erased_excl {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {post : ProcessOutcome → Prop}
    {oom : MtState → Prop}
    {tracePost : ProcessOutcome → List Arm64.Effect → Prop}
    {s0 : Arm64.State} {f0 : MtMachineFrag}
    (hrun : s0.status = .Running)
    (hva : UserVaMapped s0.mem)
    (hsig : SigStateInvCore s0.os)
    (hrel : MtMachineRelProp (GhostMtState.ofSingle s0) f0)
    (hdisc : MtTpidrDiscardOnly f0)
    (hdit : MtDitRel (GhostMtState.ofSingle s0) f0)
    (hwp : iprop(singleThread (.own 1) ∗ ownMtFrag f0 ∗ erasedTrace ∗ exclMonAt mainTid none) ⊢
      |={⊤,⊤}=> wpGen (Extra := Extra) prog
        (fun ms term tr => match term with
          | .exited out => post out ∧ tracePost out tr
          | .oom _ => oom ms) mainTid ⊤ s0.pc)
    (hmon : MtExclMonUnknownOnly f0 := by first | assumption | exact mtExclMonUnknownOnly_unit)
    (hfpcr : s0.fpcr = 0#32 := by
      first
      | assumption
      | rfl
      | (apply _root_.AtomSep.MtIris.loadState_fpcr_of_eq_u; (with_reducible assumption); rfl))
    (hmov : s0.sve.pendingMovprfx = none := by
      first
      | assumption
      | rfl
      | (apply _root_.AtomSep.MtIris.loadState_pendingMovprfx_of_eq_u; (with_reducible assumption); rfl))
    (hhw : MtHwMonRel .conc (GhostMtState.ofSingle s0) f0 := by
      first | assumption | exact mtHwMonRel_unit .conc _) :
    Arm64.Process.ProcessPartialRunsTo prog (MtState.ofSingle s0) post oom tracePost := by
  intro ms' tr hsteps
  refine ⟨trivial, ?_⟩
  rcases mt_wpGen_adequacy_outcome_erased_excl hrun hva hsig hrel hdisc hdit hwp hmon hfpcr hmov hhw ms' tr hsteps with
    ⟨term, hterm, hΦ⟩ | hrun'
  · rcases hterm with ⟨out, hto, rfl⟩ | ⟨hoom, rfl⟩
    · exact Or.inl ⟨out, hto, hΦ⟩
    · exact Or.inr (Or.inl ⟨hoom, hΦ⟩)
  · exact Or.inr (Or.inr hrun')

/-- **Theorem 4.2 Corollary (erased-trace + LL/SC-monitor + `ownMode .conc` `wpGen` → `ProcessPartialRunsTo`)**. -/
theorem mt_wp_adequacy_processPartialRunsTo_erased_excl_mode {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {post : ProcessOutcome → Prop}
    {oom : MtState → Prop}
    {tracePost : ProcessOutcome → List Arm64.Effect → Prop}
    {s0 : Arm64.State} {f0 : MtMachineFrag}
    (hrun : s0.status = .Running)
    (hva : UserVaMapped s0.mem)
    (hsig : SigStateInvCore s0.os)
    (hrel : MtMachineRelProp (GhostMtState.ofSingle s0) f0)
    (hdisc : MtTpidrDiscardOnly f0)
    (hdit : MtDitRel (GhostMtState.ofSingle s0) f0)
    (hwp : iprop(ownMode .conc ∗ singleThread (.own 1) ∗ ownMtFrag f0 ∗ erasedTrace ∗ exclMonAt mainTid none) ⊢
      |={⊤,⊤}=> wpGen (Extra := Extra) prog
        (fun ms term tr => match term with
          | .exited out => post out ∧ tracePost out tr
          | .oom _ => oom ms) mainTid ⊤ s0.pc)
    (hmon : MtExclMonUnknownOnly f0 := by first | assumption | exact mtExclMonUnknownOnly_unit)
    (hfpcr : s0.fpcr = 0#32 := by
      first
      | assumption
      | rfl
      | (apply _root_.AtomSep.MtIris.loadState_fpcr_of_eq_u; (with_reducible assumption); rfl))
    (hmov : s0.sve.pendingMovprfx = none := by
      first
      | assumption
      | rfl
      | (apply _root_.AtomSep.MtIris.loadState_pendingMovprfx_of_eq_u; (with_reducible assumption); rfl))
    (hhw : MtHwMonRel .conc (GhostMtState.ofSingle s0) f0 := by
      first | assumption | exact mtHwMonRel_unit .conc _) :
    Arm64.Process.ProcessPartialRunsTo prog (MtState.ofSingle s0) post oom tracePost := by
  intro ms' tr hsteps
  refine ⟨trivial, ?_⟩
  rcases mt_wpGen_adequacy_outcome_erased_excl_mode hrun hva hsig hrel hdisc hdit hwp hmon hfpcr hmov hhw ms' tr hsteps with
    ⟨term, hterm, hΦ⟩ | hrun'
  · rcases hterm with ⟨out, hto, rfl⟩ | ⟨hoom, rfl⟩
    · exact Or.inl ⟨out, hto, hΦ⟩
    · exact Or.inr (Or.inl ⟨hoom, hΦ⟩)
  · exact Or.inr (Or.inr hrun')

/-- **Theorem 4.2 Corollary (erased-trace `wpGen` → `ProcessPartialRunsTo`)**. -/
theorem mt_wp_adequacy_processPartialRunsTo_erased {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {post : ProcessOutcome → Prop}
    {oom : MtState → Prop}
    {tracePost : ProcessOutcome → List Arm64.Effect → Prop}
    {s0 : Arm64.State} {f0 : MtMachineFrag}
    (hrun : s0.status = .Running)
    (hva : UserVaMapped s0.mem)
    (hsig : SigStateInvCore s0.os)
    (hrel : MtMachineRelProp (GhostMtState.ofSingle s0) f0)
    (hdisc : MtTpidrDiscardOnly f0)
    (hdit : MtDitRel (GhostMtState.ofSingle s0) f0)
    (hwp : iprop(singleThread (.own 1) ∗ ownMtFrag f0 ∗ erasedTrace) ⊢
      |={⊤,⊤}=> wpGen (Extra := Extra) prog
        (fun ms term tr => match term with
          | .exited out => post out ∧ tracePost out tr
          | .oom _ => oom ms) mainTid ⊤ s0.pc)
    (hmon : MtExclMonUnknownOnly f0 := by first | assumption | exact mtExclMonUnknownOnly_unit)
    (hfpcr : s0.fpcr = 0#32 := by
      first
      | assumption
      | rfl
      | (apply _root_.AtomSep.MtIris.loadState_fpcr_of_eq_u; (with_reducible assumption); rfl))
    (hmov : s0.sve.pendingMovprfx = none := by
      first
      | assumption
      | rfl
      | (apply _root_.AtomSep.MtIris.loadState_pendingMovprfx_of_eq_u; (with_reducible assumption); rfl))
    (hhw : MtHwMonRel .conc (GhostMtState.ofSingle s0) f0 := by
      first | assumption | exact mtHwMonRel_unit .conc _) :
    Arm64.Process.ProcessPartialRunsTo prog (MtState.ofSingle s0) post oom tracePost :=
  mt_wp_adequacy_processPartialRunsTo_erased_excl hrun hva hsig hrel hdisc hdit
    ((Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_left)).trans hwp) hmon hfpcr hmov hhw

/-- **Theorem 4.2 Corollary (`wp` → `ElfPartialRunsToOutcome`)**. -/
theorem mt_wp_adequacy_elfPartialRunsToOutcome {Extra : Nat → Iris.GFunctor}
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop}
    {Φ : ProcessInputs → TermOutcome → List Arm64.Effect → Prop}
    {prog : Arm64.Program}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hrun : ∀ cpu, cpuPre cpu → ∀ inputs, pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      ∃ (s0 : Arm64.State) (f0 : MtMachineFrag) (rem : Nat),
        img.loadState inputs cpu = .ok s0 ∧
        s0.status = .Running ∧
        UserVaMapped s0.mem ∧
        SigStateInvCore s0.os ∧
        MtMachineRelProp (GhostMtState.ofSingle s0) f0 ∧
        MtTpidrDiscardOnly f0 ∧
        MtDitRel (GhostMtState.ofSingle s0) f0 ∧
        MtExclMonUnknownOnly f0 ∧
        MtHwMonRel .conc (GhostMtState.ofSingle s0) f0 ∧
        (iprop(singleThread (.own 1) ∗ ownMtFrag f0 ∗ effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred rem) ⊢
          |={⊤,⊤}=> wp (Extra := Extra) prog (Φ inputs) mainTid ⊤ s0.pc)) :
    Arm64.Process.ElfPartialRunsToOutcome elfBytes pre Φ prog cpuPre := by
  refine ⟨img, hparse, fun cpu hcpu inputs hpre hauxv => ?_⟩
  obtain ⟨s0, f0, rem, hload, hst, hva, hsig, hrel, hdisc, hdit, hmon, hhw, hwp⟩ := hrun cpu hcpu inputs hpre hauxv
  exact ⟨s0, hload,
    mt_wp_adequacy_outcome hst hva hsig hrel hdisc hdit hwp hmon (loadState_fpcr_u hload)
      (loadState_pendingMovprfx_u hload) hhw⟩

/-- **Theorem 4.2 Corollary (`wpGen` → `ElfPartialRunsTo`)**. -/
theorem mt_wp_adequacy_elfPartialRunsTo {Extra : Nat → Iris.GFunctor}
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop}
    {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {prog : Arm64.Program}
    {tracePost : ProcessInputs → ProcessOutcome → List Arm64.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hrun : ∀ cpu, cpuPre cpu → ∀ inputs, pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      ∃ (s0 : Arm64.State) (f0 : MtMachineFrag) (rem : Nat),
        img.loadState inputs cpu = .ok s0 ∧
        s0.status = .Running ∧
        UserVaMapped s0.mem ∧
        SigStateInvCore s0.os ∧
        MtMachineRelProp (GhostMtState.ofSingle s0) f0 ∧
        MtTpidrDiscardOnly f0 ∧
        MtDitRel (GhostMtState.ofSingle s0) f0 ∧
        MtExclMonUnknownOnly f0 ∧
        MtHwMonRel .conc (GhostMtState.ofSingle s0) f0 ∧
        (iprop(singleThread (.own 1) ∗ ownMtFrag f0 ∗ effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred rem) ⊢
          |={⊤,⊤}=> wpGen (Extra := Extra) prog
            (fun ms term tr => match term with
              | .exited out => post inputs out ∧ tracePost inputs out tr
              | .oom _ => oom inputs ms) mainTid ⊤ s0.pc)) :
    Arm64.Process.ElfPartialRunsTo elfBytes pre post oom prog tracePost (cpuPre := cpuPre) := by
  refine ⟨img, hparse, fun cpu hcpu inputs hpre hauxv => ?_⟩
  obtain ⟨s0, f0, rem, hload, hst, hva, hsig, hrel, hdisc, hdit, hmon, hhw, htwp⟩ := hrun cpu hcpu inputs hpre hauxv
  exact ⟨s0, hload,
    mt_wp_adequacy_processPartialRunsTo hst hva hsig hrel hdisc hdit htwp hmon (loadState_fpcr_u hload)
      (loadState_pendingMovprfx_u hload) hhw⟩

/-! ## 4. Theorem 4.3 — Entry-Point / Function-Level Adequacy (`EntryCallOk`) -/

/-- Exact AAPCS64 return stopping predicate used by `Arm64.Process.EntryCallOk`: thread `mainTid`
    reaches `retAddr = ts0.regs.read 30#5` while running, preserving `sp` and callee-saved
    registers `x19`–`x29`, and satisfying `post ms0 msf tr`. -/
@[expose] def entryCallStop (ms0 : MtState) (ts0 : ThreadState)
    (post : MtState → MtState → List Arm64.Effect → Prop)
    (msf : MtState) (tr : List Arm64.Effect) : Prop :=
  ∃ tsf,
    msf.threads mainTid = some tsf ∧
    msf.shared.groupExit = none ∧
    tsf.status = .Running ∧
    tsf.pc = ts0.regs.read 30#5 ∧
    tsf.sp = ts0.sp ∧
    (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → tsf.regs.read i = ts0.regs.read i) ∧
    post ms0 msf tr

/-- Lift a single-threaded `MtState` (with running `mainTid` thread `ts0` and no other live
    threads) to its canonical `GhostMtState` with `nextLtid = 2`. For `MtState.ofSingle s0` and
    `ThreadState.ofSingle s0`, this is definitionally equal to `GhostMtState.ofSingle s0`. -/
@[expose] def GhostMtState.ofMain (ms : MtState) (ts : ThreadState) : GhostMtState where
  ms       := ms
  lthreads := fun lt => if lt == mainTid then some (mainTid, ts) else none
  nextLtid := 2

/-- **Theorem 4.3 (Entry-Point / Function-Level Adequacy `EntryCallOk` from CPS `twpStop`)**:
    for any single-threaded entry state satisfying `pre`, a CPS `twpStop` proof targeting
    `entryCallStop ms0 ts0 post` directly discharges `Arm64.Process.EntryCallOk prog entry pre post`. -/
theorem entryCallOk_adequacy {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {entry : BitVec 64}
    {pre : MtState → Prop}
    {post : MtState → MtState → List Arm64.Effect → Prop}
    (hwp : ∀ ms0 ts0,
      ms0.threads mainTid = some ts0 →
      ms0.shared.groupExit = none →
      ts0.status = .Running →
      ts0.pc = entry →
      prog.fetchMem ms0.shared.mem (ts0.regs.read 30#5) = none →
      pre ms0 →
      let g0 := GhostMtState.ofMain ms0 ts0
      MtStateWfU g0 ∧
      mtIsMultiThreaded g0 = false ∧
      ts0.futexWait = none ∧
      UserVaMapped ms0.shared.mem ∧
      MtSigStateInv g0 ∧
      MtFpcrInv g0 ∧
      MtMovprfxInv g0 ∧
      ∃ (f0 : MtMachineFrag) (rem : Nat),
        MtMachineRelProp g0 f0 ∧
        MtTpidrDiscardOnly f0 ∧
        MtDitRel g0 f0 ∧
        MtExclMonUnknownOnly f0 ∧
        MtHwMonRel .conc g0 f0 ∧
        (iprop(singleThread .discard ∗ ownMtFrag f0 ∗ effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred rem) ⊢
          |={⊤,⊤}=> twpStop (Extra := Extra) prog (entryCallStop ms0 ts0 post) mainTid ⊤ entry)) :
    Arm64.Process.EntryCallOk prog entry pre post := by
  intro ms0 ts0 hts0 hge0 hrun0 hpc0 hunm0 hpre0
  obtain ⟨hwf0, hnotmulti0, hfw0, hva0, hsig0, hfpcr0, hmov0, f0, rem, hrel0, hdisc0, hdit0, hmon0, hhw0, htwp⟩ :=
    hwp ms0 ts0 hts0 hge0 hrun0 hpc0 hunm0 hpre0
  exact single_twpStop_adequacy_mt (ms0 := GhostMtState.ofMain ms0 ts0) (ts0 := ts0)
    (dq_user := .discard) (dq_keep := .discard)
    (by rw [Iris.DFrac.op_discard]; exact Iris.DFrac.valid_discard)
    hwf0 hnotmulti0 hge0 (by simp [GhostMtState.ofMain, GhostMtState.threads]) hrun0 hfw0
    hva0 hsig0 hrel0 hdisc0 hdit0 (hpc0 ▸ htwp) hmon0 hfpcr0 hmov0 hhw0

/-! ## 5. Theorem 4.4 — Function-Level Constant-Time Adequacy (`entryCallCt_adequacy`) -/

/-- Inductive carrier proving that EVERY `MtStepsTrace` from `ms.ms` to a running return state at
    unmapped `retAddr` satisfies `stop msf (tr ++ tr_rem)`. -/
private def singleStepsCarrier {Extra : Nat → Iris.GFunctor}
    (prog : Arm64.Program)
    (stop : MtState → List Arm64.Effect → Prop)
    (retAddr : BitVec 64)
    (dq_keep : Iris.DFrac) : WpCarrier Extra :=
  fun tid E pc =>
    iprop(
      ⌜tid = mainTid ∧ E = ⊤⌝ →
      ∀ (ms : GhostMtState) (tr : List Arm64.Effect),
        ⌜ms.shared.groupExit = none⌝ →
        ⌜∃ ts, ms.threads mainTid = some ts ∧ ts.status = .Running ∧ ts.pc = pc ∧ ts.futexWait = none⌝ →
        ⌜∀ ms1 tr1, MtStepsTrace prog ms.ms ms1 tr1 → prog.fetchMem ms1.shared.mem retAddr = none⌝ →
        wsat (Extra := Extra) -∗
        ownE ⊤ -∗
        ownLcAuth 0 -∗
        MtStateInterpStop prog stop ms tr -∗
        singleThread dq_keep -∗
        ◇ ⌜∀ msf tr_rem tsf,
            MtStepsTrace prog ms.ms msf tr_rem →
            msf.threads mainTid = some tsf →
            msf.shared.groupExit = none →
            tsf.status = .Running →
            tsf.pc = retAddr →
            stop msf (tr ++ tr_rem)⌝
    )

private theorem mtStepsTrace_of_groupExit_some {prog : Arm64.Program}
    {ms msf : MtState} {tr : List Arm64.Effect} {st : ExecStatus}
    (hge : ms.shared.groupExit = some st) (h : MtStepsTrace prog ms msf tr) :
    msf = ms ∧ tr = [] := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | step h1 _ => exact False.elim (mtStep_not_of_groupExit_some hge h1)

private theorem singleStepsCarrier_step {Extra : Nat → Iris.GFunctor}
    (prog : Arm64.Program)
    (stop : MtState → List Arm64.Effect → Prop)
    (retAddr : BitVec 64)
    (dq_keep : Iris.DFrac)
    (hstop_ret : ∀ ms tr, stop ms tr →
      ∃ tsf, ms.threads mainTid = some tsf ∧ ms.shared.groupExit = none ∧ tsf.pc = retAddr)
    (tid : Tid) (E : CoPset) (pc : BitVec 64) :
    wpPreModeStop (Extra := Extra) .tot prog stop (singleStepsCarrier prog stop retAddr dq_keep) tid E pc ⊢
      singleStepsCarrier prog stop retAddr dq_keep tid E pc := by
  unfold singleStepsCarrier
  refine Iris.BI.imp_intro ?_
  refine Iris.BI.and_comm.mp.trans (Iris.BI.pure_elim_left fun ⟨htid, hE⟩ => ?_)
  subst htid; subst hE
  refine Iris.BI.forall_intro fun ms => Iris.BI.forall_intro fun tr => ?_
  refine Iris.BI.imp_intro ?_
  refine Iris.BI.and_comm.mp.trans (Iris.BI.pure_elim_left fun hge => ?_)
  refine Iris.BI.imp_intro ?_
  refine Iris.BI.and_comm.mp.trans (Iris.BI.pure_elim_left fun ⟨ts, hts, hrun, hpc, hfw⟩ => ?_)
  refine Iris.BI.imp_intro ?_
  refine Iris.BI.and_comm.mp.trans (Iris.BI.pure_elim_left fun hunm => ?_)
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  intro m x hx
  cases m with
  | zero => exact Or.inl fun k hk => absurd hk (Nat.not_lt_zero k)
  | succ m' =>
    right
    have hmeta :
        iprop(((((wpPreModeStop (Extra := Extra) .tot prog stop
                    (singleStepsCarrier prog stop retAddr dq_keep) mainTid ⊤ pc ∗
                  wsat) ∗ ownE ⊤) ∗ ownLcAuth 0) ∗ MtStateInterpStop prog stop ms tr) ∗ singleThread dq_keep) ⊢
          ⌜MtStateWfU ms ∧ (ms.procStatus = .Running ∨ stop ms.ms tr) ∧ mtIsMultiThreaded ms = false⌝ :=
      (Iris.BI.sep_mono Iris.BI.sep_elim_right .rfl).trans mtStateInterpStop_extract_single
    obtain ⟨hwf, _, hnotmulti⟩ := hmeta (m' + 1) x hx
    have hsig : MtSigStateInv ms := by
      have he :
          iprop(((((wpPreModeStop (Extra := Extra) .tot prog stop
                      (singleStepsCarrier prog stop retAddr dq_keep) mainTid ⊤ pc ∗
                    wsat) ∗ ownE ⊤) ∗ ownLcAuth 0) ∗ MtStateInterpStop prog stop ms tr) ∗ singleThread dq_keep) ⊢
            ⌜MtSigStateInv ms⌝ := by
        refine Iris.BI.sep_elim_left.trans (Iris.BI.sep_elim_right.trans ?_)
        rw [mtStateInterpStop_eq]
        exact Iris.BI.sep_elim_left.trans ((ownMtStateAuth_valid ms).trans (Iris.BI.pure_mono fun h => h.2))
      exact he (m' + 1) x hx
    have hlive_main : liveOsTid ms mainTid = some mainTid := mtStateWfU_liveOsTid_main hwf hts hrun
    have hts_raw : ms.ms.threads mainTid = some ts := by
      obtain ⟨os, hl⟩ := (GhostMtState.threads_eq_some_iff ms mainTid ts).mp hts
      have hos : os = mainTid := ((mtStateWfU_coupled hwf).1 mainTid os ts hl).mp rfl
      subst hos
      exact ((mtStateWfU_coupled hwf).2.1 mainTid mainTid ts hl hrun).2.2
    have hguard : ∀ ts', ms.threads mainTid = some ts' → ts'.status = .Running →
        ts'.pc = pc ∧ ts'.futexWait = none := by
      intro ts' hts' _
      rw [hts] at hts'; cases hts'
      exact ⟨hpc, hfw⟩
    have hprep :
        iprop(((((wpPreModeStop (Extra := Extra) .tot prog stop
                    (singleStepsCarrier prog stop retAddr dq_keep) mainTid ⊤ pc ∗
                  wsat) ∗ ownE ⊤) ∗ ownLcAuth 0) ∗ MtStateInterpStop prog stop ms tr) ∗ singleThread dq_keep) ⊢
          iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth 0 ∗
            (|={⊤, ∅}=> (
              ⌜stop ms.ms tr⌝ ∨
              (⌜ThreadCanStepOrDoneU prog ms mainTid⌝ ∗
               ∀ (os : Tid) (ms'_raw : MtState),
                 ⌜liveOsTid ms mainTid = some os ∧ MtStep prog ms.ms os ms'_raw⌝ -∗
                 (emp -∗ |={∅, ⊤}=> (∃ ms' : GhostMtState,
                   ⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' mainTid⌝ ∗
                   MtStateInterpStop prog stop ms' (tr ++ mtStepEffects prog ms.ms os ms'_raw) ∗
                   threadContOf .tot (singleStepsCarrier prog stop retAddr dq_keep) mainTid ⊤
                     (threadNextU ms' mainTid) ∗
                   wokenRegsPoolU ms ms' mainTid (ms.nextTid - 1) ∗
                   (if ms'.nextTid > ms.nextTid then
                     threadContU .tot (singleStepsCarrier prog stop retAddr dq_keep) ms' ms.nextTid ⊤
                    else emp)))))) ∗
            singleThread dq_keep) := by
      have happ :
          iprop(wpPreModeStop (Extra := Extra) .tot prog stop
                  (singleStepsCarrier prog stop retAddr dq_keep) mainTid ⊤ pc ∗
                MtStateInterpStop prog stop ms tr) ⊢
            |={⊤, ∅}=> (
              ⌜stop ms.ms tr⌝ ∨
              (⌜ThreadCanStepOrDoneU prog ms mainTid⌝ ∗
               ∀ (os : Tid) (ms'_raw : MtState),
                 ⌜liveOsTid ms mainTid = some os ∧ MtStep prog ms.ms os ms'_raw⌝ -∗
                 (emp -∗ |={∅, ⊤}=> (∃ ms' : GhostMtState,
                   ⌜ms'.ms = ms'_raw ∧ GhostMtStepRel ms ms' mainTid⌝ ∗
                   MtStateInterpStop prog stop ms' (tr ++ mtStepEffects prog ms.ms os ms'_raw) ∗
                   threadContOf .tot (singleStepsCarrier prog stop retAddr dq_keep) mainTid ⊤
                     (threadNextU ms' mainTid) ∗
                   wokenRegsPoolU ms ms' mainTid (ms.nextTid - 1) ∗
                   (if ms'.nextTid > ms.nextTid then
                     threadContU .tot (singleStepsCarrier prog stop retAddr dq_keep) ms' ms.nextTid ⊤
                    else emp))))) := by
        rw [wpPreModeStop_eq, wpOneStepModeStop_eq]
        simp only [laterMode_tot, lcMode_tot]
        refine ((Iris.BI.sep_mono ((Iris.BI.forall_elim (PROP := MtIPropFor Extra) ms).trans
          (Iris.BI.forall_elim tr)) .rfl).trans (Iris.BI.wand_elim .rfl)).trans ?_
        exact (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl (Iris.BI.pure_intro hguard))).trans
          (Iris.BI.wand_elim .rfl)
      exact (sep_re_l6_to_r5 _ _ _ _ _ _).trans
        (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono happ .rfl))))
    obtain ⟨y1, hy1⟩ := fupd_elim_holds (E1 := ⊤) (E2 := ∅) (hprep (m' + 1) x hx)
    rcases sep_or_pull3 _ _ _ _ _ _ (m' + 1) y1 hy1 with hstop | hy1R
    · change stop ms.ms tr at hstop
      intro msf tr_rem tsf hsteps htsf hgef _ _
      cases hsteps with
      | refl => simpa using hstop
      | @step _ ms2 _ tid1 tr2 h1 h2 =>
        exfalso
        have htid1 : tid1 = mainTid := by
          obtain ⟨_, ts1, hts1, hrun1⟩ := mtStep_has_thread h1
          exact mtStateWfU_only_main_os_of_not_multi hwf hnotmulti hts1 hrun1
        subst htid1
        obtain ⟨tsm, htsm, _, hpc_ret⟩ := hstop_ret ms.ms tr hstop
        rw [hts_raw] at htsm; cases htsm
        have hunm_now : prog.fetchState (ms.ms.toThreadSingle ts) = none := by
          have hfm : prog.fetchMem ms.shared.mem ts.pc = none := by
            rw [hpc_ret]; exact hunm ms.ms [] (.refl ms.ms)
          simp only [Arm64.CpuProgram.fetchState, MtState.toThreadSingle, hfm, ite_self]
        have hge2 : ms2.shared.groupExit = some .Halted := by
          cases h1 with
          | exec _ hts1 _ _ hfetch _ _ => rw [hts_raw] at hts1; cases hts1; rw [hunm_now] at hfetch; cases hfetch
          | exec_svc _ hts1 _ _ hfetch _ _ => rw [hts_raw] at hts1; cases hts1; rw [hunm_now] at hfetch; cases hfetch
          | exec_svc_movprfx _ hts1 _ _ hfetch _ => rw [hts_raw] at hts1; cases hts1; rw [hunm_now] at hfetch; cases hfetch
          | halt_unmapped _ _ _ _ _ _ => simp [MtState.applyThreadSingle]
          | deliver_sig _ _ hts1 _ _ _ hsig' _ =>
            rw [hts_raw] at hts1; cases hts1
            rw [isDeliverableSig_eq_false_of_inv hsig hwf hts] at hsig'; cases hsig'
          | exec_rt_sigreturn_trampoline _ _ hts1 _ _ hdepth _ _ =>
            rw [hts_raw] at hts1; cases hts1
            have hd0 := mtStateWfU_sigTrampolineDepth hwf hts; omega
          | futex_signal_wake _ _ hts1 _ hwait _ _ => rw [hts_raw] at hts1; cases hts1; rw [hfw] at hwait; cases hwait
          | futex_spurious_wake _ hts1 _ hwait _ _ => rw [hts_raw] at hts1; cases hts1; rw [hfw] at hwait; cases hwait
          | futex_deadlock_stutter _ hts1 _ hwait _ _ => rw [hts_raw] at hts1; cases hts1; rw [hfw] at hwait; cases hwait
        obtain ⟨rfl, _⟩ := mtStepsTrace_of_groupExit_some hge2 h2
        rw [hge2] at hgef; cases hgef
    · intro msf tr_rem tsf hsteps htsf hgef hrunf hpcf
      cases hsteps with
      | refl =>
        -- Intermediate state cannot have `ts.pc = retAddr`: `halt_unmapped` would reach `stop` with `.Halted`!
        exfalso
        rw [hts_raw] at htsf; cases htsf
        have hunm_now : prog.fetchState (ms.ms.toThreadSingle ts) = none := by
          have hfm : prog.fetchMem ms.shared.mem ts.pc = none := by
            rw [hpcf]; exact hunm ms.ms [] (.refl ms.ms)
          simp only [Arm64.CpuProgram.fetchState, MtState.toThreadSingle, hfm, ite_self]
        let ms_halt := ms.ms.applyThreadSingle mainTid ts { ms.ms.toThreadSingle ts with status := .Halted } ts.exclMon false
        have h_halt : MtStep prog ms.ms mainTid ms_halt :=
          MtStep.halt_unmapped hge hts_raw hrun hfw
            (fun _ hdepth => by have hd0 := mtStateWfU_sigTrampolineDepth hwf hts; omega) hunm_now
        have hopen :
            iprop(wsat (Extra := Extra) ∗ ownE ∅ ∗ ownLcAuth 0 ∗
              (⌜ThreadCanStepOrDoneU prog ms mainTid⌝ ∗
               ∀ (os : Tid) (ms2 : MtState),
                 ⌜liveOsTid ms mainTid = some os ∧ MtStep prog ms.ms os ms2⌝ -∗
                 (emp -∗ |={∅, ⊤}=> (∃ ms' : GhostMtState,
                   ⌜ms'.ms = ms2 ∧ GhostMtStepRel ms ms' mainTid⌝ ∗
                   MtStateInterpStop prog stop ms' (tr ++ mtStepEffects prog ms.ms os ms2) ∗
                   threadContOf .tot (singleStepsCarrier prog stop retAddr dq_keep) mainTid ⊤
                     (threadNextU ms' mainTid) ∗
                   wokenRegsPoolU ms ms' mainTid (ms.nextTid - 1) ∗
                   (if ms'.nextTid > ms.nextTid then
                     threadContU .tot (singleStepsCarrier prog stop retAddr dq_keep) ms' ms.nextTid ⊤
                    else emp)))) ∗
              singleThread dq_keep) ⊢
            iprop(wsat ∗ ownE ∅ ∗ ownLcAuth 0 ∗
              (|={∅, ⊤}=> (∃ ms' : GhostMtState,
                ⌜ms'.ms = ms_halt ∧ GhostMtStepRel ms ms' mainTid⌝ ∗
                MtStateInterpStop prog stop ms' (tr ++ mtStepEffects prog ms.ms mainTid ms_halt) ∗
                threadContOf .tot (singleStepsCarrier prog stop retAddr dq_keep) mainTid ⊤
                  (threadNextU ms' mainTid) ∗
                wokenRegsPoolU ms ms' mainTid (ms.nextTid - 1) ∗
                (if ms'.nextTid > ms.nextTid then
                  threadContU .tot (singleStepsCarrier prog stop retAddr dq_keep) ms' ms.nextTid ⊤
                 else emp))) ∗
              singleThread dq_keep) := by
          refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono ?_ .rfl)))
          refine Iris.BI.sep_elim_right.trans ((Iris.BI.forall_elim mainTid).trans ((Iris.BI.forall_elim ms_halt).trans ?_))
          refine ((Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl (Iris.BI.pure_intro ⟨hlive_main, h_halt⟩))).trans
            (Iris.BI.wand_elim .rfl)).trans ?_
          exact Iris.BI.sep_emp.mpr.trans (Iris.BI.wand_elim .rfl)
        obtain ⟨y2, hy2⟩ := fupd_elim_holds (E1 := ∅) (E2 := ⊤) (hopen (m' + 1) y1 hy1R)
        obtain ⟨ms_h, hy2_ex⟩ := sep_exists_pull3_holds hy2
        have hms_h_eq : ms_h.ms = ms_halt := by
          have he :
              iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth 0 ∗
                (⌜ms_h.ms = ms_halt ∧ GhostMtStepRel ms ms_h mainTid⌝ ∗
                 MtStateInterpStop prog stop ms_h (tr ++ mtStepEffects prog ms.ms mainTid ms_halt) ∗
                 threadContOf .tot (singleStepsCarrier prog stop retAddr dq_keep) mainTid ⊤
                   (threadNextU ms_h mainTid) ∗
                 wokenRegsPoolU ms ms_h mainTid (ms.nextTid - 1) ∗
                 (if ms_h.nextTid > ms.nextTid then
                   threadContU .tot (singleStepsCarrier prog stop retAddr dq_keep) ms_h ms.nextTid ⊤
                  else emp)) ∗
                singleThread dq_keep) ⊢ ⌜ms_h.ms = ms_halt⌝ :=
            Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
              (Iris.BI.sep_elim_left.trans (Iris.BI.sep_elim_left.trans (Iris.BI.pure_mono And.left)))))
          exact he (m' + 1) y2 hy2_ex
        have hmeta_h :
            iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth 0 ∗
              (⌜ms_h.ms = ms_halt ∧ GhostMtStepRel ms ms_h mainTid⌝ ∗
               MtStateInterpStop prog stop ms_h (tr ++ mtStepEffects prog ms.ms mainTid ms_halt) ∗
               threadContOf .tot (singleStepsCarrier prog stop retAddr dq_keep) mainTid ⊤
                 (threadNextU ms_h mainTid) ∗
               wokenRegsPoolU ms ms_h mainTid (ms.nextTid - 1) ∗
               (if ms_h.nextTid > ms.nextTid then
                 threadContU .tot (singleStepsCarrier prog stop retAddr dq_keep) ms_h ms.nextTid ⊤
                else emp)) ∗
              singleThread dq_keep) ⊢
              ⌜MtStateWfU ms_h ∧
               (ms_h.procStatus = .Running ∨ stop ms_h.ms (tr ++ mtStepEffects prog ms.ms mainTid ms_halt)) ∧
               mtIsMultiThreaded ms_h = false⌝ :=
          Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
            ((Iris.BI.sep_mono (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_left) .rfl).trans
              mtStateInterpStop_extract_single)))
        obtain ⟨hwf_h, hrun_or_h, _⟩ := hmeta_h (m' + 1) y2 hy2_ex
        have hge_h : ms_h.shared.groupExit = some .Halted := by
          rw [GhostMtState.shared, hms_h_eq]; simp [ms_halt, MtState.applyThreadSingle]
        rcases hrun_or_h with hrun_h | hstop_h
        · have hne := (mtStateWfU_procStatus_running_iff hwf_h).mp hrun_h
          rw [hge_h] at hne; cases hne
        · obtain ⟨_, _, hge_none, _⟩ := hstop_ret ms_h.ms _ hstop_h
          rw [hge_h] at hge_none; cases hge_none
      | @step _ ms2_raw _ tid1 tr2 h1 h2 =>
        have htid1 : tid1 = mainTid := by
          obtain ⟨_, ts1, hts1, hrun1⟩ := mtStep_has_thread h1
          exact mtStateWfU_only_main_os_of_not_multi hwf hnotmulti hts1 hrun1
        subst htid1
        rw [← List.append_assoc]
        let tr' := tr ++ mtStepEffects prog ms.ms mainTid ms2_raw
        have hopen :
            iprop(wsat (Extra := Extra) ∗ ownE ∅ ∗ ownLcAuth 0 ∗
              (⌜ThreadCanStepOrDoneU prog ms mainTid⌝ ∗
               ∀ (os : Tid) (ms' : MtState),
                 ⌜liveOsTid ms mainTid = some os ∧ MtStep prog ms.ms os ms'⌝ -∗
                 (emp -∗ |={∅, ⊤}=> (∃ g' : GhostMtState,
                   ⌜g'.ms = ms' ∧ GhostMtStepRel ms g' mainTid⌝ ∗
                   MtStateInterpStop prog stop g' (tr ++ mtStepEffects prog ms.ms os ms') ∗
                   threadContOf .tot (singleStepsCarrier prog stop retAddr dq_keep) mainTid ⊤
                     (threadNextU g' mainTid) ∗
                   wokenRegsPoolU ms g' mainTid (ms.nextTid - 1) ∗
                   (if g'.nextTid > ms.nextTid then
                     threadContU .tot (singleStepsCarrier prog stop retAddr dq_keep) g' ms.nextTid ⊤
                    else emp)))) ∗
              singleThread dq_keep) ⊢
            iprop(wsat ∗ ownE ∅ ∗ ownLcAuth 0 ∗
              (|={∅, ⊤}=> (∃ g' : GhostMtState,
                ⌜g'.ms = ms2_raw ∧ GhostMtStepRel ms g' mainTid⌝ ∗
                MtStateInterpStop prog stop g' tr' ∗
                threadContOf .tot (singleStepsCarrier prog stop retAddr dq_keep) mainTid ⊤
                  (threadNextU g' mainTid) ∗
                wokenRegsPoolU ms g' mainTid (ms.nextTid - 1) ∗
                (if g'.nextTid > ms.nextTid then
                  threadContU .tot (singleStepsCarrier prog stop retAddr dq_keep) g' ms.nextTid ⊤
                 else emp))) ∗
              singleThread dq_keep) := by
          refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono ?_ .rfl)))
          refine Iris.BI.sep_elim_right.trans ((Iris.BI.forall_elim mainTid).trans ((Iris.BI.forall_elim ms2_raw).trans ?_))
          refine ((Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl (Iris.BI.pure_intro ⟨hlive_main, h1⟩))).trans
            (Iris.BI.wand_elim .rfl)).trans ?_
          exact Iris.BI.sep_emp.mpr.trans (Iris.BI.wand_elim .rfl)
        obtain ⟨y2, hy2⟩ := fupd_elim_holds (E1 := ∅) (E2 := ⊤) (hopen (m' + 1) y1 hy1R)
        obtain ⟨ms2, hy2_ex⟩ := sep_exists_pull3_holds hy2
        have hms2_eq : ms2.ms = ms2_raw := by
          have he :
              iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth 0 ∗
                (⌜ms2.ms = ms2_raw ∧ GhostMtStepRel ms ms2 mainTid⌝ ∗
                 MtStateInterpStop prog stop ms2 tr' ∗
                 threadContOf .tot (singleStepsCarrier prog stop retAddr dq_keep) mainTid ⊤
                   (threadNextU ms2 mainTid) ∗
                 wokenRegsPoolU ms ms2 mainTid (ms.nextTid - 1) ∗
                 (if ms2.nextTid > ms.nextTid then
                   threadContU .tot (singleStepsCarrier prog stop retAddr dq_keep) ms2 ms.nextTid ⊤
                  else emp)) ∗
                singleThread dq_keep) ⊢ ⌜ms2.ms = ms2_raw⌝ :=
            Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
              (Iris.BI.sep_elim_left.trans (Iris.BI.sep_elim_left.trans (Iris.BI.pure_mono And.left)))))
          exact he (m' + 1) y2 hy2_ex
        have hy2_body :
            iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth 0 ∗
              (MtStateInterpStop prog stop ms2 tr' ∗
               threadContOf .tot (singleStepsCarrier prog stop retAddr dq_keep) mainTid ⊤
                 (threadNextU ms2 mainTid) ∗
               wokenRegsPoolU ms ms2 mainTid (ms.nextTid - 1) ∗
               (if ms2.nextTid > ms.nextTid then
                 threadContU .tot (singleStepsCarrier prog stop retAddr dq_keep) ms2 ms.nextTid ⊤
                else emp)) ∗
              singleThread dq_keep) (m' + 1) y2 := by
          have hdrop_rel :
              iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth 0 ∗
                (⌜ms2.ms = ms2_raw ∧ GhostMtStepRel ms ms2 mainTid⌝ ∗
                 MtStateInterpStop prog stop ms2 tr' ∗
                 threadContOf .tot (singleStepsCarrier prog stop retAddr dq_keep) mainTid ⊤
                   (threadNextU ms2 mainTid) ∗
                 wokenRegsPoolU ms ms2 mainTid (ms.nextTid - 1) ∗
                 (if ms2.nextTid > ms.nextTid then
                   threadContU .tot (singleStepsCarrier prog stop retAddr dq_keep) ms2 ms.nextTid ⊤
                  else emp)) ∗
                singleThread dq_keep) ⊢
              iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth 0 ∗
                (MtStateInterpStop prog stop ms2 tr' ∗
                 threadContOf .tot (singleStepsCarrier prog stop retAddr dq_keep) mainTid ⊤
                   (threadNextU ms2 mainTid) ∗
                 wokenRegsPoolU ms ms2 mainTid (ms.nextTid - 1) ∗
                 (if ms2.nextTid > ms.nextTid then
                   threadContU .tot (singleStepsCarrier prog stop retAddr dq_keep) ms2 ms.nextTid ⊤
                  else emp)) ∗
                singleThread dq_keep) :=
            Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
              (Iris.BI.sep_mono Iris.BI.sep_elim_right .rfl)))
          exact hdrop_rel (m' + 1) y2 hy2_ex
        have hmeta2 :
            iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth 0 ∗
              (MtStateInterpStop prog stop ms2 tr' ∗
               threadContOf .tot (singleStepsCarrier prog stop retAddr dq_keep) mainTid ⊤
                 (threadNextU ms2 mainTid) ∗
               wokenRegsPoolU ms ms2 mainTid (ms.nextTid - 1) ∗
               (if ms2.nextTid > ms.nextTid then
                 threadContU .tot (singleStepsCarrier prog stop retAddr dq_keep) ms2 ms.nextTid ⊤
                else emp)) ∗
              singleThread dq_keep) ⊢
              ⌜MtStateWfU ms2 ∧ (ms2.procStatus = .Running ∨ stop ms2.ms tr') ∧ mtIsMultiThreaded ms2 = false⌝ :=
          Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
            ((Iris.BI.sep_mono Iris.BI.sep_elim_left .rfl).trans mtStateInterpStop_extract_single)))
        obtain ⟨hwf2, _, _⟩ := hmeta2 (m' + 1) y2 hy2_body
        cases hge2 : ms2.shared.groupExit with
        | some st =>
          exfalso
          have hge2_raw : ms2_raw.shared.groupExit = some st := by rw [← hms2_eq]; exact hge2
          obtain ⟨rfl, _⟩ := mtStepsTrace_of_groupExit_some hge2_raw h2
          rw [hge2_raw] at hgef; cases hgef
        | none =>
          obtain ⟨ts2, hts2, hrun2⟩ := hwf2.2.2.2.2.2.2.1 hge2
          cases hfw2 : ts2.futexWait with
          | some uaddr =>
            exfalso
            have htn : threadNextU ms2 mainTid = .blocked ts2.pc (machineRegsOfThread ts2) := by
              rw [threadNextU_eq]; simp [hge2, hts2, hrun2, execStatus_beq_running, hfw2]
            have hbot :
                iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth 0 ∗
                  (MtStateInterpStop prog stop ms2 tr' ∗
                   threadContOf .tot (singleStepsCarrier prog stop retAddr dq_keep) mainTid ⊤
                     (threadNextU ms2 mainTid) ∗
                   wokenRegsPoolU ms ms2 mainTid (ms.nextTid - 1) ∗
                   (if ms2.nextTid > ms.nextTid then
                     threadContU .tot (singleStepsCarrier prog stop retAddr dq_keep) ms2 ms.nextTid ⊤
                    else emp)) ∗
                  singleThread dq_keep) ⊢ (⌜False⌝ : MtIPropFor Extra) := by
              rw [htn, threadContOf_blocked_tot]
              exact Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans (Iris.BI.sep_elim_right.trans
                (Iris.BI.sep_elim_left.trans (Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_left))))
            exact hbot (m' + 1) y2 hy2_body
          | none =>
            have htn : threadNextU ms2 mainTid = .runnable ts2.pc := by
              rw [threadNextU_eq]; simp [hge2, hts2, hrun2, execStatus_beq_running, hfw2]
            have hunm2 : ∀ ms1 tr1, MtStepsTrace prog ms2.ms ms1 tr1 → prog.fetchMem ms1.shared.mem retAddr = none :=
              fun ms1 tr1 htr1 => hunm ms1 (mtStepEffects prog ms.ms mainTid ms2_raw ++ tr1)
                (.step h1 (hms2_eq ▸ htr1))
            have hih :
                iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth 0 ∗
                  (MtStateInterpStop prog stop ms2 tr' ∗
                   threadContOf .tot (singleStepsCarrier prog stop retAddr dq_keep) mainTid ⊤
                     (threadNextU ms2 mainTid) ∗
                   wokenRegsPoolU ms ms2 mainTid (ms.nextTid - 1) ∗
                   (if ms2.nextTid > ms.nextTid then
                     threadContU .tot (singleStepsCarrier prog stop retAddr dq_keep) ms2 ms.nextTid ⊤
                    else emp)) ∗
                  singleThread dq_keep) ⊢
                  ◇ ⌜∀ msf' tr_rem' tsf',
                      MtStepsTrace prog ms2.ms msf' tr_rem' →
                      msf'.threads mainTid = some tsf' →
                      msf'.shared.groupExit = none →
                      tsf'.status = .Running →
                      tsf'.pc = retAddr →
                      stop msf' (tr' ++ tr_rem')⌝ := by
              rw [htn, threadContOf_runnable]
              have hdrop :
                  iprop(MtStateInterpStop (Extra := Extra) prog stop ms2 tr' ∗
                        singleStepsCarrier prog stop retAddr dq_keep mainTid ⊤ ts2.pc ∗
                        wokenRegsPoolU ms ms2 mainTid (ms.nextTid - 1) ∗
                        (if ms2.nextTid > ms.nextTid then
                          threadContU .tot (singleStepsCarrier prog stop retAddr dq_keep) ms2 ms.nextTid ⊤
                         else emp)) ⊢
                    iprop(singleStepsCarrier prog stop retAddr dq_keep mainTid ⊤ ts2.pc ∗
                          MtStateInterpStop prog stop ms2 tr') :=
                (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_left).trans Iris.BI.sep_comm.mp
              refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
                (Iris.BI.sep_mono hdrop .rfl)))).trans ?_
              refine (sep_re_r5_to_l6 _ _ _ _ _ _).trans ?_
              have happ :
                  singleStepsCarrier (Extra := Extra) prog stop retAddr dq_keep mainTid ⊤ ts2.pc ⊢
                    iprop(wsat -∗ ownE ⊤ -∗ ownLcAuth 0 -∗
                          MtStateInterpStop prog stop ms2 tr' -∗ singleThread dq_keep -∗
                          ◇ ⌜∀ msf' tr_rem' tsf',
                              MtStepsTrace prog ms2.ms msf' tr_rem' →
                              msf'.threads mainTid = some tsf' →
                              msf'.shared.groupExit = none →
                              tsf'.status = .Running →
                              tsf'.pc = retAddr →
                              stop msf' (tr' ++ tr_rem')⌝) := by
                unfold singleStepsCarrier
                refine ((Iris.BI.and_intro .rfl (Iris.BI.pure_intro ⟨rfl, rfl⟩)).trans (Iris.BI.imp_elim .rfl)).trans ?_
                refine ((Iris.BI.forall_elim ms2).trans (Iris.BI.forall_elim tr')).trans ?_
                refine ((Iris.BI.and_intro .rfl (Iris.BI.pure_intro hge2)).trans (Iris.BI.imp_elim .rfl)).trans ?_
                refine ((Iris.BI.and_intro .rfl (Iris.BI.pure_intro ⟨ts2, hts2, hrun2, rfl, hfw2⟩)).trans
                  (Iris.BI.imp_elim .rfl)).trans ?_
                exact (Iris.BI.and_intro .rfl (Iris.BI.pure_intro hunm2)).trans (Iris.BI.imp_elim .rfl)
              refine (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono
                (Iris.BI.sep_mono happ .rfl) .rfl) .rfl) .rfl) .rfl).trans ?_
              refine (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono
                (Iris.BI.wand_elim .rfl) .rfl) .rfl) .rfl) .rfl).trans ?_
              refine (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono
                (Iris.BI.wand_elim .rfl) .rfl) .rfl) .rfl).trans ?_
              refine (Iris.BI.sep_mono (Iris.BI.sep_mono
                (Iris.BI.wand_elim .rfl) .rfl) .rfl).trans ?_
              refine (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans ?_
              exact Iris.BI.wand_elim .rfl
            exact except0_elim_holds (hih (m' + 1) y2 hy2_body) msf tr2 tsf (hms2_eq.symm ▸ h2) htsf hgef hrunf hpcf

/-- Trace-agreement adequacy for single-threaded `twpStop` returning to an unmapped sentinel
    `retAddr`: every `MtStepsTrace prog ms0.ms msf tr` reaching a running state at `retAddr`
    satisfies `stop msf tr`. -/
theorem single_twpStop_stepsTrace_spec {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {ms0 : GhostMtState} {ts0 : ThreadState} {f0 : MtMachineFrag} {rem : Nat}
    {retAddr : BitVec 64}
    (hstop_ret : ∀ ms tr, stop ms tr →
      ∃ tsf, ms.threads mainTid = some tsf ∧ ms.shared.groupExit = none ∧ tsf.pc = retAddr)
    (hunm : ∀ ms1 tr1, MtStepsTrace prog ms0.ms ms1 tr1 → prog.fetchMem ms1.shared.mem retAddr = none)
    (hwf0 : MtStateWfU ms0)
    (hnotmulti0 : mtIsMultiThreaded ms0 = false)
    (hge0 : ms0.shared.groupExit = none)
    (hts0 : ms0.threads mainTid = some ts0)
    (hrun0 : ts0.status = .Running)
    (hfw0 : ts0.futexWait = none)
    (hva0 : UserVaMapped ms0.shared.mem)
    (hsig0 : MtSigStateInv ms0)
    (hrel0 : MtMachineRelProp ms0 f0)
    (hdisc0 : MtTpidrDiscardOnly f0)
    (hdit0 : MtDitRel ms0 f0)
    (htwp : iprop(singleThread .discard ∗ ownMtFrag f0 ∗ effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred rem) ⊢
      |={⊤,⊤}=> twpStop (Extra := Extra) prog stop mainTid ⊤ ts0.pc)
    (hmon0 : MtExclMonUnknownOnly f0 := by first | assumption | exact mtExclMonUnknownOnly_unit)
    (hfpcr0 : MtFpcrInv ms0 := by
      first
      | assumption
      | (exact (mtFpcrInv_ofSingle_iff _).mpr rfl)
      | (exact (mtFpcrInv_ofSingle_iff _).mpr
          (by apply _root_.AtomSep.MtIris.loadState_fpcr_of_eq_u; (with_reducible assumption); rfl)))
    (hmov0 : MtMovprfxInv ms0 := by
      first
      | assumption
      | (exact (mtMovprfxInv_ofSingle_iff _).mpr rfl)
      | (exact (mtMovprfxInv_ofSingle_iff _).mpr
          (by apply _root_.AtomSep.MtIris.loadState_pendingMovprfx_of_eq_u; (with_reducible assumption); rfl)))
    (hhw0 : MtHwMonRel .conc ms0 f0 := by
      first | assumption | exact mtHwMonRel_unit .conc _) :
    ∀ msf tr tsf,
      MtStepsTrace prog ms0.ms msf tr →
      msf.threads mainTid = some tsf →
      msf.shared.groupExit = none →
      tsf.status = .Running →
      tsf.pc = retAddr →
      stop msf tr := by
  have hdq : ✓ (Iris.DFrac.discard • Iris.DFrac.discard) := by
    rw [Iris.DFrac.op_discard]; exact Iris.DFrac.valid_discard
  have hview0 : MtMachineViewRel 0 (DiscreteVal.mk (ExecMode.conc, false, ms0)) f0 :=
    ⟨hva0, hsig0, hrel0, (fun _ => ⟨hdisc0, hdit0, hmon0⟩), (fun ht => nomatch ht), hfpcr0, hmov0, hhw0⟩
  let x0 : ValidAt (IResUR (MtGF Extra)) 1 :=
    ⟨initMtResUDq ms0 f0 0 rem (Iris.DFrac.discard • Iris.DFrac.discard) none,
     initMtResUDq_validN hview0 hdq 1 (Nat.lt_of_lt_of_le (by decide : mainTid < 2) hwf0.1)⟩
  have hsi0 :
      iprop(ownMtStateAuth (Extra := Extra) ms0 ∗ ownSpawnAuth false ∗
            (ownTraceChanAuth [] rem ∗ ownExclMonAuth ms0)) ⊢
        MtStateInterpStop prog stop ms0 [] := by
    have hrun_proc : ms0.procStatus = .Running := (mtStateWfU_procStatus_running_iff hwf0).mpr hge0
    have hintro := mtStateInterpStop_intro (Extra := Extra) (prog := prog) (stop := stop)
      (tr := []) hwf0 (Or.inl hrun_proc)
    rw [hnotmulti0, hge0] at hintro
    simp only [Option.isNone_none, ↓reduceIte] at hintro
    refine Iris.BI.Entails.trans ?_ hintro
    refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_)
    refine (Iris.BI.sep_mono (Iris.BI.exists_intro rem) .rfl).trans ?_
    exact Iris.BI.sep_mono .rfl (Iris.BI.emp_sep.mpr.trans
      (Iris.BI.sep_mono (blockedRegsPoolU_single_awake hwf0 hnotmulti0 hts0 hfw0) .rfl))
  have hinit_ent :
      (UPred.ownM (M := IResUR (MtGF Extra)) (initMtResUDq ms0 f0 0 rem (Iris.DFrac.discard • Iris.DFrac.discard) none) :
        MtIPropFor Extra) ⊢
        iprop(wsat ∗ ownE ⊤ ∗ ownLcAuth 0 ∗
          (|={⊤,⊤}=> twpStop (Extra := Extra) prog stop mainTid ⊤ ts0.pc) ∗
          (MtStateInterpStop prog stop ms0 [] ∗ singleThread .discard)) := by
    refine (ownM_initMtResUDq_entails ms0 f0 0 rem (Iris.DFrac.discard • Iris.DFrac.discard)).trans ?_
    rw [singleThread_op .discard .discard]
    refine Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_))
    have htwp' :
        iprop(singleThread (Extra := Extra) .discard ∗ ownMtFrag f0 ∗
              (effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred rem) ∗ exclMonAt mainTid none) ⊢
          |={⊤,⊤}=> twpStop (Extra := Extra) prog stop mainTid ⊤ ts0.pc :=
      (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_left)).trans htwp
    exact (sep_re_init_single _ _ _ _ _ _).trans (Iris.BI.sep_mono htwp' (Iris.BI.sep_mono hsi0 .rfl))
  obtain ⟨x1, hx1⟩ := fupd_elim_holds (E1 := ⊤) (E2 := ⊤) (hinit_ent 1 x0 (ORA.ordN_refl _))
  have hfin :
      iprop(wsat (Extra := Extra) ∗ ownE ⊤ ∗ ownLcAuth 0 ∗
        twpStop prog stop mainTid ⊤ ts0.pc ∗
        (MtStateInterpStop prog stop ms0 [] ∗ singleThread .discard)) ⊢
        ◇ ⌜∀ msf tr tsf,
            MtStepsTrace prog ms0.ms msf tr →
            msf.threads mainTid = some tsf →
            msf.shared.groupExit = none →
            tsf.status = .Running →
            tsf.pc = retAddr →
            stop msf ([] ++ tr)⌝ := by
    have hcar : twpStop (Extra := Extra) prog stop mainTid ⊤ ts0.pc ⊢
        singleStepsCarrier prog stop retAddr .discard mainTid ⊤ ts0.pc :=
      twpStop_ind (singleStepsCarrier_step prog stop retAddr .discard hstop_ret) mainTid ⊤ ts0.pc
    have happ :
        singleStepsCarrier (Extra := Extra) prog stop retAddr .discard mainTid ⊤ ts0.pc ⊢
          iprop(wsat -∗ ownE ⊤ -∗ ownLcAuth 0 -∗
                MtStateInterpStop prog stop ms0 [] -∗ singleThread .discard -∗
                ◇ ⌜∀ msf tr tsf,
                    MtStepsTrace prog ms0.ms msf tr →
                    msf.threads mainTid = some tsf →
                    msf.shared.groupExit = none →
                    tsf.status = .Running →
                    tsf.pc = retAddr →
                    stop msf ([] ++ tr)⌝) := by
      unfold singleStepsCarrier
      refine ((Iris.BI.and_intro .rfl (Iris.BI.pure_intro ⟨rfl, rfl⟩)).trans (Iris.BI.imp_elim .rfl)).trans ?_
      refine ((Iris.BI.forall_elim ms0).trans (Iris.BI.forall_elim [])).trans ?_
      refine ((Iris.BI.and_intro .rfl (Iris.BI.pure_intro hge0)).trans (Iris.BI.imp_elim .rfl)).trans ?_
      refine ((Iris.BI.and_intro .rfl (Iris.BI.pure_intro ⟨ts0, hts0, hrun0, rfl, hfw0⟩)).trans
        (Iris.BI.imp_elim .rfl)).trans ?_
      exact (Iris.BI.and_intro .rfl (Iris.BI.pure_intro hunm)).trans (Iris.BI.imp_elim .rfl)
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr))).trans ?_
    refine (sep_re_r5_to_l6 _ _ _ _ _ _).trans ?_
    refine (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono
      (Iris.BI.sep_mono (hcar.trans happ) .rfl) .rfl) .rfl) .rfl) .rfl).trans ?_
    refine (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono
      (Iris.BI.wand_elim .rfl) .rfl) .rfl) .rfl) .rfl).trans ?_
    refine (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono
      (Iris.BI.wand_elim .rfl) .rfl) .rfl) .rfl).trans ?_
    refine (Iris.BI.sep_mono (Iris.BI.sep_mono
      (Iris.BI.wand_elim .rfl) .rfl) .rfl).trans ?_
    refine (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans ?_
    exact Iris.BI.wand_elim .rfl
  intro msf tr tsf hsteps htsf hgef hrunf hpcf
  simpa using except0_elim_holds (hfin 1 x1 hx1) msf tr tsf hsteps htsf hgef hrunf hpcf

/-- **Theorem 4.4 (Function-Level Constant-Time Adequacy, `entryCallCt_adequacy`)**:
    establishes both `EntryCallOk prog entry (initState p s) (fun ms0 msf _ => spec p s ms0 msf)`
    and constant-time trace equivalence (`ctTraceEquiv tr₁ tr₂`) across any two running return
    executions sharing public view `p` from a single CPS `twpStop` proof tracking `ctOfPub p`. -/
theorem entryCallCt_adequacy {Extra : Nat → Iris.GFunctor}
    {Pub Sec : Type} {prog : Arm64.Program} {entry : BitVec 64}
    {initState : Pub → Sec → MtState → Prop}
    {spec : Pub → Sec → MtState → MtState → Prop}
    (ctOfPub : Pub → List Arm64.Effect)
    (hwp : ∀ p s ms0 ts0,
      ms0.threads mainTid = some ts0 →
      ms0.shared.groupExit = none →
      ts0.status = .Running →
      ts0.pc = entry →
      prog.fetchMem ms0.shared.mem (ts0.regs.read 30#5) = none →
      initState p s ms0 →
      let g0 := GhostMtState.ofMain ms0 ts0
      MtStateWfU g0 ∧
      mtIsMultiThreaded g0 = false ∧
      ts0.futexWait = none ∧
      UserVaMapped ms0.shared.mem ∧
      MtSigStateInv g0 ∧
      MtFpcrInv g0 ∧
      MtMovprfxInv g0 ∧
      (∀ ms1 tr1, MtStepsTrace prog ms0 ms1 tr1 →
        prog.fetchMem ms1.shared.mem (ts0.regs.read 30#5) = none) ∧
      ∃ (f0 : MtMachineFrag) (rem : Nat),
        MtMachineRelProp g0 f0 ∧
        MtTpidrDiscardOnly f0 ∧
        MtDitRel g0 f0 ∧
        MtExclMonUnknownOnly f0 ∧
        MtHwMonRel .conc g0 f0 ∧
        (iprop(singleThread .discard ∗ ownMtFrag f0 ∗ effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred rem) ⊢
          |={⊤,⊤}=> twpStop (Extra := Extra) prog
            (entryCallStop ms0 ts0 (fun ms0 msf tr => spec p s ms0 msf ∧ Arm64.ctTrace? tr = some (ctOfPub p)))
            mainTid ⊤ entry)) :
    Arm64.Process.EntryCallCt prog entry initState spec := by
  constructor
  · intro p s
    refine entryCallOk_adequacy (Extra := Extra) fun ms0 ts0 hts0 hge0 hrun0 hpc0 hunm0 hinit => ?_
    obtain ⟨hwf0, hnotmulti0, hfw0, hva0, hsig0, hfpcr0, hmov0, _, f0, rem, hrel0, hdisc0, hdit0, hmon0, hhw0, htwp⟩ :=
      hwp p s ms0 ts0 hts0 hge0 hrun0 hpc0 hunm0 hinit
    refine ⟨hwf0, hnotmulti0, hfw0, hva0, hsig0, hfpcr0, hmov0, f0, rem, hrel0, hdisc0, hdit0, hmon0, hhw0,
      htwp.trans (fupd_mono (twpStop_mono ?_ mainTid ⊤ entry))⟩
    intro msf tr ⟨tsf, h1, h2, h3, h4, h5, h6, hspec, _⟩
    exact ⟨tsf, h1, h2, h3, h4, h5, h6, hspec⟩
  · intro p s₁ s₂ ms0₁ ms0₂ msf₁ msf₂ tr₁ tr₂ hinit₁ hinit₂ hstart₁ hstart₂ hsteps₁ hsteps₂ hret₁ hret₂
    rcases hstart₁ with ⟨ts0₁, hts0₁, hge0₁, hrun0₁, hpc0₁, hunm0₁⟩
    rcases hstart₂ with ⟨ts0₂, hts0₂, hge0₂, hrun0₂, hpc0₂, hunm0₂⟩
    rcases hret₁ with ⟨ts0₁', tsf₁, hts0₁', htsf₁, hgef₁, hrunf₁, hpcf₁⟩
    rcases hret₂ with ⟨ts0₂', tsf₂, hts0₂', htsf₂, hgef₂, hrunf₂, hpcf₂⟩
    rw [hts0₁] at hts0₁'; cases hts0₁'
    rw [hts0₂] at hts0₂'; cases hts0₂'
    obtain ⟨hwf1, hnm1, hfw1, hva1, hsig1, hfpcr1, hmov1, hunm1, f0₁, rem₁, hrel1, hdisc1, hdit1, hmon1, hhw1, htwp1⟩ :=
      hwp p s₁ ms0₁ ts0₁ hts0₁ hge0₁ hrun0₁ hpc0₁ hunm0₁ hinit₁
    obtain ⟨hwf2, hnm2, hfw2, hva2, hsig2, hfpcr2, hmov2, hunm2, f0₂, rem₂, hrel2, hdisc2, hdit2, hmon2, hhw2, htwp2⟩ :=
      hwp p s₂ ms0₂ ts0₂ hts0₂ hge0₂ hrun0₂ hpc0₂ hunm0₂ hinit₂
    have hstop1 := single_twpStop_stepsTrace_spec (ms0 := GhostMtState.ofMain ms0₁ ts0₁) (ts0 := ts0₁)
      (fun ms tr ⟨tsf, h1, h2, _, h4, _, _, _⟩ => ⟨tsf, h1, h2, h4⟩)
      hunm1 hwf1 hnm1 hge0₁ (by simp [GhostMtState.ofMain, GhostMtState.threads]) hrun0₁ hfw1
      hva1 hsig1 hrel1 hdisc1 hdit1 (hpc0₁ ▸ htwp1) hmon1 hfpcr1 hmov1 hhw1
      msf₁ tr₁ tsf₁ hsteps₁ htsf₁ hgef₁ hrunf₁ hpcf₁
    have hstop2 := single_twpStop_stepsTrace_spec (ms0 := GhostMtState.ofMain ms0₂ ts0₂) (ts0 := ts0₂)
      (fun ms tr ⟨tsf, h1, h2, _, h4, _, _, _⟩ => ⟨tsf, h1, h2, h4⟩)
      hunm2 hwf2 hnm2 hge0₂ (by simp [GhostMtState.ofMain, GhostMtState.threads]) hrun0₂ hfw2
      hva2 hsig2 hrel2 hdisc2 hdit2 (hpc0₂ ▸ htwp2) hmon2 hfpcr2 hmov2 hhw2
      msf₂ tr₂ tsf₂ hsteps₂ htsf₂ hgef₂ hrunf₂ hpcf₂
    obtain ⟨_, _, _, _, _, _, _, _, hct₁⟩ := hstop1
    obtain ⟨_, _, _, _, _, _, _, _, hct₂⟩ := hstop2
    exact ⟨ctOfPub p, hct₁, hct₂⟩

private theorem arm64_loadState_ok_iff_u (img : ElfImage) (inputs : ProcessInputs) (ms0 : MtState) :
    arm64Machine.loadState img inputs = .ok ms0 ↔
      ∃ s0, img.loadState inputs = .ok s0 ∧ ms0 = MtState.ofSingle s0 := by
  change (img.loadState inputs).map MtState.ofSingle = .ok ms0 ↔ _
  cases img.loadState inputs with
  | error e => simp [Except.map]
  | ok s0 => simp [Except.map, eq_comm]

/-! ## 6. Theorem 4.5a — Whole-ELF Observational Syscall-Trace Equivalence Adequacy (`ElfSyscallEquiv`) -/

/-- **Theorem 4.5a (Whole-ELF Observational Syscall-Trace Equivalence Adequacy,
    `syscallEquiv_adequacy`)**: proves `Arm64.Process.ElfSyscallEquiv elfA elfB pre prog` from two
    independent single-threaded `twp` proofs (potentially using distinct user camera bundles
    `ExtraA`, `ExtraB`) sharing `outPost` and `syscOf` via the `syscOwn` channel. -/
theorem syscallEquiv_adequacy {ExtraA ExtraB : Nat → Iris.GFunctor}
    {elfA elfB : List (BitVec 8)} {pre : ProcessInputs → Prop}
    {prog : Arm64.Program} {imgA imgB : ElfImage}
    {outPost : ProcessInputs → ProcessOutcome → Prop}
    {cpuPre : CpuProfile → Prop}
    (syscOf : ProcessInputs → List Arm64.SyscallEvent)
    (hparseA : ElfImage.parse elfA = .ok imgA)
    (hparseB : ElfImage.parse elfB = .ok imgB)
    (hloadA : ∀ cpu, cpuPre cpu → ∀ inputs, pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      ∃ s0, imgA.loadState inputs cpu = .ok s0)
    (hloadB : ∀ cpu, cpuPre cpu → ∀ inputs, pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      ∃ s0, imgB.loadState inputs cpu = .ok s0)
    (hwpA : ∀ cpu, cpuPre cpu → ∀ inputs s0, pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      imgA.loadState inputs cpu = .ok s0 →
      s0.status = .Running ∧
      UserVaMapped s0.mem ∧
      SigStateInvCore s0.os ∧
      ∃ (f0 : MtMachineFrag) (rem : Nat),
        MtMachineRelProp (GhostMtState.ofSingle s0) f0 ∧
        MtTpidrDiscardOnly f0 ∧
        MtDitRel (GhostMtState.ofSingle s0) f0 ∧
        MtExclMonUnknownOnly f0 ∧
        MtHwMonRel .conc (GhostMtState.ofSingle s0) f0 ∧
        (iprop(singleThread .discard ∗ ownMtFrag f0 ∗ effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred rem) ⊢
          |={⊤,⊤}=> twp (Extra := ExtraA) prog
            (fun term tr => match term with
              | .exited out => outPost inputs out ∧ Arm64.syscallTrace tr = syscOf inputs
              | .oom _ => False) mainTid ⊤ s0.pc))
    (hwpB : ∀ cpu, cpuPre cpu → ∀ inputs s0, pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      imgB.loadState inputs cpu = .ok s0 →
      s0.status = .Running ∧
      UserVaMapped s0.mem ∧
      SigStateInvCore s0.os ∧
      ∃ (f0 : MtMachineFrag) (rem : Nat),
        MtMachineRelProp (GhostMtState.ofSingle s0) f0 ∧
        MtTpidrDiscardOnly f0 ∧
        MtDitRel (GhostMtState.ofSingle s0) f0 ∧
        MtExclMonUnknownOnly f0 ∧
        MtHwMonRel .conc (GhostMtState.ofSingle s0) f0 ∧
        (iprop(singleThread .discard ∗ ownMtFrag f0 ∗ effOwn [] ∗ ctOwn [] ∗ syscOwn [] ∗ memCred rem) ⊢
          |={⊤,⊤}=> twp (Extra := ExtraB) prog
            (fun term tr => match term with
              | .exited out => outPost inputs out ∧ Arm64.syscallTrace tr = syscOf inputs
              | .oom _ => False) mainTid ⊤ s0.pc))
    (hobs_eq : ∀ inputs outA outB, pre inputs → outPost inputs outA → outPost inputs outB →
      outA.exitCode = outB.exitCode ∧
      outA.signal = outB.signal ∧
      outA.stdout = outB.stdout ∧
      outA.stderr = outB.stderr ∧
      outA.fs.entries = outB.fs.entries) :
    Arm64.Process.ElfSyscallEquiv elfA elfB pre prog cpuPre := by
  letI : AtomSep.Effects.MachineTraceLaws arm64Machine := Arm64.Process.instMachineTraceLawsArm64Mt
  refine ⟨imgA, imgB, hparseA, hparseB, fun cpu hcpu inputs hv hauxv => ?_⟩
  obtain ⟨s0A, hsA⟩ := hloadA cpu hcpu inputs hv hauxv
  obtain ⟨s0B, hsB⟩ := hloadB cpu hcpu inputs hv hauxv
  obtain ⟨hrunA, hvaA, hsigA, f0A, remA, hrelA, hdiscA, hditA, hmonA, hhwA, htwpA⟩ :=
    hwpA cpu hcpu inputs s0A hv hauxv hsA
  obtain ⟨hrunB, hvaB, hsigB, f0B, remB, hrelB, hdiscB, hditB, hmonB, hhwB, htwpB⟩ :=
    hwpB cpu hcpu inputs s0B hv hauxv hsB
  have hrA := single_twp_processRunsTo_noOom_adequacy hrunA hvaA hsigA hrelA hdiscA hditA htwpA hmonA
    (loadState_fpcr_u hsA) (loadState_pendingMovprfx_u hsA) hhwA
  have hrB := single_twp_processRunsTo_noOom_adequacy hrunB hvaB hsigB hrelB hdiscB hditB htwpB hmonB
    (loadState_fpcr_u hsB) (loadState_pendingMovprfx_u hsB) hhwB
  refine ⟨s0A, s0B, hsA, hsB,
    AtomSep.Effects.processRunsTo_mono_for hrA (fun _ _ => trivial) (fun _ h => h) (fun _ _ _ _ => trivial),
    AtomSep.Effects.processRunsTo_mono_for hrB (fun _ _ => trivial) (fun _ h => h) (fun _ _ _ _ => trivial),
    fun outA trA outB trB hexA hexB => ?_⟩
  obtain ⟨hoA, hsyscA⟩ := AtomSep.Effects.processRunsTo_exitsWithTrace_spec_for hrA hexA
  obtain ⟨hoB, hsyscB⟩ := AtomSep.Effects.processRunsTo_exitsWithTrace_spec_for hrB hexB
  obtain ⟨he, hsig, hout, herr, hfs⟩ := hobs_eq inputs outA outB hv hoA hoB
  exact ⟨hsyscA.trans hsyscB.symm, he, hsig, hout, herr, hfs⟩

/-! ## 8. Concurrent Initial State Fragment Helpers (`stateBaseFragAtConc`, `fullStateFragAtConc`) -/

/-- Concurrent initial state base fragment (identical to `stateBaseFragAt g s` except `tpidr`
    starts `.discard` rather than `.own 1`, satisfying `TpidrDiscardOnly`). -/
@[expose] noncomputable def stateBaseFragAtConc (g : VaGranularity) (s : State) : MachineFrag :=
  { stateBaseFragAtCore arm64LinuxCpuView g s with
      tpidr := some (.discard, Iris.toAgree (DiscreteVal.mk s.tpidrEl0)) }

noncomputable abbrev stateBaseFragConc (s : State) : MachineFrag :=
  stateBaseFragAtConc .gib64 s

/-- Concurrent initial full state fragment (identical to `fullStateFragAt g s` except `tpidr`
    starts `.discard` rather than `.own 1`, satisfying `TpidrDiscardOnly`). -/
@[expose] noncomputable def fullStateFragAtConc (g : VaGranularity) (s : State) : MachineFrag :=
  { fullStateFragAtCore arm64LinuxCpuView g s with
      tpidr := some (.discard, Iris.toAgree (DiscreteVal.mk s.tpidrEl0)) }

noncomputable abbrev fullStateFragConc (s : State) : MachineFrag :=
  fullStateFragAtConc .gib64 s

theorem machineRelProp_stateBaseFragAtConc (g : VaGranularity) (s : State)
    (hstd : s.fs.stdioClosed = 0#3 := by rfl)
    (hfd1 : ∃ d, s.fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩)
    (hfd2 : ∃ d, s.fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩)
    (hcwd : s.fs.cwd = rootInodeId := by rfl)
    (humask : s.fs.umask = 0o022#16 := by rfl)
    (hicache : ∀ a, s.mem.perm a = some Perm.rx → 5 ≤ (s.icache a).rank := by
      intro _ _; exact Nat.le_refl 5)
    (hofd : FsOfdInv s.fs := by first | exact fsOfdInv_initFsState _ | exact fsOfdInv_empty) :
    MachineRelProp s (stateBaseFragAtConc g s) := by
  rw [show MachineRelProp s (stateBaseFragAtConc g s) ↔
        MachineRelPropCore arm64LinuxCpuView s (stateBaseFragAtConc g s) from Iff.rfl,
      machineRelPropCore_iff_linux]
  have h := (machineRelPropCore_iff_linux (V := arm64LinuxCpuView) s (stateBaseFragAt g s)).mp
    (machineRelProp_stateBaseFragAt g s hstd hfd1 hfd2 hcwd humask hicache hofd)
  exact ⟨h.1, ⟨trivial, rfl⟩, h.2.2.1, h.2.2.2⟩

theorem machineRelProp_fullStateFragAtConc (g : VaGranularity) {s : State}
    (hfd0 : s.fs.fds 0#64 = some (stdioStdinFd 0))
    (hfd1 : s.fs.fds 1#64 = some stdioOutFd)
    (hfd2 : s.fs.fds 2#64 = some stdioOutFd)
    (hstd : s.fs.stdioClosed = 0#3 := by rfl)
    (hpos : s.fs.stdinPos = 0 := by rfl)
    (hq : s.fs.stdinQueue = [] := by rfl)
    (hcwd : s.fs.cwd = rootInodeId := by rfl)
    (humask : s.fs.umask = 0o022#16 := by rfl)
    (hicache : ∀ a, s.mem.perm a = some Perm.rx → 5 ≤ (s.icache a).rank := by
      intro _ _; exact Nat.le_refl 5)
    (hofd : FsOfdInv s.fs := by first | exact fsOfdInv_initFsState _ | exact fsOfdInv_empty) :
    MachineRelProp s (fullStateFragAtConc g s) := by
  rw [show MachineRelProp s (fullStateFragAtConc g s) ↔
        MachineRelPropCore arm64LinuxCpuView s (fullStateFragAtConc g s) from Iff.rfl,
      machineRelPropCore_iff_linux]
  have h := (machineRelPropCore_iff_linux (V := arm64LinuxCpuView) s (fullStateFragAt g s)).mp
    (machineRelProp_fullStateFragAt g hfd0 hfd1 hfd2 hstd hpos hq hcwd humask hicache hofd)
  exact ⟨h.1, ⟨trivial, rfl⟩, h.2.2.1, h.2.2.2⟩

end AtomSep.MtIris

end
