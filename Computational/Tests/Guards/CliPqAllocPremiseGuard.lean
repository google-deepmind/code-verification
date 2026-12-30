/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.LibsignalCli.StatementPqElf
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq

/-!
# CLI PQXDH `Program.pureMem` and Excused-Abort Premise Guards

**Checked by Lean.** Compile-time guard in `ComputationalTests` (`Computational/Tests.lean`, built
by default `lake build`) pinning:
* `Program.pureMem` configuration (`Program.pureMem = CpuProgram.mk Syscall.standard .multiThread`,
  pinning that `CpuProgram` carries only `svc` and `threading` with zero override/extern/stub/code
  hook fields, `Program.pureMem.svc = Syscall.standard`, `Program.pureMem = Program.linux`, and
  `Program.pureMem.fetchMem` decodes directly from executable memory).
* `outcomeOrExcusedAbort_ok_branch_nonvacuous_guard`,
  `outcomeOrExcusedAbort_exc_branch_nonvacuous_guard`,
  `outcomeOrExcusedAbort_stuck_disjunct_guard`, and
  `not_outcomeOrExcusedAbort_of_unexcused_none_guard`: both disjuncts of `OutcomeOrExcusedAbort`
  are non-vacuous, and an unexcused `none` (`¬ CliReachesSampleNttStuck elf i`) fails closed.
* `cliSpecPqxdhOrExcusedAbort_false_iff_guard` and
  `cliSpecPqxdhNoMatchOrExcusedAbort_false_iff_guard`: at `exc := fun _ => False`, the excused
  predicates recover total `CliSpecPqxdh` and `CliSpecPqxdhNoMatch`.
* `cliSpecPqxdh_and_noMatch_of_elfCorrect_and_noStuck_guard`: `CliPqxdhElfCorrect elf` combined
  with absence of `CliReachesSampleNttStuck elf` on `CliPqxdhInputs realPEParams` recovers total
  `CliSpecPqxdh (cliRun elf) X realPEParams` and `CliSpecPqxdhNoMatch (cliRun elf) X realPEParams`
  with no `.OutOfMemory` premise.
* `cliPqxdhBinaryCorrect_of_binaryCorrectAndSecure_guard`: `CliPqxdhBinaryCorrectAndSecure bytes`
  projects directly to `CliPqxdhBinaryCorrect bytes` (`libsignal_cli_pq_secure_elf_binary` →
  `libsignal_cli_pq_binary_correct`).
-/

@[expose] public section

set_option autoImplicit false

namespace Computational.Tests.Guards.CliPqAllocPremiseGuard

open Arm64 Arm64.Process
open CryptoVerification.E2E (PEParams UnreachedPqxdhPrimitives wirePrekey)
open CryptoVerification.LibsignalCli (CliPqxdhBinaryCorrectAndSecure)
open CryptoVerification.SignalSession

theorem pureMem_svc_eq_standard_guard :
    Program.pureMem.svc = Syscall.standard :=
  rfl

/-- Pins `Program.pureMem.svc = Syscall.standard`, `Program.pureMem.threading = .multiThread`, and
    that `CpuProgram` has only those two fields (no `overrides`, `externs`, `stubs`, or synthetic
    `code` hook fields). -/
theorem pureMem_mk_singleton_guard :
    Program.pureMem = CpuProgram.mk Syscall.standard .multiThread :=
  rfl

theorem pureMem_eq_linux_guard :
    Program.pureMem = Program.linux :=
  rfl

theorem pureMem_fetchMem_eq_decode_guard (m : Memory) (pc : BitVec 64) :
    Program.pureMem.fetchMem m pc =
      if pc.toNat % 4 ≠ 0 then none
      else if !m.canExec pc 4 then none
      else decode (m.read32 pc) :=
  rfl

theorem outcomeOrExcusedAbort_ok_branch_nonvacuous_guard (i : Inputs) (o : Outcome) :
    let exc : Inputs → Prop := fun _ => False
    let run : CliRun := fun _ => some o
    OutcomeOrExcusedAbort exc run i (· = o) ∧ ¬ exc i :=
  ⟨.inl ⟨o, rfl, rfl⟩, not_false⟩

theorem outcomeOrExcusedAbort_exc_branch_nonvacuous_guard (i : Inputs) :
    let exc : Inputs → Prop := fun j => j = i
    let run : CliRun := fun _ => none
    OutcomeOrExcusedAbort exc run i (fun _ => False) ∧ exc i ∧ (∀ o, run i ≠ some o) :=
  ⟨.inr ⟨rfl, rfl⟩, rfl, fun _ h => nomatch h⟩

theorem outcomeOrExcusedAbort_stuck_disjunct_guard
    {elf : ElfImage} {i : Inputs} {P : Outcome → Prop}
    (hNone : cliRun elf i = none)
    (hStuck : CliReachesSampleNttStuck elf i) :
    OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i P :=
  .inr ⟨hNone, hStuck⟩

/-- An unexcused `none` result (`¬ CliReachesSampleNttStuck elf i`) refutes `OutcomeOrExcusedAbort`. -/
theorem not_outcomeOrExcusedAbort_of_unexcused_none_guard
    {elf : ElfImage} {i : Inputs} {P : Outcome → Prop}
    (hNone : cliRun elf i = none)
    (hNoStuck : ¬ CliReachesSampleNttStuck elf i) :
    ¬ OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i P := by
  rintro (⟨_, hr, _⟩ | ⟨_, hStuck⟩)
  · cases hNone.symm.trans hr
  · exact hNoStuck hStuck

private theorem outcomeOrExcusedAbort_eq_iff_of_not_exc
    {exc : Inputs → Prop} {run : CliRun} {i : Inputs} {e : Outcome}
    (hNoExc : ¬ exc i) :
    OutcomeOrExcusedAbort exc run i (· = e) ↔ run i = some e := by
  constructor
  · rintro (⟨o, hr, rfl⟩ | ⟨_, hexc⟩)
    · exact hr
    · exact False.elim (hNoExc hexc)
  · intro hr
    exact .inl ⟨e, hr, rfl⟩

private theorem some_ite_eq {c : Prop} [Decidable c] (a b : Outcome) :
    (if c then some a else some b) = some (if c then a else b) := by
  split_ifs <;> rfl

theorem cliSpecPqxdhOrExcusedAbort_false_iff_guard
    (run : CliRun) (X : UnreachedPqxdhPrimitives) (W : PEParams) :
    CliSpecPqxdhOrExcusedAbort (fun _ => False) run X W ↔ CliSpecPqxdh run X W := by
  unfold CliSpecPqxdhOrExcusedAbort CliSpecPqxdh
  refine forall_congr' fun st => imp_congr_right fun _ => ?_
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))))
  · refine forall_congr' fun b => forall_congr' fun t => imp_congr_right fun _ => ?_
    exact outcomeOrExcusedAbort_eq_iff_of_not_exc not_false
  · refine forall_congr' fun m => forall_congr' fun r => imp_congr_right fun _ => ?_
    rw [outcomeOrExcusedAbort_eq_iff_of_not_exc not_false]
    split_ifs <;> rfl
  · refine forall_congr' fun c => forall_congr' fun rc => imp_congr_right fun _ => ?_
    rw [outcomeOrExcusedAbort_eq_iff_of_not_exc not_false, some_ite_eq]
  · refine forall_congr' fun m => forall_congr' fun rc =>
      imp_congr_right fun _ => imp_congr_right fun _ => ?_
    rw [outcomeOrExcusedAbort_eq_iff_of_not_exc not_false, some_ite_eq]
  · refine forall_congr' fun c => forall_congr' fun rc =>
      imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ => ?_
    rw [outcomeOrExcusedAbort_eq_iff_of_not_exc not_false, some_ite_eq]
  · refine forall_congr' fun body => forall_congr' fun rc =>
      imp_congr_right fun _ => imp_congr_right fun _ => ?_
    rw [outcomeOrExcusedAbort_eq_iff_of_not_exc not_false, some_ite_eq]

theorem cliSpecPqxdhNoMatchOrExcusedAbort_false_iff_guard
    (run : CliRun) (X : UnreachedPqxdhPrimitives) (W : PEParams) :
    CliSpecPqxdhNoMatchOrExcusedAbort (fun _ => False) run X W ↔ CliSpecPqxdhNoMatch run X W := by
  unfold CliSpecPqxdhNoMatchOrExcusedAbort CliSpecPqxdhNoMatch
  refine forall_congr' fun st => imp_congr_right fun _ =>
    forall_congr' fun x => forall_congr' fun g => imp_congr_right fun _ =>
    forall_congr' fun m => forall_congr' fun rc =>
    imp_congr_right fun _ => imp_congr_right fun _ => ?_
  by_cases hcap : (wirePrekey :: m.bytes).length > stdinCapBytes
  · simp only [hcap, ↓reduceIte]
    exact outcomeOrExcusedAbort_eq_iff_of_not_exc not_false
  · simp only [hcap, ↓reduceIte]
    exact ⟨fun | .inl h => h | .inr ⟨_, h⟩ => False.elim h, .inl⟩

theorem cliSpecPqxdh_and_noMatch_of_elfCorrect_and_noStuck_guard
    {elf : ElfImage} {X : UnreachedPqxdhPrimitives}
    (hL4 : CliPqxdhElfCorrect elf)
    (hNoStuck : ∀ i : Inputs, CliPqxdhInputs realPEParams i →
      ¬ CliReachesSampleNttStuck elf i) :
    CliSpecPqxdh (cliRun elf) X realPEParams ∧
      CliSpecPqxdhNoMatch (cliRun elf) X realPEParams := by
  obtain ⟨hPq, hNm, _, _⟩ := hL4 X
  constructor
  · intro st hwf
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hPq st hwf
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro b t hs
      exact (outcomeOrExcusedAbort_eq_iff_of_not_exc
        (hNoStuck _ ⟨st, hwf, .inl ⟨hs, b, t, rfl⟩⟩)).mp (h1 b t hs)
    · intro m r hlen
      have hr := (outcomeOrExcusedAbort_eq_iff_of_not_exc
        (hNoStuck _ ⟨st, hwf, .inr (.inl ⟨m, r, hlen, rfl⟩)⟩)).mp (h2 m r hlen)
      rw [hr]
      split_ifs <;> rfl
    · intro c rc hlen
      have hr := (outcomeOrExcusedAbort_eq_iff_of_not_exc
        (hNoStuck _ ⟨st, hwf, .inr (.inr (.inl ⟨c, rc, hlen, rfl⟩))⟩)).mp (h3 c rc hlen)
      rw [hr, some_ite_eq]
    · intro m rc hlen hmatch
      have hr := (outcomeOrExcusedAbort_eq_iff_of_not_exc
        (hNoStuck _ ⟨st, hwf, .inr (.inr (.inr (.inl ⟨m, rc, hlen, rfl⟩)))⟩)).mp
        (h4 m rc hlen hmatch)
      rw [hr, some_ite_eq]
    · intro c rc hlen hw hp
      have hr := (outcomeOrExcusedAbort_eq_iff_of_not_exc
        (hNoStuck _ ⟨st, hwf, .inr (.inr (.inr (.inr (.inl ⟨c, rc, hlen, hw, hp, rfl⟩))))⟩)).mp
        (h5 c rc hlen hw hp)
      rw [hr, some_ite_eq]
    · intro body rc hlen hrej
      have hr := (outcomeOrExcusedAbort_eq_iff_of_not_exc
        (hNoStuck _ ⟨st, hwf, .inr (.inr (.inr (.inr (.inr ⟨body, rc, hlen, hrej, rfl⟩))))⟩)).mp
        (h6 body rc hlen hrej)
      rw [hr, some_ite_eq]
  · intro st hwf x g hs m rc hlen hnm
    have hns := hNoStuck _ ⟨st, hwf, .inr (.inr (.inr (.inl ⟨m, rc, hlen, rfl⟩)))⟩
    have hup := hNm st hwf x g hs m rc hlen hnm
    by_cases hcap : (wirePrekey :: m.bytes).length > stdinCapBytes
    · simp only [hcap, ↓reduceIte] at hup ⊢
      exact (outcomeOrExcusedAbort_eq_iff_of_not_exc hns).mp hup
    · simp only [hcap, ↓reduceIte] at hup ⊢
      rcases hup with h | ⟨_, hs'⟩
      · exact h
      · exact False.elim (hns hs')

theorem cliPqxdhBinaryCorrect_of_binaryCorrectAndSecure_guard
    {bytes : List (BitVec 8)}
    (h : CliPqxdhBinaryCorrectAndSecure bytes) :
    CliPqxdhBinaryCorrect bytes :=
  let ⟨elf, hp, hc, _⟩ := h
  ⟨elf, hp, hc⟩

end Computational.Tests.Guards.CliPqAllocPremiseGuard
