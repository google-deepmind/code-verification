/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import BugInjection.Proofs.Spec.CliExec.RadixMemAux
public import BugInjection.Proofs.Spec.CliExec.PlacedExecCore
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSound
public import BugInjection.Proofs.Spec.CliExec.Reloc.Types
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalAlu
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscall
public import BugInjection.Proofs.Spec.CliExec.Reloc.StateEq
public import BugInjection.Proofs.Spec.CliExec.Reloc.ExecEval
public import BugInjection.Proofs.Spec.CliExec.Reloc.ExecStep
import BugInjection.Proofs.Spec.CliExec.Reloc.Invariants
import BugInjection.Proofs.Spec.CliExec.Reloc.ReadOnlyHeavy

/-!
# Relocatable Core Executor & Demonic Soundness (`Reloc.ExecCore`)

Provides cached relocatable stepping (`relocStepCachedNoFork`, `relocStepCached`), bounded
`cbz`-diamond reconvergence (`tryJoinLoop`, `relocTryJoinCbzBy`, `relocTryJoinCbz`), recursive
doubling (`relocRunPow2Cached`, `relocRunChunkCached`), explicit `cbz` branch forking
(`relocForkStep`), the inductive demonic termination tree (`RelocEndsWith`), and the master
demonic soundness theorem (`relocEndsWith_sound`) against `ProcessRunsTo Program.pureMem`.
-/

namespace BugInjection.Proofs.Spec.CliExec.Reloc.ExecCore

public section

set_option autoImplicit false

open Arm64 (Effect Instr Memory Program State Step StepReachesTrace execInstPure)
open Arm64.Process (ProcessOutcome ProcessRunsTo ProcessTerminatedOutcome)
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux (
  BinTree btGet withForcedBinTree withForcedBinTree_eq
)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecCore (
  FastProgPlaced ICachePlacedSound StepEntryPlaced btSetStepPlaced icachePlacedSound_empty
  lookupStepEntryPlaced progPlacedDepth progPlacedWordBound
)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSound (
  FastProgSoundPlaced keepsFrozen_trans
)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types (RelocAgrees RelocState)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalAlu (relocForkCbz relocForkCbz_sound)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscall (CellsHavePerm TagsBounded)
open BugInjection.Proofs.Spec.CliExec.Reloc.StateEq (
  ExtSameHeavyState execInstPure_os_eq extSameHeavyState_symm extSameHeavyState_trans
  isReadOnlyRelocInst relocAgrees_of_extSameHeavy_eqNoMem relocStateEq relocStateEqNoMem
  relocStateEq_eq
)
open BugInjection.Proofs.Spec.CliExec.Reloc.ExecEval (
  ICacheMono SigPreserved icacheMono_refl icacheMono_trans icache_step_insert relocEvalInst
  relocEvalInstAbortSig relocEvalInstAbortSig_sound relocEvalInst_sound_sig sigPreserved_trans
  step_pureMem_iff_pure
)
open BugInjection.Proofs.Spec.CliExec.Reloc.Invariants (relocForkCbz_preserves_inv)
open BugInjection.Proofs.Spec.CliExec.Reloc.ReadOnlyHeavy (
  relocEvalInst_readOnly_extHeavy relocForkCbz_extSameHeavy
)

export BugInjection.Proofs.Spec.CliExec.Reloc.StateEq (
  ExtSameHeavyState extSameHeavyState_symm extSameHeavyState_trans isReadOnlyRelocInst
  relocAgrees_of_extSameHeavy_eqNoMem relocStateEq relocStateEqNoMem relocStateEq_eq
  execInstPure_os_eq
)
export BugInjection.Proofs.Spec.CliExec.Reloc.ExecEval (
  ICacheMono SigPreserved icacheMono_refl icacheMono_trans icache_step_insert relocEvalInst
  relocEvalInstAbortSig relocEvalInstAbortSig_sound relocEvalInst_sound_sig sigPreserved_trans
)
open BugInjection.Proofs.Spec.CliExec.Reloc.ExecStep (
  relocForkStep relocRunChunkCached relocRunPow2Cached relocStepCached relocStepCachedNoFork
  relocStepCachedNoForkReadOnly relocTryJoinCbz relocTryJoinCbzBy tryJoinLoop
  withForcedRelocState withForcedRelocState_eq
)
export BugInjection.Proofs.Spec.CliExec.Reloc.ExecStep (
  relocForkStep relocRunChunkCached relocRunPow2Cached relocStepCached relocStepCachedNoFork
  relocStepCachedNoForkReadOnly relocTryJoinCbz relocTryJoinCbzBy tryJoinLoop
  withForcedRelocState withForcedRelocState_eq
)

/-! ## Inductive Demonic Termination Tree -/

/-- Inductive demonic termination tree on `RelocState` built from terminal checks, `2 ^ k`-step
chunks, and explicit `cbz` forks. -/
inductive RelocEndsWith (fp : FastProgPlaced) (P : RelocState → Prop) : RelocState → Prop where
  | done {st : RelocState} (hP : P st) : RelocEndsWith fp P st
  | pow2 {st1 st2 : RelocState} (k : Nat)
      (h : relocRunChunkCached fp k st1 = some st2)
      (hrest : RelocEndsWith fp P st2) :
      RelocEndsWith fp P st1
  | fork {st st0 st1 : RelocState}
      (h : relocForkStep fp st = some (st0, st1))
      (h0 : RelocEndsWith fp P st0)
      (h1 : RelocEndsWith fp P st1) :
      RelocEndsWith fp P st

/-! ## Generic Demonic Soundness for Cached Stepping & Reconvergence -/

/-- Backward demonic closure of continuation `K` under `Step Program.pureMem` with per-step
predicate `StepOk`. -/
abbrev DemonicClosed (StepOk K : State → Prop) : Prop :=
  ∀ s, s.status = .Running → StepOk s →
    (∃ s', Step Program.pureMem s s') → (∀ s', Step Program.pureMem s s' → K s') → K s

/-- Universal continuation obligation at a `RelocState` carrying `CellsHavePerm`, `TagsBounded`,
`KeepsFrozen`, and `SigPreserved`. -/
abbrev RelocCont (m0 : Memory) (sSig : State) (K : State → Prop) (st : RelocState) : Prop :=
  ∀ env s, RelocAgrees st env s → CellsHavePerm st.fs.mem → TagsBounded st.rm →
    m0.KeepsFrozen s.mem → SigPreserved sSig s → K s

/-- Cache-guided step safety hypothesis: every state whose PC word was populated in `ic` satisfies
`StepOk`. -/
abbrev VisitedOk (ic : BinTree StepEntryPlaced) (StepOk : State → Prop) : Prop :=
  ∀ u : State, u.pc.toNat / 4 < progPlacedWordBound →
    btGet progPlacedDepth ic (u.pc.toNat / 4) ≠ none → StepOk u

/-- Generic demonic soundness for `relocStepCachedNoFork`. -/
theorem relocStepCachedNoFork_demonic {fp : FastProgPlaced} {m0 : Memory}
    {StepOk K : State → Prop} {sSig : State}
    {ic ic' : BinTree StepEntryPlaced} {st st' : RelocState}
    (hfp : FastProgSoundPlaced fp m0) (hic : ICachePlacedSound fp ic)
    (hstep : relocStepCachedNoFork fp ic st = some (ic', st')) :
    ICachePlacedSound fp ic' ∧ ICacheMono ic ic' ∧
    (DemonicClosed StepOk K → VisitedOk ic' StepOk →
      RelocCont m0 sSig K st' → RelocCont m0 sSig K st) := by
  unfold relocStepCachedNoFork at hstep
  revert hstep; cases hst : st.fs.status <;> intro hstep
  · dsimp only at hstep
    split at hstep
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      rcases hcond with ⟨hmod, hlt⟩
      cases hget : btGet progPlacedDepth ic (st.fs.pc.toNat / 4) with
      | some e =>
        rw [hget] at hstep
        have hlk := hic _ hlt e hget
        cases e with
        | unmapped => nomatch hstep
        | instr inst =>
          dsimp only at hstep
          cases hev : relocEvalInst inst st with
          | none => rw [hev] at hstep; nomatch hstep
          | some st1 =>
            rw [hev] at hstep; simp only [withForcedRelocState_eq] at hstep
            injection hstep with hp; injection hp with h1 h2; subst h1 h2
            refine ⟨hic, icacheMono_refl ic, fun hK_step hOk hK' env s hag hcl htb hkf hsig => ?_⟩
            have hrun : s.status = .Running := hag.status.symm.trans hst
            have hfetch : Program.pureMem.fetchMem s.mem s.pc = some inst := by
              have := hfp s.pc s.mem hkf (by rw [← hag.pc]; exact hmod)
              have hlk' : lookupStepEntryPlaced fp (s.pc.toNat / 4) = .instr inst := by rw [← hag.pc]; exact hlk
              rw [hlk'] at this; exact this
            obtain ⟨hex, hall⟩ := relocEvalInst_sound_sig hrun hfetch hag hcl htb hev
            refine hK_step s hrun
              (hOk s (by rw [← hag.pc]; exact hlt) (by rw [← hag.pc, hget]; nofun))
              hex fun s1 hs1 => ?_
            obtain ⟨env1, hag1, hcl1, htb1, hkf1, hm1, hp1, ha1⟩ := hall s1 hs1
            exact hK' env1 s1 hag1 hcl1 htb1 (keepsFrozen_trans hkf hkf1)
              (sigPreserved_trans hsig ⟨hm1, hp1, ha1⟩)
      | none =>
        rw [hget] at hstep; rw [withForcedBinTree_eq] at hstep
        obtain ⟨hic1, hmono1, hget1⟩ := icache_step_insert hic hlt
        cases he : lookupStepEntryPlaced fp (st.fs.pc.toNat / 4) with
        | unmapped => rw [he] at hstep; nomatch hstep
        | instr inst =>
          rw [he] at hstep hic1 hmono1 hget1; dsimp only at hstep
          cases hev : relocEvalInst inst st with
          | none => rw [hev] at hstep; nomatch hstep
          | some st1 =>
            rw [hev] at hstep; simp only [withForcedRelocState_eq] at hstep
            injection hstep with hp; injection hp with h1 h2; subst h1 h2
            refine ⟨hic1, hmono1, fun hK_step hOk hK' env s hag hcl htb hkf hsig => ?_⟩
            have hrun : s.status = .Running := hag.status.symm.trans hst
            have hfetch : Program.pureMem.fetchMem s.mem s.pc = some inst := by
              have := hfp s.pc s.mem hkf (by rw [← hag.pc]; exact hmod)
              have he' : lookupStepEntryPlaced fp (s.pc.toNat / 4) = .instr inst := by rw [← hag.pc]; exact he
              rw [he'] at this; exact this
            obtain ⟨hex, hall⟩ := relocEvalInst_sound_sig hrun hfetch hag hcl htb hev
            refine hK_step s hrun
              (hOk s (by rw [← hag.pc]; exact hlt) (by rw [← hag.pc, hget1]; nofun))
              hex fun s1 hs1 => ?_
            obtain ⟨env1, hag1, hcl1, htb1, hkf1, hm1, hp1, ha1⟩ := hall s1 hs1
            exact hK' env1 s1 hag1 hcl1 htb1 (keepsFrozen_trans hkf hkf1)
              (sigPreserved_trans hsig ⟨hm1, hp1, ha1⟩)
    · nomatch hstep
  all_goals nomatch hstep

/-- Transfer `CellsHavePerm` across `ExtSameHeavyState`. -/
theorem cellsHavePerm_of_extSameHeavy {a b : RelocState} (hh : ExtSameHeavyState a b)
    (hcl : CellsHavePerm a.fs.mem) : CellsHavePerm b.fs.mem := by
  intro addr bval h
  rw [← hh.1 addr] at h
  exact hcl addr bval h

/-- Transfer `TagsBounded` across `ExtSameHeavyState` and `relocStateEqNoMem`. -/
theorem tagsBounded_of_extSameHeavy_eqNoMem {a b : RelocState}
    (hh : ExtSameHeavyState a b) (heq : relocStateEqNoMem a b = true)
    (htb : TagsBounded a.rm) : TagsBounded b.rm := by
  simp only [relocStateEqNoMem, Bool.and_eq_true, decide_eq_true_eq] at heq
  rcases heq with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hgt⟩, hvt⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  refine ⟨fun idx => ?_, fun idx => ?_, fun addr => ?_⟩
  · have h := htb.gpr idx
    simpa [BugInjection.Proofs.Spec.CliExec.Reloc.Types.getGprTag, hgt, hh.2.2.1] using h
  · have h := htb.vreg idx
    simpa [BugInjection.Proofs.Spec.CliExec.Reloc.Types.getVRegTag, hvt, hh.2.2.1] using h
  · have h := htb.mem addr
    rw [← hh.2.1 addr, ← hh.2.2.1]; exact h

/-- Transfer `RelocCont` from `a` to `b` when `ExtSameHeavyState b a` and
`relocStateEqNoMem a b = true`. -/
theorem relocCont_of_extSameHeavy_eqNoMem {m0 : Memory} {sSig : State} {K : State → Prop}
    {a b : RelocState} (hh : ExtSameHeavyState a b) (heq : relocStateEqNoMem a b = true)
    (hKa : RelocCont m0 sSig K a) : RelocCont m0 sSig K b := by
  have heq' : relocStateEqNoMem b a = true := by
    simp only [relocStateEqNoMem, Bool.and_eq_true, decide_eq_true_eq] at heq ⊢
    rcases heq with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1.symm, h2.symm⟩, h3.symm⟩, h4.symm⟩, h5.symm⟩, h6.symm⟩, h7.symm⟩,
      h8.symm⟩, h9.symm⟩, h10.symm⟩, h11.symm⟩, h12.symm⟩
  have hh' := extSameHeavyState_symm hh
  intro env s hag hcl htb hkf hsig
  exact hKa env s
    (relocAgrees_of_extSameHeavy_eqNoMem hh' heq' hag)
    (cellsHavePerm_of_extSameHeavy hh' hcl)
    (tagsBounded_of_extSameHeavy_eqNoMem hh' heq' htb)
    hkf hsig

/-- Generic demonic soundness for `relocStepCachedNoForkReadOnly`, also returning
`ExtSameHeavyState st' st`. -/
theorem relocStepCachedNoForkReadOnly_demonic {fp : FastProgPlaced} {m0 : Memory}
    {StepOk K : State → Prop} {sSig : State}
    {ic ic' : BinTree StepEntryPlaced} {st st' : RelocState}
    (hfp : FastProgSoundPlaced fp m0) (hic : ICachePlacedSound fp ic)
    (hstep : relocStepCachedNoForkReadOnly fp ic st = some (ic', st')) :
    ICachePlacedSound fp ic' ∧ ICacheMono ic ic' ∧ ExtSameHeavyState st' st ∧
    (DemonicClosed StepOk K → VisitedOk ic' StepOk →
      RelocCont m0 sSig K st' → RelocCont m0 sSig K st) := by
  unfold relocStepCachedNoForkReadOnly at hstep
  revert hstep; cases hst : st.fs.status <;> intro hstep
  · dsimp only at hstep
    split at hstep
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      rcases hcond with ⟨hmod, hlt⟩
      cases hget : btGet progPlacedDepth ic (st.fs.pc.toNat / 4) with
      | some e =>
        rw [hget] at hstep
        have hlk := hic _ hlt e hget
        cases e with
        | unmapped => nomatch hstep
        | instr inst =>
          dsimp only at hstep
          cases hro : isReadOnlyRelocInst inst with
          | false => rw [hro] at hstep; simp at hstep
          | true =>
            rw [hro] at hstep; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
            cases hev : relocEvalInst inst st with
            | none => rw [hev] at hstep; nomatch hstep
            | some st1 =>
              rw [hev] at hstep; simp only [withForcedRelocState_eq] at hstep
              injection hstep with hp; injection hp with h1 h2; subst h1 h2
              refine ⟨hic, icacheMono_refl ic, relocEvalInst_readOnly_extHeavy hro hev,
                fun hK_step hOk hK' env s hag hcl htb hkf hsig => ?_⟩
              have hrun : s.status = .Running := hag.status.symm.trans hst
              have hfetch : Program.pureMem.fetchMem s.mem s.pc = some inst := by
                have := hfp s.pc s.mem hkf (by rw [← hag.pc]; exact hmod)
                have hlk' : lookupStepEntryPlaced fp (s.pc.toNat / 4) = .instr inst := by rw [← hag.pc]; exact hlk
                rw [hlk'] at this; exact this
              obtain ⟨hex, hall⟩ := relocEvalInst_sound_sig hrun hfetch hag hcl htb hev
              refine hK_step s hrun
                (hOk s (by rw [← hag.pc]; exact hlt) (by rw [← hag.pc, hget]; nofun))
                hex fun s1 hs1 => ?_
              obtain ⟨env1, hag1, hcl1, htb1, hkf1, hm1, hp1, ha1⟩ := hall s1 hs1
              exact hK' env1 s1 hag1 hcl1 htb1 (keepsFrozen_trans hkf hkf1)
                (sigPreserved_trans hsig ⟨hm1, hp1, ha1⟩)
      | none =>
        rw [hget] at hstep; rw [withForcedBinTree_eq] at hstep
        obtain ⟨hic1, hmono1, hget1⟩ := icache_step_insert hic hlt
        cases he : lookupStepEntryPlaced fp (st.fs.pc.toNat / 4) with
        | unmapped => rw [he] at hstep; nomatch hstep
        | instr inst =>
          rw [he] at hstep hic1 hmono1 hget1; dsimp only at hstep
          cases hro : isReadOnlyRelocInst inst with
          | false => rw [hro] at hstep; simp at hstep
          | true =>
            rw [hro] at hstep; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
            cases hev : relocEvalInst inst st with
            | none => rw [hev] at hstep; nomatch hstep
            | some st1 =>
              rw [hev] at hstep; simp only [withForcedRelocState_eq] at hstep
              injection hstep with hp; injection hp with h1 h2; subst h1 h2
              refine ⟨hic1, hmono1, relocEvalInst_readOnly_extHeavy hro hev,
                fun hK_step hOk hK' env s hag hcl htb hkf hsig => ?_⟩
              have hrun : s.status = .Running := hag.status.symm.trans hst
              have hfetch : Program.pureMem.fetchMem s.mem s.pc = some inst := by
                have := hfp s.pc s.mem hkf (by rw [← hag.pc]; exact hmod)
                have he' : lookupStepEntryPlaced fp (s.pc.toNat / 4) = .instr inst := by rw [← hag.pc]; exact he
                rw [he'] at this; exact this
              obtain ⟨hex, hall⟩ := relocEvalInst_sound_sig hrun hfetch hag hcl htb hev
              refine hK_step s hrun
                (hOk s (by rw [← hag.pc]; exact hlt) (by rw [← hag.pc, hget1]; nofun))
                hex fun s1 hs1 => ?_
              obtain ⟨env1, hag1, hcl1, htb1, hkf1, hm1, hp1, ha1⟩ := hall s1 hs1
              exact hK' env1 s1 hag1 hcl1 htb1 (keepsFrozen_trans hkf hkf1)
                (sigPreserved_trans hsig ⟨hm1, hp1, ha1⟩)
    · nomatch hstep
  all_goals nomatch hstep

/-- Generic demonic soundness for `tryJoinLoop`: lifts a continuation `K` from the joined state `stJ`
back to BOTH input branches `st0` and `st1`, while preserving `ICachePlacedSound` and `ICacheMono`. -/
theorem tryJoinLoop_demonic
    {stepNoFork : FastProgPlaced → BinTree StepEntryPlaced → RelocState →
      Option (BinTree StepEntryPlaced × RelocState)}
    {fp : FastProgPlaced} {m0 : Memory} {StepOk K : State → Prop} {sSig : State}
    (hstep_sound : ∀ {ic ic1 st st1}, ICachePlacedSound fp ic →
      stepNoFork fp ic st = some (ic1, st1) →
      ICachePlacedSound fp ic1 ∧ ICacheMono ic ic1 ∧ ExtSameHeavyState st1 st ∧
      (DemonicClosed StepOk K → VisitedOk ic1 StepOk →
        RelocCont m0 sSig K st1 → RelocCont m0 sSig K st)) :
    ∀ {fuel ic ic' st0 st1 stJ},
      ICachePlacedSound fp ic →
      ExtSameHeavyState st0 st1 →
      tryJoinLoop stepNoFork fp fuel ic st0 st1 = some (ic', stJ) →
      ICachePlacedSound fp ic' ∧ ICacheMono ic ic' ∧
      (DemonicClosed StepOk K → VisitedOk ic' StepOk → RelocCont m0 sSig K stJ →
        RelocCont m0 sSig K st0 ∧ RelocCont m0 sSig K st1)
  | fuel, ic, ic', st0, st1, stJ, hic, hheavy, hloop => by
    unfold tryJoinLoop at hloop
    split at hloop
    · rename_i heq_b
      injection hloop with hp; injection hp with h1 h2; subst h1 h2
      simp only [Bool.and_eq_true] at heq_b
      exact ⟨hic, icacheMono_refl ic, fun _ _ hK =>
        ⟨hK, relocCont_of_extSameHeavy_eqNoMem hheavy heq_b.2 hK⟩⟩
    · cases fuel with
      | zero => nomatch hloop
      | succ fuel' =>
        dsimp only at hloop
        split at hloop
        · cases hs : stepNoFork fp ic st0 with
          | none => rw [hs] at hloop; nomatch hloop
          | some p =>
            rcases p with ⟨ic1, st0'⟩; rw [hs] at hloop
            obtain ⟨hic1, hmono1, hh0, hlift1⟩ := hstep_sound hic hs
            obtain ⟨hic', hmono2, hih⟩ := tryJoinLoop_demonic hstep_sound hic1
              (extSameHeavyState_trans hh0 hheavy) hloop
            refine ⟨hic', icacheMono_trans hmono1 hmono2, fun hK_step hOk hKJ => ?_⟩
            have hOk1 : VisitedOk ic1 StepOk :=
              fun u hlt hne => hOk u hlt (fun hnone => hne (hmono2 _ hlt hnone))
            obtain ⟨hK0', hK1⟩ := hih hK_step hOk hKJ
            exact ⟨hlift1 hK_step hOk1 hK0', hK1⟩
        · cases hs : stepNoFork fp ic st1 with
          | none => rw [hs] at hloop; nomatch hloop
          | some p =>
            rcases p with ⟨ic1, st1'⟩; rw [hs] at hloop
            obtain ⟨hic1, hmono1, hh1, hlift1⟩ := hstep_sound hic hs
            obtain ⟨hic', hmono2, hih⟩ := tryJoinLoop_demonic hstep_sound hic1
              (extSameHeavyState_trans hheavy (extSameHeavyState_symm hh1)) hloop
            refine ⟨hic', icacheMono_trans hmono1 hmono2, fun hK_step hOk hKJ => ?_⟩
            have hOk1 : VisitedOk ic1 StepOk :=
              fun u hlt hne => hOk u hlt (fun hnone => hne (hmono2 _ hlt hnone))
            obtain ⟨hK0, hK1'⟩ := hih hK_step hOk hKJ
            exact ⟨hK0, hlift1 hK_step hOk1 hK1'⟩

/-- Generic demonic soundness for `relocStepCached` (including bounded `cbz` reconvergence). -/
theorem relocStepCached_demonic {fp : FastProgPlaced} {m0 : Memory}
    {StepOk K : State → Prop} {sSig : State}
    {ic ic' : BinTree StepEntryPlaced} {st st' : RelocState}
    (hfp : FastProgSoundPlaced fp m0) (hic : ICachePlacedSound fp ic)
    (hstep : relocStepCached fp ic st = some (ic', st')) :
    ICachePlacedSound fp ic' ∧ ICacheMono ic ic' ∧
    (DemonicClosed StepOk K → VisitedOk ic' StepOk →
      RelocCont m0 sSig K st' → RelocCont m0 sSig K st) := by
  have handle_instr : ∀ {ic1 : BinTree StepEntryPlaced} {inst : Instr},
      ICachePlacedSound fp ic1 → ICacheMono ic ic1 →
      st.fs.status = .Running → st.fs.pc.toNat % 4 = 0 →
      st.fs.pc.toNat / 4 < progPlacedWordBound →
      lookupStepEntryPlaced fp (st.fs.pc.toNat / 4) = .instr inst →
      btGet progPlacedDepth ic1 (st.fs.pc.toNat / 4) ≠ none →
      (match relocEvalInst inst st with
       | some st1 => withForcedRelocState st1 fun st2 => some (ic1, st2)
       | none => match relocForkCbz inst st with
         | some (st0, st1) => relocTryJoinCbz fp ic1 st0 st1
         | none => none) = some (ic', st') →
      ICachePlacedSound fp ic' ∧ ICacheMono ic ic' ∧
      (DemonicClosed StepOk K → VisitedOk ic' StepOk →
        RelocCont m0 sSig K st' → RelocCont m0 sSig K st) :=
    fun {ic1 inst} hic1 hmono1 hst hmod hlt hlk hget1 hbr => by
      cases hev : relocEvalInst inst st with
      | some st1 =>
        rw [hev] at hbr; simp only [withForcedRelocState_eq] at hbr
        injection hbr with hp; injection hp with h1 h2; subst h1 h2
        refine ⟨hic1, hmono1, fun hK_step hOk hK' env s hag hcl htb hkf hsig => ?_⟩
        have hrun : s.status = .Running := hag.status.symm.trans hst
        have hfetch : Program.pureMem.fetchMem s.mem s.pc = some inst := by
          have := hfp s.pc s.mem hkf (by rw [← hag.pc]; exact hmod)
          have hlk' : lookupStepEntryPlaced fp (s.pc.toNat / 4) = .instr inst := by rw [← hag.pc]; exact hlk
          rw [hlk'] at this; exact this
        obtain ⟨hex, hall⟩ := relocEvalInst_sound_sig hrun hfetch hag hcl htb hev
        refine hK_step s hrun (hOk s (by rw [← hag.pc]; exact hlt) (by rw [← hag.pc]; exact hget1))
          hex fun s1 hs1 => ?_
        obtain ⟨env1, hag1, hcl1, htb1, hkf1, hm1, hp1, ha1⟩ := hall s1 hs1
        exact hK' env1 s1 hag1 hcl1 htb1 (keepsFrozen_trans hkf hkf1)
          (sigPreserved_trans hsig ⟨hm1, hp1, ha1⟩)
      | none =>
        rw [hev] at hbr
        cases hfk : relocForkCbz inst st with
        | none => rw [hfk] at hbr; nomatch hbr
        | some pair =>
          rcases pair with ⟨st0, st1⟩; rw [hfk] at hbr
          obtain ⟨hic', hmono2, hjoin⟩ := tryJoinLoop_demonic
            (fun hic0 h0 => relocStepCachedNoForkReadOnly_demonic hfp hic0 h0)
            hic1 (relocForkCbz_extSameHeavy hfk) hbr
          refine ⟨hic', icacheMono_trans hmono1 hmono2, fun hK_step hOk hK' env s hag hcl htb hkf hsig => ?_⟩
          have hrun : s.status = .Running := hag.status.symm.trans hst
          have hfetch : Program.pureMem.fetchMem s.mem s.pc = some inst := by
            have := hfp s.pc s.mem hkf (by rw [← hag.pc]; exact hmod)
            have hlk' : lookupStepEntryPlaced fp (s.pc.toNat / 4) = .instr inst := by rw [← hag.pc]; exact hlk
            rw [hlk'] at this; exact this
          obtain ⟨hne, hor, hkf1⟩ := relocForkCbz_sound hag hfk
          obtain ⟨hcl0, htb0, hcl1, htb1⟩ := relocForkCbz_preserves_inv hfk hcl htb
          obtain ⟨hK0, hK1⟩ := hjoin hK_step hOk hK'
          have hget' : btGet progPlacedDepth ic' (s.pc.toNat / 4) ≠ none := fun hnone =>
            hget1 (hmono2 _ hlt (by rw [hag.pc]; exact hnone))
          refine hK_step s hrun (hOk s (by rw [← hag.pc]; exact hlt) hget')
            ⟨execInstPure inst s, Step.exec hrun hfetch hne⟩ fun s' hs' => ?_
          rw [(step_pureMem_iff_pure hrun hfetch hne s').mp hs']
          have hos := execInstPure_os_eq inst s
          have hsig' : SigPreserved sSig (execInstPure inst s) :=
            sigPreserved_trans hsig ⟨congrArg (·.sigMask) hos, congrArg (·.sigPending) hos,
              congrArg (·.sigActions) hos⟩
          rcases hor with hag0 | hag1
          · exact hK0 env _ hag0 hcl0 htb0 (keepsFrozen_trans hkf hkf1) hsig'
          · exact hK1 env _ hag1 hcl1 htb1 (keepsFrozen_trans hkf hkf1) hsig'
  unfold relocStepCached at hstep
  revert hstep; cases hst : st.fs.status <;> intro hstep
  · dsimp only at hstep
    split at hstep
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      rcases hcond with ⟨hmod, hlt⟩
      cases hget : btGet progPlacedDepth ic (st.fs.pc.toNat / 4) with
      | some e =>
        rw [hget] at hstep
        have hlk := hic _ hlt e hget
        cases e with
        | unmapped => nomatch hstep
        | instr inst =>
          exact handle_instr hic (icacheMono_refl ic) hst hmod hlt hlk (by rw [hget]; nofun) hstep
      | none =>
        rw [hget] at hstep; rw [withForcedBinTree_eq] at hstep
        obtain ⟨hic1, hmono1, hget1⟩ := icache_step_insert hic hlt
        cases he : lookupStepEntryPlaced fp (st.fs.pc.toNat / 4) with
        | unmapped => rw [he] at hstep; nomatch hstep
        | instr inst =>
          rw [he] at hstep hic1 hmono1 hget1; dsimp only at hstep
          exact handle_instr hic1 hmono1 hst hmod hlt he (by rw [hget1]; nofun) hstep
    · nomatch hstep
  all_goals nomatch hstep

/-- Generic demonic soundness for `relocRunPow2Cached`. -/
theorem relocRunPow2Cached_demonic {fp : FastProgPlaced} {m0 : Memory}
    {StepOk K : State → Prop} {sSig : State}
    (hfp : FastProgSoundPlaced fp m0) :
    ∀ {k : Nat} {ic ic' : BinTree StepEntryPlaced} {st st' : RelocState},
      ICachePlacedSound fp ic →
      relocRunPow2Cached fp k ic st = some (ic', st') →
      ICachePlacedSound fp ic' ∧ ICacheMono ic ic' ∧
      (DemonicClosed StepOk K → VisitedOk ic' StepOk →
        RelocCont m0 sSig K st' → RelocCont m0 sSig K st)
  | 0, ic, ic', st, st', hic, hrun => by
    unfold relocRunPow2Cached at hrun
    cases hst : st.fs.status <;> rw [hst] at hrun
    · exact relocStepCached_demonic hfp hic hrun
    all_goals
      injection hrun with hp; injection hp with h1 h2; subst h1 h2
      exact ⟨hic, icacheMono_refl ic, fun _ _ hK => hK⟩
  | k + 1, ic, ic', st, st', hic, hrun => by
    unfold relocRunPow2Cached at hrun
    cases hst : st.fs.status <;> rw [hst] at hrun
    · cases h1 : relocRunPow2Cached fp k ic st with
      | none => rw [h1] at hrun; nomatch hrun
      | some p =>
        rcases p with ⟨ic1, st1⟩; rw [h1] at hrun
        obtain ⟨hic1, hmono1, hlift1⟩ := relocRunPow2Cached_demonic hfp hic h1
        obtain ⟨hic', hmono2, hlift2⟩ := relocRunPow2Cached_demonic hfp hic1 hrun
        refine ⟨hic', icacheMono_trans hmono1 hmono2, fun hK_step hOk hK' => ?_⟩
        have hOk1 : VisitedOk ic1 StepOk :=
          fun u hlt hne => hOk u hlt (fun hnone => hne (hmono2 _ hlt hnone))
        exact hlift1 hK_step hOk1 (hlift2 hK_step hOk hK')
    all_goals
      injection hrun with hp; injection hp with h1 h2; subst h1 h2
      exact ⟨hic, icacheMono_refl ic, fun _ _ hK => hK⟩

/-- Demonic soundness of explicit `relocForkStep` against `Step Program.pureMem`, preserving signals. -/
theorem relocForkStep_sound_sig {fp : FastProgPlaced} {m0 : Memory}
    {st st0 st1 : RelocState} {env : Nat → BitVec 64} {s : State}
    (hfp : FastProgSoundPlaced fp m0) (hag : RelocAgrees st env s)
    (hclean : CellsHavePerm st.fs.mem) (htb : TagsBounded st.rm) (hkf : m0.KeepsFrozen s.mem)
    (hfork : relocForkStep fp st = some (st0, st1)) :
    s.status = .Running ∧
    (∃ s', Step Program.pureMem s s') ∧
    ∀ s', Step Program.pureMem s s' →
      (RelocAgrees st0 env s' ∨ RelocAgrees st1 env s') ∧
      CellsHavePerm st0.fs.mem ∧ TagsBounded st0.rm ∧
      CellsHavePerm st1.fs.mem ∧ TagsBounded st1.rm ∧
      m0.KeepsFrozen s'.mem ∧ SigPreserved s s' := by
  unfold relocForkStep at hfork
  revert hfork; cases hst : st.fs.status <;> intro hfork
  · dsimp only at hfork
    split at hfork
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      rcases hcond with ⟨hmod, _⟩
      cases he : lookupStepEntryPlaced fp (st.fs.pc.toNat / 4) with
      | unmapped => rw [he] at hfork; nomatch hfork
      | instr inst =>
        rw [he] at hfork
        have hrun : s.status = .Running := hag.status.symm.trans hst
        have hfetch : Program.pureMem.fetchMem s.mem s.pc = some inst := by
          have := hfp s.pc s.mem hkf (by rw [← hag.pc]; exact hmod)
          have he' : lookupStepEntryPlaced fp (s.pc.toNat / 4) = .instr inst := by rw [← hag.pc]; exact he
          rw [he'] at this; exact this
        obtain ⟨hne, hor, hkf1⟩ := relocForkCbz_sound hag hfork
        obtain ⟨hcl0, htb0, hcl1, htb1⟩ := relocForkCbz_preserves_inv hfork hclean htb
        refine ⟨hrun, ⟨execInstPure inst s, Step.exec hrun hfetch hne⟩, fun s' hs' => ?_⟩
        rw [(step_pureMem_iff_pure hrun hfetch hne s').mp hs']
        have hos := execInstPure_os_eq inst s
        exact ⟨hor, hcl0, htb0, hcl1, htb1, keepsFrozen_trans hkf hkf1,
          congrArg (·.sigMask) hos, congrArg (·.sigPending) hos, congrArg (·.sigActions) hos⟩
    · nomatch hfork
  all_goals nomatch hfork

/-! ## Master Demonic Soundness (`relocEndsWith_sound`) -/

private theorem relocEndsWith_sound_tr {fp : FastProgPlaced} {m0 : Memory}
    {onExit : ProcessOutcome → Prop} {P : RelocState → Prop} {st0 : RelocState}
    (hfp : FastProgSoundPlaced fp m0)
    (hP : ∀ st env s, RelocAgrees st env s → P st →
      ∃ out, ProcessTerminatedOutcome s out ∧ onExit out)
    (hends : RelocEndsWith fp P st0) :
    ∀ env s, RelocAgrees st0 env s → CellsHavePerm st0.fs.mem → TagsBounded st0.rm →
      m0.KeepsFrozen s.mem →
      ∀ tr : List Effect, StepReachesTrace Program.pureMem
        (fun sf _ => (∃ out, ProcessTerminatedOutcome sf out ∧ onExit out ∧ True) ∨
          (sf.status = .OutOfMemory ∧ False)) s tr := by
  induction hends with
  | done hPs =>
    intro env s hag _ _ _ tr
    obtain ⟨out, hterm, hexit⟩ := hP _ env s hag hPs
    exact StepReachesTrace.here (Or.inl ⟨out, hterm, hexit, trivial⟩)
  | pow2 k hchunk _ ih =>
    intro env s hag hcl htb hkf
    unfold relocRunChunkCached at hchunk
    cases hrun : relocRunPow2Cached fp k .empty _ with
    | none => rw [hrun] at hchunk; nomatch hchunk
    | some p =>
      rcases p with ⟨ic', st2⟩; rw [hrun] at hchunk; injection hchunk with h2; subst h2
      obtain ⟨_, _, hlift⟩ := relocRunPow2Cached_demonic (StepOk := fun _ => True)
        (K := fun u => ∀ tr : List Effect, StepReachesTrace Program.pureMem
          (fun sf _ => (∃ out, ProcessTerminatedOutcome sf out ∧ onExit out ∧ True) ∨
            (sf.status = .OutOfMemory ∧ False)) u tr)
        (sSig := s) hfp (icachePlacedSound_empty fp) hrun
      exact hlift
        (fun _ hrun _ hprog hall tr => StepReachesTrace.step hrun hprog (fun s' hs' => hall s' hs' _))
        (fun _ _ _ => trivial)
        (fun env' s' hag' hcl' htb' hkf' _ => ih env' s' hag' hcl' htb' hkf')
        env s hag hcl htb hkf ⟨rfl, rfl, rfl⟩
  | fork hfork _ _ ih0 ih1 =>
    intro env s hag hcl htb hkf tr
    obtain ⟨hrun, hprog, hall⟩ := relocForkStep_sound_sig hfp hag hcl htb hkf hfork
    refine StepReachesTrace.step hrun hprog fun s' hs' => ?_
    obtain ⟨hor, hcl0, htb0, hcl1, htb1, hkf', _⟩ := hall s' hs'
    rcases hor with hag0 | hag1
    · exact ih0 env s' hag0 hcl0 htb0 hkf' _
    · exact ih1 env s' hag1 hcl1 htb1 hkf' _

/-- Master demonic soundness theorem for `RelocEndsWith` against `ProcessRunsTo Program.pureMem`. -/
theorem relocEndsWith_sound {fp : FastProgPlaced} {m0 : Memory}
    {onExit : ProcessOutcome → Prop} {P : RelocState → Prop} {st0 : RelocState}
    (hfp : FastProgSoundPlaced fp m0)
    (hP : ∀ st env s, RelocAgrees st env s → P st →
      ∃ out, ProcessTerminatedOutcome s out ∧ onExit out)
    (hends : RelocEndsWith fp P st0) :
    ∀ env s, RelocAgrees st0 env s → CellsHavePerm st0.fs.mem → TagsBounded st0.rm →
      m0.KeepsFrozen s.mem →
      ProcessRunsTo Program.pureMem s onExit (fun _ => False) :=
  fun env s hag hcl htb hkf => relocEndsWith_sound_tr hfp hP hends env s hag hcl htb hkf []

end

end BugInjection.Proofs.Spec.CliExec.Reloc.ExecCore
