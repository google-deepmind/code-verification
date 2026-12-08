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
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalAlu
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscall
public import BugInjection.Proofs.Spec.CliExec.Reloc.ExecStep
public import BugInjection.Proofs.Spec.CliExec.Reloc.ExecCore
import BugInjection.Proofs.Spec.CliExec.Reloc.ExecEval
import BugInjection.Proofs.Spec.CliExec.Reloc.Invariants
import BugInjection.Proofs.Spec.CliExec.Reloc.ReadOnlyHeavy

/-!
# Signal-Tracking Abort-Tail Cached Steppers (`Reloc.AbortSigStep`)

Provides cached steppers on `RelocAbortSigState` (`relocStepCachedAbortSigNoFork`,
`tryJoinLoopAbortSig`, `relocStepCachedAbortSig`, `relocRunPow2CachedAbortSig`) with bounded `cbz`
reconvergence and generic demonic soundness `relocRunPow2CachedAbortSig_demonic`.
-/

namespace BugInjection.Proofs.Spec.CliExec.Reloc.AbortSigStep

public section

set_option autoImplicit false

open Arm64 (Instr Memory Program State Step execInstPure)
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux (
  BinTree btGet withForcedBinTree withForcedBinTree_eq
)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecCore (
  FastProgPlaced ICachePlacedSound StepEntryPlaced btSetStepPlaced lookupStepEntryPlaced
  progPlacedDepth progPlacedWordBound
)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSound (
  FastProgSoundPlaced keepsFrozen_trans
)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalAlu (relocForkCbz relocForkCbz_sound)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscall (
  CellsHavePerm RelocAbortSigState TagsBounded
)
open BugInjection.Proofs.Spec.CliExec.Reloc.ExecEval (step_pureMem_iff_pure)
open BugInjection.Proofs.Spec.CliExec.Reloc.Invariants (relocForkCbz_preserves_inv)
open BugInjection.Proofs.Spec.CliExec.Reloc.ReadOnlyHeavy (
  relocEvalInstAbortSig_readOnly_extHeavy relocForkCbz_extSameHeavy
)
open BugInjection.Proofs.Spec.CliExec.Reloc.ExecCore (
  DemonicClosed ExtSameHeavyState ICacheMono VisitedOk cellsHavePerm_of_extSameHeavy
  execInstPure_os_eq extSameHeavyState_symm extSameHeavyState_trans icacheMono_refl
  icacheMono_trans icache_step_insert isReadOnlyRelocInst relocAgrees_of_extSameHeavy_eqNoMem
  relocEvalInstAbortSig relocEvalInstAbortSig_sound relocStateEq relocStateEqNoMem relocStateEq_eq
  tagsBounded_of_extSameHeavy_eqNoMem
)

/-! ## Signal-Tracking Cached Steppers (Re-exported from `Reloc.ExecStep`) -/

open BugInjection.Proofs.Spec.CliExec.Reloc.ExecStep (
  relocAbortSigStateEq relocAbortSigStateEqNoMem relocAbortSigStateEq_eq
  relocRunPow2CachedAbortSig relocStepCachedAbortSig relocStepCachedAbortSigNoFork
  tryJoinLoopAbortSig
)

export BugInjection.Proofs.Spec.CliExec.Reloc.ExecStep (
  relocAbortSigStateEq relocAbortSigStateEqNoMem relocAbortSigStateEq_eq
  relocRunPow2CachedAbortSig relocStepCachedAbortSig relocStepCachedAbortSigNoFork
  tryJoinLoopAbortSig
)

/-! ## Generic Demonic Soundness -/

/-- Universal continuation obligation at a `RelocAbortSigState`. -/
abbrev AbortSigCont (m0 : Memory) (K : State → Prop) (ast : RelocAbortSigState) : Prop :=
  ∀ env s, ast.Agrees env s → CellsHavePerm ast.st.fs.mem → TagsBounded ast.st.rm →
    m0.KeepsFrozen s.mem → K s

private theorem abortSigCont_of_extSameHeavy_eqNoMem {m0 : Memory} {K : State → Prop}
    {a b : RelocAbortSigState} (hh : ExtSameHeavyState a.st b.st)
    (heq : relocAbortSigStateEqNoMem a b = true)
    (hKa : AbortSigCont m0 K a) : AbortSigCont m0 K b := by
  simp only [relocAbortSigStateEqNoMem, Bool.and_eq_true, beq_iff_eq] at heq
  rcases heq with ⟨⟨hmask, hpend⟩, hst⟩
  have hst' : relocStateEqNoMem b.st a.st = true := by
    simp only [relocStateEqNoMem, Bool.and_eq_true, decide_eq_true_eq] at hst ⊢
    rcases hst with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1.symm, h2.symm⟩, h3.symm⟩, h4.symm⟩, h5.symm⟩, h6.symm⟩, h7.symm⟩,
      h8.symm⟩, h9.symm⟩, h10.symm⟩, h11.symm⟩, h12.symm⟩
  have hh' := extSameHeavyState_symm hh
  intro env s hag hcl htb hkf
  exact hKa env s
    ⟨relocAgrees_of_extSameHeavy_eqNoMem hh' hst' hag.1,
     hmask.trans hag.2.1, hpend.trans hag.2.2.1, hag.2.2.2⟩
    (cellsHavePerm_of_extSameHeavy hh' hcl)
    (tagsBounded_of_extSameHeavy_eqNoMem hh' hst' htb)
    hkf

private theorem relocStepCachedAbortSigNoFork_demonic {fp : FastProgPlaced} {m0 : Memory}
    {StepOk K : State → Prop}
    {ic ic' : BinTree StepEntryPlaced} {ast ast' : RelocAbortSigState}
    (hfp : FastProgSoundPlaced fp m0) (hic : ICachePlacedSound fp ic)
    (hstep : relocStepCachedAbortSigNoFork fp ic ast = some (ic', ast')) :
    ICachePlacedSound fp ic' ∧ ICacheMono ic ic' ∧ ExtSameHeavyState ast'.st ast.st ∧
    (DemonicClosed StepOk K → VisitedOk ic' StepOk →
      AbortSigCont m0 K ast' → AbortSigCont m0 K ast) := by
  unfold relocStepCachedAbortSigNoFork at hstep
  revert hstep; cases hst : ast.st.fs.status <;> intro hstep
  · dsimp only at hstep; split at hstep
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      rcases hcond with ⟨hmod, hlt⟩
      cases hget : btGet progPlacedDepth ic (ast.st.fs.pc.toNat / 4) with
      | some e =>
        rw [hget] at hstep; have hlk := hic _ hlt e hget
        cases e with
        | unmapped => nomatch hstep
        | instr inst =>
          dsimp only at hstep
          cases hro : isReadOnlyRelocInst inst with
          | false => rw [hro] at hstep; simp at hstep
          | true =>
            rw [hro] at hstep; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
            cases hev : relocEvalInstAbortSig inst ast with
            | none => rw [hev] at hstep; nomatch hstep
            | some ast1 =>
              rw [hev] at hstep; injection hstep with hp; injection hp with h1 h2; subst h1 h2
              refine ⟨hic, icacheMono_refl ic, relocEvalInstAbortSig_readOnly_extHeavy hro hev,
                fun hK_step hOk hK' env s hag hcl htb hkf => ?_⟩
              have hrun : s.status = .Running := hag.1.status.symm.trans hst
              have hfetch : Program.pureMem.fetchMem s.mem s.pc = some inst := by
                have := hfp s.pc s.mem hkf (by rw [← hag.1.pc]; exact hmod)
                have hlk' : lookupStepEntryPlaced fp (s.pc.toNat / 4) = .instr inst := by rw [← hag.1.pc]; exact hlk
                rw [hlk'] at this; exact this
              obtain ⟨hex, hall⟩ := relocEvalInstAbortSig_sound hrun hfetch hag hcl htb hev
              refine hK_step s hrun
                (hOk s (by rw [← hag.1.pc]; exact hlt) (by rw [← hag.1.pc, hget]; nofun))
                hex fun s1 hs1 => ?_
              obtain ⟨env1, hag1, hcl1, htb1, hkf1⟩ := hall s1 hs1
              exact hK' env1 s1 hag1 hcl1 htb1 (keepsFrozen_trans hkf hkf1)
      | none =>
        rw [hget] at hstep; rw [withForcedBinTree_eq] at hstep
        obtain ⟨hic1, hmono1, hget1⟩ := icache_step_insert hic hlt
        cases he : lookupStepEntryPlaced fp (ast.st.fs.pc.toNat / 4) with
        | unmapped => rw [he] at hstep; nomatch hstep
        | instr inst =>
          rw [he] at hstep hic1 hmono1 hget1; dsimp only at hstep
          cases hro : isReadOnlyRelocInst inst with
          | false => rw [hro] at hstep; simp at hstep
          | true =>
            rw [hro] at hstep; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
            cases hev : relocEvalInstAbortSig inst ast with
            | none => rw [hev] at hstep; nomatch hstep
            | some ast1 =>
              rw [hev] at hstep; injection hstep with hp; injection hp with h1 h2; subst h1 h2
              refine ⟨hic1, hmono1, relocEvalInstAbortSig_readOnly_extHeavy hro hev,
                fun hK_step hOk hK' env s hag hcl htb hkf => ?_⟩
              have hrun : s.status = .Running := hag.1.status.symm.trans hst
              have hfetch : Program.pureMem.fetchMem s.mem s.pc = some inst := by
                have := hfp s.pc s.mem hkf (by rw [← hag.1.pc]; exact hmod)
                have he' : lookupStepEntryPlaced fp (s.pc.toNat / 4) = .instr inst := by rw [← hag.1.pc]; exact he
                rw [he'] at this; exact this
              obtain ⟨hex, hall⟩ := relocEvalInstAbortSig_sound hrun hfetch hag hcl htb hev
              refine hK_step s hrun
                (hOk s (by rw [← hag.1.pc]; exact hlt) (by rw [← hag.1.pc, hget1]; nofun))
                hex fun s1 hs1 => ?_
              obtain ⟨env1, hag1, hcl1, htb1, hkf1⟩ := hall s1 hs1
              exact hK' env1 s1 hag1 hcl1 htb1 (keepsFrozen_trans hkf hkf1)
    · nomatch hstep
  all_goals nomatch hstep

private theorem tryJoinLoopAbortSig_demonic {fp : FastProgPlaced} {m0 : Memory}
    {StepOk K : State → Prop} (hfp : FastProgSoundPlaced fp m0) :
    ∀ {fuel ic ic' ast0 ast1 astJ},
      ICachePlacedSound fp ic →
      ExtSameHeavyState ast0.st ast1.st →
      tryJoinLoopAbortSig fp fuel ic ast0 ast1 = some (ic', astJ) →
      ICachePlacedSound fp ic' ∧ ICacheMono ic ic' ∧
      (DemonicClosed StepOk K → VisitedOk ic' StepOk → AbortSigCont m0 K astJ →
        AbortSigCont m0 K ast0 ∧ AbortSigCont m0 K ast1)
  | fuel, ic, ic', ast0, ast1, astJ, hic, hheavy, hloop => by
    unfold tryJoinLoopAbortSig at hloop; split at hloop
    · rename_i heq_b
      injection hloop with hp; injection hp with h1 h2; subst h1 h2
      simp only [Bool.and_eq_true] at heq_b
      exact ⟨hic, icacheMono_refl ic, fun _ _ hK =>
        ⟨hK, abortSigCont_of_extSameHeavy_eqNoMem hheavy heq_b.2 hK⟩⟩
    · cases fuel with
      | zero => nomatch hloop
      | succ fuel' =>
        dsimp only at hloop; split at hloop
        · cases hs : relocStepCachedAbortSigNoFork fp ic ast0 with
          | none => rw [hs] at hloop; nomatch hloop
          | some p =>
            rcases p with ⟨ic1, ast0'⟩; rw [hs] at hloop
            obtain ⟨hic1, hmono1, hh0, hlift1⟩ := relocStepCachedAbortSigNoFork_demonic hfp hic hs
            obtain ⟨hic', hmono2, hih⟩ := tryJoinLoopAbortSig_demonic hfp hic1
              (extSameHeavyState_trans hh0 hheavy) hloop
            refine ⟨hic', icacheMono_trans hmono1 hmono2, fun hK_step hOk hKJ => ?_⟩
            have hOk1 : VisitedOk ic1 StepOk :=
              fun u hlt hne => hOk u hlt (fun hnone => hne (hmono2 _ hlt hnone))
            obtain ⟨hK0', hK1⟩ := hih hK_step hOk hKJ
            exact ⟨hlift1 hK_step hOk1 hK0', hK1⟩
        · cases hs : relocStepCachedAbortSigNoFork fp ic ast1 with
          | none => rw [hs] at hloop; nomatch hloop
          | some p =>
            rcases p with ⟨ic1, ast1'⟩; rw [hs] at hloop
            obtain ⟨hic1, hmono1, hh1, hlift1⟩ := relocStepCachedAbortSigNoFork_demonic hfp hic hs
            obtain ⟨hic', hmono2, hih⟩ := tryJoinLoopAbortSig_demonic hfp hic1
              (extSameHeavyState_trans hheavy (extSameHeavyState_symm hh1)) hloop
            refine ⟨hic', icacheMono_trans hmono1 hmono2, fun hK_step hOk hKJ => ?_⟩
            have hOk1 : VisitedOk ic1 StepOk :=
              fun u hlt hne => hOk u hlt (fun hnone => hne (hmono2 _ hlt hnone))
            obtain ⟨hK0, hK1'⟩ := hih hK_step hOk hKJ
            exact ⟨hK0, hlift1 hK_step hOk1 hK1'⟩

/-- Generic demonic soundness for `relocStepCachedAbortSig`. -/
theorem relocStepCachedAbortSig_demonic {fp : FastProgPlaced} {m0 : Memory}
    {StepOk K : State → Prop}
    {ic ic' : BinTree StepEntryPlaced} {ast ast' : RelocAbortSigState}
    (hfp : FastProgSoundPlaced fp m0) (hic : ICachePlacedSound fp ic)
    (hstep : relocStepCachedAbortSig fp ic ast = some (ic', ast')) :
    ICachePlacedSound fp ic' ∧ ICacheMono ic ic' ∧
    (DemonicClosed StepOk K → VisitedOk ic' StepOk →
      AbortSigCont m0 K ast' → AbortSigCont m0 K ast) := by
  have handle_instr : ∀ {ic1 : BinTree StepEntryPlaced} {inst : Instr},
      ICachePlacedSound fp ic1 → ICacheMono ic ic1 →
      ast.st.fs.status = .Running → ast.st.fs.pc.toNat % 4 = 0 →
      ast.st.fs.pc.toNat / 4 < progPlacedWordBound →
      lookupStepEntryPlaced fp (ast.st.fs.pc.toNat / 4) = .instr inst →
      btGet progPlacedDepth ic1 (ast.st.fs.pc.toNat / 4) ≠ none →
      (match relocEvalInstAbortSig inst ast with
       | some ast1 => some (ic1, ast1)
       | none => match relocForkCbz inst ast.st with
         | some (st0, st1) =>
           tryJoinLoopAbortSig fp 64 ic1 { ast with st := st0 } { ast with st := st1 }
         | none => none) = some (ic', ast') →
      ICachePlacedSound fp ic' ∧ ICacheMono ic ic' ∧
      (DemonicClosed StepOk K → VisitedOk ic' StepOk →
        AbortSigCont m0 K ast' → AbortSigCont m0 K ast) :=
    fun {ic1 inst} hic1 hmono1 hst hmod hlt hlk hget1 hbr => by
      cases hev : relocEvalInstAbortSig inst ast with
      | some ast1 =>
        rw [hev] at hbr; injection hbr with hp; injection hp with h1 h2; subst h1 h2
        refine ⟨hic1, hmono1, fun hK_step hOk hK' env s hag hcl htb hkf => ?_⟩
        have hrun : s.status = .Running := hag.1.status.symm.trans hst
        have hfetch : Program.pureMem.fetchMem s.mem s.pc = some inst := by
          have := hfp s.pc s.mem hkf (by rw [← hag.1.pc]; exact hmod)
          have hlk' : lookupStepEntryPlaced fp (s.pc.toNat / 4) = .instr inst := by rw [← hag.1.pc]; exact hlk
          rw [hlk'] at this; exact this
        obtain ⟨hex, hall⟩ := relocEvalInstAbortSig_sound hrun hfetch hag hcl htb hev
        refine hK_step s hrun
          (hOk s (by rw [← hag.1.pc]; exact hlt) (by rw [← hag.1.pc]; exact hget1))
          hex fun s1 hs1 => ?_
        obtain ⟨env1, hag1, hcl1, htb1, hkf1⟩ := hall s1 hs1
        exact hK' env1 s1 hag1 hcl1 htb1 (keepsFrozen_trans hkf hkf1)
      | none =>
        rw [hev] at hbr
        cases hfk : relocForkCbz inst ast.st with
        | none => rw [hfk] at hbr; nomatch hbr
        | some pair =>
          rcases pair with ⟨st0, st1⟩; rw [hfk] at hbr
          obtain ⟨hic', hmono2, hjoin⟩ := tryJoinLoopAbortSig_demonic hfp hic1
            (relocForkCbz_extSameHeavy hfk) hbr
          refine ⟨hic', icacheMono_trans hmono1 hmono2, fun hK_step hOk hK' env s hag hcl htb hkf => ?_⟩
          have hrun : s.status = .Running := hag.1.status.symm.trans hst
          have hfetch : Program.pureMem.fetchMem s.mem s.pc = some inst := by
            have := hfp s.pc s.mem hkf (by rw [← hag.1.pc]; exact hmod)
            have hlk' : lookupStepEntryPlaced fp (s.pc.toNat / 4) = .instr inst := by rw [← hag.1.pc]; exact hlk
            rw [hlk'] at this; exact this
          obtain ⟨hne, hor, hkf1⟩ := relocForkCbz_sound hag.1 hfk
          obtain ⟨hcl0, htb0, hcl1, htb1⟩ := relocForkCbz_preserves_inv hfk hcl htb
          obtain ⟨hK0, hK1⟩ := hjoin hK_step hOk hK'
          have hget' : btGet progPlacedDepth ic' (s.pc.toNat / 4) ≠ none := fun hnone =>
            hget1 (hmono2 _ hlt (by rw [hag.1.pc]; exact hnone))
          refine hK_step s hrun (hOk s (by rw [← hag.1.pc]; exact hlt) hget')
            ⟨execInstPure inst s, Step.exec hrun hfetch hne⟩ fun s' hs' => ?_
          rw [(step_pureMem_iff_pure hrun hfetch hne s').mp hs']
          have hos := execInstPure_os_eq inst s
          have hmask : ast.sigMask = (execInstPure inst s).sigMask := hag.2.1.trans (congrArg (·.sigMask) hos).symm
          have hpend : ast.sigPending = (execInstPure inst s).sigPending := hag.2.2.1.trans (congrArg (·.sigPending) hos).symm
          have hacts : (execInstPure inst s).sigActions = fun _ => {} := (congrArg (·.sigActions) hos).trans hag.2.2.2
          rcases hor with hag0 | hag1
          · exact hK0 env _ ⟨hag0, hmask, hpend, hacts⟩ hcl0 htb0 (keepsFrozen_trans hkf hkf1)
          · exact hK1 env _ ⟨hag1, hmask, hpend, hacts⟩ hcl1 htb1 (keepsFrozen_trans hkf hkf1)
  unfold relocStepCachedAbortSig at hstep
  revert hstep; cases hst : ast.st.fs.status <;> intro hstep
  · dsimp only at hstep; split at hstep
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      rcases hcond with ⟨hmod, hlt⟩
      cases hget : btGet progPlacedDepth ic (ast.st.fs.pc.toNat / 4) with
      | some e =>
        rw [hget] at hstep; have hlk := hic _ hlt e hget
        cases e with
        | unmapped => nomatch hstep
        | instr inst =>
          exact handle_instr hic (icacheMono_refl ic) hst hmod hlt hlk (by rw [hget]; nofun) hstep
      | none =>
        rw [hget] at hstep; rw [withForcedBinTree_eq] at hstep
        obtain ⟨hic1, hmono1, hget1⟩ := icache_step_insert hic hlt
        cases he : lookupStepEntryPlaced fp (ast.st.fs.pc.toNat / 4) with
        | unmapped => rw [he] at hstep; nomatch hstep
        | instr inst =>
          rw [he] at hstep hic1 hmono1 hget1; dsimp only at hstep
          exact handle_instr hic1 hmono1 hst hmod hlt he (by rw [hget1]; nofun) hstep
    · nomatch hstep
  all_goals nomatch hstep

/-- Generic demonic soundness for `relocRunPow2CachedAbortSig`. -/
theorem relocRunPow2CachedAbortSig_demonic {fp : FastProgPlaced} {m0 : Memory}
    {StepOk K : State → Prop} (hfp : FastProgSoundPlaced fp m0) :
    ∀ {k : Nat} {ic ic' : BinTree StepEntryPlaced} {ast ast' : RelocAbortSigState},
      ICachePlacedSound fp ic →
      relocRunPow2CachedAbortSig fp k ic ast = some (ic', ast') →
      ICachePlacedSound fp ic' ∧ ICacheMono ic ic' ∧
      (DemonicClosed StepOk K → VisitedOk ic' StepOk →
        AbortSigCont m0 K ast' → AbortSigCont m0 K ast)
  | 0, ic, ic', ast, ast', hic, hrun => by
    unfold relocRunPow2CachedAbortSig at hrun
    cases hst : ast.st.fs.status <;> rw [hst] at hrun
    · exact relocStepCachedAbortSig_demonic hfp hic hrun
    all_goals
      injection hrun with hp; injection hp with h1 h2; subst h1 h2
      exact ⟨hic, icacheMono_refl ic, fun _ _ hK => hK⟩
  | k + 1, ic, ic', ast, ast', hic, hrun => by
    unfold relocRunPow2CachedAbortSig at hrun
    cases hst : ast.st.fs.status <;> rw [hst] at hrun
    · cases h1 : relocRunPow2CachedAbortSig fp k ic ast with
      | none => rw [h1] at hrun; nomatch hrun
      | some p =>
        rcases p with ⟨ic1, ast1⟩; rw [h1] at hrun
        obtain ⟨hic1, hmono1, hlift1⟩ := relocRunPow2CachedAbortSig_demonic hfp hic h1
        obtain ⟨hic', hmono2, hlift2⟩ := relocRunPow2CachedAbortSig_demonic hfp hic1 hrun
        refine ⟨hic', icacheMono_trans hmono1 hmono2, fun hK_step hOk hK' => ?_⟩
        have hOk1 : VisitedOk ic1 StepOk :=
          fun u hlt hne => hOk u hlt (fun hnone => hne (hmono2 _ hlt hnone))
        exact hlift1 hK_step hOk1 (hlift2 hK_step hOk hK')
    all_goals
      injection hrun with hp; injection hp with h1 h2; subst h1 h2
      exact ⟨hic, icacheMono_refl ic, fun _ _ hK => hK⟩

end

end BugInjection.Proofs.Spec.CliExec.Reloc.AbortSigStep
