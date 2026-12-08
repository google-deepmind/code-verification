/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import Arm64.Trusted.Process.Semantics
public import BugInjection.Proofs.Spec.CliExec.RadixMemAux
public import BugInjection.Proofs.Spec.CliExec.PlacedExecCore
public import BugInjection.Proofs.Spec.CliExec.Reloc.Types
public import BugInjection.Proofs.Spec.CliExec.Reloc.FastToState
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalMem
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalAlu
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscall
public import BugInjection.Proofs.Spec.CliExec.Reloc.StateEq
import BugInjection.Proofs.Spec.CliExec.Reloc.Invariants

/-!
# Relocatable Instruction Evaluators & Cache Helpers (`Reloc.ExecEval`)

Defines `relocEvalInst` and `relocEvalInstAbortSig`, proves their demonic relational soundness
against `Step Program.pureMem` (including `wrapSvcState` transparency), and provides instruction
cache monotonicity (`ICacheMono`, `icache_step_insert`) and signal preservation (`SigPreserved`).
-/

namespace BugInjection.Proofs.Spec.CliExec.Reloc.ExecEval

public section

set_option autoImplicit false

open Arm64 (
  Instr Mem Memory Perm Program State Step evalSvcRel execInstPure wrapSvcState
)
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux (
  BinTree btGet btGet_btSet_ne btGet_btSet_same btSet
)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecCore (
  FastProgPlaced ICachePlacedSound StepEntryPlaced btSetStepPlaced fastEvalInstPlaced
  lookupStepEntryPlaced progPlacedDepth progPlacedWordBound
)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types (RelocAgrees RelocState)
open BugInjection.Proofs.Spec.CliExec.Reloc.FastToState (
  clearInstDestTags instInputsConcrete relocEvalPureConcrete_sound
)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalMem (relocEvalMem relocEvalMem_sound)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalAlu (
  relocEvalTaggedAlu relocEvalTaggedAlu_sound
)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscall (
  CellsHavePerm RelocAbortSigState TagsBounded relocExecSyscall relocExecSyscallAbortSig
  relocExecSyscallAbortSig_sound relocExecSyscall_sound_sig
)
open BugInjection.Proofs.Spec.CliExec.Reloc.StateEq (execInstPure_os_eq)
open BugInjection.Proofs.Spec.CliExec.Reloc.Invariants (
  fastEvalPureConcrete_preserves_inv relocEvalMem_preserves_inv relocEvalTaggedAlu_preserves_inv
)

/-! ## Instruction Evaluators -/

/-- Relocatable single-instruction evaluator on `RelocState`. -/
@[expose] def relocEvalInst (inst : Arm64.Instr) (st : RelocState) : Option RelocState :=
  match inst with
  | .system false 0#16 =>
    match relocExecSyscall st with
    | some st' => if st'.fs.tpidrEl0 == st.fs.tpidrEl0 then some st' else none
    | none => none
  | _ =>
    if instInputsConcrete inst st.rm then
      match fastEvalInstPlaced inst st.fs with
      | some fs' => some { fs := fs', rm := clearInstDestTags inst st.rm }
      | none => none
    else
      match relocEvalMem inst st with
      | some st' => some st'
      | none => relocEvalTaggedAlu inst st

/-- Signal-tracking single-instruction evaluator on `RelocAbortSigState`. -/
@[expose] def relocEvalInstAbortSig (inst : Arm64.Instr) (ast : RelocAbortSigState) :
    Option RelocAbortSigState :=
  match inst with
  | .system false 0#16 =>
    match relocExecSyscallAbortSig ast with
    | some ast' => if ast'.st.fs.tpidrEl0 == ast.st.fs.tpidrEl0 then some ast' else none
    | none => none
  | _ =>
    match relocEvalInst inst ast.st with
    | some st' => some { ast with st := st' }
    | none => none

/-! ## `wrapSvcState` & Small-Step Characterization -/

theorem wrapSvcState_eq_of_keepsFrozen {s sRaw : State}
    (hkf : s.mem.KeepsFrozen sRaw.mem) (htpidr : sRaw.tpidrEl0 = s.tpidrEl0) :
    wrapSvcState s sRaw = sRaw := by
  have hm : (⟨fun a => if (s.mem.perm a).frozen then s.mem.cells a else sRaw.mem.cells a⟩ : Memory) =
      sRaw.mem := by
    apply Mem.ext; funext a
    by_cases hf : (s.mem.perm a).frozen = true
    · simp only [hf, ↓reduceIte]
      have hfrz : s.mem.Frozen a := hf
      obtain ⟨hr, hp, hv⟩ := hkf a hfrz
      cases hc : s.mem.cells a with
      | none => simp [Mem.perm, hc] at hf
      | some c =>
        rcases c with ⟨op, b⟩
        cases op with
        | none => simp [Mem.perm, hc] at hf
        | some pv =>
          rcases pv with ⟨p, v⟩
          have hp0 : sRaw.mem.perm a = some p := by rw [hp]; simp [Mem.perm, hc]
          have hr0 : sRaw.mem.read8 a = b := by rw [hr]; simp [Mem.read8, hc]
          have hv0 : sRaw.mem.vmMeta a = v := by rw [hv]; simp [Mem.vmMeta, hc]
          cases hc2 : sRaw.mem.cells a with
          | none => simp [Mem.perm, hc2] at hp0
          | some c2 =>
            rcases c2 with ⟨op2, b2⟩
            cases op2 with
            | none => simp [Mem.perm, hc2] at hp0
            | some pv2 =>
              rcases pv2 with ⟨p2, v2⟩
              simp [Mem.perm, hc2] at hp0
              simp [Mem.read8, hc2] at hr0
              simp [Mem.vmMeta, hc2] at hv0
              subst hp0 hr0 hv0; rfl
    · simp only [Bool.eq_false_iff.mpr hf, Bool.false_eq_true, ↓reduceIte]
  cases sRaw; unfold wrapSvcState; dsimp only at hm htpidr ⊢; rw [hm, htpidr]

theorem step_pureMem_iff_pure {s : State} {inst : Instr}
    (hrun : s.status = .Running)
    (hfetch : Program.pureMem.fetchMem s.mem s.pc = some inst)
    (hne : inst ≠ .system false 0#16) (s' : State) :
    Step Program.pureMem s s' ↔ s' = execInstPure inst s := by
  constructor
  · intro hstep
    cases hstep with
    | exec _ hfetch' _ =>
      rw [hfetch] at hfetch'; injection hfetch' with hi; subst hi; rfl
    | exec_svc _ hfetch' _ =>
      rw [hfetch] at hfetch'; injection hfetch' with hi; exact absurd hi hne
    | halt_unmapped _ hfetch' =>
      rw [hfetch] at hfetch'; nomatch hfetch'
  · intro heq; subst heq; exact Step.exec hrun hfetch hne

theorem step_pureMem_iff_svc {s : State}
    (hrun : s.status = .Running)
    (hfetch : Program.pureMem.fetchMem s.mem s.pc = some (.system false 0#16))
    (s' : State) :
    Step Program.pureMem s s' ↔ evalSvcRel Arm64.Syscall.standard s s' := by
  constructor
  · intro hstep
    cases hstep with
    | exec _ hfetch' hne =>
      rw [hfetch] at hfetch'; injection hfetch' with hi; exact absurd hi.symm hne
    | exec_svc _ _ hsvc => exact hsvc
    | halt_unmapped _ hfetch' => rw [hfetch] at hfetch'; nomatch hfetch'
  · intro hsvc; exact Step.exec_svc hrun hfetch hsvc

private theorem lift_pure_step_sig {inst : Instr} {st' : RelocState}
    {env : Nat → BitVec 64} {s : State}
    (hrun : s.status = .Running)
    (hfetch : Program.pureMem.fetchMem s.mem s.pc = some inst)
    (hne : inst ≠ .system false 0#16)
    (hag' : RelocAgrees st' env (execInstPure inst s))
    (hclean' : CellsHavePerm st'.fs.mem) (htb' : TagsBounded st'.rm)
    (hkf' : s.mem.KeepsFrozen (execInstPure inst s).mem) :
    (∃ s', Step Program.pureMem s s') ∧
    ∀ s', Step Program.pureMem s s' →
      ∃ env', RelocAgrees st' env' s' ∧ CellsHavePerm st'.fs.mem ∧ TagsBounded st'.rm ∧
        s.mem.KeepsFrozen s'.mem ∧
        s'.sigMask = s.sigMask ∧ s'.sigPending = s.sigPending ∧ s'.sigActions = s.sigActions := by
  have hos := execInstPure_os_eq inst s
  have hmask : (execInstPure inst s).sigMask = s.sigMask := congrArg (·.sigMask) hos
  have hpend : (execInstPure inst s).sigPending = s.sigPending := congrArg (·.sigPending) hos
  have hacts : (execInstPure inst s).sigActions = s.sigActions := congrArg (·.sigActions) hos
  refine ⟨⟨execInstPure inst s, (step_pureMem_iff_pure hrun hfetch hne _).mpr rfl⟩, fun s' hs' => ?_⟩
  rw [(step_pureMem_iff_pure hrun hfetch hne s').mp hs']
  exact ⟨env, hag', hclean', htb', hkf', hmask, hpend, hacts⟩

/-! ## Instruction-Level Demonic Soundness -/

/-- Demonic relational soundness of `relocEvalInst` against `Step Program.pureMem`, also preserving
signal mask, pending mask, and signal dispositions. -/
theorem relocEvalInst_sound_sig {inst : Instr} {st st' : RelocState}
    {env : Nat → BitVec 64} {s : State}
    (hrun : s.status = .Running)
    (hfetch : Program.pureMem.fetchMem s.mem s.pc = some inst)
    (hag : RelocAgrees st env s) (hclean : CellsHavePerm st.fs.mem) (htb : TagsBounded st.rm)
    (heval : relocEvalInst inst st = some st') :
    (∃ s', Step Program.pureMem s s') ∧
    ∀ s', Step Program.pureMem s s' →
      ∃ env', RelocAgrees st' env' s' ∧ CellsHavePerm st'.fs.mem ∧ TagsBounded st'.rm ∧
        s.mem.KeepsFrozen s'.mem ∧
        s'.sigMask = s.sigMask ∧ s'.sigPending = s.sigPending ∧ s'.sigActions = s.sigActions := by
  by_cases hsys : inst = .system false 0#16
  · subst hsys
    unfold relocEvalInst at heval
    cases hsc : relocExecSyscall st with
    | none => rw [hsc] at heval; nomatch heval
    | some st1 =>
      rw [hsc] at heval
      change (if (st1.fs.tpidrEl0 == st.fs.tpidrEl0) = true then some st1 else none) = some st' at heval
      split at heval
      · rename_i htp
        injection heval with heq; subst heq
        have htp_eq : st1.fs.tpidrEl0 = st.fs.tpidrEl0 := eq_of_beq htp
        obtain ⟨⟨sRaw0, hsRaw0⟩, hall⟩ := relocExecSyscall_sound_sig hag hclean htb hsc
        refine ⟨⟨wrapSvcState s sRaw0,
          (step_pureMem_iff_svc hrun hfetch _).mpr ⟨sRaw0, hsRaw0, rfl⟩⟩, fun s' hs' => ?_⟩
        obtain ⟨sRaw, hsRaw, rfl⟩ := (step_pureMem_iff_svc hrun hfetch s').mp hs'
        obtain ⟨env', hag', hcl', htb', hkf', hm, hp, ha⟩ := hall sRaw hsRaw
        have hsRaw_tp : sRaw.tpidrEl0 = s.tpidrEl0 :=
          hag'.tpidrEl0.symm.trans (htp_eq.trans hag.tpidrEl0)
        rw [wrapSvcState_eq_of_keepsFrozen hkf' hsRaw_tp]
        exact ⟨env', hag', hcl', htb', hkf', hm, hp, ha⟩
      · nomatch heval
  · have heval' : (if instInputsConcrete inst st.rm then
        match fastEvalInstPlaced inst st.fs with
        | some fs' => some { fs := fs', rm := clearInstDestTags inst st.rm }
        | none => none
      else
        match relocEvalMem inst st with
        | some st' => some st'
        | none => relocEvalTaggedAlu inst st) = some st' := by
      unfold relocEvalInst at heval
      split at heval
      · exact absurd rfl hsys
      · exact heval
    split at heval'
    · rename_i hconc
      cases hf : fastEvalInstPlaced inst st.fs with
      | none => rw [hf] at heval'; nomatch heval'
      | some fs' =>
        rw [hf] at heval'; injection heval' with heq; subst heq
        obtain ⟨hne, hag', hkf'⟩ := relocEvalPureConcrete_sound hag hconc hf
        obtain ⟨hcl', htb'⟩ := fastEvalPureConcrete_preserves_inv hconc hf hclean htb
        exact lift_pure_step_sig hrun hfetch hne hag' hcl' htb' hkf'
    · cases hm : relocEvalMem inst st with
      | some st1 =>
        rw [hm] at heval'; injection heval' with heq; subst heq
        obtain ⟨hne, hag', hkf'⟩ := relocEvalMem_sound hag hm
        obtain ⟨hcl', htb'⟩ := relocEvalMem_preserves_inv hm hclean htb
        exact lift_pure_step_sig hrun hfetch hne hag' hcl' htb' hkf'
      | none =>
        rw [hm] at heval'
        obtain ⟨hne, hag', hkf'⟩ := relocEvalTaggedAlu_sound hag heval'
        obtain ⟨hcl', htb'⟩ := relocEvalTaggedAlu_preserves_inv heval' hclean htb
        exact lift_pure_step_sig hrun hfetch hne hag' hcl' htb' hkf'

/-- Demonic relational soundness of `relocEvalInstAbortSig` against `Step Program.pureMem`. -/
theorem relocEvalInstAbortSig_sound {inst : Instr} {ast ast' : RelocAbortSigState}
    {env : Nat → BitVec 64} {s : State}
    (hrun : s.status = .Running)
    (hfetch : Program.pureMem.fetchMem s.mem s.pc = some inst)
    (hag : ast.Agrees env s) (hclean : CellsHavePerm ast.st.fs.mem) (htb : TagsBounded ast.st.rm)
    (heval : relocEvalInstAbortSig inst ast = some ast') :
    (∃ s', Step Program.pureMem s s') ∧
    ∀ s', Step Program.pureMem s s' →
      ∃ env', ast'.Agrees env' s' ∧ CellsHavePerm ast'.st.fs.mem ∧ TagsBounded ast'.st.rm ∧
        s.mem.KeepsFrozen s'.mem := by
  by_cases hsys : inst = .system false 0#16
  · subst hsys
    unfold relocEvalInstAbortSig at heval
    cases hsc : relocExecSyscallAbortSig ast with
    | none => rw [hsc] at heval; nomatch heval
    | some ast1 =>
      rw [hsc] at heval
      change (if (ast1.st.fs.tpidrEl0 == ast.st.fs.tpidrEl0) = true then some ast1 else none) = some ast' at heval
      split at heval
      · rename_i htp
        injection heval with heq; subst heq
        have htp_eq : ast1.st.fs.tpidrEl0 = ast.st.fs.tpidrEl0 := eq_of_beq htp
        obtain ⟨⟨sRaw0, hsRaw0⟩, hall⟩ := relocExecSyscallAbortSig_sound hag hclean htb hsc
        refine ⟨⟨wrapSvcState s sRaw0,
          (step_pureMem_iff_svc hrun hfetch _).mpr ⟨sRaw0, hsRaw0, rfl⟩⟩, fun s' hs' => ?_⟩
        obtain ⟨sRaw, hsRaw, rfl⟩ := (step_pureMem_iff_svc hrun hfetch s').mp hs'
        obtain ⟨env', hag', hcl', htb', hkf'⟩ := hall sRaw hsRaw
        have hsRaw_tp : sRaw.tpidrEl0 = s.tpidrEl0 :=
          hag'.1.tpidrEl0.symm.trans (htp_eq.trans hag.1.tpidrEl0)
        rw [wrapSvcState_eq_of_keepsFrozen hkf' hsRaw_tp]
        exact ⟨env', hag', hcl', htb', hkf'⟩
      · nomatch heval
  · have heval' : (match relocEvalInst inst ast.st with
        | some st' => some { ast with st := st' }
        | none => none) = some ast' := by
      unfold relocEvalInstAbortSig at heval
      split at heval
      · exact absurd rfl hsys
      · exact heval
    cases hsub : relocEvalInst inst ast.st with
    | none => rw [hsub] at heval'; nomatch heval'
    | some st' =>
      rw [hsub] at heval'; injection heval' with heq; subst heq
      obtain ⟨hex, hall⟩ := relocEvalInst_sound_sig hrun hfetch hag.1 hclean htb hsub
      refine ⟨hex, fun s' hs' => ?_⟩
      obtain ⟨env', hag', hcl', htb', hkf', hmask, hpend, hacts⟩ := hall s' hs'
      exact ⟨env', ⟨hag', hag.2.1.trans hmask.symm, hag.2.2.1.trans hpend.symm,
        hacts.trans hag.2.2.2⟩, hcl', htb', hkf'⟩

/-! ## Cache Monotonicity & Signal Preservation -/

/-- Monotonicity of a depth-62 instruction cache: every key absent in `ic'` was absent in `ic`. -/
@[expose] def ICacheMono (ic ic' : BinTree StepEntryPlaced) : Prop :=
  ∀ j < progPlacedWordBound, btGet progPlacedDepth ic' j = none → btGet progPlacedDepth ic j = none

theorem icacheMono_refl (ic : BinTree StepEntryPlaced) : ICacheMono ic ic :=
  fun _ _ h => h

theorem icacheMono_trans {ic1 ic2 ic3 : BinTree StepEntryPlaced}
    (h12 : ICacheMono ic1 ic2) (h23 : ICacheMono ic2 ic3) : ICacheMono ic1 ic3 :=
  fun j hj h3 => h12 j hj (h23 j hj h3)

private theorem btSetStepPlaced_eq (ic : BinTree StepEntryPlaced) (idx : Nat)
    (e : StepEntryPlaced) :
    btSetStepPlaced ic idx e = btSet progPlacedDepth ic idx e := by
  cases e <;> rfl

/-- Lookup/insert helper lemma shared across cached reloc steppers. -/
theorem icache_step_insert {fp : FastProgPlaced} {ic : BinTree StepEntryPlaced}
    {idx : Nat} (hic : ICachePlacedSound fp ic) (hlt : idx < progPlacedWordBound) :
    let ic1 := btSetStepPlaced ic idx (lookupStepEntryPlaced fp idx)
    ICachePlacedSound fp ic1 ∧ ICacheMono ic ic1 ∧
    btGet progPlacedDepth ic1 idx = some (lookupStepEntryPlaced fp idx) := by
  dsimp only
  have hget : btGet progPlacedDepth (btSetStepPlaced ic idx (lookupStepEntryPlaced fp idx)) idx =
      some (lookupStepEntryPlaced fp idx) := by
    rw [btSetStepPlaced_eq, btGet_btSet_same progPlacedDepth _ ic _ hlt]
  refine ⟨?_, ?_, hget⟩
  · intro j hj e hgj
    rw [btSetStepPlaced_eq] at hgj
    by_cases hjeq : idx = j
    · subst hjeq; rw [btGet_btSet_same progPlacedDepth _ ic _ hj] at hgj; injection hgj
    · rw [btGet_btSet_ne progPlacedDepth _ j ic _ hlt hj hjeq] at hgj; exact hic j hj e hgj
  · intro j hj hgj
    rw [btSetStepPlaced_eq] at hgj
    by_cases hjeq : idx = j
    · subst hjeq; rw [btGet_btSet_same progPlacedDepth _ ic _ hj] at hgj; nomatch hgj
    · rw [btGet_btSet_ne progPlacedDepth _ j ic _ hlt hj hjeq] at hgj; exact hgj

/-- Signal preservation predicate parameterized by an initial state `s0`. -/
@[expose] def SigPreserved (s0 s : State) : Prop :=
  s.sigMask = s0.sigMask ∧ s.sigPending = s0.sigPending ∧ s.sigActions = s0.sigActions

theorem sigPreserved_trans {s0 s1 s2 : State}
    (h01 : SigPreserved s0 s1) (h12 : SigPreserved s1 s2) : SigPreserved s0 s2 :=
  ⟨h12.1.trans h01.1, h12.2.1.trans h01.2.1, h12.2.2.trans h01.2.2⟩

end

end BugInjection.Proofs.Spec.CliExec.Reloc.ExecEval
