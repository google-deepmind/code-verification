/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.Process
public import ProofLib.X86.Core.Regs
public import ProofLib.X86.Process.MtSingleBridge
public import ProofLib.Core.Dfrac
public import ProofLib.Core.SyscallDefsCore
public import ProofLib.Core.GroundDefs
import ProofLib.X86.Core.World
import ProofLib.X86.Core.Model
import ProofLib.X86.Core.ModelEffects
import ProofLib.X86.Core.GroundBridge
import ProofLib.X86.Core.ModelSyscalls
import ProofLib.Core.ModelBasicSyscallsCore
import ProofLib.Core.ModelFileSyscallsCore
import ProofLib.Core.ModelVmSyscallsCore
import ProofLib.Core.ModelVmProtectCore
import ProofLib.Core.ModelVmRemapCore
import ProofLib.Core.ModelVmMadviseCore
import ProofLib.Core.ModelSignalSyscallsCore
import ProofLib.Core.ModelOracleSyscallsCore
import ProofLib.Core.ModelSyscallsPpollCore

/-!
# Sealed Minimal x86-64 Separation Logic & Operational Hoare Core (`ProofLib.X86.Logic.Core`)

- **Layer / Role**: Sealed public logic boundary (`ProofLib.X86:Proof`, zero public `Iris` imports).
- **Purpose**: Wraps the internal step-indexed camera model (`ProofLib.X86.Core.{World,Model,ModelSyscalls}`,
  imported privately) behind an opaque proposition type `X86.SepProp` (`private mk ::`), exposing:
  1. BI connectives (`emp`, `pure`, `sepConj`, `sepImp`, `sepAnd`, `sepOr`, `sepExists`,
     `sepForall`, `pers`, `bupd`, `Entails`), `SepPersistent`, and standard BI laws.
  2. Machine, byte-slice, and minimal stdio/FS resource predicates (`regsOwn`, `fsBaseOwnAt`,
     `fsBaseOwn`, `gsBaseOwn`, `ptsTo`, `ptsToUninit`, `codeAt`, `stdinOwn`, `stdoutOwn`,
     `stderrOwn`, `fsOwn`) with byte-slice split/merge, persistence, VA-bound, and disjointness laws.
  3. Sealed execution anchor `X86.ExecAt` and CPS Hoare judgment `X86.Reaches` (with optional
     fault postcondition `RunCfg.onFault`), primitive CPU, fault (`step_fault`, `step_mem_fault`),
     and `SYSCALL` single-step rules, plus pure `writeBytes`/`write32`/`write64`/`write128` bridges.
-/

set_option autoImplicit false
public section
local stepindex Nat
namespace X86
open AtomSep (Qp Dfrac)

/-! ## 1. Internal `Dfrac` Conversion & Sealed `SepProp` -/

private def qpToIris (q : Qp) : Iris.Qp := ⟨q.val, q.pos⟩
private theorem qpToIris_full : qpToIris Qp.full = (1 : Iris.Qp) := by
  apply Subtype.ext; rfl
private theorem qpToIris_add (q1 q2 : Qp) : qpToIris (q1 + q2) = qpToIris q1 + qpToIris q2 := by
  apply Subtype.ext; rfl
private def dfracToIris : Dfrac → Iris.DFrac
  | .own q => .own (qpToIris q)
  | .discarded => .discard
@[simp] private theorem dfracToIris_full : dfracToIris Dfrac.full = .own 1 := by
  simp [dfracToIris, qpToIris_full]
@[simp] private theorem dfracToIris_discarded : dfracToIris Dfrac.discarded = .discard := rfl
private structure WorldSeal where
  Carrier : Type
  toU : Carrier → Iris.UPred X86.World.X86WorldUR
  ofU : Iris.UPred X86.World.X86WorldUR → Carrier
  to_of : ∀ u, toU (ofU u) = u
  of_to : ∀ c, ofU (toU c) = c
private opaque worldSeal : WorldSeal :=
  { Carrier := Iris.UPred X86.World.X86WorldUR
    toU := id
    ofU := id
    to_of := fun _ => rfl
    of_to := fun _ => rfl }
/-- Sealed separation-logic assertion over the x86-64 Linux user-space machine and ghost state. -/
structure SepProp where
  private mk ::
  private raw : worldSeal.Carrier
private def SepProp.toU (P : SepProp) : Iris.UPred X86.World.X86WorldUR :=
  worldSeal.toU P.raw
private def SepProp.ofU (u : Iris.UPred X86.World.X86WorldUR) : SepProp :=
  ⟨worldSeal.ofU u⟩
@[simp] private theorem SepProp.toU_ofU (u : Iris.UPred X86.World.X86WorldUR) :
    (SepProp.ofU u).toU = u :=
  worldSeal.to_of u
@[simp] private theorem SepProp.ofU_toU (P : SepProp) :
    SepProp.ofU P.toU = P := by
  cases P; exact congrArg SepProp.mk (worldSeal.of_to _)

/-! ## 2. Sealed BI Connectives & Scoped Notation -/

private opaque emp_seal : { x : SepProp // x = SepProp.ofU Iris.BI.BIBase.emp } :=
  ⟨SepProp.ofU Iris.BI.BIBase.emp, rfl⟩
/-- Empty separation-logic assertion. -/
def emp : SepProp := emp_seal.1
private theorem emp_unseal : emp = SepProp.ofU Iris.BI.BIBase.emp := emp_seal.2
@[simp] private theorem emp_toU : emp.toU = Iris.BI.BIBase.emp := by
  rw [emp_unseal, SepProp.toU_ofU]
instance : Inhabited SepProp := ⟨emp⟩
private opaque pure_seal :
    { f : Prop → SepProp // f = fun φ => SepProp.ofU (Iris.BI.BIBase.pure φ) } :=
  ⟨fun φ => SepProp.ofU (Iris.BI.BIBase.pure φ), rfl⟩
/-- Pure Lean proposition lifted into `X86.SepProp`. -/
def pure (φ : Prop) : SepProp := pure_seal.1 φ
private theorem pure_unseal (φ : Prop) : pure φ = SepProp.ofU (Iris.BI.BIBase.pure φ) :=
  congrFun pure_seal.2 φ
@[simp] private theorem pure_toU (φ : Prop) : (pure φ).toU = Iris.BI.BIBase.pure φ := by
  rw [pure_unseal, SepProp.toU_ofU]
private opaque sepConj_seal :
    { f : SepProp → SepProp → SepProp //
      f = fun P Q => SepProp.ofU (Iris.BI.BIBase.sep P.toU Q.toU) } :=
  ⟨fun P Q => SepProp.ofU (Iris.BI.BIBase.sep P.toU Q.toU), rfl⟩
/-- Separating conjunction (`P ∗ Q`). -/
def sepConj (P Q : SepProp) : SepProp := sepConj_seal.1 P Q
private theorem sepConj_unseal (P Q : SepProp) :
    sepConj P Q = SepProp.ofU (Iris.BI.BIBase.sep P.toU Q.toU) :=
  congrFun (congrFun sepConj_seal.2 P) Q
@[simp] private theorem sepConj_toU (P Q : SepProp) :
    (sepConj P Q).toU = Iris.BI.BIBase.sep P.toU Q.toU := by
  rw [sepConj_unseal, SepProp.toU_ofU]
private opaque sepImp_seal :
    { f : SepProp → SepProp → SepProp //
      f = fun P Q => SepProp.ofU (Iris.BI.BIBase.wand P.toU Q.toU) } :=
  ⟨fun P Q => SepProp.ofU (Iris.BI.BIBase.wand P.toU Q.toU), rfl⟩
/-- Separating implication / magic wand (`P -∗ Q`). -/
def sepImp (P Q : SepProp) : SepProp := sepImp_seal.1 P Q
private theorem sepImp_unseal (P Q : SepProp) :
    sepImp P Q = SepProp.ofU (Iris.BI.BIBase.wand P.toU Q.toU) :=
  congrFun (congrFun sepImp_seal.2 P) Q
@[simp] private theorem sepImp_toU (P Q : SepProp) :
    (sepImp P Q).toU = Iris.BI.BIBase.wand P.toU Q.toU := by
  rw [sepImp_unseal, SepProp.toU_ofU]
private opaque sepAnd_seal :
    { f : SepProp → SepProp → SepProp //
      f = fun P Q => SepProp.ofU (Iris.BI.BIBase.and P.toU Q.toU) } :=
  ⟨fun P Q => SepProp.ofU (Iris.BI.BIBase.and P.toU Q.toU), rfl⟩
/-- Logical conjunction in `X86.SepProp` (`P ∧ₛ Q`). -/
def sepAnd (P Q : SepProp) : SepProp := sepAnd_seal.1 P Q
private theorem sepAnd_unseal (P Q : SepProp) :
    sepAnd P Q = SepProp.ofU (Iris.BI.BIBase.and P.toU Q.toU) :=
  congrFun (congrFun sepAnd_seal.2 P) Q
@[simp] private theorem sepAnd_toU (P Q : SepProp) :
    (sepAnd P Q).toU = Iris.BI.BIBase.and P.toU Q.toU := by
  rw [sepAnd_unseal, SepProp.toU_ofU]
private opaque sepOr_seal :
    { f : SepProp → SepProp → SepProp //
      f = fun P Q => SepProp.ofU (Iris.BI.BIBase.or P.toU Q.toU) } :=
  ⟨fun P Q => SepProp.ofU (Iris.BI.BIBase.or P.toU Q.toU), rfl⟩
/-- Logical disjunction in `X86.SepProp` (`P ∨ₛ Q`). -/
def sepOr (P Q : SepProp) : SepProp := sepOr_seal.1 P Q
private theorem sepOr_unseal (P Q : SepProp) :
    sepOr P Q = SepProp.ofU (Iris.BI.BIBase.or P.toU Q.toU) :=
  congrFun (congrFun sepOr_seal.2 P) Q
@[simp] private theorem sepOr_toU (P Q : SepProp) :
    (sepOr P Q).toU = Iris.BI.BIBase.or P.toU Q.toU := by
  rw [sepOr_unseal, SepProp.toU_ofU]
private opaque sepExists_seal.{u} :
    { f : (α : Sort u) → (α → SepProp) → SepProp //
      f = fun α Φ => SepProp.ofU (Iris.BI.BIBase.exists (fun x : α => (Φ x).toU)) } :=
  ⟨fun α Φ => SepProp.ofU (Iris.BI.BIBase.exists (fun x : α => (Φ x).toU)), rfl⟩
/-- Existential quantification in `X86.SepProp` (`∃ₛ x, Φ x`). -/
def sepExists.{u} {α : Sort u} (Φ : α → SepProp) : SepProp :=
  sepExists_seal.{u}.1 α Φ
private theorem sepExists_unseal.{u} {α : Sort u} (Φ : α → SepProp) :
    sepExists Φ = SepProp.ofU (Iris.BI.BIBase.exists (fun x => (Φ x).toU)) :=
  congrFun (congrFun sepExists_seal.{u}.2 α) Φ
@[simp] private theorem sepExists_toU.{u} {α : Sort u} (Φ : α → SepProp) :
    (sepExists Φ).toU = Iris.BI.BIBase.exists (fun x => (Φ x).toU) := by
  rw [sepExists_unseal, SepProp.toU_ofU]
private opaque sepForall_seal.{u} :
    { f : (α : Sort u) → (α → SepProp) → SepProp //
      f = fun α Φ => SepProp.ofU (Iris.BI.BIBase.forall (fun x : α => (Φ x).toU)) } :=
  ⟨fun α Φ => SepProp.ofU (Iris.BI.BIBase.forall (fun x : α => (Φ x).toU)), rfl⟩
/-- Universal quantification in `X86.SepProp` (`∀ₛ x, Φ x`). -/
def sepForall.{u} {α : Sort u} (Φ : α → SepProp) : SepProp :=
  sepForall_seal.{u}.1 α Φ
private theorem sepForall_unseal.{u} {α : Sort u} (Φ : α → SepProp) :
    sepForall Φ = SepProp.ofU (Iris.BI.BIBase.forall (fun x => (Φ x).toU)) :=
  congrFun (congrFun sepForall_seal.{u}.2 α) Φ
@[simp] private theorem sepForall_toU.{u} {α : Sort u} (Φ : α → SepProp) :
    (sepForall Φ).toU = Iris.BI.BIBase.forall (fun x => (Φ x).toU) := by
  rw [sepForall_unseal, SepProp.toU_ofU]
private opaque pers_seal :
    { f : SepProp → SepProp //
      f = fun P => SepProp.ofU (Iris.BI.BIBase.persistently P.toU) } :=
  ⟨fun P => SepProp.ofU (Iris.BI.BIBase.persistently P.toU), rfl⟩
/-- Persistence modality (`□ P`). -/
def pers (P : SepProp) : SepProp := pers_seal.1 P
private theorem pers_unseal (P : SepProp) :
    pers P = SepProp.ofU (Iris.BI.BIBase.persistently P.toU) :=
  congrFun pers_seal.2 P
@[simp] private theorem pers_toU (P : SepProp) :
    (pers P).toU = Iris.BI.BIBase.persistently P.toU := by
  rw [pers_unseal, SepProp.toU_ofU]
private opaque bupd_seal :
    { f : SepProp → SepProp //
      f = fun P => SepProp.ofU (Iris.BUpd.bupd P.toU) } :=
  ⟨fun P => SepProp.ofU (Iris.BUpd.bupd P.toU), rfl⟩
/-- Frame-preserving basic update modality (`|==> P`). -/
def bupd (P : SepProp) : SepProp := bupd_seal.1 P
private theorem bupd_unseal (P : SepProp) :
    bupd P = SepProp.ofU (Iris.BUpd.bupd P.toU) :=
  congrFun bupd_seal.2 P
@[simp] private theorem bupd_toU (P : SepProp) :
    (bupd P).toU = Iris.BUpd.bupd P.toU := by
  rw [bupd_unseal, SepProp.toU_ofU]
private opaque Entails_seal :
    { f : SepProp → SepProp → Prop //
      f = fun P Q => Iris.BI.BIBase.Entails P.toU Q.toU } :=
  ⟨fun P Q => Iris.BI.BIBase.Entails P.toU Q.toU, rfl⟩
/-- Separation-logic entailment (`P ⊢ Q`). -/
def Entails (P Q : SepProp) : Prop := Entails_seal.1 P Q
@[simp] private theorem Entails_unseal (P Q : SepProp) :
    Entails P Q = Iris.BI.BIBase.Entails P.toU Q.toU :=
  congrFun (congrFun Entails_seal.2 P) Q
namespace SepNotation
scoped infixr:60 (priority := high) " ∗ " => X86.sepConj
scoped infixr:55 (priority := high) " -∗ " => X86.sepImp
scoped infixr:62 (priority := high) " ∧ₛ " => X86.sepAnd
scoped infixr:58 (priority := high) " ∨ₛ " => X86.sepOr
scoped notation (priority := high) "⌜" φ "⌝" => X86.pure φ
scoped notation:max (priority := high) "□ " P:75 => X86.pers P
scoped prefix:70 (priority := high) "|==> " => X86.bupd
scoped infix:50 (priority := high) " ⊢ " => X86.Entails
scoped macro (priority := high) "∃ₛ " xs:Lean.explicitBinders ", " b:term : term => do
  return ⟨← Lean.expandExplicitBinders ``X86.sepExists xs b⟩
scoped macro (priority := high) "∀ₛ " xs:Lean.explicitBinders ", " b:term : term => do
  return ⟨← Lean.expandExplicitBinders ``X86.sepForall xs b⟩
end SepNotation
open scoped SepNotation
local macro "unseal_sep" : tactic =>
  `(tactic| simp +zetaDelta only [Entails_unseal, emp_toU, pure_toU, sepConj_toU, sepImp_toU,
    sepAnd_toU, sepOr_toU, sepExists_toU, sepForall_toU, pers_toU, bupd_toU,
    SepProp.toU_ofU, dfracToIris_full, dfracToIris_discarded] at *)
private theorem sepProp_eq_of_raw {P Q : SepProp} {Pu Qu : Iris.UPred X86.World.X86WorldUR}
    (h : Pu = Qu)
    (hP : P.toU = Pu := by (try simp +zetaDelta); try rfl)
    (hQ : Q.toU = Qu := by (try simp +zetaDelta); try rfl) : P = Q := by
  rw [← SepProp.ofU_toU P, hP, h, ← hQ, SepProp.ofU_toU]
private theorem sepProp_eq_of_bientails {P Q : SepProp} {Pu Qu : Iris.UPred X86.World.X86WorldUR}
    (h : Iris.BI.BIBase.BiEntails Pu Qu)
    (hP : P.toU = Pu := by (try simp +zetaDelta); try rfl)
    (hQ : Q.toU = Qu := by (try simp +zetaDelta); try rfl) : P = Q :=
  sepProp_eq_of_raw h.to_eq hP hQ

/-! ## 3. BI Algebra, Persistence (`SepPersistent`), & Basic Update Laws -/

namespace Entails
theorem refl (P : SepProp) : P ⊢ P := by
  unseal_sep; exact Iris.BI.BIBase.Entails.refl P.toU
theorem rfl {P : SepProp} : P ⊢ P := refl P
theorem trans {P Q R : SepProp} (hpq : P ⊢ Q) (hqr : Q ⊢ R) : P ⊢ R := by
  unseal_sep; exact Iris.BI.BIBase.Entails.trans hpq hqr
theorem antisymm {P Q : SepProp} (hpq : P ⊢ Q) (hqp : Q ⊢ P) : P = Q := by
  rw [Entails_unseal] at hpq hqp
  exact sepProp_eq_of_bientails ⟨hpq, hqp⟩
theorem of_eq {P Q : SepProp} (h : P = Q) : P ⊢ Q := by
  subst h; exact rfl

end Entails
theorem sepConj_assoc (P Q R : SepProp) : ((P ∗ Q) ∗ R) = (P ∗ (Q ∗ R)) :=
  sepProp_eq_of_bientails Iris.BI.sep_assoc
theorem sepConj_comm (P Q : SepProp) : (P ∗ Q) = (Q ∗ P) :=
  sepProp_eq_of_bientails Iris.BI.sep_comm
theorem sepConj_left_comm (P Q R : SepProp) : (P ∗ (Q ∗ R)) = (Q ∗ (P ∗ R)) := by
  rw [← sepConj_assoc, sepConj_comm P Q, sepConj_assoc]
theorem sepConj_right_comm (P Q R : SepProp) : ((P ∗ Q) ∗ R) = ((P ∗ R) ∗ Q) := by
  rw [sepConj_assoc, sepConj_comm Q R, ← sepConj_assoc]
@[simp] theorem emp_sepConj (P : SepProp) : (emp ∗ P) = P :=
  sepProp_eq_of_bientails Iris.BI.emp_sep
@[simp] theorem sepConj_emp (P : SepProp) : (P ∗ emp) = P :=
  sepProp_eq_of_bientails Iris.BI.sep_emp
instance : Std.Associative sepConj := ⟨sepConj_assoc⟩
instance : Std.Commutative sepConj := ⟨sepConj_comm⟩
@[simp] theorem pure_true : (⌜True⌝ : SepProp) = emp :=
  sepProp_eq_of_bientails Iris.BI.true_emp
theorem affine_elim (P : SepProp) : P ⊢ emp := by
  unseal_sep; exact Iris.BI.Affine.affine
theorem sepConj_elim_left (P Q : SepProp) : (P ∗ Q) ⊢ P := by
  unseal_sep; exact Iris.BI.sep_elim_left
theorem sepConj_elim_right (P Q : SepProp) : (P ∗ Q) ⊢ Q := by
  unseal_sep; exact Iris.BI.sep_elim_right
theorem sepConj_mono {P1 P2 Q1 Q2 : SepProp} (hp : P1 ⊢ P2) (hq : Q1 ⊢ Q2) :
    (P1 ∗ Q1) ⊢ (P2 ∗ Q2) := by
  unseal_sep; exact Iris.BI.sep_mono hp hq
theorem sepConj_mono_left {P1 P2 : SepProp} (Q : SepProp) (hp : P1 ⊢ P2) :
    (P1 ∗ Q) ⊢ (P2 ∗ Q) := by
  unseal_sep; exact Iris.BI.sep_mono_left hp
theorem sepConj_mono_right (P : SepProp) {Q1 Q2 : SepProp} (hq : Q1 ⊢ Q2) :
    (P ∗ Q1) ⊢ (P ∗ Q2) := by
  unseal_sep; exact Iris.BI.sep_mono_right hq
theorem pure_intro {P : SepProp} {φ : Prop} (hφ : φ) : P ⊢ ⌜φ⌝ := by
  unseal_sep; exact Iris.BI.pure_intro hφ
theorem pure_elim {φ : Prop} {P : SepProp} (h : φ → (emp ⊢ P)) : (⌜φ⌝ : SepProp) ⊢ P := by
  unseal_sep; exact Iris.BI.pure_elim' fun hφ => Iris.BI.true_emp.mp.trans (h hφ)
theorem false_elim (P : SepProp) : (⌜False⌝ : SepProp) ⊢ P :=
  pure_elim False.elim
theorem pure_sepConj_intro_left {φ : Prop} {P Q : SepProp} (hφ : φ) (h : P ⊢ Q) :
    P ⊢ (⌜φ⌝ ∗ Q) := by
  unseal_sep; exact X86.Model.pure_sep_intro_l hφ h
theorem pure_sepConj_elim_left {φ : Prop} {P Q : SepProp} (h : φ → (P ⊢ Q)) :
    (⌜φ⌝ ∗ P) ⊢ Q := by
  unseal_sep; exact X86.Model.pure_sep_elim_l h
theorem pure_sepConj_left_iff {φ : Prop} {P Q : SepProp} :
    ((⌜φ⌝ ∗ P) ⊢ Q) ↔ (φ → (P ⊢ Q)) :=
  ⟨fun h hφ => Entails.trans (pure_sepConj_intro_left hφ Entails.rfl) h,
   pure_sepConj_elim_left⟩
theorem pure_sepConj_pure (φ ψ : Prop) : ((⌜φ⌝ : SepProp) ∗ ⌜ψ⌝) = ⌜φ ∧ ψ⌝ :=
  Entails.antisymm
    (pure_sepConj_elim_left fun hφ => pure_elim fun hψ => pure_intro ⟨hφ, hψ⟩)
    (pure_elim fun ⟨hφ, hψ⟩ => pure_sepConj_intro_left hφ (pure_intro hψ))
@[simp] theorem pure_false_sepConj (P : SepProp) : ((⌜False⌝ : SepProp) ∗ P) = ⌜False⌝ :=
  Entails.antisymm (pure_sepConj_elim_left False.elim) (false_elim _)
@[simp] theorem sepConj_pure_false (P : SepProp) : (P ∗ (⌜False⌝ : SepProp)) = ⌜False⌝ := by
  rw [sepConj_comm, pure_false_sepConj]
theorem pure_false_elim (P Q : SepProp) : ((⌜False⌝ : SepProp) ∗ P) ⊢ Q := by
  rw [pure_false_sepConj]; exact false_elim Q
theorem assert_pure_left {φ : Prop} {P : SepProp} (h : P ⊢ ⌜φ⌝) : P ⊢ (⌜φ⌝ ∗ P) := by
  unseal_sep; exact X86.Model.assert_pure_l h
theorem sepImp_intro {P Q R : SepProp} (h : (P ∗ Q) ⊢ R) : P ⊢ (Q -∗ R) := by
  unseal_sep; exact Iris.BI.wand_intro h
theorem sepImp_elim {P Q R : SepProp} (h : P ⊢ (Q -∗ R)) : (P ∗ Q) ⊢ R := by
  unseal_sep; exact Iris.BI.wand_elim h
theorem sepImp_mp (P Q : SepProp) : ((P -∗ Q) ∗ P) ⊢ Q := by
  unseal_sep; exact Iris.BI.wand_elim_left
theorem sepImp_mp_symm (P Q : SepProp) : (P ∗ (P -∗ Q)) ⊢ Q := by
  unseal_sep; exact Iris.BI.wand_elim_right
theorem sepImp_mono {P1 P2 Q1 Q2 : SepProp} (hp : P2 ⊢ P1) (hq : Q1 ⊢ Q2) :
    (P1 -∗ Q1) ⊢ (P2 -∗ Q2) := by
  unseal_sep; exact Iris.BI.wand_mono hp hq
theorem sepExists_intro {α : Sort _} (Φ : α → SepProp) (x : α) : Φ x ⊢ (∃ₛ y, Φ y) := by
  unseal_sep; exact Iris.BI.exists_intro (Ψ := fun y => (Φ y).toU) x
theorem sepExists_elim {α : Sort _} {Φ : α → SepProp} {Q : SepProp}
    (h : ∀ x, Φ x ⊢ Q) : (∃ₛ x, Φ x) ⊢ Q := by
  unseal_sep; exact Iris.BI.exists_elim h
theorem sepExists_sepConj_left {α : Sort _} (Φ : α → SepProp) (Q : SepProp) :
    ((∃ₛ x, Φ x) ∗ Q) = (∃ₛ x, Φ x ∗ Q) :=
  sepProp_eq_of_bientails Iris.BI.sep_exists_right
theorem sepExists_sepConj_right {α : Sort _} (P : SepProp) (Φ : α → SepProp) :
    (P ∗ (∃ₛ x, Φ x)) = (∃ₛ x, P ∗ Φ x) :=
  sepProp_eq_of_bientails Iris.BI.sep_exists_left
theorem sepForall_intro {α : Sort _} {P : SepProp} {Φ : α → SepProp}
    (h : ∀ x, P ⊢ Φ x) : P ⊢ (∀ₛ x, Φ x) := by
  unseal_sep; exact Iris.BI.forall_intro h
theorem sepForall_elim {α : Sort _} (Φ : α → SepProp) (x : α) : (∀ₛ y, Φ y) ⊢ Φ x := by
  unseal_sep; exact Iris.BI.forall_elim x
theorem sepAnd_intro {P Q R : SepProp} (hq : P ⊢ Q) (hr : P ⊢ R) : P ⊢ (Q ∧ₛ R) := by
  unseal_sep; exact Iris.BI.and_intro hq hr
theorem sepAnd_elim_left (P Q : SepProp) : (P ∧ₛ Q) ⊢ P := by
  unseal_sep; exact Iris.BI.and_elim_l
theorem sepAnd_elim_right (P Q : SepProp) : (P ∧ₛ Q) ⊢ Q := by
  unseal_sep; exact Iris.BI.and_elim_r
theorem sepOr_intro_left (P Q : SepProp) : P ⊢ (P ∨ₛ Q) := by
  unseal_sep; exact Iris.BI.or_intro_l
theorem sepOr_intro_right (P Q : SepProp) : Q ⊢ (P ∨ₛ Q) := by
  unseal_sep; exact Iris.BI.or_intro_r
theorem sepOr_elim {P Q R : SepProp} (hp : P ⊢ R) (hq : Q ⊢ R) : (P ∨ₛ Q) ⊢ R := by
  unseal_sep; exact Iris.BI.or_elim hp hq
theorem sepOr_sepConj_left (P Q R : SepProp) : ((P ∨ₛ Q) ∗ R) = ((P ∗ R) ∨ₛ (Q ∗ R)) :=
  sepProp_eq_of_bientails Iris.BI.sep_or_right
theorem sepOr_sepConj_right (P Q R : SepProp) : (P ∗ (Q ∨ₛ R)) = ((P ∗ Q) ∨ₛ (P ∗ R)) :=
  sepProp_eq_of_bientails Iris.BI.sep_or_left
@[simp] theorem pers_idem (P : SepProp) : (□ □ P) = (□ P) :=
  sepProp_eq_of_bientails Iris.BI.persistently_idem
@[simp] theorem pers_emp : (□ emp) = emp :=
  sepProp_eq_of_bientails ⟨Iris.BI.persistently_elim,
    Iris.BI.true_emp.mpr.trans (Iris.BI.persistently_true.mpr.trans (Iris.BI.persistently_mono Iris.BI.true_emp.mp))⟩
@[simp] theorem pers_pure (φ : Prop) : (□ (⌜φ⌝ : SepProp)) = ⌜φ⌝ :=
  sepProp_eq_of_bientails Iris.BI.persistently_pure
theorem pers_sepConj (P Q : SepProp) : (□ (P ∗ Q)) = ((□ P) ∗ (□ Q)) :=
  sepProp_eq_of_bientails Iris.BI.persistently_sep
theorem pers_elim (P : SepProp) : (□ P) ⊢ P := by
  unseal_sep; exact Iris.BI.persistently_elim
theorem pers_mono {P Q : SepProp} (h : P ⊢ Q) : (□ P) ⊢ (□ Q) := by
  unseal_sep; exact Iris.BI.persistently_mono h
theorem pers_dup_box (P : SepProp) : (□ P) = ((□ P) ∗ (□ P)) :=
  sepProp_eq_of_bientails Iris.BI.persistently_sep_persistently.symm
/-- Assertion `P` is persistent (`P ⊢ □ P`), and therefore freely duplicable (`P = P ∗ P`). -/
class SepPersistent (P : SepProp) : Prop where
  persistent : P ⊢ □ P
private theorem sepPersistent_of_coreId {P : SepProp} {f : X86.World.X86MachineFrag}
    [Iris.ORA.CoreId f] (hP : P.toU = X86.World.ownFrag f := by (try simp); try rfl) :
    SepPersistent P where
  persistent := by
    rw [Entails_unseal, pers_toU, hP]
    exact (X86.World.ownFrag_persistent (f := f)).persistent
instance sepPersistent_emp : SepPersistent emp := ⟨Entails.of_eq pers_emp.symm⟩
instance sepPersistent_pure (φ : Prop) : SepPersistent ⌜φ⌝ := ⟨Entails.of_eq (pers_pure φ).symm⟩
instance sepPersistent_pers (P : SepProp) : SepPersistent (□ P) := ⟨Entails.of_eq (pers_idem P).symm⟩
instance sepPersistent_sepConj (P Q : SepProp) [hp : SepPersistent P] [hq : SepPersistent Q] :
    SepPersistent (P ∗ Q) where
  persistent := by rw [pers_sepConj]; exact sepConj_mono hp.persistent hq.persistent
instance sepPersistent_sepAnd (P Q : SepProp) [hp : SepPersistent P] [hq : SepPersistent Q] :
    SepPersistent (P ∧ₛ Q) where
  persistent := by
    have hp' := hp.persistent; have hq' := hq.persistent; unseal_sep
    exact (Iris.BI.and_mono hp' hq').trans Iris.BI.persistently_and.mpr
instance sepPersistent_sepOr (P Q : SepProp) [hp : SepPersistent P] [hq : SepPersistent Q] :
    SepPersistent (P ∨ₛ Q) where
  persistent := by
    have hp' := hp.persistent; have hq' := hq.persistent; unseal_sep
    exact (Iris.BI.or_mono hp' hq').trans Iris.BI.persistently_or.mpr
instance sepPersistent_sepExists {α : Sort _} (Φ : α → SepProp)
    [h : ∀ x, SepPersistent (Φ x)] : SepPersistent (∃ₛ x, Φ x) where
  persistent :=
    sepExists_elim fun x => Entails.trans (h x).persistent (pers_mono (sepExists_intro Φ x))
instance sepPersistent_sepForall {α : Sort _} (Φ : α → SepProp)
    [h : ∀ x, SepPersistent (Φ x)] : SepPersistent (∀ₛ x, Φ x) where
  persistent := by
    have h' : ∀ x, Iris.BI.BIBase.Entails (Φ x).toU (Iris.BI.BIBase.persistently (Φ x).toU) := fun x => by
      have hx := (h x).persistent; unseal_sep; exact hx
    unseal_sep
    exact (Iris.BI.forall_mono h').trans Iris.BI.persistently_forall.mpr
@[simp] theorem pers_eq_self (P : SepProp) [hp : SepPersistent P] : (□ P) = P :=
  Entails.antisymm (pers_elim P) hp.persistent
theorem pers_dup (P : SepProp) [SepPersistent P] : P = (P ∗ P) := by
  have hbox := pers_dup_box P
  rwa [pers_eq_self P] at hbox
theorem pers_dup_left (C P : SepProp) [SepPersistent C] : (C ∗ P) = (C ∗ C ∗ P) := by
  rw [← sepConj_assoc, ← pers_dup C]
theorem pers_and_eq_sepConj (P Q : SepProp) [hp : SepPersistent P] : (P ∧ₛ Q) = (P ∗ Q) := by
  apply Entails.antisymm
  · have hp' := hp.persistent; unseal_sep
    exact (Iris.BI.and_mono_left hp').trans
      (Iris.BI.persistently_and_imp_sep.trans (Iris.BI.sep_mono_left Iris.BI.persistently_elim))
  · exact sepAnd_intro (sepConj_elim_left P Q) (sepConj_elim_right P Q)
theorem bupd_intro (P : SepProp) : P ⊢ |==> P := by
  unseal_sep; exact Iris.bupd_intro
theorem bupd_mono {P Q : SepProp} (h : P ⊢ Q) : (|==> P) ⊢ (|==> Q) := by
  unseal_sep; exact Iris.bupd_mono h
@[simp] theorem bupd_trans (P : SepProp) : (|==> |==> P) = (|==> P) :=
  sepProp_eq_of_bientails Iris.bupd_idem
theorem bupd_idemp (P : SepProp) : (|==> |==> P) ⊢ |==> P :=
  Entails.of_eq (bupd_trans P)
theorem bupd_frame_r (P R : SepProp) : ((|==> P) ∗ R) ⊢ |==> (P ∗ R) := by
  unseal_sep; exact Iris.bupd_frame_right
theorem bupd_frame_l (P Q : SepProp) : (P ∗ (|==> Q)) ⊢ |==> (P ∗ Q) := by
  unseal_sep; exact Iris.bupd_frame_left
theorem bupd_sepConj (P Q : SepProp) : ((|==> P) ∗ (|==> Q)) ⊢ |==> (P ∗ Q) := by
  unseal_sep; exact Iris.bupd_sep
theorem bupd_pure_elim {φ : Prop} : (|==> (⌜φ⌝ : SepProp)) ⊢ ⌜φ⌝ := by
  unseal_sep; exact X86.Model.bupd_pure_elim

/-! ## 4. Machine, Memory, & Minimal Stdio/FS Resource Predicates -/

private opaque ownFragSep_seal :
    { f : X86.World.X86MachineFrag → SepProp // f = fun x => SepProp.ofU (X86.World.ownFrag x) } :=
  ⟨fun x => SepProp.ofU (X86.World.ownFrag x), rfl⟩
private def ownFragSep (f : X86.World.X86MachineFrag) : SepProp := ownFragSep_seal.1 f
private theorem ownFragSep_unseal (f : X86.World.X86MachineFrag) :
    ownFragSep f = SepProp.ofU (X86.World.ownFrag f) :=
  congrFun ownFragSep_seal.2 f
@[simp] private theorem ownFragSep_toU (f : X86.World.X86MachineFrag) :
    (ownFragSep f).toU = X86.World.ownFrag f := by
  rw [ownFragSep_unseal, SepProp.toU_ofU]
private theorem ownFragSep_unit : ownFragSep ({} : X86.World.X86MachineFrag) = emp :=
  sepProp_eq_of_raw X86.World.ownFrag_unit
private theorem ownFragSep_op (f1 f2 : X86.World.X86MachineFrag) :
    ownFragSep (f1 • f2) = (ownFragSep f1 ∗ ownFragSep f2) :=
  sepProp_eq_of_raw (X86.World.ownFrag_op f1 f2)
/-- Exclusive ownership of the x86-64 architectural register bank (GPRs, XMMs, RFLAGS, MXCSR). -/
def regsOwn (rb : X86Regs) : SepProp := ownFragSep (X86.World.fragRegs rb)
/-- Fractional/discardable ownership of the `FS` segment base (`fsBase`, Linux TLS pointer). -/
def fsBaseOwnAt (q : Dfrac) (base : BitVec 64) : SepProp :=
  ownFragSep (X86.World.fragFsBaseAt (dfracToIris q) base)
/-- Exclusive ownership of the `FS` segment base (`fsBase`, Linux TLS pointer). -/
abbrev fsBaseOwn (base : BitVec 64) : SepProp := fsBaseOwnAt .full base
/-- Exclusive ownership of the `GS` segment base (`gsBase`). -/
def gsBaseOwn (base : BitVec 64) : SepProp := ownFragSep (X86.World.fragGsBase base)
/-- Persistent ownership of the architectural CPU feature profile (`s.cpu`). -/
def cpuOwn (c : CpuProfile) : SepProp := ownFragSep (X86.World.fragCpu c)
/-- Persistent ownership of the MXCSR control and reserved bits (`s.mxcsr &&& 0xFFFFFFC0#32`). -/
def mxcsrCtrlOwn (ctrl : BitVec 32) : SepProp := ownFragSep (X86.World.fragMxcsrCtrl ctrl)
/-- True iff `inst` is `LDMXCSR`, the only instruction that modifies MXCSR control/reserved bits. -/
@[expose] def isLdmxcsr : Instr → Bool
  | .ldmxcsr _ => true
  | _ => false
private theorem isLdmxcsr_eq_model (inst : Instr) :
    isLdmxcsr inst = X86.Model.isLdmxcsr inst := by
  cases inst <;> rfl
/-- Byte-slice data memory ownership `[addr, addr + bs.length)` with discardable fraction `q`. -/
def ptsTo (addr : BitVec 64) (q : Dfrac) (bs : List (BitVec 8)) : SepProp :=
  ownFragSep (X86.World.fragPtsTo addr (dfracToIris q) bs)
/-- Exclusive uninitialized writable data memory ownership `[addr, addr + n)`. -/
def ptsToUninit (addr : BitVec 64) (n : Nat) : SepProp :=
  ownFragSep (X86.World.fragPtsToUninit addr n)
/-- Persistent read-execute code-memory ownership `[addr, addr + bs.length)`. -/
def codeAt (addr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ownFragSep (X86.World.fragCodeAt addr bs)
/-- Exclusive ownership of the remaining `stdin` byte stream. -/
def stdinOwn (rem : List (BitVec 8)) : SepProp := ownFragSep (X86.World.fragStdin rem)
/-- Exclusive ownership of the accumulated `stdout` byte stream. -/
def stdoutOwn (bs : List (BitVec 8)) : SepProp := ownFragSep (X86.World.fragStdout bs)
/-- Exclusive ownership of the accumulated `stderr` byte stream. -/
def stderrOwn (bs : List (BitVec 8)) : SepProp := ownFragSep (X86.World.fragStderr bs)
/-- Ownership of the virtual filesystem entry table. -/
def fsOwn (q : Dfrac) (entries : AsmCore.FsPath → Option AsmCore.FsEntry) : SepProp :=
  ownFragSep (X86.World.fragFsEntries (dfracToIris q) entries)
/-- Ownership of the virtual filesystem inode tree. -/
def fsTreeOwn (q : Dfrac) (tree : AsmCore.FsTree) : SepProp :=
  ownFragSep (X86.World.ofLinux (AtomSep.LinuxMemFrag.fragFsTree (dfracToIris q) tree))
/-- Exclusive ownership of the process program break `(brkStart, curBrk)`. -/
def brkOwn (brkStart curBrk : BitVec 64) : SepProp :=
  ownFragSep (X86.World.ofLinux (AtomSep.LinuxMemFrag.fragBrk brkStart curBrk))
/-- Ownership of an open file descriptor entry `fd ↦ desc`. -/
def fdOwn (fd : BitVec 64) (q : Dfrac) (desc : AsmCore.FdEntry) : SepProp :=
  ownFragSep (X86.World.ofLinux (AtomSep.LinuxMemFrag.fragFdOwn fd (dfracToIris q) desc))
/-- Exclusive ownership of a `PROT_NONE` guard-page range `[addr, addr + len)`. -/
def protNoneRange (addr : BitVec 64) (len : Nat) : SepProp :=
  ownFragSep (X86.World.ofLinux (AtomSep.LinuxMemFrag.fragProtNone addr len))
/-- Exclusive ownership of a lazily-freed (`MADV_FREE`) writable range `[addr, addr + len)`. -/
def ptsToLazyFree (addr : BitVec 64) (len : Nat) : SepProp :=
  ownFragSep (X86.World.ofLinux (AtomSep.LinuxMemFrag.fragLazyFree addr len))
/-- Persistent witness that `[addr, addr + len)` is anonymous (private, non-file-backed) memory. -/
def anonRange (addr : BitVec 64) (len : Nat) : SepProp :=
  ownFragSep (X86.World.ofLinux (AtomSep.LinuxMemFrag.fragAnonRange addr len))
/-- Exclusive VMA-unmap authority for 4 KiB virtual page `p` (`[p * 4096, p * 4096 + 4096)`). -/
def mappedPageTok (p : Nat) : SepProp :=
  ownFragSep (X86.World.ofLinux (AtomSep.LinuxMemFrag.fragMappedPageTok p))
/-- Exclusive VMA-unmap authority for contiguous 4 KiB virtual pages `[basePage, basePage + count)`. -/
def mappedPageRange (basePage count : Nat) : SepProp :=
  ownFragSep (X86.World.ofLinux (AtomSep.LinuxMemFrag.fragMappedPageRange basePage count))
/-- Exclusive ownership of the unmapped brk headroom window `[lo, hi)`. -/
def brkUnmapped (lo hi : Nat) : SepProp :=
  ownFragSep (X86.World.ofLinux (AtomSep.LinuxMemFrag.fragBrkUnmapped lo hi))
/-- Exclusive ownership of `bytes` bytes of physical-memory allocation budget. -/
def physMemOwn (bytes : Nat) : SepProp :=
  ownFragSep (X86.World.ofLinux (AtomSep.LinuxMemFrag.fragPhysMem bytes))
/-- Alias for `physMemOwn` matching architecture-neutral naming. -/
abbrev physMem (bytes : Nat) : SepProp := physMemOwn bytes
/-- Ownership of `k` virtual-address allocation slots at granularity `g`. -/
def vaSlotsAt (g : AtomSep.VaGranularity) (k : Nat) : SepProp :=
  ownFragSep (X86.World.ofLinux (AtomSep.LinuxMemFrag.fragVaSlotsAt g k))
/-- Ownership of `k` default (`64 GiB`) virtual-address allocation slots. -/
abbrev vaSlots (k : Nat) : SepProp := vaSlotsAt .gib64 k
/-- Alias for `vaSlots`. -/
abbrev vaSlotsOwn (k : Nat) : SepProp := vaSlots k
/-- Alias for `vaSlots` (`mmap` VA slot credits). -/
abbrev mmapSlotsOwn (k : Nat) : SepProp := vaSlots k
/-- Ownership of a VMA tracking token for `[addr, addr + size)` at granularity `g`. -/
def vmaTokenAt (g : AtomSep.VaGranularity) (addr : BitVec 64) (size : Nat) : SepProp :=
  ownFragSep (X86.World.ofLinux (AtomSep.LinuxMemFrag.fragVmaTokenAt g addr size))
/-- Ownership of a default (`64 GiB`) VMA tracking token for `[addr, addr + size)`. -/
abbrev vmaToken (addr : BitVec 64) (size : Nat) : SepProp := vmaTokenAt .gib64 addr size
/-- Ownership of `k` dynamic file-descriptor allocation credits. -/
def fdCredit (k : Nat) : SepProp :=
  ownFragSep (X86.World.ofLinux (AtomSep.LinuxMemFrag.fragFdCredit k))
/-- Exclusive ownership of the process signal-action disposition table. -/
def sigActionsOwn (acts : BitVec 32 → AsmCore.SigAction) : SepProp :=
  ownFragSep (X86.World.ofLinux (AtomSep.LinuxMemFrag.fragSigActions acts))
/-- Exclusive ownership of the process alternate signal stack (`sigaltstack`). -/
def sigAltStackOwn (sas : AsmCore.SigAltStack) : SepProp :=
  ownFragSep (X86.World.ofLinux (AtomSep.LinuxMemFrag.fragSigAltStack sas))
/-- Exclusive ownership of the process blocked-signal mask (`rt_sigprocmask`). -/
def sigMaskOwn (mask : BitVec 64) : SepProp :=
  ownFragSep (X86.World.ofLinux (AtomSep.LinuxMemFrag.fragSigMask mask))
/-- Exclusive ownership of the process pending-signal bitmask. -/
def sigPendingOwn (pend : BitVec 64) : SepProp :=
  ownFragSep (X86.World.ofLinux (AtomSep.LinuxMemFrag.fragSigPending pend))
/-- Bundled ownership of the complete process signal state `(actions, altStack, mask, pending)`. -/
abbrev sigStateOwn (acts : BitVec 32 → AsmCore.SigAction) (sas : AsmCore.SigAltStack)
    (mask pend : BitVec 64) : SepProp :=
  sigActionsOwn acts ∗ sigAltStackOwn sas ∗ sigMaskOwn mask ∗ sigPendingOwn pend
@[simp] private theorem regsOwn_toU (rb : X86Regs) : (regsOwn rb).toU = X86.World.ownFrag (X86.World.fragRegs rb) := ownFragSep_toU _
@[simp] private theorem fsBaseOwnAt_toU (q : Dfrac) (v : BitVec 64) :
    (fsBaseOwnAt q v).toU = X86.World.ownFrag (X86.World.fragFsBaseAt (dfracToIris q) v) := ownFragSep_toU _
@[simp] private theorem fsBaseOwn_toU (v : BitVec 64) : (fsBaseOwn v).toU = X86.World.ownFrag (X86.World.fragFsBase v) := by
  simpa only [fsBaseOwn, dfracToIris_full] using fsBaseOwnAt_toU .full v
@[simp] private theorem gsBaseOwn_toU (v : BitVec 64) : (gsBaseOwn v).toU = X86.World.ownFrag (X86.World.fragGsBase v) := ownFragSep_toU _
@[simp] private theorem cpuOwn_toU (c : CpuProfile) : (cpuOwn c).toU = X86.World.ownFrag (X86.World.fragCpu c) := ownFragSep_toU _
@[simp] private theorem mxcsrCtrlOwn_toU (ctrl : BitVec 32) :
    (mxcsrCtrlOwn ctrl).toU = X86.World.ownFrag (X86.World.fragMxcsrCtrl ctrl) := ownFragSep_toU _
@[simp] private theorem ptsTo_toU (a : BitVec 64) (q : Dfrac) (bs : List (BitVec 8)) :
    (ptsTo a q bs).toU = X86.World.ownFrag (X86.World.fragPtsTo a (dfracToIris q) bs) := ownFragSep_toU _
@[simp] private theorem ptsToUninit_toU (a : BitVec 64) (n : Nat) :
    (ptsToUninit a n).toU = X86.World.ownFrag (X86.World.fragPtsToUninit a n) := ownFragSep_toU _
@[simp] private theorem codeAt_toU (a : BitVec 64) (bs : List (BitVec 8)) :
    (codeAt a bs).toU = X86.World.ownFrag (X86.World.fragCodeAt a bs) := ownFragSep_toU _
@[simp] private theorem stdinOwn_toU (r : List (BitVec 8)) :
    (stdinOwn r).toU = X86.World.ownFrag (X86.World.fragStdin r) := ownFragSep_toU _
@[simp] private theorem stdoutOwn_toU (b : List (BitVec 8)) :
    (stdoutOwn b).toU = X86.World.ownFrag (X86.World.fragStdout b) := ownFragSep_toU _
@[simp] private theorem stderrOwn_toU (b : List (BitVec 8)) :
    (stderrOwn b).toU = X86.World.ownFrag (X86.World.fragStderr b) := ownFragSep_toU _
@[simp] private theorem fsOwn_toU (q : Dfrac) (e : AsmCore.FsPath → Option AsmCore.FsEntry) :
    (fsOwn q e).toU = X86.World.ownFrag (X86.World.fragFsEntries (dfracToIris q) e) := ownFragSep_toU _
@[simp] private theorem brkOwn_toU (brkStart curBrk : BitVec 64) :
    (brkOwn brkStart curBrk).toU =
      X86.World.ownFrag (X86.World.ofLinux (AtomSep.LinuxMemFrag.fragBrk brkStart curBrk)) :=
  ownFragSep_toU _
@[simp] private theorem fdOwn_toU (fd : BitVec 64) (q : Dfrac) (desc : AsmCore.FdEntry) :
    (fdOwn fd q desc).toU =
      X86.World.ownFrag (X86.World.ofLinux (AtomSep.LinuxMemFrag.fragFdOwn fd (dfracToIris q) desc)) :=
  ownFragSep_toU _
@[simp] private theorem protNoneRange_toU (addr : BitVec 64) (len : Nat) :
    (protNoneRange addr len).toU =
      X86.World.ownFrag (X86.World.ofLinux (AtomSep.LinuxMemFrag.fragProtNone addr len)) :=
  ownFragSep_toU _
@[simp] private theorem ptsToLazyFree_toU (addr : BitVec 64) (len : Nat) :
    (ptsToLazyFree addr len).toU =
      X86.World.ownFrag (X86.World.ofLinux (AtomSep.LinuxMemFrag.fragLazyFree addr len)) :=
  ownFragSep_toU _
@[simp] private theorem anonRange_toU (addr : BitVec 64) (len : Nat) :
    (anonRange addr len).toU =
      X86.World.ownFrag (X86.World.ofLinux (AtomSep.LinuxMemFrag.fragAnonRange addr len)) :=
  ownFragSep_toU _
@[simp] private theorem mappedPageTok_toU (p : Nat) :
    (mappedPageTok p).toU =
      X86.World.ownFrag (X86.World.ofLinux (AtomSep.LinuxMemFrag.fragMappedPageTok p)) :=
  ownFragSep_toU _
@[simp] private theorem mappedPageRange_toU (basePage count : Nat) :
    (mappedPageRange basePage count).toU =
      X86.World.ownFrag (X86.World.ofLinux (AtomSep.LinuxMemFrag.fragMappedPageRange basePage count)) :=
  ownFragSep_toU _
@[simp] private theorem brkUnmapped_toU (lo hi : Nat) :
    (brkUnmapped lo hi).toU =
      X86.World.ownFrag (X86.World.ofLinux (AtomSep.LinuxMemFrag.fragBrkUnmapped lo hi)) :=
  ownFragSep_toU _
@[simp] private theorem physMemOwn_toU (bytes : Nat) :
    (physMemOwn bytes).toU =
      X86.World.ownFrag (X86.World.ofLinux (AtomSep.LinuxMemFrag.fragPhysMem bytes)) :=
  ownFragSep_toU _
@[simp] private theorem vaSlotsAt_toU (g : AtomSep.VaGranularity) (k : Nat) :
    (vaSlotsAt g k).toU =
      X86.World.ownFrag (X86.World.ofLinux (AtomSep.LinuxMemFrag.fragVaSlotsAt g k)) :=
  ownFragSep_toU _
@[simp] private theorem vmaTokenAt_toU (g : AtomSep.VaGranularity) (addr : BitVec 64) (size : Nat) :
    (vmaTokenAt g addr size).toU =
      X86.World.ownFrag (X86.World.ofLinux (AtomSep.LinuxMemFrag.fragVmaTokenAt g addr size)) :=
  ownFragSep_toU _
@[simp] private theorem fdCredit_toU (k : Nat) :
    (fdCredit k).toU =
      X86.World.ownFrag (X86.World.ofLinux (AtomSep.LinuxMemFrag.fragFdCredit k)) :=
  ownFragSep_toU _
@[simp] private theorem sigActionsOwn_toU (acts : BitVec 32 → AsmCore.SigAction) :
    (sigActionsOwn acts).toU =
      X86.World.ownFrag (X86.World.ofLinux (AtomSep.LinuxMemFrag.fragSigActions acts)) :=
  ownFragSep_toU _
@[simp] private theorem sigAltStackOwn_toU (sas : AsmCore.SigAltStack) :
    (sigAltStackOwn sas).toU =
      X86.World.ownFrag (X86.World.ofLinux (AtomSep.LinuxMemFrag.fragSigAltStack sas)) :=
  ownFragSep_toU _
@[simp] private theorem sigMaskOwn_toU (mask : BitVec 64) :
    (sigMaskOwn mask).toU =
      X86.World.ownFrag (X86.World.ofLinux (AtomSep.LinuxMemFrag.fragSigMask mask)) :=
  ownFragSep_toU _
@[simp] private theorem sigPendingOwn_toU (pend : BitVec 64) :
    (sigPendingOwn pend).toU =
      X86.World.ownFrag (X86.World.ofLinux (AtomSep.LinuxMemFrag.fragSigPending pend)) :=
  ownFragSep_toU _
private local instance instCoreIdOfLinuxAnonRange (addr : BitVec 64) (len : Nat) :
    Iris.ORA.CoreId (X86.World.ofLinux (AtomSep.LinuxMemFrag.fragAnonRange addr len)) where
  core_id := by
    apply congrArg some
    apply X86.World.X86MachineFrag.ext <;> try rfl
    apply AtomSep.LinuxMemFrag.ext <;> try rfl
    apply AtomSep.LinuxUR.ext <;> try rfl
    funext a
    change Iris.ORA.core ((AtomSep.LinuxMemFrag.fragAnonRange addr len).os.anonMem a) =
      (AtomSep.LinuxMemFrag.fragAnonRange addr len).os.anonMem a
    simp only [AtomSep.LinuxMemFrag.fragAnonRange]
    split <;> (split <;> rfl)
private local instance instCoreIdOfLinuxFdOwnDiscard (fd : BitVec 64) (desc : AsmCore.FdEntry) :
    Iris.ORA.CoreId (X86.World.ofLinux (AtomSep.LinuxMemFrag.fragFdOwn fd .discard desc)) where
  core_id := by
    apply congrArg some
    apply X86.World.X86MachineFrag.ext <;> try rfl
    apply AtomSep.LinuxMemFrag.ext <;> try rfl
    apply AtomSep.LinuxUR.ext <;> try rfl
    funext k
    change Iris.ORA.core ((AtomSep.LinuxMemFrag.fragFdOwn fd .discard desc).os.fds k) =
      (AtomSep.LinuxMemFrag.fragFdOwn fd .discard desc).os.fds k
    simp only [AtomSep.LinuxMemFrag.fragFdOwn]
    split <;> (split <;> rfl)
instance sepPersistent_codeAt (addr : BitVec 64) (bs : List (BitVec 8)) :
    SepPersistent (codeAt addr bs) :=
  sepPersistent_of_coreId (f := X86.World.fragCodeAt addr bs)
instance sepPersistent_ptsTo_discarded (addr : BitVec 64) (bs : List (BitVec 8)) :
    SepPersistent (ptsTo addr .discarded bs) :=
  sepPersistent_of_coreId (f := X86.World.fragPtsTo addr .discard bs)
instance sepPersistent_fsBaseOwnAt_discarded (base : BitVec 64) :
    SepPersistent (fsBaseOwnAt .discarded base) :=
  sepPersistent_of_coreId (f := X86.World.fragFsBaseAt .discard base)
instance sepPersistent_cpuOwn (c : CpuProfile) :
    SepPersistent (cpuOwn c) :=
  sepPersistent_of_coreId (f := X86.World.fragCpu c)
theorem cpuOwn_agree (c1 c2 : CpuProfile) : (cpuOwn c1 ∗ cpuOwn c2) ⊢ ⌜c1 = c2⌝ := by
  unseal_sep; rw [cpuOwn_toU, cpuOwn_toU]; exact X86.World.own_cpu_agree
instance sepPersistent_mxcsrCtrlOwn (ctrl : BitVec 32) :
    SepPersistent (mxcsrCtrlOwn ctrl) :=
  sepPersistent_of_coreId (f := X86.World.fragMxcsrCtrl ctrl)
theorem mxcsrCtrlOwn_agree (c1 c2 : BitVec 32) : (mxcsrCtrlOwn c1 ∗ mxcsrCtrlOwn c2) ⊢ ⌜c1 = c2⌝ := by
  unseal_sep; rw [mxcsrCtrlOwn_toU, mxcsrCtrlOwn_toU]; exact X86.World.own_mxcsrCtrl_agree
instance sepPersistent_fsOwn_discarded (entries : AsmCore.FsPath → Option AsmCore.FsEntry) :
    SepPersistent (fsOwn .discarded entries) :=
  sepPersistent_of_coreId (f := X86.World.fragFsEntries .discard entries)
instance sepPersistent_anonRange (addr : BitVec 64) (len : Nat) :
    SepPersistent (anonRange addr len) :=
  sepPersistent_of_coreId (f := X86.World.ofLinux (AtomSep.LinuxMemFrag.fragAnonRange addr len))
instance sepPersistent_fdOwn_discarded (fd : BitVec 64) (desc : AsmCore.FdEntry) :
    SepPersistent (fdOwn fd .discarded desc) :=
  sepPersistent_of_coreId (f := X86.World.ofLinux (AtomSep.LinuxMemFrag.fragFdOwn fd .discard desc))

/-! ## 4b. Authoritative `Nat → Option (List (BitVec 8))` Ghost-Map Interface -/

/-- Ghost allocation identifier. -/
abbrev GName : Type := Nat
private opaque ownGhostSep_seal :
    { f : (s : AtomSep.GhostSchemaRaw) → GName → AtomSep.GhostSlotCMRA s → SepProp //
      f = fun s γ x => SepProp.ofU (X86.World.ownGhostSlot s γ x) } :=
  ⟨fun s γ x => SepProp.ofU (X86.World.ownGhostSlot s γ x), rfl⟩
private def ownGhostSep (s : AtomSep.GhostSchemaRaw) (γ : GName)
    (x : AtomSep.GhostSlotCMRA s) : SepProp := ownGhostSep_seal.1 s γ x
@[simp] private theorem ownGhostSep_toU (s : AtomSep.GhostSchemaRaw) (γ : GName)
    (x : AtomSep.GhostSlotCMRA s) :
    (ownGhostSep s γ x).toU = X86.World.ownGhostSlot s γ x := by
  have hu : ownGhostSep s γ x = SepProp.ofU (X86.World.ownGhostSlot s γ x) :=
    congrFun (congrFun (congrFun ownGhostSep_seal.2 s) γ) x
  rw [hu, SepProp.toU_ofU]
private theorem ownGhostSep_op (s : AtomSep.GhostSchemaRaw) (γ : GName)
    (x y : AtomSep.GhostSlotCMRA s) :
    ownGhostSep s γ (x • y) = (ownGhostSep s γ x ∗ ownGhostSep s γ y) :=
  sepProp_eq_of_raw (X86.World.ownGhostSlot_op s γ x y)
private theorem ownGhostSep_validN_zero {s : AtomSep.GhostSchemaRaw} {γ : GName}
    {x : AtomSep.GhostSlotCMRA s} : ownGhostSep s γ x ⊢ ⌜✓{0} x⌝ := by
  rw [Entails_unseal, ownGhostSep_toU, pure_toU]; exact X86.World.ownGhostSlot_validN_zero
private theorem ownGhostSep_bupd_update {s : AtomSep.GhostSchemaRaw} {γ : GName}
    {x y : AtomSep.GhostSlotCMRA s} (h : x ~~> y) :
    ownGhostSep s γ x ⊢ |==> ownGhostSep s γ y := by
  rw [Entails_unseal, bupd_toU, ownGhostSep_toU, ownGhostSep_toU]
  exact X86.World.ownGhostSlot_bupd_update h
/-- Authoritative ghost map `Nat → Option (List (BitVec 8))` at ghost name `γ`. -/
def ghostNatMapAuth (γ : GName) (m : Nat → Option (List (BitVec 8))) : SepProp :=
  ownGhostSep .authNatMap γ (Iris.View.Auth (.own 1) ⟨m⟩)
/-- Fractional ghost map entry `k ↦{dq} bs` at ghost name `γ`. -/
def ghostNatMapFrag (γ : GName) (k : Nat) (dq : Dfrac) (bs : List (BitVec 8)) : SepProp :=
  ownGhostSep .authNatMap γ (Iris.View.Frag (Iris.GenMap.singleton k (dfracToIris dq, Iris.toAgree ⟨bs⟩)))
instance sepPersistent_ghostNatMapFrag_discarded (γ : GName) (k : Nat) (bs : List (BitVec 8)) :
    SepPersistent (ghostNatMapFrag γ k .discarded bs) where
  persistent := by
    have hfrag : Iris.ORA.CoreId
        (Iris.View.Frag (Iris.GenMap.singleton k ((.discard : Iris.DFrac), Iris.toAgree (AtomSep.DiscreteVal.mk bs))) :
          Iris.View AtomSep.NatMapViewRel) := by
      refine ⟨congrArg Option.some (congrArg Iris.View.Frag ?_)⟩
      apply Iris.GenMap.ext; funext k'
      change ((Iris.GenMap.singleton k ((.discard : Iris.DFrac), Iris.toAgree (AtomSep.DiscreteVal.mk bs))).car k').bind
        Iris.ORA.pcore = _
      by_cases hk : k' = k
      · subst hk; rw [Iris.GenMap.singleton_map_in]; rfl
      · rw [Iris.GenMap.singleton_map_none hk]; rfl
    rw [Entails_unseal, pers_toU, ghostNatMapFrag, ownGhostSep_toU, dfracToIris_discarded]
    exact (X86.World.ownGhostSlot_persistent (s := .authNatMap) (γ := γ) (hx := hfrag)).persistent
theorem ghostNatMap_alloc_empty : emp ⊢ |==> ∃ₛ γ, ghostNatMapAuth γ (fun _ => none) := by
  rw [Entails_unseal, emp_toU, bupd_toU, sepExists_toU]
  simpa only [ghostNatMapAuth, ownGhostSep_toU] using
    X86.World.ownGhostSlot_alloc .authNatMap (Iris.View.Auth (.own 1) ⟨fun _ => none⟩)
      AtomSep.natMap_auth_empty_valid
theorem ghostNatMap_insert {γ : GName} {m : Nat → Option (List (BitVec 8))} {k : Nat}
    (bs : List (BitVec 8)) (hfresh : m k = none) :
    ghostNatMapAuth γ m ⊢
      |==> (ghostNatMapAuth γ (fun k' => if k' = k then some bs else m k') ∗
            ghostNatMapFrag γ k .full bs) := by
  unfold ghostNatMapAuth ghostNatMapFrag
  rw [dfracToIris_full, ← ownGhostSep_op]
  exact ownGhostSep_bupd_update (AtomSep.natMap_insert_update m k bs hfresh)
theorem ghostNatMap_update {γ : GName} {m : Nat → Option (List (BitVec 8))} {k : Nat}
    (bs bs' : List (BitVec 8)) :
    (ghostNatMapAuth γ m ∗ ghostNatMapFrag γ k .full bs) ⊢
      |==> (ghostNatMapAuth γ (fun k' => if k' = k then some bs' else m k') ∗
            ghostNatMapFrag γ k .full bs') := by
  unfold ghostNatMapAuth ghostNatMapFrag
  rw [dfracToIris_full, ← ownGhostSep_op, ← ownGhostSep_op]
  exact ownGhostSep_bupd_update (AtomSep.natMap_update_key m k bs bs')
theorem ghostNatMap_lookup {γ : GName} {m : Nat → Option (List (BitVec 8))} {k : Nat}
    {dq : Dfrac} {bs : List (BitVec 8)} :
    (ghostNatMapAuth γ m ∗ ghostNatMapFrag γ k dq bs) ⊢ ⌜m k = some bs⌝ := by
  unfold ghostNatMapAuth ghostNatMapFrag
  rw [← ownGhostSep_op]
  exact Entails.trans ownGhostSep_validN_zero (pure_elim fun hv => pure_intro (AtomSep.natMap_lookup_validN_zero hv))
theorem ghostNatMapFrag_persist (γ : GName) (k : Nat) (dq : Dfrac) (bs : List (BitVec 8)) :
    ghostNatMapFrag γ k dq bs ⊢ |==> ghostNatMapFrag γ k .discarded bs :=
  ownGhostSep_bupd_update (AtomSep.natMap_frag_persist_update k (dfracToIris dq) bs)
theorem ghostNatMapFrag_split_own (γ : GName) (k : Nat) (q1 q2 : Qp) (bs : List (BitVec 8)) :
    ghostNatMapFrag γ k (.own (q1 + q2)) bs =
      (ghostNatMapFrag γ k (.own q1) bs ∗ ghostNatMapFrag γ k (.own q2) bs) := by
  unfold ghostNatMapFrag
  rw [← ownGhostSep_op]
  apply congrArg (ownGhostSep .authNatMap γ); apply congrArg Iris.View.Frag
  rw [Iris.GenMap.singleton_map_op]
  exact congrArg (Iris.GenMap.singleton k)
    (Prod.ext (by simp [dfracToIris, qpToIris_add]; rfl)
      (Iris.Agree.idemp (x := Iris.toAgree (AtomSep.DiscreteVal.mk bs))).symm)
/-- Bundled authoritative `Nat → Option (List (BitVec 8))` ghost-map operations over `X86.SepProp`. -/
structure GhostNatMapOps where
  GName : Type
  auth : GName → (Nat → Option (List (BitVec 8))) → SepProp
  frag : GName → Nat → Dfrac → List (BitVec 8) → SepProp
  alloc_empty : emp ⊢ |==> ∃ₛ γ, auth γ (fun _ => none)
  insert : ∀ {γ : GName} {m : Nat → Option (List (BitVec 8))} {k : Nat} (bs : List (BitVec 8)),
    m k = none →
    auth γ m ⊢ |==> (auth γ (fun k' => if k' = k then some bs else m k') ∗ frag γ k .full bs)
  update : ∀ {γ : GName} {m : Nat → Option (List (BitVec 8))} {k : Nat} (bs bs' : List (BitVec 8)),
    (auth γ m ∗ frag γ k .full bs) ⊢
      |==> (auth γ (fun k' => if k' = k then some bs' else m k') ∗ frag γ k .full bs')
  lookup : ∀ {γ : GName} {m : Nat → Option (List (BitVec 8))} {k : Nat}
    {dq : Dfrac} {bs : List (BitVec 8)},
    (auth γ m ∗ frag γ k dq bs) ⊢ ⌜m k = some bs⌝
/-- Canonical `GhostNatMapOps` instance backed by `X86WorldUR`'s `GhostUR` component. -/
@[expose] def ghostNatMapOps : GhostNatMapOps where
  GName := GName
  auth := ghostNatMapAuth
  frag := ghostNatMapFrag
  alloc_empty := ghostNatMap_alloc_empty
  insert := fun bs h => ghostNatMap_insert bs h
  update := ghostNatMap_update
  lookup := ghostNatMap_lookup

/-! ## 5. Byte-Slice Algebra, VA Bounds, & Disjointness -/

@[simp] theorem ptsTo_nil (addr : BitVec 64) (q : Dfrac) : ptsTo addr q [] = emp := by
  unfold ptsTo; rw [X86.World.fragPtsTo_nil, ownFragSep_unit]
theorem ptsTo_append {addr : BitVec 64} {q : Dfrac} {bs1 bs2 : List (BitVec 8)}
    (hlen : bs1.length + bs2.length ≤ 2 ^ 64) :
    ptsTo addr q (bs1 ++ bs2) =
      (ptsTo addr q bs1 ∗ ptsTo (addr + BitVec.ofNat 64 bs1.length) q bs2) := by
  unfold ptsTo
  rw [X86.World.fragPtsTo_append hlen, ownFragSep_op]
theorem ptsTo_split {addr : BitVec 64} {q : Dfrac} {bs : List (BitVec 8)} {k : Nat}
    (hk : k ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    ptsTo addr q bs =
      (ptsTo addr q (bs.take k) ∗ ptsTo (addr + BitVec.ofNat 64 k) q (bs.drop k)) := by
  have h1 : bs = bs.take k ++ bs.drop k := (List.take_append_drop k bs).symm
  have htk : (bs.take k).length = k := List.length_take_of_le hk
  have hsum : (bs.take k).length + (bs.drop k).length ≤ 2 ^ 64 := by
    rw [← List.length_append, List.take_append_drop]; exact hlen
  conv => lhs; rw [h1]
  rw [ptsTo_append hsum, htk]
local macro "unseal_frag" : tactic =>
  `(tactic| simp +zetaDelta only [Entails_unseal, emp_toU, pure_toU, sepConj_toU, sepImp_toU,
    sepAnd_toU, sepOr_toU, sepExists_toU, sepForall_toU, pers_toU, bupd_toU, SepProp.toU_ofU,
    dfracToIris_full, dfracToIris_discarded, ownFragSep_toU, regsOwn_toU, fsBaseOwnAt_toU, fsBaseOwn_toU,
    gsBaseOwn_toU, cpuOwn_toU, mxcsrCtrlOwn_toU, ptsTo_toU, ptsToUninit_toU, codeAt_toU,
    stdinOwn_toU, stdoutOwn_toU, stderrOwn_toU, fsOwn_toU, brkOwn_toU, fdOwn_toU,
    protNoneRange_toU, ptsToLazyFree_toU, anonRange_toU, mappedPageTok_toU, mappedPageRange_toU, brkUnmapped_toU, physMemOwn_toU,
    vaSlotsAt_toU, vmaTokenAt_toU, fdCredit_toU, sigActionsOwn_toU, sigAltStackOwn_toU,
    sigMaskOwn_toU, sigPendingOwn_toU] at *)
theorem fsBaseOwnAt_frac_add (q1 q2 : Qp) (base : BitVec 64) :
    fsBaseOwnAt (.own (q1 + q2)) base = (fsBaseOwnAt (.own q1) base ∗ fsBaseOwnAt (.own q2) base) := by
  unfold fsBaseOwnAt dfracToIris; dsimp only
  rw [qpToIris_add, X86.World.fragFsBaseAt_add_frac, ownFragSep_op]
theorem fsBaseOwnAt_persist (q : Qp) (base : BitVec 64) :
    fsBaseOwnAt (.own q) base ⊢ |==> fsBaseOwnAt .discarded base := by
  unseal_frag; exact X86.World.own_fsBase_persist (qpToIris q) base
theorem fsBaseOwn_persist (base : BitVec 64) :
    fsBaseOwn base ⊢ |==> fsBaseOwnAt .discarded base :=
  fsBaseOwnAt_persist Qp.full base
theorem fsBaseOwnAt_agree {q1 q2 : Dfrac} {v1 v2 : BitVec 64} :
    (fsBaseOwnAt q1 v1 ∗ fsBaseOwnAt q2 v2) ⊢ ⌜v1 = v2⌝ := by
  unseal_frag; exact X86.World.own_fsBase_agree
theorem ptsTo_frac_add (addr : BitVec 64) (q1 q2 : Qp) (bs : List (BitVec 8)) :
    ptsTo addr (.own (q1 + q2)) bs = (ptsTo addr (.own q1) bs ∗ ptsTo addr (.own q2) bs) := by
  unfold ptsTo dfracToIris; dsimp only
  rw [qpToIris_add, X86.World.fragPtsTo_add_frac, ownFragSep_op]
theorem ptsTo_persist (addr : BitVec 64) (q : Qp) (bs : List (BitVec 8)) :
    ptsTo addr (.own q) bs ⊢ |==> ptsTo addr .discarded bs := by
  unseal_frag; exact X86.World.own_ptsTo_persist addr (qpToIris q) bs
theorem ptsTo_to_uninit (addr : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo addr .full bs ⊢ |==> ptsToUninit addr bs.length := by
  unseal_frag; exact X86.World.own_ptsTo_to_uninit addr bs
theorem ptsTo_length_le (addr : BitVec 64) (q : Dfrac) (bs : List (BitVec 8)) :
    ptsTo addr q bs ⊢ ⌜bs.length ≤ 2 ^ 64⌝ := by
  unseal_frag; exact X86.World.own_ptsTo_length_le addr (dfracToIris q) bs
theorem ptsTo_va_bound {addr : BitVec 64} {q : Dfrac} {bs : List (BitVec 8)} (hne : bs ≠ []) :
    ptsTo addr q bs ⊢ ⌜addr.toNat + bs.length ≤ X86_USER_VA_LIMIT.toNat⌝ := by
  unseal_frag; exact X86.World.own_ptsTo_va_bound hne
theorem ptsTo_agree_entails {addr : BitVec 64} {q1 q2 : Dfrac} {bs1 bs2 : List (BitVec 8)} :
    (ptsTo addr q1 bs1 ∗ ptsTo addr q2 bs2) ⊢ ⌜bs1.length = bs2.length → bs1 = bs2⌝ := by
  unseal_frag; exact X86.World.own_ptsTo_agree
@[simp] theorem ptsToUninit_zero (addr : BitVec 64) : ptsToUninit addr 0 = emp := by
  unfold ptsToUninit; rw [X86.World.fragPtsToUninit_zero, ownFragSep_unit]
theorem ptsToUninit_add {addr : BitVec 64} {n m : Nat} (hlen : n + m ≤ 2 ^ 64) :
    ptsToUninit addr (n + m) =
      (ptsToUninit addr n ∗ ptsToUninit (addr + BitVec.ofNat 64 n) m) := by
  unfold ptsToUninit; rw [X86.World.fragPtsToUninit_add hlen, ownFragSep_op]
theorem ptsToUninit_length_le (addr : BitVec 64) (n : Nat) :
    ptsToUninit addr n ⊢ ⌜n ≤ 2 ^ 64⌝ := by
  unseal_frag; exact X86.World.own_ptsToUninit_length_le addr n
theorem ptsToUninit_va_bound {addr : BitVec 64} {n : Nat} (hpos : 0 < n) :
    ptsToUninit addr n ⊢ ⌜addr.toNat + n ≤ X86_USER_VA_LIMIT.toNat⌝ := by
  unseal_frag; exact X86.World.own_ptsToUninit_va_bound hpos
theorem ptsToUninit_disjoint_ptsTo {a1 : BitVec 64} {n : Nat} {a2 : BitVec 64}
    {q : Dfrac} {bs : List (BitVec 8)} :
    (ptsToUninit a1 n ∗ ptsTo a2 q bs) ⊢
      ⌜n = 0 ∨ bs.length = 0 ∨ a1.toNat + n ≤ a2.toNat ∨ a2.toNat + bs.length ≤ a1.toNat⌝ := by
  unseal_frag; exact X86.World.own_ptsToUninit_disjoint_ptsTo
theorem ptsToUninit_disjoint_uninit {a1 : BitVec 64} {n1 : Nat} {a2 : BitVec 64} {n2 : Nat} :
    (ptsToUninit a1 n1 ∗ ptsToUninit a2 n2) ⊢
      ⌜n1 = 0 ∨ n2 = 0 ∨ a1.toNat + n1 ≤ a2.toNat ∨ a2.toNat + n2 ≤ a1.toNat⌝ := by
  unseal_frag; exact X86.World.own_ptsToUninit_disjoint_uninit
@[simp] theorem codeAt_nil (addr : BitVec 64) : codeAt addr [] = emp := by
  unfold codeAt; rw [X86.World.fragCodeAt_nil, ownFragSep_unit]
theorem codeAt_append {addr : BitVec 64} {bs1 bs2 : List (BitVec 8)}
    (hlen : bs1.length + bs2.length ≤ 2 ^ 64) :
    codeAt addr (bs1 ++ bs2) =
      (codeAt addr bs1 ∗ codeAt (addr + BitVec.ofNat 64 bs1.length) bs2) := by
  unfold codeAt; rw [X86.World.fragCodeAt_append hlen, ownFragSep_op]
theorem codeAt_length_le (addr : BitVec 64) (bs : List (BitVec 8)) :
    codeAt addr bs ⊢ ⌜bs.length ≤ 2 ^ 64⌝ := by
  unseal_frag; exact X86.World.own_codeAt_length_le addr bs
private theorem range_split_index {a addr : BitVec 64} {m n : Nat} (h : m + n ≤ 2 ^ 64) :
    ((a - addr).toNat < m + n) ↔
      ((a - addr).toNat < m ∨ ((a - (addr + BitVec.ofNat 64 m)).toNat < n ∧ ¬ (a - addr).toNat < m)) := by
  have hm : m ≤ 2 ^ 64 := by omega
  constructor
  · intro hlt
    by_cases h1 : (a - addr).toNat < m
    · exact Or.inl h1
    · refine Or.inr ⟨?_, h1⟩
      have hsub : a - (addr + BitVec.ofNat 64 m) = (a - addr) - BitVec.ofNat 64 m := by bv_omega
      rw [hsub, BitVec.toNat_sub]
      have hm_lt : m < 2 ^ 64 := by omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm_lt]
      have hge : m ≤ (a - addr).toNat := Nat.le_of_not_lt h1
      have hlt2 : (a - addr).toNat < 2 ^ 64 := (a - addr).isLt
      omega
  · rintro (h1 | ⟨h2, h1⟩)
    · omega
    · have hsub : a - (addr + BitVec.ofNat 64 m) = (a - addr) - BitVec.ofNat 64 m := by bv_omega
      rw [hsub, BitVec.toNat_sub] at h2
      have hm_lt : m < 2 ^ 64 := by omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm_lt] at h2
      have hge : m ≤ (a - addr).toNat := Nat.le_of_not_lt h1
      have hlt2 : (a - addr).toNat < 2 ^ 64 := (a - addr).isLt
      omega
@[simp] theorem protNoneRange_zero (addr : BitVec 64) : protNoneRange addr 0 = emp := by
  have h0 : AtomSep.LinuxMemFrag.fragProtNone addr 0 = {} := rfl
  unfold protNoneRange; rw [h0, X86.World.ofLinux_unit, ownFragSep_unit]
theorem protNoneRange_add {addr : BitVec 64} {m n : Nat} (h : m + n ≤ 2 ^ 64) :
    protNoneRange addr (m + n) =
      (protNoneRange addr m ∗ protNoneRange (addr + BitVec.ofNat 64 m) n) := by
  have hm : m ≤ 2 ^ 64 := by omega
  have hn : n ≤ 2 ^ 64 := by omega
  have hfrag : AtomSep.LinuxMemFrag.fragProtNone addr (m + n) =
      Iris.ORA.op (AtomSep.LinuxMemFrag.fragProtNone addr m)
        (AtomSep.LinuxMemFrag.fragProtNone (addr + BitVec.ofNat 64 m) n) := by
    apply AtomSep.LinuxMemFrag.ext <;> try rfl
    funext a
    change (AtomSep.LinuxMemFrag.fragProtNone addr (m + n)).dataMem a =
      Iris.ORA.op ((AtomSep.LinuxMemFrag.fragProtNone addr m).dataMem a)
        ((AtomSep.LinuxMemFrag.fragProtNone (addr + BitVec.ofNat 64 m) n).dataMem a)
    simp only [AtomSep.LinuxMemFrag.fragProtNone, h, hm, hn, ↓reduceIte]
    by_cases h1 : (a - addr).toNat < m
    · have h12 : (a - addr).toNat < m + n := by omega
      have h2 : ¬ (a - (addr + BitVec.ofNat 64 m)).toNat < n := fun hlt => by
        have hsub : a - (addr + BitVec.ofNat 64 m) = (a - addr) - BitVec.ofNat 64 m := by bv_omega
        rw [hsub, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hlt
        omega
      simp only [h1, h12, h2, ↓reduceIte]; rfl
    · by_cases h2 : (a - (addr + BitVec.ofNat 64 m)).toNat < n
      · have h12 : (a - addr).toNat < m + n := (range_split_index h).mpr (Or.inr ⟨h2, h1⟩)
        simp only [h1, h12, h2, ↓reduceIte]; rfl
      · have h12 : ¬ (a - addr).toNat < m + n := fun hlt => by
          rcases (range_split_index h).mp hlt with h' | ⟨h', _⟩
          · exact h1 h'
          · exact h2 h'
        simp only [h1, h12, h2, ↓reduceIte]; rfl
  unfold protNoneRange; rw [hfrag, X86.World.ofLinux_op, ownFragSep_op]
@[simp] theorem ptsToLazyFree_zero (addr : BitVec 64) : ptsToLazyFree addr 0 = emp := by
  have h0 : AtomSep.LinuxMemFrag.fragLazyFree addr 0 = {} := rfl
  unfold ptsToLazyFree; rw [h0, X86.World.ofLinux_unit, ownFragSep_unit]
theorem ptsToLazyFree_add {addr : BitVec 64} {m n : Nat} (h : m + n ≤ 2 ^ 64) :
    ptsToLazyFree addr (m + n) =
      (ptsToLazyFree addr m ∗ ptsToLazyFree (addr + BitVec.ofNat 64 m) n) := by
  have hm : m ≤ 2 ^ 64 := by omega
  have hn : n ≤ 2 ^ 64 := by omega
  have hfrag : AtomSep.LinuxMemFrag.fragLazyFree addr (m + n) =
      Iris.ORA.op (AtomSep.LinuxMemFrag.fragLazyFree addr m)
        (AtomSep.LinuxMemFrag.fragLazyFree (addr + BitVec.ofNat 64 m) n) := by
    apply AtomSep.LinuxMemFrag.ext <;> try rfl
    funext a
    change (AtomSep.LinuxMemFrag.fragLazyFree addr (m + n)).dataMem a =
      Iris.ORA.op ((AtomSep.LinuxMemFrag.fragLazyFree addr m).dataMem a)
        ((AtomSep.LinuxMemFrag.fragLazyFree (addr + BitVec.ofNat 64 m) n).dataMem a)
    simp only [AtomSep.LinuxMemFrag.fragLazyFree, h, hm, hn, ↓reduceIte]
    by_cases h1 : (a - addr).toNat < m
    · have h12 : (a - addr).toNat < m + n := by omega
      have h2 : ¬ (a - (addr + BitVec.ofNat 64 m)).toNat < n := fun hlt => by
        have hsub : a - (addr + BitVec.ofNat 64 m) = (a - addr) - BitVec.ofNat 64 m := by bv_omega
        rw [hsub, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hlt
        omega
      simp only [h1, h12, h2, ↓reduceIte]; rfl
    · by_cases h2 : (a - (addr + BitVec.ofNat 64 m)).toNat < n
      · have h12 : (a - addr).toNat < m + n := (range_split_index h).mpr (Or.inr ⟨h2, h1⟩)
        simp only [h1, h12, h2, ↓reduceIte]; rfl
      · have h12 : ¬ (a - addr).toNat < m + n := fun hlt => by
          rcases (range_split_index h).mp hlt with h' | ⟨h', _⟩
          · exact h1 h'
          · exact h2 h'
        simp only [h1, h12, h2, ↓reduceIte]; rfl
  unfold ptsToLazyFree; rw [hfrag, X86.World.ofLinux_op, ownFragSep_op]
@[simp] theorem anonRange_zero (addr : BitVec 64) : anonRange addr 0 = emp := by
  have h0 : AtomSep.LinuxMemFrag.fragAnonRange addr 0 = {} := rfl
  unfold anonRange; rw [h0, X86.World.ofLinux_unit, ownFragSep_unit]
theorem anonRange_add {addr : BitVec 64} {m n : Nat} (h : m + n ≤ 2 ^ 64) :
    anonRange addr (m + n) =
      (anonRange addr m ∗ anonRange (addr + BitVec.ofNat 64 m) n) := by
  have hm : m ≤ 2 ^ 64 := by omega
  have hn : n ≤ 2 ^ 64 := by omega
  have hfrag : AtomSep.LinuxMemFrag.fragAnonRange addr (m + n) =
      Iris.ORA.op (AtomSep.LinuxMemFrag.fragAnonRange addr m)
        (AtomSep.LinuxMemFrag.fragAnonRange (addr + BitVec.ofNat 64 m) n) := by
    apply AtomSep.LinuxMemFrag.ext <;> try rfl
    apply AtomSep.LinuxUR.ext <;> try rfl
    funext a
    change (AtomSep.LinuxMemFrag.fragAnonRange addr (m + n)).os.anonMem a =
      Iris.ORA.op ((AtomSep.LinuxMemFrag.fragAnonRange addr m).os.anonMem a)
        ((AtomSep.LinuxMemFrag.fragAnonRange (addr + BitVec.ofNat 64 m) n).os.anonMem a)
    simp only [AtomSep.LinuxMemFrag.fragAnonRange, h, hm, hn, ↓reduceIte]
    by_cases h1 : (a - addr).toNat < m
    · have h12 : (a - addr).toNat < m + n := by omega
      have h2 : ¬ (a - (addr + BitVec.ofNat 64 m)).toNat < n := fun hlt => by
        have hsub : a - (addr + BitVec.ofNat 64 m) = (a - addr) - BitVec.ofNat 64 m := by bv_omega
        rw [hsub, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hlt
        omega
      simp only [h1, h12, h2, ↓reduceIte]; rfl
    · by_cases h2 : (a - (addr + BitVec.ofNat 64 m)).toNat < n
      · have h12 : (a - addr).toNat < m + n := (range_split_index h).mpr (Or.inr ⟨h2, h1⟩)
        simp only [h1, h12, h2, ↓reduceIte]; rfl
      · have h12 : ¬ (a - addr).toNat < m + n := fun hlt => by
          rcases (range_split_index h).mp hlt with h' | ⟨h', _⟩
          · exact h1 h'
          · exact h2 h'
        simp only [h1, h12, h2, ↓reduceIte]; rfl
  unfold anonRange; rw [hfrag, X86.World.ofLinux_op, ownFragSep_op]
theorem mappedPageTok_excl (p : Nat) :
    (mappedPageTok p ∗ mappedPageTok p) ⊢ ⌜False⌝ := by
  unseal_frag; exact X86.World.own_mappedPageTok_excl p
@[simp] theorem mappedPageRange_zero (basePage : Nat) :
    mappedPageRange basePage 0 = emp := by
  unfold mappedPageRange
  rw [AtomSep.LinuxMemFrag.fragMappedPageRange_zero, X86.World.ofLinux_unit, ownFragSep_unit]
theorem mappedPageRange_one (basePage : Nat) :
    mappedPageRange basePage 1 = mappedPageTok basePage := by
  unfold mappedPageRange mappedPageTok
  rw [AtomSep.LinuxMemFrag.fragMappedPageRange_one]
theorem mappedPageRange_add (basePage a b : Nat) :
    mappedPageRange basePage (a + b) =
      (mappedPageRange basePage a ∗ mappedPageRange (basePage + a) b) := by
  unfold mappedPageRange
  rw [AtomSep.LinuxMemFrag.fragMappedPageRange_add, X86.World.ofLinux_op, ownFragSep_op]
theorem mappedPageRange_succ (basePage count : Nat) :
    mappedPageRange basePage (count + 1) =
      (mappedPageTok basePage ∗ mappedPageRange (basePage + 1) count) := by
  rw [Nat.add_comm count 1, mappedPageRange_add, mappedPageRange_one]
theorem mappedPageRange_split_bytes {addr : BitVec 64} {n1 n2 : Nat}
    (haddr : addr.toNat % AsmCore.PAGE_SIZE = 0)
    (hn1 : n1 % AsmCore.PAGE_SIZE = 0)
    (hn2 : n2 % AsmCore.PAGE_SIZE = 0)
    (hnowrap : addr.toNat + n1 < 2 ^ 64) :
    mappedPageRange (addr.toNat / AsmCore.PAGE_SIZE) ((n1 + n2) / AsmCore.PAGE_SIZE) =
      (mappedPageRange (addr.toNat / AsmCore.PAGE_SIZE) (n1 / AsmCore.PAGE_SIZE) ∗
       mappedPageRange ((addr + BitVec.ofNat 64 n1).toNat / AsmCore.PAGE_SIZE)
         (n2 / AsmCore.PAGE_SIZE)) := by
  have hpg : AsmCore.PAGE_SIZE = 4096 := rfl
  have hdiv_add : (n1 + n2) / AsmCore.PAGE_SIZE =
      n1 / AsmCore.PAGE_SIZE + n2 / AsmCore.PAGE_SIZE := by
    rw [hpg] at hn1 hn2 ⊢; omega
  have haddr_add : (addr + BitVec.ofNat 64 n1).toNat / AsmCore.PAGE_SIZE =
      addr.toNat / AsmCore.PAGE_SIZE + n1 / AsmCore.PAGE_SIZE := by
    have htoNat : (addr + BitVec.ofNat 64 n1).toNat = addr.toNat + n1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show n1 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt hnowrap]
    rw [htoNat]; rw [hpg] at haddr hn1 ⊢; omega
  rw [hdiv_add, haddr_add, mappedPageRange_add]
@[simp] theorem physMemOwn_zero : physMemOwn 0 = emp := by
  have h0 : AtomSep.LinuxMemFrag.fragPhysMem 0 = {} := rfl
  unfold physMemOwn; rw [h0, X86.World.ofLinux_unit, ownFragSep_unit]
theorem physMemOwn_add (m n : Nat) : physMemOwn (m + n) = (physMemOwn m ∗ physMemOwn n) := by
  have hfrag : AtomSep.LinuxMemFrag.fragPhysMem (m + n) =
      AtomSep.LinuxMemFrag.fragPhysMem m • AtomSep.LinuxMemFrag.fragPhysMem n := rfl
  unfold physMemOwn; rw [hfrag, X86.World.ofLinux_op, ownFragSep_op]
@[simp] theorem vaSlotsAt_zero (g : AtomSep.VaGranularity) : vaSlotsAt g 0 = emp := by
  have h0 : AtomSep.LinuxMemFrag.fragVaSlotsAt g 0 = {} := by
    cases g <;> rfl
  unfold vaSlotsAt; rw [h0, X86.World.ofLinux_unit, ownFragSep_unit]
theorem vaSlotsAt_add (g : AtomSep.VaGranularity) (m n : Nat) :
    vaSlotsAt g (m + n) = (vaSlotsAt g m ∗ vaSlotsAt g n) := by
  have hfrag : AtomSep.LinuxMemFrag.fragVaSlotsAt g (m + n) =
      AtomSep.LinuxMemFrag.fragVaSlotsAt g m • AtomSep.LinuxMemFrag.fragVaSlotsAt g n := by
    cases g <;> rfl
  unfold vaSlotsAt; rw [hfrag, X86.World.ofLinux_op, ownFragSep_op]
@[simp] theorem vaSlots_zero : vaSlots 0 = emp := vaSlotsAt_zero .gib64
theorem vaSlots_add (m n : Nat) : vaSlots (m + n) = (vaSlots m ∗ vaSlots n) := vaSlotsAt_add .gib64 m n
@[simp] theorem vmaTokenAt_zero (g : AtomSep.VaGranularity) (addr : BitVec 64) :
    vmaTokenAt g addr 0 = emp := by
  have h0 : AtomSep.LinuxMemFrag.fragVmaTokenAt g addr 0 = {} := by
    cases g <;> rfl
  unfold vmaTokenAt; rw [h0, X86.World.ofLinux_unit, ownFragSep_unit]
@[simp] theorem vmaToken_zero (addr : BitVec 64) : vmaToken addr 0 = emp := vmaTokenAt_zero .gib64 addr
@[simp] theorem fdCredit_zero : fdCredit 0 = emp := by
  have h0 : AtomSep.LinuxMemFrag.fragFdCredit 0 = {} := rfl
  unfold fdCredit; rw [h0, X86.World.ofLinux_unit, ownFragSep_unit]
theorem fdCredit_add (m n : Nat) : fdCredit (m + n) = (fdCredit m ∗ fdCredit n) := by
  have hfrag : AtomSep.LinuxMemFrag.fragFdCredit (m + n) =
      AtomSep.LinuxMemFrag.fragFdCredit m • AtomSep.LinuxMemFrag.fragFdCredit n := rfl
  unfold fdCredit; rw [hfrag, X86.World.ofLinux_op, ownFragSep_op]

/-! ## 6. Execution Configuration, Sealed `ExecAt`, `Reaches`, & Structural Rules -/

/-- Execution environment configuration bundled for 4-argument `X86.Reaches` compatibility with multi-logic `SepOpsNames` tactics (`sep_rw` / `sep_apply`). `onFault` defaults to `False` so normal proofs rule out architectural exceptions; setting `onFault` enables compositional proofs of faulting instructions (`#DE`, `#GP`). -/
structure RunCfg where
  prog    : X86.Program := X86.Program.pureMem
  onExit  : AsmCore.Process.ProcessOutcome → Prop := fun _ => False
  oom     : X86.State → Prop := fun _ => False
  onFault : String → Prop := fun _ => False
private opaque ExecAt_seal :
    { f : RunCfg → BitVec 64 → SepProp //
      f = fun cfg pc => SepProp.ofU (X86.Model.ExecAtRaw cfg.prog cfg.onExit cfg.oom cfg.onFault pc) } :=
  ⟨fun cfg pc => SepProp.ofU (X86.Model.ExecAtRaw cfg.prog cfg.onExit cfg.oom cfg.onFault pc), rfl⟩
/-- Sealed continuation-passing execution anchor at `pc`. -/
def ExecAt (cfg : RunCfg) (pc : BitVec 64) : SepProp := ExecAt_seal.1 cfg pc
private theorem ExecAt_unseal (cfg : RunCfg) (pc : BitVec 64) :
    ExecAt cfg pc = SepProp.ofU (X86.Model.ExecAtRaw cfg.prog cfg.onExit cfg.oom cfg.onFault pc) :=
  congrFun (congrFun ExecAt_seal.2 cfg) pc
@[simp] private theorem ExecAt_toU (cfg : RunCfg) (pc : BitVec 64) :
    (ExecAt cfg pc).toU = X86.Model.ExecAtRaw cfg.prog cfg.onExit cfg.oom cfg.onFault pc := by
  rw [ExecAt_unseal, SepProp.toU_ofU]
private opaque Reaches_seal :
    { f : RunCfg → BitVec 64 → SepProp → (BitVec 64 → SepProp) → Prop //
      f = fun cfg pc P post =>
        X86.Model.ReachesRaw cfg.prog cfg.onExit cfg.oom cfg.onFault pc P.toU (fun pc' => (post pc').toU) } :=
  ⟨fun cfg pc P post =>
    X86.Model.ReachesRaw cfg.prog cfg.onExit cfg.oom cfg.onFault pc P.toU (fun pc' => (post pc').toU), rfl⟩
/-- Sealed CPS total-correctness Hoare judgment over `X86.SepProp`: starting at `pc` with resources `P`, execution under `cfg.prog` terminates cleanly satisfying `cfg.onExit`, stops on OOM satisfying `cfg.oom`, faults satisfying `cfg.onFault`, or reaches some `pc'` satisfying `post pc'`. -/
def Reaches (cfg : RunCfg) (pc : BitVec 64) (P : SepProp) (post : BitVec 64 → SepProp) : Prop :=
  Reaches_seal.1 cfg pc P post
private theorem Reaches_unseal (cfg : RunCfg) (pc : BitVec 64) (P : SepProp)
    (post : BitVec 64 → SepProp) :
    Reaches cfg pc P post =
      X86.Model.ReachesRaw cfg.prog cfg.onExit cfg.oom cfg.onFault pc P.toU (fun pc' => (post pc').toU) :=
  congrFun (congrFun (congrFun (congrFun Reaches_seal.2 cfg) pc) P) post
local macro "unseal_exec" : tactic =>
  `(tactic| simp +zetaDelta only [Entails_unseal, emp_toU, pure_toU, sepConj_toU, sepImp_toU,
    sepAnd_toU, sepOr_toU, sepExists_toU, sepForall_toU, pers_toU, bupd_toU, SepProp.toU_ofU,
    dfracToIris_full, dfracToIris_discarded, ownFragSep_toU, regsOwn_toU, fsBaseOwnAt_toU, fsBaseOwn_toU,
    gsBaseOwn_toU, cpuOwn_toU, mxcsrCtrlOwn_toU, ptsTo_toU, ptsToUninit_toU, codeAt_toU,
    stdinOwn_toU, stdoutOwn_toU, stderrOwn_toU, fsOwn_toU, brkOwn_toU, fdOwn_toU,
    protNoneRange_toU, ptsToLazyFree_toU, anonRange_toU, mappedPageTok_toU, mappedPageRange_toU, brkUnmapped_toU, physMemOwn_toU,
    vaSlotsAt_toU, vmaTokenAt_toU, fdCredit_toU, sigActionsOwn_toU, sigAltStackOwn_toU,
    sigMaskOwn_toU, sigPendingOwn_toU,
    ExecAt_toU, Reaches_unseal] at *)
namespace ExecAt
theorem bupd {cfg : RunCfg} {pc : BitVec 64} :
    (|==> ExecAt cfg pc) ⊢ ExecAt cfg pc := by
  unseal_exec; exact X86.Model.bupd_execAtRaw
theorem bupd_left {cfg : RunCfg} {pc : BitVec 64} {P Q : SepProp}
    (hupd : P ⊢ |==> Q) (hexec : Q ⊢ ExecAt cfg pc) :
    P ⊢ ExecAt cfg pc :=
  Entails.trans hupd (Entails.trans (bupd_mono hexec) bupd)
theorem mono {cfg : RunCfg} {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → Prop}
    {pc : BitVec 64} (hmono : ∀ out, onExit1 out → onExit2 out) :
    ExecAt { cfg with onExit := onExit1 } pc ⊢ ExecAt { cfg with onExit := onExit2 } pc := by
  unseal_exec; exact X86.Model.execAtRaw_mono hmono
private theorem state_uninit_to_ptsTo_upd (s : X86.State) (addr : BitVec 64) (len : Nat) :
    let bs : List (BitVec 8) :=
      List.ofFn fun i : Fin len => s.mem.read8 (addr + BitVec.ofNat 64 i.val)
    Iris.BI.BIBase.Entails
      (Iris.BI.BIBase.sep (X86.World.StateInterp s) (X86.World.ownFrag (X86.World.fragPtsToUninit addr len)))
      (Iris.BUpd.bupd (Iris.BI.BIBase.sep (X86.World.StateInterp s)
        (X86.World.ownFrag (X86.World.fragPtsTo addr (.own 1) bs)))) := by
  intro bs
  have hbs_len : bs.length = len := List.length_ofFn
  refine X86.World.own_state_frag_update fun frame ⟨hva, hsig, hm⟩ => ?_
  refine ⟨hva, hsig, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, ?_, hm.2.2.2.2.2.2⟩
  have hd := hm.2.2.2.2.2.1
  intro a c hc
  have hlen : len ≤ 2 ^ 64 := Decidable.byContradiction fun hgt => by
    have hfu : (X86.World.fragPtsToUninit addr len).linux.dataMem 0#64 = some Iris.Csum.invalid := by
      simp [X86.World.fragPtsToUninit, X86.World.ofLinux, AtomSep.LinuxMemFrag.fragPtsToUninit, hgt]
    exact hd 0#64 Iris.Csum.invalid (by
      change (X86.World.fragPtsToUninit addr len).linux.dataMem 0#64 • frame.linux.dataMem 0#64 = some Iris.Csum.invalid
      rw [hfu]; cases frame.linux.dataMem 0#64 <;> rfl)
  have hbs64 : bs.length ≤ 2 ^ 64 := by omega
  change (X86.World.fragPtsTo addr (.own 1) bs).linux.dataMem a • frame.linux.dataMem a = some c at hc
  by_cases hidx : (a - addr).toNat < bs.length
  · have hidx_len : (a - addr).toNat < len := by omega
    have hfu : (X86.World.fragPtsToUninit addr len).linux.dataMem a =
        some (Iris.Csum.inl (Iris.Excl.excl ⟨AtomSep.DataExclTag.uninit⟩)) := by
      simp only [X86.World.fragPtsToUninit, X86.World.ofLinux, AtomSep.LinuxMemFrag.fragPtsToUninit,
        hlen, hidx_len, ↓reduceIte]
    have hframe_none : frame.linux.dataMem a = none := by
      cases hfa : frame.linux.dataMem a with
      | none => rfl
      | some cf =>
        have hbad := hd a (Iris.Csum.inl (Iris.Excl.excl ⟨AtomSep.DataExclTag.uninit⟩) • cf) (by
          change (X86.World.fragPtsToUninit addr len).linux.dataMem a • frame.linux.dataMem a = _
          rw [hfu, hfa]; rfl)
        cases cf <;> exact False.elim hbad
    have hun := hd a (Iris.Csum.inl (Iris.Excl.excl ⟨AtomSep.DataExclTag.uninit⟩)) (by
      change (X86.World.fragPtsToUninit addr len).linux.dataMem a • frame.linux.dataMem a = _
      rw [hfu, hframe_none]; rfl)
    obtain ⟨hperm_rw, hnlf⟩ := hun
    have hfp : (X86.World.fragPtsTo addr (.own 1) bs).linux.dataMem a =
        some (Iris.Csum.inr (.own 1, Iris.toAgree ⟨bs[(a - addr).toNat]'hidx⟩)) := by
      simp only [X86.World.fragPtsTo, X86.World.ofLinux, AtomSep.LinuxMemFrag.fragPtsTo,
        hbs64, hidx, ↓reduceIte, ↓reduceDIte]
    rw [hfp, hframe_none] at hc
    change some (Iris.Csum.inr (.own 1, Iris.toAgree ⟨bs[(a - addr).toNat]'hidx⟩)) = some c at hc
    injection hc with hc_eq; subst hc_eq
    have ha_eq : addr + BitVec.ofNat 64 (a - addr).toNat = a := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    have hget : bs[(a - addr).toNat]'hidx = s.mem.read8 a := by
      dsimp only [bs]; rw [List.getElem_ofFn]; dsimp only; rw [ha_eq]
    exact ⟨Iris.DFrac.valid_own_one, bs[(a - addr).toNat]'hidx, rfl, hnlf, hget.symm, hperm_rw⟩
  · have hidx_len : ¬ (a - addr).toNat < len := by omega
    have hfp : (X86.World.fragPtsTo addr (.own 1) bs).linux.dataMem a = none := by
      simp only [X86.World.fragPtsTo, X86.World.ofLinux, AtomSep.LinuxMemFrag.fragPtsTo,
        hbs64, hidx, ↓reduceIte, ↓reduceDIte]
    have hfu : (X86.World.fragPtsToUninit addr len).linux.dataMem a = none := by
      simp only [X86.World.fragPtsToUninit, X86.World.ofLinux, AtomSep.LinuxMemFrag.fragPtsToUninit,
        hlen, hidx_len, ↓reduceIte]
    rw [hfp] at hc
    exact hd a c (by
      change (X86.World.fragPtsToUninit addr len).linux.dataMem a • frame.linux.dataMem a = some c
      rw [hfu]; exact hc)
/-- Materialize `ptsToUninit addr len` into existential `ptsTo addr .full bs` (`bs.length = len`) inside `ExecAt` by reading the concrete state's bytes. -/
theorem materialize_uninit {cfg : RunCfg} {pc : BitVec 64} {P : SepProp}
    (addr : BitVec 64) (len : Nat)
    (h : ∀ bs : List (BitVec 8), bs.length = len → (ptsTo addr .full bs ∗ P) ⊢ ExecAt cfg pc) :
    (ptsToUninit addr len ∗ P) ⊢ ExecAt cfg pc := by
  have hraw : ∀ bs : List (BitVec 8), bs.length = len →
      Iris.BI.BIBase.Entails
        (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragPtsTo addr (.own 1) bs)) P.toU)
        (X86.Model.ExecAtRaw cfg.prog cfg.onExit cfg.oom cfg.onFault pc) := fun bs hbs => by
    have hb := h bs hbs; unseal_exec; exact hb
  unseal_exec
  unfold X86.Model.ExecAtRaw
  refine Iris.BI.forall_intro fun box => Iris.BI.forall_intro fun tr =>
    Iris.BI.forall_intro fun trackEff => Iris.BI.forall_intro fun eff =>
    Iris.BI.forall_intro fun memCap => Iris.BI.forall_intro fun horizon =>
    Iris.BI.forall_intro fun synced => Iris.BI.forall_intro fun s =>
    Iris.BI.wand_intro (Iris.BI.wand_intro ?_)
  let bs : List (BitVec 8) :=
    List.ofFn fun i : Fin len => s.mem.read8 (addr + BitVec.ofNat 64 i.val)
  have hbs_len : bs.length = len := List.length_ofFn
  have hupd := state_uninit_to_ptsTo_upd s addr len
  let ST := X86.World.StopTraceEffInterp box.val tr trackEff eff memCap horizon synced
  have hstep : Iris.BI.BIBase.Entails
      (Iris.BI.BIBase.sep (Iris.BI.BIBase.sep
        (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragPtsToUninit addr len)) P.toU)
        (Iris.BI.BIBase.pure (s.status = .Running ∧ s.rip = pc)))
        (Iris.BI.BIBase.sep (X86.World.StateInterp s) ST))
      (Iris.BI.BIBase.sep
        (Iris.BI.BIBase.sep (X86.World.StateInterp s) (X86.World.ownFrag (X86.World.fragPtsToUninit addr len)))
        (Iris.BI.BIBase.sep (Iris.BI.BIBase.sep P.toU (Iris.BI.BIBase.pure (s.status = .Running ∧ s.rip = pc))) ST)) := by
    have h1 :
        Iris.BI.BIBase.Entails
          (Iris.BI.BIBase.sep (Iris.BI.BIBase.sep
            (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragPtsToUninit addr len)) P.toU)
            (Iris.BI.BIBase.pure (s.status = .Running ∧ s.rip = pc)))
            (Iris.BI.BIBase.sep (X86.World.StateInterp s) ST))
          (Iris.BI.BIBase.sep
            (Iris.BI.BIBase.sep (X86.World.StateInterp s) ST)
            (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragPtsToUninit addr len))
              (Iris.BI.BIBase.sep P.toU (Iris.BI.BIBase.pure (s.status = .Running ∧ s.rip = pc))))) :=
      Iris.BI.sep_comm.mp.trans (Iris.BI.sep_mono_right Iris.BI.sep_assoc.mp)
    refine h1.trans ?_
    refine Iris.BI.sep_assoc.mp.trans ?_
    refine (Iris.BI.sep_mono_right (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono_left Iris.BI.sep_comm.mp) |>.trans Iris.BI.sep_assoc.mp)).trans ?_
    refine Iris.BI.sep_assoc.mpr.trans ?_
    exact Iris.BI.sep_mono_right Iris.BI.sep_comm.mp
  refine hstep.trans ?_
  refine (Iris.BI.sep_mono_left hupd).trans ?_
  refine Iris.BIUpdate.frame_right.trans ?_
  refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
  have hcont := hraw bs hbs_len
  unfold X86.Model.ExecAtRaw at hcont
  have hre : Iris.BI.BIBase.Entails
      (Iris.BI.BIBase.sep
        (Iris.BI.BIBase.sep (X86.World.StateInterp s) (X86.World.ownFrag (X86.World.fragPtsTo addr (.own 1) bs)))
        (Iris.BI.BIBase.sep (Iris.BI.BIBase.sep P.toU (Iris.BI.BIBase.pure (s.status = .Running ∧ s.rip = pc))) ST))
      (Iris.BI.BIBase.sep
        (Iris.BI.BIBase.sep
          (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragPtsTo addr (.own 1) bs)) P.toU)
          (Iris.BI.BIBase.pure (s.status = .Running ∧ s.rip = pc)))
        (Iris.BI.BIBase.sep (X86.World.StateInterp s) ST)) := by
    refine (Iris.BI.sep_mono_right Iris.BI.sep_comm.mp).trans ?_
    refine Iris.BI.sep_assoc.mp.trans ?_
    refine (Iris.BI.sep_mono_right (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono_left Iris.BI.sep_comm.mp) |>.trans Iris.BI.sep_assoc.mp)).trans ?_
    refine Iris.BI.sep_assoc.mpr.trans ?_
    exact (Iris.BI.sep_mono_right Iris.BI.sep_assoc.mpr).trans Iris.BI.sep_comm.mp
  refine hre.trans ?_
  have hs1 := ((((((((hcont.trans (Iris.BI.forall_elim box)).trans (Iris.BI.forall_elim tr)).trans
    (Iris.BI.forall_elim trackEff)).trans (Iris.BI.forall_elim eff)).trans (Iris.BI.forall_elim memCap)).trans
    (Iris.BI.forall_elim horizon)).trans (Iris.BI.forall_elim synced)).trans (Iris.BI.forall_elim s))
  exact (Iris.BI.sep_mono_left (Iris.BI.wand_elim hs1)).trans (Iris.BI.wand_elim .rfl)

end ExecAt
/-- Serialize `(base, bytes)` segments into contiguous 16-byte Linux `struct iovec` entries. -/
@[expose] def encodeIovecs (segs : List (BitVec 64 × List (BitVec 8))) : List (BitVec 8) :=
  segs.flatMap fun p => AsmCore.leBytes64 p.1 ++ AsmCore.leBytes64 (BitVec.ofNat 64 p.2.length)
/-- Concatenated payload bytes across all segments of an `iovec` list. -/
@[expose] def concatIovecBytes (segs : List (BitVec 64 × List (BitVec 8))) : List (BitVec 8) :=
  segs.flatMap Prod.snd
/-- Sealed witness that `Pbufs` owns readable `ptsTo` slices covering every `(addr, bs)` segment in `segs`, each within `X86_USER_VA_LIMIT`. -/
inductive IovecReadable : SepProp → List (BitVec 64 × List (BitVec 8)) → Prop where
  | nil_emp :
      IovecReadable emp []
  | single (addr : BitVec 64) (q : Dfrac) (bs : List (BitVec 8))
      (hva : addr.toNat + bs.length ≤ X86_USER_VA_LIMIT.toNat) :
      IovecReadable (ptsTo addr q bs) [(addr, bs)]
  | cons {P : SepProp} {rest : List (BitVec 64 × List (BitVec 8))}
      (addr : BitVec 64) (q : Dfrac) (bs : List (BitVec 8))
      (hva : addr.toNat + bs.length ≤ X86_USER_VA_LIMIT.toNat)
      (hrest : IovecReadable P rest) :
      IovecReadable (ptsTo addr q bs ∗ P) ((addr, bs) :: rest)
  | append {P1 P2 : SepProp} {s1 s2 : List (BitVec 64 × List (BitVec 8))}
      (h1 : IovecReadable P1 s1)
      (h2 : IovecReadable P2 s2) :
      IovecReadable (P1 ∗ P2) (s1 ++ s2)
  | frame_ptsTo {P : SepProp} {segs : List (BitVec 64 × List (BitVec 8))}
      (addr : BitVec 64) (q : Dfrac) (bs : List (BitVec 8))
      (h : IovecReadable P segs) :
      IovecReadable (ptsTo addr q bs ∗ P) segs
private theorem iovecReadable_to_raw {Pbufs : SepProp} {segs : List (BitVec 64 × List (BitVec 8))}
    (h : IovecReadable Pbufs segs) :
    ∃ fBufs : AtomSep.LinuxMemFrag,
      AtomSep.LinuxIovecReadable X86_USER_VA_LIMIT.toNat fBufs segs ∧
      Pbufs = ownFragSep (X86.World.ofLinux fBufs) := by
  induction h with
  | nil_emp =>
    exact ⟨{}, AtomSep.LinuxIovecReadable.nil _ _, ownFragSep_unit.symm⟩
  | single addr q bs hva =>
    refine ⟨AtomSep.LinuxMemFrag.fragPtsTo addr (dfracToIris q) bs, ?_, rfl⟩
    intro seg hmem
    rw [List.mem_singleton.mp hmem]
    exact ⟨hva, dfracToIris q, {}, by rw [AtomSep.LinuxMemFrag.op_empty]⟩
  | cons addr q bs hva _ ih =>
    obtain ⟨fRest, hraw, rfl⟩ := ih
    refine ⟨AtomSep.LinuxMemFrag.fragPtsTo addr (dfracToIris q) bs • fRest,
      AtomSep.LinuxIovecReadable.cons hva hraw, ?_⟩
    rw [X86.World.ofLinux_op, ownFragSep_op]; rfl
  | append _ _ ih1 ih2 =>
    obtain ⟨f1, hraw1, rfl⟩ := ih1
    obtain ⟨f2, hraw2, rfl⟩ := ih2
    refine ⟨f1 • f2, AtomSep.LinuxIovecReadable.append hraw1 hraw2, ?_⟩
    rw [X86.World.ofLinux_op, ownFragSep_op]
  | frame_ptsTo addr q bs _ ih =>
    obtain ⟨fRest, hraw, rfl⟩ := ih
    refine ⟨AtomSep.LinuxMemFrag.fragPtsTo addr (dfracToIris q) bs • fRest,
      AtomSep.LinuxIovecReadable.frame_left _ hraw, ?_⟩
    rw [X86.World.ofLinux_op, ownFragSep_op]; rfl
/-- Sealed witness that `P` exclusively owns the contiguous region `[addr, addr + size)` made of writable (`ptsTo` / `ptsToUninit` / `ptsToLazyFree`) and `protNoneRange` pieces, returning `refund` bytes of physical-memory budget upon `munmap`. -/
inductive MunmapRegion : SepProp → BitVec 64 → Nat → Nat → Prop where
  | zero (addr : BitVec 64) :
      MunmapRegion emp addr 0 0
  | uninit (addr : BitVec 64) (len : Nat) (hlen : len ≤ 2 ^ 64) :
      MunmapRegion (ptsToUninit addr len) addr len len
  | lazyFree (addr : BitVec 64) (len : Nat) (hlen : len ≤ 2 ^ 64) :
      MunmapRegion (ptsToLazyFree addr len) addr len len
  | protNone (addr : BitVec 64) (len : Nat) (hlen : len ≤ 2 ^ 64) :
      MunmapRegion (protNoneRange addr len) addr len 0
  | ptsTo (addr : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64) :
      MunmapRegion (ptsTo addr .full bs) addr bs.length bs.length
  | sep {P1 P2 : SepProp} {addr : BitVec 64} {n1 n2 r1 r2 : Nat}
      (h1 : MunmapRegion P1 addr n1 r1)
      (h2 : MunmapRegion P2 (addr + BitVec.ofNat 64 n1) n2 r2)
      (hsum : n1 + n2 ≤ 2 ^ 64) :
      MunmapRegion (P1 ∗ P2) addr (n1 + n2) (r1 + r2)
private theorem munmapRegion_to_raw {P : SepProp} {addr : BitVec 64} {size refund : Nat}
    (h : MunmapRegion P addr size refund) :
    ∃ fReg : AtomSep.LinuxMemFrag,
      AtomSep.RawMunmapRegionCore fReg addr size refund ∧
      P = ownFragSep (X86.World.ofLinux fReg) := by
  induction h with
  | zero addr =>
    exact ⟨{}, AtomSep.RawMunmapRegionCore.zero addr, ownFragSep_unit.symm⟩
  | uninit addr len hlen =>
    exact ⟨AtomSep.LinuxMemFrag.fragPtsToUninit addr len,
      AtomSep.RawMunmapRegionCore.uninit addr len hlen, rfl⟩
  | lazyFree addr len hlen =>
    exact ⟨AtomSep.LinuxMemFrag.fragLazyFree addr len,
      AtomSep.RawMunmapRegionCore.lazyFree addr len hlen, rfl⟩
  | protNone addr len hlen =>
    exact ⟨AtomSep.LinuxMemFrag.fragProtNone addr len,
      AtomSep.RawMunmapRegionCore.protNone addr len hlen, rfl⟩
  | ptsTo addr bs hlen =>
    exact ⟨AtomSep.LinuxMemFrag.fragPtsTo addr (.own 1) bs,
      AtomSep.RawMunmapRegionCore.ptsTo addr bs hlen, by
        unfold ptsTo; rw [dfracToIris_full]; rfl⟩
  | sep _ _ hsum ih1 ih2 =>
    obtain ⟨f1, hraw1, rfl⟩ := ih1
    obtain ⟨f2, hraw2, rfl⟩ := ih2
    refine ⟨f1 • f2, AtomSep.RawMunmapRegionCore.sep hraw1 hraw2 hsum, ?_⟩
    rw [X86.World.ofLinux_op, ownFragSep_op]
namespace Reaches
theorem iff_execAt {cfg : RunCfg} {pc : BitVec 64} {P : SepProp} {post : BitVec 64 → SepProp} :
    Reaches cfg pc P post ↔ ((P ∗ ∀ₛ pc', post pc' -∗ ExecAt cfg pc') ⊢ ExecAt cfg pc) := by
  unseal_exec; unfold X86.Model.ReachesRaw
  exact ⟨Iris.BI.wand_elim, Iris.BI.wand_intro⟩
theorem refl (cfg : RunCfg) (pc : BitVec 64) (P : SepProp) :
    Reaches cfg pc P (fun pc' => ⌜pc' = pc⌝ ∗ P) := by
  unseal_exec; exact X86.Model.ReachesRaw.refl cfg.prog cfg.onExit cfg.oom cfg.onFault pc P.toU
theorem conseq {cfg : RunCfg} {pc : BitVec 64} {P P' : SepProp} {post post' : BitVec 64 → SepProp}
    (hpre : P ⊢ P') (hpost : ∀ pc', post' pc' ⊢ post pc') (h : Reaches cfg pc P' post') :
    Reaches cfg pc P post := by
  unseal_exec; exact X86.Model.ReachesRaw.conseq hpre hpost h
theorem mono_pre {cfg : RunCfg} {pc : BitVec 64} {P P' : SepProp} {post : BitVec 64 → SepProp}
    (hpre : P ⊢ P') (h : Reaches cfg pc P' post) : Reaches cfg pc P post :=
  conseq hpre (fun _ => Entails.rfl) h
theorem mono_post {cfg : RunCfg} {pc : BitVec 64} {P : SepProp} {post post' : BitVec 64 → SepProp}
    (hpost : ∀ pc', post' pc' ⊢ post pc') (h : Reaches cfg pc P post') : Reaches cfg pc P post :=
  conseq Entails.rfl hpost h
theorem trans {cfg : RunCfg} {pc : BitVec 64} {P : SepProp} {mid post : BitVec 64 → SepProp}
    (h1 : Reaches cfg pc P mid) (h2 : ∀ pc1, Reaches cfg pc1 (mid pc1) post) :
    Reaches cfg pc P post := by
  unseal_exec; exact X86.Model.ReachesRaw.trans h1 h2
theorem frame {cfg : RunCfg} {pc : BitVec 64} {P : SepProp} {post : BitVec 64 → SepProp}
    (R : SepProp) (h : Reaches cfg pc P post) :
    Reaches cfg pc (P ∗ R) (fun pc' => post pc' ∗ R) := by
  unseal_exec; exact X86.Model.ReachesRaw.frame R.toU h
theorem bupd_left {cfg : RunCfg} {pc : BitVec 64} {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hupd : P ⊢ |==> Q) (h : Reaches cfg pc Q post) : Reaches cfg pc P post := by
  unseal_exec; exact X86.Model.ReachesRaw.bupd_left hupd h
theorem bupd_post {cfg : RunCfg} {pc : BitVec 64} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches cfg pc P (fun pc' => |==> post pc')) : Reaches cfg pc P post := by
  unseal_exec; exact X86.Model.ReachesRaw.bupd_post h
theorem pure_left {cfg : RunCfg} {pc : BitVec 64} {φ : Prop} {P : SepProp}
    {post : BitVec 64 → SepProp} (h : φ → Reaches cfg pc P post) :
    Reaches cfg pc (⌜φ⌝ ∗ P) post := by
  unseal_exec; exact X86.Model.ReachesRaw.pure_left h
theorem exists_left {α : Sort _} {cfg : RunCfg} {pc : BitVec 64}
    {Φ : α → SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ x, Reaches cfg pc (Φ x) post) : Reaches cfg pc (∃ₛ x, Φ x) post := by
  unseal_exec; exact X86.Model.ReachesRaw.exists_left h
theorem false_left {cfg : RunCfg} {pc : BitVec 64} {post : BitVec 64 → SepProp} :
    Reaches cfg pc ⌜False⌝ post := by
  unseal_exec; exact X86.Model.ReachesRaw.false_left
theorem materialize_uninit {cfg : RunCfg} {pc : BitVec 64} {P : SepProp}
    {post : BitVec 64 → SepProp} (addr : BitVec 64) (len : Nat)
    (h : ∀ bs : List (BitVec 8), bs.length = len → Reaches cfg pc (ptsTo addr .full bs ∗ P) post) :
    Reaches cfg pc (ptsToUninit addr len ∗ P) post := by
  rw [iff_execAt, sepConj_assoc]
  refine ExecAt.materialize_uninit addr len fun bs hbs => ?_
  rw [← sepConj_assoc]
  exact iff_execAt.mp (h bs hbs)
theorem ptsToUninit_to_ptsTo {cfg : RunCfg} {pc : BitVec 64} {P : SepProp}
    {post : BitVec 64 → SepProp} (addr : BitVec 64) (len : Nat)
    (h : ∀ bs : List (BitVec 8), bs.length = len → Reaches cfg pc (ptsTo addr .full bs ∗ P) post) :
    Reaches cfg pc (ptsToUninit addr len ∗ P) post :=
  materialize_uninit addr len h

/-! ## 7. Primitive CPU, Fault, & `SYSCALL` Single-Step Rules -/

theorem step_pure {cfg : RunCfg} {pc nextPc : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {rb rb' : X86Regs} {ug : BitVec 16} {uf : RFlagsMask}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧ res.state.mem = s.mem ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = nextPc⌝ ∗
        ∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ regsOwn rbFinal) := by
  unseal_exec; exact X86.Model.step_pure_raw hext hpos hle15 hdec heval hdet hnoHi32
theorem step_pure_agree {cfg : RunCfg} {pc nextPc : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {rb rb' : X86Regs} {ug : BitVec 16} {uf : RFlagsMask}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧
      res.state.mem = s.mem ∧ res.state.fsBase = s.fsBase ∧
      res.state.gsBase = s.gsBase ∧ res.state.os = s.os ∧
      (∀ s', res.Agrees s' → X86Regs.agreeExcept ug uf rb' (X86Regs.ofState s')))
    (hdet : inst.isNondetHw = false := by rfl) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = nextPc⌝ ∗
        ∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ regsOwn rbFinal) := by
  unseal_exec; exact X86.Model.step_pure_agree_raw hext hpos hle15 hdec heval hdet
theorem step_pure_det {cfg : RunCfg} {pc nextPc : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {rb rb' : X86Regs}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧ res.state.mem = s.mem ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = 0#16 ∧ res.undefFlags = RFlagsMask.none)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ regsOwn rb') := by
  unseal_exec; exact X86.Model.step_pure_det_raw hext hpos hle15 hdec heval hdet hnoHi32
/-- Single-step rule for register-only / branching instructions whose evaluation depends on `s.cpu`. -/
theorem step_pure_cpu {cfg : RunCfg} {pc nextPc : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {rb rb' : X86Regs} {c : CpuProfile} {ug : BitVec 16} {uf : RFlagsMask}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb → s.cpu = c →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧ res.state.mem = s.mem ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ cpuOwn c)
      (fun pc' => ⌜pc' = nextPc⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ regsOwn rbFinal) ∗
        cpuOwn c) := by
  unseal_exec; exact X86.Model.step_pure_cpu_raw hext hpos hle15 hdec heval hdet hnoHi32
/-- Single-step rule for enabled hardware-nondeterministic instructions (`CPUID`, `XGETBV`, `RDRAND`,
    `RDSEED`, `RDTSC`, `RDTSCP`) stepping via `Step.exec_nondet` (`NondetHwStep`). -/
theorem step_nondet_hw {cfg : RunCfg} {pc nextPc : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {rb : X86Regs} {c : CpuProfile} {Ppost : X86Regs → Prop}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hnondet : inst.isNondetHw = true := by rfl)
    (hstep : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb → s.cpu = c →
      (∃ s', X86.NondetHwStep inst bs.length s s') ∧
      ∀ s', X86.NondetHwStep inst bs.length s s' →
        s'.rip = nextPc ∧ Ppost (X86Regs.ofState s')) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ cpuOwn c)
      (fun pc' => ⌜pc' = nextPc⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜Ppost rbFinal⌝ ∗ regsOwn rbFinal) ∗
        cpuOwn c) := by
  unseal_exec; exact X86.Model.step_nondet_hw_raw hext hpos hle15 hdec hnondet hstep
/-- Single-step rule for architecturally faulting instructions (e.g., 128/64 `div` `#DE` on zero divisor or quotient overflow, or unaligned 128-bit `movaps`/`movdqa` `#GP`). -/
theorem step_fault {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {rb : X86Regs} {msg : String} {post : BitVec 64 → SepProp}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (h_not_svc : inst ≠ .syscall)
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      (X86.execInstPure inst bs.length s).state.status = .Exception msg)
    (hfault : cfg.onFault msg) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb) post := by
  unseal_exec; exact X86.Model.step_fault_raw hext hpos hle15 hdec h_not_svc heval hfault
/-- Single-step rule for memory-reading architecturally faulting instructions (e.g., `div [rdi]` when `[rdi] = 0`). -/
theorem step_mem_fault {cfg : RunCfg} {pc addr : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {rb : X86Regs} {q : Dfrac} {memBs : List (BitVec 8)} {msg : String}
    {post : BitVec 64 → SepProp}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (h_not_svc : inst ≠ .syscall)
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.mem.canRead addr memBs.length = true →
      (∀ (i : Nat) (hi : i < memBs.length), s.mem.read8 (addr + BitVec.ofNat 64 i) = memBs[i]'hi) →
      (X86.execInstPure inst bs.length s).state.status = .Exception msg)
    (hfault : cfg.onFault msg) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsTo addr q memBs) post := by
  unseal_exec; exact X86.Model.step_mem_fault_raw hext hpos hle15 hdec h_not_svc heval hfault
theorem step_mem_read {cfg : RunCfg} {pc nextPc addr : BitVec 64} {bs : List (BitVec 8)}
    {inst : Instr} {rb rb' : X86Regs} {q : Dfrac} {memBs : List (BitVec 8)}
    {ug : BitVec 16} {uf : RFlagsMask}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.mem.canRead addr memBs.length = true →
      (∀ (i : Nat) (hi : i < memBs.length), s.mem.read8 (addr + BitVec.ofNat 64 i) = memBs[i]'hi) →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧ res.state.mem = s.mem ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : isLdmxcsr inst = false := by rfl) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsTo addr q memBs)
      (fun pc' => ⌜pc' = nextPc⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ regsOwn rbFinal) ∗
        ptsTo addr q memBs) := by
  unseal_exec; exact X86.Model.step_mem_read_raw hext hpos hle15 hdec heval hdet hnoHi32 ((isLdmxcsr_eq_model inst).symm.trans hnoLdmxcsr)
theorem step_mem_write_ptsTo {cfg : RunCfg} {pc nextPc addr : BitVec 64} {bs : List (BitVec 8)}
    {inst : Instr} {rb rb' : X86Regs} {bsOld bsNew : List (BitVec 8)}
    {ug : BitVec 16} {uf : RFlagsMask}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hlenEq : bsNew.length = bsOld.length)
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.mem.canWrite addr bsNew.length = true →
      s.mem.canRead addr bsOld.length = true →
      (∀ (i : Nat) (hi : i < bsOld.length), s.mem.read8 (addr + BitVec.ofNat 64 i) = bsOld[i]'hi) →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧
      (∀ a, res.state.mem.perm a = s.mem.perm a) ∧
      (∀ a, res.state.mem.isAnon a = s.mem.isAnon a) ∧
      (∀ (i : Nat) (hi : i < bsNew.length),
        res.state.mem.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
        res.state.mem.read8 (addr + BitVec.ofNat 64 i) = bsNew[i]'hi) ∧
      (∀ a, ¬ (a - addr).toNat < bsNew.length → res.state.mem.cells a = s.mem.cells a) ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : isLdmxcsr inst = false := by rfl) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsTo addr .full bsOld)
      (fun pc' => ⌜pc' = nextPc⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ regsOwn rbFinal) ∗
        ptsTo addr .full bsNew) := by
  unseal_exec; exact X86.Model.step_mem_write_ptsTo_raw hext hpos hle15 hdec hlenEq heval hdet hnoHi32 ((isLdmxcsr_eq_model inst).symm.trans hnoLdmxcsr)
theorem step_mem_write_uninit {cfg : RunCfg} {pc nextPc addr : BitVec 64} {bs : List (BitVec 8)}
    {inst : Instr} {rb rb' : X86Regs} {bsNew : List (BitVec 8)}
    {ug : BitVec 16} {uf : RFlagsMask}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.mem.canWrite addr bsNew.length = true →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧
      (∀ a, res.state.mem.perm a = s.mem.perm a) ∧
      (∀ a, res.state.mem.isAnon a = s.mem.isAnon a) ∧
      (∀ (i : Nat) (hi : i < bsNew.length),
        res.state.mem.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
        res.state.mem.read8 (addr + BitVec.ofNat 64 i) = bsNew[i]'hi) ∧
      (∀ a, ¬ (a - addr).toNat < bsNew.length → res.state.mem.cells a = s.mem.cells a) ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : isLdmxcsr inst = false := by rfl) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsToUninit addr bsNew.length)
      (fun pc' => ⌜pc' = nextPc⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ regsOwn rbFinal) ∗
        ptsTo addr .full bsNew) := by
  unseal_exec; exact X86.Model.step_mem_write_uninit_raw hext hpos hle15 hdec heval hdet hnoHi32 ((isLdmxcsr_eq_model inst).symm.trans hnoLdmxcsr)
theorem step_mem_read_write_uninit {cfg : RunCfg} {pc nextPc readAddr writeAddr : BitVec 64}
    {bs : List (BitVec 8)} {inst : Instr} {rb rb' : X86Regs}
    {q : Dfrac} {readBs bsNew : List (BitVec 8)} {ug : BitVec 16} {uf : RFlagsMask}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.mem.canRead readAddr readBs.length = true →
      (∀ (i : Nat) (hi : i < readBs.length), s.mem.read8 (readAddr + BitVec.ofNat 64 i) = readBs[i]'hi) →
      s.mem.canWrite writeAddr bsNew.length = true →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧
      (∀ a, res.state.mem.perm a = s.mem.perm a) ∧
      (∀ a, res.state.mem.isAnon a = s.mem.isAnon a) ∧
      (∀ (i : Nat) (hi : i < bsNew.length),
        res.state.mem.isLazyFree (writeAddr + BitVec.ofNat 64 i) = false ∧
        res.state.mem.read8 (writeAddr + BitVec.ofNat 64 i) = bsNew[i]'hi) ∧
      (∀ a, ¬ (a - writeAddr).toNat < bsNew.length → res.state.mem.cells a = s.mem.cells a) ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : isLdmxcsr inst = false := by rfl) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsTo readAddr q readBs ∗ ptsToUninit writeAddr bsNew.length)
      (fun pc' => ⌜pc' = nextPc⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ regsOwn rbFinal) ∗
        ptsTo readAddr q readBs ∗ ptsTo writeAddr .full bsNew) := by
  unseal_exec; exact X86.Model.step_mem_read_write_uninit_raw hext hpos hle15 hdec heval hdet hnoHi32 ((isLdmxcsr_eq_model inst).symm.trans hnoLdmxcsr)
theorem step_mem_read_write_ptsTo {cfg : RunCfg} {pc nextPc readAddr writeAddr : BitVec 64}
    {bs : List (BitVec 8)} {inst : Instr} {rb rb' : X86Regs}
    {q : Dfrac} {readBs bsOld bsNew : List (BitVec 8)} {ug : BitVec 16} {uf : RFlagsMask}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hlenEq : bsNew.length = bsOld.length)
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.mem.canRead readAddr readBs.length = true →
      (∀ (i : Nat) (hi : i < readBs.length), s.mem.read8 (readAddr + BitVec.ofNat 64 i) = readBs[i]'hi) →
      s.mem.canRead writeAddr bsOld.length = true →
      s.mem.canWrite writeAddr bsOld.length = true →
      (∀ (i : Nat) (hi : i < bsOld.length), s.mem.read8 (writeAddr + BitVec.ofNat 64 i) = bsOld[i]'hi) →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧
      (∀ a, res.state.mem.perm a = s.mem.perm a) ∧
      (∀ a, res.state.mem.isAnon a = s.mem.isAnon a) ∧
      (∀ (i : Nat) (hi : i < bsNew.length),
        res.state.mem.isLazyFree (writeAddr + BitVec.ofNat 64 i) = false ∧
        res.state.mem.read8 (writeAddr + BitVec.ofNat 64 i) = bsNew[i]'hi) ∧
      (∀ a, ¬ (a - writeAddr).toNat < bsNew.length → res.state.mem.cells a = s.mem.cells a) ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : isLdmxcsr inst = false := by rfl) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ ptsTo readAddr q readBs ∗ ptsTo writeAddr .full bsOld)
      (fun pc' => ⌜pc' = nextPc⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ regsOwn rbFinal) ∗
        ptsTo readAddr q readBs ∗ ptsTo writeAddr .full bsNew) := by
  unseal_exec
  exact X86.Model.step_mem_read_write_ptsTo_raw hext hpos hle15 hdec hlenEq
    (fun s h1 h2 h3 h4 h5 hcw hcr h8 => heval s h1 h2 h3 h4 h5 hcr (hlenEq ▸ hcw) h8) hdet hnoHi32 ((isLdmxcsr_eq_model inst).symm.trans hnoLdmxcsr)
theorem step_fs_read {cfg : RunCfg} {pc nextPc addr fsVal : BitVec 64} {bs : List (BitVec 8)}
    {inst : Instr} {rb rb' : X86Regs} {dqFs q : Dfrac} {memBs : List (BitVec 8)}
    {ug : BitVec 16} {uf : RFlagsMask}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb → s.fsBase = fsVal →
      s.mem.canRead addr memBs.length = true →
      (∀ (i : Nat) (hi : i < memBs.length), s.mem.read8 (addr + BitVec.ofNat 64 i) = memBs[i]'hi) →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧ res.state.mem = s.mem ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : isLdmxcsr inst = false := by rfl) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ fsBaseOwnAt dqFs fsVal ∗ ptsTo addr q memBs)
      (fun pc' => ⌜pc' = nextPc⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ regsOwn rbFinal) ∗
        fsBaseOwnAt dqFs fsVal ∗ ptsTo addr q memBs) := by
  unseal_exec; exact X86.Model.step_fs_read_raw hext hpos hle15 hdec heval hdet hnoHi32 ((isLdmxcsr_eq_model inst).symm.trans hnoLdmxcsr)
theorem step_fs_write_ptsTo {cfg : RunCfg} {pc nextPc addr fsVal : BitVec 64} {bs : List (BitVec 8)}
    {inst : Instr} {rb rb' : X86Regs} {dqFs : Dfrac} {bsOld bsNew : List (BitVec 8)}
    {ug : BitVec 16} {uf : RFlagsMask}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hlenEq : bsNew.length = bsOld.length)
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb → s.fsBase = fsVal →
      s.mem.canRead addr bsOld.length = true →
      s.mem.canWrite addr bsOld.length = true →
      (∀ (i : Nat) (hi : i < bsOld.length), s.mem.read8 (addr + BitVec.ofNat 64 i) = bsOld[i]'hi) →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧
      (∀ a, res.state.mem.perm a = s.mem.perm a) ∧
      (∀ a, res.state.mem.isAnon a = s.mem.isAnon a) ∧
      (∀ (i : Nat) (hi : i < bsNew.length),
        res.state.mem.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
        res.state.mem.read8 (addr + BitVec.ofNat 64 i) = bsNew[i]'hi) ∧
      (∀ a, ¬ (a - addr).toNat < bsNew.length → res.state.mem.cells a = s.mem.cells a) ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : isLdmxcsr inst = false := by rfl) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ fsBaseOwnAt dqFs fsVal ∗ ptsTo addr .full bsOld)
      (fun pc' => ⌜pc' = nextPc⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ regsOwn rbFinal) ∗
        fsBaseOwnAt dqFs fsVal ∗ ptsTo addr .full bsNew) := by
  unseal_exec; exact X86.Model.step_fs_write_ptsTo_raw hext hpos hle15 hdec hlenEq heval hdet hnoHi32 ((isLdmxcsr_eq_model inst).symm.trans hnoLdmxcsr)
theorem step_fs_write_uninit {cfg : RunCfg} {pc nextPc addr fsVal : BitVec 64} {bs : List (BitVec 8)}
    {inst : Instr} {rb rb' : X86Regs} {dqFs : Dfrac} {bsNew : List (BitVec 8)}
    {ug : BitVec 16} {uf : RFlagsMask}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb → s.fsBase = fsVal →
      s.mem.canWrite addr bsNew.length = true →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧
      (∀ a, res.state.mem.perm a = s.mem.perm a) ∧
      (∀ a, res.state.mem.isAnon a = s.mem.isAnon a) ∧
      (∀ (i : Nat) (hi : i < bsNew.length),
        res.state.mem.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
        res.state.mem.read8 (addr + BitVec.ofNat 64 i) = bsNew[i]'hi) ∧
      (∀ a, ¬ (a - addr).toNat < bsNew.length → res.state.mem.cells a = s.mem.cells a) ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : isLdmxcsr inst = false := by rfl) :
    Reaches cfg pc (codeAt pc bs ∗ regsOwn rb ∗ fsBaseOwnAt dqFs fsVal ∗ ptsToUninit addr bsNew.length)
      (fun pc' => ⌜pc' = nextPc⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ regsOwn rbFinal) ∗
        fsBaseOwnAt dqFs fsVal ∗ ptsTo addr .full bsNew) := by
  unseal_exec; exact X86.Model.step_fs_write_uninit_raw hext hpos hle15 hdec heval hdet hnoHi32 ((isLdmxcsr_eq_model inst).symm.trans hnoLdmxcsr)
/-- Two-byte x86-64 `SYSCALL` opcode (`0F 05`). -/
@[expose] def syscallBytes : List (BitVec 8) := [0x0F#8, 0x05#8]
/-- Architectural register bank after a normal returning x86-64 `SYSCALL` (`SYSRETQ`) with
    kernel-clobbered `rcx := rcx'` and `r11 := r11'`, and return value `rax := ret`. -/
@[expose] def afterSyscallRegs (rb : X86Regs) (rcx' r11' ret : BitVec 64) : X86Regs :=
  { rb with regs := ((rb.regs.set .rcx rcx').set .r11 r11').set .rax ret }
/-- Register ownership after a normal returning x86-64 `SYSCALL`, existentially quantifying over
    the Linux-clobbered `rcx` and `r11` values while setting `rax := ret`. -/
abbrev afterSyscallRegsOwn (rb : X86Regs) (ret : BitVec 64) : SepProp :=
  ∃ₛ rcx' r11' : BitVec 64, regsOwn (afterSyscallRegs rb rcx' r11' ret)
/-- General `SYSCALL` (`0F 05`) step rule nondeterministically havocing `rcx` and `r11` and setting return value `rax := ret` for any hook-free `cfg.prog`. -/
theorem step_syscall {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs} {ret : BitVec 64}
    (hext : cfg.prog.externAt? pc = none)
    (hsvc : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      ∀ sRaw : X86.State, cfg.prog.svc (X86.syscallPreState 2 s) sRaw ↔
        sRaw = X86.applySyscallResult (X86.syscallPreState 2 s) (AsmCore.SyscallResult.retVal s.mem s.os ret)) :
    Reaches cfg pc (codeAt pc syscallBytes ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ afterSyscallRegsOwn rb ret) := by
  unseal_exec
  exact X86.Model.step_syscall_regs_only_prog hext hsvc
private theorem reachesRaw_of_syscallStep
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs} {fExtra : X86.World.X86MachineFrag}
    {post : BitVec 64 → Iris.UPred X86.World.X86WorldUR}
    (hstep : X86.Model.SyscallStepObligation onExit oom onFault pc rb fExtra post) :
    X86.Model.ReachesRaw X86.Program.pureMem onExit oom onFault pc
      (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragCodeAt pc X86.Model.syscallBytes))
        (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragRegs rb)) (X86.World.ownFrag fExtra)))
      post := by
  rw [← X86.World.ownFrag_op]
  refine X86.Model.step_svc_raw_general (prog := X86.Program.pureMem) (bs := X86.Model.syscallBytes)
    rfl (by decide) (by decide) X86.Model.decode_syscallBytes
    fun s hrun hrip hrel => ?_
  have hrf : X86.World.X86MachineRel s (X86.World.fragRegs rb) :=
    X86.World.x86MachineRel_mono_left
      (X86.World.x86MachineRel_mono_left (by rw [Iris.ORA.comm] at hrel; exact hrel.2.2))
  exact hstep s hrun hrip hrf.1 hrel
private theorem reachesRaw_of_syscallStep_empty
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs} {ret : BitVec 64}
    (hstep : X86.Model.SyscallStepObligation onExit oom onFault pc rb (X86.World.ofLinux {})
      (fun pc' => Iris.BI.BIBase.sep (Iris.BI.BIBase.pure (pc' = pc + 2#64))
        (Iris.BI.BIBase.sep
          (X86.Model.ownFragAfterSyscall rb ret)
          (X86.World.ownFrag (X86.World.ofLinux {}))))) :
    X86.Model.ReachesRaw X86.Program.pureMem onExit oom onFault pc
      (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragCodeAt pc X86.Model.syscallBytes))
        (X86.World.ownFrag (X86.World.fragRegs rb)))
      (fun pc' => Iris.BI.BIBase.sep (Iris.BI.BIBase.pure (pc' = pc + 2#64))
        (X86.Model.ownFragAfterSyscall rb ret)) := by
  have h := reachesRaw_of_syscallStep hstep
  simp only [X86.World.ofLinux_unit, X86.World.ownFrag_unit] at h
  unfold X86.Model.ReachesRaw at h ⊢
  exact (Iris.BI.sep_mono_right Iris.BI.sep_emp.mpr).trans
    (h.trans (Iris.BI.wand_mono (Iris.BI.forall_mono fun _ =>
      Iris.BI.wand_mono (Iris.BI.sep_mono_right Iris.BI.sep_emp.mp) .rfl) .rfl))
private theorem sep_ofLinux (a b : AtomSep.LinuxMemFrag) :
    Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.ofLinux a))
      (X86.World.ownFrag (X86.World.ofLinux b)) =
    X86.World.ownFrag (X86.World.ofLinux (a • b)) := by
  rw [← X86.World.ownFrag_op, ← X86.World.ofLinux_op]
set_option hygiene false in
local macro "prep_sys_goal" : tactic =>
  `(tactic| (
    unseal_exec
    simp only [X86.Model.syscallBytes, syscallBytes, X86.Model.afterSyscallRegs, afterSyscallRegs,
      AtomSep.encodeIovecs, encodeIovecs, AtomSep.concatIovecBytes, concatIovecBytes,
      ← X86.World.ofLinux_fragPtsTo, ← X86.World.ofLinux_fragPtsToUninit,
      ← X86.World.ofLinux_fragStdout, ← X86.World.ofLinux_fragStderr,
      ← X86.World.ofLinux_fragStdin, ← X86.World.ofLinux_fragFsEntries,
      sep_ofLinux]))
section
variable {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop} {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs}
theorem step_syscall_exit {outBs errBs : List (BitVec 8)}
    {qFs : Dfrac} {entries : AsmCore.FsPath → Option AsmCore.FsEntry} {post : BitVec 64 → SepProp}
    (hnr : rb.regs.get .rax = __NR_exit) (hexit : ∀ fs : AsmCore.FsState, fs.entries = entries →
    onExit { exitCode := rb.regs.get .rdi &&& 0xff#64, signal := none, stdout := outBs, stderr := errBs, fs := fs }) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ stdoutOwn outBs ∗ stderrOwn errBs ∗ fsOwn qFs entries) post := by
  prep_sys_goal; exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep hnr (fun _ _ h => X86.Model.syscall_standard_exit h) (AtomSep.linuxStep_exit (post := fun _ _ => False) hexit) (fun _ _ hf => False.elim hf)
theorem step_syscall_exit_group {outBs errBs : List (BitVec 8)} {qFs : Dfrac}
    {entries : AsmCore.FsPath → Option AsmCore.FsEntry} {post : BitVec 64 → SepProp} (hnr : rb.regs.get .rax = __NR_exit_group)
    (hexit : ∀ fs : AsmCore.FsState, fs.entries = entries →
      onExit { exitCode := rb.regs.get .rdi &&& 0xff#64, signal := none, stdout := outBs, stderr := errBs, fs := fs }) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ stdoutOwn outBs ∗ stderrOwn errBs ∗ fsOwn qFs entries) post := by
  prep_sys_goal; exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep hnr (fun _ _ h => X86.Model.syscall_standard_exit_group h) (AtomSep.linuxStep_exit (post := fun _ _ => False) hexit) (fun _ _ hf => False.elim hf)
theorem step_syscall_write_stdout {q : Dfrac} {bufBs oldOut : List (BitVec 8)} (hnr : rb.regs.get .rax = __NR_write)
    (hfd : (rb.regs.get .rdi).truncate 32 = 1#32) (hcnt : (rb.regs.get .rdx).toNat = bufBs.length)
    (hmax : bufBs.length ≤ AsmCore.MAX_RW_COUNT) (hva : (rb.regs.get .rsi).toNat + bufBs.length ≤ X86_USER_VA_LIMIT.toNat) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ ptsTo (rb.regs.get .rsi) q bufBs ∗ stdoutOwn oldOut) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb (BitVec.ofNat 64 bufBs.length) ∗
    ptsTo (rb.regs.get .rsi) q bufBs ∗ stdoutOwn (oldOut ++ bufBs)) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_write h) (AtomSep.linuxStep_write_stdout hfd hcnt hmax (fun _ => by change (rb.regs.get .rsi).toNat ≤ X86_USER_VA_LIMIT.toNat; omega))
theorem step_syscall_write_stdout_clamped {q : Dfrac} {bufBs oldOut : List (BitVec 8)} (hnr : rb.regs.get .rax = __NR_write)
    (hfd : (rb.regs.get .rdi).truncate 32 = 1#32) (hcnt : (rb.regs.get .rdx).toNat = bufBs.length)
    (hzero : bufBs = [] → (rb.regs.get .rsi).toNat ≤ X86_USER_VA_LIMIT.toNat) :
    let n := min bufBs.length AsmCore.MAX_RW_COUNT
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ ptsTo (rb.regs.get .rsi) q bufBs ∗ stdoutOwn oldOut) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb (BitVec.ofNat 64 n) ∗
    ptsTo (rb.regs.get .rsi) q bufBs ∗ stdoutOwn (oldOut ++ bufBs.take n)) := by
  intro n; prep_sys_goal
  exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr
    (fun _ _ h => X86.Model.syscall_standard_write h)
    (AtomSep.linuxStep_write_stdout_clamped hfd hcnt (fun h => by
      change (rb.regs.get .rsi).toNat ≤ X86_USER_VA_LIMIT.toNat; exact hzero h))
theorem step_syscall_write_stderr {q : Dfrac} {bufBs oldErr : List (BitVec 8)} (hnr : rb.regs.get .rax = __NR_write)
    (hfd : (rb.regs.get .rdi).truncate 32 = 2#32) (hcnt : (rb.regs.get .rdx).toNat = bufBs.length)
    (hmax : bufBs.length ≤ AsmCore.MAX_RW_COUNT) (hva : (rb.regs.get .rsi).toNat + bufBs.length ≤ X86_USER_VA_LIMIT.toNat) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ ptsTo (rb.regs.get .rsi) q bufBs ∗ stderrOwn oldErr) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb (BitVec.ofNat 64 bufBs.length) ∗
    ptsTo (rb.regs.get .rsi) q bufBs ∗ stderrOwn (oldErr ++ bufBs)) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_write h) (AtomSep.linuxStep_write_stderr hfd hcnt hmax (fun _ => by change (rb.regs.get .rsi).toNat ≤ X86_USER_VA_LIMIT.toNat; omega))
/-- `read(0, buf, bufLen)` (`__NR_read = 0`, `fd = 0`) into an uninitialized writable buffer `ptsToUninit (rb.regs.get .rsi) bufLen`. Reads `chunk := rem.take bufLen` bytes, initializes the written prefix, leaves the remaining tail uninitialized, advances `stdinOwn`, and returns `chunk.length` in `rax`. Handles `rem = []` (EOF) uniformly (`chunk = []`, `rax = 0`). -/
theorem step_syscall_read_stdin_uninit {bufLen : Nat} {rem : List (BitVec 8)} (hnr : rb.regs.get .rax = __NR_read)
    (hfd : (rb.regs.get .rdi).truncate 32 = 0#32) (hcnt : (rb.regs.get .rdx).toNat = bufLen)
    (hmax : bufLen ≤ AsmCore.MAX_RW_COUNT) (hva : (rb.regs.get .rsi).toNat + bufLen ≤ X86_USER_VA_LIMIT.toNat) :
    let chunk := rem.take bufLen
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ ptsToUninit (rb.regs.get .rsi) bufLen ∗ stdinOwn rem) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb (BitVec.ofNat 64 chunk.length) ∗ ptsTo (rb.regs.get .rsi) .full chunk ∗
    ptsToUninit (rb.regs.get .rsi + BitVec.ofNat 64 chunk.length) (bufLen - chunk.length) ∗ stdinOwn (rem.drop chunk.length)) := by
  intro chunk
  prep_sys_goal
  exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_read h)
    (X86.Model.linuxSyscallStep_execReadRel_of_stdin_right hfd (AtomSep.linuxStep_read_stdin hfd hcnt hmax (fun _ => by change (rb.regs.get .rsi).toNat ≤ X86_USER_VA_LIMIT.toNat; omega)))
/-- Clamped `read(0, buf, bufLen)` into `ptsToUninit (rb.regs.get .rsi) bufLen`, clamping count to `AsmCore.MAX_RW_COUNT`. -/
theorem step_syscall_read_stdin_uninit_clamped {bufLen : Nat} {rem : List (BitVec 8)}
    (hnr : rb.regs.get .rax = __NR_read) (hfd : (rb.regs.get .rdi).truncate 32 = 0#32)
    (hcnt : (rb.regs.get .rdx).toNat = bufLen)
    (hzero : bufLen = 0 → (rb.regs.get .rsi).toNat ≤ X86_USER_VA_LIMIT.toNat) :
    let chunk := rem.take (min bufLen AsmCore.MAX_RW_COUNT)
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ ptsToUninit (rb.regs.get .rsi) bufLen ∗ stdinOwn rem) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb (BitVec.ofNat 64 chunk.length) ∗ ptsTo (rb.regs.get .rsi) .full chunk ∗
    ptsToUninit (rb.regs.get .rsi + BitVec.ofNat 64 chunk.length) (bufLen - chunk.length) ∗ stdinOwn (rem.drop chunk.length)) := by
  intro chunk; prep_sys_goal
  exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_read h)
    (X86.Model.linuxSyscallStep_execReadRel_of_stdin_right hfd (AtomSep.linuxStep_read_stdin_clamped hfd hcnt (fun h => by change (rb.regs.get .rsi).toNat ≤ X86_USER_VA_LIMIT.toNat; exact hzero h)))
/-- `read(0, buf, count)` (`__NR_read = 0`, `fd = 0`) into an initialized exclusive writable buffer `ptsTo (rb.regs.get .rsi) .full oldBs` with `count.toNat ≤ oldBs.length`. Overwrites only the `chunk := rem.take (rb.regs.get .rdx).toNat` prefix, preserving `oldBs.drop chunk.length`, advancing `stdinOwn` to `rem.drop chunk.length`, and returning `chunk.length` in `rax`. Handles `rem = []` (EOF) uniformly (`chunk = []`, `rax = 0`, buffer and `stdinOwn []` unchanged). -/
theorem step_syscall_read_stdin {oldBs rem : List (BitVec 8)} (hnr : rb.regs.get .rax = __NR_read)
    (hfd : (rb.regs.get .rdi).truncate 32 = 0#32) (hcnt : (rb.regs.get .rdx).toNat ≤ oldBs.length)
    (hmax : (rb.regs.get .rdx).toNat ≤ AsmCore.MAX_RW_COUNT)
    (hva : (rb.regs.get .rsi).toNat + (rb.regs.get .rdx).toNat ≤ X86_USER_VA_LIMIT.toNat) :
    let chunk := rem.take (rb.regs.get .rdx).toNat
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ ptsTo (rb.regs.get .rsi) .full oldBs ∗ stdinOwn rem) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb (BitVec.ofNat 64 chunk.length) ∗
    ptsTo (rb.regs.get .rsi) .full (chunk ++ oldBs.drop chunk.length) ∗ stdinOwn (rem.drop chunk.length)) := by
  intro chunk
  unseal_exec
  have h := reachesRaw_of_syscallStep <| X86.Model.step_syscall_read_stdin_raw
    (onExit := onExit) (oom := oom) (onFault := onFault) (pc := pc) (rb := rb)
    (oldBs := oldBs) (rem := rem) hnr hfd hcnt hmax hva
  simpa only [X86.World.ownFrag_op, X86.Model.syscallBytes, syscallBytes,
    X86.Model.ownFragAfterSyscall, X86.Model.afterSyscallRegs, afterSyscallRegs] using h
/-- `read(0, buf, count)` (`__NR_read = 0`, `fd = 0`) at `stdin` EOF (`stdinOwn []`): requires no buffer ownership (any buffer is framed), returns `0#64` in `rax`, and preserves `stdinOwn []`. -/
theorem step_syscall_read_stdin_eof (hnr : rb.regs.get .rax = __NR_read) (hfd : (rb.regs.get .rdi).truncate 32 = 0#32)
    (hva : (rb.regs.get .rsi).toNat + (rb.regs.get .rdx).toNat ≤ X86_USER_VA_LIMIT.toNat) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb ∗ stdinOwn [])
    (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ afterSyscallRegsOwn rb 0#64 ∗ stdinOwn []) := by
  unseal_exec
  have h := reachesRaw_of_syscallStep <| X86.Model.step_syscall_read_stdin_eof_raw
    (onExit := onExit) (oom := oom) (onFault := onFault) (pc := pc) (rb := rb) hnr hfd hva
  simpa only [X86.World.ownFrag_op, X86.Model.syscallBytes, syscallBytes,
    X86.Model.ownFragAfterSyscall, X86.Model.afterSyscallRegs, afterSyscallRegs] using h
/-- `arch_prctl(ARCH_SET_FS, newFs)` (`__NR_arch_prctl = 158`, `ARCH_SET_FS = 0x1002`) with a canonical user address `(rb.regs.get .rsi).toNat < X86_USER_VA_LIMIT.toNat`: updates `fsBaseOwn oldFs` to `fsBaseOwn (rb.regs.get .rsi)` and returns `0#64` in `rax`. -/
theorem step_syscall_arch_prctl_set_fs {oldFs : BitVec 64} (hnr : rb.regs.get .rax = __NR_arch_prctl)
    (hcode : (rb.regs.get .rdi).truncate 32 = 0x1002#32) (hva : (rb.regs.get .rsi).toNat < X86_USER_VA_LIMIT.toNat) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb ∗ fsBaseOwn oldFs)
    (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ afterSyscallRegsOwn rb 0#64 ∗ fsBaseOwn (rb.regs.get .rsi)) := by
  unseal_exec
  have h := reachesRaw_of_syscallStep <| X86.Model.step_syscall_arch_prctl_set_fs_raw
    (onExit := onExit) (oom := oom) (onFault := onFault) (pc := pc) (rb := rb)
    (oldFs := oldFs) hnr hcode hva
  simpa only [X86.World.ownFrag_op, X86.Model.syscallBytes, syscallBytes,
    X86.Model.ownFragAfterSyscall, X86.Model.afterSyscallRegs, afterSyscallRegs] using h
/-- `set_tid_address(tidptr)` (`__NR_set_tid_address = 218`): returns `AsmCore.SIM_TID` (`1#64`) in `rax` without modifying memory or OS state. -/
theorem step_syscall_set_tid_address (hnr : rb.regs.get .rax = __NR_set_tid_address) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb AsmCore.SIM_TID) := by
  unseal_exec
  simpa only [X86.Model.syscallBytes, syscallBytes,
    X86.Model.ownFragAfterSyscall, X86.Model.afterSyscallRegs, afterSyscallRegs] using
    X86.Model.step_syscall_set_tid_address_raw (onExit := onExit) (oom := oom)
      (onFault := onFault) (pc := pc) (rb := rb) hnr
/-- `getpid()` (`__NR_getpid = 39`): returns `AsmCore.SIM_TID` (`1#64`) in `rax` without modifying memory or OS state. -/
theorem step_syscall_getpid (hnr : rb.regs.get .rax = __NR_getpid) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb AsmCore.SIM_TID) := by
  unseal_exec
  simpa only [X86.Model.syscallBytes, syscallBytes,
    X86.Model.ownFragAfterSyscall, X86.Model.afterSyscallRegs, afterSyscallRegs] using
    X86.Model.step_syscall_getpid_raw (onExit := onExit) (oom := oom)
      (onFault := onFault) (pc := pc) (rb := rb) hnr
/-- `gettid()` (`__NR_gettid = 186`): returns `AsmCore.SIM_TID` (`1#64`) in `rax` without modifying memory or OS state. -/
theorem step_syscall_gettid (hnr : rb.regs.get .rax = __NR_gettid) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb AsmCore.SIM_TID) := by
  unseal_exec
  simpa only [X86.Model.syscallBytes, syscallBytes,
    X86.Model.ownFragAfterSyscall, X86.Model.afterSyscallRegs, afterSyscallRegs] using
    X86.Model.step_syscall_gettid_raw (onExit := onExit) (oom := oom)
      (onFault := onFault) (pc := pc) (rb := rb) hnr
/-- `futex(uaddr, FUTEX_WAKE_PRIVATE, ...)` (`__NR_futex = 202`) on a 4-byte-aligned user address: returns `0#64` in `rax` without modifying memory or OS state. -/
theorem step_syscall_futex_wake_private (hnr : rb.regs.get .rax = __NR_futex)
    (hop : ((rb.regs.get .rsi).truncate 32 &&& 0xffffff7f#32) = AsmCore.FUTEX_WAKE)
    (hpriv : ((rb.regs.get .rsi).truncate 32 &&& AsmCore.FUTEX_PRIVATE_FLAG) ≠ 0#32) (halign : (rb.regs.get .rdi).toNat % 4 = 0)
    (hva : (rb.regs.get .rdi).toNat + 4 ≤ X86_USER_VA_LIMIT.toNat) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb 0#64) := by
  unseal_exec
  simpa only [X86.Model.syscallBytes, syscallBytes,
    X86.Model.ownFragAfterSyscall, X86.Model.afterSyscallRegs, afterSyscallRegs] using
    X86.Model.step_syscall_futex_wake_private_raw (onExit := onExit) (oom := oom)
      (onFault := onFault) (pc := pc) (rb := rb) hnr hop hpriv halign hva
/-- `brk(addr)` query (`__NR_brk = 12`, `addr = 0` or `addr < brkStart`) with `brkOwn`: returns `curBrk` in `rax` and preserves `brkOwn brkStart curBrk`. -/
theorem step_syscall_brk_query {brkStart curBrk : BitVec 64} (hnr : rb.regs.get .rax = __NR_brk)
    (hq : rb.regs.get .rdi = 0#64 ∨ (rb.regs.get .rdi).ult brkStart = true) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb ∗ brkOwn brkStart curBrk)
    (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ afterSyscallRegsOwn rb curBrk ∗ brkOwn brkStart curBrk) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_brk h) (AtomSep.linuxStep_brk_query X86.World.x86SyscallEnv hq)
/-- `brk(0)` query (`__NR_brk = 12`, `rdi = 0`) without `brkOwn`: returns some `curBrk : BitVec 64` in `rax` without modifying memory or OS state. -/
theorem step_syscall_brk_query_any (hnr : rb.regs.get .rax = __NR_brk) (h0 : rb.regs.get .rdi = 0#64) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    ∃ₛ curBrk : BitVec 64, afterSyscallRegsOwn rb curBrk) := by
  unseal_exec
  simpa only [X86.Model.syscallBytes, syscallBytes,
    X86.Model.ownFragAfterSyscall, X86.Model.afterSyscallRegs, afterSyscallRegs] using
    X86.Model.step_syscall_brk_query_any_raw (onExit := onExit) (oom := oom)
      (onFault := onFault) (pc := pc) (rb := rb) hnr h0
/-- `writev(1, vec, vlen)` (`__NR_writev = 20`, `fd = 1`) on `stdout` over `segs` backed by `IovecReadable Pbufs segs`. -/
theorem step_syscall_writev_stdout {qFd qIov : Dfrac} {desc : AsmCore.FdEntry}
    {outBytes : List (BitVec 8)} {segs : List (BitVec 64 × List (BitVec 8))} {Pbufs : SepProp}
    (hnr : rb.regs.get .rax = __NR_writev) (hfd : (rb.regs.get .rdi).truncate 32 = 1#32)
    (hiovcnt : ((rb.regs.get .rdx).truncate 32).toNat = segs.length) (hmax_iov : segs.length ≤ AsmCore.UIO_MAXIOV)
    (hvec_va : segs ≠ [] → (rb.regs.get .rsi).toNat + 16 * segs.length ≤ X86_USER_VA_LIMIT.toNat)
    (htotal : (concatIovecBytes segs).length ≤ AsmCore.MAX_RW_COUNT) (hbufs : IovecReadable Pbufs segs)
    (hdesc : desc.kind ≠ .localFile ∨ desc.offset + (concatIovecBytes segs).length ≤ AsmCore.MAX_LFS_FILESIZE := by decide) :
    let written := concatIovecBytes segs
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ fdOwn 1#64 qFd desc ∗ stdoutOwn outBytes ∗
    ptsTo (rb.regs.get .rsi) qIov (encodeIovecs segs) ∗ Pbufs) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb (BitVec.ofNat 64 written.length) ∗
    fdOwn 1#64 qFd desc ∗ stdoutOwn (outBytes ++ written) ∗ ptsTo (rb.regs.get .rsi) qIov (encodeIovecs segs) ∗ Pbufs) := by
  intro written
  obtain ⟨fBufs, hraw, rfl⟩ := iovecReadable_to_raw hbufs
  prep_sys_goal
  exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_writev h) (AtomSep.linuxStep_writev_stdout hfd hiovcnt hmax_iov hvec_va htotal hraw hdesc)
/-- `writev(2, vec, vlen)` (`__NR_writev = 20`, `fd = 2`) on `stderr` over `segs` backed by `IovecReadable Pbufs segs`. -/
theorem step_syscall_writev_stderr {qFd qIov : Dfrac} {desc : AsmCore.FdEntry}
    {errBytes : List (BitVec 8)} {segs : List (BitVec 64 × List (BitVec 8))} {Pbufs : SepProp}
    (hnr : rb.regs.get .rax = __NR_writev) (hfd : (rb.regs.get .rdi).truncate 32 = 2#32)
    (hiovcnt : ((rb.regs.get .rdx).truncate 32).toNat = segs.length) (hmax_iov : segs.length ≤ AsmCore.UIO_MAXIOV)
    (hvec_va : segs ≠ [] → (rb.regs.get .rsi).toNat + 16 * segs.length ≤ X86_USER_VA_LIMIT.toNat)
    (htotal : (concatIovecBytes segs).length ≤ AsmCore.MAX_RW_COUNT) (hbufs : IovecReadable Pbufs segs)
    (hdesc : desc.kind ≠ .localFile ∨ desc.offset + (concatIovecBytes segs).length ≤ AsmCore.MAX_LFS_FILESIZE := by decide) :
    let written := concatIovecBytes segs
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ fdOwn 2#64 qFd desc ∗ stderrOwn errBytes ∗
    ptsTo (rb.regs.get .rsi) qIov (encodeIovecs segs) ∗ Pbufs) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb (BitVec.ofNat 64 written.length) ∗
    fdOwn 2#64 qFd desc ∗ stderrOwn (errBytes ++ written) ∗ ptsTo (rb.regs.get .rsi) qIov (encodeIovecs segs) ∗ Pbufs) := by
  intro written
  obtain ⟨fBufs, hraw, rfl⟩ := iovecReadable_to_raw hbufs
  prep_sys_goal
  exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_writev h) (AtomSep.linuxStep_writev_stderr hfd hiovcnt hmax_iov hvec_va htotal hraw hdesc)

/-! ### VM & Heap Syscall Rules (`brk`, `mmap`, `munmap`, `mprotect`, `mremap`, `madvise`) -/

/-- `brk(addr)` (`__NR_brk = 12`) within the already-mapped page (`newPage = oldPage`, `addr ≥ brkStart`): deterministically updates `brkOwn brkStart curBrk` to `brkOwn brkStart addr` and returns `addr`. -/
theorem step_syscall_brk_same_det {brkStart curBrk : BitVec 64} (hnr : rb.regs.get .rax = __NR_brk)
    (hne0 : rb.regs.get .rdi ≠ 0#64) (hge_start : (rb.regs.get .rdi).ult brkStart = false)
    (hsame_pg : AsmCore.pageAlignUp (rb.regs.get .rdi).toNat = AsmCore.pageAlignUp curBrk.toNat) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb ∗ brkOwn brkStart curBrk)
    (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ afterSyscallRegsOwn rb (rb.regs.get .rdi) ∗
    brkOwn brkStart (rb.regs.get .rdi)) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_brk h) (AtomSep.linuxStep_brk_same_det X86.World.x86SyscallEnv hne0 hge_start hsame_pg)

end
/-- `brk(addr)` (`__NR_brk = 12`) growing the heap across pages at VA granularity `g`: either succeeds (charging `physMemOwn growBytes` + `vaSlotsAt g 2` and yielding `brkOwn brkStart addr ∗ ptsToUninit oldPage growBytes ∗ anonRange oldPage growBytes`) or fails cleanly (returning `curBrk` and preserving all preconditions). -/
theorem step_syscall_brk_grow_at (g : AtomSep.VaGranularity)
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs} {brkStart curBrk : BitVec 64} (hnr : rb.regs.get .rax = __NR_brk)
    (hne0 : rb.regs.get .rdi ≠ 0#64) (hge_start : (rb.regs.get .rdi).ult brkStart = false)
    (hnosh : AsmCore.pageAlignUp curBrk.toNat ≤ AsmCore.pageAlignUp (rb.regs.get .rdi).toNat)
    (hgrow_le : AsmCore.pageAlignUp (rb.regs.get .rdi).toNat - AsmCore.pageAlignUp curBrk.toNat ≤ g.maxVmaBytes) :
    let oldPage := AsmCore.pageAlignUp curBrk.toNat
    let newPage := AsmCore.pageAlignUp (rb.regs.get .rdi).toNat
    let growBytes := newPage - oldPage
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb ∗ brkOwn brkStart curBrk ∗
    physMemOwn growBytes ∗ vaSlotsAt g 2) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    ((afterSyscallRegsOwn rb (rb.regs.get .rdi) ∗ brkOwn brkStart (rb.regs.get .rdi) ∗
    ptsToUninit (BitVec.ofNat 64 oldPage) growBytes ∗ anonRange (BitVec.ofNat 64 oldPage) growBytes) ∨ₛ
    (afterSyscallRegsOwn rb curBrk ∗ brkOwn brkStart curBrk ∗ physMemOwn growBytes ∗ vaSlotsAt g 2))) := by
  intro oldPage newPage growBytes
  prep_sys_goal
  refine reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep hnr (fun _ _ h => X86.Model.syscall_standard_brk h)
    (AtomSep.linuxStep_brk_at X86.World.x86SyscallEnv g hne0 hge_start hnosh hgrow_le) ?_
  rintro ret fPost (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact X86.Model.pure_sep_intro_l rfl Iris.BI.or_intro_l
  · exact X86.Model.pure_sep_intro_l rfl Iris.BI.or_intro_r
section
variable {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop} {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs}
/-- `brk(addr)` (`__NR_brk = 12`) growing the heap at default (`64 GiB`) VA granularity. -/
theorem step_syscall_brk_grow {brkStart curBrk : BitVec 64}
    (hnr : rb.regs.get .rax = __NR_brk)
    (hne0 : rb.regs.get .rdi ≠ 0#64)
    (hge_start : (rb.regs.get .rdi).ult brkStart = false)
    (hnosh : AsmCore.pageAlignUp curBrk.toNat ≤ AsmCore.pageAlignUp (rb.regs.get .rdi).toNat)
    (hgrow_le : AsmCore.pageAlignUp (rb.regs.get .rdi).toNat - AsmCore.pageAlignUp curBrk.toNat ≤
      AtomSep.VaGranularity.gib64.maxVmaBytes) :
    let oldPage := AsmCore.pageAlignUp curBrk.toNat
    let newPage := AsmCore.pageAlignUp (rb.regs.get .rdi).toNat
    let growBytes := newPage - oldPage
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
      (codeAt pc syscallBytes ∗ regsOwn rb ∗ brkOwn brkStart curBrk ∗
        physMemOwn growBytes ∗ vaSlots 2)
      (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
        ((afterSyscallRegsOwn rb (rb.regs.get .rdi) ∗
            brkOwn brkStart (rb.regs.get .rdi) ∗
            ptsToUninit (BitVec.ofNat 64 oldPage) growBytes ∗
            anonRange (BitVec.ofNat 64 oldPage) growBytes) ∨ₛ
         (afterSyscallRegsOwn rb curBrk ∗
            brkOwn brkStart curBrk ∗
            physMemOwn growBytes ∗ vaSlots 2))) :=
  step_syscall_brk_grow_at .gib64 hnr hne0 hge_start hnosh hgrow_le
/-- Deterministic `brk(addr)` (`__NR_brk = 12`) growth within a pre-reserved `brkUnmapped lo hi` headroom window: always succeeds and returns zero-filled `ptsTo oldPage .full (replicate growBytes 0)`. -/
theorem step_syscall_brk_grow_zero_det {brkStart curBrk : BitVec 64} {lo hi : Nat} (hnr : rb.regs.get .rax = __NR_brk)
    (hne0 : rb.regs.get .rdi ≠ 0#64) (hge_start : (rb.regs.get .rdi).ult brkStart = false)
    (hlo : lo ≤ AsmCore.pageAlignUp curBrk.toNat)
    (hgrow : AsmCore.pageAlignUp curBrk.toNat < AsmCore.pageAlignUp (rb.regs.get .rdi).toNat)
    (hhi : AsmCore.pageAlignUp (rb.regs.get .rdi).toNat + AsmCore.BRK_GUARD_GAP ≤ hi) :
    let oldPage := AsmCore.pageAlignUp curBrk.toNat
    let newPage := AsmCore.pageAlignUp (rb.regs.get .rdi).toNat
    let growBytes := newPage - oldPage
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb ∗ brkOwn brkStart curBrk ∗
    brkUnmapped lo hi ∗ physMemOwn growBytes) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb (rb.regs.get .rdi) ∗ brkOwn brkStart (rb.regs.get .rdi) ∗ brkUnmapped newPage hi ∗
    ptsTo (BitVec.ofNat 64 oldPage) .full (List.replicate growBytes 0#8) ∗ anonRange (BitVec.ofNat 64 oldPage) growBytes) := by
  intro oldPage newPage growBytes
  prep_sys_goal
  exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_brk h) (AtomSep.linuxStep_brk_grow_zero_det X86.World.x86SyscallEnv hne0 hge_start hlo hgrow hhi)

end
/-- Anonymous `mmap(addr, len, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, fd, 0)` (`__NR_mmap = 9`) at VA granularity `g` (zero physical memory charged; consumes `vaSlotsAt g 2`). -/
theorem step_syscall_mmap_anon_protNone_at (g : AtomSep.VaGranularity)
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs} (hnr : rb.regs.get .rax = __NR_mmap)
    (hlen_pos : 0 < (rb.regs.get .rsi).toNat) (hsize : AsmCore.pageAlignUp (rb.regs.get .rsi).toNat ≤ g.maxVmaBytes)
    (hprot : rb.regs.get .rdx = AsmCore.MMAP_PROT_NONE) (hflags : rb.regs.get .r10 = AsmCore.MMAP_FLAGS_PRIVATE_ANON ∨
    rb.regs.get .r10 = AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK) (hoff0 : rb.regs.get .r9 = 0#64) :
    let size := AsmCore.pageAlignUp (rb.regs.get .rsi).toNat
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb ∗ vaSlotsAt g 2)
    (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ ∃ₛ base : BitVec 64,
    ⌜AsmCore.MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % AsmCore.PAGE_SIZE = 0 ∧ base.toNat + size ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
    afterSyscallRegsOwn rb base ∗ protNoneRange base size ∗ anonRange base size ∗
    mappedPageRange (base.toNat / AsmCore.PAGE_SIZE) (size / AsmCore.PAGE_SIZE)) := by
  intro size
  prep_sys_goal
  refine reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep hnr (fun _ _ h => X86.Model.syscall_standard_mmap h)
    (AtomSep.linuxStep_mmap_anon_protNone_at X86.World.x86SyscallEnv g hlen_pos hsize hprot hflags hoff0) ?_
  rintro ret fPost ⟨hmin, hpg, hlim, rfl⟩
  exact X86.Model.pure_sep_intro_l rfl (X86.Model.bi_exists_intro_pure ret ⟨hmin, hpg, hlim⟩ .rfl)
section
variable {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop} {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs}
/-- Anonymous `mmap` with `PROT_NONE` at default (`64 GiB`) VA granularity. -/
theorem step_syscall_mmap_anon_protNone (hnr : rb.regs.get .rax = __NR_mmap)
    (hlen_pos : 0 < (rb.regs.get .rsi).toNat)
    (hsize : AsmCore.pageAlignUp (rb.regs.get .rsi).toNat ≤ AtomSep.VaGranularity.gib64.maxVmaBytes)
    (hprot : rb.regs.get .rdx = AsmCore.MMAP_PROT_NONE)
    (hflags : rb.regs.get .r10 = AsmCore.MMAP_FLAGS_PRIVATE_ANON ∨
              rb.regs.get .r10 = AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.regs.get .r9 = 0#64) :
    let size := AsmCore.pageAlignUp (rb.regs.get .rsi).toNat
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
      (codeAt pc syscallBytes ∗ regsOwn rb ∗ vaSlots 2)
      (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
        ∃ₛ base : BitVec 64,
          ⌜AsmCore.MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % AsmCore.PAGE_SIZE = 0 ∧
            base.toNat + size ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
          afterSyscallRegsOwn rb base ∗
          protNoneRange base size ∗ anonRange base size ∗
          mappedPageRange (base.toNat / AsmCore.PAGE_SIZE) (size / AsmCore.PAGE_SIZE)) :=
  step_syscall_mmap_anon_protNone_at .gib64 hnr hlen_pos hsize hprot hflags hoff0

end
/-- Anonymous `mmap` with `PROT_NONE` at VA granularity `g`, also returning `vmaTokenAt g base size` for recyclable VA slot refunds upon `munmap`. -/
theorem step_syscall_mmap_anon_protNone_vma_at (g : AtomSep.VaGranularity)
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs} (hnr : rb.regs.get .rax = __NR_mmap)
    (hlen_pos : 0 < (rb.regs.get .rsi).toNat) (hsize : AsmCore.pageAlignUp (rb.regs.get .rsi).toNat ≤ g.maxVmaBytes)
    (hprot : rb.regs.get .rdx = AsmCore.MMAP_PROT_NONE) (hflags : rb.regs.get .r10 = AsmCore.MMAP_FLAGS_PRIVATE_ANON ∨
    rb.regs.get .r10 = AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK) (hoff0 : rb.regs.get .r9 = 0#64) :
    let size := AsmCore.pageAlignUp (rb.regs.get .rsi).toNat
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb ∗ vaSlotsAt g 2)
    (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ ∃ₛ base : BitVec 64,
    ⌜AsmCore.MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % AsmCore.PAGE_SIZE = 0 ∧ base.toNat + size ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
    afterSyscallRegsOwn rb base ∗ protNoneRange base size ∗ anonRange base size ∗
    mappedPageRange (base.toNat / AsmCore.PAGE_SIZE) (size / AsmCore.PAGE_SIZE) ∗ vmaTokenAt g base size) := by
  intro size
  prep_sys_goal
  refine reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep hnr (fun _ _ h => X86.Model.syscall_standard_mmap h)
    (AtomSep.linuxStep_mmap_anon_protNone_vma_at X86.World.x86SyscallEnv g hlen_pos hsize hprot hflags hoff0) ?_
  rintro ret fPost ⟨hmin, hpg, hlim, rfl⟩
  exact X86.Model.pure_sep_intro_l rfl (X86.Model.bi_exists_intro_pure ret ⟨hmin, hpg, hlim⟩ .rfl)
section
variable {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop} {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs}
/-- Anonymous `mmap` with `PROT_NONE` + VMA token at default (`64 GiB`) VA granularity. -/
theorem step_syscall_mmap_anon_protNone_vma (hnr : rb.regs.get .rax = __NR_mmap)
    (hlen_pos : 0 < (rb.regs.get .rsi).toNat)
    (hsize : AsmCore.pageAlignUp (rb.regs.get .rsi).toNat ≤ AtomSep.VaGranularity.gib64.maxVmaBytes)
    (hprot : rb.regs.get .rdx = AsmCore.MMAP_PROT_NONE)
    (hflags : rb.regs.get .r10 = AsmCore.MMAP_FLAGS_PRIVATE_ANON ∨
              rb.regs.get .r10 = AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.regs.get .r9 = 0#64) :
    let size := AsmCore.pageAlignUp (rb.regs.get .rsi).toNat
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
      (codeAt pc syscallBytes ∗ regsOwn rb ∗ vaSlots 2)
      (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
        ∃ₛ base : BitVec 64,
          ⌜AsmCore.MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % AsmCore.PAGE_SIZE = 0 ∧
            base.toNat + size ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
          afterSyscallRegsOwn rb base ∗
          protNoneRange base size ∗ anonRange base size ∗
          mappedPageRange (base.toNat / AsmCore.PAGE_SIZE) (size / AsmCore.PAGE_SIZE) ∗ vmaToken base size) :=
  step_syscall_mmap_anon_protNone_vma_at .gib64 hnr hlen_pos hsize hprot hflags hoff0

end
/-- Anonymous `mmap(addr, len, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, fd, 0)` (`__NR_mmap = 9`) at VA granularity `g`, returning uninitialized writable memory `ptsToUninit`. -/
theorem step_syscall_mmap_anon_at (g : AtomSep.VaGranularity)
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs} (hnr : rb.regs.get .rax = __NR_mmap)
    (hlen_pos : 0 < (rb.regs.get .rsi).toNat) (hsize : AsmCore.pageAlignUp (rb.regs.get .rsi).toNat ≤ g.maxVmaBytes)
    (hprot : rb.regs.get .rdx = AsmCore.MMAP_PROT_RW) (hflags : rb.regs.get .r10 = AsmCore.MMAP_FLAGS_PRIVATE_ANON ∨
    rb.regs.get .r10 = AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK) (hoff0 : rb.regs.get .r9 = 0#64) :
    let size := AsmCore.pageAlignUp (rb.regs.get .rsi).toNat
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb ∗ physMemOwn size ∗ vaSlotsAt g 2)
    (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ ∃ₛ base : BitVec 64,
    ⌜AsmCore.MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % AsmCore.PAGE_SIZE = 0 ∧ base.toNat + size ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
    afterSyscallRegsOwn rb base ∗ ptsToUninit base size ∗ anonRange base size ∗
    mappedPageRange (base.toNat / AsmCore.PAGE_SIZE) (size / AsmCore.PAGE_SIZE)) := by
  intro size
  prep_sys_goal
  refine reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep hnr (fun _ _ h => X86.Model.syscall_standard_mmap h)
    (AtomSep.linuxStep_mmap_anon_rw_at X86.World.x86SyscallEnv g hlen_pos hsize hprot hflags hoff0) ?_
  rintro ret fPost ⟨hmin, hpg, hlim, rfl⟩
  exact X86.Model.pure_sep_intro_l rfl (X86.Model.bi_exists_intro_pure ret ⟨hmin, hpg, hlim⟩ .rfl)
section
variable {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop} {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs}
/-- Anonymous `mmap` with `PROT_READ | PROT_WRITE` (`ptsToUninit`) at default (`64 GiB`) granularity. -/
theorem step_syscall_mmap_anon (hnr : rb.regs.get .rax = __NR_mmap)
    (hlen_pos : 0 < (rb.regs.get .rsi).toNat)
    (hsize : AsmCore.pageAlignUp (rb.regs.get .rsi).toNat ≤ AtomSep.VaGranularity.gib64.maxVmaBytes)
    (hprot : rb.regs.get .rdx = AsmCore.MMAP_PROT_RW)
    (hflags : rb.regs.get .r10 = AsmCore.MMAP_FLAGS_PRIVATE_ANON ∨
              rb.regs.get .r10 = AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.regs.get .r9 = 0#64) :
    let size := AsmCore.pageAlignUp (rb.regs.get .rsi).toNat
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
      (codeAt pc syscallBytes ∗ regsOwn rb ∗ physMemOwn size ∗ vaSlots 2)
      (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
        ∃ₛ base : BitVec 64,
          ⌜AsmCore.MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % AsmCore.PAGE_SIZE = 0 ∧
            base.toNat + size ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
          afterSyscallRegsOwn rb base ∗
          ptsToUninit base size ∗ anonRange base size ∗
          mappedPageRange (base.toNat / AsmCore.PAGE_SIZE) (size / AsmCore.PAGE_SIZE)) :=
  step_syscall_mmap_anon_at .gib64 hnr hlen_pos hsize hprot hflags hoff0

end
/-- Anonymous `mmap` with `PROT_READ | PROT_WRITE` at VA granularity `g`, exposing Linux's zero-filled bytes `ptsTo base .full (List.replicate size 0#8)`. -/
theorem step_syscall_mmap_anon_zero_at (g : AtomSep.VaGranularity)
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs} (hnr : rb.regs.get .rax = __NR_mmap)
    (hlen_pos : 0 < (rb.regs.get .rsi).toNat) (hsize : AsmCore.pageAlignUp (rb.regs.get .rsi).toNat ≤ g.maxVmaBytes)
    (hprot : rb.regs.get .rdx = AsmCore.MMAP_PROT_RW) (hflags : rb.regs.get .r10 = AsmCore.MMAP_FLAGS_PRIVATE_ANON ∨
    rb.regs.get .r10 = AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK) (hoff0 : rb.regs.get .r9 = 0#64) :
    let size := AsmCore.pageAlignUp (rb.regs.get .rsi).toNat
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb ∗ physMemOwn size ∗ vaSlotsAt g 2)
    (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ ∃ₛ base : BitVec 64,
    ⌜AsmCore.MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % AsmCore.PAGE_SIZE = 0 ∧ base.toNat + size ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
    afterSyscallRegsOwn rb base ∗ ptsTo base .full (List.replicate size 0#8) ∗ anonRange base size ∗
    mappedPageRange (base.toNat / AsmCore.PAGE_SIZE) (size / AsmCore.PAGE_SIZE)) := by
  intro size
  prep_sys_goal
  refine reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep hnr (fun _ _ h => X86.Model.syscall_standard_mmap h)
    (AtomSep.linuxStep_mmap_anon_rw_zero_at X86.World.x86SyscallEnv g hlen_pos hsize hprot hflags hoff0) ?_
  rintro ret fPost ⟨hmin, hpg, hlim, rfl⟩
  exact X86.Model.pure_sep_intro_l rfl (X86.Model.bi_exists_intro_pure ret ⟨hmin, hpg, hlim⟩ .rfl)
section
variable {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop} {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs}
/-- Zero-filled anonymous `mmap` (`PROT_READ | PROT_WRITE`) at default (`64 GiB`) granularity. -/
theorem step_syscall_mmap_anon_zero (hnr : rb.regs.get .rax = __NR_mmap)
    (hlen_pos : 0 < (rb.regs.get .rsi).toNat)
    (hsize : AsmCore.pageAlignUp (rb.regs.get .rsi).toNat ≤ AtomSep.VaGranularity.gib64.maxVmaBytes)
    (hprot : rb.regs.get .rdx = AsmCore.MMAP_PROT_RW)
    (hflags : rb.regs.get .r10 = AsmCore.MMAP_FLAGS_PRIVATE_ANON ∨
              rb.regs.get .r10 = AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.regs.get .r9 = 0#64) :
    let size := AsmCore.pageAlignUp (rb.regs.get .rsi).toNat
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
      (codeAt pc syscallBytes ∗ regsOwn rb ∗ physMemOwn size ∗ vaSlots 2)
      (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
        ∃ₛ base : BitVec 64,
          ⌜AsmCore.MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % AsmCore.PAGE_SIZE = 0 ∧
            base.toNat + size ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
          afterSyscallRegsOwn rb base ∗
          ptsTo base .full (List.replicate size 0#8) ∗ anonRange base size ∗
          mappedPageRange (base.toNat / AsmCore.PAGE_SIZE) (size / AsmCore.PAGE_SIZE)) :=
  step_syscall_mmap_anon_zero_at .gib64 hnr hlen_pos hsize hprot hflags hoff0

end
/-- Anonymous `mmap` with `PROT_READ | PROT_WRITE` (`ptsToUninit`) + recyclable `vmaTokenAt g`. -/
theorem step_syscall_mmap_anon_vma_at (g : AtomSep.VaGranularity)
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs} (hnr : rb.regs.get .rax = __NR_mmap)
    (hlen_pos : 0 < (rb.regs.get .rsi).toNat) (hsize : AsmCore.pageAlignUp (rb.regs.get .rsi).toNat ≤ g.maxVmaBytes)
    (hprot : rb.regs.get .rdx = AsmCore.MMAP_PROT_RW) (hflags : rb.regs.get .r10 = AsmCore.MMAP_FLAGS_PRIVATE_ANON ∨
    rb.regs.get .r10 = AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK) (hoff0 : rb.regs.get .r9 = 0#64) :
    let size := AsmCore.pageAlignUp (rb.regs.get .rsi).toNat
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb ∗ physMemOwn size ∗ vaSlotsAt g 2)
    (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ ∃ₛ base : BitVec 64,
    ⌜AsmCore.MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % AsmCore.PAGE_SIZE = 0 ∧ base.toNat + size ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
    afterSyscallRegsOwn rb base ∗ ptsToUninit base size ∗ anonRange base size ∗
    mappedPageRange (base.toNat / AsmCore.PAGE_SIZE) (size / AsmCore.PAGE_SIZE) ∗ vmaTokenAt g base size) := by
  intro size
  prep_sys_goal
  refine reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep hnr (fun _ _ h => X86.Model.syscall_standard_mmap h)
    (AtomSep.linuxStep_mmap_anon_rw_vma_at X86.World.x86SyscallEnv g hlen_pos hsize hprot hflags hoff0) ?_
  rintro ret fPost ⟨hmin, hpg, hlim, rfl⟩
  exact X86.Model.pure_sep_intro_l rfl (X86.Model.bi_exists_intro_pure ret ⟨hmin, hpg, hlim⟩ .rfl)
section
variable {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop} {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs}
/-- Anonymous `mmap` (`PROT_READ | PROT_WRITE`, `ptsToUninit`) + VMA token at default granularity. -/
theorem step_syscall_mmap_anon_vma (hnr : rb.regs.get .rax = __NR_mmap)
    (hlen_pos : 0 < (rb.regs.get .rsi).toNat)
    (hsize : AsmCore.pageAlignUp (rb.regs.get .rsi).toNat ≤ AtomSep.VaGranularity.gib64.maxVmaBytes)
    (hprot : rb.regs.get .rdx = AsmCore.MMAP_PROT_RW)
    (hflags : rb.regs.get .r10 = AsmCore.MMAP_FLAGS_PRIVATE_ANON ∨
              rb.regs.get .r10 = AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.regs.get .r9 = 0#64) :
    let size := AsmCore.pageAlignUp (rb.regs.get .rsi).toNat
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
      (codeAt pc syscallBytes ∗ regsOwn rb ∗ physMemOwn size ∗ vaSlots 2)
      (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
        ∃ₛ base : BitVec 64,
          ⌜AsmCore.MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % AsmCore.PAGE_SIZE = 0 ∧
            base.toNat + size ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
          afterSyscallRegsOwn rb base ∗
          ptsToUninit base size ∗ anonRange base size ∗
          mappedPageRange (base.toNat / AsmCore.PAGE_SIZE) (size / AsmCore.PAGE_SIZE) ∗ vmaToken base size) :=
  step_syscall_mmap_anon_vma_at .gib64 hnr hlen_pos hsize hprot hflags hoff0

end
/-- Zero-filled anonymous `mmap` (`PROT_READ | PROT_WRITE`) + recyclable `vmaTokenAt g`. -/
theorem step_syscall_mmap_anon_zero_vma_at (g : AtomSep.VaGranularity)
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs} (hnr : rb.regs.get .rax = __NR_mmap)
    (hlen_pos : 0 < (rb.regs.get .rsi).toNat) (hsize : AsmCore.pageAlignUp (rb.regs.get .rsi).toNat ≤ g.maxVmaBytes)
    (hprot : rb.regs.get .rdx = AsmCore.MMAP_PROT_RW) (hflags : rb.regs.get .r10 = AsmCore.MMAP_FLAGS_PRIVATE_ANON ∨
    rb.regs.get .r10 = AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK) (hoff0 : rb.regs.get .r9 = 0#64) :
    let size := AsmCore.pageAlignUp (rb.regs.get .rsi).toNat
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb ∗ physMemOwn size ∗ vaSlotsAt g 2)
    (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ ∃ₛ base : BitVec 64,
    ⌜AsmCore.MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % AsmCore.PAGE_SIZE = 0 ∧ base.toNat + size ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
    afterSyscallRegsOwn rb base ∗
    ptsTo base .full (List.replicate size 0#8) ∗ anonRange base size ∗
    mappedPageRange (base.toNat / AsmCore.PAGE_SIZE) (size / AsmCore.PAGE_SIZE) ∗ vmaTokenAt g base size) := by
  intro size
  prep_sys_goal
  refine reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep hnr (fun _ _ h => X86.Model.syscall_standard_mmap h)
    (AtomSep.linuxStep_mmap_anon_rw_zero_vma_at X86.World.x86SyscallEnv g hlen_pos hsize hprot hflags hoff0) ?_
  rintro ret fPost ⟨hmin, hpg, hlim, rfl⟩
  exact X86.Model.pure_sep_intro_l rfl (X86.Model.bi_exists_intro_pure ret ⟨hmin, hpg, hlim⟩ .rfl)
section
variable {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop} {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs}
/-- Zero-filled anonymous `mmap` + VMA token at default (`64 GiB`) granularity. -/
theorem step_syscall_mmap_anon_zero_vma (hnr : rb.regs.get .rax = __NR_mmap)
    (hlen_pos : 0 < (rb.regs.get .rsi).toNat)
    (hsize : AsmCore.pageAlignUp (rb.regs.get .rsi).toNat ≤ AtomSep.VaGranularity.gib64.maxVmaBytes)
    (hprot : rb.regs.get .rdx = AsmCore.MMAP_PROT_RW)
    (hflags : rb.regs.get .r10 = AsmCore.MMAP_FLAGS_PRIVATE_ANON ∨
              rb.regs.get .r10 = AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.regs.get .r9 = 0#64) :
    let size := AsmCore.pageAlignUp (rb.regs.get .rsi).toNat
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
      (codeAt pc syscallBytes ∗ regsOwn rb ∗ physMemOwn size ∗ vaSlots 2)
      (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
        ∃ₛ base : BitVec 64,
          ⌜AsmCore.MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % AsmCore.PAGE_SIZE = 0 ∧
            base.toNat + size ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
          afterSyscallRegsOwn rb base ∗
          ptsTo base .full (List.replicate size 0#8) ∗ anonRange base size ∗
          mappedPageRange (base.toNat / AsmCore.PAGE_SIZE) (size / AsmCore.PAGE_SIZE) ∗ vmaToken base size) :=
  step_syscall_mmap_anon_zero_vma_at .gib64 hnr hlen_pos hsize hprot hflags hoff0
/-- Anonymous `MAP_FIXED` `mmap` (`__NR_mmap = 9`) replacing an owned `MunmapRegion` with `PROT_NONE`, refunding `physMemOwn refund`. -/
theorem step_syscall_mmap_fixed_protNone {Preg : SepProp} {refund : Nat} (hnr : rb.regs.get .rax = __NR_mmap)
    (hprot : rb.regs.get .rdx = AsmCore.MMAP_PROT_NONE) (hflags : rb.regs.get .r10 = AsmCore.MMAP_FLAGS_PRIVATE_ANON_FIXED)
    (hoff0 : rb.regs.get .r9 = 0#64) (hpg : (rb.regs.get .rdi).toNat % AsmCore.PAGE_SIZE = 0)
    (hmin : AsmCore.MMAP_MIN_ADDR ≤ (rb.regs.get .rdi).toNat) (hlen_pos : 0 < (rb.regs.get .rsi).toNat)
    (hlim : (rb.regs.get .rdi).toNat + AsmCore.pageAlignUp (rb.regs.get .rsi).toNat ≤ X86_USER_VA_LIMIT.toNat)
    (hreg : MunmapRegion Preg (rb.regs.get .rdi) (AsmCore.pageAlignUp (rb.regs.get .rsi).toNat) refund) :
    let size := AsmCore.pageAlignUp (rb.regs.get .rsi).toNat
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb ∗ Preg)
    (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ afterSyscallRegsOwn rb (rb.regs.get .rdi) ∗
    protNoneRange (rb.regs.get .rdi) size ∗ anonRange (rb.regs.get .rdi) size ∗ physMemOwn refund) := by
  intro size
  obtain ⟨fReg, hraw, rfl⟩ := munmapRegion_to_raw hreg
  prep_sys_goal
  exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_mmap h) (AtomSep.linuxStep_mmap_fixed_protNone X86.World.x86SyscallEnv hprot hflags hoff0 hpg hmin hlen_pos hlim hraw)
/-- Anonymous `MAP_FIXED` `mmap` (`__NR_mmap = 9`) replacing an owned `MunmapRegion` with `PROT_READ | PROT_WRITE` (`ptsToUninit`), charging `size - refund` physical memory. -/
theorem step_syscall_mmap_fixed {Preg : SepProp} {refund : Nat} (hnr : rb.regs.get .rax = __NR_mmap)
    (hprot : rb.regs.get .rdx = AsmCore.MMAP_PROT_RW) (hflags : rb.regs.get .r10 = AsmCore.MMAP_FLAGS_PRIVATE_ANON_FIXED)
    (hoff0 : rb.regs.get .r9 = 0#64) (hpg : (rb.regs.get .rdi).toNat % AsmCore.PAGE_SIZE = 0)
    (hmin : AsmCore.MMAP_MIN_ADDR ≤ (rb.regs.get .rdi).toNat) (hlen_pos : 0 < (rb.regs.get .rsi).toNat)
    (hlim : (rb.regs.get .rdi).toNat + AsmCore.pageAlignUp (rb.regs.get .rsi).toNat ≤ X86_USER_VA_LIMIT.toNat)
    (hreg : MunmapRegion Preg (rb.regs.get .rdi) (AsmCore.pageAlignUp (rb.regs.get .rsi).toNat) refund) :
    let size := AsmCore.pageAlignUp (rb.regs.get .rsi).toNat
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ Preg ∗ physMemOwn (size - refund)) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb (rb.regs.get .rdi) ∗
    ptsToUninit (rb.regs.get .rdi) size ∗ anonRange (rb.regs.get .rdi) size) := by
  intro size
  obtain ⟨fReg, hraw, rfl⟩ := munmapRegion_to_raw hreg
  prep_sys_goal
  exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_mmap h) (AtomSep.linuxStep_mmap_fixed_rw X86.World.x86SyscallEnv hprot hflags hoff0 hpg hmin hlen_pos hlim hraw)
/-- Anonymous `MAP_FIXED` `mmap` (`__NR_mmap = 9`) replacing an owned `MunmapRegion` with zero-filled `PROT_READ | PROT_WRITE` (`ptsTo addr .full (replicate size 0#8)`). -/
theorem step_syscall_mmap_fixed_zero {Preg : SepProp} {refund : Nat} (hnr : rb.regs.get .rax = __NR_mmap)
    (hprot : rb.regs.get .rdx = AsmCore.MMAP_PROT_RW) (hflags : rb.regs.get .r10 = AsmCore.MMAP_FLAGS_PRIVATE_ANON_FIXED)
    (hoff0 : rb.regs.get .r9 = 0#64) (hpg : (rb.regs.get .rdi).toNat % AsmCore.PAGE_SIZE = 0)
    (hmin : AsmCore.MMAP_MIN_ADDR ≤ (rb.regs.get .rdi).toNat) (hlen_pos : 0 < (rb.regs.get .rsi).toNat)
    (hlim : (rb.regs.get .rdi).toNat + AsmCore.pageAlignUp (rb.regs.get .rsi).toNat ≤ X86_USER_VA_LIMIT.toNat)
    (hreg : MunmapRegion Preg (rb.regs.get .rdi) (AsmCore.pageAlignUp (rb.regs.get .rsi).toNat) refund) :
    let size := AsmCore.pageAlignUp (rb.regs.get .rsi).toNat
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ Preg ∗ physMemOwn (size - refund)) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb (rb.regs.get .rdi) ∗
    ptsTo (rb.regs.get .rdi) .full (List.replicate size 0#8) ∗ anonRange (rb.regs.get .rdi) size) := by
  intro size
  obtain ⟨fReg, hraw, rfl⟩ := munmapRegion_to_raw hreg
  prep_sys_goal
  exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_mmap h) (AtomSep.linuxStep_mmap_fixed_rw_zero X86.World.x86SyscallEnv hprot hflags hoff0 hpg hmin hlen_pos hlim hraw)
/-- `munmap(addr, len)` (`__NR_munmap = 11`) over an owned `MunmapRegion` paired with its exclusive page-unmap authority, refunding `physMemOwn refund` and returning `0#64` in `rax`. -/
theorem step_syscall_munmap {Preg : SepProp} {refund : Nat} (hnr : rb.regs.get .rax = __NR_munmap)
    (hpg : (rb.regs.get .rdi).toNat % AsmCore.PAGE_SIZE = 0) (hlen_pos : 0 < (rb.regs.get .rsi).toNat)
    (hlim : (rb.regs.get .rdi).toNat + AsmCore.pageAlignUp (rb.regs.get .rsi).toNat ≤ X86_USER_VA_LIMIT.toNat)
    (hreg : MunmapRegion Preg (rb.regs.get .rdi) (AsmCore.pageAlignUp (rb.regs.get .rsi).toNat) refund) :
    let size := AsmCore.pageAlignUp (rb.regs.get .rsi).toNat
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ Preg ∗
      mappedPageRange ((rb.regs.get .rdi).toNat / AsmCore.PAGE_SIZE) (size / AsmCore.PAGE_SIZE))
    (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ afterSyscallRegsOwn rb 0#64 ∗ physMemOwn refund) := by
  intro size
  obtain ⟨fReg, hraw, rfl⟩ := munmapRegion_to_raw hreg
  prep_sys_goal
  exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_munmap h) (AtomSep.linuxStep_munmap hpg hlen_pos hlim hraw)

end
/-- `munmap(addr, len)` (`__NR_munmap = 11`) with exclusive page-unmap authority and a `vmaTokenAt g addr size`, refunding both `physMemOwn refund` and `vaSlotsAt g 2`. -/
theorem step_syscall_munmap_vma_at (g : AtomSep.VaGranularity)
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs} {Preg : SepProp} {refund : Nat}
    (hnr : rb.regs.get .rax = __NR_munmap) (hpg : (rb.regs.get .rdi).toNat % AsmCore.PAGE_SIZE = 0)
    (hlen_pos : 0 < (rb.regs.get .rsi).toNat)
    (hlim : (rb.regs.get .rdi).toNat + AsmCore.pageAlignUp (rb.regs.get .rsi).toNat ≤ X86_USER_VA_LIMIT.toNat)
    (hreg : MunmapRegion Preg (rb.regs.get .rdi) (AsmCore.pageAlignUp (rb.regs.get .rsi).toNat) refund) :
    let size := AsmCore.pageAlignUp (rb.regs.get .rsi).toNat
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ Preg ∗
      mappedPageRange ((rb.regs.get .rdi).toNat / AsmCore.PAGE_SIZE) (size / AsmCore.PAGE_SIZE) ∗
      vmaTokenAt g (rb.regs.get .rdi) size) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb 0#64 ∗ physMemOwn refund ∗ vaSlotsAt g 2) := by
  intro size
  obtain ⟨fReg, hraw, rfl⟩ := munmapRegion_to_raw hreg
  prep_sys_goal
  exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_munmap h) (AtomSep.linuxStep_munmap_vma_at g hpg hlen_pos hlim hraw)
section
variable {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop} {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs}
/-- `munmap(addr, len)` with `vmaToken` at default (`64 GiB`) granularity. -/
theorem step_syscall_munmap_vma {Preg : SepProp} {refund : Nat}
    (hnr : rb.regs.get .rax = __NR_munmap)
    (hpg : (rb.regs.get .rdi).toNat % AsmCore.PAGE_SIZE = 0)
    (hlen_pos : 0 < (rb.regs.get .rsi).toNat)
    (hlim : (rb.regs.get .rdi).toNat + AsmCore.pageAlignUp (rb.regs.get .rsi).toNat ≤ X86_USER_VA_LIMIT.toNat)
    (hreg : MunmapRegion Preg (rb.regs.get .rdi) (AsmCore.pageAlignUp (rb.regs.get .rsi).toNat) refund) :
    let size := AsmCore.pageAlignUp (rb.regs.get .rsi).toNat
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
      (codeAt pc syscallBytes ∗ regsOwn rb ∗ Preg ∗
        mappedPageRange ((rb.regs.get .rdi).toNat / AsmCore.PAGE_SIZE) (size / AsmCore.PAGE_SIZE) ∗
        vmaToken (rb.regs.get .rdi) size)
      (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
        afterSyscallRegsOwn rb 0#64 ∗
        physMemOwn refund ∗ vaSlots 2) :=
  step_syscall_munmap_vma_at .gib64 hnr hpg hlen_pos hlim hreg

end
/-- `munmap(addr, len)` (`__NR_munmap = 11`) with exclusive page-unmap authority and exact VMA slot refund `vmaTokenSlotCost g size`. -/
theorem step_syscall_munmap_vma_exact_at (g : AtomSep.VaGranularity)
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs} {Preg : SepProp} {refund : Nat}
    (hnr : rb.regs.get .rax = __NR_munmap) (hpg : (rb.regs.get .rdi).toNat % AsmCore.PAGE_SIZE = 0)
    (hlen_pos : 0 < (rb.regs.get .rsi).toNat)
    (hlim : (rb.regs.get .rdi).toNat + AsmCore.pageAlignUp (rb.regs.get .rsi).toNat ≤ X86_USER_VA_LIMIT.toNat)
    (hreg : MunmapRegion Preg (rb.regs.get .rdi) (AsmCore.pageAlignUp (rb.regs.get .rsi).toNat) refund) :
    let size := AsmCore.pageAlignUp (rb.regs.get .rsi).toNat
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ Preg ∗
      mappedPageRange ((rb.regs.get .rdi).toNat / AsmCore.PAGE_SIZE) (size / AsmCore.PAGE_SIZE) ∗
      vmaTokenAt g (rb.regs.get .rdi) size) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb 0#64 ∗ physMemOwn refund ∗ vaSlotsAt g (AtomSep.vmaTokenSlotCost g size)) := by
  intro size
  obtain ⟨fReg, hraw, rfl⟩ := munmapRegion_to_raw hreg
  prep_sys_goal
  exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_munmap h) (AtomSep.linuxStep_munmap_vma_exact_at g hpg hlen_pos hlim hraw)
section
variable {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop} {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs}
/-- `mprotect(addr, 0, prot)` (`__NR_mprotect = 10`, zero length): no-op returning `0#64`. -/
theorem step_syscall_mprotect_zero (hnr : rb.regs.get .rax = __NR_mprotect)
    (hprot : rb.regs.get .rdx = AsmCore.MMAP_PROT_NONE ∨ rb.regs.get .rdx = AsmCore.MMAP_PROT_RW)
    (hpg : (rb.regs.get .rdi).toNat % AsmCore.PAGE_SIZE = 0) (hlen0 : rb.regs.get .rsi = 0#64)
    (hlim : (rb.regs.get .rdi).toNat ≤ X86_USER_VA_LIMIT.toNat) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb 0#64) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep_empty <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_mprotect h) (AtomSep.linuxStep_mprotect_zero hprot hpg hlen0 hlim)
/-- `mprotect(addr, len, PROT_NONE)` (`__NR_mprotect = 10`): converts `ptsToUninit addr size` into `protNoneRange addr size`. -/
theorem step_syscall_mprotect_uninit_to_protNone (hnr : rb.regs.get .rax = __NR_mprotect)
    (hprot : rb.regs.get .rdx = AsmCore.MMAP_PROT_NONE) (hpg : (rb.regs.get .rdi).toNat % AsmCore.PAGE_SIZE = 0)
    (hlen_pos : 0 < (rb.regs.get .rsi).toNat)
    (hlim : (rb.regs.get .rdi).toNat + AsmCore.pageAlignUp (rb.regs.get .rsi).toNat ≤ X86_USER_VA_LIMIT.toNat) :
    let size := AsmCore.pageAlignUp (rb.regs.get .rsi).toNat
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ ptsToUninit (rb.regs.get .rdi) size ∗ anonRange (rb.regs.get .rdi) size)
    (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
      afterSyscallRegsOwn rb 0#64 ∗ protNoneRange (rb.regs.get .rdi) size ∗ anonRange (rb.regs.get .rdi) size) := by
  intro size
  prep_sys_goal
  exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_mprotect h) (AtomSep.linuxStep_mprotect_uninit_to_protNone hprot hpg hlen_pos hlim)
/-- `mprotect(addr, len, PROT_READ | PROT_WRITE)` (`__NR_mprotect = 10`): upgrades `protNoneRange addr size` to `ptsToUninit addr size`, charging `physMemOwn size`. -/
theorem step_syscall_mprotect_protNone_to_uninit (hnr : rb.regs.get .rax = __NR_mprotect)
    (hprot : rb.regs.get .rdx = AsmCore.MMAP_PROT_RW) (hpg : (rb.regs.get .rdi).toNat % AsmCore.PAGE_SIZE = 0)
    (hlen_pos : 0 < (rb.regs.get .rsi).toNat)
    (hlim : (rb.regs.get .rdi).toNat + AsmCore.pageAlignUp (rb.regs.get .rsi).toNat ≤ X86_USER_VA_LIMIT.toNat) :
    let size := AsmCore.pageAlignUp (rb.regs.get .rsi).toNat
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ protNoneRange (rb.regs.get .rdi) size ∗ physMemOwn size)
    (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ afterSyscallRegsOwn rb 0#64 ∗ ptsToUninit (rb.regs.get .rdi) size) := by
  intro size
  prep_sys_goal
  exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_mprotect h) (AtomSep.linuxStep_mprotect_protNone_to_uninit hprot hpg hlen_pos hlim)
/-- `mprotect(addr, len, PROT_READ | PROT_WRITE)` (`__NR_mprotect = 10`) on an already writable `ptsToUninit addr size` range (zero net physical-memory change). -/
theorem step_syscall_mprotect_uninit_to_uninit (hnr : rb.regs.get .rax = __NR_mprotect)
    (hprot : rb.regs.get .rdx = AsmCore.MMAP_PROT_RW) (hpg : (rb.regs.get .rdi).toNat % AsmCore.PAGE_SIZE = 0)
    (hlen_pos : 0 < (rb.regs.get .rsi).toNat)
    (hlim : (rb.regs.get .rdi).toNat + AsmCore.pageAlignUp (rb.regs.get .rsi).toNat ≤ X86_USER_VA_LIMIT.toNat) :
    let size := AsmCore.pageAlignUp (rb.regs.get .rsi).toNat
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ ptsToUninit (rb.regs.get .rdi) size ∗ anonRange (rb.regs.get .rdi) size)
    (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
      afterSyscallRegsOwn rb 0#64 ∗ ptsToUninit (rb.regs.get .rdi) size ∗ anonRange (rb.regs.get .rdi) size) := by
  intro size
  prep_sys_goal
  exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_mprotect h) (AtomSep.linuxStep_mprotect_uninit_to_uninit hprot hpg hlen_pos hlim)
/-- `mprotect(addr, len, PROT_READ | PROT_EXEC)` (`__NR_mprotect = 10`) on an already RX code range: no-op preserving `codeAt addr bs` and returning `0#64`. -/
theorem step_syscall_mprotect_rx {bs : List (BitVec 8)} (hnr : rb.regs.get .rax = __NR_mprotect)
    (hprot : rb.regs.get .rdx = AsmCore.MMAP_PROT_RX) (hpg : (rb.regs.get .rdi).toNat % AsmCore.PAGE_SIZE = 0)
    (hlim : (rb.regs.get .rdi).toNat + AsmCore.pageAlignUp (rb.regs.get .rsi).toNat ≤ X86_USER_VA_LIMIT.toNat)
    (hbs_len : bs.length = AsmCore.pageAlignUp (rb.regs.get .rsi).toNat) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb ∗ codeAt (rb.regs.get .rdi) bs)
    (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ afterSyscallRegsOwn rb 0#64 ∗ codeAt (rb.regs.get .rdi) bs) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_mprotect h) (AtomSep.linuxStep_mprotect_rx hprot hpg hlim hbs_len)
/-- One-way W^X `mprotect(addr, len, PROT_READ | PROT_EXEC)` (`__NR_mprotect = 10`) freezing
    writable `ptsTo addr .full bs` (`bs.length = AsmCore.pageAlignUp len`) into persistent
    executable `codeAt addr bs` and returning `0#64` without charging `physMem`. -/
theorem step_syscall_mprotect_rw_to_rx {bs : List (BitVec 8)} (hnr : rb.regs.get .rax = __NR_mprotect)
    (hprot : rb.regs.get .rdx = AsmCore.MMAP_PROT_RX) (hpg : (rb.regs.get .rdi).toNat % AsmCore.PAGE_SIZE = 0)
    (hlim : (rb.regs.get .rdi).toNat + AsmCore.pageAlignUp (rb.regs.get .rsi).toNat ≤ X86_USER_VA_LIMIT.toNat)
    (hbs_len : bs.length = AsmCore.pageAlignUp (rb.regs.get .rsi).toNat) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
      (codeAt pc syscallBytes ∗ regsOwn rb ∗ ptsTo (rb.regs.get .rdi) .full bs ∗ anonRange (rb.regs.get .rdi) bs.length)
      (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ afterSyscallRegsOwn rb 0#64 ∗ codeAt (rb.regs.get .rdi) bs ∗
        anonRange (rb.regs.get .rdi) bs.length) := by
  prep_sys_goal
  have h := reachesRaw_of_syscallStep (onExit := onExit) (oom := oom) (onFault := onFault) (pc := pc) <|
    X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_mprotect h)
      (AtomSep.linuxStep_mprotect_rw_to_rx hprot hpg hlim hbs_len)
  simp only [X86.World.ofLinux_op, X86.World.ownFrag_op] at h ⊢
  exact h
/-- One-way W^X `mprotect(addr, len, PROT_READ | PROT_EXEC)` (`__NR_mprotect = 10`) on a
    partially populated page (`ptsTo addr .full bs ∗ ptsToUninit (addr + bs.length) tailLen ∗
    anonRange addr size` with `bs.length + tailLen = AsmCore.pageAlignUp len`): materializes the
    uninitialized tail, freezes the page, and produces persistent `codeAt addr bs ∗ anonRange addr size`
    (plus an existential frozen tail). -/
theorem step_syscall_mprotect_rw_to_rx_uninit_tail {bs : List (BitVec 8)} (hnr : rb.regs.get .rax = __NR_mprotect)
    (hprot : rb.regs.get .rdx = AsmCore.MMAP_PROT_RX) (hpg : (rb.regs.get .rdi).toNat % AsmCore.PAGE_SIZE = 0)
    (hlim : (rb.regs.get .rdi).toNat + AsmCore.pageAlignUp (rb.regs.get .rsi).toNat ≤ X86_USER_VA_LIMIT.toNat)
    (hbs_le : bs.length ≤ AsmCore.pageAlignUp (rb.regs.get .rsi).toNat) :
    let size := AsmCore.pageAlignUp (rb.regs.get .rsi).toNat
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
      (codeAt pc syscallBytes ∗ regsOwn rb ∗ ptsTo (rb.regs.get .rdi) .full bs ∗
        ptsToUninit (rb.regs.get .rdi + BitVec.ofNat 64 bs.length) (size - bs.length) ∗
        anonRange (rb.regs.get .rdi) size)
      (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ afterSyscallRegsOwn rb 0#64 ∗ codeAt (rb.regs.get .rdi) bs ∗
        anonRange (rb.regs.get .rdi) size) := by
  intro size
  have hpull : (codeAt pc syscallBytes ∗ regsOwn rb ∗ ptsTo (rb.regs.get .rdi) .full bs ∗
        ptsToUninit (rb.regs.get .rdi + BitVec.ofNat 64 bs.length) (size - bs.length) ∗
        anonRange (rb.regs.get .rdi) size) =
      (ptsToUninit (rb.regs.get .rdi + BitVec.ofNat 64 bs.length) (size - bs.length) ∗
        (codeAt pc syscallBytes ∗ regsOwn rb ∗ ptsTo (rb.regs.get .rdi) .full bs ∗
          anonRange (rb.regs.get .rdi) size)) := by ac_rfl
  rw [hpull]
  refine Reaches.ptsToUninit_to_ptsTo _ _ fun tail htail => ?_
  have hsum : bs.length + tail.length ≤ 2 ^ 64 := by
    have : X86_USER_VA_LIMIT.toNat ≤ 2 ^ 48 := by decide
    omega
  have hlen_app : (bs ++ tail).length = size := by simp [htail]; omega
  have hjoin : (ptsTo (rb.regs.get .rdi + BitVec.ofNat 64 bs.length) .full tail ∗
        (codeAt pc syscallBytes ∗ regsOwn rb ∗ ptsTo (rb.regs.get .rdi) .full bs ∗
          anonRange (rb.regs.get .rdi) size)) =
      (codeAt pc syscallBytes ∗ regsOwn rb ∗ ptsTo (rb.regs.get .rdi) .full (bs ++ tail) ∗
        anonRange (rb.regs.get .rdi) (bs ++ tail).length) := by
    rw [hlen_app, ptsTo_append hsum]
    ac_rfl
  rw [hjoin]
  refine Reaches.mono_post (fun pc' => ?_)
    (step_syscall_mprotect_rw_to_rx hnr hprot hpg hlim hlen_app)
  rw [hlen_app, codeAt_append hsum]
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_elim_left _ _)))

end
/-- `mremap(oldAddr, oldSize, newSize, MREMAP_MAYMOVE)` (`__NR_mremap = 25`) at granularity `g`. -/
theorem step_syscall_mremap_maymove_at (g : AtomSep.VaGranularity)
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs} {bs : List (BitVec 8)} (hnr : rb.regs.get .rax = __NR_mremap)
    (hflags : rb.regs.get .r10 = AsmCore.MREMAP_MAYMOVE) (hpg : (rb.regs.get .rdi).toNat % AsmCore.PAGE_SIZE = 0)
    (hold_pos : 0 < (rb.regs.get .rsi).toNat) (hnew_pos : 0 < (rb.regs.get .rdx).toNat)
    (hnew : AsmCore.pageAlignUp (rb.regs.get .rdx).toNat ≤ g.maxVmaBytes)
    (hold_lim : (rb.regs.get .rdi).toNat + AsmCore.pageAlignUp (rb.regs.get .rsi).toNat ≤ X86_USER_VA_LIMIT.toNat)
    (hbs_le : bs.length ≤ AsmCore.pageAlignUp (rb.regs.get .rsi).toNat) :
    let oldAligned := AsmCore.pageAlignUp (rb.regs.get .rsi).toNat
    let newAligned := AsmCore.pageAlignUp (rb.regs.get .rdx).toNat
    let keepLen := min bs.length newAligned
    let physNeed := newAligned - oldAligned
    let physRefund := oldAligned - newAligned
    let Ppre := ptsTo (rb.regs.get .rdi) .full bs ∗
    ptsToUninit (rb.regs.get .rdi + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
    anonRange (rb.regs.get .rdi) oldAligned ∗
    mappedPageRange ((rb.regs.get .rdi).toNat / AsmCore.PAGE_SIZE) (oldAligned / AsmCore.PAGE_SIZE) ∗
    vaSlotsAt g 2 ∗ physMemOwn physNeed
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb ∗ Ppre)
    (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ ((∃ₛ newBase : BitVec 64,
    ⌜AsmCore.MMAP_MIN_ADDR ≤ newBase.toNat ∧ newBase.toNat % AsmCore.PAGE_SIZE = 0 ∧
    newBase.toNat + newAligned ≤ X86_USER_VA_LIMIT.toNat⌝ ∗ afterSyscallRegsOwn rb newBase ∗
    ptsTo newBase .full (bs.take newAligned) ∗ ptsToUninit (newBase + BitVec.ofNat 64 keepLen) (newAligned - keepLen) ∗
    anonRange newBase newAligned ∗
    mappedPageRange (newBase.toNat / AsmCore.PAGE_SIZE) (newAligned / AsmCore.PAGE_SIZE) ∗
    physMemOwn physRefund) ∨ₛ (∃ₛ errRet : BitVec 64,
    ⌜errRet = -AsmCore.ENOMEM ∨ errRet = AsmCore.EFAULT_RET⌝ ∗ afterSyscallRegsOwn rb errRet ∗ Ppre))) := by
  intro oldAligned newAligned keepLen physNeed physRefund Ppre
  prep_sys_goal
  refine reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep hnr (fun _ _ h => X86.Model.syscall_standard_mremap h)
    (AtomSep.linuxStep_mremap_maymove_at X86.World.x86SyscallEnv g hflags hpg hold_pos hnew_pos hnew hold_lim hbs_le) ?_
  rintro ret fPost (⟨hmin, hpg_r, hlim_r, rfl⟩ | ⟨herr, rfl⟩)
  · exact X86.Model.pure_sep_intro_l rfl
      (X86.Model.bi_or_l_of (X86.Model.bi_exists_intro_pure ret ⟨hmin, hpg_r, hlim_r⟩ .rfl))
  · exact X86.Model.pure_sep_intro_l rfl
      (X86.Model.bi_or_r_of (X86.Model.bi_exists_intro_pure ret herr .rfl))
section
variable {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop} {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs}
/-- `mremap` (`MREMAP_MAYMOVE`) at default (`64 GiB`) VA granularity. -/
theorem step_syscall_mremap_maymove {bs : List (BitVec 8)}
    (hnr : rb.regs.get .rax = __NR_mremap)
    (hflags : rb.regs.get .r10 = AsmCore.MREMAP_MAYMOVE)
    (hpg : (rb.regs.get .rdi).toNat % AsmCore.PAGE_SIZE = 0)
    (hold_pos : 0 < (rb.regs.get .rsi).toNat)
    (hnew_pos : 0 < (rb.regs.get .rdx).toNat)
    (hnew : AsmCore.pageAlignUp (rb.regs.get .rdx).toNat ≤ AtomSep.VaGranularity.gib64.maxVmaBytes)
    (hold_lim : (rb.regs.get .rdi).toNat + AsmCore.pageAlignUp (rb.regs.get .rsi).toNat ≤ X86_USER_VA_LIMIT.toNat)
    (hbs_le : bs.length ≤ AsmCore.pageAlignUp (rb.regs.get .rsi).toNat) :
    let oldAligned := AsmCore.pageAlignUp (rb.regs.get .rsi).toNat
    let newAligned := AsmCore.pageAlignUp (rb.regs.get .rdx).toNat
    let keepLen := min bs.length newAligned
    let physNeed := newAligned - oldAligned
    let physRefund := oldAligned - newAligned
    let Ppre :=
      ptsTo (rb.regs.get .rdi) .full bs ∗
      ptsToUninit (rb.regs.get .rdi + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
      anonRange (rb.regs.get .rdi) oldAligned ∗
      mappedPageRange ((rb.regs.get .rdi).toNat / AsmCore.PAGE_SIZE) (oldAligned / AsmCore.PAGE_SIZE) ∗
      vaSlots 2 ∗
      physMemOwn physNeed
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
      (codeAt pc syscallBytes ∗ regsOwn rb ∗ Ppre)
      (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
        ((∃ₛ newBase : BitVec 64,
            ⌜AsmCore.MMAP_MIN_ADDR ≤ newBase.toNat ∧ newBase.toNat % AsmCore.PAGE_SIZE = 0 ∧
              newBase.toNat + newAligned ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
            afterSyscallRegsOwn rb newBase ∗
            ptsTo newBase .full (bs.take newAligned) ∗
            ptsToUninit (newBase + BitVec.ofNat 64 keepLen) (newAligned - keepLen) ∗
            anonRange newBase newAligned ∗
            mappedPageRange (newBase.toNat / AsmCore.PAGE_SIZE) (newAligned / AsmCore.PAGE_SIZE) ∗
            physMemOwn physRefund) ∨ₛ
         (∃ₛ errRet : BitVec 64,
            ⌜errRet = -AsmCore.ENOMEM ∨ errRet = AsmCore.EFAULT_RET⌝ ∗
            afterSyscallRegsOwn rb errRet ∗ Ppre))) :=
  step_syscall_mremap_maymove_at .gib64 hnr hflags hpg hold_pos hnew_pos hnew hold_lim hbs_le

end
/-- `mremap` (`MREMAP_MAYMOVE`) with recyclable `vmaTokenAt g` at granularity `g`. -/
theorem step_syscall_mremap_maymove_vma_at (g : AtomSep.VaGranularity)
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs} {bs : List (BitVec 8)} (hnr : rb.regs.get .rax = __NR_mremap)
    (hflags : rb.regs.get .r10 = AsmCore.MREMAP_MAYMOVE) (hpg : (rb.regs.get .rdi).toNat % AsmCore.PAGE_SIZE = 0)
    (hold_pos : 0 < (rb.regs.get .rsi).toNat) (hnew_pos : 0 < (rb.regs.get .rdx).toNat)
    (hnew : AsmCore.pageAlignUp (rb.regs.get .rdx).toNat ≤ g.maxVmaBytes)
    (hold_lim : (rb.regs.get .rdi).toNat + AsmCore.pageAlignUp (rb.regs.get .rsi).toNat ≤ X86_USER_VA_LIMIT.toNat)
    (hbs_le : bs.length ≤ AsmCore.pageAlignUp (rb.regs.get .rsi).toNat) :
    let oldAligned := AsmCore.pageAlignUp (rb.regs.get .rsi).toNat
    let newAligned := AsmCore.pageAlignUp (rb.regs.get .rdx).toNat
    let keepLen := min bs.length newAligned
    let physNeed := newAligned - oldAligned
    let physRefund := oldAligned - newAligned
    let Ppre := ptsTo (rb.regs.get .rdi) .full bs ∗
    ptsToUninit (rb.regs.get .rdi + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
    anonRange (rb.regs.get .rdi) oldAligned ∗
    mappedPageRange ((rb.regs.get .rdi).toNat / AsmCore.PAGE_SIZE) (oldAligned / AsmCore.PAGE_SIZE) ∗
    vmaTokenAt g (rb.regs.get .rdi) oldAligned ∗ vaSlotsAt g 2 ∗ physMemOwn physNeed
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb ∗ Ppre)
    (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ ((∃ₛ newBase : BitVec 64,
    ⌜AsmCore.MMAP_MIN_ADDR ≤ newBase.toNat ∧ newBase.toNat % AsmCore.PAGE_SIZE = 0 ∧
    newBase.toNat + newAligned ≤ X86_USER_VA_LIMIT.toNat⌝ ∗ afterSyscallRegsOwn rb newBase ∗
    ptsTo newBase .full (bs.take newAligned) ∗ ptsToUninit (newBase + BitVec.ofNat 64 keepLen) (newAligned - keepLen) ∗
    anonRange newBase newAligned ∗
    mappedPageRange (newBase.toNat / AsmCore.PAGE_SIZE) (newAligned / AsmCore.PAGE_SIZE) ∗
    vmaTokenAt g newBase newAligned ∗ vaSlotsAt g 2 ∗ physMemOwn physRefund) ∨ₛ
    (∃ₛ errRet : BitVec 64, ⌜errRet = -AsmCore.ENOMEM ∨ errRet = AsmCore.EFAULT_RET⌝ ∗
    afterSyscallRegsOwn rb errRet ∗ Ppre))) := by
  intro oldAligned newAligned keepLen physNeed physRefund Ppre
  prep_sys_goal
  refine reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep hnr (fun _ _ h => X86.Model.syscall_standard_mremap h)
    (AtomSep.linuxStep_mremap_maymove_vma_at X86.World.x86SyscallEnv g hflags hpg hold_pos hnew_pos hnew hold_lim hbs_le) ?_
  rintro ret fPost (⟨hmin, hpg_r, hlim_r, rfl⟩ | ⟨herr, rfl⟩)
  · exact X86.Model.pure_sep_intro_l rfl
      (X86.Model.bi_or_l_of (X86.Model.bi_exists_intro_pure ret ⟨hmin, hpg_r, hlim_r⟩ .rfl))
  · exact X86.Model.pure_sep_intro_l rfl
      (X86.Model.bi_or_r_of (X86.Model.bi_exists_intro_pure ret herr .rfl))
section
variable {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop} {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs}
/-- `mremap` (`MREMAP_MAYMOVE`) + recyclable `vmaToken` at default (`64 GiB`) granularity. -/
theorem step_syscall_mremap_maymove_vma {bs : List (BitVec 8)}
    (hnr : rb.regs.get .rax = __NR_mremap)
    (hflags : rb.regs.get .r10 = AsmCore.MREMAP_MAYMOVE)
    (hpg : (rb.regs.get .rdi).toNat % AsmCore.PAGE_SIZE = 0)
    (hold_pos : 0 < (rb.regs.get .rsi).toNat)
    (hnew_pos : 0 < (rb.regs.get .rdx).toNat)
    (hnew : AsmCore.pageAlignUp (rb.regs.get .rdx).toNat ≤ AtomSep.VaGranularity.gib64.maxVmaBytes)
    (hold_lim : (rb.regs.get .rdi).toNat + AsmCore.pageAlignUp (rb.regs.get .rsi).toNat ≤ X86_USER_VA_LIMIT.toNat)
    (hbs_le : bs.length ≤ AsmCore.pageAlignUp (rb.regs.get .rsi).toNat) :
    let oldAligned := AsmCore.pageAlignUp (rb.regs.get .rsi).toNat
    let newAligned := AsmCore.pageAlignUp (rb.regs.get .rdx).toNat
    let keepLen := min bs.length newAligned
    let physNeed := newAligned - oldAligned
    let physRefund := oldAligned - newAligned
    let Ppre :=
      ptsTo (rb.regs.get .rdi) .full bs ∗
      ptsToUninit (rb.regs.get .rdi + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
      anonRange (rb.regs.get .rdi) oldAligned ∗
      mappedPageRange ((rb.regs.get .rdi).toNat / AsmCore.PAGE_SIZE) (oldAligned / AsmCore.PAGE_SIZE) ∗
      vmaToken (rb.regs.get .rdi) oldAligned ∗
      vaSlots 2 ∗
      physMemOwn physNeed
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
      (codeAt pc syscallBytes ∗ regsOwn rb ∗ Ppre)
      (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
        ((∃ₛ newBase : BitVec 64,
            ⌜AsmCore.MMAP_MIN_ADDR ≤ newBase.toNat ∧ newBase.toNat % AsmCore.PAGE_SIZE = 0 ∧
              newBase.toNat + newAligned ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
            afterSyscallRegsOwn rb newBase ∗
            ptsTo newBase .full (bs.take newAligned) ∗
            ptsToUninit (newBase + BitVec.ofNat 64 keepLen) (newAligned - keepLen) ∗
            anonRange newBase newAligned ∗
            mappedPageRange (newBase.toNat / AsmCore.PAGE_SIZE) (newAligned / AsmCore.PAGE_SIZE) ∗
            vmaToken newBase newAligned ∗
            vaSlots 2 ∗
            physMemOwn physRefund) ∨ₛ
         (∃ₛ errRet : BitVec 64,
            ⌜errRet = -AsmCore.ENOMEM ∨ errRet = AsmCore.EFAULT_RET⌝ ∗
            afterSyscallRegsOwn rb errRet ∗ Ppre))) :=
  step_syscall_mremap_maymove_vma_at .gib64 hnr hflags hpg hold_pos hnew_pos hnew hold_lim hbs_le

end
/-- Shrinking `mremap` (`MREMAP_MAYMOVE`, `newAligned ≤ oldAligned`) with `vmaTokenAt g`. -/
theorem step_syscall_mremap_maymove_shrink_vma_at (g : AtomSep.VaGranularity)
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs} {bs : List (BitVec 8)} (hnr : rb.regs.get .rax = __NR_mremap)
    (hflags : rb.regs.get .r10 = AsmCore.MREMAP_MAYMOVE) (hpg : (rb.regs.get .rdi).toNat % AsmCore.PAGE_SIZE = 0)
    (hold_pos : 0 < (rb.regs.get .rsi).toNat) (hnew_pos : 0 < (rb.regs.get .rdx).toNat)
    (hshrink : AsmCore.pageAlignUp (rb.regs.get .rdx).toNat ≤ AsmCore.pageAlignUp (rb.regs.get .rsi).toNat)
    (hnew : AsmCore.pageAlignUp (rb.regs.get .rdx).toNat ≤ g.maxVmaBytes)
    (hold_lim : (rb.regs.get .rdi).toNat + AsmCore.pageAlignUp (rb.regs.get .rsi).toNat ≤ X86_USER_VA_LIMIT.toNat)
    (hbs_le : bs.length ≤ AsmCore.pageAlignUp (rb.regs.get .rsi).toNat) :
    let oldAligned := AsmCore.pageAlignUp (rb.regs.get .rsi).toNat
    let newAligned := AsmCore.pageAlignUp (rb.regs.get .rdx).toNat
    let Ppre := ptsTo (rb.regs.get .rdi) .full bs ∗
    ptsToUninit (rb.regs.get .rdi + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
    anonRange (rb.regs.get .rdi) oldAligned ∗
    mappedPageRange ((rb.regs.get .rdi).toNat / AsmCore.PAGE_SIZE) (oldAligned / AsmCore.PAGE_SIZE) ∗
    vmaTokenAt g (rb.regs.get .rdi) oldAligned ∗ vaSlotsAt g 2
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb ∗ Ppre)
    (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ ((∃ₛ newBase : BitVec 64,
    ⌜AsmCore.MMAP_MIN_ADDR ≤ newBase.toNat ∧ newBase.toNat % AsmCore.PAGE_SIZE = 0 ∧
    newBase.toNat + newAligned ≤ X86_USER_VA_LIMIT.toNat⌝ ∗ afterSyscallRegsOwn rb newBase ∗
    ptsTo newBase .full (bs.take newAligned) ∗ ptsToUninit (newBase + BitVec.ofNat 64 (bs.take newAligned).length)
    (newAligned - (bs.take newAligned).length) ∗ anonRange newBase newAligned ∗
    mappedPageRange (newBase.toNat / AsmCore.PAGE_SIZE) (newAligned / AsmCore.PAGE_SIZE) ∗
    vmaTokenAt g newBase newAligned ∗
    physMemOwn (oldAligned - newAligned) ∗ vaSlotsAt g 2) ∨ₛ (∃ₛ errRet : BitVec 64,
    ⌜errRet = -AsmCore.ENOMEM ∨ errRet = AsmCore.EFAULT_RET⌝ ∗ afterSyscallRegsOwn rb errRet ∗ Ppre))) := by
  intro oldAligned newAligned Ppre
  prep_sys_goal
  refine reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep hnr (fun _ _ h => X86.Model.syscall_standard_mremap h)
    (AtomSep.linuxStep_mremap_maymove_shrink_vma_at X86.World.x86SyscallEnv g hflags hpg hold_pos hnew_pos
    hshrink hnew hold_lim hbs_le) ?_
  rintro ret fPost (⟨hmin, hpg_r, hlim_r, rfl⟩ | ⟨herr, rfl⟩)
  · exact X86.Model.pure_sep_intro_l rfl
      (X86.Model.bi_or_l_of (X86.Model.bi_exists_intro_pure ret ⟨hmin, hpg_r, hlim_r⟩ .rfl))
  · exact X86.Model.pure_sep_intro_l rfl
      (X86.Model.bi_or_r_of (X86.Model.bi_exists_intro_pure ret herr .rfl))
section
variable {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop} {onFault : String → Prop} {pc : BitVec 64} {rb : X86Regs}
/-- Shrinking `mremap` (`MREMAP_MAYMOVE`) + `vmaToken` at default (`64 GiB`) granularity. -/
theorem step_syscall_mremap_maymove_shrink_vma {bs : List (BitVec 8)}
    (hnr : rb.regs.get .rax = __NR_mremap)
    (hflags : rb.regs.get .r10 = AsmCore.MREMAP_MAYMOVE)
    (hpg : (rb.regs.get .rdi).toNat % AsmCore.PAGE_SIZE = 0)
    (hold_pos : 0 < (rb.regs.get .rsi).toNat)
    (hnew_pos : 0 < (rb.regs.get .rdx).toNat)
    (hshrink : AsmCore.pageAlignUp (rb.regs.get .rdx).toNat ≤ AsmCore.pageAlignUp (rb.regs.get .rsi).toNat)
    (hnew : AsmCore.pageAlignUp (rb.regs.get .rdx).toNat ≤ AtomSep.VaGranularity.gib64.maxVmaBytes)
    (hold_lim : (rb.regs.get .rdi).toNat + AsmCore.pageAlignUp (rb.regs.get .rsi).toNat ≤ X86_USER_VA_LIMIT.toNat)
    (hbs_le : bs.length ≤ AsmCore.pageAlignUp (rb.regs.get .rsi).toNat) :
    let oldAligned := AsmCore.pageAlignUp (rb.regs.get .rsi).toNat
    let newAligned := AsmCore.pageAlignUp (rb.regs.get .rdx).toNat
    let Ppre :=
      ptsTo (rb.regs.get .rdi) .full bs ∗
      ptsToUninit (rb.regs.get .rdi + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
      anonRange (rb.regs.get .rdi) oldAligned ∗
      mappedPageRange ((rb.regs.get .rdi).toNat / AsmCore.PAGE_SIZE) (oldAligned / AsmCore.PAGE_SIZE) ∗
      vmaToken (rb.regs.get .rdi) oldAligned ∗
      vaSlots 2
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
      (codeAt pc syscallBytes ∗ regsOwn rb ∗ Ppre)
      (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
        ((∃ₛ newBase : BitVec 64,
            ⌜AsmCore.MMAP_MIN_ADDR ≤ newBase.toNat ∧ newBase.toNat % AsmCore.PAGE_SIZE = 0 ∧
              newBase.toNat + newAligned ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
            afterSyscallRegsOwn rb newBase ∗
            ptsTo newBase .full (bs.take newAligned) ∗
            ptsToUninit (newBase + BitVec.ofNat 64 (bs.take newAligned).length)
              (newAligned - (bs.take newAligned).length) ∗
            anonRange newBase newAligned ∗
            mappedPageRange (newBase.toNat / AsmCore.PAGE_SIZE) (newAligned / AsmCore.PAGE_SIZE) ∗
            vmaToken newBase newAligned ∗
            physMemOwn (oldAligned - newAligned) ∗
            vaSlots 2) ∨ₛ
         (∃ₛ errRet : BitVec 64,
            ⌜errRet = -AsmCore.ENOMEM ∨ errRet = AsmCore.EFAULT_RET⌝ ∗
            afterSyscallRegsOwn rb errRet ∗ Ppre))) :=
  step_syscall_mremap_maymove_shrink_vma_at .gib64 hnr hflags hpg hold_pos hnew_pos hshrink hnew hold_lim hbs_le
/-- In-place shrinking `mremap(oldAddr, oldSize, newSize, 0)` (`__NR_mremap = 25`, `flags = 0`). -/
theorem step_syscall_mremap_shrink_zero {bs : List (BitVec 8)} (hnr : rb.regs.get .rax = __NR_mremap)
    (hflags : rb.regs.get .r10 = 0#64) (hpg : (rb.regs.get .rdi).toNat % AsmCore.PAGE_SIZE = 0)
    (hold_pos : 0 < (rb.regs.get .rsi).toNat) (hnew_pos : 0 < (rb.regs.get .rdx).toNat)
    (hshrink : AsmCore.pageAlignUp (rb.regs.get .rdx).toNat ≤ AsmCore.pageAlignUp (rb.regs.get .rsi).toNat)
    (hold_lim : (rb.regs.get .rdi).toNat + AsmCore.pageAlignUp (rb.regs.get .rsi).toNat ≤ X86_USER_VA_LIMIT.toNat)
    (hbs_le : bs.length ≤ AsmCore.pageAlignUp (rb.regs.get .rsi).toNat) :
    let oldAligned := AsmCore.pageAlignUp (rb.regs.get .rsi).toNat
    let newAligned := AsmCore.pageAlignUp (rb.regs.get .rdx).toNat
    let Ppre := ptsTo (rb.regs.get .rdi) .full bs ∗
    ptsToUninit (rb.regs.get .rdi + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
    anonRange (rb.regs.get .rdi) oldAligned ∗
    mappedPageRange ((rb.regs.get .rdi).toNat / AsmCore.PAGE_SIZE) (oldAligned / AsmCore.PAGE_SIZE)
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb ∗ Ppre)
    (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ ((afterSyscallRegsOwn rb (rb.regs.get .rdi) ∗
    ptsTo (rb.regs.get .rdi) .full (bs.take newAligned) ∗
    ptsToUninit (rb.regs.get .rdi + BitVec.ofNat 64 (bs.take newAligned).length) (newAligned - (bs.take newAligned).length) ∗
    anonRange (rb.regs.get .rdi) newAligned ∗
    mappedPageRange ((rb.regs.get .rdi).toNat / AsmCore.PAGE_SIZE) (newAligned / AsmCore.PAGE_SIZE) ∗
    physMemOwn (oldAligned - newAligned)) ∨ₛ (∃ₛ errRet : BitVec 64,
    ⌜errRet = -AsmCore.ENOMEM ∨ errRet = AsmCore.EFAULT_RET⌝ ∗ afterSyscallRegsOwn rb errRet ∗ Ppre))) := by
  intro oldAligned newAligned Ppre
  prep_sys_goal
  refine reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep hnr (fun _ _ h => X86.Model.syscall_standard_mremap h)
    (AtomSep.linuxStep_mremap_shrink_zero X86.World.x86SyscallEnv hflags hpg hold_pos hnew_pos
    hshrink hold_lim hbs_le) ?_
  rintro ret fPost (⟨rfl, rfl⟩ | ⟨herr, rfl⟩)
  · exact X86.Model.pure_sep_intro_l rfl Iris.BI.or_intro_l
  · exact X86.Model.pure_sep_intro_l rfl
      (X86.Model.bi_or_r_of (X86.Model.bi_exists_intro_pure ret herr .rfl))
/-- `madvise(addr, len, advice)` (`__NR_madvise = 28`) with invalid `advice`: returns `-EINVAL`. -/
theorem step_syscall_madvise_invalid_advice (hnr : rb.regs.get .rax = __NR_madvise)
    (hinv : AtomSep.isMadviseBehaviorValid (((rb.regs.get .rdx).truncate 32).signExtend 64) = false) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb (-AsmCore.EINVAL)) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep_empty <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_madvise h) (AtomSep.linuxStep_madviseRel_invalid_advice X86.World.x86SyscallEnv hinv)
/-- `madvise(addr, 0, advice)` (`__NR_madvise = 28`, zero length, valid advice): no-op returning `0#64`. -/
theorem step_syscall_madvise_zero (hnr : rb.regs.get .rax = __NR_madvise) (hadv : rb.regs.get .rdx = AsmCore.MADV_DONTNEED ∨
    rb.regs.get .rdx = AsmCore.MADV_FREE ∨ rb.regs.get .rdx = AsmCore.MADV_WIPEONFORK ∨
    AtomSep.isMadviseNoopHint (rb.regs.get .rdx) = true) (hpg : (rb.regs.get .rdi).toNat % AsmCore.PAGE_SIZE = 0)
    (hlen0 : rb.regs.get .rsi = 0#64) (hlim : (rb.regs.get .rdi).toNat ≤ X86_USER_VA_LIMIT.toNat) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb 0#64) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep_empty <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_madvise h) (AtomSep.linuxStep_madviseRel_zero X86.World.x86SyscallEnv hadv hpg hlen0 hlim)
/-- `madvise(addr, len, hint)` (`__NR_madvise = 28`) with a no-op advisory hint over an owned region. -/
theorem step_syscall_madvise_noop {Preg : SepProp} {refund : Nat} (hnr : rb.regs.get .rax = __NR_madvise)
    (hadv : AtomSep.isMadviseNoopHint (rb.regs.get .rdx) = true) (hpg : (rb.regs.get .rdi).toNat % AsmCore.PAGE_SIZE = 0)
    (hlen_pos : 0 < (rb.regs.get .rsi).toNat)
    (hlim : (rb.regs.get .rdi).toNat + AsmCore.pageAlignUp (rb.regs.get .rsi).toNat ≤ X86_USER_VA_LIMIT.toNat)
    (hreg : MunmapRegion Preg (rb.regs.get .rdi) (AsmCore.pageAlignUp (rb.regs.get .rsi).toNat) refund) :
    let size := AsmCore.pageAlignUp (rb.regs.get .rsi).toNat
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
      (codeAt pc syscallBytes ∗ regsOwn rb ∗ Preg ∗ anonRange (rb.regs.get .rdi) size)
      (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ afterSyscallRegsOwn rb 0#64 ∗ Preg ∗ anonRange (rb.regs.get .rdi) size) := by
  intro size
  obtain ⟨fReg, hraw, rfl⟩ := munmapRegion_to_raw hreg
  prep_sys_goal
  exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_madvise h) (AtomSep.linuxStep_madviseRel_noop X86.World.x86SyscallEnv hadv hpg hlen_pos hlim hraw)
/-- `madvise(addr, len, MADV_WIPEONFORK)` (`__NR_madvise = 28`) on anonymous owned memory: preserves memory and returns `0#64`. -/
theorem step_syscall_madvise_wipeonfork {Preg : SepProp} {refund : Nat} (hnr : rb.regs.get .rax = __NR_madvise)
    (hadv : rb.regs.get .rdx = AsmCore.MADV_WIPEONFORK) (hpg : (rb.regs.get .rdi).toNat % AsmCore.PAGE_SIZE = 0)
    (hlen_pos : 0 < (rb.regs.get .rsi).toNat)
    (hlim : (rb.regs.get .rdi).toNat + AsmCore.pageAlignUp (rb.regs.get .rsi).toNat ≤ X86_USER_VA_LIMIT.toNat)
    (hreg : MunmapRegion Preg (rb.regs.get .rdi) (AsmCore.pageAlignUp (rb.regs.get .rsi).toNat) refund) :
    let size := AsmCore.pageAlignUp (rb.regs.get .rsi).toNat
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ Preg ∗ anonRange (rb.regs.get .rdi) size) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb 0#64 ∗ Preg ∗ anonRange (rb.regs.get .rdi) size) := by
  intro size
  obtain ⟨fReg, hraw, rfl⟩ := munmapRegion_to_raw hreg
  prep_sys_goal
  exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_madvise h) (AtomSep.linuxStep_madviseRel_wipeonfork X86.World.x86SyscallEnv hadv hpg hlen_pos hlim hraw)
/-- `madvise(addr, len, MADV_DONTNEED)` (`__NR_madvise = 28`) on anonymous writable memory (`MunmapRegion Preg addr size size`): zeroes `[addr, addr + size)` and returns `0#64`. -/
theorem step_syscall_madvise_dontneed {Preg : SepProp} (hnr : rb.regs.get .rax = __NR_madvise)
    (hadv : rb.regs.get .rdx = AsmCore.MADV_DONTNEED) (hpg : (rb.regs.get .rdi).toNat % AsmCore.PAGE_SIZE = 0)
    (hlen_pos : 0 < (rb.regs.get .rsi).toNat)
    (hlim : (rb.regs.get .rdi).toNat + AsmCore.pageAlignUp (rb.regs.get .rsi).toNat ≤ X86_USER_VA_LIMIT.toNat)
    (hreg : MunmapRegion Preg (rb.regs.get .rdi)
    (AsmCore.pageAlignUp (rb.regs.get .rsi).toNat) (AsmCore.pageAlignUp (rb.regs.get .rsi).toNat)) :
    let size := AsmCore.pageAlignUp (rb.regs.get .rsi).toNat
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ Preg ∗ anonRange (rb.regs.get .rdi) size) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb 0#64 ∗ ptsTo (rb.regs.get .rdi) .full (List.replicate size 0#8) ∗
    anonRange (rb.regs.get .rdi) size) := by
  intro size
  obtain ⟨fReg, hraw, rfl⟩ := munmapRegion_to_raw hreg
  prep_sys_goal
  exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_madvise h) (AtomSep.linuxStep_madviseRel_dontneed X86.World.x86SyscallEnv hadv hpg hlen_pos hlim hraw)
/-- `madvise(addr, len, MADV_FREE)` (`__NR_madvise = 28`) on anonymous writable memory (`MunmapRegion Preg addr size size`): transitions into `ptsToLazyFree` and returns `0#64`. -/
theorem step_syscall_madvise_free {Preg : SepProp} (hnr : rb.regs.get .rax = __NR_madvise)
    (hadv : rb.regs.get .rdx = AsmCore.MADV_FREE) (hpg : (rb.regs.get .rdi).toNat % AsmCore.PAGE_SIZE = 0)
    (hlen_pos : 0 < (rb.regs.get .rsi).toNat)
    (hlim : (rb.regs.get .rdi).toNat + AsmCore.pageAlignUp (rb.regs.get .rsi).toNat ≤ X86_USER_VA_LIMIT.toNat)
    (hreg : MunmapRegion Preg (rb.regs.get .rdi)
    (AsmCore.pageAlignUp (rb.regs.get .rsi).toNat) (AsmCore.pageAlignUp (rb.regs.get .rsi).toNat)) :
    let size := AsmCore.pageAlignUp (rb.regs.get .rsi).toNat
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ Preg ∗ anonRange (rb.regs.get .rdi) size) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb 0#64 ∗ ptsToLazyFree (rb.regs.get .rdi) size ∗ anonRange (rb.regs.get .rdi) size) := by
  intro size
  obtain ⟨fReg, hraw, rfl⟩ := munmapRegion_to_raw hreg
  prep_sys_goal
  exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_madvise h) (AtomSep.linuxStep_madviseRel_free X86.World.x86SyscallEnv hadv hpg hlen_pos hlim hraw)

/-! ### Signal Syscall Rules (`rt_sigaction`, `sigaltstack`, `rt_sigprocmask`, `tkill`, `tgkill`) -/

/-- `rt_sigaction(signum, NULL, NULL, 8)` (`__NR_rt_sigaction = 13`): no-op validation returning `0#64`. -/
theorem step_syscall_rt_sigaction_query_null (hnr : rb.regs.get .rax = __NR_rt_sigaction)
    (hsig_pos : ((rb.regs.get .rdi).truncate 32).sle 0#32 = false) (hsig_le : ((rb.regs.get .rdi).truncate 32).toNat ≤ 64)
    (hact : rb.regs.get .rsi = 0#64) (hold : rb.regs.get .rdx = 0#64) (hsz : rb.regs.get .r10 = 8#64) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb 0#64) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep_empty <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_rt_sigaction h) (AtomSep.linuxStep_rt_sigaction_query_null hsig_pos hsig_le hact hold hsz)
/-- `rt_sigaction(signum, NULL, oldact, 8)` (`__NR_rt_sigaction = 13`) into uninitialized `oldact` without owning `sigActionsOwn`: writes some serialized `AsmCore.SigAction`. -/
theorem step_syscall_rt_sigaction_query_old (hnr : rb.regs.get .rax = __NR_rt_sigaction)
    (hsig_pos : ((rb.regs.get .rdi).truncate 32).sle 0#32 = false) (hsig_le : ((rb.regs.get .rdi).truncate 32).toNat ≤ 64)
    (hact : rb.regs.get .rsi = 0#64) (hold_ne : rb.regs.get .rdx ≠ 0#64) (hsz : rb.regs.get .r10 = 8#64) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ ptsToUninit (rb.regs.get .rdx) 32) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    ∃ₛ sa : AsmCore.SigAction, afterSyscallRegsOwn rb 0#64 ∗
    ptsTo (rb.regs.get .rdx) .full (AsmCore.SigAction.toBytes sa)) := by
  prep_sys_goal
  refine reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep hnr (fun _ _ h => X86.Model.syscall_standard_rt_sigaction h)
    (AtomSep.linuxStep_rt_sigaction_query_old hsig_pos hsig_le hact hold_ne hsz) ?_
  rintro ret fPost ⟨rfl, oldSa, rfl⟩
  exact X86.Model.pure_sep_intro_l rfl (X86.Model.bi_exists_intro_of oldSa .rfl)
/-- `rt_sigaction(signum, NULL, oldact, 8)` (`__NR_rt_sigaction = 13`) overwriting initialized `oldact`. -/
theorem step_syscall_rt_sigaction_query_old_ptsTo {oldBs : List (BitVec 8)} (hnr : rb.regs.get .rax = __NR_rt_sigaction)
    (hsig_pos : ((rb.regs.get .rdi).truncate 32).sle 0#32 = false) (hsig_le : ((rb.regs.get .rdi).truncate 32).toNat ≤ 64)
    (hact : rb.regs.get .rsi = 0#64) (hold_ne : rb.regs.get .rdx ≠ 0#64) (hold_len : oldBs.length = 32)
    (hsz : rb.regs.get .r10 = 8#64) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ ptsTo (rb.regs.get .rdx) .full oldBs) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    ∃ₛ sa : AsmCore.SigAction, afterSyscallRegsOwn rb 0#64 ∗
    ptsTo (rb.regs.get .rdx) .full (AsmCore.SigAction.toBytes sa)) := by
  prep_sys_goal
  refine reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep hnr (fun _ _ h => X86.Model.syscall_standard_rt_sigaction h)
    (AtomSep.linuxStep_rt_sigaction_query_old_ptsTo hsig_pos hsig_le hact hold_ne hold_len hsz) ?_
  rintro ret fPost ⟨rfl, oldSa, rfl⟩
  exact X86.Model.pure_sep_intro_l rfl (X86.Model.bi_exists_intro_of oldSa .rfl)
/-- `rt_sigaction(signum, NULL, oldact, 8)` with `sigActionsOwn acts` into uninitialized `oldact`: writes `AsmCore.SigAction.toBytes (acts (rb.regs.get .rdi).truncate 32)`. -/
theorem step_syscall_rt_sigaction_query_old_own {acts : BitVec 32 → AsmCore.SigAction}
    (hnr : rb.regs.get .rax = __NR_rt_sigaction) (hsig_pos : ((rb.regs.get .rdi).truncate 32).sle 0#32 = false)
    (hsig_le : ((rb.regs.get .rdi).truncate 32).toNat ≤ 64) (hact : rb.regs.get .rsi = 0#64) (hold_ne : rb.regs.get .rdx ≠ 0#64)
    (hsz : rb.regs.get .r10 = 8#64) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ sigActionsOwn acts ∗ ptsToUninit (rb.regs.get .rdx) 32) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb 0#64 ∗ sigActionsOwn acts ∗
    ptsTo (rb.regs.get .rdx) .full (AsmCore.SigAction.toBytes (acts ((rb.regs.get .rdi).truncate 32)))) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_rt_sigaction h) (AtomSep.linuxStep_rt_sigaction_query_old_own hsig_pos hsig_le hact hold_ne hsz)
/-- `rt_sigaction(signum, NULL, oldact, 8)` with `sigActionsOwn acts` overwriting initialized `oldact`. -/
theorem step_syscall_rt_sigaction_query_old_own_ptsTo {acts : BitVec 32 → AsmCore.SigAction} {oldBs : List (BitVec 8)}
    (hnr : rb.regs.get .rax = __NR_rt_sigaction) (hsig_pos : ((rb.regs.get .rdi).truncate 32).sle 0#32 = false)
    (hsig_le : ((rb.regs.get .rdi).truncate 32).toNat ≤ 64) (hact : rb.regs.get .rsi = 0#64) (hold_ne : rb.regs.get .rdx ≠ 0#64)
    (hold_len : oldBs.length = 32) (hsz : rb.regs.get .r10 = 8#64) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ sigActionsOwn acts ∗ ptsTo (rb.regs.get .rdx) .full oldBs)
    (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ afterSyscallRegsOwn rb 0#64 ∗ sigActionsOwn acts ∗
    ptsTo (rb.regs.get .rdx) .full (AsmCore.SigAction.toBytes (acts ((rb.regs.get .rdi).truncate 32)))) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_rt_sigaction h) (AtomSep.linuxStep_rt_sigaction_query_old_own_ptsTo hsig_pos hsig_le hact hold_ne hold_len hsz)
/-- `rt_sigaction(signum, act, NULL, 8)` (`__NR_rt_sigaction = 13`): installs a new disposition into `sigActionsOwn` (when `SIG_IGN` is not clearing a pending `SIGABRT`). -/
theorem step_syscall_rt_sigaction_set_null {acts : BitVec 32 → AsmCore.SigAction} {qAct : Dfrac} {actBs : List (BitVec 8)}
    (hnr : rb.regs.get .rax = __NR_rt_sigaction) (hact_ne : rb.regs.get .rsi ≠ 0#64)
    (hvalid : AtomSep.ValidRtSigactionSet ((rb.regs.get .rdi).truncate 32) actBs) (hold : rb.regs.get .rdx = 0#64)
    (hsz : rb.regs.get .r10 = 8#64) (hnoflush : (rb.regs.get .rdi).truncate 32 ≠ AsmCore.LINUX_SIGABRT ∨
    AsmCore.word64OfBytesLE actBs 0 ≠ AsmCore.SIG_IGN) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ sigActionsOwn acts ∗ ptsTo (rb.regs.get .rsi) qAct actBs)
    (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ afterSyscallRegsOwn rb 0#64 ∗
    sigActionsOwn (AtomSep.updateSigActions acts ((rb.regs.get .rdi).truncate 32)
    (AtomSep.evalRtSigactionUpdateAbi X86_UAPI_SA_FLAGS actBs)) ∗ ptsTo (rb.regs.get .rsi) qAct actBs) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_rt_sigaction h) (AtomSep.linuxStep_rt_sigaction_set_null hact_ne hvalid hold hsz hnoflush)
/-- `rt_sigaction(signum, act, oldact, 8)` into uninitialized `oldact` (non-`SIG_IGN` on `SIGABRT`). -/
theorem step_syscall_rt_sigaction_set_old {acts : BitVec 32 → AsmCore.SigAction} {qAct : Dfrac} {actBs : List (BitVec 8)}
    (hnr : rb.regs.get .rax = __NR_rt_sigaction) (hact_ne : rb.regs.get .rsi ≠ 0#64)
    (hvalid : AtomSep.ValidRtSigactionSet ((rb.regs.get .rdi).truncate 32) actBs) (hold_ne : rb.regs.get .rdx ≠ 0#64)
    (hsz : rb.regs.get .r10 = 8#64) (hnoflush : (rb.regs.get .rdi).truncate 32 ≠ AsmCore.LINUX_SIGABRT ∨
    AsmCore.word64OfBytesLE actBs 0 ≠ AsmCore.SIG_IGN) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb ∗ sigActionsOwn acts ∗
    ptsTo (rb.regs.get .rsi) qAct actBs ∗ ptsToUninit (rb.regs.get .rdx) 32) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb 0#64 ∗ sigActionsOwn (AtomSep.updateSigActions acts ((rb.regs.get .rdi).truncate 32)
    (AtomSep.evalRtSigactionUpdateAbi X86_UAPI_SA_FLAGS actBs)) ∗ ptsTo (rb.regs.get .rsi) qAct actBs ∗
    ptsTo (rb.regs.get .rdx) .full (AsmCore.SigAction.toBytes (acts ((rb.regs.get .rdi).truncate 32)))) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_rt_sigaction h) (AtomSep.linuxStep_rt_sigaction_set_old hact_ne hvalid hold_ne hsz hnoflush)
/-- `rt_sigaction(signum, act, oldact, 8)` overwriting initialized `oldact`. -/
theorem step_syscall_rt_sigaction_set_old_ptsTo {acts : BitVec 32 → AsmCore.SigAction} {qAct : Dfrac} {actBs oldBs : List (BitVec 8)}
    (hnr : rb.regs.get .rax = __NR_rt_sigaction) (hact_ne : rb.regs.get .rsi ≠ 0#64)
    (hvalid : AtomSep.ValidRtSigactionSet ((rb.regs.get .rdi).truncate 32) actBs) (hold_ne : rb.regs.get .rdx ≠ 0#64)
    (hold_len : oldBs.length = 32) (hsz : rb.regs.get .r10 = 8#64)
    (hnoflush : (rb.regs.get .rdi).truncate 32 ≠ AsmCore.LINUX_SIGABRT ∨ AsmCore.word64OfBytesLE actBs 0 ≠ AsmCore.SIG_IGN) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb ∗ sigActionsOwn acts ∗
    ptsTo (rb.regs.get .rsi) qAct actBs ∗ ptsTo (rb.regs.get .rdx) .full oldBs) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb 0#64 ∗ sigActionsOwn (AtomSep.updateSigActions acts ((rb.regs.get .rdi).truncate 32)
    (AtomSep.evalRtSigactionUpdateAbi X86_UAPI_SA_FLAGS actBs)) ∗ ptsTo (rb.regs.get .rsi) qAct actBs ∗
    ptsTo (rb.regs.get .rdx) .full (AsmCore.SigAction.toBytes (acts ((rb.regs.get .rdi).truncate 32)))) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_rt_sigaction h) (AtomSep.linuxStep_rt_sigaction_set_old_ptsTo hact_ne hvalid hold_ne hold_len hsz hnoflush)
/-- `rt_sigaction(signum, act, NULL, 8)` updating both `sigActionsOwn` and `sigPendingOwn` (handles `SIG_IGN` pending-signal discard as well as arbitrary dispositions). -/
theorem step_syscall_rt_sigaction_set_null_pending {acts : BitVec 32 → AsmCore.SigAction} {pend : BitVec 64} {qAct : Dfrac}
    {actBs : List (BitVec 8)} (hnr : rb.regs.get .rax = __NR_rt_sigaction) (hact_ne : rb.regs.get .rsi ≠ 0#64)
    (hvalid : AtomSep.ValidRtSigactionSet ((rb.regs.get .rdi).truncate 32) actBs) (hold : rb.regs.get .rdx = 0#64)
    (hsz : rb.regs.get .r10 = 8#64) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ sigActionsOwn acts ∗ sigPendingOwn pend ∗ ptsTo (rb.regs.get .rsi) qAct actBs)
    (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ afterSyscallRegsOwn rb 0#64 ∗
    sigActionsOwn (AtomSep.updateSigActions acts ((rb.regs.get .rdi).truncate 32)
    (AtomSep.evalRtSigactionUpdateAbi X86_UAPI_SA_FLAGS actBs)) ∗
    sigPendingOwn (AtomSep.evalRtSigactionPending ((rb.regs.get .rdi).truncate 32) pend actBs) ∗
    ptsTo (rb.regs.get .rsi) qAct actBs) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_rt_sigaction h) (AtomSep.linuxStep_rt_sigaction_set_null_pending hact_ne hvalid hold hsz)
/-- `rt_sigaction(signum, act, oldact, 8)` with `sigPendingOwn` into uninitialized `oldact`. -/
theorem step_syscall_rt_sigaction_set_old_pending {acts : BitVec 32 → AsmCore.SigAction} {pend : BitVec 64} {qAct : Dfrac}
    {actBs : List (BitVec 8)} (hnr : rb.regs.get .rax = __NR_rt_sigaction) (hact_ne : rb.regs.get .rsi ≠ 0#64)
    (hvalid : AtomSep.ValidRtSigactionSet ((rb.regs.get .rdi).truncate 32) actBs) (hold_ne : rb.regs.get .rdx ≠ 0#64)
    (hsz : rb.regs.get .r10 = 8#64) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ sigActionsOwn acts ∗ sigPendingOwn pend ∗
    ptsTo (rb.regs.get .rsi) qAct actBs ∗ ptsToUninit (rb.regs.get .rdx) 32) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb 0#64 ∗ sigActionsOwn (AtomSep.updateSigActions acts ((rb.regs.get .rdi).truncate 32)
    (AtomSep.evalRtSigactionUpdateAbi X86_UAPI_SA_FLAGS actBs)) ∗
    sigPendingOwn (AtomSep.evalRtSigactionPending ((rb.regs.get .rdi).truncate 32) pend actBs) ∗
    ptsTo (rb.regs.get .rsi) qAct actBs ∗
    ptsTo (rb.regs.get .rdx) .full (AsmCore.SigAction.toBytes (acts ((rb.regs.get .rdi).truncate 32)))) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_rt_sigaction h) (AtomSep.linuxStep_rt_sigaction_set_old_pending hact_ne hvalid hold_ne hsz)
/-- `rt_sigaction(signum, act, oldact, 8)` with `sigPendingOwn` overwriting initialized `oldact`. -/
theorem step_syscall_rt_sigaction_set_old_pending_ptsTo {acts : BitVec 32 → AsmCore.SigAction} {pend : BitVec 64} {qAct : Dfrac}
    {actBs oldBs : List (BitVec 8)} (hnr : rb.regs.get .rax = __NR_rt_sigaction) (hact_ne : rb.regs.get .rsi ≠ 0#64)
    (hvalid : AtomSep.ValidRtSigactionSet ((rb.regs.get .rdi).truncate 32) actBs) (hold_ne : rb.regs.get .rdx ≠ 0#64)
    (hold_len : oldBs.length = 32) (hsz : rb.regs.get .r10 = 8#64) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ sigActionsOwn acts ∗ sigPendingOwn pend ∗
    ptsTo (rb.regs.get .rsi) qAct actBs ∗ ptsTo (rb.regs.get .rdx) .full oldBs) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb 0#64 ∗ sigActionsOwn (AtomSep.updateSigActions acts ((rb.regs.get .rdi).truncate 32)
    (AtomSep.evalRtSigactionUpdateAbi X86_UAPI_SA_FLAGS actBs)) ∗
    sigPendingOwn (AtomSep.evalRtSigactionPending ((rb.regs.get .rdi).truncate 32) pend actBs) ∗
    ptsTo (rb.regs.get .rsi) qAct actBs ∗
    ptsTo (rb.regs.get .rdx) .full (AsmCore.SigAction.toBytes (acts ((rb.regs.get .rdi).truncate 32)))) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_rt_sigaction h) (AtomSep.linuxStep_rt_sigaction_set_old_pending_ptsTo hact_ne hvalid hold_ne hold_len hsz)
/-- `sigaltstack(NULL, NULL)` (`__NR_sigaltstack = 131`): no-op returning `0#64`. -/
theorem step_syscall_sigaltstack_query_null (hnr : rb.regs.get .rax = __NR_sigaltstack) (huss : rb.regs.get .rdi = 0#64)
    (huoss : rb.regs.get .rsi = 0#64) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb 0#64) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep_empty <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_sigaltstack h) (AtomSep.linuxStep_sigaltstack_query_null huss huoss)
/-- `sigaltstack(NULL, uoss)` (`__NR_sigaltstack = 131`) into uninitialized 24-byte `uoss`. -/
theorem step_syscall_sigaltstack_query_uoss {sas : AsmCore.SigAltStack} (hnr : rb.regs.get .rax = __NR_sigaltstack)
    (huss : rb.regs.get .rdi = 0#64) (huoss_ne : rb.regs.get .rsi ≠ 0#64) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ sigAltStackOwn sas ∗ ptsToUninit (rb.regs.get .rsi) 24) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb 0#64 ∗
    sigAltStackOwn sas ∗ ptsTo (rb.regs.get .rsi) .full (sas.toBytes (rb.regs.get .rsp))) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_sigaltstack h) (AtomSep.linuxStep_sigaltstack_query_uoss huss huoss_ne)
/-- `sigaltstack(NULL, uoss)` (`__NR_sigaltstack = 131`) overwriting initialized 24-byte `uoss`. -/
theorem step_syscall_sigaltstack_query_uoss_ptsTo {sas : AsmCore.SigAltStack} {oldBs : List (BitVec 8)}
    (hnr : rb.regs.get .rax = __NR_sigaltstack) (huss : rb.regs.get .rdi = 0#64) (huoss_ne : rb.regs.get .rsi ≠ 0#64)
    (huoss_len : oldBs.length = 24) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ sigAltStackOwn sas ∗ ptsTo (rb.regs.get .rsi) .full oldBs)
    (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ afterSyscallRegsOwn rb 0#64 ∗
    sigAltStackOwn sas ∗ ptsTo (rb.regs.get .rsi) .full (sas.toBytes (rb.regs.get .rsp))) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_sigaltstack h) (AtomSep.linuxStep_sigaltstack_query_uoss_ptsTo huss huoss_ne huoss_len)
/-- `sigaltstack(uss, NULL)` (`__NR_sigaltstack = 131`): updates `sigAltStackOwn`. -/
theorem step_syscall_sigaltstack_set_null {sas : AsmCore.SigAltStack} {qUss : Dfrac} {ussBs : List (BitVec 8)}
    (hnr : rb.regs.get .rax = __NR_sigaltstack) (huss_ne : rb.regs.get .rdi ≠ 0#64)
    (hvalid : AtomSep.ValidSigAltStackSetAbi X86_MINSIGSTKSZ.toNat sas (rb.regs.get .rsp) ussBs)
    (huoss : rb.regs.get .rsi = 0#64) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ sigAltStackOwn sas ∗ ptsTo (rb.regs.get .rdi) qUss ussBs)
    (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ afterSyscallRegsOwn rb 0#64 ∗
    sigAltStackOwn (AtomSep.evalSigAltStackUpdate ussBs) ∗ ptsTo (rb.regs.get .rdi) qUss ussBs) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_sigaltstack h) (AtomSep.linuxStep_sigaltstack_set_null huss_ne hvalid huoss)
/-- `sigaltstack(uss, uoss)` (`__NR_sigaltstack = 131`) saving old stack into uninitialized `uoss`. -/
theorem step_syscall_sigaltstack_set_uoss {sas : AsmCore.SigAltStack} {qUss : Dfrac} {ussBs : List (BitVec 8)}
    (hnr : rb.regs.get .rax = __NR_sigaltstack) (huss_ne : rb.regs.get .rdi ≠ 0#64)
    (hvalid : AtomSep.ValidSigAltStackSetAbi X86_MINSIGSTKSZ.toNat sas (rb.regs.get .rsp) ussBs)
    (huoss_ne : rb.regs.get .rsi ≠ 0#64) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb ∗ sigAltStackOwn sas ∗
    ptsTo (rb.regs.get .rdi) qUss ussBs ∗ ptsToUninit (rb.regs.get .rsi) 24) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb 0#64 ∗ sigAltStackOwn (AtomSep.evalSigAltStackUpdate ussBs) ∗
    ptsTo (rb.regs.get .rdi) qUss ussBs ∗ ptsTo (rb.regs.get .rsi) .full (sas.toBytes (rb.regs.get .rsp))) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_sigaltstack h) (AtomSep.linuxStep_sigaltstack_set_uoss huss_ne hvalid huoss_ne)
/-- `sigaltstack(uss, uoss)` (`__NR_sigaltstack = 131`) overwriting initialized `uoss`. -/
theorem step_syscall_sigaltstack_set_uoss_ptsTo {sas : AsmCore.SigAltStack} {qUss : Dfrac} {ussBs oldBs : List (BitVec 8)}
    (hnr : rb.regs.get .rax = __NR_sigaltstack) (huss_ne : rb.regs.get .rdi ≠ 0#64)
    (hvalid : AtomSep.ValidSigAltStackSetAbi X86_MINSIGSTKSZ.toNat sas (rb.regs.get .rsp) ussBs)
    (huoss_ne : rb.regs.get .rsi ≠ 0#64) (huoss_len : oldBs.length = 24) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb ∗ sigAltStackOwn sas ∗
    ptsTo (rb.regs.get .rdi) qUss ussBs ∗ ptsTo (rb.regs.get .rsi) .full oldBs) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb 0#64 ∗ sigAltStackOwn (AtomSep.evalSigAltStackUpdate ussBs) ∗
    ptsTo (rb.regs.get .rdi) qUss ussBs ∗ ptsTo (rb.regs.get .rsi) .full (sas.toBytes (rb.regs.get .rsp))) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_sigaltstack h) (AtomSep.linuxStep_sigaltstack_set_uoss_ptsTo huss_ne hvalid huoss_ne huoss_len)
/-- `rt_sigprocmask(how, NULL, NULL, 8)` (`__NR_rt_sigprocmask = 14`): no-op returning `0#64`. -/
theorem step_syscall_rt_sigprocmask_query (hnr : rb.regs.get .rax = __NR_rt_sigprocmask) (hset : rb.regs.get .rsi = 0#64)
    (hold : rb.regs.get .rdx = 0#64) (hsz : rb.regs.get .r10 = 8#64) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb 0#64) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep_empty <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_rt_sigprocmask h) (AtomSep.linuxStep_rt_sigprocmask_query hset hold hsz)
/-- `rt_sigprocmask(how, NULL, oldset, 8)` into uninitialized 8-byte `oldset` without `sigMaskOwn`. -/
theorem step_syscall_rt_sigprocmask_query_old (hnr : rb.regs.get .rax = __NR_rt_sigprocmask) (hset : rb.regs.get .rsi = 0#64)
    (hold_ne : rb.regs.get .rdx ≠ 0#64) (hsz : rb.regs.get .r10 = 8#64) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ ptsToUninit (rb.regs.get .rdx) 8) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ ∃ₛ m : BitVec 64,
    afterSyscallRegsOwn rb 0#64 ∗ ptsTo (rb.regs.get .rdx) .full (AsmCore.leBytes64 m)) := by
  prep_sys_goal
  refine reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep hnr (fun _ _ h => X86.Model.syscall_standard_rt_sigprocmask h)
    (AtomSep.linuxStep_rt_sigprocmask_query_old hset hold_ne hsz) ?_
  rintro ret fPost ⟨rfl, mask, rfl⟩
  exact X86.Model.pure_sep_intro_l rfl (X86.Model.bi_exists_intro_of mask .rfl)
/-- `rt_sigprocmask(how, NULL, oldset, 8)` overwriting initialized 8-byte `oldset`. -/
theorem step_syscall_rt_sigprocmask_query_old_ptsTo {oldBs : List (BitVec 8)} (hnr : rb.regs.get .rax = __NR_rt_sigprocmask)
    (hset : rb.regs.get .rsi = 0#64) (hold_ne : rb.regs.get .rdx ≠ 0#64) (hold_len : oldBs.length = 8)
    (hsz : rb.regs.get .r10 = 8#64) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ ptsTo (rb.regs.get .rdx) .full oldBs) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ ∃ₛ m : BitVec 64,
    afterSyscallRegsOwn rb 0#64 ∗ ptsTo (rb.regs.get .rdx) .full (AsmCore.leBytes64 m)) := by
  prep_sys_goal
  refine reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep hnr (fun _ _ h => X86.Model.syscall_standard_rt_sigprocmask h)
    (AtomSep.linuxStep_rt_sigprocmask_query_old_ptsTo hset hold_ne hold_len hsz) ?_
  rintro ret fPost ⟨rfl, mask, rfl⟩
  exact X86.Model.pure_sep_intro_l rfl (X86.Model.bi_exists_intro_of mask .rfl)
/-- `rt_sigprocmask(how, NULL, oldset, 8)` with `sigMaskOwn mask` into uninitialized `oldset`. -/
theorem step_syscall_rt_sigprocmask_query_old_own {mask : BitVec 64} (hnr : rb.regs.get .rax = __NR_rt_sigprocmask)
    (hset : rb.regs.get .rsi = 0#64) (hold_ne : rb.regs.get .rdx ≠ 0#64) (hsz : rb.regs.get .r10 = 8#64) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ sigMaskOwn mask ∗ ptsToUninit (rb.regs.get .rdx) 8) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb 0#64 ∗ sigMaskOwn mask ∗ ptsTo (rb.regs.get .rdx) .full (AsmCore.leBytes64 mask)) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_rt_sigprocmask h) (AtomSep.linuxStep_rt_sigprocmask_query_old_own hset hold_ne hsz)
/-- `rt_sigprocmask(how, NULL, oldset, 8)` with `sigMaskOwn mask` overwriting initialized `oldset`. -/
theorem step_syscall_rt_sigprocmask_query_old_own_ptsTo {mask : BitVec 64} {oldBs : List (BitVec 8)}
    (hnr : rb.regs.get .rax = __NR_rt_sigprocmask) (hset : rb.regs.get .rsi = 0#64) (hold_ne : rb.regs.get .rdx ≠ 0#64)
    (hold_len : oldBs.length = 8) (hsz : rb.regs.get .r10 = 8#64) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ sigMaskOwn mask ∗ ptsTo (rb.regs.get .rdx) .full oldBs) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb 0#64 ∗ sigMaskOwn mask ∗ ptsTo (rb.regs.get .rdx) .full (AsmCore.leBytes64 mask)) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_rt_sigprocmask h) (AtomSep.linuxStep_rt_sigprocmask_query_old_own_ptsTo hset hold_ne hold_len hsz)
/-- `rt_sigprocmask(how, set, NULL, 8)` updating `sigMaskOwn` when no pending signal becomes unblocked. -/
theorem step_syscall_rt_sigprocmask_set_mask {mask pend : BitVec 64} {qSet : Dfrac} {setBs : List (BitVec 8)}
    (hnr : rb.regs.get .rax = __NR_rt_sigprocmask) (hhow : AtomSep.ValidRtSigprocmaskHow ((rb.regs.get .rdi).truncate 32))
    (hset_ne : rb.regs.get .rsi ≠ 0#64) (hset_len : setBs.length = 8) (hold : rb.regs.get .rdx = 0#64)
    (hsz : rb.regs.get .r10 = 8#64)
    (hno_deliv : (pend &&& ~~~AtomSep.evalRtSigprocmaskUpdate ((rb.regs.get .rdi).truncate 32) mask setBs) = 0#64) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ sigMaskOwn mask ∗ sigPendingOwn pend ∗ ptsTo (rb.regs.get .rsi) qSet setBs)
    (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ afterSyscallRegsOwn rb 0#64 ∗
    sigMaskOwn (AtomSep.evalRtSigprocmaskUpdate ((rb.regs.get .rdi).truncate 32) mask setBs) ∗
    sigPendingOwn pend ∗ ptsTo (rb.regs.get .rsi) qSet setBs) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_rt_sigprocmask h) (AtomSep.linuxStep_rt_sigprocmask_set_mask hhow hset_ne hset_len hold hsz hno_deliv)
/-- `rt_sigprocmask(how, set, oldset, 8)` into uninitialized `oldset` (no unblocked pending signal). -/
theorem step_syscall_rt_sigprocmask_set_mask_old {mask pend : BitVec 64} {qSet : Dfrac} {setBs : List (BitVec 8)}
    (hnr : rb.regs.get .rax = __NR_rt_sigprocmask) (hhow : AtomSep.ValidRtSigprocmaskHow ((rb.regs.get .rdi).truncate 32))
    (hset_ne : rb.regs.get .rsi ≠ 0#64) (hset_len : setBs.length = 8) (hold_ne : rb.regs.get .rdx ≠ 0#64)
    (hsz : rb.regs.get .r10 = 8#64)
    (hno_deliv : (pend &&& ~~~AtomSep.evalRtSigprocmaskUpdate ((rb.regs.get .rdi).truncate 32) mask setBs) = 0#64) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ sigMaskOwn mask ∗ sigPendingOwn pend ∗
    ptsTo (rb.regs.get .rsi) qSet setBs ∗ ptsToUninit (rb.regs.get .rdx) 8) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb 0#64 ∗
    sigMaskOwn (AtomSep.evalRtSigprocmaskUpdate ((rb.regs.get .rdi).truncate 32) mask setBs) ∗
    sigPendingOwn pend ∗ ptsTo (rb.regs.get .rsi) qSet setBs ∗ ptsTo (rb.regs.get .rdx) .full (AsmCore.leBytes64 mask)) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_rt_sigprocmask h) (AtomSep.linuxStep_rt_sigprocmask_set_mask_old hhow hset_ne hset_len hold_ne hsz hno_deliv)
/-- `rt_sigprocmask(how, set, oldset, 8)` overwriting initialized `oldset` (no unblocked pending signal). -/
theorem step_syscall_rt_sigprocmask_set_mask_old_ptsTo {mask pend : BitVec 64} {qSet : Dfrac} {setBs oldBs : List (BitVec 8)}
    (hnr : rb.regs.get .rax = __NR_rt_sigprocmask) (hhow : AtomSep.ValidRtSigprocmaskHow ((rb.regs.get .rdi).truncate 32))
    (hset_ne : rb.regs.get .rsi ≠ 0#64) (hset_len : setBs.length = 8) (hold_ne : rb.regs.get .rdx ≠ 0#64)
    (hold_len : oldBs.length = 8) (hsz : rb.regs.get .r10 = 8#64)
    (hno_deliv : (pend &&& ~~~AtomSep.evalRtSigprocmaskUpdate ((rb.regs.get .rdi).truncate 32) mask setBs) = 0#64) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ sigMaskOwn mask ∗ sigPendingOwn pend ∗
    ptsTo (rb.regs.get .rsi) qSet setBs ∗ ptsTo (rb.regs.get .rdx) .full oldBs) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb 0#64 ∗
    sigMaskOwn (AtomSep.evalRtSigprocmaskUpdate ((rb.regs.get .rdi).truncate 32) mask setBs) ∗
    sigPendingOwn pend ∗ ptsTo (rb.regs.get .rsi) qSet setBs ∗ ptsTo (rb.regs.get .rdx) .full (AsmCore.leBytes64 mask)) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_rt_sigprocmask h) (AtomSep.linuxStep_rt_sigprocmask_set_mask_old_ptsTo hhow hset_ne hset_len hold_ne hold_len hsz hno_deliv)
/-- `rt_sigprocmask(SIG_UNBLOCK, set, NULL, 8)` unblocking only non-`SIGABRT` bits without requiring `sigPendingOwn` (preserves the invariant that only `SIGABRT` can be pending). -/
theorem step_syscall_rt_sigprocmask_unblock_nonabrt {mask : BitVec 64} {qSet : Dfrac} {setBs : List (BitVec 8)}
    (hnr : rb.regs.get .rax = __NR_rt_sigprocmask) (hhow : (rb.regs.get .rdi).truncate 32 = 1#32)
    (hset_ne : rb.regs.get .rsi ≠ 0#64) (hset_len : setBs.length = 8) (hold : rb.regs.get .rdx = 0#64)
    (hsz : rb.regs.get .r10 = 8#64) (hnoabrt : (AsmCore.word64OfBytesLE setBs 0 &&& AsmCore.SIGABRT_MASK) = 0#64) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ sigMaskOwn mask ∗ ptsTo (rb.regs.get .rsi) qSet setBs) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb 0#64 ∗
    sigMaskOwn ((mask &&& ~~~AsmCore.word64OfBytesLE setBs 0) &&& ~~~AsmCore.SIG_UNBLOCKABLE_MASK) ∗
    ptsTo (rb.regs.get .rsi) qSet setBs) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_rt_sigprocmask h) (AtomSep.linuxStep_rt_sigprocmask_unblock_nonabrt hhow hset_ne hset_len hold hsz hnoabrt)
/-- `rt_sigprocmask(how, set, NULL, 8)` synchronously delivering a pending `SIGABRT` under `SIG_DFL` (terminating cleanly with `exitCode = 134#64`, `signal = some 6`). -/
theorem step_syscall_rt_sigprocmask_deliver_sigabrt {acts : BitVec 32 → AsmCore.SigAction} {mask pend : BitVec 64}
    {qSet qFs : Dfrac} {setBs outBs errBs : List (BitVec 8)}
    {entries : AsmCore.FsPath → Option AsmCore.FsEntry} {post : BitVec 64 → SepProp}
    (hnr : rb.regs.get .rax = __NR_rt_sigprocmask) (hhow : AtomSep.ValidRtSigprocmaskHow ((rb.regs.get .rdi).truncate 32))
    (hset_ne : rb.regs.get .rsi ≠ 0#64) (hset_len : setBs.length = 8) (hold : rb.regs.get .rdx = 0#64)
    (hsz : rb.regs.get .r10 = 8#64)
    (hdeliv : (pend &&& ~~~AtomSep.evalRtSigprocmaskUpdate ((rb.regs.get .rdi).truncate 32) mask setBs) = AsmCore.SIGABRT_MASK)
    (hdfl : (acts AsmCore.LINUX_SIGABRT).handler = AsmCore.SIG_DFL) (hexit : ∀ fs : AsmCore.FsState, fs.entries = entries →
    onExit { exitCode := 134#64, signal := some 6, stdout := outBs, stderr := errBs, fs := fs }) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ sigActionsOwn acts ∗ sigMaskOwn mask ∗
    sigPendingOwn pend ∗ ptsTo (rb.regs.get .rsi) qSet setBs ∗ stdoutOwn outBs ∗ stderrOwn errBs ∗ fsOwn qFs entries) post := by
  prep_sys_goal; exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep hnr (fun _ _ h => X86.Model.syscall_standard_rt_sigprocmask h) (AtomSep.linuxStep_rt_sigprocmask_deliver_sigabrt (post := fun _ _ => False) hhow hset_ne hset_len hold hsz hdeliv hdfl hexit) (fun _ _ hf => False.elim hf)
/-- `rt_sigprocmask(how, set, oldset, 8)` with uninitialized `oldset`, synchronously delivering pending `SIGABRT` under `SIG_DFL`. -/
theorem step_syscall_rt_sigprocmask_deliver_sigabrt_old {acts : BitVec 32 → AsmCore.SigAction} {mask pend : BitVec 64}
    {qSet qFs : Dfrac} {setBs outBs errBs : List (BitVec 8)}
    {entries : AsmCore.FsPath → Option AsmCore.FsEntry} {post : BitVec 64 → SepProp}
    (hnr : rb.regs.get .rax = __NR_rt_sigprocmask) (hhow : AtomSep.ValidRtSigprocmaskHow ((rb.regs.get .rdi).truncate 32))
    (hset_ne : rb.regs.get .rsi ≠ 0#64) (hset_len : setBs.length = 8) (hold_ne : rb.regs.get .rdx ≠ 0#64)
    (hsz : rb.regs.get .r10 = 8#64)
    (hdeliv : (pend &&& ~~~AtomSep.evalRtSigprocmaskUpdate ((rb.regs.get .rdi).truncate 32) mask setBs) = AsmCore.SIGABRT_MASK)
    (hdfl : (acts AsmCore.LINUX_SIGABRT).handler = AsmCore.SIG_DFL) (hexit : ∀ fs : AsmCore.FsState, fs.entries = entries →
    onExit { exitCode := 134#64, signal := some 6, stdout := outBs, stderr := errBs, fs := fs }) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ sigActionsOwn acts ∗ sigMaskOwn mask ∗
    sigPendingOwn pend ∗ ptsTo (rb.regs.get .rsi) qSet setBs ∗ stdoutOwn outBs ∗ stderrOwn errBs ∗ fsOwn qFs entries ∗
    ptsToUninit (rb.regs.get .rdx) 8) post := by
  prep_sys_goal; exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep hnr (fun _ _ h => X86.Model.syscall_standard_rt_sigprocmask h) (AtomSep.linuxStep_rt_sigprocmask_deliver_sigabrt_old (post := fun _ _ => False) hhow hset_ne hset_len hold_ne hsz hdeliv hdfl hexit) (fun _ _ hf => False.elim hf)
/-- `rt_sigprocmask(how, set, oldset, 8)` with initialized `oldset`, synchronously delivering pending `SIGABRT` under `SIG_DFL`. -/
theorem step_syscall_rt_sigprocmask_deliver_sigabrt_old_ptsTo {acts : BitVec 32 → AsmCore.SigAction} {mask pend : BitVec 64}
    {qSet qFs : Dfrac} {setBs oldBs outBs errBs : List (BitVec 8)}
    {entries : AsmCore.FsPath → Option AsmCore.FsEntry} {post : BitVec 64 → SepProp}
    (hnr : rb.regs.get .rax = __NR_rt_sigprocmask) (hhow : AtomSep.ValidRtSigprocmaskHow ((rb.regs.get .rdi).truncate 32))
    (hset_ne : rb.regs.get .rsi ≠ 0#64) (hset_len : setBs.length = 8) (hold_ne : rb.regs.get .rdx ≠ 0#64)
    (hold_len : oldBs.length = 8) (hsz : rb.regs.get .r10 = 8#64)
    (hdeliv : (pend &&& ~~~AtomSep.evalRtSigprocmaskUpdate ((rb.regs.get .rdi).truncate 32) mask setBs) = AsmCore.SIGABRT_MASK)
    (hdfl : (acts AsmCore.LINUX_SIGABRT).handler = AsmCore.SIG_DFL) (hexit : ∀ fs : AsmCore.FsState, fs.entries = entries →
    onExit { exitCode := 134#64, signal := some 6, stdout := outBs, stderr := errBs, fs := fs }) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ sigActionsOwn acts ∗ sigMaskOwn mask ∗
    sigPendingOwn pend ∗ ptsTo (rb.regs.get .rsi) qSet setBs ∗ stdoutOwn outBs ∗ stderrOwn errBs ∗ fsOwn qFs entries ∗
    ptsTo (rb.regs.get .rdx) .full oldBs) post := by
  prep_sys_goal; exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep hnr (fun _ _ h => X86.Model.syscall_standard_rt_sigprocmask h) (AtomSep.linuxStep_rt_sigprocmask_deliver_sigabrt_old_ptsTo (post := fun _ _ => False) hhow hset_ne hset_len hold_ne hold_len hsz hdeliv hdfl hexit) (fun _ _ hf => False.elim hf)
/-- `tkill(1, 0)` (`__NR_tkill = 200`): signal-0 liveness check returning `0#64`. -/
theorem step_syscall_tkill_zero (hnr : rb.regs.get .rax = __NR_tkill) (htid : (rb.regs.get .rdi).truncate 32 = 1#32)
    (hsig : (rb.regs.get .rsi).truncate 32 = 0#32) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb 0#64) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep_empty <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_tkill h) (AtomSep.linuxStep_tkill_zero htid hsig)
/-- `tgkill(1, 1, 0)` (`__NR_tgkill = 234`): signal-0 liveness check returning `0#64`. -/
theorem step_syscall_tgkill_zero (hnr : rb.regs.get .rax = __NR_tgkill) (htgid : (rb.regs.get .rdi).truncate 32 = 1#32)
    (htid : (rb.regs.get .rsi).truncate 32 = 1#32) (hsig : (rb.regs.get .rdx).truncate 32 = 0#32) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb 0#64) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep_empty <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_tgkill h) (AtomSep.linuxStep_tgkill_zero htgid htid hsig)
/-- `tkill(1, SIGABRT)` while `SIGABRT` is blocked: queues `SIGABRT_MASK` into `sigPendingOwn`. -/
theorem step_syscall_tkill_sigabrt_blocked {mask pend : BitVec 64} (hnr : rb.regs.get .rax = __NR_tkill)
    (htid : (rb.regs.get .rdi).truncate 32 = 1#32) (hsig : (rb.regs.get .rsi).truncate 32 = AsmCore.LINUX_SIGABRT)
    (hblk : (mask &&& AsmCore.SIGABRT_MASK) ≠ 0#64) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ sigMaskOwn mask ∗ sigPendingOwn pend) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb 0#64 ∗ sigMaskOwn mask ∗ sigPendingOwn (pend ||| AsmCore.SIGABRT_MASK)) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_tkill h) (AtomSep.linuxStep_tkill_sigabrt_blocked htid hsig hblk)
/-- `tgkill(1, 1, SIGABRT)` while `SIGABRT` is blocked: queues `SIGABRT_MASK` into `sigPendingOwn`. -/
theorem step_syscall_tgkill_sigabrt_blocked {mask pend : BitVec 64} (hnr : rb.regs.get .rax = __NR_tgkill)
    (htgid : (rb.regs.get .rdi).truncate 32 = 1#32) (htid : (rb.regs.get .rsi).truncate 32 = 1#32)
    (hsig : (rb.regs.get .rdx).truncate 32 = AsmCore.LINUX_SIGABRT) (hblk : (mask &&& AsmCore.SIGABRT_MASK) ≠ 0#64) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ sigMaskOwn mask ∗ sigPendingOwn pend) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb 0#64 ∗ sigMaskOwn mask ∗ sigPendingOwn (pend ||| AsmCore.SIGABRT_MASK)) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_tgkill h) (AtomSep.linuxStep_tgkill_sigabrt_blocked htgid htid hsig hblk)
/-- `tkill(1, SIGABRT)` when unblocked and disposition is `SIG_IGN`: returns `0#64`. -/
theorem step_syscall_tkill_ign {acts : BitVec 32 → AsmCore.SigAction} {mask : BitVec 64} (hnr : rb.regs.get .rax = __NR_tkill)
    (htid : (rb.regs.get .rdi).truncate 32 = 1#32) (hsig : (rb.regs.get .rsi).truncate 32 = AsmCore.LINUX_SIGABRT)
    (hunblk : (mask &&& AsmCore.SIGABRT_MASK) = 0#64) (hign : (acts AsmCore.LINUX_SIGABRT).handler = AsmCore.SIG_IGN) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ sigActionsOwn acts ∗ sigMaskOwn mask) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb 0#64 ∗ sigActionsOwn acts ∗ sigMaskOwn mask) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_tkill h) (AtomSep.linuxStep_tkill_ign htid hsig hunblk hign)
/-- `tgkill(1, 1, SIGABRT)` when unblocked and disposition is `SIG_IGN`: returns `0#64`. -/
theorem step_syscall_tgkill_ign {acts : BitVec 32 → AsmCore.SigAction} {mask : BitVec 64} (hnr : rb.regs.get .rax = __NR_tgkill)
    (htgid : (rb.regs.get .rdi).truncate 32 = 1#32) (htid : (rb.regs.get .rsi).truncate 32 = 1#32)
    (hsig : (rb.regs.get .rdx).truncate 32 = AsmCore.LINUX_SIGABRT) (hunblk : (mask &&& AsmCore.SIGABRT_MASK) = 0#64)
    (hign : (acts AsmCore.LINUX_SIGABRT).handler = AsmCore.SIG_IGN) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ sigActionsOwn acts ∗ sigMaskOwn mask) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb 0#64 ∗ sigActionsOwn acts ∗ sigMaskOwn mask) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_tgkill h) (AtomSep.linuxStep_tgkill_ign htgid htid hsig hunblk hign)
/-- `tkill(1, SIGABRT)` when unblocked with `SIG_DFL`: terminates with `exitCode = 134#64`, `signal = some 6`. -/
theorem step_syscall_tkill_deliver_sigabrt {acts : BitVec 32 → AsmCore.SigAction} {mask : BitVec 64}
    {outBs errBs : List (BitVec 8)} {qFs : Dfrac} {entries : AsmCore.FsPath → Option AsmCore.FsEntry} {post : BitVec 64 → SepProp}
    (hnr : rb.regs.get .rax = __NR_tkill) (htid : (rb.regs.get .rdi).truncate 32 = 1#32)
    (hsig : (rb.regs.get .rsi).truncate 32 = AsmCore.LINUX_SIGABRT) (hunblk : (mask &&& AsmCore.SIGABRT_MASK) = 0#64)
    (hdfl : (acts AsmCore.LINUX_SIGABRT).handler = AsmCore.SIG_DFL) (hexit : ∀ fs : AsmCore.FsState, fs.entries = entries →
    onExit { exitCode := 134#64, signal := some 6, stdout := outBs, stderr := errBs, fs := fs }) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ sigActionsOwn acts ∗ sigMaskOwn mask ∗
    stdoutOwn outBs ∗ stderrOwn errBs ∗ fsOwn qFs entries) post := by
  prep_sys_goal; exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep hnr (fun _ _ h => X86.Model.syscall_standard_tkill h) (AtomSep.linuxStep_tkill_deliver_sigabrt (post := fun _ _ => False) htid hsig hunblk hdfl hexit) (fun _ _ hf => False.elim hf)
/-- `tgkill(1, 1, SIGABRT)` when unblocked with `SIG_DFL`: terminates with `exitCode = 134#64`, `signal = some 6`. -/
theorem step_syscall_tgkill_deliver_sigabrt {acts : BitVec 32 → AsmCore.SigAction} {mask : BitVec 64}
    {outBs errBs : List (BitVec 8)} {qFs : Dfrac} {entries : AsmCore.FsPath → Option AsmCore.FsEntry} {post : BitVec 64 → SepProp}
    (hnr : rb.regs.get .rax = __NR_tgkill) (htgid : (rb.regs.get .rdi).truncate 32 = 1#32)
    (htid : (rb.regs.get .rsi).truncate 32 = 1#32) (hsig : (rb.regs.get .rdx).truncate 32 = AsmCore.LINUX_SIGABRT)
    (hunblk : (mask &&& AsmCore.SIGABRT_MASK) = 0#64) (hdfl : (acts AsmCore.LINUX_SIGABRT).handler = AsmCore.SIG_DFL)
    (hexit : ∀ fs : AsmCore.FsState, fs.entries = entries →
    onExit { exitCode := 134#64, signal := some 6, stdout := outBs, stderr := errBs, fs := fs }) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ sigActionsOwn acts ∗ sigMaskOwn mask ∗
    stdoutOwn outBs ∗ stderrOwn errBs ∗ fsOwn qFs entries) post := by
  prep_sys_goal; exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep hnr (fun _ _ h => X86.Model.syscall_standard_tgkill h) (AtomSep.linuxStep_tgkill_deliver_sigabrt (post := fun _ _ => False) htgid htid hsig hunblk hdfl hexit) (fun _ _ hf => False.elim hf)

/-! ### I/O, Poll, & Oracle Syscall Rules (`ioctl`, `fcntl`, `poll`, `ppoll`, `clock_gettime`, `getrandom`, `sched_getaffinity`) -/

/-- `ioctl(fd, cmd, arg)` (`__NR_ioctl = 16`) with a terminal-only command (e.g. `TIOCGWINSZ`, `TCGETS`) on a regular file `fdOwn`: returns `-ENOTTY` without modifying memory or OS state. -/
theorem step_syscall_ioctl_file {fd : BitVec 64} {q : Dfrac} {entry : AsmCore.FdEntry} (hnr : rb.regs.get .rax = __NR_ioctl)
    (hnonneg : ((rb.regs.get .rdi).truncate 32).slt 0#32 = false) (hfd : ((rb.regs.get .rdi).truncate 32).zeroExtend 64 = fd)
    (hkind : entry.kind = .localFile) (hcmd : AsmCore.isTtyOnlyIoctl ((rb.regs.get .rsi).truncate 32) = true) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb ∗ fdOwn fd q entry)
    (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ afterSyscallRegsOwn rb (-AsmCore.ENOTTY) ∗ fdOwn fd q entry) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_ioctl h) (AtomSep.linuxStep_ioctl_file hnonneg hfd hkind hcmd)
/-- `ioctl(fd, ...)` (`__NR_ioctl = 16`) with negative 32-bit `fd`: returns `-EBADF`. -/
theorem step_syscall_ioctl_neg_ebadf (hnr : rb.regs.get .rax = __NR_ioctl)
    (hneg : ((rb.regs.get .rdi).truncate 32).slt 0#32 = true) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb (-AsmCore.EBADF)) := by
  unseal_exec
  have h := reachesRaw_of_syscallStep_empty <| X86.Model.step_syscall_ioctl_neg_ebadf_raw
    (onExit := onExit) (oom := oom) (onFault := onFault) (pc := pc) (rb := rb) hnr hneg
  simpa only [X86.Model.syscallBytes, syscallBytes, X86.Model.ownFragAfterSyscall, X86.Model.afterSyscallRegs, afterSyscallRegs] using h
/-- `ioctl(fd, FIOCLEX | FIONCLEX)` (`__NR_ioctl = 16`) on a local file/directory descriptor: updates `desc.cloexec` and returns `0#64`. -/
theorem step_syscall_ioctl_cloexec {fd : BitVec 64} {desc : AsmCore.FdEntry} (hnr : rb.regs.get .rax = __NR_ioctl)
    (hnonneg : ((rb.regs.get .rdi).truncate 32).slt 0#32 = false) (hfd : ((rb.regs.get .rdi).truncate 32).zeroExtend 64 = fd)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir) (hcmd : (rb.regs.get .rsi).truncate 32 = AsmCore.FIOCLEX_W32 ∨
    (rb.regs.get .rsi).truncate 32 = AsmCore.FIONCLEX_W32) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb ∗ fdOwn fd .full desc)
    (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ afterSyscallRegsOwn rb 0#64 ∗
    fdOwn fd .full { desc with cloexec := (rb.regs.get .rsi).truncate 32 == AsmCore.FIOCLEX_W32 }) := by
  unseal_exec
  have h := reachesRaw_of_syscallStep <| X86.Model.step_syscall_ioctl_cloexec_raw
    (onExit := onExit) (oom := oom) (onFault := onFault) (pc := pc) (rb := rb)
    (fd := fd) (desc := desc) hnr hnonneg hfd hkind hcmd
  simpa only [X86.World.ofLinux_op, X86.World.ownFrag_op, X86.Model.syscallBytes, syscallBytes,
    X86.Model.ownFragAfterSyscall, X86.Model.afterSyscallRegs, afterSyscallRegs] using h
/-- `ioctl(fd, FIONREAD, arg)` (`__NR_ioctl = 16`) on a regular file into uninitialized 4-byte `arg`: writes `leBytes32 (fileSize - offset)` and returns `0#64`. -/
theorem step_syscall_ioctl_fionread_uninit {fd : BitVec 64} {qFd qFs : Dfrac} {desc : AsmCore.FdEntry}
    {tree : AsmCore.FsTree} (hnr : rb.regs.get .rax = __NR_ioctl)
    (hnonneg : ((rb.regs.get .rdi).truncate 32).slt 0#32 = false) (hfd : ((rb.regs.get .rdi).truncate 32).zeroExtend 64 = fd)
    (hkind : desc.kind = .localFile) (hcmd : (rb.regs.get .rsi).truncate 32 = AsmCore.FIONREAD_W32) :
    let avail : BitVec 32 := BitVec.ofNat 32 ((tree.inodes desc.ino).map (·.content.size) |>.getD 0) -
    BitVec.ofNat 32 desc.offset
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ fdOwn fd qFd desc ∗ fsTreeOwn qFs tree ∗ ptsToUninit (rb.regs.get .rdx) 4)
    (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ afterSyscallRegsOwn rb 0#64 ∗ fdOwn fd qFd desc ∗ fsTreeOwn qFs tree ∗
    ptsTo (rb.regs.get .rdx) .full (AsmCore.leBytes32 avail)) := by
  intro avail
  unseal_exec
  have h := reachesRaw_of_syscallStep <| X86.Model.step_syscall_ioctl_fionread_uninit_raw
    (onExit := onExit) (oom := oom) (onFault := onFault) (pc := pc) (rb := rb)
    (fd := fd) (dqFd := dfracToIris qFd) (dqFs := dfracToIris qFs) (desc := desc)
    (tree := tree) hnr hnonneg hfd hkind hcmd
  simpa only [fsTreeOwn, ownFragSep_toU, X86.World.ofLinux_op, X86.World.ownFrag_op, X86.Model.syscallBytes, syscallBytes,
    X86.Model.ownFragAfterSyscall, X86.Model.afterSyscallRegs, afterSyscallRegs, X86.World.ofLinux_fragPtsToUninit, X86.World.ofLinux_fragPtsTo] using h
/-- `ioctl(fd, FIONREAD, arg)` (`__NR_ioctl = 16`) on a regular file overwriting initialized 4-byte `arg`. -/
theorem step_syscall_ioctl_fionread {fd : BitVec 64} {qFd qFs : Dfrac} {desc : AsmCore.FdEntry}
    {tree : AsmCore.FsTree} {oldBs : List (BitVec 8)} (hnr : rb.regs.get .rax = __NR_ioctl)
    (hnonneg : ((rb.regs.get .rdi).truncate 32).slt 0#32 = false) (hfd : ((rb.regs.get .rdi).truncate 32).zeroExtend 64 = fd)
    (hkind : desc.kind = .localFile) (hcmd : (rb.regs.get .rsi).truncate 32 = AsmCore.FIONREAD_W32) (hlen : oldBs.length = 4) :
    let avail : BitVec 32 := BitVec.ofNat 32 ((tree.inodes desc.ino).map (·.content.size) |>.getD 0) -
    BitVec.ofNat 32 desc.offset
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ fdOwn fd qFd desc ∗ fsTreeOwn qFs tree ∗ ptsTo (rb.regs.get .rdx) .full oldBs)
    (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ afterSyscallRegsOwn rb 0#64 ∗ fdOwn fd qFd desc ∗ fsTreeOwn qFs tree ∗
    ptsTo (rb.regs.get .rdx) .full (AsmCore.leBytes32 avail)) := by
  intro avail
  unseal_exec
  have h := reachesRaw_of_syscallStep <| X86.Model.step_syscall_ioctl_fionread_raw
    (onExit := onExit) (oom := oom) (onFault := onFault) (pc := pc) (rb := rb)
    (fd := fd) (dqFd := dfracToIris qFd) (dqFs := dfracToIris qFs) (desc := desc)
    (tree := tree) (oldBs := oldBs) hnr hnonneg hfd hkind hcmd hlen
  simpa only [fsTreeOwn, ownFragSep_toU, X86.World.ofLinux_op, X86.World.ownFrag_op, X86.Model.syscallBytes, syscallBytes,
    X86.Model.ownFragAfterSyscall, X86.Model.afterSyscallRegs, afterSyscallRegs, X86.World.ofLinux_fragPtsTo] using h
/-- `fcntl(fd, F_GETFD)` (`__NR_fcntl = 72`): returns `1` if `desc.cloexec` else `0`. -/
theorem step_syscall_fcntl_getfd {fd : BitVec 64} {q : Dfrac} {desc : AsmCore.FdEntry} (hnr : rb.regs.get .rax = __NR_fcntl)
    (hfd : ((rb.regs.get .rdi).truncate 32).zeroExtend 64 = fd) (hfd_lt : fd.toNat < 2 ^ 31)
    (hcmd : (rb.regs.get .rsi).truncate 32 = AsmCore.F_GETFD_W32) (hkind : desc.kind = .localFile ∨ desc.kind = .localDir) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb ∗ fdOwn fd q desc)
    (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ afterSyscallRegsOwn rb (if desc.cloexec then 1#64 else 0#64) ∗
    fdOwn fd q desc) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_fcntl h) (AtomSep.linuxStep_fcntl_getfd hfd hfd_lt hcmd (hkind.imp_right Or.inl))
/-- `fcntl(fd, F_SETFD, arg)` (`__NR_fcntl = 72`): updates `desc.cloexec` to `(arg &&& 1) != 0`. -/
theorem step_syscall_fcntl_setfd {fd : BitVec 64} {desc : AsmCore.FdEntry} (hnr : rb.regs.get .rax = __NR_fcntl)
    (hfd : ((rb.regs.get .rdi).truncate 32).zeroExtend 64 = fd) (hfd_lt : fd.toNat < 2 ^ 31)
    (hcmd : (rb.regs.get .rsi).truncate 32 = AsmCore.F_SETFD_W32) (hkind : desc.kind = .localFile ∨ desc.kind = .localDir) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb ∗ fdOwn fd .full desc)
    (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ afterSyscallRegsOwn rb 0#64 ∗
    fdOwn fd .full { desc with cloexec := (rb.regs.get .rdx &&& 1#64) != 0#64 }) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_fcntl h) (AtomSep.linuxStep_fcntl_setfd hfd hfd_lt hcmd (hkind.imp_right Or.inl))
/-- `fcntl(fd, ...)` (`__NR_fcntl = 72`) with negative 32-bit `fd`: returns `-EBADF`. -/
theorem step_syscall_fcntl_neg_ebadf (hnr : rb.regs.get .rax = __NR_fcntl)
    (hneg : ((rb.regs.get .rdi).truncate 32).slt 0#32 = true) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb (-AsmCore.EBADF)) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep_empty <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_fcntl h) (AtomSep.linuxStep_fcntl_neg_ebadf hneg)
/-- `poll(ufds, 0, 0)` (`__NR_poll = 7`, zero `nfds`, zero timeout): returns `0#64`. -/
theorem step_syscall_poll_zero (hnr : rb.regs.get .rax = __NR_poll) (hnfds0 : ((rb.regs.get .rsi).truncate 32).toNat = 0)
    (htimeout0 : (rb.regs.get .rdx).truncate 32 = 0#32) (hufds_va : (rb.regs.get .rdi).toNat ≤ X86_USER_VA_LIMIT.toNat) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb 0#64) := by
  unseal_exec
  have h := reachesRaw_of_syscallStep_empty <| X86.Model.step_syscall_poll_zero_raw
    (onExit := onExit) (oom := oom) (onFault := onFault) (pc := pc) (rb := rb)
    hnr hnfds0 htimeout0 hufds_va
  simpa only [X86.Model.syscallBytes, syscallBytes, X86.Model.ownFragAfterSyscall, X86.Model.afterSyscallRegs, afterSyscallRegs] using h
/-- `poll(ufds, nfds, 0)` (`__NR_poll = 7`) on stdio descriptors (`events = 0`): clears `revents` and returns `0#64`. -/
theorem step_syscall_poll_stdio {ufdsBs rem : List (BitVec 8)} {q1 q2 : Dfrac} {e1 e2 : AsmCore.FdEntry}
    (hnr : rb.regs.get .rax = __NR_poll) (hnfds_pos : 0 < ((rb.regs.get .rsi).truncate 32).toNat)
    (hnfds_max : ((rb.regs.get .rsi).truncate 32).toNat ≤ AsmCore.FsState.maxOpenFds)
    (htimeout0 : (rb.regs.get .rdx).truncate 32 = 0#32)
    (hufds_valid : AtomSep.ValidPpollStdioBuf ((rb.regs.get .rsi).truncate 32).toNat ufdsBs)
    (he1 : e1.kind = .stdio ∨ e1.kind = .localFile) (he2 : e2.kind = .stdio ∨ e2.kind = .localFile) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ ptsTo (rb.regs.get .rdi) .full ufdsBs ∗
    stdinOwn rem ∗ fdOwn 1#64 q1 e1 ∗ fdOwn 2#64 q2 e2) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb 0#64 ∗ ptsTo (rb.regs.get .rdi) .full (AtomSep.ppollClearRevents ufdsBs) ∗
    stdinOwn rem ∗ fdOwn 1#64 q1 e1 ∗ fdOwn 2#64 q2 e2) := by
  unseal_exec
  have h := reachesRaw_of_syscallStep <| X86.Model.step_syscall_poll_stdio_raw
    (onExit := onExit) (oom := oom) (onFault := onFault) (pc := pc) (rb := rb)
    (ufdsBs := ufdsBs) (rem := rem) (dq1 := dfracToIris q1) (dq2 := dfracToIris q2)
    (e1 := e1) (e2 := e2) hnr hnfds_pos hnfds_max htimeout0 hufds_valid he1 he2
  simpa only [X86.World.ofLinux_op, X86.World.ownFrag_op, X86.Model.syscallBytes, syscallBytes,
    X86.Model.ownFragAfterSyscall, X86.Model.afterSyscallRegs, afterSyscallRegs, X86.World.ofLinux_fragPtsTo,
    X86.World.ofLinux_fragStdin] using h
/-- `poll(ufds, nfds, 0)` on stdio descriptors using `stdoutOwn`/`stderrOwn` directly (zero `fdOwn` needed). -/
theorem step_syscall_poll_stdio_streams {ufdsBs rem outBs errBs : List (BitVec 8)}
    (hnr : rb.regs.get .rax = __NR_poll) (hnfds_pos : 0 < ((rb.regs.get .rsi).truncate 32).toNat)
    (hnfds_max : ((rb.regs.get .rsi).truncate 32).toNat ≤ AsmCore.FsState.maxOpenFds)
    (htimeout0 : (rb.regs.get .rdx).truncate 32 = 0#32)
    (hufds_valid : AtomSep.ValidPpollStdioBuf ((rb.regs.get .rsi).truncate 32).toNat ufdsBs) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ ptsTo (rb.regs.get .rdi) .full ufdsBs ∗
    stdinOwn rem ∗ stdoutOwn outBs ∗ stderrOwn errBs) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb 0#64 ∗ ptsTo (rb.regs.get .rdi) .full (AtomSep.ppollClearRevents ufdsBs) ∗
    stdinOwn rem ∗ stdoutOwn outBs ∗ stderrOwn errBs) := by
  unseal_exec
  have h := reachesRaw_of_syscallStep <| X86.Model.step_syscall_poll_stdio_streams_raw
    (onExit := onExit) (oom := oom) (onFault := onFault) (pc := pc) (rb := rb)
    (ufdsBs := ufdsBs) (rem := rem) (outBs := outBs) (errBs := errBs)
    hnr hnfds_pos hnfds_max htimeout0 hufds_valid
  simpa only [X86.World.ofLinux_op, X86.World.ownFrag_op, X86.Model.syscallBytes, syscallBytes,
    X86.Model.ownFragAfterSyscall, X86.Model.afterSyscallRegs, afterSyscallRegs, X86.World.ofLinux_fragPtsTo,
    X86.World.ofLinux_fragStdin, X86.World.ofLinux_fragStdout, X86.World.ofLinux_fragStderr] using h
/-- `ppoll(ufds, 0, &zero_ts, NULL, _)` (`__NR_ppoll = 271`, zero `nfds`, zero timeout): returns `0#64`. -/
theorem step_syscall_ppoll_zero {qTsp : Dfrac} {tspBs : List (BitVec 8)} (hnr : rb.regs.get .rax = __NR_ppoll)
    (hnfds0 : ((rb.regs.get .rsi).truncate 32).toNat = 0) (htsp_ne : rb.regs.get .rdx ≠ 0#64) (htsp_len : tspBs.length = 16)
    (htsp_sec : AsmCore.word64OfBytesLE tspBs 0 = 0#64) (htsp_nsec : AsmCore.word64OfBytesLE tspBs 8 = 0#64)
    (hsigmask : rb.regs.get .r10 = 0#64) (hufds_va : (rb.regs.get .rdi).toNat ≤ X86_USER_VA_LIMIT.toNat) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ ptsTo (rb.regs.get .rdx) qTsp tspBs) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb 0#64 ∗ ptsTo (rb.regs.get .rdx) qTsp tspBs) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_ppoll h) (AtomSep.linuxStep_ppoll_zero hnfds0 htsp_ne htsp_len htsp_sec htsp_nsec hsigmask hufds_va)
/-- `ppoll(ufds, nfds, &zero_ts, NULL, _)` (`__NR_ppoll = 271`) on stdio descriptors (`events = 0`): clears `revents` and returns `0#64`. -/
theorem step_syscall_ppoll_stdio {ufdsBs tspBs rem : List (BitVec 8)} {qTsp q1 q2 : Dfrac} {e1 e2 : AsmCore.FdEntry}
    (hnr : rb.regs.get .rax = __NR_ppoll) (hnfds_pos : 0 < ((rb.regs.get .rsi).truncate 32).toNat)
    (hnfds_max : ((rb.regs.get .rsi).truncate 32).toNat ≤ AsmCore.FsState.maxOpenFds)
    (hufds_valid : AtomSep.ValidPpollStdioBuf ((rb.regs.get .rsi).truncate 32).toNat ufdsBs) (htsp_ne : rb.regs.get .rdx ≠ 0#64)
    (htsp_len : tspBs.length = 16) (htsp_sec : AsmCore.word64OfBytesLE tspBs 0 = 0#64)
    (htsp_nsec : AsmCore.word64OfBytesLE tspBs 8 = 0#64) (hsigmask : rb.regs.get .r10 = 0#64)
    (he1 : e1.kind = .stdio ∨ e1.kind = .localFile) (he2 : e2.kind = .stdio ∨ e2.kind = .localFile) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ ptsTo (rb.regs.get .rdi) .full ufdsBs ∗
    ptsTo (rb.regs.get .rdx) qTsp tspBs ∗ stdinOwn rem ∗ fdOwn 1#64 q1 e1 ∗ fdOwn 2#64 q2 e2) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb 0#64 ∗ ptsTo (rb.regs.get .rdi) .full (AtomSep.ppollClearRevents ufdsBs) ∗
    ptsTo (rb.regs.get .rdx) qTsp tspBs ∗ stdinOwn rem ∗ fdOwn 1#64 q1 e1 ∗ fdOwn 2#64 q2 e2) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_ppoll h) (AtomSep.linuxStep_ppoll_stdio hnfds_pos hnfds_max hufds_valid htsp_ne htsp_len htsp_sec htsp_nsec hsigmask he1 he2)
/-- `clock_gettime(clkid, tp)` (`__NR_clock_gettime = 228`) into uninitialized 16-byte `tp`: writes an oracle-chosen `AsmCore.Timespec` and returns `0#64`. -/
theorem step_syscall_clock_gettime_uninit (hnr : rb.regs.get .rax = __NR_clock_gettime)
    (hclk : ((rb.regs.get .rdi).truncate 32).toNat ≤ 7) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ ptsToUninit (rb.regs.get .rsi) 16) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    ∃ₛ ts : AsmCore.Timespec, afterSyscallRegsOwn rb 0#64 ∗
    ptsTo (rb.regs.get .rsi) .full (AsmCore.encodeTimespec ts)) := by
  prep_sys_goal
  refine reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep hnr (fun _ _ h => X86.Model.syscall_standard_clock_gettime h)
    (AtomSep.linuxStep_clock_gettime_uninit hclk) ?_
  rintro ret fPost ⟨rfl, ts, rfl⟩
  exact X86.Model.pure_sep_intro_l rfl (X86.Model.bi_exists_intro_of ts .rfl)
/-- `clock_gettime(clkid, tp)` (`__NR_clock_gettime = 228`) overwriting initialized 16-byte `tp`. -/
theorem step_syscall_clock_gettime {oldBytes : List (BitVec 8)} (hnr : rb.regs.get .rax = __NR_clock_gettime)
    (hclk : ((rb.regs.get .rdi).truncate 32).toNat ≤ 7) (hlen : oldBytes.length = 16) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ ptsTo (rb.regs.get .rsi) .full oldBytes) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    ∃ₛ ts : AsmCore.Timespec, afterSyscallRegsOwn rb 0#64 ∗
    ptsTo (rb.regs.get .rsi) .full (AsmCore.encodeTimespec ts)) := by
  prep_sys_goal
  refine reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep hnr (fun _ _ h => X86.Model.syscall_standard_clock_gettime h)
    (AtomSep.linuxStep_clock_gettime hclk hlen) ?_
  rintro ret fPost ⟨rfl, ts, rfl⟩
  exact X86.Model.pure_sep_intro_l rfl (X86.Model.bi_exists_intro_of ts .rfl)
/-- `getrandom(buf, buflen, flags)` (`__NR_getrandom = 318`) into uninitialized `buf`: fills `buflen` oracle-chosen bytes and returns `buflen` in `rax`. -/
theorem step_syscall_getrandom_uninit (hnr : rb.regs.get .rax = __NR_getrandom)
    (hflags_mask : (rb.regs.get .rdx).truncate 32 &&& ~~~AsmCore.GRND_KNOWN_MASK = 0#32)
    (hflags_excl : (rb.regs.get .rdx).truncate 32 &&& (AsmCore.GRND_RANDOM ||| AsmCore.GRND_INSECURE) ≠
    (AsmCore.GRND_RANDOM ||| AsmCore.GRND_INSECURE)) (hcount : (rb.regs.get .rsi).toNat ≤ AsmCore.MAX_RW_COUNT)
    (hpos : 0 < (rb.regs.get .rsi).toNat := by omega) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ ptsToUninit (rb.regs.get .rdi) (rb.regs.get .rsi).toNat)
    (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ ∃ₛ bytes : List (BitVec 8), ⌜bytes.length = (rb.regs.get .rsi).toNat⌝ ∗
    afterSyscallRegsOwn rb (rb.regs.get .rsi) ∗ ptsTo (rb.regs.get .rdi) .full bytes) := by
  prep_sys_goal
  refine reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep hnr (fun _ _ h => X86.Model.syscall_standard_getrandom h)
    (AtomSep.linuxStep_getrandom_uninit hflags_mask hflags_excl hcount hpos) ?_
  rintro ret fPost ⟨rfl, bytes, hlen, rfl⟩
  exact X86.Model.pure_sep_intro_l rfl (X86.Model.bi_exists_intro_pure bytes hlen .rfl)
/-- `getrandom(buf, buflen, flags)` (`__NR_getrandom = 318`) overwriting initialized `buf`. -/
theorem step_syscall_getrandom {oldBytes : List (BitVec 8)} (hnr : rb.regs.get .rax = __NR_getrandom)
    (hflags_mask : (rb.regs.get .rdx).truncate 32 &&& ~~~AsmCore.GRND_KNOWN_MASK = 0#32)
    (hflags_excl : (rb.regs.get .rdx).truncate 32 &&& (AsmCore.GRND_RANDOM ||| AsmCore.GRND_INSECURE) ≠
    (AsmCore.GRND_RANDOM ||| AsmCore.GRND_INSECURE)) (hcount : (rb.regs.get .rsi).toNat ≤ AsmCore.MAX_RW_COUNT)
    (hlen : oldBytes.length = (rb.regs.get .rsi).toNat) (hpos : 0 < (rb.regs.get .rsi).toNat := by omega) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ ptsTo (rb.regs.get .rdi) .full oldBytes) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    ∃ₛ bytes : List (BitVec 8), ⌜bytes.length = (rb.regs.get .rsi).toNat⌝ ∗
    afterSyscallRegsOwn rb (rb.regs.get .rsi) ∗ ptsTo (rb.regs.get .rdi) .full bytes) := by
  prep_sys_goal
  refine reachesRaw_of_syscallStep <| X86.Model.syscallStepObligation_of_linuxSyscallStep hnr (fun _ _ h => X86.Model.syscall_standard_getrandom h)
    (AtomSep.linuxStep_getrandom hflags_mask hflags_excl hcount hlen hpos) ?_
  rintro ret fPost ⟨rfl, bytes, hlen', rfl⟩
  exact X86.Model.pure_sep_intro_l rfl (X86.Model.bi_exists_intro_pure bytes hlen' .rfl)
/-- `getrandom(buf, 0, flags)` (`__NR_getrandom = 318`, zero length): no-op returning `0#64`. -/
theorem step_syscall_getrandom_zero (hnr : rb.regs.get .rax = __NR_getrandom)
    (hflags_mask : (rb.regs.get .rdx).truncate 32 &&& ~~~AsmCore.GRND_KNOWN_MASK = 0#32)
    (hflags_excl : (rb.regs.get .rdx).truncate 32 &&& (AsmCore.GRND_RANDOM ||| AsmCore.GRND_INSECURE) ≠
    (AsmCore.GRND_RANDOM ||| AsmCore.GRND_INSECURE)) (hcount0 : rb.regs.get .rsi = 0#64)
    (hva : (rb.regs.get .rdi).toNat ≤ X86_USER_VA_LIMIT.toNat := by omega) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb 0#64) := by
  prep_sys_goal; exact reachesRaw_of_syscallStep_empty <| X86.Model.syscallStepObligation_of_linuxSyscallStep_eq hnr (fun _ _ h => X86.Model.syscall_standard_getrandom h) (AtomSep.linuxStep_getrandom_zero hflags_mask hflags_excl hcount0 hva)
/-- `sched_getaffinity(pid, len, mask)` (`__NR_sched_getaffinity = 204`) with invalid `len` (zero/overflowing `* 8` or not 8-byte-aligned): returns `-EINVAL`. -/
theorem step_syscall_sched_getaffinity_invalid_len (hnr : rb.regs.get .rax = __NR_sched_getaffinity)
    (hinv : ((rb.regs.get .rsi).truncate 32 * 8#32) = 0#32 ∨ ((rb.regs.get .rsi).truncate 32 &&& 7#32) ≠ 0#32) :
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc (codeAt pc syscallBytes ∗ regsOwn rb) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    afterSyscallRegsOwn rb (-AsmCore.EINVAL)) := by
  unseal_exec
  have h := reachesRaw_of_syscallStep_empty <| X86.Model.step_syscall_sched_getaffinity_invalid_len_raw
    (onExit := onExit) (oom := oom) (onFault := onFault) (pc := pc) (rb := rb) hnr hinv
  simpa only [X86.Model.syscallBytes, syscallBytes, X86.Model.ownFragAfterSyscall, X86.Model.afterSyscallRegs, afterSyscallRegs] using h
/-- `sched_getaffinity(pid, len, mask)` (`__NR_sched_getaffinity = 204`, `pid ∈ {0, 1}`) into uninitialized `mask`: either returns `-EINVAL`/`-ENOMEM`/`-EPERM` leaving `mask` unchanged, or writes `retlen` bytes (`8 ≤ retlen ≤ min len 1024`, `retlen % 8 = 0`) and returns `retlen`. -/
theorem step_syscall_sched_getaffinity_uninit (hnr : rb.regs.get .rax = __NR_sched_getaffinity)
    (hpid : (rb.regs.get .rdi).truncate 32 = 0#32 ∨ (rb.regs.get .rdi).truncate 32 = 1#32)
    (hlen_mul : (rb.regs.get .rsi).truncate 32 * 8#32 ≠ 0#32) (hlen_align : ((rb.regs.get .rsi).truncate 32 &&& 7#32) = 0#32) :
    let len := ((rb.regs.get .rsi).truncate 32).toNat
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ ptsToUninit (rb.regs.get .rdx) len) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    ((∃ₛ errRet : BitVec 64, ⌜errRet = -AsmCore.EINVAL ∨ errRet = -AsmCore.ENOMEM ∨ errRet = -AsmCore.EPERM⌝ ∗
    afterSyscallRegsOwn rb errRet ∗ ptsToUninit (rb.regs.get .rdx) len) ∨ₛ
    (∃ₛ retlen : Nat, ∃ₛ outBytes : List (BitVec 8),
    ⌜8 ≤ retlen ∧ retlen ≤ len ∧ retlen ≤ 1024 ∧ retlen % 8 = 0 ∧ outBytes.length = retlen⌝ ∗
    afterSyscallRegsOwn rb (BitVec.ofNat 64 retlen) ∗ ptsTo (rb.regs.get .rdx) .full outBytes ∗
    ptsToUninit (rb.regs.get .rdx + BitVec.ofNat 64 retlen) (len - retlen)))) := by
  intro len
  unseal_exec
  have h := reachesRaw_of_syscallStep <| X86.Model.step_syscall_sched_getaffinity_uninit_raw
    (onExit := onExit) (oom := oom) (onFault := onFault) (pc := pc) (rb := rb)
    hnr hpid hlen_mul hlen_align
  simpa only [X86.World.ofLinux_op, X86.World.ownFrag_op, X86.Model.syscallBytes, syscallBytes,
    X86.Model.ownFragAfterSyscall, X86.Model.afterSyscallRegs, afterSyscallRegs, X86.World.ofLinux_fragPtsToUninit,
    X86.World.ofLinux_fragPtsTo] using h
/-- `sched_getaffinity(pid, len, mask)` (`__NR_sched_getaffinity = 204`, `pid ∈ {0, 1}`) overwriting initialized `mask`. -/
theorem step_syscall_sched_getaffinity {oldBytes : List (BitVec 8)} (hnr : rb.regs.get .rax = __NR_sched_getaffinity)
    (hpid : (rb.regs.get .rdi).truncate 32 = 0#32 ∨ (rb.regs.get .rdi).truncate 32 = 1#32)
    (hlen_mul : (rb.regs.get .rsi).truncate 32 * 8#32 ≠ 0#32) (hlen_align : ((rb.regs.get .rsi).truncate 32 &&& 7#32) = 0#32)
    (hlen : oldBytes.length = ((rb.regs.get .rsi).truncate 32).toNat) :
    let len := ((rb.regs.get .rsi).truncate 32).toNat
    Reaches ⟨X86.Program.pureMem, onExit, oom, onFault⟩ pc
    (codeAt pc syscallBytes ∗ regsOwn rb ∗ ptsTo (rb.regs.get .rdx) .full oldBytes) (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
    ((∃ₛ errRet : BitVec 64, ⌜errRet = -AsmCore.EINVAL ∨ errRet = -AsmCore.ENOMEM ∨ errRet = -AsmCore.EPERM⌝ ∗
    afterSyscallRegsOwn rb errRet ∗ ptsTo (rb.regs.get .rdx) .full oldBytes) ∨ₛ
    (∃ₛ retlen : Nat, ∃ₛ outBytes : List (BitVec 8),
    ⌜8 ≤ retlen ∧ retlen ≤ len ∧ retlen ≤ 1024 ∧ retlen % 8 = 0 ∧ outBytes.length = retlen⌝ ∗
    afterSyscallRegsOwn rb (BitVec.ofNat 64 retlen) ∗
    ptsTo (rb.regs.get .rdx) .full (outBytes ++ oldBytes.drop retlen)))) := by
  intro len
  unseal_exec
  have h := reachesRaw_of_syscallStep <| X86.Model.step_syscall_sched_getaffinity_raw
    (onExit := onExit) (oom := oom) (onFault := onFault) (pc := pc) (rb := rb)
    (oldBytes := oldBytes) hnr hpid hlen_mul hlen_align hlen
  simpa only [X86.World.ofLinux_op, X86.World.ownFrag_op, X86.Model.syscallBytes, syscallBytes,
    X86.Model.ownFragAfterSyscall, X86.Model.afterSyscallRegs, afterSyscallRegs, X86.World.ofLinux_fragPtsTo] using h

end

end Reaches

/-! ## 8. Pure Memory `writeBytes` / `write32` / `write64` / `write128` Bridges -/

theorem mem_write32_eq_writeBytes (m : X86.Memory) (addr : BitVec 64) (val : BitVec 32) :
    m.write32 addr val = m.writeBytes addr (AsmCore.leBytes32 val) :=
  X86.Model.write32_eq_writeBytes m addr val
theorem mem_write64_eq_writeBytes (m : X86.Memory) (addr val : BitVec 64) :
    m.write64 addr val = m.writeBytes addr (AsmCore.leBytes64 val) :=
  X86.Model.write64_eq_writeBytes m addr val
theorem mem_write128_eq_writeBytes (m : X86.Memory) (addr : BitVec 64) (val : BitVec 128) :
    m.write128 addr val = m.writeBytes addr (AsmCore.leBytes128 val) :=
  X86.Model.write128_eq_writeBytes m addr val
theorem mem_writeBytes_perm (m : X86.Memory) (base : BitVec 64) (bs : List (BitVec 8)) (a : BitVec 64) :
    (m.writeBytes base bs).perm a = m.perm a :=
  X86.Model.writeBytes_perm m base bs a
theorem mem_writeBytes_anon (m : X86.Memory) (base : BitVec 64) (bs : List (BitVec 8)) (a : BitVec 64) :
    (m.writeBytes base bs).isAnon a = m.isAnon a :=
  X86.Model.writeBytes_anon m base bs a
theorem mem_writeBytes_cells_out (m : X86.Memory) (base : BitVec 64) (bs : List (BitVec 8))
    {a : BitVec 64} (hlen : bs.length ≤ 2 ^ 64) (hout : ¬ (a - base).toNat < bs.length) :
    (m.writeBytes base bs).cells a = m.cells a :=
  X86.Model.writeBytes_cells_out m base bs hlen hout
theorem mem_writeBytes_in (m : X86.Memory) (base : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64) :
    ∀ (i : Nat) (hi : i < bs.length),
      (m.writeBytes base bs).isLazyFree (base + BitVec.ofNat 64 i) = false ∧
      (m.writeBytes base bs).read8 (base + BitVec.ofNat 64 i) = bs[i]'hi :=
  X86.Model.writeBytes_in m base bs hlen

/-! ## 9. Initial Memory Pool, Full-State World, & Sealed Adequacy -/

/-- Memory-pool ownership over `dom : BitVec 64 → Bool` of concrete memory `m`. -/
def memPool (m : X86.Memory) (dom : BitVec 64 → Bool) : SepProp :=
  ownFragSep (X86.World.fragMemPool m dom)
/-- Complete initial machine world for a freshly loaded x86-64 process state `s`. -/
def fullStateWorld (s : X86.State) : SepProp :=
  ownFragSep (X86.World.initWorldFrag s)
/-- Initial VA-slot supply available after `execve` in `[2^38, X86_USER_VA_LIMIT)`. -/
@[expose] def x86VaInitSupply : AtomSep.VaGranularity → Nat
  | .gib64  => 1998
  | .gib2   => 65200
  | .gib1   => 130400
  | .mib512 => 260800
  | .mib256 => 521600
  | .mib64  => 2090000
/-- Free VA-slot supply available from `m` at granularity `g`. -/
noncomputable def countFreeVaSlotsAt (g : AtomSep.VaGranularity) (m : X86.Memory) : Nat :=
  AtomSep.freeVaSlotsAtCore X86.World.x86VaSlotConfig g m
theorem countFreeVaSlotsAt_ge_initSupply_of_window2 (g : AtomSep.VaGranularity)
    {m : X86.Memory} {stackBaseNat stackSize : Nat}
    (hsize : stackSize ≤ 2 * g.slotBytes)
    (hunmap : ∀ a : BitVec 64, 2 ^ 38 ≤ a.toNat →
      (a.toNat < stackBaseNat ∨ stackBaseNat + stackSize ≤ a.toNat) → m.perm a = none) :
    x86VaInitSupply g ≤ countFreeVaSlotsAt g m :=
  AtomSep.freeVaSlotsAtCore_ge_initSupply_of_window2 X86.World.x86VaSlotConfig g hsize hunmap

/-- `countFreeVaSlotsAt` depends only on the permission map `m.perm`. -/
theorem countFreeVaSlotsAt_of_perm_eq (g : AtomSep.VaGranularity) {m₁ m₂ : X86.Memory}
    (hp : m₁.perm = m₂.perm) :
    countFreeVaSlotsAt g m₁ = countFreeVaSlotsAt g m₂ := by
  unfold countFreeVaSlotsAt AtomSep.freeVaSlotsAtCore
  have hiff : AtomSep.HasVaWindowAt g m₁ ↔ AtomSep.HasVaWindowAt g m₂ := by
    unfold AtomSep.HasVaWindowAt
    constructor <;> (rintro ⟨lo, sz, hsz, hu⟩; refine ⟨lo, sz, hsz, fun a ha hb => ?_⟩)
    · rw [← congrFun hp a]; exact hu a ha hb
    · rw [congrFun hp a]; exact hu a ha hb
  by_cases h1 : AtomSep.HasVaWindowAt g m₁
  · simp [h1, hiff.mp h1]
  · have h2 : ¬ AtomSep.HasVaWindowAt g m₂ := fun h => h1 (hiff.mpr h)
    simp [h1, h2]
/-- Complete initial machine world at VA granularity `g` including VM, FD-credit, VA-slot, and signal ownership. -/
noncomputable def fullStateWorldAt (g : AtomSep.VaGranularity) (s : X86.State) : SepProp :=
  ownFragSep (X86.World.initWorldFragAt g s)
theorem memPool_false (m : X86.Memory) :
    memPool m (fun _ => false) = emp := by
  unfold memPool; rw [X86.World.fragMemPool_false, ownFragSep_unit]
theorem memPool_disjoint (m : X86.Memory) {d1 d2 : BitVec 64 → Bool}
    (hdisj : ∀ a, !(d1 a && d2 a) = true) :
    memPool m (fun a => d1 a || d2 a) = (memPool m d1 ∗ memPool m d2) := by
  unfold memPool; rw [X86.World.fragMemPool_disjoint m hdisj, ownFragSep_op]
theorem memPool_carve (m : X86.Memory) {dom sub : BitVec 64 → Bool}
    (hsub : ∀ a, sub a = true → dom a = true) :
    memPool m dom = (memPool m sub ∗ memPool m (fun a => dom a && !sub a)) := by
  unfold memPool; rw [X86.World.fragMemPool_carve m hsub, ownFragSep_op]
theorem memPool_range_rx (m : X86.Memory) (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64)
    (hrx : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some AsmCore.Perm.rx ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    memPool m (fun a => decide ((a - addr).toNat < bs.length)) =
      (codeAt addr bs ∗ ptsTo addr .discarded bs) := by
  unfold memPool codeAt ptsTo
  rw [X86.World.fragMemPool_range_rx m addr bs hlen hrx, ownFragSep_op]
  rfl
theorem memPool_range_ro (m : X86.Memory) (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64)
    (hro : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some AsmCore.Perm.ro ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    memPool m (fun a => decide ((a - addr).toNat < bs.length)) =
      ptsTo addr .discarded bs := by
  unfold memPool ptsTo
  rw [X86.World.fragMemPool_range_ro m addr bs hlen hro]
  rfl
theorem memPool_range_rw (m : X86.Memory) (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64)
    (hrw : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some AsmCore.Perm.rw ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    memPool m (fun a => decide ((a - addr).toNat < bs.length)) =
      ptsTo addr .full bs := by
  unfold memPool ptsTo
  rw [dfracToIris_full, X86.World.fragMemPool_range_rw m addr bs hlen hrw]
theorem fullStateWorld_eq (s : X86.State) :
    fullStateWorld s =
      (regsOwn (X86Regs.ofState s) ∗
       fsBaseOwn s.fsBase ∗
       gsBaseOwn s.gsBase ∗
       stdinOwn s.os.fs.stdin ∗
       stdoutOwn (AsmCore.Process.ProcessOutcome.traceStreamBytes .stdout s.os.trace) ∗
       stderrOwn (AsmCore.Process.ProcessOutcome.traceStreamBytes .stderr s.os.trace) ∗
       fsOwn .full s.os.fs.entries ∗
       memPool s.mem (fun _ => true)) := by
  unfold fullStateWorld X86.World.initWorldFrag regsOwn fsBaseOwn fsBaseOwnAt gsBaseOwn
    stdinOwn stdoutOwn stderrOwn fsOwn memPool
  simp only [ownFragSep_op, dfracToIris_full]
private theorem reaches_adequacy_ownFrag {f : X86.World.X86MachineFrag}
    {prog : X86.Program} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {s0 : X86.State} {P : SepProp}
    (hrun : s0.status = .Running) (hrel : X86.World.X86WorldRel s0 f)
    (hP : ownFragSep f ⊢ P)
    (hreach : Reaches ⟨prog, onExit, oom, fun _ => False⟩ s0.rip P (fun _ => ⌜False⌝)) :
    X86.Process.SingleProcessRunsTo prog s0 onExit oom := by
  have hP' : Iris.BI.BIBase.Entails (X86.World.ownFrag f) P.toU := by
    rw [Entails_unseal, ownFragSep_toU] at hP; exact hP
  rw [Reaches_unseal] at hreach
  exact X86.Model.reaches_adequacy hrun hrel hP' (by simpa only [pure_toU] using hreach)
/-- OFD table well-formedness invariant on `AsmCore.FsState` (matches `AtomSep.FsOfdInv`). -/
def FsOfdValid (fs : AsmCore.FsState) : Prop :=
  (∀ fd slot, fs.proc.fds fd = some slot →
    slot.ofd < fs.kernel.nextOfd ∧ (fs.kernel.ofds slot.ofd).isSome) ∧
  (∀ fd1 fd2 slot1 slot2 ofd,
    fs.proc.fds fd1 = some slot1 → fs.proc.fds fd2 = some slot2 →
    slot1.ofd = slot2.ofd → fs.kernel.ofds slot1.ofd = some ofd →
    fd1 ≠ fd2 → ofd.kind = .stdio ∧ ofd.accMode.canRead = true) ∧
  (∀ slot, fs.proc.fds 1#64 = some slot → slot.ofd ≠ 2) ∧
  (∀ slot, fs.proc.fds 2#64 = some slot → slot.ofd ≠ 1)

theorem fsOfdValid_initFsState (inputs : AsmCore.Process.ProcessInputs) :
    FsOfdValid (AsmCore.Process.initFsState inputs) :=
  AtomSep.fsOfdInv_initFsState inputs

theorem fsOfdValid_empty : FsOfdValid ({} : AsmCore.FsState) :=
  AtomSep.fsOfdInv_empty

/-- Sealed adequacy theorem lifting `X86.Reaches` from `fullStateWorld s0` into `X86.Process.ProcessRunsTo`. -/
theorem reaches_adequacy_fullStateWorld {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {s0 : X86.State} {P : SepProp} (hrun : s0.status = .Running)
    (hva : ∀ a : BitVec 64, (s0.mem.perm a).mapped = true → a.toNat < X86_USER_VA_LIMIT.toNat)
    (hsig : (s0.os.sigPending &&& ~~~s0.os.sigMask) = 0#64 ∧
            (s0.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK) = 0#64 ∧ s0.os.rlimits = {})
    (hstdin : s0.os.fs.fds 0#64 = some ({ accMode := .rdonly, kind := .stdio } : AsmCore.FdEntry))
    (hP : fullStateWorld s0 ⊢ P)
    (hreach : Reaches ⟨prog, onExit, oom, fun _ => False⟩ s0.rip P (fun _ => ⌜False⌝))
    (hfd1 : s0.os.fs.fds 1#64 = some ({ accMode := .wronly, kind := .stdio } : AsmCore.FdEntry) := by rfl)
    (hfd2 : s0.os.fs.fds 2#64 = some ({ accMode := .wronly, kind := .stdio } : AsmCore.FdEntry) := by rfl)
    (hstd : s0.os.fs.stdioClosed = 0#3 := by rfl) (hpos : s0.os.fs.stdinPos = 0 := by rfl)
    (hq : s0.os.fs.stdinQueue = [] := by rfl) (hcwd : s0.os.fs.cwd = AsmCore.rootInodeId := by rfl)
    (humask : s0.os.fs.umask = 0o022#16 := by rfl)
    (hofd : FsOfdValid s0.os.fs := by first | exact fsOfdValid_initFsState _ | exact fsOfdValid_empty) :
    X86.Process.SingleProcessRunsTo prog s0 onExit oom :=
  reaches_adequacy_ownFrag hrun (X86.World.x86WorldRel_initWorldFrag hva hsig hstdin hfd1 hfd2 hstd hpos hq hcwd humask hofd) hP hreach
/-- Sealed adequacy theorem lifting `fullStateWorld s0 ⊢ ExecAt ... s0.rip` into `X86.Process.SingleProcessRunsTo`. -/
theorem execAt_adequacy_fullStateWorld {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {s0 : X86.State} (hrun : s0.status = .Running)
    (hva : ∀ a : BitVec 64, (s0.mem.perm a).mapped = true → a.toNat < X86_USER_VA_LIMIT.toNat)
    (hsig : (s0.os.sigPending &&& ~~~s0.os.sigMask) = 0#64 ∧
            (s0.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK) = 0#64 ∧ s0.os.rlimits = {})
    (hstdin : s0.os.fs.fds 0#64 = some ({ accMode := .rdonly, kind := .stdio } : AsmCore.FdEntry))
    (hexec : fullStateWorld s0 ⊢ ExecAt ⟨prog, onExit, oom, fun _ => False⟩ s0.rip)
    (hfd1 : s0.os.fs.fds 1#64 = some ({ accMode := .wronly, kind := .stdio } : AsmCore.FdEntry) := by rfl)
    (hfd2 : s0.os.fs.fds 2#64 = some ({ accMode := .wronly, kind := .stdio } : AsmCore.FdEntry) := by rfl)
    (hstd : s0.os.fs.stdioClosed = 0#3 := by rfl) (hpos : s0.os.fs.stdinPos = 0 := by rfl)
    (hq : s0.os.fs.stdinQueue = [] := by rfl) (hcwd : s0.os.fs.cwd = AsmCore.rootInodeId := by rfl)
    (humask : s0.os.fs.umask = 0o022#16 := by rfl)
    (hofd : FsOfdValid s0.os.fs := by first | exact fsOfdValid_initFsState _ | exact fsOfdValid_empty) :
    X86.Process.SingleProcessRunsTo prog s0 onExit oom :=
  reaches_adequacy_fullStateWorld hrun hva hsig hstdin Entails.rfl
    (Reaches.iff_execAt.mpr (Entails.trans (sepConj_elim_left _ _) hexec)) hfd1 hfd2 hstd hpos hq hcwd humask hofd
theorem fullStateWorldAt_eq (g : AtomSep.VaGranularity) (s : X86.State) :
    fullStateWorldAt g s =
      (fullStateWorld s ∗ brkOwn s.os.brkStart s.os.brk ∗ physMemOwn s.os.physMemAvail ∗
       fdCredit (AtomSep.countFreeDynamicFds s.os.fs) ∗ vaSlotsAt g (countFreeVaSlotsAt g s.mem) ∗
       sigStateOwn s.os.sigActions s.os.sigAltStack s.os.sigMask s.os.sigPending) := by
  unfold fullStateWorldAt X86.World.initWorldFragAt fullStateWorld brkOwn physMemOwn fdCredit
    vaSlotsAt sigStateOwn sigActionsOwn sigAltStackOwn sigMaskOwn sigPendingOwn countFreeVaSlotsAt
  simp only [ownFragSep_op]; rfl
theorem reaches_adequacy_fullStateWorldAt (g : AtomSep.VaGranularity)
    {prog : X86.Program} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {s0 : X86.State} {P : SepProp} (hrun : s0.status = .Running)
    (hva : ∀ a : BitVec 64, (s0.mem.perm a).mapped = true → a.toNat < X86_USER_VA_LIMIT.toNat)
    (hsig : (s0.os.sigPending &&& ~~~s0.os.sigMask) = 0#64 ∧
            (s0.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK) = 0#64 ∧ s0.os.rlimits = {})
    (hstdin : s0.os.fs.fds 0#64 = some ({ accMode := .rdonly, kind := .stdio } : AsmCore.FdEntry))
    (hP : fullStateWorldAt g s0 ⊢ P)
    (hreach : Reaches ⟨prog, onExit, oom, fun _ => False⟩ s0.rip P (fun _ => ⌜False⌝))
    (hfd1 : s0.os.fs.fds 1#64 = some ({ accMode := .wronly, kind := .stdio } : AsmCore.FdEntry) := by rfl)
    (hfd2 : s0.os.fs.fds 2#64 = some ({ accMode := .wronly, kind := .stdio } : AsmCore.FdEntry) := by rfl)
    (hstd : s0.os.fs.stdioClosed = 0#3 := by rfl) (hpos : s0.os.fs.stdinPos = 0 := by rfl)
    (hq : s0.os.fs.stdinQueue = [] := by rfl) (hcwd : s0.os.fs.cwd = AsmCore.rootInodeId := by rfl)
    (humask : s0.os.fs.umask = 0o022#16 := by rfl)
    (hofd : FsOfdValid s0.os.fs := by first | exact fsOfdValid_initFsState _ | exact fsOfdValid_empty) :
    X86.Process.SingleProcessRunsTo prog s0 onExit oom :=
  reaches_adequacy_ownFrag hrun (X86.World.x86WorldRel_initWorldFragAt (g := g) hva hsig hstdin hfd1 hfd2 hstd hpos hq hcwd humask hofd) hP hreach
theorem execAt_adequacy_fullStateWorldAt (g : AtomSep.VaGranularity)
    {prog : X86.Program} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {s0 : X86.State} (hrun : s0.status = .Running)
    (hva : ∀ a : BitVec 64, (s0.mem.perm a).mapped = true → a.toNat < X86_USER_VA_LIMIT.toNat)
    (hsig : (s0.os.sigPending &&& ~~~s0.os.sigMask) = 0#64 ∧
            (s0.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK) = 0#64 ∧ s0.os.rlimits = {})
    (hstdin : s0.os.fs.fds 0#64 = some ({ accMode := .rdonly, kind := .stdio } : AsmCore.FdEntry))
    (hexec : fullStateWorldAt g s0 ⊢ ExecAt ⟨prog, onExit, oom, fun _ => False⟩ s0.rip)
    (hfd1 : s0.os.fs.fds 1#64 = some ({ accMode := .wronly, kind := .stdio } : AsmCore.FdEntry) := by rfl)
    (hfd2 : s0.os.fs.fds 2#64 = some ({ accMode := .wronly, kind := .stdio } : AsmCore.FdEntry) := by rfl)
    (hstd : s0.os.fs.stdioClosed = 0#3 := by rfl) (hpos : s0.os.fs.stdinPos = 0 := by rfl)
    (hq : s0.os.fs.stdinQueue = [] := by rfl) (hcwd : s0.os.fs.cwd = AsmCore.rootInodeId := by rfl)
    (humask : s0.os.fs.umask = 0o022#16 := by rfl)
    (hofd : FsOfdValid s0.os.fs := by first | exact fsOfdValid_initFsState _ | exact fsOfdValid_empty) :
    X86.Process.SingleProcessRunsTo prog s0 onExit oom :=
  reaches_adequacy_fullStateWorldAt g hrun hva hsig hstdin Entails.rfl
    (Reaches.iff_execAt.mpr (Entails.trans (sepConj_elim_left _ _) hexec)) hfd1 hfd2 hstd hpos hq hcwd humask hofd
/-- Complete initial machine world with `brkOwn`, `brkUnmapped lo hi`, and `physMemOwn`. -/
def fullStateWorldBrk (lo hi : Nat) (s : X86.State) : SepProp :=
  ownFragSep (X86.World.initWorldFragBrk lo hi s)
theorem fullStateWorldBrk_eq (lo hi : Nat) (s : X86.State) :
    fullStateWorldBrk lo hi s =
      (fullStateWorld s ∗ brkOwn s.os.brkStart s.os.brk ∗ brkUnmapped lo hi ∗ physMemOwn s.os.physMemAvail) := by
  unfold fullStateWorldBrk X86.World.initWorldFragBrk fullStateWorld brkOwn brkUnmapped physMemOwn
  simp only [ownFragSep_op]
theorem reaches_adequacy_fullStateWorldBrk {lo hi : Nat}
    {prog : X86.Program} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {s0 : X86.State} {P : SepProp} (hrun : s0.status = .Running)
    (hva : ∀ a : BitVec 64, (s0.mem.perm a).mapped = true → a.toNat < X86_USER_VA_LIMIT.toNat)
    (hsig : (s0.os.sigPending &&& ~~~s0.os.sigMask) = 0#64 ∧
            (s0.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK) = 0#64 ∧ s0.os.rlimits = {})
    (hstdin : s0.os.fs.fds 0#64 = some ({ accMode := .rdonly, kind := .stdio } : AsmCore.FdEntry))
    (hlo : lo ≤ hi) (hhi : hi ≤ X86_USER_VA_LIMIT.toNat)
    (hunmap : ∀ a : BitVec 64, lo ≤ a.toNat → a.toNat < hi → s0.mem.perm a = none)
    (hP : fullStateWorldBrk lo hi s0 ⊢ P)
    (hreach : Reaches ⟨prog, onExit, oom, fun _ => False⟩ s0.rip P (fun _ => ⌜False⌝))
    (hfd1 : s0.os.fs.fds 1#64 = some ({ accMode := .wronly, kind := .stdio } : AsmCore.FdEntry) := by rfl)
    (hfd2 : s0.os.fs.fds 2#64 = some ({ accMode := .wronly, kind := .stdio } : AsmCore.FdEntry) := by rfl)
    (hstd : s0.os.fs.stdioClosed = 0#3 := by rfl) (hpos : s0.os.fs.stdinPos = 0 := by rfl)
    (hq : s0.os.fs.stdinQueue = [] := by rfl) (hcwd : s0.os.fs.cwd = AsmCore.rootInodeId := by rfl)
    (humask : s0.os.fs.umask = 0o022#16 := by rfl)
    (hofd : FsOfdValid s0.os.fs := by first | exact fsOfdValid_initFsState _ | exact fsOfdValid_empty) :
    X86.Process.SingleProcessRunsTo prog s0 onExit oom :=
  reaches_adequacy_ownFrag hrun (X86.World.x86WorldRel_initWorldFragBrk hva hsig hstdin hlo hhi hunmap hfd1 hfd2 hstd hpos hq hcwd humask hofd) hP hreach
theorem execAt_adequacy_fullStateWorldBrk {lo hi : Nat}
    {prog : X86.Program} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {s0 : X86.State} (hrun : s0.status = .Running)
    (hva : ∀ a : BitVec 64, (s0.mem.perm a).mapped = true → a.toNat < X86_USER_VA_LIMIT.toNat)
    (hsig : (s0.os.sigPending &&& ~~~s0.os.sigMask) = 0#64 ∧
            (s0.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK) = 0#64 ∧ s0.os.rlimits = {})
    (hstdin : s0.os.fs.fds 0#64 = some ({ accMode := .rdonly, kind := .stdio } : AsmCore.FdEntry))
    (hlo : lo ≤ hi) (hhi : hi ≤ X86_USER_VA_LIMIT.toNat)
    (hunmap : ∀ a : BitVec 64, lo ≤ a.toNat → a.toNat < hi → s0.mem.perm a = none)
    (hexec : fullStateWorldBrk lo hi s0 ⊢ ExecAt ⟨prog, onExit, oom, fun _ => False⟩ s0.rip)
    (hfd1 : s0.os.fs.fds 1#64 = some ({ accMode := .wronly, kind := .stdio } : AsmCore.FdEntry) := by rfl)
    (hfd2 : s0.os.fs.fds 2#64 = some ({ accMode := .wronly, kind := .stdio } : AsmCore.FdEntry) := by rfl)
    (hstd : s0.os.fs.stdioClosed = 0#3 := by rfl) (hpos : s0.os.fs.stdinPos = 0 := by rfl)
    (hq : s0.os.fs.stdinQueue = [] := by rfl) (hcwd : s0.os.fs.cwd = AsmCore.rootInodeId := by rfl)
    (humask : s0.os.fs.umask = 0o022#16 := by rfl)
    (hofd : FsOfdValid s0.os.fs := by first | exact fsOfdValid_initFsState _ | exact fsOfdValid_empty) :
    X86.Process.SingleProcessRunsTo prog s0 onExit oom :=
  reaches_adequacy_fullStateWorldBrk hrun hva hsig hstdin hlo hhi hunmap Entails.rfl
    (Reaches.iff_execAt.mpr (Entails.trans (sepConj_elim_left _ _) hexec)) hfd1 hfd2 hstd hpos hq hcwd humask hofd

/-! ## 10. Sealed Effect-Trace Channels, `ExecAtEff`, `ReachesEff`, & Ground Bridge -/

private opaque ownEffSep_seal :
    { f : AtomSep.EffFragCore X86.X86DivW → SepProp //
      f = fun x => SepProp.ofU (X86.World.ownEffFrag x) } :=
  ⟨fun x => SepProp.ofU (X86.World.ownEffFrag x), rfl⟩
private def ownEffSep (f : AtomSep.EffFragCore X86.X86DivW) : SepProp := ownEffSep_seal.1 f
private theorem ownEffSep_unseal (f : AtomSep.EffFragCore X86.X86DivW) :
    ownEffSep f = SepProp.ofU (X86.World.ownEffFrag f) :=
  congrFun ownEffSep_seal.2 f
@[simp] private theorem ownEffSep_toU (f : AtomSep.EffFragCore X86.X86DivW) :
    (ownEffSep f).toU = X86.World.ownEffFrag f := by
  rw [ownEffSep_unseal, SepProp.toU_ofU]
private theorem ownEffSep_unit : ownEffSep (Iris.UORA.unit : AtomSep.EffFragCore X86.X86DivW) = emp :=
  sepProp_eq_of_raw X86.World.ownEffFrag_unit
private theorem ownEffSep_op (f1 f2 : AtomSep.EffFragCore X86.X86DivW) :
    ownEffSep (f1 • f2) = (ownEffSep f1 ∗ ownEffSep f2) :=
  sepProp_eq_of_raw (X86.World.ownEffFrag_op f1 f2)

/-- Exclusive ownership of the raw architectural effect trace accumulated so far. -/
def effectsOwn (eff : List X86.Effect) : SepProp := ownEffSep (X86.World.fragEffEffects eff)
/-- Persistent witness that the raw effect-trace channel has been relinquished (ignored). -/
def effectsIgnored : SepProp := ownEffSep X86.World.fragEffEffectsIgnored
/-- Exclusive ownership of the projected constant-time trace (`AsmCore.ctTrace?`) accumulated so far. -/
def ctTraceOwn (ct : List X86.Effect) : SepProp := ownEffSep (X86.World.fragEffCtTrace ct)
/-- Persistent witness that the constant-time trace channel has been relinquished (ignored). -/
def ctTraceIgnored : SepProp := ownEffSep X86.World.fragEffCtTraceIgnored
/-- Exclusive ownership of the external syscall-event trace accumulated so far. -/
def syscallTraceOwn (st : List AsmCore.SyscallEvent) : SepProp :=
  ownEffSep (X86.World.fragEffSyscallTrace st)
/-- Persistent witness that the external syscall-trace channel has been relinquished (ignored). -/
def syscallTraceIgnored : SepProp := ownEffSep X86.World.fragEffSyscallTraceIgnored
/-- Persistent witness of the process memory-access-byte cap (`none` = unbounded). -/
def memCapOwn (cap : Option Nat) : SepProp := ownEffSep (X86.World.fragEffMemCap cap)
/-- Additive supply of `k` remaining memory-access-byte credits. -/
def memCredits (k : Nat) : SepProp := ownEffSep (X86.World.fragEffMemCredits k)
/-- Persistent unbounded memory-access-byte credit supply (can mint arbitrary `memCredits k`). -/
def memCreditsUnbounded : SepProp := ownEffSep X86.World.fragEffMemCreditsUnbounded
/-- Lower-bound witness that at least `k` memory-access bytes have been spent. -/
def memSpent (k : Nat) : SepProp := ownEffSep (X86.World.fragEffMemSpent k)
/-- Standard persistent context for unbounded constant-time proofs: raw and syscall trace channels
    ignored, and unbounded memory-access byte credits available. -/
abbrev ctUnboundedCtx : SepProp :=
  effectsIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded

@[simp] private theorem effectsOwn_toU (eff : List X86.Effect) :
    (effectsOwn eff).toU = X86.World.ownEffFrag (X86.World.fragEffEffects eff) := ownEffSep_toU _
@[simp] private theorem effectsIgnored_toU :
    effectsIgnored.toU = X86.World.ownEffFrag X86.World.fragEffEffectsIgnored := ownEffSep_toU _
@[simp] private theorem ctTraceOwn_toU (ct : List X86.Effect) :
    (ctTraceOwn ct).toU = X86.World.ownEffFrag (X86.World.fragEffCtTrace ct) := ownEffSep_toU _
@[simp] private theorem ctTraceIgnored_toU :
    ctTraceIgnored.toU = X86.World.ownEffFrag X86.World.fragEffCtTraceIgnored := ownEffSep_toU _
@[simp] private theorem syscallTraceOwn_toU (st : List AsmCore.SyscallEvent) :
    (syscallTraceOwn st).toU = X86.World.ownEffFrag (X86.World.fragEffSyscallTrace st) := ownEffSep_toU _
@[simp] private theorem syscallTraceIgnored_toU :
    syscallTraceIgnored.toU = X86.World.ownEffFrag X86.World.fragEffSyscallTraceIgnored := ownEffSep_toU _
@[simp] private theorem memCapOwn_toU (cap : Option Nat) :
    (memCapOwn cap).toU = X86.World.ownEffFrag (X86.World.fragEffMemCap cap) := ownEffSep_toU _
@[simp] private theorem memCredits_toU (k : Nat) :
    (memCredits k).toU = X86.World.ownEffFrag (X86.World.fragEffMemCredits k) := ownEffSep_toU _
@[simp] private theorem memCreditsUnbounded_toU :
    memCreditsUnbounded.toU = X86.World.ownEffFrag X86.World.fragEffMemCreditsUnbounded := ownEffSep_toU _
@[simp] private theorem memSpent_toU (k : Nat) :
    (memSpent k).toU = X86.World.ownEffFrag (X86.World.fragEffMemSpent k) := ownEffSep_toU _

instance sepPersistent_effectsIgnored : SepPersistent effectsIgnored where
  persistent := by
    rw [Entails_unseal, pers_toU, effectsIgnored_toU]
    exact X86.World.ownEffFrag_effectsIgnored_persistent.persistent
instance sepPersistent_ctTraceIgnored : SepPersistent ctTraceIgnored where
  persistent := by
    rw [Entails_unseal, pers_toU, ctTraceIgnored_toU]
    exact X86.World.ownEffFrag_ctTraceIgnored_persistent.persistent
instance sepPersistent_syscallTraceIgnored : SepPersistent syscallTraceIgnored where
  persistent := by
    rw [Entails_unseal, pers_toU, syscallTraceIgnored_toU]
    exact X86.World.ownEffFrag_syscallTraceIgnored_persistent.persistent
instance sepPersistent_memCapOwn (cap : Option Nat) : SepPersistent (memCapOwn cap) where
  persistent := by
    rw [Entails_unseal, pers_toU, memCapOwn_toU]
    exact (X86.World.ownEffFrag_memCap_persistent cap).persistent
instance sepPersistent_memCreditsUnbounded : SepPersistent memCreditsUnbounded where
  persistent := by
    rw [Entails_unseal, pers_toU, memCreditsUnbounded_toU]
    exact X86.World.ownEffFrag_memCreditsUnbounded_persistent.persistent

@[simp] theorem memCredits_zero : memCredits 0 = emp :=
  sepProp_eq_of_raw X86.World.ownEffFrag_memCredits_zero
theorem memCredits_add (a b : Nat) : memCredits (a + b) = (memCredits a ∗ memCredits b) :=
  sepProp_eq_of_raw (X86.World.ownEffFrag_memCredits_add a b)
theorem memCreditsUnbounded_mint (k : Nat) :
    memCreditsUnbounded = (memCredits k ∗ memCreditsUnbounded) := by
  unfold memCreditsUnbounded memCredits
  rw [← ownEffSep_op]
  congr 1

theorem effectsOwn_to_ignored (eff : List X86.Effect) : effectsOwn eff ⊢ |==> effectsIgnored := by
  unseal_sep; rw [effectsOwn_toU, effectsIgnored_toU]; exact X86.World.ownEffFrag_effects_to_ignored eff
theorem ctTraceOwn_to_ignored (ct : List X86.Effect) : ctTraceOwn ct ⊢ |==> ctTraceIgnored := by
  unseal_sep; rw [ctTraceOwn_toU, ctTraceIgnored_toU]; exact X86.World.ownEffFrag_ctTrace_to_ignored ct
theorem syscallTraceOwn_to_ignored (st : List AsmCore.SyscallEvent) :
    syscallTraceOwn st ⊢ |==> syscallTraceIgnored := by
  unseal_sep; rw [syscallTraceOwn_toU, syscallTraceIgnored_toU]
  exact X86.World.ownEffFrag_syscallTrace_to_ignored st

/-- Discard the raw and syscall trace channels from an initial unbounded effect supply, entering
    `ctUnboundedCtx ∗ ctTraceOwn []`. -/
theorem enter_ctUnboundedCtx :
    (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗ memCreditsUnbounded) ⊢
      |==> (ctUnboundedCtx ∗ ctTraceOwn []) := by
  refine Entails.trans
    (sepConj_mono (effectsOwn_to_ignored [])
      (sepConj_mono (bupd_intro (ctTraceOwn []))
        (sepConj_mono (syscallTraceOwn_to_ignored []) (bupd_intro memCreditsUnbounded)))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (bupd_sepConj _ _))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (bupd_sepConj _ _)) ?_
  refine Entails.trans (bupd_sepConj _ _) ?_
  refine bupd_mono ?_
  unfold ctUnboundedCtx
  exact Entails.of_eq (by ac_rfl)

private opaque ExecAtEff_seal :
    { f : X86.Program → (AsmCore.Process.ProcessOutcome → List X86.Effect → Prop) →
        BitVec 64 → SepProp //
      f = fun prog onExit pc => SepProp.ofU (X86.Model.ExecAtEffRaw prog onExit pc) } :=
  ⟨fun prog onExit pc => SepProp.ofU (X86.Model.ExecAtEffRaw prog onExit pc), rfl⟩
/-- Sealed traced execution anchor over `X86.stepEffects` (x86-64 `.classicCt`). -/
def ExecAtEff (prog : X86.Program)
    (onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop) (pc : BitVec 64) : SepProp :=
  ExecAtEff_seal.1 prog onExit pc
private theorem ExecAtEff_unseal (prog : X86.Program)
    (onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop) (pc : BitVec 64) :
    ExecAtEff prog onExit pc = SepProp.ofU (X86.Model.ExecAtEffRaw prog onExit pc) :=
  congrFun (congrFun (congrFun ExecAtEff_seal.2 prog) onExit) pc
@[simp] private theorem ExecAtEff_toU (prog : X86.Program)
    (onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop) (pc : BitVec 64) :
    (ExecAtEff prog onExit pc).toU = X86.Model.ExecAtEffRaw prog onExit pc := by
  rw [ExecAtEff_unseal, SepProp.toU_ofU]

private opaque ReachesEff_seal :
    { f : X86.Program → (AsmCore.Process.ProcessOutcome → List X86.Effect → Prop) →
        BitVec 64 → SepProp → (BitVec 64 → SepProp) → Prop //
      f = fun prog onExit pc P post =>
        X86.Model.ReachesEffRaw prog onExit pc P.toU (fun pc' => (post pc').toU) } :=
  ⟨fun prog onExit pc P post =>
    X86.Model.ReachesEffRaw prog onExit pc P.toU (fun pc' => (post pc').toU), rfl⟩
/-- Sealed traced CPS Hoare judgment over `X86.SepProp` directly tracking `X86.stepEffects`. -/
def ReachesEff (prog : X86.Program)
    (onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop)
    (pc : BitVec 64) (P : SepProp) (post : BitVec 64 → SepProp) : Prop :=
  ReachesEff_seal.1 prog onExit pc P post
private theorem ReachesEff_unseal (prog : X86.Program)
    (onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop)
    (pc : BitVec 64) (P : SepProp) (post : BitVec 64 → SepProp) :
    ReachesEff prog onExit pc P post =
      X86.Model.ReachesEffRaw prog onExit pc P.toU (fun pc' => (post pc').toU) :=
  congrFun (congrFun (congrFun (congrFun (congrFun ReachesEff_seal.2 prog) onExit) pc) P) post

local macro "unseal_eff" : tactic =>
  `(tactic| simp +zetaDelta only [Entails_unseal, emp_toU, pure_toU, sepConj_toU, sepImp_toU,
    sepAnd_toU, sepOr_toU, sepExists_toU, sepForall_toU, pers_toU, bupd_toU, SepProp.toU_ofU,
    dfracToIris_full, dfracToIris_discarded, ownFragSep_toU, ownEffSep_toU,
    regsOwn_toU, fsBaseOwnAt_toU, fsBaseOwn_toU, gsBaseOwn_toU, ptsTo_toU, ptsToUninit_toU,
    codeAt_toU, effectsOwn_toU, effectsIgnored_toU, ctTraceOwn_toU, ctTraceIgnored_toU,
    syscallTraceOwn_toU, syscallTraceIgnored_toU, memCapOwn_toU, memCredits_toU,
    memCreditsUnbounded_toU, memSpent_toU, ExecAt_toU, Reaches_unseal,
    ExecAtEff_toU, ReachesEff_unseal] at *)

namespace ExecAtEff

theorem bupd {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop} {pc : BitVec 64} :
    (|==> ExecAtEff prog onExit pc) ⊢ ExecAtEff prog onExit pc := by
  unseal_eff; exact X86.Model.bupd_execAtEffRaw

theorem bupd_left {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop} {pc : BitVec 64}
    {P Q : SepProp} (hupd : P ⊢ |==> Q) (hexec : Q ⊢ ExecAtEff prog onExit pc) :
    P ⊢ ExecAtEff prog onExit pc :=
  Entails.trans hupd (Entails.trans (bupd_mono hexec) bupd)

theorem mono {prog : X86.Program}
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {pc : BitVec 64} (hmono : ∀ out tr, onExit1 out tr → onExit2 out tr) :
    ExecAtEff prog onExit1 pc ⊢ ExecAtEff prog onExit2 pc := by
  unseal_eff; exact X86.Model.execAtEffRaw_mono hmono

theorem of_execAt {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop} {pc : BitVec 64} :
    ExecAt ⟨prog, fun o => ∀ trEff, onExit o trEff, fun _ => False, fun _ => False⟩ pc ⊢
      ExecAtEff prog onExit pc := by
  unseal_eff; exact X86.Model.execAtRaw_to_execAtEffRaw

theorem materialize_uninit {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop} {pc : BitVec 64}
    {P : SepProp} {addr : BitVec 64} {len : Nat}
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      (ptsTo addr .full bs ∗ P) ⊢ ExecAtEff prog onExit pc) :
    (ptsToUninit addr len ∗ P) ⊢ ExecAtEff prog onExit pc := by
  have hraw : ∀ bs : List (BitVec 8), bs.length = len →
      Iris.BI.BIBase.Entails
        (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragPtsTo addr (.own 1) bs)) P.toU)
        (X86.Model.ExecAtEffRaw prog onExit pc) := fun bs hlen => by
    have hb := h bs hlen; unseal_eff; exact hb
  unseal_eff
  unfold X86.Model.ExecAtEffRaw
  refine Iris.BI.forall_intro fun box => Iris.BI.forall_intro fun horizon =>
    Iris.BI.forall_intro fun tr => Iris.BI.forall_intro fun eff =>
    Iris.BI.forall_intro fun memCap => Iris.BI.forall_intro fun synced =>
    Iris.BI.forall_intro fun s => Iris.BI.wand_intro (Iris.BI.wand_intro ?_)
  let bs : List (BitVec 8) :=
    List.ofFn fun i : Fin len => s.mem.read8 (addr + BitVec.ofNat 64 i.val)
  have hbs_len : bs.length = len := List.length_ofFn
  let U : Iris.UPred X86.World.X86WorldUR := X86.World.ownFrag (X86.World.fragPtsToUninit addr len)
  let B : Iris.UPred X86.World.X86WorldUR := X86.World.ownFrag (X86.World.fragPtsTo addr (.own 1) bs)
  let SI : Iris.UPred X86.World.X86WorldUR := X86.World.StateInterp s
  let TI : Iris.UPred X86.World.X86WorldUR := X86.World.StopTraceEffInterp box.val tr true eff memCap horizon synced
  let Phi : Iris.UPred X86.World.X86WorldUR := Iris.BI.BIBase.pure (s.status = .Running ∧ s.rip = pc ∧ tr.getLast? = some s ∧
    (synced = true → eff = AtomSep.traceEffectsCore (X86.stepEffects prog) tr))
  have hre1 : Iris.BI.BIBase.Entails
      (Iris.BI.BIBase.sep (Iris.BI.BIBase.sep (Iris.BI.BIBase.sep U P.toU) Phi) (Iris.BI.BIBase.sep SI TI))
      (Iris.BI.BIBase.sep (Iris.BI.BIBase.sep SI U) (Iris.BI.BIBase.sep (Iris.BI.BIBase.sep P.toU Phi) TI)) := by
    have h1 : Iris.BI.BIBase.Entails (Iris.BI.BIBase.sep (Iris.BI.BIBase.sep U P.toU) Phi)
        (Iris.BI.BIBase.sep U (Iris.BI.BIBase.sep P.toU Phi)) := Iris.BI.sep_assoc.mp
    refine (Iris.BI.sep_mono_left h1).trans ?_
    refine Iris.BI.sep_assoc.mp.trans ?_
    refine (Iris.BI.sep_mono_right (Iris.BI.sep_assoc.mpr.trans
      (Iris.BI.sep_mono_left Iris.BI.sep_comm.mp))).trans ?_
    refine (Iris.BI.sep_mono_right Iris.BI.sep_assoc.mp).trans ?_
    refine Iris.BI.sep_assoc.mpr.trans ?_
    exact Iris.BI.sep_mono_left Iris.BI.sep_comm.mp
  have hre2 : Iris.BI.BIBase.Entails
      (Iris.BI.BIBase.sep (Iris.BI.BIBase.sep SI B) (Iris.BI.BIBase.sep (Iris.BI.BIBase.sep P.toU Phi) TI))
      (Iris.BI.BIBase.sep (Iris.BI.BIBase.sep (Iris.BI.BIBase.sep B P.toU) Phi) (Iris.BI.BIBase.sep SI TI)) := by
    refine (Iris.BI.sep_mono_left Iris.BI.sep_comm.mp).trans ?_
    refine Iris.BI.sep_assoc.mp.trans ?_
    refine (Iris.BI.sep_mono_right (Iris.BI.sep_assoc.mpr.trans
      (Iris.BI.sep_mono_left Iris.BI.sep_comm.mp))).trans ?_
    refine (Iris.BI.sep_mono_right Iris.BI.sep_assoc.mp).trans ?_
    refine Iris.BI.sep_assoc.mpr.trans ?_
    exact Iris.BI.sep_mono_left Iris.BI.sep_assoc.mpr
  refine hre1.trans ((Iris.BI.sep_mono_left (ExecAt.state_uninit_to_ptsTo_upd s addr len)).trans ?_)
  refine Iris.BIUpdate.frame_right.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)
  refine hre2.trans ?_
  have hcont := hraw bs hbs_len
  unfold X86.Model.ExecAtEffRaw at hcont
  have hs1 := ((((((hcont.trans (Iris.BI.forall_elim box)).trans
    (Iris.BI.forall_elim horizon)).trans (Iris.BI.forall_elim tr)).trans
    (Iris.BI.forall_elim eff)).trans (Iris.BI.forall_elim memCap)).trans
    (Iris.BI.forall_elim synced)).trans (Iris.BI.forall_elim s)
  exact (Iris.BI.sep_mono_left (Iris.BI.wand_elim hs1)).trans (Iris.BI.wand_elim .rfl)

end ExecAtEff

namespace ReachesEff

theorem iff_execAtEff {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {pc : BitVec 64} {P : SepProp} {post : BitVec 64 → SepProp} :
    ReachesEff prog onExit pc P post ↔
      (P ∗ (∀ₛ pc', post pc' -∗ ExecAtEff prog onExit pc')) ⊢ ExecAtEff prog onExit pc := by
  unseal_eff
  exact ⟨fun h => Iris.BI.wand_elim h, fun h => Iris.BI.wand_intro h⟩

theorem refl (prog : X86.Program)
    (onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop)
    (pc : BitVec 64) (P : SepProp) :
    ReachesEff prog onExit pc P (fun pc' => ⌜pc' = pc⌝ ∗ P) := by
  unseal_eff; exact X86.Model.ReachesEffRaw.refl prog onExit pc P.toU

theorem conseq {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {pc : BitVec 64} {P P' : SepProp} {post post' : BitVec 64 → SepProp}
    (hpre : P' ⊢ P) (hreach : ReachesEff prog onExit pc P post)
    (hpost : ∀ pc', post pc' ⊢ post' pc') :
    ReachesEff prog onExit pc P' post' := by
  unseal_eff; exact X86.Model.ReachesEffRaw.conseq hpre hpost hreach

theorem mono_pre {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {pc : BitVec 64} {P P' : SepProp} {post : BitVec 64 → SepProp}
    (hpre : P' ⊢ P) (hreach : ReachesEff prog onExit pc P post) :
    ReachesEff prog onExit pc P' post :=
  conseq hpre hreach (fun _ => Entails.rfl)

theorem mono_post {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {pc : BitVec 64} {P : SepProp} {post post' : BitVec 64 → SepProp}
    (hreach : ReachesEff prog onExit pc P post) (hpost : ∀ pc', post pc' ⊢ post' pc') :
    ReachesEff prog onExit pc P post' :=
  conseq Entails.rfl hreach hpost

theorem frame {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {pc : BitVec 64} {P : SepProp} {post : BitVec 64 → SepProp} (F : SepProp)
    (hreach : ReachesEff prog onExit pc P post) :
    ReachesEff prog onExit pc (P ∗ F) (fun pc' => post pc' ∗ F) := by
  unseal_eff; exact X86.Model.ReachesEffRaw.frame F.toU hreach

theorem trans {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {pc : BitVec 64} {P : SepProp} {mid post : BitVec 64 → SepProp}
    (h1 : ReachesEff prog onExit pc P mid)
    (h2 : ∀ pc', ReachesEff prog onExit pc' (mid pc') post) :
    ReachesEff prog onExit pc P post := by
  unseal_eff; exact X86.Model.ReachesEffRaw.trans h1 h2

theorem pure_left {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {pc : BitVec 64} {φ : Prop} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : φ → ReachesEff prog onExit pc P post) :
    ReachesEff prog onExit pc (⌜φ⌝ ∗ P) post := by
  unseal_eff; exact X86.Model.ReachesEffRaw.pure_left h

theorem exists_left {α : Sort _} {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {pc : BitVec 64} {Φ : α → SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ x, ReachesEff prog onExit pc (Φ x) post) :
    ReachesEff prog onExit pc (∃ₛ x, Φ x) post := by
  unseal_eff; exact X86.Model.ReachesEffRaw.exists_left h

theorem bupd_left {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {pc : BitVec 64} {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hupd : P ⊢ |==> Q) (hreach : ReachesEff prog onExit pc Q post) :
    ReachesEff prog onExit pc P post := by
  unseal_eff; exact X86.Model.ReachesEffRaw.bupd_left hupd hreach

theorem to_execAtEff {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {pc : BitVec 64} {P : SepProp} {post : BitVec 64 → SepProp}
    (hreach : ReachesEff prog onExit pc P post)
    (hcont : ∀ pc', post pc' ⊢ ExecAtEff prog onExit pc') :
    P ⊢ ExecAtEff prog onExit pc :=
  Entails.trans (Entails.of_eq (sepConj_emp P).symm)
    (Entails.trans
      (sepConj_mono_right P (sepForall_intro fun pc' => sepImp_intro (Entails.trans (sepConj_elim_right _ _) (hcont pc'))))
      (iff_execAtEff.mp hreach))

theorem materialize_uninit {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {pc : BitVec 64} {P : SepProp} {addr : BitVec 64} {len : Nat} {post : BitVec 64 → SepProp}
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      ReachesEff prog onExit pc (ptsTo addr .full bs ∗ P) post) :
    ReachesEff prog onExit pc (ptsToUninit addr len ∗ P) post := by
  refine iff_execAtEff.mpr ?_
  rw [sepConj_assoc]
  refine ExecAtEff.materialize_uninit fun bs hlen => ?_
  rw [← sepConj_assoc]
  exact iff_execAtEff.mp (h bs hlen)

/-- Unconditional lift from `X86.Reaches` (with `oom = False`, `onFault = False`) to `X86.ExecAtEff`
    whenever the exit predicate is trace-independent and the continuation enters `ExecAt`. -/
theorem of_reaches {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {pc : BitVec 64} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches ⟨prog, fun o => ∀ trEff, onExit o trEff, fun _ => False, fun _ => False⟩ pc P post)
    (hcont : ∀ pc', post pc' ⊢ ExecAt ⟨prog, fun o => ∀ trEff, onExit o trEff, fun _ => False, fun _ => False⟩ pc') :
    P ⊢ ExecAtEff prog onExit pc :=
  Entails.trans
    (Entails.trans (Entails.of_eq (sepConj_emp P).symm)
      (Entails.trans
        (sepConj_mono_right P (sepForall_intro fun pc' => sepImp_intro (Entails.trans (sepConj_elim_right _ _) (hcont pc'))))
        (Reaches.iff_execAt.mp h)))
    ExecAtEff.of_execAt

/-- Helper `EffFragStepCore` for `ctUnboundedCtx ∗ ctTraceOwn ct` advancing by `ctDelta`. -/
private theorem effFragStep_ctUnbounded (ct ctDelta : List X86.Effect)
    {Pdelta : List X86.Effect → Prop}
    (hct : ∀ d, Pdelta d → AsmCore.ctTrace? d = some ctDelta) :
    AtomSep.EffFragStepCore Pdelta (fun _ => True) id
      (Iris.ORA.op X86.World.fragEffEffectsIgnored
        (Iris.ORA.op X86.World.fragEffSyscallTraceIgnored
          (Iris.ORA.op X86.World.fragEffMemCreditsUnbounded (X86.World.fragEffCtTrace ct))))
      (Iris.ORA.op X86.World.fragEffEffectsIgnored
        (Iris.ORA.op X86.World.fragEffSyscallTraceIgnored
          (Iris.ORA.op X86.World.fragEffMemCreditsUnbounded (X86.World.fragEffCtTrace (ct ++ ctDelta))))) := by
  have hpre :
      Iris.ORA.op X86.World.fragEffEffectsIgnored
        (Iris.ORA.op X86.World.fragEffSyscallTraceIgnored
          (Iris.ORA.op X86.World.fragEffMemCreditsUnbounded (X86.World.fragEffCtTrace ct))) =
      ({ eff := .ignored, ct := .own ct, sysc := .ignored, memCred := .unbounded } :
        AtomSep.EffFragCore X86.X86DivW) := by
    apply AtomSep.EffFragCore.ext <;> rfl
  have hpost :
      Iris.ORA.op X86.World.fragEffEffectsIgnored
        (Iris.ORA.op X86.World.fragEffSyscallTraceIgnored
          (Iris.ORA.op X86.World.fragEffMemCreditsUnbounded (X86.World.fragEffCtTrace (ct ++ ctDelta)))) =
      ({ eff := .ignored, ct := .own (ct ++ ctDelta), sysc := .ignored, memCred := .unbounded } :
        AtomSep.EffFragCore X86.X86DivW) := by
    apply AtomSep.EffFragCore.ext <;> rfl
  rw [hpre, hpost]
  exact AtomSep.EffFragStepCore.of_channels .ignored (.own ct ctDelta hct) .ignored .unbounded .any

/-- Traced single-step rule for pure (non-memory) x86-64 instructions over `ctUnboundedCtx ∗ ctTraceOwn ct`. -/
theorem step_pure_ct {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {pc nextPc : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {rb rb' : X86Regs} {ug : BitVec 16} {uf : RFlagsMask}
    {ct ctDelta : List X86.Effect}
    (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧ X86Regs.ofState res.state = rb' ∧
      res.state.mem = s.mem ∧ res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf ∧
      ∀ s', res.Agrees s' → AsmCore.ctTrace? (.pc pc :: X86.instEffects s s' inst bs.length) = some ctDelta)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    ReachesEff prog onExit pc
      (codeAt pc bs ∗ regsOwn rb ∗ ctUnboundedCtx ∗ ctTraceOwn ct)
      (fun pc' => ⌜pc' = nextPc⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ regsOwn rbFinal) ∗
        ctUnboundedCtx ∗ ctTraceOwn (ct ++ ctDelta)) := by
  have h1 := X86.Model.step_pure_eff_raw (prog := prog) (onExit := onExit)
    (Pdelta := fun d => AsmCore.ctTrace? d = some ctDelta)
    hext hpos hle15 hdec (effFragStep_ctUnbounded ct ctDelta fun _ h => h) heval hdet hnoHi32
  have hpreEq :
      (codeAt pc bs ∗ regsOwn rb ∗ ctUnboundedCtx ∗ ctTraceOwn ct).toU =
      Iris.BI.BIBase.sep
        (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragCodeAt pc bs))
          (X86.World.ownFrag (X86.World.fragRegs rb)))
        (X86.World.ownEffFrag
          (Iris.ORA.op X86.World.fragEffEffectsIgnored
            (Iris.ORA.op X86.World.fragEffSyscallTraceIgnored
              (Iris.ORA.op X86.World.fragEffMemCreditsUnbounded (X86.World.fragEffCtTrace ct))))) := by
    unfold ctUnboundedCtx
    simp only [sepConj_toU, codeAt_toU, regsOwn_toU, effectsIgnored_toU, syscallTraceIgnored_toU,
      memCreditsUnbounded_toU, ctTraceOwn_toU, X86.World.ownEffFrag_op, Iris.BI.sep_assoc.to_eq]
  have hpostEq : ∀ pc',
      (⌜pc' = nextPc⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ regsOwn rbFinal) ∗
        ctUnboundedCtx ∗ ctTraceOwn (ct ++ ctDelta)).toU =
      Iris.BI.BIBase.sep (Iris.BI.BIBase.pure (pc' = nextPc))
        (Iris.BI.BIBase.sep
          (Iris.BI.BIBase.exists fun rbFinal : X86Regs =>
            Iris.BI.BIBase.sep (Iris.BI.BIBase.pure (X86Regs.agreeExcept ug uf rb' rbFinal))
              (X86.World.ownFrag (X86.World.fragRegs rbFinal)))
          (X86.World.ownEffFrag
            (Iris.ORA.op X86.World.fragEffEffectsIgnored
              (Iris.ORA.op X86.World.fragEffSyscallTraceIgnored
                (Iris.ORA.op X86.World.fragEffMemCreditsUnbounded (X86.World.fragEffCtTrace (ct ++ ctDelta))))))) := by
    intro pc'
    unfold ctUnboundedCtx
    simp only [sepConj_toU, pure_toU, sepExists_toU, regsOwn_toU, effectsIgnored_toU,
      syscallTraceIgnored_toU, memCreditsUnbounded_toU, ctTraceOwn_toU, X86.World.ownEffFrag_op,
      Iris.BI.sep_assoc.to_eq]
  rw [ReachesEff_unseal, hpreEq]
  simpa only [hpostEq] using h1

/-- Traced deterministic single-step rule (`undefGpr = 0`, `undefFlags = {}`) for pure x86-64
    instructions over `ctUnboundedCtx ∗ ctTraceOwn ct`. -/
theorem step_pure_det_ct {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {pc nextPc : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {rb rb' : X86Regs} {ct ctDelta : List X86.Effect}
    (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧ X86Regs.ofState res.state = rb' ∧
      res.state.mem = s.mem ∧ res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = 0#16 ∧ res.undefFlags = {} ∧
      ∀ s', res.Agrees s' → AsmCore.ctTrace? (.pc pc :: X86.instEffects s s' inst bs.length) = some ctDelta)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    ReachesEff prog onExit pc
      (codeAt pc bs ∗ regsOwn rb ∗ ctUnboundedCtx ∗ ctTraceOwn ct)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ regsOwn rb' ∗ ctUnboundedCtx ∗ ctTraceOwn (ct ++ ctDelta)) := by
  have h1 := X86.Model.step_pure_det_eff_raw (prog := prog) (onExit := onExit)
    (Pdelta := fun d => AsmCore.ctTrace? d = some ctDelta)
    hext hpos hle15 hdec (effFragStep_ctUnbounded ct ctDelta fun _ h => h) heval hdet hnoHi32
  have hpreEq :
      (codeAt pc bs ∗ regsOwn rb ∗ ctUnboundedCtx ∗ ctTraceOwn ct).toU =
      Iris.BI.BIBase.sep
        (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragCodeAt pc bs))
          (X86.World.ownFrag (X86.World.fragRegs rb)))
        (X86.World.ownEffFrag
          (Iris.ORA.op X86.World.fragEffEffectsIgnored
            (Iris.ORA.op X86.World.fragEffSyscallTraceIgnored
              (Iris.ORA.op X86.World.fragEffMemCreditsUnbounded (X86.World.fragEffCtTrace ct))))) := by
    unfold ctUnboundedCtx
    simp only [sepConj_toU, codeAt_toU, regsOwn_toU, effectsIgnored_toU, syscallTraceIgnored_toU,
      memCreditsUnbounded_toU, ctTraceOwn_toU, X86.World.ownEffFrag_op, Iris.BI.sep_assoc.to_eq]
  have hpostEq : ∀ pc',
      (⌜pc' = nextPc⌝ ∗ regsOwn rb' ∗ ctUnboundedCtx ∗ ctTraceOwn (ct ++ ctDelta)).toU =
      Iris.BI.BIBase.sep (Iris.BI.BIBase.pure (pc' = nextPc))
        (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragRegs rb'))
          (X86.World.ownEffFrag
            (Iris.ORA.op X86.World.fragEffEffectsIgnored
              (Iris.ORA.op X86.World.fragEffSyscallTraceIgnored
                (Iris.ORA.op X86.World.fragEffMemCreditsUnbounded (X86.World.fragEffCtTrace (ct ++ ctDelta))))))) := by
    intro pc'
    unfold ctUnboundedCtx
    simp only [sepConj_toU, pure_toU, regsOwn_toU, effectsIgnored_toU,
      syscallTraceIgnored_toU, memCreditsUnbounded_toU, ctTraceOwn_toU, X86.World.ownEffFrag_op,
      Iris.BI.sep_assoc.to_eq]
  rw [ReachesEff_unseal, hpreEq]
  simpa only [hpostEq] using h1

/-- Traced single-step rule for memory-reading x86-64 instructions (including `mov` loads and `ret`)
    over `ctUnboundedCtx ∗ ctTraceOwn ct`. -/
theorem step_mem_read_ct {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {pc nextPc addr : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {rb rb' : X86Regs} {q : Dfrac} {memBs : List (BitVec 8)}
    {ug : BitVec 16} {uf : RFlagsMask} {ct ctDelta : List X86.Effect}
    (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.mem.canRead addr memBs.length = true →
      (∀ (i : Nat) (hi : i < memBs.length), s.mem.read8 (addr + BitVec.ofNat 64 i) = memBs[i]'hi) →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧ X86Regs.ofState res.state = rb' ∧
      res.state.mem = s.mem ∧ res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf ∧
      ∀ s', res.Agrees s' → AsmCore.ctTrace? (.pc pc :: X86.instEffects s s' inst bs.length) = some ctDelta)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : isLdmxcsr inst = false := by rfl) :
    ReachesEff prog onExit pc
      (codeAt pc bs ∗ regsOwn rb ∗ ptsTo addr q memBs ∗ ctUnboundedCtx ∗ ctTraceOwn ct)
      (fun pc' => ⌜pc' = nextPc⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ regsOwn rbFinal) ∗
        ptsTo addr q memBs ∗ ctUnboundedCtx ∗ ctTraceOwn (ct ++ ctDelta)) := by
  have h1 := X86.Model.step_mem_read_eff_raw (prog := prog) (onExit := onExit)
    (dq := dfracToIris q) (Pdelta := fun d => AsmCore.ctTrace? d = some ctDelta)
    hext hpos hle15 hdec (effFragStep_ctUnbounded ct ctDelta fun _ h => h) heval hdet hnoHi32 ((isLdmxcsr_eq_model inst).symm.trans hnoLdmxcsr)
  have hpreEq :
      (codeAt pc bs ∗ regsOwn rb ∗ ptsTo addr q memBs ∗ ctUnboundedCtx ∗ ctTraceOwn ct).toU =
      Iris.BI.BIBase.sep
        (Iris.BI.BIBase.sep
          (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragCodeAt pc bs))
            (X86.World.ownFrag (X86.World.fragRegs rb)))
          (X86.World.ownFrag (X86.World.fragPtsTo addr (dfracToIris q) memBs)))
        (X86.World.ownEffFrag
          (Iris.ORA.op X86.World.fragEffEffectsIgnored
            (Iris.ORA.op X86.World.fragEffSyscallTraceIgnored
              (Iris.ORA.op X86.World.fragEffMemCreditsUnbounded (X86.World.fragEffCtTrace ct))))) := by
    unfold ctUnboundedCtx
    simp only [sepConj_toU, codeAt_toU, regsOwn_toU, ptsTo_toU, effectsIgnored_toU,
      syscallTraceIgnored_toU, memCreditsUnbounded_toU, ctTraceOwn_toU, X86.World.ownEffFrag_op,
      Iris.BI.sep_assoc.to_eq]
  have hpostEq : ∀ pc',
      (⌜pc' = nextPc⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ regsOwn rbFinal) ∗
        ptsTo addr q memBs ∗ ctUnboundedCtx ∗ ctTraceOwn (ct ++ ctDelta)).toU =
      Iris.BI.BIBase.sep (Iris.BI.BIBase.pure (pc' = nextPc))
        (Iris.BI.BIBase.sep
          (Iris.BI.BIBase.sep
            (Iris.BI.BIBase.exists fun rbFinal : X86Regs =>
              Iris.BI.BIBase.sep (Iris.BI.BIBase.pure (X86Regs.agreeExcept ug uf rb' rbFinal))
                (X86.World.ownFrag (X86.World.fragRegs rbFinal)))
            (X86.World.ownFrag (X86.World.fragPtsTo addr (dfracToIris q) memBs)))
          (X86.World.ownEffFrag
            (Iris.ORA.op X86.World.fragEffEffectsIgnored
              (Iris.ORA.op X86.World.fragEffSyscallTraceIgnored
                (Iris.ORA.op X86.World.fragEffMemCreditsUnbounded (X86.World.fragEffCtTrace (ct ++ ctDelta))))))) := by
    intro pc'
    unfold ctUnboundedCtx
    simp only [sepConj_toU, pure_toU, sepExists_toU, regsOwn_toU, ptsTo_toU, effectsIgnored_toU,
      syscallTraceIgnored_toU, memCreditsUnbounded_toU, ctTraceOwn_toU, X86.World.ownEffFrag_op,
      Iris.BI.sep_assoc.to_eq]
  rw [ReachesEff_unseal, hpreEq]
  simpa only [hpostEq] using h1

/-- Traced single-step rule for memory-writing x86-64 instructions overwriting `ptsTo addr .full bsOld`
    over `ctUnboundedCtx ∗ ctTraceOwn ct`. -/
theorem step_mem_write_ptsTo_ct {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {pc nextPc addr : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {rb rb' : X86Regs} {bsOld bsNew : List (BitVec 8)}
    {ug : BitVec 16} {uf : RFlagsMask} {ct ctDelta : List X86.Effect}
    (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hlenEq : bsNew.length = bsOld.length)
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.mem.canWrite addr bsNew.length = true →
      s.mem.canRead addr bsOld.length = true →
      (∀ (i : Nat) (hi : i < bsOld.length), s.mem.read8 (addr + BitVec.ofNat 64 i) = bsOld[i]'hi) →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧ X86Regs.ofState res.state = rb' ∧
      (∀ a, res.state.mem.perm a = s.mem.perm a) ∧ (∀ a, res.state.mem.isAnon a = s.mem.isAnon a) ∧
      (∀ (i : Nat) (hi : i < bsNew.length),
        res.state.mem.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
        res.state.mem.read8 (addr + BitVec.ofNat 64 i) = bsNew[i]'hi) ∧
      (∀ a, ¬ (a - addr).toNat < bsNew.length → res.state.mem.cells a = s.mem.cells a) ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf ∧
      ∀ s', res.Agrees s' → AsmCore.ctTrace? (.pc pc :: X86.instEffects s s' inst bs.length) = some ctDelta)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : isLdmxcsr inst = false := by rfl) :
    ReachesEff prog onExit pc
      (codeAt pc bs ∗ regsOwn rb ∗ ptsTo addr .full bsOld ∗ ctUnboundedCtx ∗ ctTraceOwn ct)
      (fun pc' => ⌜pc' = nextPc⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ regsOwn rbFinal) ∗
        ptsTo addr .full bsNew ∗ ctUnboundedCtx ∗ ctTraceOwn (ct ++ ctDelta)) := by
  have h1 := X86.Model.step_mem_write_ptsTo_eff_raw (prog := prog) (onExit := onExit)
    (Pdelta := fun d => AsmCore.ctTrace? d = some ctDelta)
    hext hpos hle15 hdec hlenEq (effFragStep_ctUnbounded ct ctDelta fun _ h => h) heval hdet hnoHi32 ((isLdmxcsr_eq_model inst).symm.trans hnoLdmxcsr)
  have hpreEq :
      (codeAt pc bs ∗ regsOwn rb ∗ ptsTo addr .full bsOld ∗ ctUnboundedCtx ∗ ctTraceOwn ct).toU =
      Iris.BI.BIBase.sep
        (Iris.BI.BIBase.sep
          (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragCodeAt pc bs))
            (X86.World.ownFrag (X86.World.fragRegs rb)))
          (X86.World.ownFrag (X86.World.fragPtsTo addr (.own 1) bsOld)))
        (X86.World.ownEffFrag
          (Iris.ORA.op X86.World.fragEffEffectsIgnored
            (Iris.ORA.op X86.World.fragEffSyscallTraceIgnored
              (Iris.ORA.op X86.World.fragEffMemCreditsUnbounded (X86.World.fragEffCtTrace ct))))) := by
    unfold ctUnboundedCtx
    simp only [sepConj_toU, codeAt_toU, regsOwn_toU, ptsTo_toU, dfracToIris_full, effectsIgnored_toU,
      syscallTraceIgnored_toU, memCreditsUnbounded_toU, ctTraceOwn_toU, X86.World.ownEffFrag_op,
      Iris.BI.sep_assoc.to_eq]
  have hpostEq : ∀ pc',
      (⌜pc' = nextPc⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ regsOwn rbFinal) ∗
        ptsTo addr .full bsNew ∗ ctUnboundedCtx ∗ ctTraceOwn (ct ++ ctDelta)).toU =
      Iris.BI.BIBase.sep (Iris.BI.BIBase.pure (pc' = nextPc))
        (Iris.BI.BIBase.sep
          (Iris.BI.BIBase.sep
            (Iris.BI.BIBase.exists fun rbFinal : X86Regs =>
              Iris.BI.BIBase.sep (Iris.BI.BIBase.pure (X86Regs.agreeExcept ug uf rb' rbFinal))
                (X86.World.ownFrag (X86.World.fragRegs rbFinal)))
            (X86.World.ownFrag (X86.World.fragPtsTo addr (.own 1) bsNew)))
          (X86.World.ownEffFrag
            (Iris.ORA.op X86.World.fragEffEffectsIgnored
              (Iris.ORA.op X86.World.fragEffSyscallTraceIgnored
                (Iris.ORA.op X86.World.fragEffMemCreditsUnbounded (X86.World.fragEffCtTrace (ct ++ ctDelta))))))) := by
    intro pc'
    unfold ctUnboundedCtx
    simp only [sepConj_toU, pure_toU, sepExists_toU, regsOwn_toU, ptsTo_toU, dfracToIris_full,
      effectsIgnored_toU, syscallTraceIgnored_toU, memCreditsUnbounded_toU, ctTraceOwn_toU,
      X86.World.ownEffFrag_op, Iris.BI.sep_assoc.to_eq]
  rw [ReachesEff_unseal, hpreEq]
  simpa only [hpostEq] using h1

/-- Traced single-step rule for memory-writing x86-64 instructions initializing `ptsToUninit`
    over `ctUnboundedCtx ∗ ctTraceOwn ct`. -/
theorem step_mem_write_uninit_ct {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {pc nextPc addr : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {rb rb' : X86Regs} {bsNew : List (BitVec 8)}
    {ug : BitVec 16} {uf : RFlagsMask} {ct ctDelta : List X86.Effect}
    (hext : prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.mem.canWrite addr bsNew.length = true →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧ X86Regs.ofState res.state = rb' ∧
      (∀ a, res.state.mem.perm a = s.mem.perm a) ∧ (∀ a, res.state.mem.isAnon a = s.mem.isAnon a) ∧
      (∀ (i : Nat) (hi : i < bsNew.length),
        res.state.mem.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
        res.state.mem.read8 (addr + BitVec.ofNat 64 i) = bsNew[i]'hi) ∧
      (∀ a, ¬ (a - addr).toNat < bsNew.length → res.state.mem.cells a = s.mem.cells a) ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf ∧
      ∀ s', res.Agrees s' → AsmCore.ctTrace? (.pc pc :: X86.instEffects s s' inst bs.length) = some ctDelta)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : isLdmxcsr inst = false := by rfl) :
    ReachesEff prog onExit pc
      (codeAt pc bs ∗ regsOwn rb ∗ ptsToUninit addr bsNew.length ∗ ctUnboundedCtx ∗ ctTraceOwn ct)
      (fun pc' => ⌜pc' = nextPc⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ regsOwn rbFinal) ∗
        ptsTo addr .full bsNew ∗ ctUnboundedCtx ∗ ctTraceOwn (ct ++ ctDelta)) := by
  have h1 := X86.Model.step_mem_write_uninit_eff_raw (prog := prog) (onExit := onExit)
    (Pdelta := fun d => AsmCore.ctTrace? d = some ctDelta)
    hext hpos hle15 hdec (effFragStep_ctUnbounded ct ctDelta fun _ h => h) heval hdet hnoHi32 ((isLdmxcsr_eq_model inst).symm.trans hnoLdmxcsr)
  have hpreEq :
      (codeAt pc bs ∗ regsOwn rb ∗ ptsToUninit addr bsNew.length ∗ ctUnboundedCtx ∗ ctTraceOwn ct).toU =
      Iris.BI.BIBase.sep
        (Iris.BI.BIBase.sep
          (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragCodeAt pc bs))
            (X86.World.ownFrag (X86.World.fragRegs rb)))
          (X86.World.ownFrag (X86.World.fragPtsToUninit addr bsNew.length)))
        (X86.World.ownEffFrag
          (Iris.ORA.op X86.World.fragEffEffectsIgnored
            (Iris.ORA.op X86.World.fragEffSyscallTraceIgnored
              (Iris.ORA.op X86.World.fragEffMemCreditsUnbounded (X86.World.fragEffCtTrace ct))))) := by
    unfold ctUnboundedCtx
    simp only [sepConj_toU, codeAt_toU, regsOwn_toU, ptsToUninit_toU, effectsIgnored_toU,
      syscallTraceIgnored_toU, memCreditsUnbounded_toU, ctTraceOwn_toU, X86.World.ownEffFrag_op,
      Iris.BI.sep_assoc.to_eq]
  have hpostEq : ∀ pc',
      (⌜pc' = nextPc⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ regsOwn rbFinal) ∗
        ptsTo addr .full bsNew ∗ ctUnboundedCtx ∗ ctTraceOwn (ct ++ ctDelta)).toU =
      Iris.BI.BIBase.sep (Iris.BI.BIBase.pure (pc' = nextPc))
        (Iris.BI.BIBase.sep
          (Iris.BI.BIBase.sep
            (Iris.BI.BIBase.exists fun rbFinal : X86Regs =>
              Iris.BI.BIBase.sep (Iris.BI.BIBase.pure (X86Regs.agreeExcept ug uf rb' rbFinal))
                (X86.World.ownFrag (X86.World.fragRegs rbFinal)))
            (X86.World.ownFrag (X86.World.fragPtsTo addr (.own 1) bsNew)))
          (X86.World.ownEffFrag
            (Iris.ORA.op X86.World.fragEffEffectsIgnored
              (Iris.ORA.op X86.World.fragEffSyscallTraceIgnored
                (Iris.ORA.op X86.World.fragEffMemCreditsUnbounded (X86.World.fragEffCtTrace (ct ++ ctDelta))))))) := by
    intro pc'
    unfold ctUnboundedCtx
    simp only [sepConj_toU, pure_toU, sepExists_toU, regsOwn_toU, ptsTo_toU, dfracToIris_full,
      effectsIgnored_toU, syscallTraceIgnored_toU, memCreditsUnbounded_toU, ctTraceOwn_toU,
      X86.World.ownEffFrag_op, Iris.BI.sep_assoc.to_eq]
  rw [ReachesEff_unseal, hpreEq]
  simpa only [hpostEq] using h1

end ReachesEff

/-! ## 11. Sealed Ground Partial-Heap Bridge (`SepNoStop`, `GroundHoldsExact`, `GroundHoldsAt`) -/

/-- Typeclass witnessing that a sealed `X86.SepProp` does not depend on the stop-trace / effect camera. -/
class SepNoStop (P : SepProp) : Prop where
  private noStop : X86.GroundBridge.NoStopUPred P.toU

instance sepNoStop_emp : SepNoStop emp := ⟨by rw [emp_toU]; exact X86.GroundBridge.NoStopUPred.emp⟩
instance sepNoStop_pure (φ : Prop) : SepNoStop ⌜φ⌝ := ⟨by rw [pure_toU]; exact X86.GroundBridge.NoStopUPred.pure φ⟩
instance sepNoStop_regsOwn (rb : X86Regs) : SepNoStop (regsOwn rb) :=
  ⟨by rw [regsOwn_toU]; exact X86.GroundBridge.NoStopUPred.ownFrag _⟩
instance sepNoStop_fsBaseOwnAt (q : Dfrac) (v : BitVec 64) : SepNoStop (fsBaseOwnAt q v) :=
  ⟨by rw [fsBaseOwnAt_toU]; exact X86.GroundBridge.NoStopUPred.ownFrag _⟩
instance sepNoStop_gsBaseOwn (v : BitVec 64) : SepNoStop (gsBaseOwn v) :=
  ⟨by rw [gsBaseOwn_toU]; exact X86.GroundBridge.NoStopUPred.ownFrag _⟩
instance sepNoStop_cpuOwn (c : CpuProfile) : SepNoStop (cpuOwn c) :=
  ⟨by rw [cpuOwn_toU]; exact X86.GroundBridge.NoStopUPred.ownFrag _⟩
instance sepNoStop_mxcsrCtrlOwn (ctrl : BitVec 32) : SepNoStop (mxcsrCtrlOwn ctrl) :=
  ⟨by rw [mxcsrCtrlOwn_toU]; exact X86.GroundBridge.NoStopUPred.ownFrag _⟩
instance sepNoStop_ptsTo (a : BitVec 64) (q : Dfrac) (bs : List (BitVec 8)) : SepNoStop (ptsTo a q bs) :=
  ⟨by rw [ptsTo_toU]; exact X86.GroundBridge.NoStopUPred.ownFrag _⟩
instance sepNoStop_ptsToUninit (a : BitVec 64) (n : Nat) : SepNoStop (ptsToUninit a n) :=
  ⟨by rw [ptsToUninit_toU]; exact X86.GroundBridge.NoStopUPred.ownFrag _⟩
instance sepNoStop_codeAt (a : BitVec 64) (bs : List (BitVec 8)) : SepNoStop (codeAt a bs) :=
  ⟨by rw [codeAt_toU]; exact X86.GroundBridge.NoStopUPred.ownFrag _⟩
instance sepNoStop_protNoneRange (a : BitVec 64) (n : Nat) : SepNoStop (protNoneRange a n) :=
  ⟨by rw [protNoneRange_toU]; exact X86.GroundBridge.NoStopUPred.ownFrag _⟩
instance sepNoStop_ptsToLazyFree (a : BitVec 64) (n : Nat) : SepNoStop (ptsToLazyFree a n) :=
  ⟨by rw [ptsToLazyFree_toU]; exact X86.GroundBridge.NoStopUPred.ownFrag _⟩
instance sepNoStop_anonRange (a : BitVec 64) (n : Nat) : SepNoStop (anonRange a n) :=
  ⟨by rw [anonRange_toU]; exact X86.GroundBridge.NoStopUPred.ownFrag _⟩
instance sepNoStop_mappedPageTok (p : Nat) : SepNoStop (mappedPageTok p) :=
  ⟨by rw [mappedPageTok_toU]; exact X86.GroundBridge.NoStopUPred.ownFrag _⟩
instance sepNoStop_mappedPageRange (basePage count : Nat) : SepNoStop (mappedPageRange basePage count) :=
  ⟨by rw [mappedPageRange_toU]; exact X86.GroundBridge.NoStopUPred.ownFrag _⟩
instance sepNoStop_physMemOwn (n : Nat) : SepNoStop (physMemOwn n) :=
  ⟨by rw [physMemOwn_toU]; exact X86.GroundBridge.NoStopUPred.ownFrag _⟩
instance sepNoStop_vaSlotsAt (g : AtomSep.VaGranularity) (k : Nat) : SepNoStop (vaSlotsAt g k) :=
  ⟨by rw [vaSlotsAt_toU]; exact X86.GroundBridge.NoStopUPred.ownFrag _⟩
instance sepNoStop_vmaTokenAt (g : AtomSep.VaGranularity) (a : BitVec 64) (n : Nat) :
    SepNoStop (vmaTokenAt g a n) :=
  ⟨by rw [vmaTokenAt_toU]; exact X86.GroundBridge.NoStopUPred.ownFrag _⟩
instance sepNoStop_ghostNatMapAuth (γ : GName) (m : Nat → Option (List (BitVec 8))) :
    SepNoStop (ghostNatMapAuth γ m) :=
  ⟨by unfold ghostNatMapAuth; rw [ownGhostSep_toU]; exact X86.GroundBridge.NoStopUPred.ownGhostSlot _ _ _⟩
instance sepNoStop_ghostNatMapFrag (γ : GName) (k : Nat) (dq : Dfrac) (bs : List (BitVec 8)) :
    SepNoStop (ghostNatMapFrag γ k dq bs) :=
  ⟨by unfold ghostNatMapFrag; rw [ownGhostSep_toU]; exact X86.GroundBridge.NoStopUPred.ownGhostSlot _ _ _⟩
instance sepNoStop_sepConj (P Q : SepProp) [hP : SepNoStop P] [hQ : SepNoStop Q] : SepNoStop (P ∗ Q) :=
  ⟨by rw [sepConj_toU]; exact X86.GroundBridge.NoStopUPred.sep hP.noStop hQ.noStop⟩
instance sepNoStop_sepAnd (P Q : SepProp) [hP : SepNoStop P] [hQ : SepNoStop Q] : SepNoStop (P ∧ₛ Q) :=
  ⟨by rw [sepAnd_toU]; exact X86.GroundBridge.NoStopUPred.and hP.noStop hQ.noStop⟩
instance sepNoStop_sepOr (P Q : SepProp) [hP : SepNoStop P] [hQ : SepNoStop Q] : SepNoStop (P ∨ₛ Q) :=
  ⟨by rw [sepOr_toU]; exact X86.GroundBridge.NoStopUPred.or hP.noStop hQ.noStop⟩
instance sepNoStop_sepExists {α : Sort _} (Φ : α → SepProp) [hΦ : ∀ x, SepNoStop (Φ x)] :
    SepNoStop (∃ₛ x, Φ x) :=
  ⟨by rw [sepExists_toU]; exact X86.GroundBridge.NoStopUPred.exists_ fun x => (hΦ x).noStop⟩
instance sepNoStop_sepForall {α : Sort _} (Φ : α → SepProp) [hΦ : ∀ x, SepNoStop (Φ x)] :
    SepNoStop (∀ₛ x, Φ x) :=
  ⟨by rw [sepForall_toU]; exact X86.GroundBridge.NoStopUPred.forall_ fun x => (hΦ x).noStop⟩
instance sepNoStop_pers (P : SepProp) [hP : SepNoStop P] : SepNoStop (□ P) :=
  ⟨by rw [pers_toU]; exact X86.GroundBridge.NoStopUPred.pers hP.noStop⟩

/-- Sealed state-independent exact holding predicate connecting `AtomSep.GroundHeap` to `X86.SepProp`. -/
def GroundHoldsExact (h : AtomSep.GroundHeap) (P : SepProp) : Prop :=
  X86.GroundBridge.GroundHoldsExactRaw h P.toU

/-- Sealed state-indexed holding predicate connecting `AtomSep.GroundHeap` at `s` to `X86.SepProp`. -/
def GroundHoldsAt (s : X86.State) (h : AtomSep.GroundHeap) (P : SepProp) : Prop :=
  X86.GroundBridge.GroundHoldsAtRaw s h P.toU

namespace GroundHoldsExact

theorem ghostValid {h : AtomSep.GroundHeap} {P : SepProp} (hp : GroundHoldsExact h P) :
    h.GhostValid := X86.GroundBridge.GroundHoldsExactRaw.ghostValid hp
theorem entails {h : AtomSep.GroundHeap} {P Q : SepProp} (hent : P ⊢ Q) (hp : GroundHoldsExact h P) :
    GroundHoldsExact h Q := by
  rw [Entails_unseal] at hent; exact X86.GroundBridge.GroundHoldsExactRaw.entails hent hp
theorem emp : GroundHoldsExact AtomSep.GroundHeap.empty emp := by
  unfold GroundHoldsExact; rw [emp_toU]; exact X86.GroundBridge.GroundHoldsExactRaw.emp
theorem pure {φ : Prop} (hφ : φ) : GroundHoldsExact AtomSep.GroundHeap.empty ⌜φ⌝ := by
  unfold GroundHoldsExact; rw [pure_toU]; exact X86.GroundBridge.GroundHoldsExactRaw.pure hφ
theorem sep {h1 h2 : AtomSep.GroundHeap} {P1 P2 : SepProp}
    (hd : h1.Disjoint h2) (hp1 : GroundHoldsExact h1 P1) (hp2 : GroundHoldsExact h2 P2) :
    GroundHoldsExact (h1.union h2) (P1 ∗ P2) := by
  unfold GroundHoldsExact; rw [sepConj_toU]
  exact X86.GroundBridge.GroundHoldsExactRaw.sep hd hp1 hp2
theorem exists_intro {α : Sort _} {h : AtomSep.GroundHeap} {Φ : α → SepProp}
    (x : α) (hp : GroundHoldsExact h (Φ x)) : GroundHoldsExact h (∃ₛ y, Φ y) := by
  unfold GroundHoldsExact; rw [sepExists_toU]
  exact X86.GroundBridge.GroundHoldsExactRaw.exists_intro x hp
theorem or_intro_left {h : AtomSep.GroundHeap} {P Q : SepProp} (hp : GroundHoldsExact h P) :
    GroundHoldsExact h (P ∨ₛ Q) := by
  unfold GroundHoldsExact; rw [sepOr_toU]
  exact X86.GroundBridge.GroundHoldsExactRaw.or_intro_left hp
theorem or_intro_right {h : AtomSep.GroundHeap} {P Q : SepProp} (hq : GroundHoldsExact h Q) :
    GroundHoldsExact h (P ∨ₛ Q) := by
  unfold GroundHoldsExact; rw [sepOr_toU]
  exact X86.GroundBridge.GroundHoldsExactRaw.or_intro_right hq
theorem to_holdsAt {s : X86.State} {h : AtomSep.GroundHeap} {P : SepProp}
    (hva : ∀ a : BitVec 64, (s.mem.perm a).mapped = true → a.toNat < X86_USER_VA_LIMIT.toNat)
    (hsig : (s.os.sigPending &&& ~~~s.os.sigMask) = 0#64 ∧
            (s.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK) = 0#64 ∧ s.os.rlimits = {})
    (hm : h.Matches s.mem) (hp : GroundHoldsExact h P) :
    GroundHoldsAt s h P :=
  X86.GroundBridge.GroundHoldsExactRaw.to_holdsAt hva hsig hm hp
theorem sep_holdsAt {s : X86.State} {h1 h2 : AtomSep.GroundHeap} {P1 P2 : SepProp}
    (hd : h1.Disjoint h2) (hm1 : h1.Matches s.mem)
    (hp1 : GroundHoldsExact h1 P1) (hp2 : GroundHoldsAt s h2 P2) :
    GroundHoldsAt s (h1.union h2) (P1 ∗ P2) := by
  unfold GroundHoldsAt; rw [sepConj_toU]
  exact X86.GroundBridge.GroundHoldsExactRaw.sep_holdsAt hd hm1 hp1 hp2
theorem ptsTo_full (addr : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64) :
    GroundHoldsExact
      { phys := fun a =>
          if h : (a - addr).toNat < bs.length then some (.rw (bs[(a - addr).toNat]'h)) else none }
      (ptsTo addr .full bs) := by
  unfold GroundHoldsExact; rw [ptsTo_toU, dfracToIris_full]
  exact X86.GroundBridge.GroundHoldsExactRaw.ptsTo_full addr bs hlen
theorem ptsTo_discarded (addr : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64) :
    GroundHoldsExact
      { phys := fun a =>
          if h : (a - addr).toNat < bs.length then some (.ro (bs[(a - addr).toNat]'h)) else none }
      (ptsTo addr .discarded bs) := by
  unfold GroundHoldsExact; rw [ptsTo_toU, dfracToIris_discarded]
  exact X86.GroundBridge.GroundHoldsExactRaw.ptsTo_discarded addr bs hlen
theorem protNoneRange (addr : BitVec 64) (len : Nat) (hlen : len ≤ 2 ^ 64) :
    GroundHoldsExact
      { phys := fun a => if (a - addr).toNat < len then some .protNone else none }
      (X86.protNoneRange addr len) := by
  unfold GroundHoldsExact; rw [protNoneRange_toU]
  exact X86.GroundBridge.GroundHoldsExactRaw.protNoneRange addr len hlen

end GroundHoldsExact

namespace GroundHoldsAt

theorem matches_mem {s : X86.State} {h : AtomSep.GroundHeap} {P : SepProp}
    (hp : GroundHoldsAt s h P) : h.Matches s.mem :=
  X86.GroundBridge.GroundHoldsAtRaw.matches_mem hp
theorem entails {s : X86.State} {h : AtomSep.GroundHeap} {P Q : SepProp}
    (hent : P ⊢ Q) (hp : GroundHoldsAt s h P) : GroundHoldsAt s h Q := by
  rw [Entails_unseal] at hent; exact X86.GroundBridge.GroundHoldsAtRaw.entails hent hp
theorem or_elim {s : X86.State} {h : AtomSep.GroundHeap} {P Q : SepProp}
    (hp : GroundHoldsAt s h (P ∨ₛ Q)) : GroundHoldsAt s h P ∨ GroundHoldsAt s h Q := by
  unfold GroundHoldsAt at hp ⊢; rw [sepOr_toU] at hp
  exact X86.GroundBridge.GroundHoldsAtRaw.or_elim hp
theorem exists_elim {α : Sort _} {s : X86.State} {h : AtomSep.GroundHeap} {Φ : α → SepProp}
    (hp : GroundHoldsAt s h (∃ₛ x, Φ x)) : ∃ x : α, GroundHoldsAt s h (Φ x) := by
  unfold GroundHoldsAt at hp ⊢; rw [sepExists_toU] at hp
  exact X86.GroundBridge.GroundHoldsAtRaw.exists_elim hp
theorem pure_elim {s : X86.State} {h : AtomSep.GroundHeap} {φ : Prop}
    (hp : GroundHoldsAt s h ⌜φ⌝) : φ := by
  unfold GroundHoldsAt at hp; rw [pure_toU] at hp
  exact X86.GroundBridge.GroundHoldsAtRaw.pure_elim hp
theorem pure_sep_elim {s : X86.State} {h : AtomSep.GroundHeap} {φ : Prop} {P : SepProp}
    (hp : GroundHoldsAt s h (⌜φ⌝ ∗ P)) : φ ∧ GroundHoldsAt s h P := by
  unfold GroundHoldsAt at hp ⊢; rw [sepConj_toU, pure_toU] at hp
  exact X86.GroundBridge.GroundHoldsAtRaw.pure_sep_elim hp
theorem fsBaseOwn_sound {s : X86.State} {h : AtomSep.GroundHeap} {dq : Dfrac} {v : BitVec 64}
    (hp : GroundHoldsAt s h (fsBaseOwnAt dq v)) : s.fsBase = v := by
  unfold GroundHoldsAt at hp; rw [fsBaseOwnAt_toU] at hp
  exact X86.GroundBridge.GroundHoldsAtRaw.fsBaseOwn_sound hp
theorem gsBaseOwn_sound {s : X86.State} {h : AtomSep.GroundHeap} {v : BitVec 64}
    (hp : GroundHoldsAt s h (gsBaseOwn v)) : s.gsBase = v := by
  unfold GroundHoldsAt at hp; rw [gsBaseOwn_toU] at hp
  exact X86.GroundBridge.GroundHoldsAtRaw.gsBaseOwn_sound hp
theorem fsBaseOwn_full_holdsAt {s : X86.State}
    (hva : ∀ a : BitVec 64, (s.mem.perm a).mapped = true → a.toNat < X86_USER_VA_LIMIT.toNat)
    (hsig : (s.os.sigPending &&& ~~~s.os.sigMask) = 0#64 ∧
            (s.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK) = 0#64 ∧ s.os.rlimits = {}) :
    GroundHoldsAt s AtomSep.GroundHeap.empty (fsBaseOwn s.fsBase) := by
  unfold GroundHoldsAt; rw [fsBaseOwn_toU]
  exact X86.GroundBridge.GroundHoldsAtRaw.fsBaseOwn_full_holdsAt hva hsig
theorem gsBaseOwn_full_holdsAt {s : X86.State}
    (hva : ∀ a : BitVec 64, (s.mem.perm a).mapped = true → a.toNat < X86_USER_VA_LIMIT.toNat)
    (hsig : (s.os.sigPending &&& ~~~s.os.sigMask) = 0#64 ∧
            (s.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK) = 0#64 ∧ s.os.rlimits = {}) :
    GroundHoldsAt s AtomSep.GroundHeap.empty (gsBaseOwn s.gsBase) := by
  unfold GroundHoldsAt; rw [gsBaseOwn_toU]
  exact X86.GroundBridge.GroundHoldsAtRaw.gsBaseOwn_full_holdsAt hva hsig
theorem fsBase_gsBase_full_holdsAt {s : X86.State}
    (hva : ∀ a : BitVec 64, (s.mem.perm a).mapped = true → a.toNat < X86_USER_VA_LIMIT.toNat)
    (hsig : (s.os.sigPending &&& ~~~s.os.sigMask) = 0#64 ∧
            (s.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK) = 0#64 ∧ s.os.rlimits = {}) :
    GroundHoldsAt s AtomSep.GroundHeap.empty (fsBaseOwn s.fsBase ∗ gsBaseOwn s.gsBase) := by
  unfold GroundHoldsAt; rw [sepConj_toU, fsBaseOwn_toU, gsBaseOwn_toU]
  exact X86.GroundBridge.GroundHoldsAtRaw.fsBase_gsBase_full_holdsAt hva hsig
/-- Mint full physical-memory budget and initial VA-slot credits for state `s` on `GroundHeap.empty`. -/
theorem physMem_vaSlotsAt_holdsAt (g : AtomSep.VaGranularity) {s : X86.State}
    (hva : ∀ a : BitVec 64, (s.mem.perm a).mapped = true → a.toNat < X86_USER_VA_LIMIT.toNat)
    (hsig : (s.os.sigPending &&& ~~~s.os.sigMask) = 0#64 ∧
            (s.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK) = 0#64 ∧ s.os.rlimits = {}) :
    GroundHoldsAt s AtomSep.GroundHeap.empty
      (physMemOwn s.os.physMemAvail ∗ vaSlotsAt g (countFreeVaSlotsAt g s.mem)) := by
  unfold GroundHoldsAt countFreeVaSlotsAt; rw [sepConj_toU, physMemOwn_toU, vaSlotsAt_toU]
  exact X86.GroundBridge.GroundHoldsAtRaw.physMem_vaSlotsAt_holdsAt g hva hsig
/-- Mint `fsBaseOwn`, `gsBaseOwn`, full physical-memory budget, and initial VA-slot credits for
    state `s` simultaneously on `GroundHeap.empty`. -/
theorem fsBase_gsBase_physMem_vaSlotsAt_holdsAt (g : AtomSep.VaGranularity) {s : X86.State}
    (hva : ∀ a : BitVec 64, (s.mem.perm a).mapped = true → a.toNat < X86_USER_VA_LIMIT.toNat)
    (hsig : (s.os.sigPending &&& ~~~s.os.sigMask) = 0#64 ∧
            (s.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK) = 0#64 ∧ s.os.rlimits = {}) :
    GroundHoldsAt s AtomSep.GroundHeap.empty
      (fsBaseOwn s.fsBase ∗ gsBaseOwn s.gsBase ∗
        physMemOwn s.os.physMemAvail ∗ vaSlotsAt g (countFreeVaSlotsAt g s.mem)) := by
  unfold GroundHoldsAt countFreeVaSlotsAt
  rw [sepConj_toU, sepConj_toU, sepConj_toU, fsBaseOwn_toU, gsBaseOwn_toU, physMemOwn_toU, vaSlotsAt_toU]
  exact X86.GroundBridge.GroundHoldsAtRaw.fsBase_gsBase_physMem_vaSlotsAt_holdsAt g hva hsig
theorem peel_fsBase {s : X86.State} {h : AtomSep.GroundHeap} {dq : Dfrac} {v : BitVec 64}
    {P : SepProp} (hp : GroundHoldsAt s h (fsBaseOwnAt dq v ∗ P)) :
    s.fsBase = v ∧ GroundHoldsAt s h P := by
  unfold GroundHoldsAt at hp ⊢; rw [sepConj_toU, fsBaseOwnAt_toU] at hp
  exact X86.GroundBridge.GroundHoldsAtRaw.peel_fsBase hp
theorem peel_gsBase {s : X86.State} {h : AtomSep.GroundHeap} {v : BitVec 64}
    {P : SepProp} (hp : GroundHoldsAt s h (gsBaseOwn v ∗ P)) :
    s.gsBase = v ∧ GroundHoldsAt s h P := by
  unfold GroundHoldsAt at hp ⊢; rw [sepConj_toU, gsBaseOwn_toU] at hp
  exact X86.GroundBridge.GroundHoldsAtRaw.peel_gsBase hp
theorem cpuOwn_holdsAt {s : X86.State}
    (hva : ∀ a : BitVec 64, (s.mem.perm a).mapped = true → a.toNat < X86_USER_VA_LIMIT.toNat)
    (hsig : (s.os.sigPending &&& ~~~s.os.sigMask) = 0#64 ∧
            (s.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK) = 0#64 ∧ s.os.rlimits = {}) :
    GroundHoldsAt s AtomSep.GroundHeap.empty (cpuOwn s.cpu) := by
  unfold GroundHoldsAt; rw [cpuOwn_toU]
  exact X86.GroundBridge.GroundHoldsAtRaw.cpuOwn_holdsAt hva hsig
theorem peel_cpuOwn {s : X86.State} {h : AtomSep.GroundHeap} {c : CpuProfile}
    {P : SepProp} (hp : GroundHoldsAt s h (cpuOwn c ∗ P)) :
    s.cpu = c ∧ GroundHoldsAt s h P := by
  unfold GroundHoldsAt at hp ⊢; rw [sepConj_toU, cpuOwn_toU] at hp
  exact X86.GroundBridge.GroundHoldsAtRaw.peel_cpuOwn hp
theorem mxcsrCtrlOwn_holdsAt {s : X86.State}
    (hva : ∀ a : BitVec 64, (s.mem.perm a).mapped = true → a.toNat < X86_USER_VA_LIMIT.toNat)
    (hsig : (s.os.sigPending &&& ~~~s.os.sigMask) = 0#64 ∧
            (s.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK) = 0#64 ∧ s.os.rlimits = {}) :
    GroundHoldsAt s AtomSep.GroundHeap.empty (mxcsrCtrlOwn (s.mxcsr &&& 0xFFFFFFC0#32)) := by
  unfold GroundHoldsAt; rw [mxcsrCtrlOwn_toU]
  exact X86.GroundBridge.GroundHoldsAtRaw.mxcsrCtrlOwn_holdsAt hva hsig
theorem peel_mxcsrCtrlOwn {s : X86.State} {h : AtomSep.GroundHeap} {ctrl : BitVec 32}
    {P : SepProp} (hp : GroundHoldsAt s h (mxcsrCtrlOwn ctrl ∗ P)) :
    (s.mxcsr &&& 0xFFFFFFC0#32) = ctrl ∧ GroundHoldsAt s h P := by
  unfold GroundHoldsAt at hp ⊢; rw [sepConj_toU, mxcsrCtrlOwn_toU] at hp
  exact X86.GroundBridge.GroundHoldsAtRaw.peel_mxcsrCtrlOwn hp
theorem sep_mxcsrCtrlOwn {s : X86.State} {h : AtomSep.GroundHeap} {P : SepProp}
    (hp : GroundHoldsAt s h P) :
    GroundHoldsAt s h (mxcsrCtrlOwn (s.mxcsr &&& 0xFFFFFFC0#32) ∗ P) := by
  unfold GroundHoldsAt at hp ⊢; rw [sepConj_toU, mxcsrCtrlOwn_toU]
  exact X86.GroundBridge.GroundHoldsAtRaw.sep_mxcsrCtrlOwn hp
theorem peel_ptsTo_full {s : X86.State} {h : AtomSep.GroundHeap}
    {addr : BitVec 64} {bs : List (BitVec 8)} {P2 : SepProp} (hlen : bs.length ≤ 2 ^ 64)
    (hp : GroundHoldsAt s h (ptsTo addr .full bs ∗ P2)) :
    let h1 : AtomSep.GroundHeap :=
      { phys := fun a =>
          if hlt : (a - addr).toNat < bs.length then some (.rw (bs[(a - addr).toNat]'hlt)) else none }
    ∃ h2, h1.Disjoint h2 ∧ (h1.union h2).Sub h ∧ GroundHoldsAt s h2 P2 := by
  intro h1
  unfold GroundHoldsAt at hp ⊢
  rw [sepConj_toU, ptsTo_toU, dfracToIris_full] at hp
  have heq : X86.World.ownFrag (X86.World.fragPtsTo addr (.own 1) bs) =
      UPred.ownM (X86.GroundBridge.groundWorld h1 AtomSep.GroundHeap.empty_ghostValid) := by
    unfold X86.World.ownFrag X86.World.fragWorld X86.GroundBridge.groundWorld
    congr 1
    refine Prod.ext ?_ (Prod.ext rfl AtomSep.groundGhostUR_empty.symm)
    change (◯V (X86.World.fragPtsTo addr (.own 1) bs) : X86.World.X86MachineUR) =
      ◯V (X86.GroundBridge.groundPhysFrag h1.phys)
    rw [X86.GroundBridge.groundPhysFrag_fragPtsTo_full addr bs hlen]
  rw [heq] at hp
  exact X86.GroundBridge.GroundHoldsAtRaw.peel_ownM hp
theorem peel_ptsTo_discarded {s : X86.State} {h : AtomSep.GroundHeap}
    {addr : BitVec 64} {bs : List (BitVec 8)} {P2 : SepProp} (hlen : bs.length ≤ 2 ^ 64)
    (hp : GroundHoldsAt s h (ptsTo addr .discarded bs ∗ P2)) :
    let h1 : AtomSep.GroundHeap :=
      { phys := fun a =>
          if hlt : (a - addr).toNat < bs.length then some (.ro (bs[(a - addr).toNat]'hlt)) else none }
    ∃ h2, h1.Disjoint h2 ∧ (h1.union h2).Sub h ∧ GroundHoldsAt s h2 P2 := by
  intro h1
  unfold GroundHoldsAt at hp ⊢
  rw [sepConj_toU, ptsTo_toU, dfracToIris_discarded] at hp
  have heq : X86.World.ownFrag (X86.World.fragPtsTo addr .discard bs) =
      UPred.ownM (X86.GroundBridge.groundWorld h1 AtomSep.GroundHeap.empty_ghostValid) := by
    unfold X86.World.ownFrag X86.World.fragWorld X86.GroundBridge.groundWorld
    congr 1
    refine Prod.ext ?_ (Prod.ext rfl AtomSep.groundGhostUR_empty.symm)
    change (◯V (X86.World.fragPtsTo addr .discard bs) : X86.World.X86MachineUR) =
      ◯V (X86.GroundBridge.groundPhysFrag h1.phys)
    rw [X86.GroundBridge.groundPhysFrag_fragPtsTo_discarded addr bs hlen]
  rw [heq] at hp
  exact X86.GroundBridge.GroundHoldsAtRaw.peel_ownM hp
theorem peel_ptsToUninit {s : X86.State} {h : AtomSep.GroundHeap}
    {addr : BitVec 64} {len : Nat} {P2 : SepProp} (hlen : len ≤ 2 ^ 64)
    (hp : GroundHoldsAt s h (ptsToUninit addr len ∗ P2)) :
    let h1 : AtomSep.GroundHeap :=
      { phys := fun a => if (a - addr).toNat < len then some (.rw (s.mem.read8 a)) else none }
    ∃ h2, h1.Disjoint h2 ∧ (h1.union h2).Sub h ∧ GroundHoldsAt s h2 P2 := by
  unfold GroundHoldsAt at hp ⊢
  rw [sepConj_toU, ptsToUninit_toU] at hp
  exact X86.GroundBridge.GroundHoldsAtRaw.peel_fragPtsToUninit hlen hp

end GroundHoldsAt

/-- Sealed traced ground adequacy lifting `X86.ReachesEff` (starting from `ctUnboundedCtx ∗ ctTraceOwn []`)
    directly into `X86.StepReachesTrace prog`, preserving any disjoint caller ground heap `h_frame`
    and extracting `AsmCore.ctTrace? eff = some (ctPost sf.rip (X86Regs.ofState sf))`. -/
theorem ReachesEff.ground_adequacy_stepReachesTrace {prog : X86.Program}
    {s0 : X86.State} {entryPc : BitVec 64}
    {h_pre h_frame : AtomSep.GroundHeap} {frozenDom : BitVec 64 → Bool}
    {ctx P_pre : SepProp}
    {P_reg : BitVec 64 → X86Regs → Prop}
    {R_post : BitVec 64 → X86Regs → SepProp}
    {ctPost : BitVec 64 → X86Regs → List X86.Effect}
    [hns : ∀ pc' rb', SepNoStop (R_post pc' rb')]
    (hrun : s0.status = .Running)
    (hpc : s0.rip = entryPc)
    (hva : ∀ a : BitVec 64, (s0.mem.perm a).mapped = true → a.toNat < X86_USER_VA_LIMIT.toNat)
    (hsig : (s0.os.sigPending &&& ~~~s0.os.sigMask) = 0#64 ∧
            (s0.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK) = 0#64 ∧ s0.os.rlimits = {})
    (hd : h_pre.Disjoint h_frame)
    (hm : (h_pre.union h_frame).Matches s0.mem)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some AsmCore.Perm.rx ∨ s0.mem.perm a = some AsmCore.Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hctx : memPool s0.mem frozenDom ⊢ |==> ctx)
    (hpre : GroundHoldsAt s0 h_pre P_pre)
    (hreach :
      ReachesEff prog (fun _ _ => False) entryPc
        (ctx ∗ regsOwn (X86Regs.ofState s0) ∗ P_pre ∗ ctUnboundedCtx ∗ ctTraceOwn [])
        (fun pc' => ∃ₛ rb', ⌜P_reg pc' rb'⌝ ∗ regsOwn rb' ∗ R_post pc' rb' ∗
          ctTraceOwn (ctPost pc' rb'))) :
    X86.StepReachesTrace prog
      (fun sf eff =>
        ∃ h_post : AtomSep.GroundHeap,
          sf.status = .Running ∧
          P_reg sf.rip (X86Regs.ofState sf) ∧
          h_post.Disjoint h_frame ∧
          (h_post.union h_frame).Matches sf.mem ∧
          GroundHoldsAt sf h_post (R_post sf.rip (X86Regs.ofState sf)) ∧
          AsmCore.ctTrace? eff = some (ctPost sf.rip (X86Regs.ofState sf)))
      s0 [] := by
  have hctx' : Iris.BI.BIBase.Entails
      (X86.World.ownFrag (X86.World.fragMemPool s0.mem frozenDom)) (Iris.BUpd.bupd ctx.toU) := by
    unfold memPool at hctx; unseal_eff; exact hctx
  have hinit_ent :
      Iris.BI.BIBase.Entails
        (X86.World.ownEffFrag (X86.World.initEffFrag none))
        (Iris.BUpd.bupd (ctUnboundedCtx ∗ ctTraceOwn []).toU) := by
    have hent := enter_ctUnboundedCtx
    rw [Entails_unseal, bupd_toU] at hent
    conv at hent =>
      arg 1
      simp only [sepConj_toU, effectsOwn_toU, ctTraceOwn_toU, syscallTraceOwn_toU,
        memCreditsUnbounded_toU]
    refine (X86.World.ownEffFrag_initEffFrag_split none).trans ?_
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right))).trans ?_
    exact hent
  have hreach_raw :
      X86.Model.ReachesEffRaw prog (fun _ _ => False) entryPc
        (Iris.BI.BIBase.sep ctx.toU
          (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragRegs (X86Regs.ofState s0)))
            (Iris.BI.BIBase.sep P_pre.toU (X86.World.ownEffFrag (X86.World.initEffFrag none)))))
        (fun pc' => Iris.BI.BIBase.exists fun rb' =>
          Iris.BI.BIBase.sep (Iris.BI.BIBase.pure (P_reg pc' rb'))
            (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragRegs rb'))
              (Iris.BI.BIBase.sep (R_post pc' rb').toU
                (X86.World.ownEffFrag (X86.World.fragEffCtTrace (ctPost pc' rb')))))) := by
    have hr := hreach
    rw [ReachesEff_unseal] at hr
    have hpre_u :
        Iris.BI.BIBase.Entails
          (Iris.BI.BIBase.sep ctx.toU
            (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragRegs (X86Regs.ofState s0)))
              (Iris.BI.BIBase.sep P_pre.toU (X86.World.ownEffFrag (X86.World.initEffFrag none)))))
          (Iris.BUpd.bupd (ctx ∗ regsOwn (X86Regs.ofState s0) ∗ P_pre ∗ ctUnboundedCtx ∗ ctTraceOwn []).toU) := by
      have hcomm : ∀ A B : Iris.UPred X86.World.X86WorldUR,
          Iris.BI.BIBase.Entails
            (Iris.BI.BIBase.sep A (Iris.BUpd.bupd B))
            (Iris.BUpd.bupd (Iris.BI.BIBase.sep A B)) :=
        fun _ _ => Iris.BI.sep_comm.mp.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_comm.mp))
      refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl hinit_ent))).trans ?_
      refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (hcomm _ _))).trans ?_
      refine (Iris.BI.sep_mono .rfl (hcomm _ _)).trans ?_
      refine (hcomm _ _).trans (Iris.BIUpdate.mono ?_)
      simp only [sepConj_toU, regsOwn_toU, Iris.BI.sep_assoc.to_eq]
      exact .rfl
    refine X86.Model.ReachesEffRaw.bupd_left hpre_u ?_
    simpa only [sepExists_toU, sepConj_toU, pure_toU, regsOwn_toU, ctTraceOwn_toU] using hr
  exact X86.GroundBridge.ground_reachesEff_stop_adequacy
    (fun pc' rb' => (hns pc' rb').noStop)
    hrun hpc hva hsig hd hm hfrozen hctx' hpre hreach_raw

/-- Sealed untraced ground adequacy lifting plain `X86.Reaches` directly into `X86.StepReaches prog`,
    framing any disjoint caller ground heap `h_frame` across the entire execution and providing
    persistent `cpuOwn s0.cpu` in the entry precondition. -/
theorem Reaches.ground_adequacy_stepReaches {prog : X86.Program}
    {s0 : X86.State} {entryPc : BitVec 64}
    {h_pre h_frame : AtomSep.GroundHeap} {frozenDom : BitVec 64 → Bool}
    {ctx P_pre : SepProp}
    {P_reg : BitVec 64 → X86Regs → Prop}
    {R_post : BitVec 64 → X86Regs → SepProp}
    [hns : ∀ pc' rb', SepNoStop (R_post pc' rb')]
    (hrun : s0.status = .Running)
    (hpc : s0.rip = entryPc)
    (hva : ∀ a : BitVec 64, (s0.mem.perm a).mapped = true → a.toNat < X86_USER_VA_LIMIT.toNat)
    (hsig : (s0.os.sigPending &&& ~~~s0.os.sigMask) = 0#64 ∧
            (s0.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK) = 0#64 ∧ s0.os.rlimits = {})
    (hd : h_pre.Disjoint h_frame)
    (hm : (h_pre.union h_frame).Matches s0.mem)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some AsmCore.Perm.rx ∨ s0.mem.perm a = some AsmCore.Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hctx : memPool s0.mem frozenDom ⊢ |==> ctx)
    (hpre : GroundHoldsAt s0 h_pre P_pre)
    (hreach :
      Reaches { prog := prog, onExit := fun _ => False, oom := fun _ => False } entryPc
        (ctx ∗ regsOwn (X86Regs.ofState s0) ∗ cpuOwn s0.cpu ∗ P_pre)
        (fun pc' => ∃ₛ rb', ⌜P_reg pc' rb'⌝ ∗ regsOwn rb' ∗ R_post pc' rb')) :
    X86.StepReaches prog
      (fun sf =>
        ∃ h_post : AtomSep.GroundHeap,
          sf.status = .Running ∧
          P_reg sf.rip (X86Regs.ofState sf) ∧
          h_post.Disjoint h_frame ∧
          (h_post.union h_frame).Matches sf.mem ∧
          GroundHoldsAt sf h_post (R_post sf.rip (X86Regs.ofState sf)))
      s0 := by
  have hctx' : Iris.BI.BIBase.Entails
      (X86.World.ownFrag (X86.World.fragMemPool s0.mem frozenDom)) (Iris.BUpd.bupd ctx.toU) := by
    unfold memPool at hctx; unseal_exec; exact hctx
  have hreach_raw :
      X86.Model.ReachesRaw prog (fun _ => False) (fun _ => False) (fun _ => False) entryPc
        (Iris.BI.BIBase.sep ctx.toU
          (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragRegs (X86Regs.ofState s0)))
            (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragCpu s0.cpu)) P_pre.toU)))
        (fun pc' => Iris.BI.BIBase.exists fun rb' =>
          Iris.BI.BIBase.sep (Iris.BI.BIBase.pure (P_reg pc' rb'))
            (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragRegs rb')) (R_post pc' rb').toU)) := by
    have hr := hreach
    rw [Reaches_unseal] at hr
    simpa only [sepConj_toU, sepExists_toU, pure_toU, regsOwn_toU, cpuOwn_toU] using hr
  exact X86.GroundBridge.ground_reaches_stop_adequacy
    (fun pc' rb' => (hns pc' rb').noStop)
    hrun hpc hva hsig hd hm hfrozen hctx' hpre hreach_raw

/-- Sealed untraced ground adequacy supplying both persistent `cpuOwn s0.cpu` and
    persistent `mxcsrCtrlOwn (s0.mxcsr &&& 0xFFFFFFC0#32)` in the entry precondition. -/
theorem Reaches.ground_adequacy_stepReaches_cpu_mxcsr {prog : X86.Program}
    {s0 : X86.State} {entryPc : BitVec 64}
    {h_pre h_frame : AtomSep.GroundHeap} {frozenDom : BitVec 64 → Bool}
    {ctx P_pre : SepProp}
    {P_reg : BitVec 64 → X86Regs → Prop}
    {R_post : BitVec 64 → X86Regs → SepProp}
    [hns : ∀ pc' rb', SepNoStop (R_post pc' rb')]
    (hrun : s0.status = .Running)
    (hpc : s0.rip = entryPc)
    (hva : ∀ a : BitVec 64, (s0.mem.perm a).mapped = true → a.toNat < X86_USER_VA_LIMIT.toNat)
    (hsig : (s0.os.sigPending &&& ~~~s0.os.sigMask) = 0#64 ∧
            (s0.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK) = 0#64 ∧ s0.os.rlimits = {})
    (hd : h_pre.Disjoint h_frame)
    (hm : (h_pre.union h_frame).Matches s0.mem)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some AsmCore.Perm.rx ∨ s0.mem.perm a = some AsmCore.Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hctx : memPool s0.mem frozenDom ⊢ |==> ctx)
    (hpre : GroundHoldsAt s0 h_pre P_pre)
    (hreach :
      Reaches { prog := prog, onExit := fun _ => False, oom := fun _ => False } entryPc
        (ctx ∗ regsOwn (X86Regs.ofState s0) ∗ cpuOwn s0.cpu ∗
          mxcsrCtrlOwn (s0.mxcsr &&& 0xFFFFFFC0#32) ∗ P_pre)
        (fun pc' => ∃ₛ rb', ⌜P_reg pc' rb'⌝ ∗ regsOwn rb' ∗ R_post pc' rb')) :
    X86.StepReaches prog
      (fun sf =>
        ∃ h_post : AtomSep.GroundHeap,
          sf.status = .Running ∧
          P_reg sf.rip (X86Regs.ofState sf) ∧
          h_post.Disjoint h_frame ∧
          (h_post.union h_frame).Matches sf.mem ∧
          GroundHoldsAt sf h_post (R_post sf.rip (X86Regs.ofState sf)))
      s0 :=
  Reaches.ground_adequacy_stepReaches hrun hpc hva hsig hd hm hfrozen hctx
    (GroundHoldsAt.sep_mxcsrCtrlOwn hpre) hreach

/-! ## 12. History-Indexed State-Invariant Traced Hoare Core (`ExecAtEffHistInv`, `ReachesEffHistInv`) -/

private opaque ExecAtEffHistInv_seal :
    { f : (List X86.Effect → X86.State → X86.State → Prop) →
        (X86.State → X86.State → List X86.Effect) →
        (AsmCore.Process.ProcessOutcome → List X86.Effect → Prop) →
        (X86.State → Prop) → BitVec 64 → SepProp //
      f = fun stepRel stepEffects onExit Pstate pc =>
        SepProp.ofU (X86.Model.ExecAtEffHistInvRaw stepRel stepEffects onExit Pstate pc) } :=
  ⟨fun stepRel stepEffects onExit Pstate pc =>
    SepProp.ofU (X86.Model.ExecAtEffHistInvRaw stepRel stepEffects onExit Pstate pc), rfl⟩

/-- Sealed history-indexed, state-invariant-coupled traced operational execution anchor at `pc`. -/
def ExecAtEffHistInv
    (stepRel : List X86.Effect → X86.State → X86.State → Prop)
    (stepEffects : X86.State → X86.State → List X86.Effect)
    (onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop)
    (Pstate : X86.State → Prop) (pc : BitVec 64) : SepProp :=
  ExecAtEffHistInv_seal.1 stepRel stepEffects onExit Pstate pc

private theorem ExecAtEffHistInv_unseal
    (stepRel : List X86.Effect → X86.State → X86.State → Prop)
    (stepEffects : X86.State → X86.State → List X86.Effect)
    (onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop)
    (Pstate : X86.State → Prop) (pc : BitVec 64) :
    ExecAtEffHistInv stepRel stepEffects onExit Pstate pc =
      SepProp.ofU (X86.Model.ExecAtEffHistInvRaw stepRel stepEffects onExit Pstate pc) :=
  congrFun (congrFun (congrFun (congrFun (congrFun ExecAtEffHistInv_seal.2 stepRel) stepEffects)
    onExit) Pstate) pc

@[simp] private theorem ExecAtEffHistInv_toU
    (stepRel : List X86.Effect → X86.State → X86.State → Prop)
    (stepEffects : X86.State → X86.State → List X86.Effect)
    (onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop)
    (Pstate : X86.State → Prop) (pc : BitVec 64) :
    (ExecAtEffHistInv stepRel stepEffects onExit Pstate pc).toU =
      X86.Model.ExecAtEffHistInvRaw stepRel stepEffects onExit Pstate pc := by
  rw [ExecAtEffHistInv_unseal, SepProp.toU_ofU]

private opaque ReachesEffHistInv_seal :
    { f : (List X86.Effect → X86.State → X86.State → Prop) →
        (X86.State → X86.State → List X86.Effect) →
        (AsmCore.Process.ProcessOutcome → List X86.Effect → Prop) →
        (X86.State → Prop) → (BitVec 64 → X86.State → Prop) →
        BitVec 64 → SepProp → (BitVec 64 → SepProp) → Prop //
      f = fun stepRel stepEffects onExit Pstate Pstate' pc P post =>
        X86.Model.ReachesEffHistInvRaw stepRel stepEffects onExit Pstate Pstate' pc
          P.toU (fun pc' => (post pc').toU) } :=
  ⟨fun stepRel stepEffects onExit Pstate Pstate' pc P post =>
    X86.Model.ReachesEffHistInvRaw stepRel stepEffects onExit Pstate Pstate' pc
      P.toU (fun pc' => (post pc').toU), rfl⟩

/-- Sealed history-indexed, state-invariant-coupled CPS Hoare judgment over `X86.SepProp` and
    orthogonal effect channels. -/
def ReachesEffHistInv
    (stepRel : List X86.Effect → X86.State → X86.State → Prop)
    (stepEffects : X86.State → X86.State → List X86.Effect)
    (onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop)
    (Pstate : X86.State → Prop) (Pstate' : BitVec 64 → X86.State → Prop)
    (pc : BitVec 64) (P : SepProp) (post : BitVec 64 → SepProp) : Prop :=
  ReachesEffHistInv_seal.1 stepRel stepEffects onExit Pstate Pstate' pc P post

private theorem ReachesEffHistInv_unseal
    (stepRel : List X86.Effect → X86.State → X86.State → Prop)
    (stepEffects : X86.State → X86.State → List X86.Effect)
    (onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop)
    (Pstate : X86.State → Prop) (Pstate' : BitVec 64 → X86.State → Prop)
    (pc : BitVec 64) (P : SepProp) (post : BitVec 64 → SepProp) :
    ReachesEffHistInv stepRel stepEffects onExit Pstate Pstate' pc P post =
      X86.Model.ReachesEffHistInvRaw stepRel stepEffects onExit Pstate Pstate' pc
        P.toU (fun pc' => (post pc').toU) :=
  congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun
    (congrFun ReachesEffHistInv_seal.2 stepRel) stepEffects) onExit) Pstate) Pstate') pc) P) post

local macro "unseal_hist" : tactic =>
  `(tactic| simp +zetaDelta only [Entails_unseal, emp_toU, pure_toU, sepConj_toU, sepImp_toU,
    sepAnd_toU, sepOr_toU, sepExists_toU, sepForall_toU, pers_toU, bupd_toU, SepProp.toU_ofU,
    dfracToIris_full, dfracToIris_discarded, ownFragSep_toU, ownEffSep_toU,
    regsOwn_toU, fsBaseOwnAt_toU, fsBaseOwn_toU, gsBaseOwn_toU, ptsTo_toU, ptsToUninit_toU,
    codeAt_toU, protNoneRange_toU, ptsToLazyFree_toU, anonRange_toU, mappedPageTok_toU, mappedPageRange_toU, physMemOwn_toU,
    vaSlotsAt_toU, vmaTokenAt_toU, effectsOwn_toU, effectsIgnored_toU, ctTraceOwn_toU,
    ctTraceIgnored_toU, syscallTraceOwn_toU, syscallTraceIgnored_toU, memCapOwn_toU,
    memCredits_toU, memCreditsUnbounded_toU, memSpent_toU, ExecAtEff_toU, ReachesEff_unseal,
    ExecAtEffHistInv_toU, ReachesEffHistInv_unseal] at *)

namespace ExecAtEffHistInv

theorem bupd
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {pc : BitVec 64} :
    (|==> ExecAtEffHistInv stepRel stepEffects onExit Pstate pc) ⊢
      ExecAtEffHistInv stepRel stepEffects onExit Pstate pc := by
  unseal_hist; exact X86.Model.bupd_execAtEffHistInvRaw

theorem bupd_left
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {pc : BitVec 64} {P Q : SepProp}
    (hupd : P ⊢ |==> Q) (hexec : Q ⊢ ExecAtEffHistInv stepRel stepEffects onExit Pstate pc) :
    P ⊢ ExecAtEffHistInv stepRel stepEffects onExit Pstate pc :=
  Entails.trans hupd (Entails.trans (bupd_mono hexec) bupd)

theorem mono
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {pc : BitVec 64}
    (hmono : ∀ out tr, onExit1 out tr → onExit2 out tr) :
    ExecAtEffHistInv stepRel stepEffects onExit1 Pstate pc ⊢
      ExecAtEffHistInv stepRel stepEffects onExit2 Pstate pc := by
  unseal_hist; exact X86.Model.execAtEffHistInvRaw_mono hmono

theorem mono_state
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate1 Pstate2 : X86.State → Prop} {pc : BitVec 64}
    (himp : ∀ s, Pstate2 s → Pstate1 s) :
    ExecAtEffHistInv stepRel stepEffects onExit Pstate1 pc ⊢
      ExecAtEffHistInv stepRel stepEffects onExit Pstate2 pc := by
  unseal_hist; exact X86.Model.execAtEffHistInvRaw_mono_state himp

theorem materialize_uninit
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {pc : BitVec 64}
    {P : SepProp} {addr : BitVec 64} {len : Nat}
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      (ptsTo addr .full bs ∗ P) ⊢ ExecAtEffHistInv stepRel stepEffects onExit Pstate pc) :
    (ptsToUninit addr len ∗ P) ⊢ ExecAtEffHistInv stepRel stepEffects onExit Pstate pc := by
  have hraw : ∀ bs : List (BitVec 8), bs.length = len →
      Iris.BI.BIBase.Entails
        (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragPtsTo addr (.own 1) bs)) P.toU)
        (X86.Model.ExecAtEffHistInvRaw stepRel stepEffects onExit Pstate pc) := fun bs hlen => by
    have hb := h bs hlen; unseal_hist; exact hb
  unseal_hist
  unfold X86.Model.ExecAtEffHistInvRaw
  refine Iris.BI.forall_intro fun box => Iris.BI.forall_intro fun horizon =>
    Iris.BI.forall_intro fun tr => Iris.BI.forall_intro fun eff =>
    Iris.BI.forall_intro fun memCap => Iris.BI.forall_intro fun synced =>
    Iris.BI.forall_intro fun s => Iris.BI.wand_intro (Iris.BI.wand_intro ?_)
  let bs : List (BitVec 8) :=
    List.ofFn fun i : Fin len => s.mem.read8 (addr + BitVec.ofNat 64 i.val)
  have hbs_len : bs.length = len := List.length_ofFn
  let U : Iris.UPred X86.World.X86WorldUR := X86.World.ownFrag (X86.World.fragPtsToUninit addr len)
  let B : Iris.UPred X86.World.X86WorldUR := X86.World.ownFrag (X86.World.fragPtsTo addr (.own 1) bs)
  let SI : Iris.UPred X86.World.X86WorldUR := X86.World.StateInterp s
  let TI : Iris.UPred X86.World.X86WorldUR := X86.World.StopTraceEffInterp box.val tr true eff memCap horizon synced
  let Phi : Iris.UPred X86.World.X86WorldUR := Iris.BI.BIBase.pure (s.status = .Running ∧ s.rip = pc ∧
    Pstate s ∧ tr.getLast? = some s ∧
    (synced = true → eff = AtomSep.traceEffectsCore stepEffects tr))
  have hre1 : Iris.BI.BIBase.Entails
      (Iris.BI.BIBase.sep (Iris.BI.BIBase.sep (Iris.BI.BIBase.sep U P.toU) Phi) (Iris.BI.BIBase.sep SI TI))
      (Iris.BI.BIBase.sep (Iris.BI.BIBase.sep SI U) (Iris.BI.BIBase.sep (Iris.BI.BIBase.sep P.toU Phi) TI)) := by
    have h1 : Iris.BI.BIBase.Entails (Iris.BI.BIBase.sep (Iris.BI.BIBase.sep U P.toU) Phi)
        (Iris.BI.BIBase.sep U (Iris.BI.BIBase.sep P.toU Phi)) := Iris.BI.sep_assoc.mp
    refine (Iris.BI.sep_mono_left h1).trans ?_
    refine Iris.BI.sep_assoc.mp.trans ?_
    refine (Iris.BI.sep_mono_right (Iris.BI.sep_assoc.mpr.trans
      (Iris.BI.sep_mono_left Iris.BI.sep_comm.mp))).trans ?_
    refine (Iris.BI.sep_mono_right Iris.BI.sep_assoc.mp).trans ?_
    refine Iris.BI.sep_assoc.mpr.trans ?_
    exact Iris.BI.sep_mono_left Iris.BI.sep_comm.mp
  have hre2 : Iris.BI.BIBase.Entails
      (Iris.BI.BIBase.sep (Iris.BI.BIBase.sep SI B) (Iris.BI.BIBase.sep (Iris.BI.BIBase.sep P.toU Phi) TI))
      (Iris.BI.BIBase.sep (Iris.BI.BIBase.sep (Iris.BI.BIBase.sep B P.toU) Phi) (Iris.BI.BIBase.sep SI TI)) := by
    refine (Iris.BI.sep_mono_left Iris.BI.sep_comm.mp).trans ?_
    refine Iris.BI.sep_assoc.mp.trans ?_
    refine (Iris.BI.sep_mono_right (Iris.BI.sep_assoc.mpr.trans
      (Iris.BI.sep_mono_left Iris.BI.sep_comm.mp))).trans ?_
    refine (Iris.BI.sep_mono_right Iris.BI.sep_assoc.mp).trans ?_
    refine Iris.BI.sep_assoc.mpr.trans ?_
    exact Iris.BI.sep_mono_left Iris.BI.sep_assoc.mpr
  refine hre1.trans ((Iris.BI.sep_mono_left (ExecAt.state_uninit_to_ptsTo_upd s addr len)).trans ?_)
  refine Iris.BIUpdate.frame_right.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)
  refine hre2.trans ?_
  have hcont := hraw bs hbs_len
  unfold X86.Model.ExecAtEffHistInvRaw at hcont
  have hs1 := ((((((hcont.trans (Iris.BI.forall_elim box)).trans
    (Iris.BI.forall_elim horizon)).trans (Iris.BI.forall_elim tr)).trans
    (Iris.BI.forall_elim eff)).trans (Iris.BI.forall_elim memCap)).trans
    (Iris.BI.forall_elim synced)).trans (Iris.BI.forall_elim s)
  exact (Iris.BI.sep_mono_left (Iris.BI.wand_elim hs1)).trans (Iris.BI.wand_elim .rfl)

end ExecAtEffHistInv

namespace ReachesEffHistInv

theorem iff_execAtEffHistInv
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {Pstate' : BitVec 64 → X86.State → Prop}
    {pc : BitVec 64} {P : SepProp} {post : BitVec 64 → SepProp} :
    ReachesEffHistInv stepRel stepEffects onExit Pstate Pstate' pc P post ↔
      (P ∗ (∀ₛ pc', post pc' -∗ ExecAtEffHistInv stepRel stepEffects onExit (Pstate' pc') pc')) ⊢
        ExecAtEffHistInv stepRel stepEffects onExit Pstate pc := by
  unseal_hist
  exact ⟨fun h => Iris.BI.wand_elim h, fun h => Iris.BI.wand_intro h⟩

theorem refl (stepRel : List X86.Effect → X86.State → X86.State → Prop)
    (stepEffects : X86.State → X86.State → List X86.Effect)
    (onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop)
    (Pstate : X86.State → Prop) (pc : BitVec 64) (P : SepProp) :
    ReachesEffHistInv stepRel stepEffects onExit Pstate (fun _ => Pstate) pc P
      (fun pc' => ⌜pc' = pc⌝ ∗ P) := by
  unseal_hist; exact X86.Model.ReachesEffHistInvRaw.refl stepRel stepEffects onExit Pstate pc P.toU

theorem conseq
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate1 Pstate2 : X86.State → Prop} {Pstate1' Pstate2' : BitVec 64 → X86.State → Prop}
    {pc : BitVec 64} {P P' : SepProp} {post post' : BitVec 64 → SepProp}
    (hpre : P' ⊢ P) (hstate : ∀ s, Pstate2 s → Pstate1 s)
    (hreach : ReachesEffHistInv stepRel stepEffects onExit Pstate1 Pstate1' pc P post)
    (hpost : ∀ pc', post pc' ⊢ post' pc') (hstate' : ∀ pc' s, Pstate1' pc' s → Pstate2' pc' s) :
    ReachesEffHistInv stepRel stepEffects onExit Pstate2 Pstate2' pc P' post' := by
  unseal_hist; exact X86.Model.ReachesEffHistInvRaw.conseq hpre hstate hpost hstate' hreach

theorem mono_pre
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {Pstate' : BitVec 64 → X86.State → Prop}
    {pc : BitVec 64} {P P' : SepProp} {post : BitVec 64 → SepProp}
    (hpre : P' ⊢ P)
    (hreach : ReachesEffHistInv stepRel stepEffects onExit Pstate Pstate' pc P post) :
    ReachesEffHistInv stepRel stepEffects onExit Pstate Pstate' pc P' post :=
  conseq hpre (fun _ h => h) hreach (fun _ => Entails.rfl) (fun _ _ h => h)

theorem mono_post
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {Pstate' : BitVec 64 → X86.State → Prop}
    {pc : BitVec 64} {P : SepProp} {post post' : BitVec 64 → SepProp}
    (hreach : ReachesEffHistInv stepRel stepEffects onExit Pstate Pstate' pc P post)
    (hpost : ∀ pc', post pc' ⊢ post' pc') :
    ReachesEffHistInv stepRel stepEffects onExit Pstate Pstate' pc P post' :=
  conseq Entails.rfl (fun _ h => h) hreach hpost (fun _ _ h => h)

theorem mono_state
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate1 Pstate2 : X86.State → Prop} {Pstate1' Pstate2' : BitVec 64 → X86.State → Prop}
    {pc : BitVec 64} {P : SepProp} {post : BitVec 64 → SepProp}
    (hstate : ∀ s, Pstate2 s → Pstate1 s)
    (hreach : ReachesEffHistInv stepRel stepEffects onExit Pstate1 Pstate1' pc P post)
    (hstate' : ∀ pc' s, Pstate1' pc' s → Pstate2' pc' s) :
    ReachesEffHistInv stepRel stepEffects onExit Pstate2 Pstate2' pc P post :=
  conseq Entails.rfl hstate hreach (fun _ => Entails.rfl) hstate'

theorem frame
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {Pstate' : BitVec 64 → X86.State → Prop}
    {pc : BitVec 64} {P : SepProp} {post : BitVec 64 → SepProp} (F : SepProp)
    (hreach : ReachesEffHistInv stepRel stepEffects onExit Pstate Pstate' pc P post) :
    ReachesEffHistInv stepRel stepEffects onExit Pstate Pstate' pc
      (P ∗ F) (fun pc' => post pc' ∗ F) := by
  unseal_hist; exact X86.Model.ReachesEffHistInvRaw.frame F.toU hreach

theorem frame_l
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {Pstate' : BitVec 64 → X86.State → Prop}
    {pc : BitVec 64} {P : SepProp} {post : BitVec 64 → SepProp} (F : SepProp)
    (hreach : ReachesEffHistInv stepRel stepEffects onExit Pstate Pstate' pc P post) :
    ReachesEffHistInv stepRel stepEffects onExit Pstate Pstate' pc
      (F ∗ P) (fun pc' => F ∗ post pc') :=
  conseq (Entails.of_eq (sepConj_comm F P)) (fun _ h => h) (frame F hreach)
    (fun pc' => Entails.of_eq (sepConj_comm (post pc') F)) (fun _ _ h => h)

theorem trans
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {Pmid Pstate' : BitVec 64 → X86.State → Prop}
    {pc : BitVec 64} {P : SepProp} {mid post : BitVec 64 → SepProp}
    (h1 : ReachesEffHistInv stepRel stepEffects onExit Pstate Pmid pc P mid)
    (h2 : ∀ pc', ReachesEffHistInv stepRel stepEffects onExit (Pmid pc') Pstate' pc' (mid pc') post) :
    ReachesEffHistInv stepRel stepEffects onExit Pstate Pstate' pc P post := by
  unseal_hist; exact X86.Model.ReachesEffHistInvRaw.trans h1 h2

theorem pure_left
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {Pstate' : BitVec 64 → X86.State → Prop}
    {pc : BitVec 64} {φ : Prop} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : φ → ReachesEffHistInv stepRel stepEffects onExit Pstate Pstate' pc P post) :
    ReachesEffHistInv stepRel stepEffects onExit Pstate Pstate' pc (⌜φ⌝ ∗ P) post := by
  unseal_hist; exact X86.Model.ReachesEffHistInvRaw.pure_left h

theorem bind_at
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {Pmid Pstate' : BitVec 64 → X86.State → Prop}
    {pc pcMid : BitVec 64} {P M : SepProp} {post : BitVec 64 → SepProp}
    (h1 : ReachesEffHistInv stepRel stepEffects onExit Pstate Pmid pc P
      (fun pc' => ⌜pc' = pcMid⌝ ∗ M))
    (h2 : ReachesEffHistInv stepRel stepEffects onExit (Pmid pcMid) Pstate' pcMid M post) :
    ReachesEffHistInv stepRel stepEffects onExit Pstate Pstate' pc P post :=
  trans h1 fun _ => pure_left fun heq => heq ▸ h2

theorem exists_left {α : Sort _}
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {Pstate' : BitVec 64 → X86.State → Prop}
    {pc : BitVec 64} {Φ : α → SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ x, ReachesEffHistInv stepRel stepEffects onExit Pstate Pstate' pc (Φ x) post) :
    ReachesEffHistInv stepRel stepEffects onExit Pstate Pstate' pc (∃ₛ x, Φ x) post := by
  unseal_hist; exact X86.Model.ReachesEffHistInvRaw.exists_left h

theorem bupd_left
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {Pstate' : BitVec 64 → X86.State → Prop}
    {pc : BitVec 64} {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hupd : P ⊢ |==> Q)
    (hreach : ReachesEffHistInv stepRel stepEffects onExit Pstate Pstate' pc Q post) :
    ReachesEffHistInv stepRel stepEffects onExit Pstate Pstate' pc P post := by
  unseal_hist; exact X86.Model.ReachesEffHistInvRaw.bupd_left hupd hreach

theorem materialize_uninit
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {Pstate' : BitVec 64 → X86.State → Prop}
    {pc : BitVec 64} {P : SepProp} {addr : BitVec 64} {len : Nat} {post : BitVec 64 → SepProp}
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      ReachesEffHistInv stepRel stepEffects onExit Pstate Pstate' pc (ptsTo addr .full bs ∗ P) post) :
    ReachesEffHistInv stepRel stepEffects onExit Pstate Pstate' pc (ptsToUninit addr len ∗ P) post := by
  refine iff_execAtEffHistInv.mpr ?_
  rw [sepConj_assoc]
  refine ExecAtEffHistInv.materialize_uninit fun bs hlen => ?_
  rw [← sepConj_assoc]
  exact iff_execAtEffHistInv.mp (h bs hlen)

/-- Sealed history-indexed ground adequacy lifting `X86.ReachesEffHistInv` directly into any
    history-indexed reachability predicate `SRT` (such as `SpecsX86.ModelStepReaches`). -/
theorem ground_adequacy_reaches
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {SRT : (X86.State → List X86.Effect → Prop) → X86.State → List X86.Effect → Prop}
    (hHere : ∀ {done sf eff}, done sf eff → SRT done sf eff)
    (hStep : ∀ {done s eff}, s.status = .Running →
      (∃ s', stepRel eff s s') →
      (∀ s', stepRel eff s s' → SRT done s' (eff ++ stepEffects s s')) →
      SRT done s eff)
    {Pstate : X86.State → Prop} {Pstate' : BitVec 64 → X86.State → Prop}
    {s0 : X86.State} {entryPc : BitVec 64}
    {h_pre h_frame : AtomSep.GroundHeap} {frozenDom : BitVec 64 → Bool}
    {ctx P_pre : SepProp}
    {P_reg : BitVec 64 → X86Regs → Prop}
    {R_post : BitVec 64 → X86Regs → SepProp}
    {ctPost : BitVec 64 → X86Regs → List X86.Effect}
    [hns : ∀ pc' rb', SepNoStop (R_post pc' rb')]
    (hrun : s0.status = .Running)
    (hpc : s0.rip = entryPc)
    (hpst0 : Pstate s0)
    (hva : ∀ a : BitVec 64, (s0.mem.perm a).mapped = true → a.toNat < X86_USER_VA_LIMIT.toNat)
    (hsig : (s0.os.sigPending &&& ~~~s0.os.sigMask) = 0#64 ∧
            (s0.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK) = 0#64 ∧ s0.os.rlimits = {})
    (hd : h_pre.Disjoint h_frame)
    (hm : (h_pre.union h_frame).Matches s0.mem)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some AsmCore.Perm.rx ∨ s0.mem.perm a = some AsmCore.Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hctx : memPool s0.mem frozenDom ⊢ |==> ctx)
    (hpre : GroundHoldsAt s0 h_pre P_pre)
    (hreach :
      ReachesEffHistInv stepRel stepEffects (fun _ _ => False) Pstate Pstate' entryPc
        (ctx ∗ regsOwn (X86Regs.ofState s0) ∗ P_pre ∗ ctUnboundedCtx ∗ ctTraceOwn [])
        (fun pc' => ∃ₛ rb', ⌜P_reg pc' rb'⌝ ∗ regsOwn rb' ∗ R_post pc' rb' ∗
          ctTraceOwn (ctPost pc' rb'))) :
    SRT
      (fun sf eff =>
        ∃ h_post : AtomSep.GroundHeap,
          sf.status = .Running ∧
          Pstate' sf.rip sf ∧
          P_reg sf.rip (X86Regs.ofState sf) ∧
          h_post.Disjoint h_frame ∧
          (h_post.union h_frame).Matches sf.mem ∧
          GroundHoldsAt sf h_post (R_post sf.rip (X86Regs.ofState sf)) ∧
          AsmCore.ctTrace? eff = some (ctPost sf.rip (X86Regs.ofState sf)))
      s0 [] := by
  have hctx' : Iris.BI.BIBase.Entails
      (X86.World.ownFrag (X86.World.fragMemPool s0.mem frozenDom)) (Iris.BUpd.bupd ctx.toU) := by
    unfold memPool at hctx; unseal_hist; exact hctx
  have hinit_ent :
      Iris.BI.BIBase.Entails
        (X86.World.ownEffFrag (X86.World.initEffFrag none))
        (Iris.BUpd.bupd (ctUnboundedCtx ∗ ctTraceOwn []).toU) := by
    have hent := enter_ctUnboundedCtx
    rw [Entails_unseal, bupd_toU] at hent
    conv at hent =>
      arg 1
      simp only [sepConj_toU, effectsOwn_toU, ctTraceOwn_toU, syscallTraceOwn_toU,
        memCreditsUnbounded_toU]
    refine (X86.World.ownEffFrag_initEffFrag_split none).trans ?_
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right))).trans ?_
    exact hent
  have hreach_raw :
      X86.Model.ReachesEffHistInvRaw stepRel stepEffects (fun _ _ => False) Pstate Pstate' entryPc
        (Iris.BI.BIBase.sep ctx.toU
          (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragRegs (X86Regs.ofState s0)))
            (Iris.BI.BIBase.sep P_pre.toU (X86.World.ownEffFrag (X86.World.initEffFrag none)))))
        (fun pc' => Iris.BI.BIBase.exists fun rb' =>
          Iris.BI.BIBase.sep (Iris.BI.BIBase.pure (P_reg pc' rb'))
            (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragRegs rb'))
              (Iris.BI.BIBase.sep (R_post pc' rb').toU
                (X86.World.ownEffFrag (X86.World.fragEffCtTrace (ctPost pc' rb')))))) := by
    have hr := hreach
    rw [ReachesEffHistInv_unseal] at hr
    have hpre_u :
        Iris.BI.BIBase.Entails
          (Iris.BI.BIBase.sep ctx.toU
            (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragRegs (X86Regs.ofState s0)))
              (Iris.BI.BIBase.sep P_pre.toU (X86.World.ownEffFrag (X86.World.initEffFrag none)))))
          (Iris.BUpd.bupd (ctx ∗ regsOwn (X86Regs.ofState s0) ∗ P_pre ∗ ctUnboundedCtx ∗ ctTraceOwn []).toU) := by
      have hcomm : ∀ A B : Iris.UPred X86.World.X86WorldUR,
          Iris.BI.BIBase.Entails
            (Iris.BI.BIBase.sep A (Iris.BUpd.bupd B))
            (Iris.BUpd.bupd (Iris.BI.BIBase.sep A B)) :=
        fun _ _ => Iris.BI.sep_comm.mp.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_comm.mp))
      refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl hinit_ent))).trans ?_
      refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (hcomm _ _))).trans ?_
      refine (Iris.BI.sep_mono .rfl (hcomm _ _)).trans ?_
      refine (hcomm _ _).trans (Iris.BIUpdate.mono ?_)
      simp only [sepConj_toU, regsOwn_toU, Iris.BI.sep_assoc.to_eq]
      exact .rfl
    refine X86.Model.ReachesEffHistInvRaw.bupd_left hpre_u ?_
    simpa only [sepExists_toU, sepConj_toU, pure_toU, regsOwn_toU, ctTraceOwn_toU] using hr
  exact X86.GroundBridge.ground_reachesEffHistInv_stop_adequacy hHere hStep
    (fun pc' rb' => (hns pc' rb').noStop)
    hrun hpc hpst0 hva hsig hd hm hfrozen hctx' hpre hreach_raw

private theorem ctUnbounded_toU (ct : List X86.Effect) :
    (ctUnboundedCtx ∗ ctTraceOwn ct).toU =
      X86.World.ownEffFrag
        (Iris.ORA.op X86.World.fragEffEffectsIgnored
          (Iris.ORA.op X86.World.fragEffSyscallTraceIgnored
            (Iris.ORA.op X86.World.fragEffMemCreditsUnbounded (X86.World.fragEffCtTrace ct)))) := by
  unfold ctUnboundedCtx
  simp only [sepConj_toU, effectsIgnored_toU, syscallTraceIgnored_toU, memCreditsUnbounded_toU,
    ctTraceOwn_toU, X86.World.ownEffFrag_op, Iris.BI.sep_assoc.to_eq]

private theorem effFragRel_ctUnbounded_ct {eff0 ct0 : List X86.Effect}
    {memCap : Option Nat} {synced : Bool}
    (hrel : AtomSep.EffFragRelCore ⟨eff0, false, memCap, synced⟩
      (Iris.ORA.op X86.World.fragEffEffectsIgnored
        (Iris.ORA.op X86.World.fragEffSyscallTraceIgnored
          (Iris.ORA.op X86.World.fragEffMemCreditsUnbounded (X86.World.fragEffCtTrace ct0))))) :
    AsmCore.ctTrace? eff0 = some ct0 :=
  hrel.2.1

/-- History-indexed traced single-step rule for pure (non-memory) x86-64 instructions over
    `ctUnboundedCtx ∗ ctTraceOwn ct0`. -/
theorem step_pure_ct
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {Pstate' : BitVec 64 → X86.State → Prop}
    {pc nextPc : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {rb rb' : X86Regs} {ug : BitVec 16} {uf : RFlagsMask}
    {ct0 ctDelta : List X86.Effect}
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hprog : ∀ (eff : List X86.Effect) (s : X86.State),
      s.status = .Running → Pstate s → ∃ s', stepRel eff s s')
    (href : ∀ (eff0 : List X86.Effect) (s s' : X86.State),
      s.status = .Running → s.rip = pc → Pstate s →
      AsmCore.ctTrace? eff0 = some ct0 →
      stepRel eff0 s s' →
      X86.Step X86.Program.pureMem s s' ∧
      (s'.status = .Running → s'.rip = nextPc →
        Pstate' nextPc s' ∧ AsmCore.ctTrace? (stepEffects s s') = some ctDelta))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧ X86Regs.ofState res.state = rb' ∧
      res.state.mem = s.mem ∧ res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    ReachesEffHistInv stepRel stepEffects onExit Pstate Pstate' pc
      (codeAt pc bs ∗ regsOwn rb ∗ ctUnboundedCtx ∗ ctTraceOwn ct0)
      (fun pc' => ⌜pc' = nextPc⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ regsOwn rbFinal) ∗
        ctUnboundedCtx ∗ ctTraceOwn (ct0 ++ ctDelta)) := by
  have h1 := X86.Model.step_pure_eff_hist_inv_raw
    (stepRel := stepRel) (stepEffects := stepEffects) (onExit := onExit)
    (Pstate := Pstate) (Pstate' := Pstate')
    (Pdelta := fun d => AsmCore.ctTrace? d = some ctDelta)
    hpos hle15 hdec hprog (ReachesEff.effFragStep_ctUnbounded ct0 ctDelta fun _ h => h)
    (fun eff0 _ _ s s' hrun hrip hpst hrel hs' =>
      href eff0 s s' hrun hrip hpst (effFragRel_ctUnbounded_ct hrel) hs')
    heval hdet hnoHi32
  rw [ReachesEffHistInv_unseal]
  have hpreEq :
      (codeAt pc bs ∗ regsOwn rb ∗ ctUnboundedCtx ∗ ctTraceOwn ct0).toU =
      Iris.BI.BIBase.sep
        (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragCodeAt pc bs))
          (X86.World.ownFrag (X86.World.fragRegs rb)))
        (ctUnboundedCtx ∗ ctTraceOwn ct0).toU := by
    simp only [sepConj_toU, codeAt_toU, regsOwn_toU, Iris.BI.sep_assoc.to_eq]
  rw [hpreEq, ctUnbounded_toU ct0]
  refine X86.Model.ReachesEffHistInvRaw.mono_post (fun pc' => ?_) h1
  simp only [sepConj_toU, pure_toU, sepExists_toU, regsOwn_toU, ctUnbounded_toU (ct0 ++ ctDelta)]
  exact .rfl

/-- Deterministic history-indexed traced single-step rule (`undefGpr = 0`, `undefFlags = {}`). -/
theorem step_pure_det_ct
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {Pstate' : BitVec 64 → X86.State → Prop}
    {pc nextPc : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {rb rb' : X86Regs} {ct0 ctDelta : List X86.Effect}
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hprog : ∀ (eff : List X86.Effect) (s : X86.State),
      s.status = .Running → Pstate s → ∃ s', stepRel eff s s')
    (href : ∀ (eff0 : List X86.Effect) (s s' : X86.State),
      s.status = .Running → s.rip = pc → Pstate s →
      AsmCore.ctTrace? eff0 = some ct0 →
      stepRel eff0 s s' →
      X86.Step X86.Program.pureMem s s' ∧
      (s'.status = .Running → s'.rip = nextPc →
        Pstate' nextPc s' ∧ AsmCore.ctTrace? (stepEffects s s') = some ctDelta))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧ X86Regs.ofState res.state = rb' ∧
      res.state.mem = s.mem ∧ res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = 0#16 ∧ res.undefFlags = {})
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    ReachesEffHistInv stepRel stepEffects onExit Pstate Pstate' pc
      (codeAt pc bs ∗ regsOwn rb ∗ ctUnboundedCtx ∗ ctTraceOwn ct0)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ regsOwn rb' ∗ ctUnboundedCtx ∗ ctTraceOwn (ct0 ++ ctDelta)) := by
  have h1 := X86.Model.step_pure_det_eff_hist_inv_raw
    (stepRel := stepRel) (stepEffects := stepEffects) (onExit := onExit)
    (Pstate := Pstate) (Pstate' := Pstate')
    (Pdelta := fun d => AsmCore.ctTrace? d = some ctDelta)
    hpos hle15 hdec hprog (ReachesEff.effFragStep_ctUnbounded ct0 ctDelta fun _ h => h)
    (fun eff0 _ _ s s' hrun hrip hpst hrel hs' =>
      href eff0 s s' hrun hrip hpst (effFragRel_ctUnbounded_ct hrel) hs')
    heval hdet hnoHi32
  rw [ReachesEffHistInv_unseal]
  have hpreEq :
      (codeAt pc bs ∗ regsOwn rb ∗ ctUnboundedCtx ∗ ctTraceOwn ct0).toU =
      Iris.BI.BIBase.sep
        (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragCodeAt pc bs))
          (X86.World.ownFrag (X86.World.fragRegs rb)))
        (ctUnboundedCtx ∗ ctTraceOwn ct0).toU := by
    simp only [sepConj_toU, codeAt_toU, regsOwn_toU, Iris.BI.sep_assoc.to_eq]
  rw [hpreEq, ctUnbounded_toU ct0]
  refine X86.Model.ReachesEffHistInvRaw.mono_post (fun pc' => ?_) h1
  simp only [sepConj_toU, pure_toU, regsOwn_toU, ctUnbounded_toU (ct0 ++ ctDelta)]
  exact .rfl

/-- History-indexed traced single-step rule for memory-reading x86-64 instructions (including
    `mov` loads and `ret`) over `ctUnboundedCtx ∗ ctTraceOwn ct0`. -/
theorem step_mem_read_ct
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {Pstate' : BitVec 64 → X86.State → Prop}
    {pc nextPc addr : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {rb rb' : X86Regs} {q : Dfrac} {memBs : List (BitVec 8)}
    {ug : BitVec 16} {uf : RFlagsMask} {ct0 ctDelta : List X86.Effect}
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hprog : ∀ (eff : List X86.Effect) (s : X86.State),
      s.status = .Running → Pstate s → ∃ s', stepRel eff s s')
    (href : ∀ (eff0 : List X86.Effect) (s s' : X86.State),
      s.status = .Running → s.rip = pc → Pstate s →
      AsmCore.ctTrace? eff0 = some ct0 →
      stepRel eff0 s s' →
      X86.Step X86.Program.pureMem s s' ∧
      (s'.status = .Running → s'.rip = nextPc →
        Pstate' nextPc s' ∧ AsmCore.ctTrace? (stepEffects s s') = some ctDelta))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.mem.canRead addr memBs.length = true →
      (∀ (i : Nat) (hi : i < memBs.length), s.mem.read8 (addr + BitVec.ofNat 64 i) = memBs[i]'hi) →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧ X86Regs.ofState res.state = rb' ∧
      res.state.mem = s.mem ∧ res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : isLdmxcsr inst = false := by rfl) :
    ReachesEffHistInv stepRel stepEffects onExit Pstate Pstate' pc
      (codeAt pc bs ∗ regsOwn rb ∗ ptsTo addr q memBs ∗ ctUnboundedCtx ∗ ctTraceOwn ct0)
      (fun pc' => ⌜pc' = nextPc⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ regsOwn rbFinal) ∗
        ptsTo addr q memBs ∗ ctUnboundedCtx ∗ ctTraceOwn (ct0 ++ ctDelta)) := by
  have h1 := X86.Model.step_mem_read_eff_hist_inv_raw
    (stepRel := stepRel) (stepEffects := stepEffects) (onExit := onExit)
    (Pstate := Pstate) (Pstate' := Pstate') (dq := dfracToIris q)
    (Pdelta := fun d => AsmCore.ctTrace? d = some ctDelta)
    hpos hle15 hdec hprog (ReachesEff.effFragStep_ctUnbounded ct0 ctDelta fun _ h => h)
    (fun eff0 _ _ s s' hrun hrip hpst hrel hs' =>
      href eff0 s s' hrun hrip hpst (effFragRel_ctUnbounded_ct hrel) hs')
    heval hdet hnoHi32 ((isLdmxcsr_eq_model inst).symm.trans hnoLdmxcsr)
  rw [ReachesEffHistInv_unseal]
  have hpreEq :
      (codeAt pc bs ∗ regsOwn rb ∗ ptsTo addr q memBs ∗ ctUnboundedCtx ∗ ctTraceOwn ct0).toU =
      Iris.BI.BIBase.sep
        (Iris.BI.BIBase.sep
          (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragCodeAt pc bs))
            (X86.World.ownFrag (X86.World.fragRegs rb)))
          (X86.World.ownFrag (X86.World.fragPtsTo addr (dfracToIris q) memBs)))
        (ctUnboundedCtx ∗ ctTraceOwn ct0).toU := by
    simp only [sepConj_toU, codeAt_toU, regsOwn_toU, ptsTo_toU, Iris.BI.sep_assoc.to_eq]
  rw [hpreEq, ctUnbounded_toU ct0]
  refine X86.Model.ReachesEffHistInvRaw.mono_post (fun pc' => ?_) h1
  simp only [sepConj_toU, pure_toU, sepExists_toU, regsOwn_toU, ptsTo_toU,
    ctUnbounded_toU (ct0 ++ ctDelta), Iris.BI.sep_assoc.to_eq]
  exact .rfl

/-- History-indexed traced single-step rule for memory-writing instructions overwriting
    `ptsTo addr .full bsOld`. -/
theorem step_mem_write_ptsTo_ct
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {Pstate' : BitVec 64 → X86.State → Prop}
    {pc nextPc addr : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {rb rb' : X86Regs} {bsOld bsNew : List (BitVec 8)}
    {ug : BitVec 16} {uf : RFlagsMask} {ct0 ctDelta : List X86.Effect}
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hlenEq : bsNew.length = bsOld.length)
    (hprog : ∀ (eff : List X86.Effect) (s : X86.State),
      s.status = .Running → Pstate s → ∃ s', stepRel eff s s')
    (href : ∀ (eff0 : List X86.Effect) (s s' : X86.State),
      s.status = .Running → s.rip = pc → Pstate s →
      AsmCore.ctTrace? eff0 = some ct0 →
      stepRel eff0 s s' →
      X86.Step X86.Program.pureMem s s' ∧
      (s'.status = .Running → s'.rip = nextPc →
        Pstate' nextPc s' ∧ AsmCore.ctTrace? (stepEffects s s') = some ctDelta))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.mem.canWrite addr bsNew.length = true →
      s.mem.canRead addr bsOld.length = true →
      (∀ (i : Nat) (hi : i < bsOld.length), s.mem.read8 (addr + BitVec.ofNat 64 i) = bsOld[i]'hi) →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧ X86Regs.ofState res.state = rb' ∧
      (∀ a, res.state.mem.perm a = s.mem.perm a) ∧ (∀ a, res.state.mem.isAnon a = s.mem.isAnon a) ∧
      (∀ (i : Nat) (hi : i < bsNew.length),
        res.state.mem.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
        res.state.mem.read8 (addr + BitVec.ofNat 64 i) = bsNew[i]'hi) ∧
      (∀ a, ¬ (a - addr).toNat < bsNew.length → res.state.mem.cells a = s.mem.cells a) ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : isLdmxcsr inst = false := by rfl) :
    ReachesEffHistInv stepRel stepEffects onExit Pstate Pstate' pc
      (codeAt pc bs ∗ regsOwn rb ∗ ptsTo addr .full bsOld ∗ ctUnboundedCtx ∗ ctTraceOwn ct0)
      (fun pc' => ⌜pc' = nextPc⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ regsOwn rbFinal) ∗
        ptsTo addr .full bsNew ∗ ctUnboundedCtx ∗ ctTraceOwn (ct0 ++ ctDelta)) := by
  have h1 := X86.Model.step_mem_write_ptsTo_eff_hist_inv_raw
    (stepRel := stepRel) (stepEffects := stepEffects) (onExit := onExit)
    (Pstate := Pstate) (Pstate' := Pstate')
    (Pdelta := fun d => AsmCore.ctTrace? d = some ctDelta)
    hpos hle15 hdec hlenEq hprog (ReachesEff.effFragStep_ctUnbounded ct0 ctDelta fun _ h => h)
    (fun eff0 _ _ s s' hrun hrip hpst hrel hs' =>
      href eff0 s s' hrun hrip hpst (effFragRel_ctUnbounded_ct hrel) hs')
    heval hdet hnoHi32 ((isLdmxcsr_eq_model inst).symm.trans hnoLdmxcsr)
  rw [ReachesEffHistInv_unseal]
  have hpreEq :
      (codeAt pc bs ∗ regsOwn rb ∗ ptsTo addr .full bsOld ∗ ctUnboundedCtx ∗ ctTraceOwn ct0).toU =
      Iris.BI.BIBase.sep
        (Iris.BI.BIBase.sep
          (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragCodeAt pc bs))
            (X86.World.ownFrag (X86.World.fragRegs rb)))
          (X86.World.ownFrag (X86.World.fragPtsTo addr (.own 1) bsOld)))
        (ctUnboundedCtx ∗ ctTraceOwn ct0).toU := by
    simp only [sepConj_toU, codeAt_toU, regsOwn_toU, ptsTo_toU, dfracToIris_full, Iris.BI.sep_assoc.to_eq]
  rw [hpreEq, ctUnbounded_toU ct0]
  refine X86.Model.ReachesEffHistInvRaw.mono_post (fun pc' => ?_) h1
  simp only [sepConj_toU, pure_toU, sepExists_toU, regsOwn_toU, ptsTo_toU, dfracToIris_full,
    ctUnbounded_toU (ct0 ++ ctDelta), Iris.BI.sep_assoc.to_eq]
  exact .rfl

/-- History-indexed traced single-step rule for memory-writing instructions initializing
    `ptsToUninit addr bsNew.length`. -/
theorem step_mem_write_uninit_ct
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {Pstate' : BitVec 64 → X86.State → Prop}
    {pc nextPc addr : BitVec 64} {bs : List (BitVec 8)} {inst : Instr}
    {rb rb' : X86Regs} {bsNew : List (BitVec 8)}
    {ug : BitVec 16} {uf : RFlagsMask} {ct0 ctDelta : List X86.Effect}
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (hprog : ∀ (eff : List X86.Effect) (s : X86.State),
      s.status = .Running → Pstate s → ∃ s', stepRel eff s s')
    (href : ∀ (eff0 : List X86.Effect) (s s' : X86.State),
      s.status = .Running → s.rip = pc → Pstate s →
      AsmCore.ctTrace? eff0 = some ct0 →
      stepRel eff0 s s' →
      X86.Step X86.Program.pureMem s s' ∧
      (s'.status = .Running → s'.rip = nextPc →
        Pstate' nextPc s' ∧ AsmCore.ctTrace? (stepEffects s s') = some ctDelta))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.mem.canWrite addr bsNew.length = true →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧ X86Regs.ofState res.state = rb' ∧
      (∀ a, res.state.mem.perm a = s.mem.perm a) ∧ (∀ a, res.state.mem.isAnon a = s.mem.isAnon a) ∧
      (∀ (i : Nat) (hi : i < bsNew.length),
        res.state.mem.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
        res.state.mem.read8 (addr + BitVec.ofNat 64 i) = bsNew[i]'hi) ∧
      (∀ a, ¬ (a - addr).toNat < bsNew.length → res.state.mem.cells a = s.mem.cells a) ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = ug ∧ res.undefFlags = uf)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : isLdmxcsr inst = false := by rfl) :
    ReachesEffHistInv stepRel stepEffects onExit Pstate Pstate' pc
      (codeAt pc bs ∗ regsOwn rb ∗ ptsToUninit addr bsNew.length ∗ ctUnboundedCtx ∗ ctTraceOwn ct0)
      (fun pc' => ⌜pc' = nextPc⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept ug uf rb' rbFinal⌝ ∗ regsOwn rbFinal) ∗
        ptsTo addr .full bsNew ∗ ctUnboundedCtx ∗ ctTraceOwn (ct0 ++ ctDelta)) := by
  have h1 := X86.Model.step_mem_write_uninit_eff_hist_inv_raw
    (stepRel := stepRel) (stepEffects := stepEffects) (onExit := onExit)
    (Pstate := Pstate) (Pstate' := Pstate')
    (Pdelta := fun d => AsmCore.ctTrace? d = some ctDelta)
    hpos hle15 hdec hprog (ReachesEff.effFragStep_ctUnbounded ct0 ctDelta fun _ h => h)
    (fun eff0 _ _ s s' hrun hrip hpst hrel hs' =>
      href eff0 s s' hrun hrip hpst (effFragRel_ctUnbounded_ct hrel) hs')
    heval hdet hnoHi32 ((isLdmxcsr_eq_model inst).symm.trans hnoLdmxcsr)
  rw [ReachesEffHistInv_unseal]
  have hpreEq :
      (codeAt pc bs ∗ regsOwn rb ∗ ptsToUninit addr bsNew.length ∗ ctUnboundedCtx ∗ ctTraceOwn ct0).toU =
      Iris.BI.BIBase.sep
        (Iris.BI.BIBase.sep
          (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragCodeAt pc bs))
            (X86.World.ownFrag (X86.World.fragRegs rb)))
          (X86.World.ownFrag (X86.World.fragPtsToUninit addr bsNew.length)))
        (ctUnboundedCtx ∗ ctTraceOwn ct0).toU := by
    simp only [sepConj_toU, codeAt_toU, regsOwn_toU, ptsToUninit_toU, Iris.BI.sep_assoc.to_eq]
  rw [hpreEq, ctUnbounded_toU ct0]
  refine X86.Model.ReachesEffHistInvRaw.mono_post (fun pc' => ?_) h1
  simp only [sepConj_toU, pure_toU, sepExists_toU, regsOwn_toU, ptsTo_toU, dfracToIris_full,
    ctUnbounded_toU (ct0 ++ ctDelta), Iris.BI.sep_assoc.to_eq]
  exact .rfl

private theorem applySyscallResult_fields_hist (s : X86.State) (r : AsmCore.SyscallResult) :
    (X86.applySyscallResult s r).mem = r.mem ∧
    (X86.applySyscallResult s r).os = r.os ∧
    (X86.applySyscallResult s r).status = r.status ∧
    (X86.applySyscallResult s r).fsBase = s.fsBase ∧
    (X86.applySyscallResult s r).gsBase = s.gsBase ∧
    (X86.applySyscallResult s r).cpu = s.cpu ∧
    (X86.applySyscallResult s r).mxcsr = s.mxcsr := by
  unfold X86.applySyscallResult
  cases r.writeRet <;> cases r.advancePc <;>
    simp [X86.CpuState.writeReg64, X86.CpuState.setRip]

private theorem applySyscallResult_running_regs_hist {s : X86.State} {pc : BitVec 64} {rb : X86Regs}
    {r : AsmCore.SyscallResult} (rcx' r11' : BitVec 64)
    (hrip : s.rip = pc) (hrb : X86Regs.ofState s = rb)
    (hwr : r.writeRet = true) (hadv : r.advancePc = true) :
    (((X86.applySyscallResult (X86.Model.syscallPreState s) r).writeReg64 .rcx rcx').writeReg64 .r11 r11').rip =
      pc + 2#64 ∧
    X86Regs.ofState (((X86.applySyscallResult (X86.Model.syscallPreState s) r).writeReg64 .rcx rcx').writeReg64
      .r11 r11') = X86.Model.afterSyscallRegs rb rcx' r11' r.ret := by
  unfold X86.applySyscallResult X86.Model.syscallPreState X86.Model.afterSyscallRegs
  simp only [hwr, hadv, ↓reduceIte, hrip, X86.CpuState.writeReg64, X86.CpuState.readReg64,
    X86.CpuState.setRip, X86.RegFile.get, X86.RegFile.set]
  refine ⟨trivial, ?_⟩
  cases hrb; rfl

private theorem ownFragAfterSyscall_intro_hist (rb : X86Regs) (rcx' r11' ret : BitVec 64) :
    Iris.BI.BIBase.Entails
      (X86.World.ownFrag (X86.World.fragRegs (X86.Model.afterSyscallRegs rb rcx' r11' ret)))
      (X86.Model.ownFragAfterSyscall rb ret) :=
  (Iris.BI.exists_intro (Ψ := fun r11' =>
    X86.World.ownFrag (X86.World.fragRegs (X86.Model.afterSyscallRegs rb rcx' r11' ret))) r11').trans
    (Iris.BI.exists_intro (Ψ := fun rcx' =>
      Iris.BI.BIBase.exists fun r11' : BitVec 64 =>
        X86.World.ownFrag (X86.World.fragRegs (X86.Model.afterSyscallRegs rb rcx' r11' ret))) rcx')

/-- Generic bridge lifting any architecture-neutral `AtomSep.LinuxSyscallStep` over `x86SyscallEnv`
    into a history-indexed traced `ReachesEffHistInv` rule over `ctUnboundedCtx ∗ ctTraceOwn ct0`,
    properly havocing `rcx`/`r11` via `afterSyscallRegsOwn` and optionally pinning `s'.readReg64 .rax`
    via `Ppin`. -/
private theorem reachesEffHistInv_of_linuxSyscallStep
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {Pstate' : BitVec 64 → X86.State → Prop}
    {pc : BitVec 64} {rb : X86Regs} {nr : BitVec 64}
    {h : AsmCore.SyscallHandlerRel}
    {fPre : AtomSep.LinuxMemFrag}
    {postCore : BitVec 64 → AtomSep.LinuxMemFrag → Prop}
    {Ppin : X86.State → Prop}
    {ct0 ctD : List X86.Effect}
    {Qpost : SepProp}
    (hnr : rb.regs.get .rax = nr)
    (hdisp : ∀ s s' : X86.State, s.readReg64 .rax = nr →
      (X86.Syscall.standard s s' ↔ X86.liftRel h s s'))
    (hstep : AtomSep.LinuxSyscallStep X86.World.x86SyscallEnv h (X86.Model.x86ArgsOfRegs rb) fPre
      (fun _ => False) (fun _ _ => False) postCore)
    (hprog : ∀ (eff : List X86.Effect) (s : X86.State),
      s.status = .Running → Pstate s → ∃ s', stepRel eff s s')
    (href : ∀ (eff0 : List X86.Effect) (s s' : X86.State),
      s.status = .Running → s.rip = pc → Pstate s →
      AsmCore.ctTrace? eff0 = some ct0 →
      stepRel eff0 s s' →
      X86.Step X86.Program.pureMem s s' ∧
      (s'.status = .Running → s'.rip = pc + 2#64 →
        Ppin s' ∧ Pstate' (pc + 2#64) s' ∧ AsmCore.ctTrace? (stepEffects s s') = some ctD))
    (hpost : ∀ ret fPost s', postCore ret fPost → Ppin s' → s'.readReg64 .rax = ret →
      Iris.BI.BIBase.Entails
        (Iris.BI.BIBase.sep (X86.Model.ownFragAfterSyscall rb ret)
          (X86.World.ownFrag (X86.World.ofLinux fPost)))
        Qpost.toU) :
    ReachesEffHistInv stepRel stepEffects onExit Pstate Pstate' pc
      (codeAt pc Reaches.syscallBytes ∗ regsOwn rb ∗ ownFragSep (X86.World.ofLinux fPre) ∗
        ctUnboundedCtx ∗ ctTraceOwn ct0)
      (fun pc' => ⌜pc' = pc + 2#64⌝ ∗ Qpost ∗ ctUnboundedCtx ∗ ctTraceOwn (ct0 ++ ctD)) := by
  let fPreAll : X86.World.X86MachineFrag :=
    Iris.ORA.op (X86.World.fragCodeAt pc X86.Model.syscallBytes)
      (Iris.ORA.op (X86.World.fragRegs rb) (X86.World.ofLinux fPre))
  have hraw : X86.Model.ReachesEffHistInvRaw stepRel stepEffects onExit Pstate Pstate' pc
      (Iris.BI.BIBase.sep (X86.World.ownFrag fPreAll)
        (X86.World.ownEffFrag
          (Iris.ORA.op X86.World.fragEffEffectsIgnored
            (Iris.ORA.op X86.World.fragEffSyscallTraceIgnored
              (Iris.ORA.op X86.World.fragEffMemCreditsUnbounded (X86.World.fragEffCtTrace ct0))))))
      (fun pc' => (⌜pc' = pc + 2#64⌝ ∗ Qpost ∗ ctUnboundedCtx ∗ ctTraceOwn (ct0 ++ ctD)).toU) := by
    refine X86.Model.step_exec_eff_hist_inv_raw
      (Pdelta := fun d => AsmCore.ctTrace? d = some ctD)
      hprog (ReachesEff.effFragStep_ctUnbounded ct0 ctD fun _ h => h)
      fun eff0 _ _ s hrun hrip hpst hrel heffRel s' hs' => ?_
    have hct0 : AsmCore.ctTrace? eff0 = some ct0 := effFragRel_ctUnbounded_ct heffRel
    obtain ⟨hmstep, hmeta⟩ := href eff0 s s' hrun hrip hpst hct0 hs'
    dsimp only [fPreAll] at hrel
    have hcodeRel : X86.World.X86MachineRel s (X86.World.fragCodeAt pc X86.Model.syscallBytes) :=
      X86.World.x86MachineRel_mono_left hrel.2.2
    have hrf : X86.World.X86MachineRel s (Iris.ORA.op (X86.World.fragRegs rb) (X86.World.ofLinux fPre)) :=
      X86.World.x86MachineRel_mono_left (by rw [Iris.ORA.comm] at hrel; exact hrel.2.2)
    have hrb : X86Regs.ofState s = rb := (X86.World.x86MachineRel_mono_left hrf).1
    have hfetch : X86.Program.pureMem.fetchMem s.mem s.rip = some (.syscall, 2) := by
      rw [hrip]; unfold X86.CpuProgram.fetchMem; dsimp only [X86.Program.pureMem]
      exact X86.Model.codeAt_fetch_of_rel (by decide) (by decide) X86.Model.decode_syscallBytes hcodeRel
    have hevalSvc : X86.evalSvcRel X86.Syscall.standard (X86.Model.syscallPreState s) s' := by
      cases hmstep with
      | exec _ hfetch' hnsvc _ _ =>
        rw [hfetch] at hfetch'
        injection hfetch' with hp; injection hp with hi _; exact absurd hi.symm hnsvc
      | exec_nondet _ hfetch' hnondet _ =>
        rw [hfetch] at hfetch'
        injection hfetch' with hp; injection hp with hi _; subst hi; cases hnondet
      | exec_svc _ hfetch' hsvc =>
        rw [hfetch] at hfetch'
        injection hfetch' with hp; injection hp with _ hl; subst hl
        exact hsvc
      | halt_unmapped _ hnone _ => rw [hfetch] at hnone; cases hnone
      | extern _ hsome _ => cases hsome
      | extern_fault _ hsome _ => cases hsome
    have hlinPre : AtomSep.LinuxMemRel X86.World.x86VaSlotConfig s.mem s.os fPre := by
      have hlinAll := hrel.2.2.2.2.2.2.2
      simp only [X86.World.X86MachineFrag.op_linux, X86.World.fragCodeAt, X86.World.fragRegs,
        X86.World.ofLinux, AtomSep.LinuxMemFrag.empty_op] at hlinAll
      exact AtomSep.linuxMemRel_mono_right hlinAll
    obtain ⟨_, hsafe⟩ := hstep s.mem s.os hrel.1 hrel.2.1 hlinPre
    have hrax : (X86.Model.syscallPreState s).readReg64 .rax = nr := by
      rw [X86.Model.rax_syscallPreState]; change (X86Regs.ofState s).regs.get .rax = nr; rw [hrb]; exact hnr
    have hargs : X86.x86Args (X86.Model.syscallPreState s) = X86.Model.x86ArgsOfRegs rb := by
      rw [X86.Model.x86Args_syscallPreState, X86.Model.x86Args_of_regs_eq hrb]
    rcases hevalSvc with ⟨sRaw, rcx', r11', hstd, rfl⟩
    rw [hdisp (X86.Model.syscallPreState s) sRaw hrax] at hstd
    unfold X86.liftRel at hstd; rw [hargs] at hstd
    obtain ⟨r, rfl, hfr, hout⟩ :=
      hsafe (fun r => sRaw = X86.applySyscallResult (X86.Model.syscallPreState s) r) hstd
    obtain ⟨hmem, hos, hstat, hfs, hgs, hcpu, hmx⟩ := applySyscallResult_fields_hist (X86.Model.syscallPreState s) r
    have hwrap : X86.wrapSvcState (X86.Model.syscallPreState s)
          (X86.applySyscallResult (X86.Model.syscallPreState s) r) =
        X86.applySyscallResult (X86.Model.syscallPreState s) r :=
      X86.Model.wrapSvcState_eq_of_keeps_frozen (fun a hf => by rw [hmem]; exact hfr a hf)
    rw [hwrap] at hmeta ⊢
    rcases hout with ⟨_, _, hfalse⟩ | ⟨_, hfalse⟩ | ⟨hrun', hwr, hadv, hva', hsig', fPost, hupd, hp⟩
    · exact False.elim hfalse
    · exact False.elim hfalse
    · obtain ⟨hrip', hregs'⟩ := applySyscallResult_running_regs_hist rcx' r11' hrip hrb hwr hadv
      have hrun_s' : (((X86.applySyscallResult (X86.Model.syscallPreState s) r).writeReg64 .rcx rcx').writeReg64
          .r11 r11').status = .Running := by
        change (X86.applySyscallResult (X86.Model.syscallPreState s) r).status = .Running
        rw [hstat, hrun']
      obtain ⟨hpin', hpst', hctD'⟩ := hmeta hrun_s' hrip'
      have hrax_s' :
          (((X86.applySyscallResult (X86.Model.syscallPreState s) r).writeReg64 .rcx rcx').writeReg64
            .r11 r11').readReg64 .rax = r.ret := by
        have h1 : (X86Regs.ofState (((X86.applySyscallResult (X86.Model.syscallPreState s) r).writeReg64
            .rcx rcx').writeReg64 .r11 r11')).regs.get .rax = r.ret := by
          rw [hregs']; rfl
        exact h1
      refine ⟨hctD', Or.inr ⟨hrun_s', hrip' ▸ hpst',
        Iris.ORA.op (X86.World.fragRegs (X86.Model.afterSyscallRegs rb rcx' r11' r.ret))
          (X86.World.ofLinux fPost), ?_, ?_⟩⟩
      · exact X86.World.x86WorldRel_upd_linux_code (rb := rb)
          (fun frame hfrIn => by
            change AtomSep.LinuxMemRel _ (X86.applySyscallResult (X86.Model.syscallPreState s) r).mem
              (X86.applySyscallResult (X86.Model.syscallPreState s) r).os _
            rw [hmem, hos]; exact hupd frame hfrIn)
          hregs' hfs hgs
          (by change X86.World.X86UserVaMapped (X86.applySyscallResult (X86.Model.syscallPreState s) r).mem
              rw [hmem]; exact hva')
          (by change AtomSep.SigStateInvCore (X86.applySyscallResult (X86.Model.syscallPreState s) r).os
              rw [hos]; exact hsig')
          hcpu
          (by change (X86.applySyscallResult (X86.Model.syscallPreState s) r).mxcsr &&& _ = _; rw [hmx]; rfl)
      · rw [hrip', X86.World.ownFrag_op]
        simp only [sepConj_toU, pure_toU, ctUnbounded_toU (ct0 ++ ctD)]
        exact X86.Model.pure_sep_intro_l trivial
          (Iris.BI.sep_mono
            ((Iris.BI.sep_mono_left (ownFragAfterSyscall_intro_hist rb rcx' r11' r.ret)).trans
              (hpost r.ret fPost _ hp hpin' hrax_s'))
            .rfl)
  rw [ReachesEffHistInv_unseal]
  have hpreEq :
      (codeAt pc Reaches.syscallBytes ∗ regsOwn rb ∗ ownFragSep (X86.World.ofLinux fPre) ∗
        ctUnboundedCtx ∗ ctTraceOwn ct0).toU =
      Iris.BI.BIBase.sep (X86.World.ownFrag fPreAll)
        (X86.World.ownEffFrag
          (Iris.ORA.op X86.World.fragEffEffectsIgnored
            (Iris.ORA.op X86.World.fragEffSyscallTraceIgnored
              (Iris.ORA.op X86.World.fragEffMemCreditsUnbounded (X86.World.fragEffCtTrace ct0))))) := by
    dsimp only [fPreAll]
    rw [X86.World.ownFrag_op, X86.World.ownFrag_op, ← ctUnbounded_toU ct0]
    simp only [sepConj_toU, codeAt_toU, regsOwn_toU, ownFragSep_toU, X86.Model.syscallBytes,
      Reaches.syscallBytes, Iris.BI.sep_assoc.to_eq]
  rw [hpreEq]
  exact hraw

/-- Oracle-coupled history-indexed zero-filled anonymous `SYS_mmap` (`__NR_mmap = 9`,
    `PROT_READ | PROT_WRITE`) at VA granularity `g`: resolves the return address directly to the
    oracle-selected public `base : BitVec 64` whenever `stepRel eff0 s s'` pins
    `s'.readReg64 .rax = base` under `ctTrace? eff0 = some ct0`, and havocs `rcx`/`r11` via
    `Reaches.afterSyscallRegsOwn`. -/
theorem step_sys_mmap_anon_rw_zero_at (g : AtomSep.VaGranularity)
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {Pstate' : BitVec 64 → X86.State → Prop}
    {pc : BitVec 64} {rb : X86Regs}
    {ct0 ctD : List X86.Effect} {base : BitVec 64}
    (hnr : rb.regs.get .rax = __NR_mmap)
    (hlen_pos : 0 < (rb.regs.get .rsi).toNat)
    (hsize : AsmCore.pageAlignUp (rb.regs.get .rsi).toNat ≤ g.maxVmaBytes)
    (hprot : rb.regs.get .rdx = AsmCore.MMAP_PROT_RW)
    (hflags : rb.regs.get .r10 = AsmCore.MMAP_FLAGS_PRIVATE_ANON ∨
      rb.regs.get .r10 = AsmCore.MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.regs.get .r9 = 0#64)
    (hprog : ∀ (eff : List X86.Effect) (s : X86.State),
      s.status = .Running → Pstate s → ∃ s', stepRel eff s s')
    (hpin : ∀ (eff0 : List X86.Effect) (s s' : X86.State),
      s.status = .Running → s.rip = pc → Pstate s →
      AsmCore.ctTrace? eff0 = some ct0 →
      stepRel eff0 s s' →
      X86.Step X86.Program.pureMem s s' ∧
      (s'.status = .Running → s'.rip = pc + 2#64 →
        s'.readReg64 .rax = base ∧
        Pstate' (pc + 2#64) s' ∧
        AsmCore.ctTrace? (stepEffects s s') = some ctD)) :
    let size := AsmCore.pageAlignUp (rb.regs.get .rsi).toNat
    ReachesEffHistInv stepRel stepEffects onExit Pstate Pstate' pc
      (codeAt pc Reaches.syscallBytes ∗ regsOwn rb ∗ physMemOwn size ∗ vaSlotsAt g 2 ∗
        ctUnboundedCtx ∗ ctTraceOwn ct0)
      (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
        (⌜AsmCore.MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % AsmCore.PAGE_SIZE = 0 ∧
          base.toNat + size ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
          Reaches.afterSyscallRegsOwn rb base ∗
          ptsTo base .full (List.replicate size 0#8) ∗
          anonRange base size ∗
          mappedPageRange (base.toNat / AsmCore.PAGE_SIZE) (size / AsmCore.PAGE_SIZE)) ∗
        ctUnboundedCtx ∗ ctTraceOwn (ct0 ++ ctD)) := by
  intro size
  have h := reachesEffHistInv_of_linuxSyscallStep
    (stepRel := stepRel) (stepEffects := stepEffects) (onExit := onExit)
    (Pstate := Pstate) (Pstate' := Pstate') (pc := pc) (rb := rb)
    (Ppin := fun s' => s'.readReg64 .rax = base) (ct0 := ct0) (ctD := ctD)
    (Qpost := ⌜AsmCore.MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % AsmCore.PAGE_SIZE = 0 ∧
        base.toNat + size ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
      Reaches.afterSyscallRegsOwn rb base ∗
      ptsTo base .full (List.replicate size 0#8) ∗
      anonRange base size ∗
      mappedPageRange (base.toNat / AsmCore.PAGE_SIZE) (size / AsmCore.PAGE_SIZE))
    hnr (fun _ _ h => X86.Model.syscall_standard_mmap h)
    (AtomSep.linuxStep_mmap_anon_rw_zero_at X86.World.x86SyscallEnv g hlen_pos hsize hprot hflags hoff0)
    hprog hpin
    (fun ret fPost s' ⟨hmin, hpg, hlim, hf⟩ hbase hrax => by
      have hret : ret = base := hrax.symm.trans hbase
      subst hret; subst hf
      simp only [sepConj_toU, pure_toU, sepExists_toU, regsOwn_toU, ptsTo_toU, anonRange_toU,
        mappedPageRange_toU, dfracToIris_full, X86.World.ofLinux_op, X86.World.ownFrag_op,
        X86.World.ofLinux_fragPtsTo, X86.Model.ownFragAfterSyscall, X86.Model.afterSyscallRegs,
        Reaches.afterSyscallRegs]
      exact X86.Model.pure_sep_intro_l ⟨hmin, hpg, hlim⟩ .rfl)
  refine mono_pre ?_ h
  unfold physMemOwn vaSlotsAt
  simp only [X86.World.ofLinux_op, ownFragSep_op, sepConj_assoc]
  exact Entails.rfl

/-- Oracle-coupled history-indexed moving `SYS_mremap` (`__NR_mremap = 25`, `MREMAP_MAYMOVE`) at
    VA granularity `g`, pinning `s'.readReg64 .rax = ret` and havocing `rcx`/`r11`. -/
theorem step_sys_mremap_maymove_at (g : AtomSep.VaGranularity)
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {Pstate' : BitVec 64 → X86.State → Prop}
    {pc : BitVec 64} {rb : X86Regs} {bs : List (BitVec 8)}
    {ct0 ctD : List X86.Effect} {ret : BitVec 64}
    (hnr : rb.regs.get .rax = __NR_mremap)
    (hflags : rb.regs.get .r10 = AsmCore.MREMAP_MAYMOVE)
    (hpg : (rb.regs.get .rdi).toNat % AsmCore.PAGE_SIZE = 0)
    (hold_pos : 0 < (rb.regs.get .rsi).toNat)
    (hnew_pos : 0 < (rb.regs.get .rdx).toNat)
    (hnew : AsmCore.pageAlignUp (rb.regs.get .rdx).toNat ≤ g.maxVmaBytes)
    (hold_lim : (rb.regs.get .rdi).toNat + AsmCore.pageAlignUp (rb.regs.get .rsi).toNat ≤
      X86_USER_VA_LIMIT.toNat)
    (hbs_le : bs.length ≤ AsmCore.pageAlignUp (rb.regs.get .rsi).toNat)
    (hprog : ∀ (eff : List X86.Effect) (s : X86.State),
      s.status = .Running → Pstate s → ∃ s', stepRel eff s s')
    (hpin : ∀ (eff0 : List X86.Effect) (s s' : X86.State),
      s.status = .Running → s.rip = pc → Pstate s →
      AsmCore.ctTrace? eff0 = some ct0 →
      stepRel eff0 s s' →
      X86.Step X86.Program.pureMem s s' ∧
      (s'.status = .Running → s'.rip = pc + 2#64 →
        s'.readReg64 .rax = ret ∧
        Pstate' (pc + 2#64) s' ∧
        AsmCore.ctTrace? (stepEffects s s') = some ctD)) :
    let oldAligned := AsmCore.pageAlignUp (rb.regs.get .rsi).toNat
    let newAligned := AsmCore.pageAlignUp (rb.regs.get .rdx).toNat
    let keepLen := min bs.length newAligned
    let physNeed := newAligned - oldAligned
    let physRefund := oldAligned - newAligned
    let Ppre := ptsTo (rb.regs.get .rdi) .full bs ∗
      ptsToUninit (rb.regs.get .rdi + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
      anonRange (rb.regs.get .rdi) oldAligned ∗
      mappedPageRange ((rb.regs.get .rdi).toNat / AsmCore.PAGE_SIZE) (oldAligned / AsmCore.PAGE_SIZE) ∗
      vaSlotsAt g 2 ∗ physMemOwn physNeed
    ReachesEffHistInv stepRel stepEffects onExit Pstate Pstate' pc
      (codeAt pc Reaches.syscallBytes ∗ regsOwn rb ∗ Ppre ∗ ctUnboundedCtx ∗ ctTraceOwn ct0)
      (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
        ((⌜AsmCore.MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % AsmCore.PAGE_SIZE = 0 ∧
            ret.toNat + newAligned ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
          Reaches.afterSyscallRegsOwn rb ret ∗
          ptsTo ret .full (bs.take newAligned) ∗
          ptsToUninit (ret + BitVec.ofNat 64 keepLen) (newAligned - keepLen) ∗
          anonRange ret newAligned ∗
          mappedPageRange (ret.toNat / AsmCore.PAGE_SIZE) (newAligned / AsmCore.PAGE_SIZE) ∗
          physMemOwn physRefund) ∨ₛ
         (⌜ret = -AsmCore.ENOMEM ∨ ret = AsmCore.EFAULT_RET⌝ ∗
          Reaches.afterSyscallRegsOwn rb ret ∗ Ppre)) ∗
        ctUnboundedCtx ∗ ctTraceOwn (ct0 ++ ctD)) := by
  intro oldAligned newAligned keepLen physNeed physRefund Ppre
  have h := reachesEffHistInv_of_linuxSyscallStep
    (stepRel := stepRel) (stepEffects := stepEffects) (onExit := onExit)
    (Pstate := Pstate) (Pstate' := Pstate') (pc := pc) (rb := rb)
    (Ppin := fun s' => s'.readReg64 .rax = ret) (ct0 := ct0) (ctD := ctD)
    (Qpost :=
      (⌜AsmCore.MMAP_MIN_ADDR ≤ ret.toNat ∧ ret.toNat % AsmCore.PAGE_SIZE = 0 ∧
          ret.toNat + newAligned ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
        Reaches.afterSyscallRegsOwn rb ret ∗
        ptsTo ret .full (bs.take newAligned) ∗
        ptsToUninit (ret + BitVec.ofNat 64 keepLen) (newAligned - keepLen) ∗
        anonRange ret newAligned ∗
        mappedPageRange (ret.toNat / AsmCore.PAGE_SIZE) (newAligned / AsmCore.PAGE_SIZE) ∗
        physMemOwn physRefund) ∨ₛ
      (⌜ret = -AsmCore.ENOMEM ∨ ret = AsmCore.EFAULT_RET⌝ ∗
        Reaches.afterSyscallRegsOwn rb ret ∗ Ppre))
    hnr (fun _ _ h => X86.Model.syscall_standard_mremap h)
    (AtomSep.linuxStep_mremap_maymove_at X86.World.x86SyscallEnv g hflags hpg hold_pos hnew_pos hnew hold_lim hbs_le)
    hprog hpin
    (fun ret' fPost s' hp hret_s' hrax => by
      have hretEq : ret' = ret := hrax.symm.trans hret_s'
      subst hretEq
      rcases hp with ⟨hmin, hpg_r, hlim_r, hf⟩ | ⟨herr, hf⟩
      · subst hf
        rw [sepOr_toU]
        refine Iris.BI.Entails.trans ?_ Iris.BI.or_intro_l
        simp only [sepConj_toU, pure_toU, sepExists_toU, regsOwn_toU, ptsTo_toU, ptsToUninit_toU,
          anonRange_toU, mappedPageRange_toU, physMemOwn_toU, dfracToIris_full,
          X86.World.ofLinux_op, X86.World.ownFrag_op, X86.World.ofLinux_fragPtsTo,
          X86.World.ofLinux_fragPtsToUninit, X86.Model.ownFragAfterSyscall,
          X86.Model.afterSyscallRegs, Reaches.afterSyscallRegs]
        exact X86.Model.pure_sep_intro_l ⟨hmin, hpg_r, hlim_r⟩ .rfl
      · subst hf
        rw [sepOr_toU]
        refine Iris.BI.Entails.trans ?_ Iris.BI.or_intro_r
        dsimp only [Ppre]
        simp only [sepConj_toU, pure_toU, sepExists_toU, regsOwn_toU, ptsTo_toU, ptsToUninit_toU,
          anonRange_toU, mappedPageRange_toU, vaSlotsAt_toU, physMemOwn_toU, dfracToIris_full,
          X86.World.ofLinux_op, X86.World.ownFrag_op, X86.World.ofLinux_fragPtsTo,
          X86.World.ofLinux_fragPtsToUninit, X86.Model.ownFragAfterSyscall,
          X86.Model.afterSyscallRegs, Reaches.afterSyscallRegs]
        exact X86.Model.pure_sep_intro_l herr .rfl)
  refine mono_pre ?_ h
  dsimp only [Ppre]
  unfold ptsTo ptsToUninit anonRange mappedPageRange vaSlotsAt physMemOwn
  simp only [dfracToIris_full, X86.World.ofLinux_op, ownFragSep_op,
    ← X86.World.ofLinux_fragPtsTo, ← X86.World.ofLinux_fragPtsToUninit, sepConj_assoc]
  exact Entails.rfl

/-- History-indexed traced `SYS_munmap` (`__NR_munmap = 11`) over an owned `MunmapRegion` paired
    with its exclusive page-unmap authority, refunding `physMemOwn refund` and returning `0#64` in
    `rax` (havocing `rcx`/`r11`). -/
theorem step_sys_munmap
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {Pstate' : BitVec 64 → X86.State → Prop}
    {pc : BitVec 64} {rb : X86Regs} {Preg : SepProp} {refund : Nat}
    {ct0 ctD : List X86.Effect}
    (hnr : rb.regs.get .rax = __NR_munmap)
    (hpg : (rb.regs.get .rdi).toNat % AsmCore.PAGE_SIZE = 0)
    (hlen_pos : 0 < (rb.regs.get .rsi).toNat)
    (hlim : (rb.regs.get .rdi).toNat + AsmCore.pageAlignUp (rb.regs.get .rsi).toNat ≤
      X86_USER_VA_LIMIT.toNat)
    (hreg : MunmapRegion Preg (rb.regs.get .rdi) (AsmCore.pageAlignUp (rb.regs.get .rsi).toNat) refund)
    (hprog : ∀ (eff : List X86.Effect) (s : X86.State),
      s.status = .Running → Pstate s → ∃ s', stepRel eff s s')
    (href : ∀ (eff0 : List X86.Effect) (s s' : X86.State),
      s.status = .Running → s.rip = pc → Pstate s →
      AsmCore.ctTrace? eff0 = some ct0 →
      stepRel eff0 s s' →
      X86.Step X86.Program.pureMem s s' ∧
      (s'.status = .Running → s'.rip = pc + 2#64 →
        Pstate' (pc + 2#64) s' ∧ AsmCore.ctTrace? (stepEffects s s') = some ctD)) :
    let size := AsmCore.pageAlignUp (rb.regs.get .rsi).toNat
    ReachesEffHistInv stepRel stepEffects onExit Pstate Pstate' pc
      (codeAt pc Reaches.syscallBytes ∗ regsOwn rb ∗ Preg ∗
        mappedPageRange ((rb.regs.get .rdi).toNat / AsmCore.PAGE_SIZE) (size / AsmCore.PAGE_SIZE) ∗
        ctUnboundedCtx ∗ ctTraceOwn ct0)
      (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
        (Reaches.afterSyscallRegsOwn rb 0#64 ∗ physMemOwn refund) ∗
        ctUnboundedCtx ∗ ctTraceOwn (ct0 ++ ctD)) := by
  intro size
  obtain ⟨fReg, hraw, rfl⟩ := munmapRegion_to_raw hreg
  have h := reachesEffHistInv_of_linuxSyscallStep
    (stepRel := stepRel) (stepEffects := stepEffects) (onExit := onExit)
    (Pstate := Pstate) (Pstate' := Pstate') (pc := pc) (rb := rb)
    (Ppin := fun _ => True) (ct0 := ct0) (ctD := ctD)
    (Qpost := Reaches.afterSyscallRegsOwn rb 0#64 ∗ physMemOwn refund)
    hnr (fun _ _ h => X86.Model.syscall_standard_munmap h)
    (AtomSep.linuxStep_munmap hpg hlen_pos hlim hraw)
    hprog
    (fun eff0 s s' hrun hrip hpst hct0 hs' =>
      let ⟨hmstep, hmeta⟩ := href eff0 s s' hrun hrip hpst hct0 hs'
      ⟨hmstep, fun hrun' hrip' => let ⟨hpst', hctD⟩ := hmeta hrun' hrip'; ⟨trivial, hpst', hctD⟩⟩)
    (fun ret fPost _ ⟨hret, hf⟩ _ _ => by
      subst hret; subst hf
      simp only [sepConj_toU, sepExists_toU, regsOwn_toU, physMemOwn_toU,
        X86.Model.ownFragAfterSyscall, X86.Model.afterSyscallRegs, Reaches.afterSyscallRegs]
      exact .rfl)
  refine mono_pre ?_ h
  unfold mappedPageRange
  simp only [X86.World.ofLinux_op, ownFragSep_op, sepConj_assoc]
  exact Entails.rfl

/-- Strictly demonic history-indexed traced `SYS_getrandom` (`__NR_getrandom = 318`) overwriting
    `ptsTo (rb.regs.get .rdi) .full oldBytes`: universally quantifies over all output byte lists
    `bytes` of length `(rb.regs.get .rsi).toNat` and havocs `rcx`/`r11`. -/
theorem step_sys_getrandom
    {stepRel : List X86.Effect → X86.State → X86.State → Prop}
    {stepEffects : X86.State → X86.State → List X86.Effect}
    {onExit : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop}
    {Pstate : X86.State → Prop} {Pstate' : BitVec 64 → X86.State → Prop}
    {pc : BitVec 64} {rb : X86Regs} {oldBytes : List (BitVec 8)}
    {ct0 ctD : List X86.Effect}
    (hnr : rb.regs.get .rax = __NR_getrandom)
    (hflags_mask : (rb.regs.get .rdx).truncate 32 &&& ~~~AsmCore.GRND_KNOWN_MASK = 0#32)
    (hflags_excl : (rb.regs.get .rdx).truncate 32 &&& (AsmCore.GRND_RANDOM ||| AsmCore.GRND_INSECURE) ≠
      (AsmCore.GRND_RANDOM ||| AsmCore.GRND_INSECURE))
    (hcount : (rb.regs.get .rsi).toNat ≤ AsmCore.MAX_RW_COUNT)
    (hlen : oldBytes.length = (rb.regs.get .rsi).toNat)
    (hpos : 0 < (rb.regs.get .rsi).toNat := by omega)
    (hprog : ∀ (eff : List X86.Effect) (s : X86.State),
      s.status = .Running → Pstate s → ∃ s', stepRel eff s s')
    (href : ∀ (eff0 : List X86.Effect) (s s' : X86.State),
      s.status = .Running → s.rip = pc → Pstate s →
      AsmCore.ctTrace? eff0 = some ct0 →
      stepRel eff0 s s' →
      X86.Step X86.Program.pureMem s s' ∧
      (s'.status = .Running → s'.rip = pc + 2#64 →
        Pstate' (pc + 2#64) s' ∧ AsmCore.ctTrace? (stepEffects s s') = some ctD)) :
    ReachesEffHistInv stepRel stepEffects onExit Pstate Pstate' pc
      (codeAt pc Reaches.syscallBytes ∗ regsOwn rb ∗ ptsTo (rb.regs.get .rdi) .full oldBytes ∗
        ctUnboundedCtx ∗ ctTraceOwn ct0)
      (fun pc' => ⌜pc' = pc + 2#64⌝ ∗
        (∃ₛ bytes : List (BitVec 8), ⌜bytes.length = (rb.regs.get .rsi).toNat⌝ ∗
          Reaches.afterSyscallRegsOwn rb (rb.regs.get .rsi) ∗
          ptsTo (rb.regs.get .rdi) .full bytes) ∗
        ctUnboundedCtx ∗ ctTraceOwn (ct0 ++ ctD)) := by
  have h := reachesEffHistInv_of_linuxSyscallStep
    (stepRel := stepRel) (stepEffects := stepEffects) (onExit := onExit)
    (Pstate := Pstate) (Pstate' := Pstate') (pc := pc) (rb := rb)
    (Ppin := fun _ => True) (ct0 := ct0) (ctD := ctD)
    (Qpost := ∃ₛ bytes : List (BitVec 8), ⌜bytes.length = (rb.regs.get .rsi).toNat⌝ ∗
      Reaches.afterSyscallRegsOwn rb (rb.regs.get .rsi) ∗
      ptsTo (rb.regs.get .rdi) .full bytes)
    hnr (fun _ _ h => X86.Model.syscall_standard_getrandom h)
    (AtomSep.linuxStep_getrandom hflags_mask hflags_excl hcount hlen hpos)
    hprog
    (fun eff0 s s' hrun hrip hpst hct0 hs' =>
      let ⟨hmstep, hmeta⟩ := href eff0 s s' hrun hrip hpst hct0 hs'
      ⟨hmstep, fun hrun' hrip' => let ⟨hpst', hctD⟩ := hmeta hrun' hrip'; ⟨trivial, hpst', hctD⟩⟩)
    (fun ret fPost _ ⟨hret, bytes, hlen', hf⟩ _ _ => by
      subst hret; subst hf
      simp only [sepExists_toU, sepConj_toU, pure_toU, regsOwn_toU, ptsTo_toU, dfracToIris_full,
        X86.World.ofLinux_fragPtsTo, X86.Model.ownFragAfterSyscall, X86.Model.afterSyscallRegs,
        Reaches.afterSyscallRegs]
      exact X86.Model.bi_exists_intro_pure bytes hlen' .rfl)
  refine mono_pre ?_ h
  unfold ptsTo
  simp only [dfracToIris_full, ← X86.World.ofLinux_fragPtsTo]
  exact Entails.rfl

end ReachesEffHistInv

/-! ## 13. Pre-Step State-Guarded Execution (`ExecAtWith`, `ReachesWith`) -/

private def ExecAtWithRaw (prog : X86.Program)
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (oom : X86.State → Prop) (onFault : String → Prop)
    (pc : BitVec 64) (G : X86.State → Prop) : Iris.UPred X86.World.X86WorldUR :=
  Iris.BI.BIBase.forall fun (box : AtomSep.DiscreteVal (AtomSep.StopPredCore X86.State)) =>
    Iris.BI.BIBase.forall fun (tr : List X86.State) =>
      Iris.BI.BIBase.forall fun (trackEff : Bool) =>
        Iris.BI.BIBase.forall fun (eff : List X86.Effect) =>
          Iris.BI.BIBase.forall fun (memCap : Option Nat) =>
            Iris.BI.BIBase.forall fun (horizon : Option Nat) =>
              Iris.BI.BIBase.forall fun (synced : Bool) =>
                Iris.BI.BIBase.forall fun (s : X86.State) =>
                  Iris.BI.BIBase.wand (Iris.BI.BIBase.pure (s.status = .Running ∧ s.rip = pc ∧ G s))
                    (Iris.BI.BIBase.wand
                      (Iris.BI.BIBase.sep (X86.World.StateInterp s)
                        (X86.World.StopTraceEffInterp box.val tr trackEff eff memCap horizon synced))
                      (Iris.BUpd.bupd (Iris.BI.BIBase.pure
                        (X86.Model.SafeRun prog onExit oom onFault (fun st => ∀ tr', box.val tr' st) s))))

private opaque ExecAtWith_seal :
    { f : RunCfg → BitVec 64 → (X86.State → Prop) → SepProp //
      f = fun cfg pc G => SepProp.ofU (ExecAtWithRaw cfg.prog cfg.onExit cfg.oom cfg.onFault pc G) } :=
  ⟨fun cfg pc G => SepProp.ofU (ExecAtWithRaw cfg.prog cfg.onExit cfg.oom cfg.onFault pc G), rfl⟩

/-- Sealed pre-step state-guarded execution anchor at `pc` (assuming pure guard `G s` on the
    current concrete state `s` prior to stepping). -/
def ExecAtWith (cfg : RunCfg) (pc : BitVec 64) (G : X86.State → Prop) : SepProp :=
  ExecAtWith_seal.1 cfg pc G

private theorem ExecAtWith_unseal (cfg : RunCfg) (pc : BitVec 64) (G : X86.State → Prop) :
    ExecAtWith cfg pc G = SepProp.ofU (ExecAtWithRaw cfg.prog cfg.onExit cfg.oom cfg.onFault pc G) :=
  congrFun (congrFun (congrFun ExecAtWith_seal.2 cfg) pc) G

@[simp] private theorem ExecAtWith_toU (cfg : RunCfg) (pc : BitVec 64) (G : X86.State → Prop) :
    (ExecAtWith cfg pc G).toU = ExecAtWithRaw cfg.prog cfg.onExit cfg.oom cfg.onFault pc G := by
  rw [ExecAtWith_unseal, SepProp.toU_ofU]

/-- Pre-step state-guarded `Reaches` judgment over `X86.SepProp`: accumulates pure read-only
    observations (`s.cpu = c`, `s.mem.canRead`/`read8`) into `G s` across `bupd` and
    `materialize_uninit` prior to executing one concrete machine step. -/
@[expose] def ReachesWith (cfg : RunCfg) (pc : BitVec 64) (G : X86.State → Prop)
    (P : SepProp) (post : BitVec 64 → SepProp) : Prop :=
  P ⊢ ((∀ₛ pc', post pc' -∗ ExecAt cfg pc') -∗ ExecAtWith cfg pc G)

private theorem ExecAtWithRaw.bupd {prog : X86.Program}
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {oom : X86.State → Prop}
    {onFault : String → Prop} {pc : BitVec 64} {G : X86.State → Prop} :
    Iris.BI.BIBase.Entails (Iris.BUpd.bupd (ExecAtWithRaw prog onExit oom onFault pc G))
      (ExecAtWithRaw prog onExit oom onFault pc G) := by
  unfold ExecAtWithRaw
  refine Iris.BI.forall_intro fun box => Iris.BI.forall_intro fun tr =>
    Iris.BI.forall_intro fun trackEff => Iris.BI.forall_intro fun eff =>
    Iris.BI.forall_intro fun memCap => Iris.BI.forall_intro fun horizon =>
    Iris.BI.forall_intro fun synced => Iris.BI.forall_intro fun s =>
    Iris.BI.wand_intro (Iris.BI.wand_intro ?_)
  refine (Iris.BI.sep_mono Iris.BIUpdate.frame_right .rfl).trans ?_
  refine Iris.BIUpdate.frame_right.trans ?_
  refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
  have hs : Iris.BI.BIBase.Entails (ExecAtWithRaw prog onExit oom onFault pc G)
      (Iris.BI.BIBase.wand (Iris.BI.BIBase.pure (s.status = .Running ∧ s.rip = pc ∧ G s))
        (Iris.BI.BIBase.wand
          (Iris.BI.BIBase.sep (X86.World.StateInterp s)
            (X86.World.StopTraceEffInterp box.val tr trackEff eff memCap horizon synced))
          (Iris.BUpd.bupd (Iris.BI.BIBase.pure
            (X86.Model.SafeRun prog onExit oom onFault (fun st => ∀ tr', box.val tr' st) s))))) :=
    ((((((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim tr)).trans
      (Iris.BI.forall_elim trackEff)).trans (Iris.BI.forall_elim eff)).trans (Iris.BI.forall_elim memCap)).trans
      (Iris.BI.forall_elim horizon)).trans (Iris.BI.forall_elim synced)).trans (Iris.BI.forall_elim s))
  exact (Iris.BI.sep_mono (Iris.BI.sep_mono hs .rfl |>.trans (Iris.BI.wand_elim .rfl)) .rfl).trans
    (Iris.BI.wand_elim .rfl)

private theorem sep_move_state_frag_left {F P G_p S ST : Iris.UPred X86.World.X86WorldUR} :
    Iris.BI.BIBase.Entails
      (Iris.BI.BIBase.sep (Iris.BI.BIBase.sep (Iris.BI.BIBase.sep F P) G_p) (Iris.BI.BIBase.sep S ST))
      (Iris.BI.BIBase.sep (Iris.BI.BIBase.sep S F) (Iris.BI.BIBase.sep (Iris.BI.BIBase.sep P G_p) ST)) := by
  have h1 :
      Iris.BI.BIBase.Entails
        (Iris.BI.BIBase.sep (Iris.BI.BIBase.sep (Iris.BI.BIBase.sep F P) G_p) (Iris.BI.BIBase.sep S ST))
        (Iris.BI.BIBase.sep (Iris.BI.BIBase.sep S ST) (Iris.BI.BIBase.sep F (Iris.BI.BIBase.sep P G_p))) :=
    Iris.BI.sep_comm.mp.trans (Iris.BI.sep_mono_right Iris.BI.sep_assoc.mp)
  refine h1.trans ?_
  refine Iris.BI.sep_assoc.mp.trans ?_
  refine (Iris.BI.sep_mono_right (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono_left Iris.BI.sep_comm.mp) |>.trans Iris.BI.sep_assoc.mp)).trans ?_
  refine Iris.BI.sep_assoc.mpr.trans ?_
  exact Iris.BI.sep_mono_right Iris.BI.sep_comm.mp

private theorem sep_move_state_frag_back {F P G_p S ST : Iris.UPred X86.World.X86WorldUR} :
    Iris.BI.BIBase.Entails
      (Iris.BI.BIBase.sep (Iris.BI.BIBase.sep S F) (Iris.BI.BIBase.sep (Iris.BI.BIBase.sep P G_p) ST))
      (Iris.BI.BIBase.sep (Iris.BI.BIBase.sep (Iris.BI.BIBase.sep F P) G_p) (Iris.BI.BIBase.sep S ST)) := by
  refine (Iris.BI.sep_mono_right Iris.BI.sep_comm.mp).trans ?_
  refine Iris.BI.sep_assoc.mp.trans ?_
  refine (Iris.BI.sep_mono_right (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono_left Iris.BI.sep_comm.mp) |>.trans Iris.BI.sep_assoc.mp)).trans ?_
  refine Iris.BI.sep_assoc.mpr.trans ?_
  exact (Iris.BI.sep_mono_right Iris.BI.sep_assoc.mpr).trans Iris.BI.sep_comm.mp

private theorem ExecAtWith.observe_frag {cfg : RunCfg} {pc : BitVec 64}
    {G : X86.State → Prop} {f : X86.World.X86MachineFrag} {P : SepProp}
    {φ : X86.State → Prop}
    (hobs : ∀ s, X86.World.X86WorldRel s f → φ s)
    (h : (ownFragSep f ∗ P) ⊢ ExecAtWith cfg pc (fun s => G s ∧ φ s)) :
    (ownFragSep f ∗ P) ⊢ ExecAtWith cfg pc G := by
  unseal_exec
  rw [ExecAtWith_toU] at h ⊢
  unfold ExecAtWithRaw at h ⊢
  refine Iris.BI.forall_intro fun box => Iris.BI.forall_intro fun tr =>
    Iris.BI.forall_intro fun trackEff => Iris.BI.forall_intro fun eff =>
    Iris.BI.forall_intro fun memCap => Iris.BI.forall_intro fun horizon =>
    Iris.BI.forall_intro fun synced => Iris.BI.forall_intro fun s =>
    Iris.BI.wand_intro (Iris.BI.wand_intro ?_)
  refine sep_move_state_frag_left.trans ?_
  refine (Iris.BI.sep_mono_left (X86.Model.assert_pure_l (X86.World.own_state_frag_agree s f))).trans ?_
  refine Iris.BI.sep_assoc.mp.trans ?_
  refine X86.Model.pure_sep_elim_l fun hrel => ?_
  have hphi : φ s := hobs s hrel
  refine sep_move_state_frag_back.trans ?_
  have hs := ((((((((h.trans (Iris.BI.forall_elim box)).trans (Iris.BI.forall_elim tr)).trans
    (Iris.BI.forall_elim trackEff)).trans (Iris.BI.forall_elim eff)).trans (Iris.BI.forall_elim memCap)).trans
    (Iris.BI.forall_elim horizon)).trans (Iris.BI.forall_elim synced)).trans (Iris.BI.forall_elim s))
  refine (Iris.BI.sep_mono_left (Iris.BI.sep_mono hs (Iris.BI.pure_elim' fun ⟨hr, hp, hg⟩ => Iris.BI.pure_intro ⟨hr, hp, hg, hphi⟩) |>.trans (Iris.BI.wand_elim .rfl))).trans ?_
  exact Iris.BI.wand_elim .rfl

/-- Lift a `ReachesWith` proof starting from trivial guard `fun _ => True` into `Reaches`. -/
theorem Reaches.of_reachesWith {cfg : RunCfg} {pc : BitVec 64} {P : SepProp}
    {post : BitVec 64 → SepProp}
    (h : ReachesWith cfg pc (fun _ => True) P post) :
    Reaches cfg pc P post := by
  unfold ReachesWith at h
  unseal_exec
  rw [ExecAtWith_toU] at h
  unfold X86.Model.ReachesRaw
  refine h.trans (Iris.BI.wand_mono .rfl ?_)
  unfold ExecAtWithRaw X86.Model.ExecAtRaw
  refine Iris.BI.forall_intro fun box => Iris.BI.forall_intro fun tr =>
    Iris.BI.forall_intro fun trackEff => Iris.BI.forall_intro fun eff =>
    Iris.BI.forall_intro fun memCap => Iris.BI.forall_intro fun horizon =>
    Iris.BI.forall_intro fun synced => Iris.BI.forall_intro fun s => ?_
  have hs : Iris.BI.BIBase.Entails (ExecAtWithRaw cfg.prog cfg.onExit cfg.oom cfg.onFault pc (fun _ => True))
      (Iris.BI.BIBase.wand (Iris.BI.BIBase.pure (s.status = .Running ∧ s.rip = pc ∧ True))
        (Iris.BI.BIBase.wand
          (Iris.BI.BIBase.sep (X86.World.StateInterp s)
            (X86.World.StopTraceEffInterp box.val tr trackEff eff memCap horizon synced))
          (Iris.BUpd.bupd (Iris.BI.BIBase.pure
            (X86.Model.SafeRun cfg.prog cfg.onExit cfg.oom cfg.onFault (fun st => ∀ tr', box.val tr' st) s))))) :=
    ((((((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim tr)).trans
      (Iris.BI.forall_elim trackEff)).trans (Iris.BI.forall_elim eff)).trans (Iris.BI.forall_elim memCap)).trans
      (Iris.BI.forall_elim horizon)).trans (Iris.BI.forall_elim synced)).trans (Iris.BI.forall_elim s))
  exact hs.trans (Iris.BI.wand_mono (Iris.BI.pure_elim' fun ⟨hr, hp⟩ => Iris.BI.pure_intro ⟨hr, hp, trivial⟩) .rfl)

namespace ReachesWith

theorem mono_pre {cfg : RunCfg} {pc : BitVec 64} {G : X86.State → Prop}
    {P P' : SepProp} {post : BitVec 64 → SepProp}
    (hP : P ⊢ P') (h : ReachesWith cfg pc G P' post) :
    ReachesWith cfg pc G P post :=
  Entails.trans hP h

theorem mono_post {cfg : RunCfg} {pc : BitVec 64} {G : X86.State → Prop}
    {P : SepProp} {post post' : BitVec 64 → SepProp}
    (hQ : ∀ pc', post pc' ⊢ post' pc') (h : ReachesWith cfg pc G P post) :
    ReachesWith cfg pc G P post' := by
  unfold ReachesWith at h ⊢
  refine sepImp_intro (Entails.trans (sepConj_mono_right _ ?_) (sepImp_elim h))
  exact sepForall_intro fun pc' => Entails.trans (sepForall_elim _ pc')
    (sepImp_intro (Entails.trans (sepConj_mono_right _ (hQ pc')) (sepImp_elim Entails.rfl)))

theorem frame {cfg : RunCfg} {pc : BitVec 64} {G : X86.State → Prop}
    {P : SepProp} {post : BitVec 64 → SepProp} (R : SepProp)
    (h : ReachesWith cfg pc G P post) :
    ReachesWith cfg pc G (P ∗ R) (fun pc' => post pc' ∗ R) := by
  unfold ReachesWith at h ⊢
  refine sepImp_intro ?_
  refine Entails.trans (Q := P ∗ (R ∗ ∀ₛ pc', (post pc' ∗ R) -∗ ExecAt cfg pc'))
    (Entails.of_eq (sepConj_assoc _ _ _)) ?_
  refine Entails.trans (sepConj_mono_right _ ?_) (sepImp_elim h)
  refine sepForall_intro fun pc' => sepImp_intro ?_
  refine Entails.trans (Q := ((∀ₛ pc', (post pc' ∗ R) -∗ ExecAt cfg pc') ∗ (post pc' ∗ R)))
    (Entails.of_eq (by rw [sepConj_comm R, sepConj_assoc, sepConj_comm R])) ?_
  exact Entails.trans (sepConj_mono_left _ (sepForall_elim _ pc')) (sepImp_elim Entails.rfl)

theorem bupd_left {cfg : RunCfg} {pc : BitVec 64} {G : X86.State → Prop}
    {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hupd : P ⊢ |==> Q) (h : ReachesWith cfg pc G Q post) :
    ReachesWith cfg pc G P post := by
  unfold ReachesWith at h ⊢
  refine sepImp_intro ?_
  refine Entails.trans (sepConj_mono_left _ hupd) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  refine Entails.trans (bupd_mono (sepImp_elim h)) ?_
  unseal_exec; rw [ExecAtWith_toU]; exact ExecAtWithRaw.bupd

theorem pure_left {cfg : RunCfg} {pc : BitVec 64} {G : X86.State → Prop}
    {φ : Prop} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : φ → ReachesWith cfg pc G P post) :
    ReachesWith cfg pc G (⌜φ⌝ ∗ P) post :=
  pure_sepConj_elim_left h

theorem exists_left {α : Sort _} {cfg : RunCfg} {pc : BitVec 64} {G : X86.State → Prop}
    {P : α → SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ a, ReachesWith cfg pc G (P a) post) :
    ReachesWith cfg pc G (∃ₛ a, P a) post :=
  sepExists_elim h

theorem or_left {cfg : RunCfg} {pc : BitVec 64} {G : X86.State → Prop}
    {P1 P2 : SepProp} {post : BitVec 64 → SepProp}
    (h1 : ReachesWith cfg pc G P1 post) (h2 : ReachesWith cfg pc G P2 post) :
    ReachesWith cfg pc G (P1 ∨ₛ P2) post :=
  sepOr_elim h1 h2

/-- Materialize `ptsToUninit addr len` into `ptsTo addr .full bs` (`bs.length = len`) inside
    `ReachesWith`, preserving `G`. -/
theorem materialize_uninit {cfg : RunCfg} {pc : BitVec 64} {G : X86.State → Prop}
    {P : SepProp} {post : BitVec 64 → SepProp} (addr : BitVec 64) (len : Nat)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      ReachesWith cfg pc G (ptsTo addr .full bs ∗ P) post) :
    ReachesWith cfg pc G (ptsToUninit addr len ∗ P) post := by
  unfold ReachesWith at h ⊢
  refine sepImp_intro ?_
  let K : SepProp := ∀ₛ pc', post pc' -∗ ExecAt cfg pc'
  have hraw : ∀ bs : List (BitVec 8), bs.length = len →
      Iris.BI.BIBase.Entails
        (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragPtsTo addr (.own 1) bs)) (P ∗ K).toU)
        (ExecAtWithRaw cfg.prog cfg.onExit cfg.oom cfg.onFault pc G) := fun bs hbs => by
    have hb : (ptsTo addr .full bs ∗ (P ∗ K)) ⊢ ExecAtWith cfg pc G :=
      Entails.trans (Entails.of_eq (sepConj_assoc _ _ _).symm) (sepImp_elim (h bs hbs))
    unseal_exec; rw [ExecAtWith_toU] at hb; exact hb
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
  change (ptsToUninit addr len ∗ (P ∗ K)) ⊢ ExecAtWith cfg pc G
  unseal_exec
  rw [ExecAtWith_toU]
  unfold ExecAtWithRaw
  refine Iris.BI.forall_intro fun box => Iris.BI.forall_intro fun tr =>
    Iris.BI.forall_intro fun trackEff => Iris.BI.forall_intro fun eff =>
    Iris.BI.forall_intro fun memCap => Iris.BI.forall_intro fun horizon =>
    Iris.BI.forall_intro fun synced => Iris.BI.forall_intro fun s =>
    Iris.BI.wand_intro (Iris.BI.wand_intro ?_)
  let bs : List (BitVec 8) :=
    List.ofFn fun i : Fin len => s.mem.read8 (addr + BitVec.ofNat 64 i.val)
  have hbs_len : bs.length = len := List.length_ofFn
  refine sep_move_state_frag_left.trans ?_
  refine (Iris.BI.sep_mono_left (ExecAt.state_uninit_to_ptsTo_upd s addr len)).trans ?_
  refine Iris.BIUpdate.frame_right.trans ?_
  refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
  have hcont := hraw bs hbs_len
  unfold ExecAtWithRaw at hcont
  refine sep_move_state_frag_back.trans ?_
  have hs1 := ((((((((hcont.trans (Iris.BI.forall_elim box)).trans (Iris.BI.forall_elim tr)).trans
    (Iris.BI.forall_elim trackEff)).trans (Iris.BI.forall_elim eff)).trans (Iris.BI.forall_elim memCap)).trans
    (Iris.BI.forall_elim horizon)).trans (Iris.BI.forall_elim synced)).trans (Iris.BI.forall_elim s))
  exact (Iris.BI.sep_mono_left (Iris.BI.wand_elim hs1)).trans (Iris.BI.wand_elim .rfl)

/-- Observe `s.cpu = c` from `cpuOwn c` into `G`, keeping `cpuOwn c` intact. -/
theorem observe_cpu {cfg : RunCfg} {pc : BitVec 64} {c : CpuProfile}
    {G : X86.State → Prop} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ReachesWith cfg pc (fun s => G s ∧ s.cpu = c) (cpuOwn c ∗ P) post) :
    ReachesWith cfg pc G (cpuOwn c ∗ P) post := by
  unfold ReachesWith at h ⊢
  refine sepImp_intro (Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_)
  refine ExecAtWith.observe_frag (f := X86.World.fragCpu c) (φ := fun s => s.cpu = c)
    (fun s hrel => X86.World.x86MachineRel_cpu_eq hrel.2.2) ?_
  exact Entails.trans (Entails.of_eq (sepConj_assoc _ _ _).symm) (sepImp_elim h)

/-- Observe `s.mem.canRead` and byte contents from `ptsTo addr q bs` into `G`, keeping
    `ptsTo addr q bs` intact (so its wand can be applied before stepping). -/
theorem observe_ptsTo {cfg : RunCfg} {pc addr : BitVec 64} {q : Dfrac} {bs : List (BitVec 8)}
    {G : X86.State → Prop} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ReachesWith cfg pc
           (fun s => G s ∧ s.mem.canRead addr bs.length = true ∧
             ∀ (i : Nat) (hi : i < bs.length), s.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi)
           (ptsTo addr q bs ∗ P) post) :
    ReachesWith cfg pc G (ptsTo addr q bs ∗ P) post := by
  unfold ReachesWith at h ⊢
  refine sepImp_intro (Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_)
  refine ExecAtWith.observe_frag (f := X86.World.fragPtsTo addr (dfracToIris q) bs)
    (φ := fun s => s.mem.canRead addr bs.length = true ∧
      ∀ (i : Nat) (hi : i < bs.length), s.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi)
    (fun s hrel => by
      obtain ⟨_, hcr, hpt⟩ := X86.Model.ptsTo_bytes_of_rel hrel.2.2
      exact ⟨hcr, fun i hi => (hpt i hi).2.1⟩) ?_
  exact Entails.trans (Entails.of_eq (sepConj_assoc _ _ _).symm) (sepImp_elim h)

/-- Single-step rule under pre-step state guard `G` for deterministic register-only / read-only
    instructions (`mem`, `fsBase`, `gsBase`, `os` unchanged). -/
theorem step_pure_det {cfg : RunCfg} {pc nextPc : BitVec 64} {bs : List (BitVec 8)}
    {inst : Instr} {rb rb' : X86Regs} {G : X86.State → Prop}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb → G s →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧ res.state.mem = s.mem ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = 0#16 ∧ res.undefFlags = RFlagsMask.none)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : isLdmxcsr inst = false := by rfl) :
    ReachesWith cfg pc G (codeAt pc bs ∗ regsOwn rb)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ regsOwn rb') := by
  unfold ReachesWith
  unseal_exec
  rw [ExecAtWith_toU]
  rw [← X86.World.ownFrag_op]
  unfold ExecAtWithRaw
  refine Iris.BI.wand_intro (Iris.BI.forall_intro fun box => Iris.BI.forall_intro fun tr =>
    Iris.BI.forall_intro fun trackEff => Iris.BI.forall_intro fun eff =>
    Iris.BI.forall_intro fun memCap => Iris.BI.forall_intro fun horizon =>
    Iris.BI.forall_intro fun synced => Iris.BI.forall_intro fun s =>
    Iris.BI.wand_intro (Iris.BI.wand_intro ?_))
  refine (Iris.BI.sep_mono (Iris.BI.sep_mono Iris.BI.sep_symm .rfl) .rfl).trans ?_
  refine (Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl).trans ?_
  refine Iris.BI.sep_assoc.mp.trans ?_
  refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono Iris.BI.sep_symm .rfl |>.trans Iris.BI.sep_assoc.mp)).trans ?_
  refine Iris.BI.sep_symm.trans ?_
  refine Iris.BI.sep_assoc.mp.trans ?_
  refine X86.Model.pure_sep_elim_l fun ⟨hrun, hrip, hG⟩ => ?_
  refine (Iris.BI.sep_mono
    (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono
      (Iris.BI.sep_symm.trans (X86.Model.assert_pure_l (X86.World.own_state_frag_agree s (X86.World.fragCodeAt pc bs • X86.World.fragRegs rb)))) .rfl))
    .rfl).trans ?_
  refine (Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl).trans ?_
  refine Iris.BI.sep_assoc.mp.trans ?_
  refine X86.Model.pure_sep_elim_l fun hrel => ?_
  have hcodeRel : X86.World.X86MachineRel s (X86.World.fragCodeAt pc bs) :=
    X86.World.x86MachineRel_mono_left hrel.2.2
  have hrb : X86Regs.ofState s = rb := by
    have h2 := hrel.2.2; rw [Iris.ORA.comm] at h2
    exact (X86.World.x86MachineRel_mono_left h2).1
  have hfetch : cfg.prog.fetchMem s.mem s.rip = some (inst, bs.length) := by
    rw [hrip]; unfold CpuProgram.fetchMem; rw [hext]
    exact X86.Model.codeAt_fetch_of_rel hpos hle15 hdec hcodeRel
  obtain ⟨hst', hrip', hrb', hmem', hfs', hgs', hos', hug', huf'⟩ := heval s hrun hrip hrb hG
  have hnsvc : inst ≠ .syscall := X86.Model.not_syscall_of_running_pure hst'
  have hhi32 : (X86.execInstPure inst bs.length s).undefGprHi32 = 0#16 :=
    X86.Model.execInstPure_undefGprHi32_zero hnoHi32
  intro n x hx
  rcases hx with ⟨x1, x2, hx_eq, hsf, hK⟩
  refine fun k xf hkn hvalid => ⟨x.val, hvalid, ?_⟩
  refine X86.Model.safeRun_of_fetch hrun (hrip ▸ hext) hfetch hnsvc (Or.inl hdet) fun s' hagree => ?_
  rcases hagree with ⟨hagGpr, hagXmm, hagVecHi, _hagKmasks, hagRip, hagFlg, hagMx, hagFs, hagGs, hagMem, hagSt, hagCpu, hagOs⟩
  have hRbEq : X86Regs.ofState s' = rb' :=
    X86Regs.agreeExcept_zero_iff.mp
      ⟨X86.RegFile.agreeExcept_of_agreeExceptMask_zero (by rw [hhi32, hug'] at hagGpr; rw [← hrb']; exact hagGpr),
       by rw [← hrb']; exact hagXmm,
       by rw [huf'] at hagFlg; rw [← hrb']; exact hagFlg,
       by rw [← hrb']; exact hagMx,
       by rw [← hrb']; exact hagVecHi⟩
  have hupd : ∀ frame, X86.World.X86WorldRel s ((X86.World.fragCodeAt pc bs • X86.World.fragRegs rb) • frame) →
      X86.World.X86WorldRel s' (X86.World.fragRegs rb' • frame) := fun frame hfr => by
    rw [← hRbEq]
    exact X86.Model.x86WorldRel_update_regs_only (hagMem.trans hmem') (hagFs.trans hfs')
      (hagGs.trans hgs') (hagOs.trans hos') rfl hfr
      (hagCpu.trans (X86.Model.execInstPure_cpu_eq inst bs.length s))
      (by rw [hagMx]; exact X86.Model.execInstPure_mxcsrCtrl_preserved inst bs.length s ((isLdmxcsr_eq_model inst).symm.trans hnoLdmxcsr))
  have hstep_u :
      Iris.BI.BIBase.Entails
        (Iris.BI.BIBase.sep
          (Iris.BI.BIBase.sep
            (Iris.BI.BIBase.sep (X86.World.StateInterp s) (X86.World.ownFrag (X86.World.fragCodeAt pc bs • X86.World.fragRegs rb)))
            (X86.World.StopTraceEffInterp box.val tr trackEff eff memCap horizon synced))
          (Iris.BI.BIBase.forall fun pc' =>
            Iris.BI.BIBase.wand (Iris.BI.BIBase.sep (Iris.BI.BIBase.pure (pc' = nextPc)) (X86.World.ownFrag (X86.World.fragRegs rb')))
              (X86.Model.ExecAtRaw cfg.prog cfg.onExit cfg.oom cfg.onFault pc')))
        (Iris.BUpd.bupd (Iris.BI.BIBase.pure
          (X86.Model.SafeRun cfg.prog cfg.onExit cfg.oom cfg.onFault (fun st => ∀ tr', box.val tr' st) s'))) := by
    refine (Iris.BI.sep_mono (Iris.BI.sep_mono (X86.World.own_state_frag_update hupd) .rfl) .rfl).trans ?_
    refine (Iris.BI.sep_mono Iris.BIUpdate.frame_right .rfl).trans ?_
    refine Iris.BIUpdate.frame_right.trans ?_
    refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
    have hpost : Iris.BI.BIBase.Entails (X86.World.ownFrag (X86.World.fragRegs rb'))
        (Iris.BI.BIBase.sep (Iris.BI.BIBase.pure (s'.rip = nextPc)) (X86.World.ownFrag (X86.World.fragRegs rb'))) :=
      X86.Model.pure_sep_intro_l (hagRip.trans hrip') .rfl
    refine (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono .rfl hpost) .rfl) (Iris.BI.forall_elim s'.rip)).trans ?_
    refine ((Iris.BI.sep_mono ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp) .rfl).trans
      (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_symm.trans Iris.BI.sep_assoc.mp))).trans ?_
    refine (Iris.BI.sep_mono .rfl (Iris.BI.wand_elim .rfl)).trans ?_
    refine Iris.BI.sep_symm.trans ?_
    refine (Iris.BI.sep_mono
      ((((((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim tr)).trans
        (Iris.BI.forall_elim trackEff)).trans (Iris.BI.forall_elim eff)).trans (Iris.BI.forall_elim memCap)).trans
        (Iris.BI.forall_elim horizon)).trans (Iris.BI.forall_elim synced)).trans (Iris.BI.forall_elim s')) .rfl).trans ?_
    refine (Iris.BI.sep_mono (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl (Iris.BI.pure_intro ⟨hagSt.trans hst', rfl⟩)) |>.trans (Iris.BI.wand_elim .rfl)) .rfl).trans ?_
    exact Iris.BI.wand_elim .rfl
  exact (hstep_u.trans X86.Model.bupd_pure_elim) n x ⟨x1, x2, hx_eq, hsf, hK⟩

/-- Single-step rule under pre-step state guard `G` for deterministic memory-writing instructions
    initializing `ptsToUninit addr bsNew.length` with `bsNew`. -/
theorem step_mem_write_uninit_det {cfg : RunCfg} {pc nextPc addr : BitVec 64}
    {bs : List (BitVec 8)} {inst : Instr} {rb rb' : X86Regs} {bsNew : List (BitVec 8)}
    {G : X86.State → Prop}
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb → G s →
      s.mem.canWrite addr bsNew.length = true →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧
      (∀ a, res.state.mem.perm a = s.mem.perm a) ∧
      (∀ a, res.state.mem.isAnon a = s.mem.isAnon a) ∧
      (∀ (i : Nat) (hi : i < bsNew.length),
        res.state.mem.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
        res.state.mem.read8 (addr + BitVec.ofNat 64 i) = bsNew[i]'hi) ∧
      (∀ a, ¬ (a - addr).toNat < bsNew.length → res.state.mem.cells a = s.mem.cells a) ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = 0#16 ∧ res.undefFlags = RFlagsMask.none)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : isLdmxcsr inst = false := by rfl) :
    ReachesWith cfg pc G (codeAt pc bs ∗ regsOwn rb ∗ ptsToUninit addr bsNew.length)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ regsOwn rb' ∗ ptsTo addr .full bsNew) := by
  unfold ReachesWith
  unseal_exec
  rw [ExecAtWith_toU]
  let fPre : X86.World.X86MachineFrag :=
    (X86.World.fragCodeAt pc bs • X86.World.fragRegs rb) • X86.World.fragPtsToUninit addr bsNew.length
  have hPreEnt :
      Iris.BI.BIBase.Entails
        (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragCodeAt pc bs))
          (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragRegs rb))
            (X86.World.ownFrag (X86.World.fragPtsToUninit addr bsNew.length))))
        (X86.World.ownFrag fPre) := by
    dsimp only [fPre]; rw [X86.World.ownFrag_op, X86.World.ownFrag_op]; exact Iris.BI.sep_assoc.mpr
  refine hPreEnt.trans ?_
  unfold ExecAtWithRaw
  refine Iris.BI.wand_intro (Iris.BI.forall_intro fun box => Iris.BI.forall_intro fun tr =>
    Iris.BI.forall_intro fun trackEff => Iris.BI.forall_intro fun eff =>
    Iris.BI.forall_intro fun memCap => Iris.BI.forall_intro fun horizon =>
    Iris.BI.forall_intro fun synced => Iris.BI.forall_intro fun s =>
    Iris.BI.wand_intro (Iris.BI.wand_intro ?_))
  refine (Iris.BI.sep_mono (Iris.BI.sep_mono Iris.BI.sep_symm .rfl) .rfl).trans ?_
  refine (Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl).trans ?_
  refine Iris.BI.sep_assoc.mp.trans ?_
  refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono Iris.BI.sep_symm .rfl |>.trans Iris.BI.sep_assoc.mp)).trans ?_
  refine Iris.BI.sep_symm.trans ?_
  refine Iris.BI.sep_assoc.mp.trans ?_
  refine X86.Model.pure_sep_elim_l fun ⟨hrun, hrip, hG⟩ => ?_
  refine (Iris.BI.sep_mono
    (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono
      (Iris.BI.sep_symm.trans (X86.Model.assert_pure_l (X86.World.own_state_frag_agree s fPre))) .rfl))
    .rfl).trans ?_
  refine (Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl).trans ?_
  refine Iris.BI.sep_assoc.mp.trans ?_
  refine X86.Model.pure_sep_elim_l fun hrel => ?_
  have hcr : X86.World.X86MachineRel s (X86.World.fragCodeAt pc bs • X86.World.fragRegs rb) :=
    X86.World.x86MachineRel_mono_left hrel.2.2
  have hcodeRel : X86.World.X86MachineRel s (X86.World.fragCodeAt pc bs) :=
    X86.World.x86MachineRel_mono_left hcr
  have hrb : X86Regs.ofState s = rb := by
    have h2 := hcr; rw [Iris.ORA.comm] at h2
    exact (X86.World.x86MachineRel_mono_left h2).1
  have hmemRel : X86.World.X86MachineRel s (X86.World.fragPtsToUninit addr bsNew.length) := by
    have h2 := hrel.2.2; dsimp only [fPre] at h2; rw [Iris.ORA.comm] at h2
    exact X86.World.x86MachineRel_mono_left h2
  have hcw : s.mem.canWrite addr bsNew.length = true :=
    (AtomSep.linuxMemRel_ptsToUninit_canWrite hmemRel.2.2.2.2.2).2
  obtain ⟨hlenNew, hpermRw, hexcl⟩ := X86.Model.memOld_uninit_ok hmemRel
  have hfetch : cfg.prog.fetchMem s.mem s.rip = some (inst, bs.length) := by
    rw [hrip]; unfold CpuProgram.fetchMem; rw [hext]
    exact X86.Model.codeAt_fetch_of_rel hpos hle15 hdec hcodeRel
  obtain ⟨hst', hrip', hrb', hperm', hanon', hwin, hwout, hfs', hgs', hos', hug', huf'⟩ :=
    heval s hrun hrip hrb hG hcw
  have hnsvc : inst ≠ .syscall := X86.Model.not_syscall_of_running_pure hst'
  have hhi32 : (X86.execInstPure inst bs.length s).undefGprHi32 = 0#16 :=
    X86.Model.execInstPure_undefGprHi32_zero hnoHi32
  intro n x hx
  rcases hx with ⟨x1, x2, hx_eq, hsf, hK⟩
  refine fun k xf hkn hvalid => ⟨x.val, hvalid, ?_⟩
  refine X86.Model.safeRun_of_fetch hrun (hrip ▸ hext) hfetch hnsvc (Or.inl hdet) fun s' hagree => ?_
  rcases hagree with ⟨hagGpr, hagXmm, hagVecHi, _hagKmasks, hagRip, hagFlg, hagMx, hagFs, hagGs, hagMem, hagSt, hagCpu, hagOs⟩
  have hRbEq : X86Regs.ofState s' = rb' :=
    X86Regs.agreeExcept_zero_iff.mp
      ⟨X86.RegFile.agreeExcept_of_agreeExceptMask_zero (by rw [hhi32, hug'] at hagGpr; rw [← hrb']; exact hagGpr),
       by rw [← hrb']; exact hagXmm,
       by rw [huf'] at hagFlg; rw [← hrb']; exact hagFlg,
       by rw [← hrb']; exact hagMx,
       by rw [← hrb']; exact hagVecHi⟩
  have hupd : ∀ frame, X86.World.X86WorldRel s (fPre • frame) →
      X86.World.X86WorldRel s' ((X86.World.fragRegs rb' • X86.World.fragPtsTo addr (.own 1) bsNew) • frame) := fun frame hfr => by
    rw [← hRbEq]
    exact X86.Model.x86WorldRel_update_regs_and_mem rfl (fun _ => rfl) rfl hlenNew hexcl hpermRw
      (fun a => by rw [hagMem]; exact hperm' a) (fun a => by rw [hagMem]; exact hanon' a)
      (fun i hi => by rw [hagMem]; exact hwin i hi) (fun a hout => by rw [hagMem]; exact hwout a hout)
      (hagFs.trans hfs') (hagGs.trans hgs') (hagOs.trans hos') hfr
      (hagCpu.trans (X86.Model.execInstPure_cpu_eq inst bs.length s))
      (by rw [hagMx]; exact X86.Model.execInstPure_mxcsrCtrl_preserved inst bs.length s ((isLdmxcsr_eq_model inst).symm.trans hnoLdmxcsr))
  have hstep_u :
      Iris.BI.BIBase.Entails
        (Iris.BI.BIBase.sep
          (Iris.BI.BIBase.sep
            (Iris.BI.BIBase.sep (X86.World.StateInterp s) (X86.World.ownFrag fPre))
            (X86.World.StopTraceEffInterp box.val tr trackEff eff memCap horizon synced))
          (Iris.BI.BIBase.forall fun pc' =>
            Iris.BI.BIBase.wand
              (Iris.BI.BIBase.sep (Iris.BI.BIBase.pure (pc' = nextPc))
                (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragRegs rb'))
                  (X86.World.ownFrag (X86.World.fragPtsTo addr (.own 1) bsNew))))
              (X86.Model.ExecAtRaw cfg.prog cfg.onExit cfg.oom cfg.onFault pc')))
        (Iris.BUpd.bupd (Iris.BI.BIBase.pure
          (X86.Model.SafeRun cfg.prog cfg.onExit cfg.oom cfg.onFault (fun st => ∀ tr', box.val tr' st) s'))) := by
    refine (Iris.BI.sep_mono (Iris.BI.sep_mono (X86.World.own_state_frag_update hupd) .rfl) .rfl).trans ?_
    refine (Iris.BI.sep_mono Iris.BIUpdate.frame_right .rfl).trans ?_
    refine Iris.BIUpdate.frame_right.trans ?_
    refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
    have hpost : Iris.BI.BIBase.Entails
        (X86.World.ownFrag (X86.World.fragRegs rb' • X86.World.fragPtsTo addr (.own 1) bsNew))
        (Iris.BI.BIBase.sep (Iris.BI.BIBase.pure (s'.rip = nextPc))
          (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragRegs rb'))
            (X86.World.ownFrag (X86.World.fragPtsTo addr (.own 1) bsNew)))) := by
      rw [X86.World.ownFrag_op]; exact X86.Model.pure_sep_intro_l (hagRip.trans hrip') .rfl
    refine (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono .rfl hpost) .rfl) (Iris.BI.forall_elim s'.rip)).trans ?_
    refine ((Iris.BI.sep_mono ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp) .rfl).trans
      (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_symm.trans Iris.BI.sep_assoc.mp))).trans ?_
    refine (Iris.BI.sep_mono .rfl (Iris.BI.wand_elim .rfl)).trans ?_
    refine Iris.BI.sep_symm.trans ?_
    refine (Iris.BI.sep_mono
      ((((((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim tr)).trans
        (Iris.BI.forall_elim trackEff)).trans (Iris.BI.forall_elim eff)).trans (Iris.BI.forall_elim memCap)).trans
        (Iris.BI.forall_elim horizon)).trans (Iris.BI.forall_elim synced)).trans (Iris.BI.forall_elim s')) .rfl).trans ?_
    refine (Iris.BI.sep_mono (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl (Iris.BI.pure_intro ⟨hagSt.trans hst', rfl⟩)) |>.trans (Iris.BI.wand_elim .rfl)) .rfl).trans ?_
    exact Iris.BI.wand_elim .rfl
  exact (hstep_u.trans X86.Model.bupd_pure_elim) n x ⟨x1, x2, hx_eq, hsf, hK⟩

private def memWriteSlice (m : X86.Memory) (addr : BitVec 64) (bs : List (BitVec 8)) : X86.Memory :=
  ⟨fun a =>
    if h : (a - addr).toNat < bs.length then
      let pv' := match m.cells a with
        | some (some (p, v), _) => some (p, AsmCore.VmMeta.onWrite v)
        | _ => none
      some (pv', bs[(a - addr).toNat]'h)
    else m.cells a⟩

private theorem memWriteSlice_perm (m : X86.Memory) (addr : BitVec 64) (bs : List (BitVec 8)) (a : BitVec 64) :
    (memWriteSlice m addr bs).perm a = m.perm a := by
  by_cases h : (a - addr).toNat < bs.length
  · simp only [AsmCore.Mem.perm, memWriteSlice, h, ↓reduceDIte]
    cases hcell : m.cells a with
    | none => rfl
    | some c =>
        rcases c with ⟨pv, b⟩
        cases pv with
        | none => rfl
        | some pv' => rfl
  · simp only [AsmCore.Mem.perm, memWriteSlice, h, ↓reduceDIte]

private theorem memWriteSlice_isAnon (m : X86.Memory) (addr : BitVec 64) (bs : List (BitVec 8)) (a : BitVec 64) :
    (memWriteSlice m addr bs).isAnon a = m.isAnon a := by
  by_cases h : (a - addr).toNat < bs.length
  · simp only [AsmCore.Mem.isAnon, memWriteSlice, h, ↓reduceDIte]
    cases hcell : m.cells a with
    | none => rfl
    | some c =>
        rcases c with ⟨pv, b⟩
        cases pv with
        | none => rfl
        | some pv' => rfl
  · simp only [AsmCore.Mem.isAnon, memWriteSlice, h, ↓reduceDIte]

private theorem memWriteSlice_in (m : X86.Memory) (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64) {i : Nat} (hi : i < bs.length) :
    (memWriteSlice m addr bs).isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
    (memWriteSlice m addr bs).read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi := by
  have hsub : ((addr + BitVec.ofNat 64 i) - addr).toNat = i := by
    rw [show (addr + BitVec.ofNat 64 i) - addr = BitVec.ofNat 64 i by bv_omega,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : ((addr + BitVec.ofNat 64 i) - addr).toNat < bs.length := by rw [hsub]; exact hi
  constructor
  · simp only [AsmCore.Mem.isLazyFree, memWriteSlice, hlt, ↓reduceDIte]
    cases hcell : m.cells (addr + BitVec.ofNat 64 i) with
    | none => rfl
    | some c =>
        rcases c with ⟨pv, b⟩
        cases pv with
        | none => rfl
        | some pv' => rfl
  · simp only [AsmCore.Mem.read8, memWriteSlice, hlt, ↓reduceDIte]
    congr 1

private theorem memWriteSlice_out (m : X86.Memory) (addr : BitVec 64) (bs : List (BitVec 8))
    {a : BitVec 64} (hout : ¬ (a - addr).toNat < bs.length) :
    (memWriteSlice m addr bs).cells a = m.cells a := by
  simp only [memWriteSlice, hout, ↓reduceDIte]

private theorem allPerm_add (m : X86.Memory) (p : Option AsmCore.Perm → Bool) (addr : BitVec 64)
    (n1 n2 : Nat) :
    m.allPerm p addr (n1 + n2) = (m.allPerm p addr n1 && m.allPerm p (addr + BitVec.ofNat 64 n1) n2) := by
  induction n1 generalizing addr with
  | zero => simp [AsmCore.Mem.allPerm]
  | succ k ih =>
      rw [Nat.succ_add, AsmCore.Mem.allPerm, AsmCore.Mem.allPerm, ih (addr + 1#64)]
      have hA : (addr + 1#64) + BitVec.ofNat 64 k = addr + BitVec.ofNat 64 (k + 1) := by
        rw [BitVec.ofNat_add]; bv_omega
      rw [hA, Bool.and_assoc]

private theorem allPerm_congr (m1 m2 : X86.Memory) (p : Option AsmCore.Perm → Bool)
    (h : ∀ a, m1.perm a = m2.perm a) (addr : BitVec 64) (n : Nat) :
    m1.allPerm p addr n = m2.allPerm p addr n := by
  induction n generalizing addr with
  | zero => rfl
  | succ k ih => simp only [AsmCore.Mem.allPerm, h, ih]

private theorem canWrite_add_split (m : X86.Memory) (addr : BitVec 64)
    (h1 : m.canWrite addr 16 = true) (h2 : m.canWrite (addr + 16#64) 16 = true) :
    m.canWrite addr 32 = true := by
  change m.allPerm (fun p => p.w && !p.x) addr (16 + 16) = true
  rw [allPerm_add]
  exact Bool.and_eq_true_iff.mpr ⟨h1, h2⟩

/-- Single-step rule under pre-step state guard `G` for deterministic 32-byte (256-bit) memory
    stores whose V4 IR lowers into two sequenced 16-byte stores at `addr` and `addr + 16`. -/
theorem step_mem_write_pair_seq {cfg : RunCfg} {pc nextPc addr : BitVec 64}
    {bs : List (BitVec 8)} {inst : Instr} {rb rb' : X86Regs} {G : X86.State → Prop}
    {bs1 bs2 : List (BitVec 8)} {K : SepProp}
    (hlen1 : bs1.length = 16) (hlen2 : bs2.length = 16)
    (hext : cfg.prog.externAt? pc = none)
    (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length))
    (heval : ∀ s : X86.State,
      s.status = .Running → s.rip = pc → X86Regs.ofState s = rb → G s →
      s.mem.canWrite addr 32 = true →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧
      X86Regs.ofState res.state = rb' ∧
      (∀ a, res.state.mem.perm a = s.mem.perm a) ∧
      (∀ a, res.state.mem.isAnon a = s.mem.isAnon a) ∧
      (∀ (i : Nat) (hi : i < 32),
        res.state.mem.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
        res.state.mem.read8 (addr + BitVec.ofNat 64 i) = (bs1 ++ bs2)[i]'(by rw [List.length_append, hlen1, hlen2]; omega)) ∧
      (∀ a, ¬ (a - addr).toNat < 32 → res.state.mem.cells a = s.mem.cells a) ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧
      res.state.os = s.os ∧ res.undefGpr = 0#16 ∧ res.undefFlags = RFlagsMask.none)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : isLdmxcsr inst = false := by rfl) :
    ReachesWith cfg pc G
      (codeAt pc bs ∗ regsOwn rb ∗ ptsToUninit addr 16 ∗
        (ptsTo addr .full bs1 -∗
          |==> (ptsToUninit (addr + 16#64) 16 ∗ (ptsTo (addr + 16#64) .full bs2 -∗ K))))
      (fun pc' => ⌜pc' = nextPc⌝ ∗ regsOwn rb' ∗ K) := by
  unfold ReachesWith
  unseal_exec
  rw [ExecAtWith_toU]
  let f1 : X86.World.X86MachineFrag :=
    (X86.World.fragCodeAt pc bs • X86.World.fragRegs rb) • X86.World.fragPtsToUninit addr 16
  let W1 : Iris.UPred X86.World.X86WorldUR :=
    Iris.BI.BIBase.wand (X86.World.ownFrag (X86.World.fragPtsTo addr (.own 1) bs1))
      (Iris.BUpd.bupd (Iris.BI.BIBase.sep
        (X86.World.ownFrag (X86.World.fragPtsToUninit (addr + 16#64) 16))
        (Iris.BI.BIBase.wand (X86.World.ownFrag (X86.World.fragPtsTo (addr + 16#64) (.own 1) bs2)) K.toU)))
  unfold ExecAtWithRaw
  refine Iris.BI.wand_intro (Iris.BI.forall_intro fun box => Iris.BI.forall_intro fun tr =>
    Iris.BI.forall_intro fun trackEff => Iris.BI.forall_intro fun eff =>
    Iris.BI.forall_intro fun memCap => Iris.BI.forall_intro fun horizon =>
    Iris.BI.forall_intro fun synced => Iris.BI.forall_intro fun s =>
    Iris.BI.wand_intro (Iris.BI.wand_intro ?_))
  let ST := X86.World.StopTraceEffInterp box.val tr trackEff eff memCap horizon synced
  let PostK := Iris.BI.BIBase.forall fun pc' =>
    Iris.BI.BIBase.wand
      (Iris.BI.BIBase.sep (Iris.BI.BIBase.pure (pc' = nextPc))
        (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragRegs rb')) K.toU))
      (X86.Model.ExecAtRaw cfg.prog cfg.onExit cfg.oom cfg.onFault pc')
  have hGroupPre :
      Iris.BI.BIBase.Entails
        (Iris.BI.BIBase.sep
          (Iris.BI.BIBase.sep
            (Iris.BI.BIBase.sep
              (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragCodeAt pc bs))
                (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragRegs rb))
                  (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragPtsToUninit addr 16)) W1)))
              PostK)
            (Iris.BI.BIBase.pure (s.status = .Running ∧ s.rip = pc ∧ G s)))
          (Iris.BI.BIBase.sep (X86.World.StateInterp s) ST))
        (Iris.BI.BIBase.sep (Iris.BI.BIBase.pure (s.status = .Running ∧ s.rip = pc ∧ G s))
          (Iris.BI.BIBase.sep
            (Iris.BI.BIBase.sep (X86.World.StateInterp s) (X86.World.ownFrag f1))
            (Iris.BI.BIBase.sep W1 (Iris.BI.BIBase.sep PostK ST)))) := by
    have hf1 :
        Iris.BI.BIBase.Entails
          (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragCodeAt pc bs))
            (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragRegs rb))
              (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragPtsToUninit addr 16)) W1)))
          (Iris.BI.BIBase.sep (X86.World.ownFrag f1) W1) := by
      dsimp only [f1]
      rw [X86.World.ownFrag_op, X86.World.ownFrag_op]
      exact Iris.BI.sep_assoc.mpr.trans Iris.BI.sep_assoc.mpr
    refine (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono hf1 .rfl) .rfl) .rfl).trans ?_
    refine (Iris.BI.sep_mono (Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl) .rfl).trans ?_
    refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans ?_
    refine Iris.BI.sep_assoc.mp.trans ?_
    refine Iris.BI.sep_mono_right ?_
    refine Iris.BI.sep_comm.mp.trans ?_
    refine Iris.BI.sep_assoc.mp.trans ?_
    refine (Iris.BI.sep_mono_right (Iris.BI.sep_comm.mp.trans Iris.BI.sep_assoc.mp)).trans ?_
    refine Iris.BI.sep_assoc.mpr.trans ?_
    refine Iris.BI.sep_mono_right ?_
    exact Iris.BI.sep_assoc.mp
  refine hGroupPre.trans ?_
  refine X86.Model.pure_sep_elim_l fun ⟨hrun, hrip, hG⟩ => ?_
  refine (Iris.BI.sep_mono_left (X86.Model.assert_pure_l (X86.World.own_state_frag_agree s f1))).trans ?_
  refine Iris.BI.sep_assoc.mp.trans ?_
  refine X86.Model.pure_sep_elim_l fun hrel1 => ?_
  have hcr : X86.World.X86MachineRel s (X86.World.fragCodeAt pc bs • X86.World.fragRegs rb) :=
    X86.World.x86MachineRel_mono_left hrel1.2.2
  have hcodeRel : X86.World.X86MachineRel s (X86.World.fragCodeAt pc bs) :=
    X86.World.x86MachineRel_mono_left hcr
  have hrb : X86Regs.ofState s = rb := by
    have h2 := hcr; rw [Iris.ORA.comm] at h2
    exact (X86.World.x86MachineRel_mono_left h2).1
  have hmemRel1 : X86.World.X86MachineRel s (X86.World.fragPtsToUninit addr 16) := by
    have h2 := hrel1.2.2; dsimp only [f1] at h2; rw [Iris.ORA.comm] at h2
    exact X86.World.x86MachineRel_mono_left h2
  have hcw1 : s.mem.canWrite addr 16 = true :=
    (AtomSep.linuxMemRel_ptsToUninit_canWrite hmemRel1.2.2.2.2.2).2
  obtain ⟨hlen1_le, hpermRw1, hexcl1⟩ := X86.Model.memOld_uninit_ok (bsNew := bs1) (hlen1 ▸ hmemRel1)
  have hfetch : cfg.prog.fetchMem s.mem s.rip = some (inst, bs.length) := by
    rw [hrip]; unfold CpuProgram.fetchMem; rw [hext]
    exact X86.Model.codeAt_fetch_of_rel hpos hle15 hdec hcodeRel
  -- Ghost intermediate state `sMid`: identical to `s` except `[addr, addr + 16)` holds `bs1`.
  let sMid : X86.State := { s with mem := memWriteSlice s.mem addr bs1 }
  have hupdMid : ∀ frame, X86.World.X86WorldRel s (f1 • frame) →
      X86.World.X86WorldRel sMid ((X86.World.fragRegs rb • X86.World.fragPtsTo addr (.own 1) bs1) • frame) := by
    intro frame hfr
    have hRbMid : X86Regs.ofState sMid = rb := hrb
    have hfr' : X86.World.X86WorldRel s
        (((X86.World.fragCodeAt pc bs • X86.World.fragRegs rb) • X86.World.fragPtsToUninit addr bs1.length) • frame) := by
      rw [hlen1]; exact hfr
    rw [← hRbMid]
    exact X86.Model.x86WorldRel_update_regs_and_mem rfl (fun _ => rfl) rfl hlen1_le hexcl1 hpermRw1
      (memWriteSlice_perm s.mem addr bs1) (memWriteSlice_isAnon s.mem addr bs1)
      (fun i hi => memWriteSlice_in s.mem addr bs1 hlen1_le hi)
      (fun a hout => memWriteSlice_out s.mem addr bs1 hout)
      rfl rfl rfl hfr' rfl
  refine (Iris.BI.sep_mono_left (X86.World.own_state_frag_update hupdMid)).trans ?_
  refine Iris.BIUpdate.frame_right.trans ?_
  refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
  -- Feed `fragPtsTo addr (.own 1) bs1` into `W1` to extract `fragPtsToUninit (addr + 16) 16` + `W2`.
  let W2 : Iris.UPred X86.World.X86WorldUR :=
    Iris.BI.BIBase.wand (X86.World.ownFrag (X86.World.fragPtsTo (addr + 16#64) (.own 1) bs2)) K.toU
  have hApplyW1 :
      Iris.BI.BIBase.Entails
        (Iris.BI.BIBase.sep
          (Iris.BI.BIBase.sep (X86.World.StateInterp sMid)
            (X86.World.ownFrag (X86.World.fragRegs rb • X86.World.fragPtsTo addr (.own 1) bs1)))
          (Iris.BI.BIBase.sep W1 (Iris.BI.BIBase.sep PostK ST)))
        (Iris.BUpd.bupd
          (Iris.BI.BIBase.sep
            (Iris.BI.BIBase.sep (X86.World.StateInterp sMid)
              (X86.World.ownFrag (X86.World.fragRegs rb • X86.World.fragPtsToUninit (addr + 16#64) 16)))
            (Iris.BI.BIBase.sep W2 (Iris.BI.BIBase.sep PostK ST)))) := by
    rw [X86.World.ownFrag_op, X86.World.ownFrag_op]
    have hMove :
        Iris.BI.BIBase.Entails
          (Iris.BI.BIBase.sep
            (Iris.BI.BIBase.sep (X86.World.StateInterp sMid)
              (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragRegs rb))
                (X86.World.ownFrag (X86.World.fragPtsTo addr (.own 1) bs1))))
            (Iris.BI.BIBase.sep W1 (Iris.BI.BIBase.sep PostK ST)))
          (Iris.BI.BIBase.sep
            (Iris.BI.BIBase.sep W1 (X86.World.ownFrag (X86.World.fragPtsTo addr (.own 1) bs1)))
            (Iris.BI.BIBase.sep (Iris.BI.BIBase.sep (X86.World.StateInterp sMid) (X86.World.ownFrag (X86.World.fragRegs rb)))
              (Iris.BI.BIBase.sep PostK ST))) := by
      refine (Iris.BI.sep_mono Iris.BI.sep_assoc.mpr .rfl).trans ?_
      refine Iris.BI.sep_assoc.mp.trans ?_
      refine (Iris.BI.sep_mono_right (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono_left Iris.BI.sep_comm.mp))).trans ?_
      refine Iris.BI.sep_comm.mp.trans ?_
      refine Iris.BI.sep_assoc.mp.trans ?_
      exact Iris.BI.sep_mono_right Iris.BI.sep_comm.mp
    refine hMove.trans ?_
    refine (Iris.BI.sep_mono_left (Iris.BI.wand_elim .rfl)).trans ?_
    refine Iris.BIUpdate.frame_right.trans ?_
    refine Iris.BIUpdate.mono ?_
    refine (Iris.BI.sep_mono Iris.BI.sep_comm.mp .rfl).trans ?_
    refine Iris.BI.sep_assoc.mp.trans ?_
    refine (Iris.BI.sep_mono_right (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono_left (Iris.BI.sep_comm.mp.trans Iris.BI.sep_assoc.mp)))).trans ?_
    refine Iris.BI.sep_assoc.mpr.trans ?_
    refine (Iris.BI.sep_mono_left Iris.BI.sep_comm.mp).trans ?_
    exact Iris.BI.sep_assoc.mp
  refine hApplyW1.trans ?_
  refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
  -- Observe `sMid.mem.canWrite (addr + 16) 16` → `s.mem.canWrite addr 32`.
  let f2 : X86.World.X86MachineFrag :=
    X86.World.fragRegs rb • X86.World.fragPtsToUninit (addr + 16#64) 16
  refine (Iris.BI.sep_mono_left (X86.Model.assert_pure_l (X86.World.own_state_frag_agree sMid f2))).trans ?_
  refine Iris.BI.sep_assoc.mp.trans ?_
  refine X86.Model.pure_sep_elim_l fun hrel2 => ?_
  have hmemRel2 : X86.World.X86MachineRel sMid (X86.World.fragPtsToUninit (addr + 16#64) 16) := by
    have h2 := hrel2.2.2; dsimp only [f2] at h2; rw [Iris.ORA.comm] at h2
    exact X86.World.x86MachineRel_mono_left h2
  have hcw2Mid : sMid.mem.canWrite (addr + 16#64) 16 = true :=
    (AtomSep.linuxMemRel_ptsToUninit_canWrite hmemRel2.2.2.2.2.2).2
  have hcw2 : s.mem.canWrite (addr + 16#64) 16 = true := by
    change s.mem.allPerm (fun p => p.w && !p.x) (addr + 16#64) 16 = true
    rw [← allPerm_congr sMid.mem s.mem (fun p => p.w && !p.x) (memWriteSlice_perm s.mem addr bs1)]
    exact hcw2Mid
  have hcw32 : s.mem.canWrite addr 32 = true := canWrite_add_split s.mem addr hcw1 hcw2
  have hmemRel2' : X86.World.X86MachineRel sMid (X86.World.fragPtsToUninit (addr + 16#64) bs2.length) := by
    rw [hlen2]; exact hmemRel2
  obtain ⟨hlen2_le, hpermRw2, hexcl2⟩ := X86.Model.memOld_uninit_ok (bsNew := bs2) hmemRel2'
  obtain ⟨hst', hrip', hrb', hperm', hanon', hwin, hwout, hfs', hgs', hos', hug', huf'⟩ :=
    heval s hrun hrip hrb hG hcw32
  have hnsvc : inst ≠ .syscall := X86.Model.not_syscall_of_running_pure hst'
  have hhi32 : (X86.execInstPure inst bs.length s).undefGprHi32 = 0#16 :=
    X86.Model.execInstPure_undefGprHi32_zero hnoHi32
  intro n x hx
  rcases hx with ⟨x1, x2, hx_eq, hsf, hRest⟩
  refine fun k xf hkn hvalid => ⟨x.val, hvalid, ?_⟩
  refine X86.Model.safeRun_of_fetch hrun (hrip ▸ hext) hfetch hnsvc (Or.inl hdet) fun s' hagree => ?_
  rcases hagree with ⟨hagGpr, hagXmm, hagVecHi, _hagKmasks, hagRip, hagFlg, hagMx, hagFs, hagGs, hagMem, hagSt, hagCpu, hagOs⟩
  have hRbEq : X86Regs.ofState s' = rb' :=
    X86Regs.agreeExcept_zero_iff.mp
      ⟨X86.RegFile.agreeExcept_of_agreeExceptMask_zero (by rw [hhi32, hug'] at hagGpr; rw [← hrb']; exact hagGpr),
       by rw [← hrb']; exact hagXmm,
       by rw [huf'] at hagFlg; rw [← hrb']; exact hagFlg,
       by rw [← hrb']; exact hagMx,
       by rw [← hrb']; exact hagVecHi⟩
  have hupdFinal : ∀ frame, X86.World.X86WorldRel sMid (f2 • frame) →
      X86.World.X86WorldRel s' ((X86.World.fragRegs rb' • X86.World.fragPtsTo (addr + 16#64) (.own 1) bs2) • frame) := by
    intro frame hfr
    have hfrAssoc : X86.World.X86WorldRel sMid
        ((((Iris.UORA.unit : X86.World.X86MachineFrag) • X86.World.fragRegs rb) • X86.World.fragPtsToUninit (addr + 16#64) bs2.length) • frame) := by
      have heq : (((Iris.UORA.unit : X86.World.X86MachineFrag) • X86.World.fragRegs rb) • X86.World.fragPtsToUninit (addr + 16#64) bs2.length) • frame =
          f2 • frame := by
        dsimp only [f2]; rw [hlen2, Iris.UORA.unit_left_id]
      exact heq ▸ hfr
    rw [← hRbEq]
    refine X86.Model.x86WorldRel_update_regs_and_mem (s := sMid) (s' := s')
      (codeFrag := Iris.UORA.unit) (fMemOld := X86.World.fragPtsToUninit (addr + 16#64) bs2.length)
      rfl (fun _ => rfl) rfl hlen2_le hexcl2 hpermRw2
      (fun a => by dsimp only [sMid]; rw [hagMem, hperm' a, memWriteSlice_perm])
      (fun a => by dsimp only [sMid]; rw [hagMem, hanon' a, memWriteSlice_isAnon])
      (fun i hi => by
        have hi32 : 16 + i < 32 := by omega
        have hAddrEq : (addr + 16#64) + BitVec.ofNat 64 i = addr + BitVec.ofNat 64 (16 + i) := by
          rw [BitVec.ofNat_add, BitVec.add_assoc]
        rw [hagMem, hAddrEq]
        obtain ⟨hlf, hr8⟩ := hwin (16 + i) hi32
        refine ⟨hlf, hr8.trans ?_⟩
        rw [List.getElem_append_right (by omega)]
        congr 1; omega)
      (fun a hout => by
        by_cases hIn1 : (a - addr).toNat < 16
        · have hIdx32 : (a - addr).toNat < 32 := by omega
          have hAeq : addr + BitVec.ofNat 64 (a - addr).toNat = a := by
            rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
          obtain ⟨hlf', hr8'⟩ := hwin (a - addr).toNat hIdx32
          rw [hAeq] at hlf' hr8'
          rw [List.getElem_append_left (by omega)] at hr8'
          have hPermRw : s.mem.perm a = some AsmCore.Perm.rw := hpermRw1 a (by omega)
          have hPermS' : s'.mem.perm a = some AsmCore.Perm.rw := by rw [hagMem, hperm' a]; exact hPermRw
          have hAnonS' : s'.mem.isAnon a = s.mem.isAnon a := by rw [hagMem]; exact hanon' a
          have hLfS' : s'.mem.isLazyFree a = false := by rw [hagMem]; exact hlf'
          have hR8S' : s'.mem.read8 a = bs1[(a - addr).toNat]'(by omega) := by rw [hagMem]; exact hr8'
          dsimp only [sMid, memWriteSlice]
          simp only [show (a - addr).toNat < bs1.length by omega, ↓reduceDIte]
          cases hcs : s.mem.cells a with
          | none => simp [AsmCore.Mem.perm, hcs] at hPermRw
          | some cs =>
              rcases cs with ⟨pvs, bsOld⟩
              cases pvs with
              | none => simp [AsmCore.Mem.perm, hcs] at hPermRw
              | some pvPair =>
                  rcases pvPair with ⟨ps, vs⟩
                  simp only [AsmCore.Mem.perm, hcs] at hPermRw
                  injection hPermRw with hps; subst hps
                  cases hcs' : s'.mem.cells a with
                  | none => simp [AsmCore.Mem.perm, hcs'] at hPermS'
                  | some cs' =>
                      rcases cs' with ⟨pvs', b'⟩
                      cases pvs' with
                      | none => simp [AsmCore.Mem.perm, hcs'] at hPermS'
                      | some pvPair' =>
                          rcases pvPair' with ⟨ps', vs'⟩
                          simp only [AsmCore.Mem.perm, hcs'] at hPermS'
                          injection hPermS' with hps'; subst hps'
                          simp only [AsmCore.Mem.isAnon, hcs', hcs] at hAnonS'
                          simp only [AsmCore.Mem.isLazyFree, hcs'] at hLfS'
                          simp only [AsmCore.Mem.read8, hcs'] at hR8S'
                          have hvsEq : vs' = AsmCore.VmMeta.onWrite vs := by
                            cases vs; cases vs'
                            dsimp only [AsmCore.VmMeta.anon, AsmCore.VmMeta.onWrite] at hAnonS' hLfS' ⊢
                            rw [hLfS', hAnonS']
                          subst hvsEq; subst hR8S'; rfl
        · have hNot32 : ¬ (a - addr).toNat < 32 := by
            intro h32
            apply hout
            have hSub : (a - (addr + 16#64)).toNat = (a - addr).toNat - 16 := by
              bv_omega
            omega
          rw [hagMem, hwout a hNot32]
          dsimp only [sMid]
          exact (memWriteSlice_out s.mem addr bs1 (by omega)).symm)
      (hagFs.trans hfs') (hagGs.trans hgs') (hagOs.trans hos') hfrAssoc
      (hagCpu.trans (X86.Model.execInstPure_cpu_eq inst bs.length s))
      (by rw [hagMx]; exact X86.Model.execInstPure_mxcsrCtrl_preserved inst bs.length s ((isLdmxcsr_eq_model inst).symm.trans hnoLdmxcsr))
  have hstep_u :
      Iris.BI.BIBase.Entails
        (Iris.BI.BIBase.sep
          (Iris.BI.BIBase.sep (X86.World.StateInterp sMid) (X86.World.ownFrag f2))
          (Iris.BI.BIBase.sep W2 (Iris.BI.BIBase.sep PostK ST)))
        (Iris.BUpd.bupd (Iris.BI.BIBase.pure
          (X86.Model.SafeRun cfg.prog cfg.onExit cfg.oom cfg.onFault (fun st => ∀ tr', box.val tr' st) s'))) := by
    refine (Iris.BI.sep_mono_left (X86.World.own_state_frag_update hupdFinal)).trans ?_
    refine Iris.BIUpdate.frame_right.trans ?_
    refine (Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans
    rw [X86.World.ownFrag_op]
    have hApplyW2 :
        Iris.BI.BIBase.Entails
          (Iris.BI.BIBase.sep
            (Iris.BI.BIBase.sep (X86.World.StateInterp s')
              (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragRegs rb'))
                (X86.World.ownFrag (X86.World.fragPtsTo (addr + 16#64) (.own 1) bs2))))
            (Iris.BI.BIBase.sep W2 (Iris.BI.BIBase.sep PostK ST)))
          (Iris.BI.BIBase.sep
            (Iris.BI.BIBase.sep
              (Iris.BI.BIBase.sep (X86.World.StateInterp s')
                (Iris.BI.BIBase.sep (Iris.BI.BIBase.pure (s'.rip = nextPc))
                  (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragRegs rb')) K.toU)))
              ST)
            PostK) := by
      have h1 :
          Iris.BI.BIBase.Entails
            (Iris.BI.BIBase.sep
              (Iris.BI.BIBase.sep (X86.World.StateInterp s')
                (Iris.BI.BIBase.sep (X86.World.ownFrag (X86.World.fragRegs rb'))
                  (X86.World.ownFrag (X86.World.fragPtsTo (addr + 16#64) (.own 1) bs2))))
              (Iris.BI.BIBase.sep W2 (Iris.BI.BIBase.sep PostK ST)))
            (Iris.BI.BIBase.sep
              (Iris.BI.BIBase.sep W2 (X86.World.ownFrag (X86.World.fragPtsTo (addr + 16#64) (.own 1) bs2)))
              (Iris.BI.BIBase.sep
                (Iris.BI.BIBase.sep (X86.World.StateInterp s') (X86.World.ownFrag (X86.World.fragRegs rb')))
                (Iris.BI.BIBase.sep PostK ST))) := by
        refine (Iris.BI.sep_mono Iris.BI.sep_assoc.mpr .rfl).trans ?_
        refine Iris.BI.sep_assoc.mp.trans ?_
        refine (Iris.BI.sep_mono_right (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono_left Iris.BI.sep_comm.mp))).trans ?_
        refine Iris.BI.sep_comm.mp.trans ?_
        refine Iris.BI.sep_assoc.mp.trans ?_
        exact Iris.BI.sep_mono_right Iris.BI.sep_comm.mp
      refine h1.trans ?_
      refine (Iris.BI.sep_mono_left (Iris.BI.wand_elim .rfl)).trans ?_
      refine Iris.BI.sep_comm.mp.trans ?_
      refine (Iris.BI.sep_mono_left (Iris.BI.sep_mono_right Iris.BI.sep_comm.mp)).trans ?_
      refine (Iris.BI.sep_mono_left Iris.BI.sep_assoc.mpr).trans ?_
      refine Iris.BI.sep_assoc.mp.trans ?_
      refine (Iris.BI.sep_mono_right Iris.BI.sep_comm.mp).trans ?_
      refine Iris.BI.sep_assoc.mpr.trans ?_
      refine Iris.BI.sep_mono_left ?_
      refine (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono_right Iris.BI.sep_comm.mp) |>.trans Iris.BI.sep_assoc.mpr).trans ?_
      refine Iris.BI.sep_mono_left ?_
      refine Iris.BI.sep_assoc.mp.trans ?_
      exact Iris.BI.sep_mono_right (X86.Model.pure_sep_intro_l (hagRip.trans hrip') .rfl)
    refine hApplyW2.trans ?_
    refine (Iris.BI.sep_mono .rfl (Iris.BI.forall_elim s'.rip)).trans ?_
    refine ((Iris.BI.sep_mono ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp) .rfl).trans
      (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_symm.trans Iris.BI.sep_assoc.mp))).trans ?_
    refine (Iris.BI.sep_mono .rfl (Iris.BI.wand_elim .rfl)).trans ?_
    refine Iris.BI.sep_symm.trans ?_
    refine (Iris.BI.sep_mono
      ((((((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim tr)).trans
        (Iris.BI.forall_elim trackEff)).trans (Iris.BI.forall_elim eff)).trans (Iris.BI.forall_elim memCap)).trans
        (Iris.BI.forall_elim horizon)).trans (Iris.BI.forall_elim synced)).trans (Iris.BI.forall_elim s')) .rfl).trans ?_
    refine (Iris.BI.sep_mono (Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl (Iris.BI.pure_intro ⟨hagSt.trans hst', rfl⟩)) |>.trans (Iris.BI.wand_elim .rfl)) .rfl).trans ?_
    exact Iris.BI.wand_elim .rfl
  exact (hstep_u.trans X86.Model.bupd_pure_elim) n x ⟨x1, x2, hx_eq, hsf, hRest⟩

end ReachesWith

end X86
