/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KEOK` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`kiQueryOkClampedE` in exported signatures)
public import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExprNqAnd
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi

/-!
# `KEOK` for `kiQueryOkClampedE` on `.roQuery` queries (`HaltedKindKiQueryOkKEOKRo`)

Untrusted, proofs only (`Computational/Proofs/`). For structural (op-free) `σE`/`kqE` and a
precondition forcing the key-independence query to decode to `.roQuery _`, the `kiQueryOk`
subprogram is `KEOK` at every budget: the guard/selector skeleton is op-free and all
initiate/accept/corrupt arms are vacuous (their selectors evaluate to `none`).
-/

public section
set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Expr Ops Sig Ty Var atomicE2EOps atomicPureOps atomicSig)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy sessHTy kiQueryOkClampedE)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW exprFitsW)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (pureifyExpr)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExprNqAnd (KEOK.and KEOK.not KEOK.vacuous)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp)

/-! ## Structural (op-free, constant-free) expressions -/

section Struct

variable {S₀ : Sig} {O : Ops S₀}

/-- Structural expressions: built from variables, `unit`/`bool`/`none`, projections, injections,
pairs, `not`/`and`, `ite`, `letE`, `caseOpt`, `caseSum` only (no ops, no numerals, no loops). -/
@[expose] def isStruct : {Γ : List (Ty S₀)} → {t : Ty S₀} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none => true
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a => isStruct a
  | _, _, .and a b | _, _, .pair a b | _, _, .letE a b => isStruct a && isStruct b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c =>
      isStruct a && isStruct b && isStruct c
  | _, _, _ => false

theorem isStruct_noOps : ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t),
    isStruct e = true → ExprOps (fun _ => False) e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | none => intro _; trivial
  | not a iha | fst a iha | snd a iha | inl a iha | inr a iha | some a iha =>
      intro h; exact iha h
  | and a b iha ihb | pair a b iha ihb | letE a b iha ihb =>
      intro h; simp only [isStruct, Bool.and_eq_true] at h; exact ⟨iha h.1, ihb h.2⟩
  | ite a b c iha ihb ihc | caseOpt a b c iha ihb ihc | caseSum a b c iha ihb ihc =>
      intro h; simp only [isStruct, Bool.and_eq_true] at h
      exact ⟨iha h.1.1, ihb h.1.2, ihc h.2⟩
  | _ => intro h; simp [isStruct] at h

theorem isStruct_fits (w : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ),
    isStruct e = true → exprFitsW w enc e ρ := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | none => intro _ _; trivial
  | not a iha | fst a iha | snd a iha | inl a iha | inr a iha | some a iha =>
      intro ρ h; exact iha ρ h
  | and a b iha ihb | pair a b iha ihb =>
      intro ρ h; simp only [isStruct, Bool.and_eq_true] at h; exact ⟨iha ρ h.1, ihb ρ h.2⟩
  | letE a b iha ihb =>
      intro ρ h; simp only [isStruct, Bool.and_eq_true] at h; exact ⟨iha ρ h.1, ihb _ h.2⟩
  | ite a b c iha ihb ihc =>
      intro ρ h; simp only [isStruct, Bool.and_eq_true] at h
      refine ⟨iha ρ h.1.1, ?_⟩
      split
      · exact ihb ρ h.1.2
      · exact ihc ρ h.2
  | caseOpt a b c iha ihb ihc =>
      intro ρ h; simp only [isStruct, Bool.and_eq_true] at h
      refine ⟨iha ρ h.1.1, ?_⟩
      split
      · exact ihb ρ h.1.2
      · exact ihc _ h.2
  | caseSum a b c iha ihb ihc =>
      intro ρ h; simp only [isStruct, Bool.and_eq_true] at h
      refine ⟨iha ρ h.1.1, ?_⟩
      split
      · exact ihb _ h.1.2
      · exact ihc _ h.2
  | _ => intro _ h; simp [isStruct] at h

end Struct

section Rules

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

local notation "AE" => Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)

/-- A structural expression is `KEOK` at any budget (zero dynamic work, trivially fits). -/
theorem KEOK.struct {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (e : AE Γ t) (h : isStruct e = true) {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (hq : ∀ ρ, P ρ → Q ρ (e.eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e Q B := by
  have h0 := isStruct_noOps e h
  have hpure : ExprOps IsPureE2EOp e :=
    Computational.Proofs.WordRAM.Compile.CompCompileOpsOn.ExprOps.mono
      (fun _ hf => hf.elim) e h0
  refine KEOK.pure e hpure (fun ρ _ _ => ?_) (fun ρ hp _ => hq ρ hp) (fun ρ _ _ => ?_)
  · rw [Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi.exprFitsW_pureifyExpr]
    exact isStruct_fits w _ e ρ h
  · rw [Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi.exprWork_eq_zero_of_noOps _ _ ρ
      (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi.exprOps_noOps_pureifyExpr _ hpure h0)]
    exact Nat.zero_le B

theorem KEOK.mono {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {e : AE Γ t} {Q : Env Γ → t.denote → Prop} {B B' : ℕ}
    (h : KEOK S ℓ w cap MP hWin qc Q_dom P e Q B) (hB : B ≤ B') :
    KEOK S ℓ w cap MP hWin qc Q_dom P e Q B' :=
  Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase.KindOK.conseq h
    (fun _ h => h) (fun _ _ _ h => h) hB

theorem KEOK.letEq {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {ea : AE Γ a} {eb : AE (a :: Γ) b} {Qb : Env Γ → b.denote → Prop}
    {Ba Bb : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P ea (fun ρ x => x = ea.eval ρ) Ba)
    (hb : KEOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ' => P (envTl ρ') ∧ envHd ρ' = ea.eval (envTl ρ')) eb
      (fun ρ' y => Qb (envTl ρ') y) Bb) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.letE ea eb) Qb (Ba + Bb) :=
  Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.KEOK.letE ha hb

theorem KEOK.caseOptEq {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {ee : AE Γ (.opt a)} {en : AE Γ t} {es : AE (a :: Γ) t}
    {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    (he : KEOK S ℓ w cap MP hWin qc Q_dom P ee (fun ρ x => x = ee.eval ρ) Be)
    (hn : KEOK S ℓ w cap MP hWin qc Q_dom (fun ρ => P ρ ∧ none = ee.eval ρ) en Q Bbody)
    (hs : KEOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ' => P (envTl ρ') ∧ some (envHd ρ') = ee.eval (envTl ρ')) es
      (fun ρ' y => Q (envTl ρ') y) Bbody) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.caseOpt ee en es) Q (Be + Bbody) :=
  Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.KEOK.caseOpt he hn hs

theorem KEOK.iteEq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {ec : AE Γ .bool} {ea eb : AE Γ t}
    (hq : Computational.Proofs.ReductionDsl.OpQuery.qFree
      (Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt
        (_root_.SignalPqxdh.keyIndSpec S) MP) (.ite ec ea eb) = false)
    {Q : Env Γ → t.denote → Prop} {Bc Bbody : ℕ}
    (hc : KEOK S ℓ w cap MP hWin qc Q_dom P ec (fun ρ x => x = ec.eval ρ) Bc)
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom (fun ρ => P ρ ∧ true = ec.eval ρ) ea Q Bbody)
    (hb : KEOK S ℓ w cap MP hWin qc Q_dom (fun ρ => P ρ ∧ false = ec.eval ρ) eb Q Bbody) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.ite ec ea eb) Q (Bc + Bbody) :=
  Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.KEOK.ite_nq hq hc ha hb

end Rules

macro "kstruct" : tactic => `(tactic| (refine KEOK.struct _ ?_ ?_ <;>
  first | rfl | (intros; rfl) | (intros; trivial) | simp only [isStruct, Bool.and_self, *]))
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (liftE2EExpr)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (v Ext eLet eCaseOpt optMapE)
open Computational.Proofs.E2E.Dsl.E2EStateRepr (kqR1 kqR2 kqR3 kqR4 kqR5 kqR6 kqR7 kqR8 kqR9
  kqR10 kqAsTestSession? kqAsRevealDhSecrets? kqAsInitiateOPK? kqAsInitiateNoOPK?
  kqAsAcceptOPK? kqAsAcceptNoOPK? kqAsCorruptIK? kqAcceptHdr? sumRight? optSumLeft?
  optSumRight?)

private theorem val_of_roQuery {S : Setup} {ℓ : ℕ} {Pt : Type}
    (x : (_root_.ReductionDsl.keyIndQT (ℓ := ℓ) (Pt := Pt) S).denote) {m}
    (h : _root_.ReductionDsl.keyIndQdec (ℓ := ℓ) (Pt := Pt) x = .roQuery m) :
    x = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl m))))))))) := by
  rcases x with _ | _ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ |
    _ | _ | ⟨⟩ | _ | _ | _ | ⟨_, _⟩
  all_goals first
    | (simp only [_root_.ReductionDsl.keyIndQdec, SignalPqxdh.KeyIndQuery.roQuery.injEq] at h
       subst h; rfl)
    | (simp [_root_.ReductionDsl.keyIndQdec] at h)

macro "kro_simp" hx:ident hs:ident : tactic => `(tactic| (simp [kqAcceptHdr?, eLet, eCaseOpt, optMapE, v, Ext.wk,
    kqAsInitiateOPK?, kqAsInitiateNoOPK?, kqAsCorruptIK?,
    kqAsAcceptOPK?, kqAsAcceptNoOPK?, kqR7, kqR6, kqR5, kqR4, kqR3, kqR2, kqR1, optSumLeft?,
    optSumRight?, sumRight?, liftE2EExpr, Expr.renameM, Expr.eval, $hx:ident] at $hs:ident <;> (exact absurd (Eq.trans $hs (show _ = none from rfl)) (Option.some_ne_none _))))

/-- **`kiQueryOk` on `.roQuery` is `KEOK` at any budget.** -/
theorem kiQueryOk_kindOK_ro {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    (b : QueryBudget) (qStart : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (drvTy S ℓ Pt))
    (kqE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (_root_.ReductionDsl.keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (hσ : isStruct σE = true) (hk : isStruct kqE = true)
    {P : Env Γ → Prop} (B : ℕ)
    (hro : ∀ ρ, P ρ → ∃ m, _root_.ReductionDsl.keyIndQdec (ℓ := ℓ) (Pt := Pt) (kqE.eval ρ) =
      .roQuery m) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (kiQueryOkClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) b qStart σE kqE)
      (fun _ _ => True) B := by
  refine KEOK.mono (KEOK.letEq (Ba := 0) (Bb := 0) ?arg ?body) (Nat.zero_le _)
  case arg => kstruct
  refine KEOK.letEq (S := S) (Pt := Pt) (hWin := hWin) (Ba := 0) (Bb := 0) ?arg2 ?body2
  case arg2 => kstruct
  refine KEOK.and (S := S) (Pt := Pt) (hWin := hWin) (Ba := 0) (Bb := 0)
    (Qa := fun _ _ => True) (Qb := fun _ _ => True) ?L ?R ?hQ
  case hQ => intros; trivial
  case L =>
    refine KEOK.letEq (S := S) (Pt := Pt) (hWin := hWin) (Ba := 0) (Bb := 0) ?arg3 ?body3
    case arg3 => kstruct
    refine KEOK.iteEq (S := S) (Pt := Pt) (hWin := hWin) (Bc := 0) (Bbody := 0) ?hq ?g ?t ?f
    case hq => rfl
    case g => kstruct
    case t => kstruct
    refine KEOK.caseOptEq (S := S) (Pt := Pt) (hWin := hWin) (Be := 0) (Bbody := 0) ?e1 ?n1 ?s1
    case e1 => kstruct
    case s1 => (
      refine KEOK.vacuous _ _ _ (fun ρ' h => ?_)
      rcases ρ' with _ | ⟨u, _ | ⟨dq, _ | ⟨p, _ | ⟨x, ρ⟩⟩⟩⟩
      simp only [Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envHd_cons, Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envTl_cons] at h
      obtain ⟨⟨⟨⟨⟨hP, h1⟩, h2⟩, h3⟩, -⟩, hs⟩ := h
      obtain ⟨m, hm⟩ := hro _ hP
      subst h3; subst h2; subst h1
      have hx := val_of_roQuery _ hm
      kro_simp hx hs)
    refine KEOK.caseOptEq (S := S) (Pt := Pt) (hWin := hWin) (Be := 0) (Bbody := 0) ?e2 ?n2 ?s2
    case e2 => kstruct
    case s2 => (
      refine KEOK.vacuous _ _ _ (fun ρ' h => ?_)
      rcases ρ' with _ | ⟨u, _ | ⟨dq, _ | ⟨p, _ | ⟨x, ρ⟩⟩⟩⟩
      simp only [Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envHd_cons, Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envTl_cons] at h
      obtain ⟨⟨⟨⟨⟨⟨hP, h1⟩, h2⟩, h3⟩, -⟩, -⟩, hs⟩ := h
      obtain ⟨m, hm⟩ := hro _ hP
      subst h3; subst h2; subst h1
      have hx := val_of_roQuery _ hm
      kro_simp hx hs)
    refine KEOK.caseOptEq (S := S) (Pt := Pt) (hWin := hWin) (Be := 0) (Bbody := 0) ?e3 ?n3 ?s3
    case e3 => kstruct
    case n3 => kstruct
    case s3 => (
      refine KEOK.vacuous _ _ _ (fun ρ' h => ?_)
      rcases ρ' with _ | ⟨u, _ | ⟨dq, _ | ⟨p, _ | ⟨x, ρ⟩⟩⟩⟩
      simp only [Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envHd_cons, Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envTl_cons] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨hP, h1⟩, h2⟩, h3⟩, -⟩, -⟩, -⟩, hs⟩ := h
      obtain ⟨m, hm⟩ := hro _ hP
      subst h3; subst h2; subst h1
      have hx := val_of_roQuery _ hm
      kro_simp hx hs)
  case R =>
    refine KEOK.caseOptEq (S := S) (Pt := Pt) (hWin := hWin) (Be := 0) (Bbody := 0) ?e4 ?n4 ?s4
    case e4 => kstruct
    case n4 =>
      refine KEOK.caseOptEq (S := S) (Pt := Pt) (hWin := hWin) (Be := 0) (Bbody := 0) ?e5 ?n5 ?s5
      case e5 => kstruct
      case n5 => kstruct
      case s5 => (
        refine KEOK.vacuous _ _ _ (fun ρ' h => ?_)
        rcases ρ' with _ | ⟨u, _ | ⟨p, _ | ⟨x, ρ⟩⟩⟩
        simp only [Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envHd_cons, Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envTl_cons] at h
        obtain ⟨⟨⟨⟨hP, h1⟩, h2⟩, -⟩, hs⟩ := h
        obtain ⟨m, hm⟩ := hro _ hP
        subst h2; subst h1
        have hx := val_of_roQuery _ hm
        kro_simp hx hs)
    case s4 => (
      refine KEOK.vacuous _ _ _ (fun ρ' h => ?_)
      rcases ρ' with _ | ⟨u, _ | ⟨p, _ | ⟨x, ρ⟩⟩⟩
      simp only [Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envHd_cons, Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envTl_cons] at h
      obtain ⟨⟨⟨hP, h1⟩, h2⟩, hs⟩ := h
      obtain ⟨m, hm⟩ := hro _ hP
      subst h2; subst h1
      have hx := val_of_roQuery _ hm
      kro_simp hx hs)

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo
