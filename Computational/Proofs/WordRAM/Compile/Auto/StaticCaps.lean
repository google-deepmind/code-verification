/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`PCCaps`, `ExtW`, `ExtWC`, `ExtL`, `ExtLC` in statements)
public import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble
-- proof-setup: allow-public-import (`CompOps`, `ExprOps`, `RedOps` in statements)
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
-- proof-setup: allow-public-import (`QueriesIn` in statements)
public import Computational.Proofs.WordRAM.Compile.CompCompileOn
-- proof-setup: allow-public-import (`reSampC` in statements)
public import Computational.Proofs.WordRAM.Compile.ReSamp
-- proof-setup: allow-public-import (`liftC`, `qFree` in statements)
public import Computational.Proofs.ReductionDsl.OpQuery
-- proof-setup: allow-public-import (`Comp.inlR`, `RestT` in statements)
public import Computational.Proofs.ReductionDsl.OpQueryRest
-- proof-setup: allow-public-import (`advQuerySitesAux`, `advHaltSitesAux` in statements)
public import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Spec

/-!
# Generic Static Caps, Structural Preservation, & Advice-Site Bounds (`Compile/Auto/StaticCaps`)

Untrusted, proof-only, `std3`-axiom-clean, generic over any Reduction-DSL program and compiled
Word-RAM transducer.

Covers:
1. **§1. Structural predicates & pipeline preservation**:
   * Canonical `SimpleComp` (branch/bind/ret/query-only fragment) and `NoSamples` (sample-free
     fragment), with `exprOps_and`, `compOps_and`, `redOps_and`, `compFitsW_gsupp_valFitsW_simple`,
     and preservation across `reSampC`, `liftC`, and `Comp.inlR`.
2. **§2. Static instruction length, `ramProgramBits`, & `descBits` analyzer**:
   * `compilePhase_ramProgramBits_le`, `compileRed_descBits_and_instrBits_le`, and
     `compilePhase_length_le_nodes` wrapping `CodeSizeComp` + `CodeSizeAssemble` for arbitrary
     word-width cap `N` and per-node overhead `C`.
3. **§3. `(advQuerySitesAux, advHaltSitesAux)` static site-count & monotonicity library**:
   * Length bounds (`≤ xs.length`), PC range bounds (`pc ≤ s.1 < pc + xs.length`), strict
     `List.Pairwise (· < ·)` monotonicity on site PCs, `Nodup`, and 1-line index uniqueness
     (`advQuerySitesAux_index_eq_of_fst_eq`, `advHaltSitesAux_index_eq_of_fst_eq`) shared across
     CLI, Composition, PQXDH, and Session linkers.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Auto.StaticCaps

open OracleSpec
open _root_.MainSecurity (RAMInstr RAMProgram OracleRAMTransducer ramInstrBits ramProgramBits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface GameCodec CostedReduction bits)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR OpQTbl RestQ SampQTbl TEmbed guardQ
  liftC liftE qFree withOpQ)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW compSize gsupp
  numRegs wireEval)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes compNodes_le wideBits wideSum
  wideSum_append wideSum_cons)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (PCCaps compilePhase_caps)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (ExtL ExtW)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtLC ExtWC compLen_le_nodes
  compileComp_genW)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode RedCode compilePhase compilePhase_length
  compileRed phaseProg ramProgramBits_le_caps)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Compile.Transducer (mkTransducer)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advHaltSitesAux advQuerySitesAux)

/-! ## §1. Structural Predicates (`SimpleComp`, `NoSamples`, `CompOps`) & Pipeline Preservation -/

section Structural

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Loop-free and sample-free computation fragment (`ret`, `query`, `bind`, `ite`, `caseOpt`,
`caseSum`). -/
@[expose] def SimpleComp : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Prop
  | _, _, .ret _ => True
  | _, _, .query _ _ => True
  | _, _, .bind c k => SimpleComp c ∧ SimpleComp k
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d =>
      SimpleComp c ∧ SimpleComp d
  | _, _, .sample _ _ | _, _, .iter _ _ _ | _, _, .findM _ _ _ | _, _, .anyM _ _ _
  | _, _, .mapM _ _ _ | _, _, .consumeFirstM _ _ _ _ | _, _, .foldM _ _ _ _ => False

/-- Sample-free computation fragment (no `.sample` nodes anywhere in the AST). -/
@[expose] def NoSamples : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Prop
  | _, _, .ret _ => True
  | _, _, .query _ _ => True
  | _, _, .sample _ _ => False
  | _, _, .bind c k => NoSamples c ∧ NoSamples k
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d =>
      NoSamples c ∧ NoSamples d
  | _, _, .iter _ _ body | _, _, .findM _ _ body | _, _, .anyM _ _ body
  | _, _, .mapM _ _ body | _, _, .consumeFirstM _ _ body _ | _, _, .foldM _ _ _ body =>
      NoSamples body

theorem SimpleComp.toNoSamples :
    ∀ {Γ : List (Ty S)} {t : Ty S} {c : Comp O I Γ t}, SimpleComp c → NoSamples c
  | _, _, .ret _, _ | _, _, .query _ _, _ => trivial
  | _, _, .bind _ _, h | _, _, .ite _ _ _, h
  | _, _, .caseOpt _ _ _, h | _, _, .caseSum _ _ _, h =>
      ⟨SimpleComp.toNoSamples h.1, SimpleComp.toNoSamples h.2⟩
  | _, _, .sample _ _, h | _, _, .iter _ _ _, h | _, _, .findM _ _ _, h
  | _, _, .anyM _ _ _, h | _, _, .mapM _ _ _, h | _, _, .consumeFirstM _ _ _ _, h
  | _, _, .foldM _ _ _ _, h => nomatch h

/-- Pointwise conjunction of `ExprOps`. -/
theorem exprOps_and {P Q : O.Op → Prop} {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t}
    (h1 : ExprOps P e) (h2 : ExprOps Q e) : ExprOps (fun o => P o ∧ Q o) e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op _ _ ih => exact ⟨⟨h1.1, h2.1⟩, ih h1.2 h2.2⟩
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih h1 h2
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2
  | letE _ _ ih1 ih2 => exact ⟨ih1 h1.1 h2.1, ih2 h1.2 h2.2⟩
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
      exact ⟨ih1 h1.1 h2.1, ih2 h1.2.1 h2.2.1, ih3 h1.2.2 h2.2.2⟩

/-- Pointwise conjunction of `CompOps`. -/
theorem compOps_and {P Q : O.Op → Prop} {Γ : List (Ty S)} {t : Ty S} {c : Comp O I Γ t}
    (h1 : CompOps P c) (h2 : CompOps Q c) : CompOps (fun o => P o ∧ Q o) c := by
  induction c with
  | ret _ | sample _ _ | query _ _ => exact exprOps_and h1 h2
  | bind _ _ ih1 ih2 => exact ⟨ih1 h1.1 h2.1, ih2 h1.2 h2.2⟩
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      exact ⟨exprOps_and h1.1 h2.1, ih1 h1.2.1 h2.2.1, ih2 h1.2.2 h2.2.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
      exact ⟨exprOps_and h1.1 h2.1, ih h1.2 h2.2⟩
  | consumeFirstM _ _ _ _ ih =>
      exact ⟨exprOps_and h1.1 h2.1, ih h1.2.1 h2.2.1, exprOps_and h1.2.2 h2.2.2⟩
  | foldM _ _ _ _ ih =>
      exact ⟨exprOps_and h1.1 h2.1, exprOps_and h1.2.1 h2.2.1, ih h1.2.2 h2.2.2⟩

/-- Pointwise conjunction of `RedOps`. -/
theorem redOps_and {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} {R : CostedReduction O I G Cd rIn aIn aOut out}
    {P Q : O.Op → Prop} (h1 : RedOps P R) (h2 : RedOps Q R) :
    RedOps (fun o => P o ∧ Q o) R :=
  ⟨compOps_and h1.1 h2.1, compOps_and h1.2.1 h2.2.1, compOps_and h1.2.2 h2.2.2⟩

/-- For any `SimpleComp`, `compFitsW` + `EnvFitsW` directly yields `ValFitsW` on `gsupp`. -/
theorem compFitsW_gsupp_valFitsW_simple {w : Nat}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), SimpleComp c → ∀ (ρ : Env Γ),
      EnvFitsW w enc ρ → compFitsW w enc A c ρ →
      ∀ y ∈ gsupp I A (wireEval c ρ), ValFitsW w enc t y
  | _, _, .ret e, _, ρ, hρ, hF, _, hy => by
      cases mem_gsupp_pure hy
      exact exprFitsW_val w enc e ρ hρ hF
  | _, _, .query g e, _, ρ, _, hF, y, hy =>
      hF.2 y (gsupp_query_inr_subset A g (e.eval ρ) hy)
  | _, _, .bind c k, hc, ρ, hρ, hF, y, hy => by
      obtain ⟨x, hx, hyk⟩ := mem_gsupp_bind hy
      obtain ⟨hxV, hkF⟩ := hF.2 x hx
      exact compFitsW_gsupp_valFitsW_simple k hc.2 (.cons x ρ) ⟨hxV, hρ⟩ hkF y hyk
  | _, _, .ite b c d, hc, ρ, hρ, hF, y, hy => by
      dsimp only [wireEval] at hy
      dsimp only [compFitsW] at hF
      split at hy
      · next hbt =>
          rw [ite_eq_left hbt] at hF
          exact compFitsW_gsupp_valFitsW_simple c hc.1 ρ hρ hF.2 y hy
      · next hbf =>
          rw [ite_eq_right hbf] at hF
          exact compFitsW_gsupp_valFitsW_simple d hc.2 ρ hρ hF.2 y hy
  | _, _, .caseOpt e n s, hc, ρ, hρ, hF, y, hy => by
      have heV := exprFitsW_val w enc e ρ hρ hF.1
      have h2 := hF.2
      dsimp only [wireEval] at hy
      cases he : e.eval ρ with
      | none =>
          rw [he] at h2 hy
          exact compFitsW_gsupp_valFitsW_simple n hc.1 ρ hρ h2 y hy
      | some x =>
          rw [he] at heV h2 hy
          exact compFitsW_gsupp_valFitsW_simple s hc.2 (.cons x ρ) ⟨heV, hρ⟩ h2 y hy
  | _, _, .caseSum e l r, hc, ρ, hρ, hF, y, hy => by
      have heV := exprFitsW_val w enc e ρ hρ hF.1
      have h2 := hF.2
      dsimp only [wireEval] at hy
      cases he : e.eval ρ with
      | inl x =>
          rw [he] at heV h2 hy
          exact compFitsW_gsupp_valFitsW_simple l hc.1 (.cons x ρ) ⟨heV, hρ⟩ h2 y hy
      | inr x =>
          rw [he] at heV h2 hy
          exact compFitsW_gsupp_valFitsW_simple r hc.2 (.cons x ρ) ⟨heV, hρ⟩ h2 y hy
  | _, _, .sample _ _, hc, _, _, _, _, _ | _, _, .iter _ _ _, hc, _, _, _, _, _
  | _, _, .findM _ _ _, hc, _, _, _, _, _ | _, _, .anyM _ _ _, hc, _, _, _, _, _
  | _, _, .mapM _ _ _, hc, _, _, _, _, _ | _, _, .consumeFirstM _ _ _ _, hc, _, _, _, _, _
  | _, _, .foldM _ _ _ _, hc, _, _, _, _, _ => nomatch hc

/-- `reSampC` preserves `SimpleComp` and total query count. -/
theorem reSampC_simple_queries {f : (s : I.smp.Samp) → (I.smp.sDom s).denote →
      OracleComp unifSpec (I.smp.sTy s).denote} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), SimpleComp c →
      SimpleComp (reSampC (I := I) f c) ∧
      (reSampC (I := I) f c).queries (fun _ => 1) (fun _ => 0) =
        c.queries (fun _ => 1) (fun _ => 0)
  | _, _, .ret _, _ => ⟨trivial, rfl⟩
  | _, _, .query _ _, _ => ⟨trivial, rfl⟩
  | _, _, .bind c k, h => by
      obtain ⟨sc, qc⟩ := reSampC_simple_queries c h.1
      obtain ⟨sk, qk⟩ := reSampC_simple_queries k h.2
      exact ⟨⟨sc, sk⟩, by simp only [reSampC, Comp.queries, qc, qk]⟩
  | _, _, .ite _ c d, h | _, _, .caseOpt _ c d, h | _, _, .caseSum _ c d, h => by
      obtain ⟨sc, qc⟩ := reSampC_simple_queries c h.1
      obtain ⟨sd, qd⟩ := reSampC_simple_queries d h.2
      exact ⟨⟨sc, sd⟩, by simp only [reSampC, Comp.queries, qc, qd]⟩
  | _, _, .sample _ _, h | _, _, .iter _ _ _, h | _, _, .findM _ _ _, h
  | _, _, .anyM _ _ _, h | _, _, .mapM _ _ _, h | _, _, .consumeFirstM _ _ _ _, h
  | _, _, .foldM _ _ _ _, h => nomatch h

/-- `Comp.inlR` preserves `SimpleComp` and total query count. -/
theorem inlR_simple_queries (I₁ : Iface S T) (Rt : RestQ S T) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I₁ Γ t), SimpleComp c →
      SimpleComp (Comp.inlR I₁ Rt c) ∧
      (Comp.inlR I₁ Rt c).queries (fun _ => 1) (fun _ => 0) =
        c.queries (fun _ => 1) (fun _ => 0)
  | _, _, .ret _, _ => ⟨trivial, rfl⟩
  | _, _, .query _ _, _ => ⟨trivial, rfl⟩
  | _, _, .bind c k, h => by
      obtain ⟨sc, qc⟩ := inlR_simple_queries I₁ Rt c h.1
      obtain ⟨sk, qk⟩ := inlR_simple_queries I₁ Rt k h.2
      exact ⟨⟨sc, sk⟩, by simp only [Comp.inlR, Comp.queries, qc, qk]⟩
  | _, _, .ite _ c d, h | _, _, .caseOpt _ c d, h | _, _, .caseSum _ c d, h => by
      obtain ⟨sc, qc⟩ := inlR_simple_queries I₁ Rt c h.1
      obtain ⟨sd, qd⟩ := inlR_simple_queries I₁ Rt d h.2
      exact ⟨⟨sc, sd⟩, by simp only [Comp.inlR, Comp.queries, qc, qd]⟩
  | _, _, .sample _ _, h | _, _, .iter _ _ _, h | _, _, .findM _ _ _, h
  | _, _, .anyM _ _ _, h | _, _, .mapM _ _ _, h | _, _, .consumeFirstM _ _ _ _, h
  | _, _, .foldM _ _ _ _, h => nomatch h

/-- Any expression with no tabled operators is `qFree`. -/
theorem qFree_of_exprOps {ι_o : Type} {To : OracleSpec ι_o} (tbl : OpQTbl O To) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      ExprOps (fun o => tbl o = none) e → qFree tbl e = true
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _
  | _, _, .nat _, _ | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .op o a, h => by
      simp only [qFree, h.1, Option.isSome_none, Bool.not_false, qFree_of_exprOps tbl a h.2,
        Bool.and_self]
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h
  | _, _, .not a, h | _, _, .fst a, h | _, _, .snd a, h
  | _, _, .inl a, h | _, _, .inr a, h | _, _, .some a, h
  | _, _, .len a, h | _, _, .tconst a, h => qFree_of_exprOps tbl a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h
  | _, _, .eqN a b, h | _, _, .and a b, h | _, _, .pair a b, h
  | _, _, .cons a b, h | _, _, .take a b, h | _, _, .appendL _ a b, h
  | _, _, .findB _ a b, h | _, _, .anyB _ a b, h | _, _, .mapB _ a b, h
  | _, _, .tget a b, h | _, _, .letE a b, h => by
      simp only [qFree, qFree_of_exprOps tbl a h.1, qFree_of_exprOps tbl b h.2, Bool.and_self]
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h
  | _, _, .foldrB _ a b c, h | _, _, .tset a b c, h => by
      simp only [qFree, qFree_of_exprOps tbl a h.1, qFree_of_exprOps tbl b h.2.1,
        qFree_of_exprOps tbl c h.2.2, Bool.and_self]

/-- On an untabled expression, `liftE` reduces directly to `.ret e`. -/
theorem liftE_eq_ret_of_exprOps {ι_o : Type} {To : OracleSpec ι_o}
    (E : TEmbed T To) (tbl : OpQTbl O To) (stbl : SampQTbl I To)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
    (h : ExprOps (fun o => tbl o = none) e) :
    liftE I E tbl stbl e = .ret e := by
  have hq : qFree tbl e = true := qFree_of_exprOps tbl e h
  cases e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a =>
      have hnone : (tbl o).isSome = false := by rw [h.1]; rfl
      simp only [liftE, hnone, Bool.false_eq_true, ↓reduceDIte, guardQ, hq, ↓reduceIte]
  | _ => simp only [liftE, guardQ, hq, ↓reduceIte]

/-- `liftC` on an untabled `SimpleComp` preserves `SimpleComp` and total query count. -/
theorem liftC_simple_queries {ι_o : Type} {To : OracleSpec ι_o}
    (E : TEmbed T To) (tbl : OpQTbl O To) (stbl : SampQTbl I To) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      SimpleComp c → CompOps (fun o => tbl o = none) c →
      SimpleComp (liftC I E tbl stbl c) ∧
      (liftC I E tbl stbl c).queries (fun _ => 1) (fun _ => 0) =
        c.queries (fun _ => 1) (fun _ => 0)
  | _, _, .ret e, _, ho => by
      simp only [liftC, liftE_eq_ret_of_exprOps E tbl stbl e ho]
      exact ⟨trivial, rfl⟩
  | _, _, .query g e, _, ho => by
      simp only [liftC, qFree_of_exprOps tbl e ho, ↓reduceIte]
      exact ⟨trivial, rfl⟩
  | _, _, .bind c k, hs, ho => by
      obtain ⟨sc, qc⟩ := liftC_simple_queries E tbl stbl c hs.1 ho.1
      obtain ⟨sk, qk⟩ := liftC_simple_queries E tbl stbl k hs.2 ho.2
      exact ⟨⟨sc, sk⟩, by simp only [liftC, Comp.queries, qc, qk]⟩
  | _, _, .ite b c d, hs, ho => by
      obtain ⟨sc, qc⟩ := liftC_simple_queries E tbl stbl c hs.1 ho.2.1
      obtain ⟨sd, qd⟩ := liftC_simple_queries E tbl stbl d hs.2 ho.2.2
      simp only [liftC, qFree_of_exprOps tbl b ho.1, ↓reduceIte]
      exact ⟨⟨sc, sd⟩, by simp only [Comp.queries, qc, qd]⟩
  | _, _, .caseOpt e n s, hs, ho => by
      obtain ⟨sn, qn⟩ := liftC_simple_queries E tbl stbl n hs.1 ho.2.1
      obtain ⟨ss, qs⟩ := liftC_simple_queries E tbl stbl s hs.2 ho.2.2
      simp only [liftC, qFree_of_exprOps tbl e ho.1, ↓reduceIte]
      exact ⟨⟨sn, ss⟩, by simp only [Comp.queries, qn, qs]⟩
  | _, _, .caseSum e l r, hs, ho => by
      obtain ⟨sl, ql⟩ := liftC_simple_queries E tbl stbl l hs.1 ho.2.1
      obtain ⟨sr, qr⟩ := liftC_simple_queries E tbl stbl r hs.2 ho.2.2
      simp only [liftC, qFree_of_exprOps tbl e ho.1, ↓reduceIte]
      exact ⟨⟨sl, sr⟩, by simp only [Comp.queries, ql, qr]⟩
  | _, _, .sample _ _, hs, _ | _, _, .iter _ _ _, hs, _ | _, _, .findM _ _ _, hs, _
  | _, _, .anyM _ _ _, hs, _ | _, _, .mapM _ _ _, hs, _ | _, _, .consumeFirstM _ _ _ _, hs, _
  | _, _, .foldM _ _ _ _, hs, _ => nomatch hs

end Structural

/-! ## §2. Static Instruction Length, `ramProgramBits`, & `descBits` Bounds -/

section ProgramBits

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}

/-- Per-phase `ramProgramBits` bound from `PCCaps N cP pc` and `(ExtW, ExtWC, ExtL, ExtLC)`. -/
theorem compilePhase_ramProgramBits_le {N w C cP K : Nat} (E : ExtCode O) (EC : ExtCodeC O I)
    (hN : 15 ≤ N) (hw : w ≤ N) (hC52 : 52 ≤ C)
    (hEW : ExtW N E) (hECW : ExtWC N EC) (hEL : ExtL C E) (hECL : ExtLC C EC)
    (pc : PhaseCode) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t)
    (hCap : PCCaps N cP pc) (hK : compSize cm ≤ K)
    (hd : pc.dst + compReq E EC cm ≤ N) (hl : pc.pre.length + compLen E EC cm ≤ N) :
    ramProgramBits (compilePhase w E EC pc cm) ≤
      28 * (cP + C * K + 1 + 2) * bits (cP + C * K + 1 + numRegs + N) + 5 * (2 * K) := by
  obtain ⟨c1, c2⟩ := compilePhase_caps E EC hN hw hC52 hEW hECW hEL hECL pc cm hCap.2.2 hd hl
  have hCK : C * compSize cm ≤ C * K := Nat.mul_le_mul_left _ hK
  exact ramProgramBits_le_caps (p := compilePhase w E EC pc cm) (N := N) (L := cP + C * K + 1)
    (Wd := 2 * K) (by have := hCap.1; omega) (by have := hCap.2.1; omega)

/-- Sum of `ramInstrBits` across a transducer's 3 phases is bounded by its `descBits`. -/
theorem transducer_instrBits_le_descBits (R : OracleRAMTransducer) :
    (R.initP.map ramInstrBits).sum + (R.handleP.map ramInstrBits).sum +
      (R.finishP.map ramInstrBits).sum ≤ R.descBits := by
  unfold OracleRAMTransducer.descBits ramProgramBits
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_add_left _ _))
    (Nat.le_add_left _ _)

/-- Closed-form `descBits` and `ramInstrBits`-sum bound for `compileRed` from `PCCaps` frames. -/
theorem compileRed_descBits_and_instrBits_le {N w C cP K : Nat} (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode)
    (hN : 15 ≤ N) (hw : w ≤ N) (hC52 : 52 ≤ C)
    (hEW : ExtW N E) (hECW : ExtWC N EC) (hEL : ExtL C E) (hECL : ExtLC C EC)
    (hcI : PCCaps N cP rc.init) (hcS : PCCaps N cP rc.step) (hcF : PCCaps N cP rc.fin)
    (hK : compSize R.init ≤ K ∧ compSize R.handle ≤ K ∧ compSize R.finish ≤ K)
    (hfr : rc.init.dst + compReq E EC R.init ≤ N ∧
      rc.init.pre.length + compLen E EC R.init ≤ N ∧
      rc.step.dst + compReq E EC R.handle ≤ N ∧
      rc.step.pre.length + compLen E EC R.handle ≤ N ∧
      rc.fin.dst + compReq E EC R.finish ≤ N ∧
      rc.fin.pre.length + compLen E EC R.finish ≤ N) :
    let Tr := compileRed w E EC R rc
    let B := 3 * (28 * (cP + C * K + 1 + 2) * bits (cP + C * K + 1 + numRegs + N) + 5 * (2 * K))
    Tr.descBits ≤ B ∧
    (Tr.initP.map ramInstrBits).sum + (Tr.handleP.map ramInstrBits).sum +
      (Tr.finishP.map ramInstrBits).sum ≤ B := by
  have h1 := compilePhase_ramProgramBits_le E EC hN hw hC52 hEW hECW hEL hECL rc.init R.init
    hcI hK.1 hfr.1 hfr.2.1
  have h2 := compilePhase_ramProgramBits_le E EC hN hw hC52 hEW hECW hEL hECL rc.step R.handle
    hcS hK.2.1 hfr.2.2.1 hfr.2.2.2.1
  have h3 := compilePhase_ramProgramBits_le E EC hN hw hC52 hEW hECW hEL hECL rc.fin R.finish
    hcF hK.2.2 hfr.2.2.2.2.1 hfr.2.2.2.2.2
  have hDesc : (compileRed w E EC R rc).descBits ≤
      3 * (28 * (cP + C * K + 1 + 2) * bits (cP + C * K + 1 + numRegs + N) + 5 * (2 * K)) := by
    simp only [OracleRAMTransducer.descBits, compileRed, mkTransducer]
    omega
  exact ⟨hDesc, (transducer_instrBits_le_descBits _).trans hDesc⟩

end ProgramBits

/-! ## §3. Static `(advQuerySitesAux, advHaltSitesAux)` Site-Count & Monotonicity Library -/

section AdvSites

/-- Upper bound: number of `.query` sites is at most the program length. -/
theorem advQuerySitesAux_length_le {r_A : Nat} :
    ∀ (u : Nat) (xs : RAMProgram r_A), (advQuerySitesAux u xs).length ≤ xs.length
  | _, [] => Nat.le_refl 0
  | u, hd :: tl => by
      have ih := advQuerySitesAux_length_le (u + 1) tl
      cases hd <;> simp only [advQuerySitesAux, List.length_cons] <;> omega

/-- Upper bound: number of `.halt` sites is at most the program length. -/
theorem advHaltSitesAux_length_le {r_A : Nat} :
    ∀ (u : Nat) (xs : RAMProgram r_A), (advHaltSitesAux u xs).length ≤ xs.length
  | _, [] => Nat.le_refl 0
  | u, hd :: tl => by
      have ih := advHaltSitesAux_length_le (u + 1) tl
      cases hd <;> simp only [advHaltSitesAux, List.length_cons] <;> omega

/-- Every extracted `.query` site has PC `≥ u`. -/
theorem advQuerySitesAux_mem_ge {r_A : Nat} :
    ∀ (u : Nat) (xs : RAMProgram r_A)
      {s : Nat × Fin r_A × Fin r_A × Fin r_A × Fin r_A},
      s ∈ advQuerySitesAux u xs → u ≤ s.1
  | _, [], _, h => by simp [advQuerySitesAux] at h
  | u, hd :: tl, s, h => by
      cases hd
      all_goals simp only [advQuerySitesAux] at h
      · exact Nat.le_trans (Nat.le_succ u) (advQuerySitesAux_mem_ge (u + 1) tl h)
      · exact Nat.le_trans (Nat.le_succ u) (advQuerySitesAux_mem_ge (u + 1) tl h)
      · exact Nat.le_trans (Nat.le_succ u) (advQuerySitesAux_mem_ge (u + 1) tl h)
      · exact Nat.le_trans (Nat.le_succ u) (advQuerySitesAux_mem_ge (u + 1) tl h)
      · exact Nat.le_trans (Nat.le_succ u) (advQuerySitesAux_mem_ge (u + 1) tl h)
      · exact Nat.le_trans (Nat.le_succ u) (advQuerySitesAux_mem_ge (u + 1) tl h)
      · exact Nat.le_trans (Nat.le_succ u) (advQuerySitesAux_mem_ge (u + 1) tl h)
      · exact Nat.le_trans (Nat.le_succ u) (advQuerySitesAux_mem_ge (u + 1) tl h)
      · rcases List.mem_cons.mp h with rfl | ht
        · exact Nat.le_refl u
        · exact Nat.le_trans (Nat.le_succ u) (advQuerySitesAux_mem_ge (u + 1) tl ht)
      · exact Nat.le_trans (Nat.le_succ u) (advQuerySitesAux_mem_ge (u + 1) tl h)
      · exact Nat.le_trans (Nat.le_succ u) (advQuerySitesAux_mem_ge (u + 1) tl h)

/-- Every extracted `.query` site has PC `< u + xs.length`. -/
theorem advQuerySitesAux_mem_lt {r_A : Nat} :
    ∀ (u : Nat) (xs : RAMProgram r_A)
      {s : Nat × Fin r_A × Fin r_A × Fin r_A × Fin r_A},
      s ∈ advQuerySitesAux u xs → s.1 < u + xs.length
  | _, [], _, h => by simp [advQuerySitesAux] at h
  | u, hd :: tl, s, h => by
      cases hd <;> simp only [advQuerySitesAux, List.length_cons] at h ⊢
      all_goals try (have := advQuerySitesAux_mem_lt (u + 1) tl h; omega)
      rcases List.mem_cons.mp h with rfl | ht
      · omega
      · have := advQuerySitesAux_mem_lt (u + 1) tl ht; omega

/-- Every extracted `.halt` site has PC `≥ u`. -/
theorem advHaltSitesAux_mem_ge {r_A : Nat} :
    ∀ (u : Nat) (xs : RAMProgram r_A) {s : Nat × Fin r_A × Fin r_A},
      s ∈ advHaltSitesAux u xs → u ≤ s.1
  | _, [], _, h => by simp [advHaltSitesAux] at h
  | u, hd :: tl, s, h => by
      cases hd <;> simp only [advHaltSitesAux] at h
      all_goals try exact Nat.le_trans (Nat.le_succ u) (advHaltSitesAux_mem_ge (u + 1) tl h)
      rcases List.mem_cons.mp h with rfl | ht
      · exact Nat.le_refl u
      · exact Nat.le_trans (Nat.le_succ u) (advHaltSitesAux_mem_ge (u + 1) tl ht)

/-- Every extracted `.halt` site has PC `< u + xs.length`. -/
theorem advHaltSitesAux_mem_lt {r_A : Nat} :
    ∀ (u : Nat) (xs : RAMProgram r_A) {s : Nat × Fin r_A × Fin r_A},
      s ∈ advHaltSitesAux u xs → s.1 < u + xs.length
  | _, [], _, h => by simp [advHaltSitesAux] at h
  | u, hd :: tl, s, h => by
      cases hd <;> simp only [advHaltSitesAux, List.length_cons] at h ⊢
      all_goals try (have := advHaltSitesAux_mem_lt (u + 1) tl h; omega)
      rcases List.mem_cons.mp h with rfl | ht
      · omega
      · have := advHaltSitesAux_mem_lt (u + 1) tl ht; omega

/-- Strict ascending order of PCs in `advQuerySitesAux`. -/
theorem advQuerySitesAux_pairwise_lt {r_A : Nat} :
    ∀ (pc : Nat) (xs : RAMProgram r_A),
      List.Pairwise (· < ·) ((advQuerySitesAux pc xs).map Prod.fst)
  | _, [] => by simp [advQuerySitesAux]
  | pc, hd :: tl => by
      cases hd <;> simp only [advQuerySitesAux]
      all_goals try exact advQuerySitesAux_pairwise_lt (pc + 1) tl
      simp only [List.map_cons, List.pairwise_cons]
      refine ⟨fun m hm => ?_, advQuerySitesAux_pairwise_lt (pc + 1) tl⟩
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
      exact Nat.lt_of_succ_le (advQuerySitesAux_mem_ge (pc + 1) tl hs)

/-- Strict ascending order of PCs in `advHaltSitesAux`. -/
theorem advHaltSitesAux_pairwise_lt {r_A : Nat} :
    ∀ (pc : Nat) (xs : RAMProgram r_A),
      List.Pairwise (· < ·) ((advHaltSitesAux pc xs).map Prod.fst)
  | _, [] => by simp [advHaltSitesAux]
  | pc, hd :: tl => by
      cases hd <;> simp only [advHaltSitesAux]
      all_goals try exact advHaltSitesAux_pairwise_lt (pc + 1) tl
      simp only [List.map_cons, List.pairwise_cons]
      refine ⟨fun m hm => ?_, advHaltSitesAux_pairwise_lt (pc + 1) tl⟩
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
      exact Nat.lt_of_succ_le (advHaltSitesAux_mem_ge (pc + 1) tl hs)

/-- Index uniqueness for `advQuerySitesAux`: matching PCs force identical site indices. -/
theorem advQuerySitesAux_index_eq_of_fst_eq {r_A : Nat} {pc : Nat} {xs : RAMProgram r_A}
    {i j : Nat} (hi : i < (advQuerySitesAux pc xs).length)
    (hj : j < (advQuerySitesAux pc xs).length)
    (hEq : (advQuerySitesAux pc xs)[i].1 = (advQuerySitesAux pc xs)[j].1) :
    i = j := by
  have hPw := advQuerySitesAux_pairwise_lt pc xs
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · have hlt' := List.pairwise_iff_getElem.mp hPw i j (by simpa using hi) (by simpa using hj) hlt
    simp only [List.getElem_map] at hlt'
    omega
  · exact heq
  · have hlt' := List.pairwise_iff_getElem.mp hPw j i (by simpa using hj) (by simpa using hi) hgt
    simp only [List.getElem_map] at hlt'
    omega

/-- Index uniqueness for `advHaltSitesAux`: matching PCs force identical site indices. -/
theorem advHaltSitesAux_index_eq_of_fst_eq {r_A : Nat} {pc : Nat} {xs : RAMProgram r_A}
    {i j : Nat} (hi : i < (advHaltSitesAux pc xs).length)
    (hj : j < (advHaltSitesAux pc xs).length)
    (hEq : (advHaltSitesAux pc xs)[i].1 = (advHaltSitesAux pc xs)[j].1) :
    i = j := by
  have hPw := advHaltSitesAux_pairwise_lt pc xs
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · have hlt' := List.pairwise_iff_getElem.mp hPw i j (by simpa using hi) (by simpa using hj) hlt
    simp only [List.getElem_map] at hlt'
    omega
  · exact heq
  · have hlt' := List.pairwise_iff_getElem.mp hPw j i (by simpa using hj) (by simpa using hi) hgt
    simp only [List.getElem_map] at hlt'
    omega

end AdvSites

end Computational.Proofs.WordRAM.Compile.Auto.StaticCaps
