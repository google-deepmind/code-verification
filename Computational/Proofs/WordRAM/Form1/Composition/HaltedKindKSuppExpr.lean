/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`lowerKindE`, `lowerKindC`, `compKindIface` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`KSuppNF`, `KESuppNF` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK

/-!
# Structural `KESuppNF` rules: `some` / `none` / `fst` / `snd` / qFree (`HaltedKindKSuppExpr`, #66 Track B)

Untrusted, proofs only.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr

open _root_.MainSecurity (BitCodec)
open _root_.SignalPqxdh (Setup keyIndSpec)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Comp Env Expr Ty atomicE2EOps atomicPureOps atomicSig)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR guardQ liftE qFree)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (eq_of_mem_gsupp_retW)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (
  compOps_isPure_liftE_kind lowerKindE lowerKindE_pure pureifyComp pureifyExpr_eval)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (isPureE2EOp_of_qFree)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp compUnInl exprUnInl)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KESuppNF)

/-! ## §2. `qFree = false` lowerings for `some` / `fst` / `snd` -/

section Lowerings

private theorem pureifyComp_eq_of_eq' {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {ι : Type} {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c₁ c₂ : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) I Γ t}
    (hc : c₁ = c₂) (h₁ : CompOps IsPureE2EOp c₁) (h₂ : CompOps IsPureE2EOp c₂) :
    pureifyComp c₁ h₁ = pureifyComp c₂ h₂ := by
  subst hc; rfl

variable (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
  (hw : 0 < w) {Γ : List (Ty (atomicSig ℓ Pt))}

private theorem lowerKindE_unary_nq {a b : Ty (atomicSig ℓ Pt)}
    (ea : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ a)
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ b)
    (ef : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (a :: Γ) b)
    (hef : CompOps IsPureE2EOp (.ret ef : Comp _ (compKindIface S ℓ Pt MP w hw) (a :: Γ) b))
    (heq : Comp.inlR
        (Computational.Proofs.ReductionDsl.OpQuery.withOpQ
          (Computational.Proofs.WordRAM.Form1.Composition.Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw)
          (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt (keyIndSpec S))
          (modelRawTbl ℓ Pt (keyIndSpec S) MP)
          (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl _))
        (Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2eRest ℓ Pt (keyIndSpec S))
        (liftE _ _ _ _ e) =
      .bind (Comp.inlR _ _ (liftE _ _ _ _ ea)) (.ret ef)) :
    lowerKindE S ℓ MP w hw e =
      .bind (lowerKindE S ℓ MP w hw ea) (pureifyComp (.ret ef) hef) :=
  pureifyComp_eq_of_eq' heq _ ⟨compOps_isPure_liftE_kind S ℓ MP w hw ea, hef⟩

theorem lowerKindE_some_nq {a : Ty (atomicSig ℓ Pt)}
    (ea : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ a)
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.some ea) = false) :
    lowerKindE S ℓ MP w hw (.some ea) =
      .bind (lowerKindE S ℓ MP w hw ea) (.ret (.some (.var .zero))) :=
  by simpa only [pureifyComp, compUnInl, exprUnInl] using
    lowerKindE_unary_nq S ℓ MP w hw ea (.some ea) (.some (.var .zero)) (by trivial)
      (by dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte]; rfl)

theorem lowerKindE_fst_nq {a b : Ty (atomicSig ℓ Pt)}
    (ea : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.prod a b))
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.fst ea) = false) :
    lowerKindE S ℓ MP w hw (.fst ea) =
      .bind (lowerKindE S ℓ MP w hw ea) (.ret (.fst (.var .zero))) :=
  by simpa only [pureifyComp, compUnInl, exprUnInl] using
    lowerKindE_unary_nq S ℓ MP w hw ea (.fst ea) (.fst (.var .zero)) (by trivial)
      (by dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte]; rfl)

theorem lowerKindE_snd_nq {a b : Ty (atomicSig ℓ Pt)}
    (ea : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.prod a b))
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.snd ea) = false) :
    lowerKindE S ℓ MP w hw (.snd ea) =
      .bind (lowerKindE S ℓ MP w hw ea) (.ret (.snd (.var .zero))) :=
  by simpa only [pureifyComp, compUnInl, exprUnInl] using
    lowerKindE_unary_nq S ℓ MP w hw ea (.snd ea) (.snd (.var .zero)) (by trivial)
      (by dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte]; rfl)

end Lowerings

/-! ## §3. Structural `KESuppNF` rules -/

section Rules

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}
  {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)} {Γ : List (Ty (atomicSig ℓ Pt))}

local notation "E2EO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

theorem mem_supp_of_qFree {t : Ty (atomicSig ℓ Pt)} {e : Expr E2EO Γ t}
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) e = true) {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindE S ℓ MP w hw e) ρ)) :
    y = e.eval ρ := by
  rw [lowerKindE_pure S ℓ MP w hw e (isPureE2EOp_of_qFree (keyIndSpec S) MP e hq)] at hy
  rw [eq_of_mem_gsupp_retW A hy, pureifyExpr_eval]

theorem eval_mem_supp_of_qFree {t : Ty (atomicSig ℓ Pt)} {e : Expr E2EO Γ t}
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) e = true) (ρ : Env Γ) :
    e.eval ρ ∈ gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindE S ℓ MP w hw e) ρ) := by
  rw [lowerKindE_pure S ℓ MP w hw e (isPureE2EOp_of_qFree (keyIndSpec S) MP e hq)]
  simp [wireEval, gsupp, pureifyExpr_eval]

theorem KESuppNF.of_qFree {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop} {e : Expr E2EO Γ t}
    {R : Env Γ → t.denote → Prop}
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) e = true)
    (h : ∀ ρ, P ρ → R ρ (e.eval ρ)) :
    KESuppNF S ℓ MP w hw A P e R := fun ρ hP _ hy =>
  mem_supp_of_qFree hq hy ▸ h ρ hP

theorem KESuppNF.none {a : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {R : Env Γ → (Ty.opt a).denote → Prop} (h : ∀ ρ, P ρ → R ρ Option.none) :
    KESuppNF S ℓ MP w hw A P (.none : Expr _ Γ (.opt a)) R :=
  KESuppNF.of_qFree rfl h

theorem KESuppNF.mem {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop} {e : Expr E2EO Γ t}
    {R : Env Γ → t.denote → Prop} (h : KESuppNF S ℓ MP w hw A P e R) {ρ : Env Γ} (hP : P ρ)
    {y : t.denote}
    (hy : y ∈ gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindE S ℓ MP w hw e) ρ)) :
    R ρ y :=
  h ρ hP y hy

private theorem kesupp_unary {a b : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {ea : Expr E2EO Γ a} {e : Expr E2EO Γ b} {f : a.denote → b.denote}
    {ef : Expr (atomicPureOps ℓ Pt) (a :: Γ) b} {R : Env Γ → b.denote → Prop}
    (hEval : ∀ ρ, e.eval ρ = f (ea.eval ρ))
    (hEf : ∀ x ρ, ef.eval (.cons x ρ) = f x)
    (hQF : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) e = qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) ea)
    (hNQ : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) e = false →
      lowerKindE S ℓ MP w hw e = .bind (lowerKindE S ℓ MP w hw ea) (.ret ef))
    (ha : KESuppNF S ℓ MP w hw A P ea (fun ρ x => R ρ (f x))) :
    KESuppNF S ℓ MP w hw A P e R := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) e = true
  · intro ρ hP y hy
    rw [mem_supp_of_qFree (A := A) hq hy, hEval]
    exact ha ρ hP _ (eval_mem_supp_of_qFree (hQF ▸ hq) ρ)
  · intro ρ hP y hy
    change y ∈ gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindE S ℓ MP w hw e) ρ) at hy
    rw [hNQ (Bool.eq_false_iff.2 hq)] at hy
    obtain ⟨x, hx, hyx⟩ := mem_gsupp_bind hy
    rw [eq_of_mem_gsupp_retW A hyx, hEf]
    exact ha ρ hP x hx

theorem KESuppNF.some {a : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop} {ea : Expr E2EO Γ a}
    {R : Env Γ → (Ty.opt a).denote → Prop}
    (ha : KESuppNF S ℓ MP w hw A P ea (fun ρ x => R ρ (Option.some x))) :
    KESuppNF S ℓ MP w hw A P (.some ea) R :=
  kesupp_unary (fun _ => rfl) (fun _ _ => rfl) rfl (lowerKindE_some_nq S ℓ MP w hw ea) ha

theorem KESuppNF.fst {a b : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop} {ea : Expr E2EO Γ (.prod a b)}
    {R : Env Γ → a.denote → Prop}
    (ha : KESuppNF S ℓ MP w hw A P ea (fun ρ x => R ρ x.1)) :
    KESuppNF S ℓ MP w hw A P (.fst ea) R :=
  kesupp_unary (fun _ => rfl) (fun _ _ => rfl) rfl (lowerKindE_fst_nq S ℓ MP w hw ea) ha

theorem KESuppNF.snd {a b : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop} {ea : Expr E2EO Γ (.prod a b)}
    {R : Env Γ → b.denote → Prop}
    (ha : KESuppNF S ℓ MP w hw A P ea (fun ρ x => R ρ x.2)) :
    KESuppNF S ℓ MP w hw A P (.snd ea) R :=
  kesupp_unary (fun _ => rfl) (fun _ _ => rfl) rfl (lowerKindE_snd_nq S ℓ MP w hw ea) ha

theorem KESuppNF.letE {a b : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {ea : Expr E2EO Γ a} {eb : Expr E2EO (a :: Γ) b}
    {Ra : Env Γ → a.denote → Prop} {R : Env Γ → b.denote → Prop}
    (ha : KESuppNF S ℓ MP w hw A P ea Ra)
    (hb : KESuppNF S ℓ MP w hw A (fun ρ' => P (envTl ρ') ∧ Ra (envTl ρ') (envHd ρ')) eb
      (fun ρ' y => R (envTl ρ') y)) :
    KESuppNF S ℓ MP w hw A P (.letE ea eb) R := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.letE ea eb) = true
  · intro ρ hP y hy
    obtain ⟨hqa, hqb⟩ := Bool.and_eq_true_iff.1 hq
    rw [mem_supp_of_qFree (A := A) hq hy]
    exact KESuppNF.mem hb (ρ := .cons (ea.eval ρ) ρ)
      ⟨hP, KESuppNF.mem ha hP (eval_mem_supp_of_qFree hqa ρ)⟩ (eval_mem_supp_of_qFree hqb _)
  · intro ρ hP y hy
    change y ∈ gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindE S ℓ MP w hw (.letE ea eb)) ρ) at hy
    rw [HaltedKindSimBase.lowerKindE_letE_nq S ℓ MP w hw ea eb (Bool.eq_false_iff.2 hq)] at hy
    obtain ⟨x, hx, hyx⟩ := mem_gsupp_bind hy
    exact KESuppNF.mem hb (ρ := .cons x ρ) ⟨hP, KESuppNF.mem ha hP hx⟩ hyx

theorem KESuppNF.letE_qFreeBody {a b : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {ea : Expr E2EO Γ a} {eb : Expr E2EO (a :: Γ) b}
    {Ra : Env Γ → a.denote → Prop} {R : Env Γ → b.denote → Prop}
    (ha : KESuppNF S ℓ MP w hw A P ea Ra)
    (hqb : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) eb = true)
    (hb : ∀ ρ x, P ρ → Ra ρ x → R ρ (eb.eval (.cons x ρ))) :
    KESuppNF S ℓ MP w hw A P (.letE ea eb) R :=
  KESuppNF.letE ha (KESuppNF.of_qFree hqb fun | .cons x ρ, ⟨hP, hRa⟩ => hb ρ x hP hRa)

end Rules

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr
