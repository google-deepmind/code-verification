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

Untrusted, proofs only. These are normal-form support triples
(`KSuppNF P c R := ∀ ρ, P ρ → ∀ y ∈ gsupp I A (wireEval (lowerKindC c) ρ), R ρ y`, with no
`EnvFitsW`) for the structural expression heads used by the DR receive stages. Each rule handles
both `qFree = true` and `qFree = false` internally:

* `KESuppNF.of_qFree`: a tabled-op-free expression has support `{e.eval ρ}`.
* `KESuppNF.none`, `KESuppNF.some`, `KESuppNF.fst`, `KESuppNF.snd`.
* `KESuppNF.letE` (general) and `KESuppNF.letE_qFreeBody` (body evaluated directly).
* `lowerKindE_some_nq` / `_fst_nq` / `_snd_nq`: the `qFree = false` lowerings
  `.bind (lowerKindE a) (.ret (head (.var 0)))`.

`KSuppNF` / `KESuppNF` are P4a's canonical `HaltedKindKSupp` NF defs.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr

open _root_.MainSecurity (BitCodec)
open _root_.SignalPqxdh (Setup keyIndSpec)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Comp Env Expr Ty atomicE2EOps atomicPureOps atomicSig
  e2eKeyIndTargetIface)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR guardQ liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eRest modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (eq_of_mem_gsupp_retW)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (
  compOps_isPure_liftE_kind lowerKindC lowerKindE lowerKindE_pure pureifyComp pureifyExpr
  pureifyExpr_eval)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (isPureE2EOp_of_qFree)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface e2eKeyIndTargetIfaceR)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KSuppNF KESuppNF)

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

/-- Non-pure (`qFree = false`) `some` lowering. -/
theorem lowerKindE_some_nq {a : Ty (atomicSig ℓ Pt)}
    (ea : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ a)
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.some ea) = false) :
    lowerKindE S ℓ MP w hw (.some ea) =
      .bind (lowerKindE S ℓ MP w hw ea) (.ret (.some (.var .zero))) := by
  have heq : Comp.inlR
      (withOpQ (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw)))
      (e2eRest ℓ Pt (keyIndSpec S))
      (liftE (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw))
        (.some ea)) =
    .bind (Comp.inlR _ _ (liftE _ _ _ _ ea)) (.ret (.some (.var .zero))) := by
    dsimp only [liftE, guardQ]
    simp only [hq, Bool.false_eq_true, ↓reduceIte]
    rfl
  dsimp only [lowerKindE]
  exact pureifyComp_eq_of_eq' heq _ ⟨compOps_isPure_liftE_kind S ℓ MP w hw ea, trivial⟩

/-- Non-pure (`qFree = false`) `fst` lowering. -/
theorem lowerKindE_fst_nq {a b : Ty (atomicSig ℓ Pt)}
    (ea : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.prod a b))
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.fst ea) = false) :
    lowerKindE S ℓ MP w hw (.fst ea) =
      .bind (lowerKindE S ℓ MP w hw ea) (.ret (.fst (.var .zero))) := by
  have heq : Comp.inlR
      (withOpQ (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw)))
      (e2eRest ℓ Pt (keyIndSpec S))
      (liftE (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw))
        (.fst ea)) =
    .bind (Comp.inlR _ _ (liftE _ _ _ _ ea)) (.ret (.fst (.var .zero))) := by
    dsimp only [liftE, guardQ]
    simp only [hq, Bool.false_eq_true, ↓reduceIte]
    rfl
  dsimp only [lowerKindE]
  exact pureifyComp_eq_of_eq' heq _ ⟨compOps_isPure_liftE_kind S ℓ MP w hw ea, trivial⟩

/-- Non-pure (`qFree = false`) `snd` lowering. -/
theorem lowerKindE_snd_nq {a b : Ty (atomicSig ℓ Pt)}
    (ea : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.prod a b))
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.snd ea) = false) :
    lowerKindE S ℓ MP w hw (.snd ea) =
      .bind (lowerKindE S ℓ MP w hw ea) (.ret (.snd (.var .zero))) := by
  have heq : Comp.inlR
      (withOpQ (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw)))
      (e2eRest ℓ Pt (keyIndSpec S))
      (liftE (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw))
        (.snd ea)) =
    .bind (Comp.inlR _ _ (liftE _ _ _ _ ea)) (.ret (.snd (.var .zero))) := by
    dsimp only [liftE, guardQ]
    simp only [hq, Bool.false_eq_true, ↓reduceIte]
    rfl
  dsimp only [lowerKindE]
  exact pureifyComp_eq_of_eq' heq _ ⟨compOps_isPure_liftE_kind S ℓ MP w hw ea, trivial⟩

end Lowerings

/-! ## §3. Structural `KESuppNF` rules -/

section Rules

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}
  {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)} {Γ : List (Ty (atomicSig ℓ Pt))}

/-- Support of a tabled-op-free expression is `{e.eval ρ}`. -/
theorem mem_supp_of_qFree {t : Ty (atomicSig ℓ Pt)}
    {e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t}
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) e = true) {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindE S ℓ MP w hw e) ρ)) :
    y = e.eval ρ := by
  have hp := isPureE2EOp_of_qFree (keyIndSpec S) MP e hq
  rw [lowerKindE_pure S ℓ MP w hw e hp] at hy
  rw [eq_of_mem_gsupp_retW A hy, pureifyExpr_eval]

/-- **qFree rule**: a tabled-op-free expression only needs its post at `e.eval ρ`. -/
theorem KESuppNF.of_qFree {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t}
    {R : Env Γ → t.denote → Prop}
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) e = true)
    (h : ∀ ρ, P ρ → R ρ (e.eval ρ)) :
    KESuppNF S ℓ MP w hw A P e R := by
  intro ρ hP y hy
  rw [mem_supp_of_qFree hq hy]
  exact h ρ hP

/-- `none`. -/
theorem KESuppNF.none {a : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {R : Env Γ → (Ty.opt a).denote → Prop} (h : ∀ ρ, P ρ → R ρ Option.none) :
    KESuppNF S ℓ MP w hw A P (.none : Expr _ Γ (.opt a)) R :=
  KESuppNF.of_qFree rfl h

/-- `some`. -/
theorem KESuppNF.some {a : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {ea : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ a}
    {R : Env Γ → (Ty.opt a).denote → Prop}
    (ha : KESuppNF S ℓ MP w hw A P ea (fun ρ x => R ρ (Option.some x))) :
    KESuppNF S ℓ MP w hw A P (.some ea) R := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.some ea) = true
  · intro ρ hP y hy
    have hqa : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) ea = true := hq
    rw [mem_supp_of_qFree (A := A) hq hy]
    have hmem : ea.eval ρ ∈ gsupp (compKindIface S ℓ Pt MP w hw) A
        (wireEval (lowerKindE S ℓ MP w hw ea) ρ) := by
      rw [lowerKindE_pure S ℓ MP w hw ea (isPureE2EOp_of_qFree (keyIndSpec S) MP ea hqa)]
      simp [wireEval, gsupp, pureifyExpr_eval]
    exact ha ρ hP _ hmem
  · intro ρ hP y hy
    have hy' : y ∈ gsupp (compKindIface S ℓ Pt MP w hw) A
        (wireEval (lowerKindE S ℓ MP w hw (.some ea)) ρ) := hy
    rw [lowerKindE_some_nq S ℓ MP w hw ea (Bool.eq_false_iff.2 hq)] at hy'
    obtain ⟨x, hx, hyx⟩ := mem_gsupp_bind hy'
    rw [eq_of_mem_gsupp_retW A hyx]
    exact ha ρ hP x hx

/-- `fst`. -/
theorem KESuppNF.fst {a b : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {ea : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.prod a b)}
    {R : Env Γ → a.denote → Prop}
    (ha : KESuppNF S ℓ MP w hw A P ea (fun ρ x => R ρ x.1)) :
    KESuppNF S ℓ MP w hw A P (.fst ea) R := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.fst ea) = true
  · intro ρ hP y hy
    have hqa : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) ea = true := hq
    rw [mem_supp_of_qFree (A := A) hq hy]
    have hmem : ea.eval ρ ∈ gsupp (compKindIface S ℓ Pt MP w hw) A
        (wireEval (lowerKindE S ℓ MP w hw ea) ρ) := by
      rw [lowerKindE_pure S ℓ MP w hw ea (isPureE2EOp_of_qFree (keyIndSpec S) MP ea hqa)]
      simp [wireEval, gsupp, pureifyExpr_eval]
    exact ha ρ hP _ hmem
  · intro ρ hP y hy
    have hy' : y ∈ gsupp (compKindIface S ℓ Pt MP w hw) A
        (wireEval (lowerKindE S ℓ MP w hw (.fst ea)) ρ) := hy
    rw [lowerKindE_fst_nq S ℓ MP w hw ea (Bool.eq_false_iff.2 hq)] at hy'
    obtain ⟨x, hx, hyx⟩ := mem_gsupp_bind hy'
    rw [eq_of_mem_gsupp_retW A hyx]
    exact ha ρ hP x hx

/-- `snd`. -/
theorem KESuppNF.snd {a b : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {ea : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.prod a b)}
    {R : Env Γ → b.denote → Prop}
    (ha : KESuppNF S ℓ MP w hw A P ea (fun ρ x => R ρ x.2)) :
    KESuppNF S ℓ MP w hw A P (.snd ea) R := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.snd ea) = true
  · intro ρ hP y hy
    have hqa : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) ea = true := hq
    rw [mem_supp_of_qFree (A := A) hq hy]
    have hmem : ea.eval ρ ∈ gsupp (compKindIface S ℓ Pt MP w hw) A
        (wireEval (lowerKindE S ℓ MP w hw ea) ρ) := by
      rw [lowerKindE_pure S ℓ MP w hw ea (isPureE2EOp_of_qFree (keyIndSpec S) MP ea hqa)]
      simp [wireEval, gsupp, pureifyExpr_eval]
    exact ha ρ hP _ hmem
  · intro ρ hP y hy
    have hy' : y ∈ gsupp (compKindIface S ℓ Pt MP w hw) A
        (wireEval (lowerKindE S ℓ MP w hw (.snd ea)) ρ) := hy
    rw [lowerKindE_snd_nq S ℓ MP w hw ea (Bool.eq_false_iff.2 hq)] at hy'
    obtain ⟨x, hx, hyx⟩ := mem_gsupp_bind hy'
    rw [eq_of_mem_gsupp_retW A hyx]
    exact ha ρ hP x hx

/-- Every support point of `lowerKindE ea` meets the post of a `KESuppNF` fact (unfolding helper). -/
theorem KESuppNF.mem {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t}
    {R : Env Γ → t.denote → Prop} (h : KESuppNF S ℓ MP w hw A P e R) {ρ : Env Γ} (hP : P ρ)
    {y : t.denote}
    (hy : y ∈ gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindE S ℓ MP w hw e) ρ)) :
    R ρ y :=
  h ρ hP y hy

/-- In the tabled-op-free case, `e.eval ρ` is a support point of `lowerKindE e`. -/
theorem eval_mem_supp_of_qFree {t : Ty (atomicSig ℓ Pt)}
    {e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t}
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) e = true) (ρ : Env Γ) :
    e.eval ρ ∈ gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindE S ℓ MP w hw e) ρ) := by
  rw [lowerKindE_pure S ℓ MP w hw e (isPureE2EOp_of_qFree (keyIndSpec S) MP e hq)]
  simp [wireEval, gsupp, pureifyExpr_eval]

/-- **`letE`** (both `qFree` cases). The body is checked at `x :: ρ` for every support point `x`
of the bound expression, under `P ρ ∧ Ra ρ x`. -/
theorem KESuppNF.letE {a b : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {ea : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ a}
    {eb : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (a :: Γ) b}
    {Ra : Env Γ → a.denote → Prop} {R : Env Γ → b.denote → Prop}
    (ha : KESuppNF S ℓ MP w hw A P ea Ra)
    (hb : KESuppNF S ℓ MP w hw A
      (fun ρ' => P (envTl ρ') ∧
        Ra (envTl ρ')
          (envHd ρ')) eb
      (fun ρ' y => R (envTl ρ') y)) :
    KESuppNF S ℓ MP w hw A P (.letE ea eb) R := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.letE ea eb) = true
  · intro ρ hP y hy
    obtain ⟨hqa, hqb⟩ := Bool.and_eq_true_iff.1 hq
    rw [mem_supp_of_qFree (A := A) hq hy]
    have hRa := KESuppNF.mem ha hP (eval_mem_supp_of_qFree hqa ρ)
    exact KESuppNF.mem hb (ρ := .cons (ea.eval ρ) ρ) ⟨hP, hRa⟩ (eval_mem_supp_of_qFree hqb _)
  · intro ρ hP y hy
    have hy' : y ∈ gsupp (compKindIface S ℓ Pt MP w hw) A
        (wireEval (lowerKindE S ℓ MP w hw (.letE ea eb)) ρ) := hy
    rw [HaltedKindSimBase.lowerKindE_letE_nq S ℓ MP w hw ea eb (Bool.eq_false_iff.2 hq)] at hy'
    obtain ⟨x, hx, hyx⟩ := mem_gsupp_bind hy'
    exact KESuppNF.mem hb (ρ := .cons x ρ) ⟨hP, KESuppNF.mem ha hP hx⟩ hyx

/-- **`letE` with a tabled-op-free body**: the body only needs its post at
`eb.eval (x :: ρ)`. -/
theorem KESuppNF.letE_qFreeBody {a b : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {ea : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ a}
    {eb : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (a :: Γ) b}
    {Ra : Env Γ → a.denote → Prop} {R : Env Γ → b.denote → Prop}
    (ha : KESuppNF S ℓ MP w hw A P ea Ra)
    (hqb : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) eb = true)
    (hb : ∀ ρ x, P ρ → Ra ρ x → R ρ (eb.eval (.cons x ρ))) :
    KESuppNF S ℓ MP w hw A P (.letE ea eb) R :=
  KESuppNF.letE ha (KESuppNF.of_qFree hqb fun ρ' ⟨hP, hRa⟩ => by
    cases ρ' with
    | cons x ρ => exact hb ρ x hP hRa)

end Rules

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr
