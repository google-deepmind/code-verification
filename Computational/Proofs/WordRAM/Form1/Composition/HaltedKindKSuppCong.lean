/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`lowerKindE`, `pureifyExpr`, `compKindIface` in exported signatures)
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
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK

/-!
# qFree-agnostic congruence rules for `KSuppNF` / `KESuppNF` (`HaltedKindKSuppCong`, #66 Track B)

Untrusted, proofs only.

The `_pure` / `_nq` rules of `HaltedKindKSupp` need to know whether a sub-expression contains a
tabled op (`qFree`). Stage lemmas over an *arbitrary* argument expression (`gE`, `partsE`, …)
cannot know that. Each rule here case-splits on `qFree` internally:
* `qFree = true`: the lowering is a single pure `ret` whose support is `{e.eval ρ}`
  (`HaltedKindKSuppExpr.mem_supp_of_qFree` / `eval_mem_supp_of_qFree`);
* `qFree = false`: the selective-ANF lowering (`lowerKindE_*_nq`).

Exports, all on the canonical `HaltedKindKSupp.KSuppNF` / `KESuppNF`:
* `KESuppNF.pair`, `KESuppNF.opU` (untabled op, any argument), `KESuppNF.ite`,
  `KESuppNF.caseOpt` (expression level);
* `KSuppNF.ret`, `KSuppNF.ite`, `KSuppNF.caseOpt` (any condition / scrutinee).

`some` / `fst` / `snd` / `letE` / `of_qFree` live in `HaltedKindKSuppExpr` (P3b-3). The
`lowerKindE_opU_nq` lowering follows the template of `HaltedKindKSuppExpr.lowerKindE_some_nq`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong

open _root_.MainSecurity (BitCodec)
open _root_.SignalPqxdh (Setup keyIndSpec)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Comp Env Expr Ty atomicE2EOps atomicSig e2eKeyIndTargetIface)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR guardQ liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eRest modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (eq_of_mem_gsupp_retW)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (
  compOps_isPure_liftE_kind lowerKindC lowerKindE lowerKindE_pair_nq pureifyComp pureifyExpr
  pureifyExpr_eval untabled_isPureE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (isPureE2EOp_of_qFree)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface e2eKeyIndTargetIfaceR)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (CSuppNF KSuppNF KESuppNF
  eval_v0_envHd kESuppNF_iff_cSuppNF KSuppNF.ite_pure KSuppNF.ite_nq KSuppNF.caseOpt_pure
  KSuppNF.caseOpt_nq KESuppNF.ite_nq KESuppNF.caseOpt_nq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr (mem_supp_of_qFree
  eval_mem_supp_of_qFree)

/-! ## §1. Untabled-op lowering -/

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

/-- Non-pure (`qFree = false`) lowering of an *untabled* op node: lower the argument, then apply
the (pure) op to the bound value. -/
theorem lowerKindE_opU_nq
    (o : (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : modelRawTbl ℓ Pt (keyIndSpec S) MP o = none)
    (a : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom o))
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.op o a) = false)
    (hp : ExprOps IsPureE2EOp
      (Expr.op (Γ := (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom o :: Γ) o
        (.var .zero))) :
    lowerKindE S ℓ MP w hw (.op o a) =
      .bind (lowerKindE S ℓ MP w hw a) (.ret (pureifyExpr (.op o (.var .zero)) hp)) := by
  have hn : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = false := by rw [ho]; rfl
  have heq : Comp.inlR
      (withOpQ (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw)))
      (e2eRest ℓ Pt (keyIndSpec S))
      (liftE (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw))
        (.op o a)) =
    .bind (Comp.inlR _ _ (liftE _ _ _ _ a)) (.ret (.op o (.var .zero))) := by
    dsimp only [liftE, guardQ]
    simp only [hn, hq, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
    rfl
  dsimp only [lowerKindE]
  exact pureifyComp_eq_of_eq' heq _ ⟨compOps_isPure_liftE_kind S ℓ MP w hw a, hp⟩

end Lowerings

/-! ## §2. Expression-level congruence rules -/

section Rules

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}
  {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)} {Γ : List (Ty (atomicSig ℓ Pt))}

set_option hygiene false in
/-- Local abbreviation for the E2E op set (section-variable capture). -/
local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

set_option hygiene false in
/-- Local abbreviation for the model op table (section-variable capture). -/
local notation "KT" => modelRawTbl ℓ Pt (keyIndSpec S) MP

/-- **`pair`** (both `qFree` cases): the two components are checked independently. -/
theorem KESuppNF.pair {a b : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {ea : Expr KO Γ a} {eb : Expr KO Γ b}
    {Ra : Env Γ → a.denote → Prop} {Rb : Env Γ → b.denote → Prop}
    {R : Env Γ → (Ty.prod a b).denote → Prop}
    (ha : KESuppNF S ℓ MP w hw A P ea Ra) (hb : KESuppNF S ℓ MP w hw A P eb Rb)
    (h : ∀ ρ x y, P ρ → Ra ρ x → Rb ρ y → R ρ (x, y)) :
    KESuppNF S ℓ MP w hw A P (.pair ea eb) R := by
  by_cases hq : qFree KT (.pair ea eb) = true
  · intro ρ hP y hy
    obtain ⟨hqa, hqb⟩ := Bool.and_eq_true_iff.1 hq
    rw [mem_supp_of_qFree hq hy]
    exact h ρ _ _ hP (ha ρ hP _ (eval_mem_supp_of_qFree hqa ρ))
      (hb ρ hP _ (eval_mem_supp_of_qFree hqb ρ))
  · refine kESuppNF_iff_cSuppNF.2 ?_
    rw [lowerKindE_pair_nq S ℓ MP w hw ea eb (Bool.eq_false_iff.2 hq)]
    refine CSuppNF.bind (kESuppNF_iff_cSuppNF.1 ha)
      (CSuppNF.bind (Ra := fun ρ' y => Rb (envTl ρ') y)
        ((kESuppNF_iff_cSuppNF.1 hb).wk1.conseq (fun _ hp => hp.1) fun _ _ _ h => h)
        (CSuppNF.ret _ fun ρ'' hp => ?_))
    match ρ'', hp with
    | .cons y (.cons x ρ), hp => exact h ρ x y hp.1.1 hp.1.2 hp.2

/-- **Untabled op** (both `qFree` cases): `o` is not sent to a query (`modelRawTbl o = none`),
so the result is `(KO).eval o x` for a support point `x` of the argument. -/
theorem KESuppNF.opU {P : Env Γ → Prop} (o : (KO).Op) (ho : KT o = none)
    {a : Expr KO Γ ((KO).dom o)} {R : Env Γ → ((KO).cod o).denote → Prop}
    (ha : KESuppNF S ℓ MP w hw A P a (fun ρ x => R ρ ((KO).eval o x))) :
    KESuppNF S ℓ MP w hw A P (.op o a) R := by
  by_cases hq : qFree KT (.op o a) = true
  · intro ρ hP y hy
    have hqa : qFree KT a = true := (Bool.and_eq_true_iff.1 hq).2
    rw [mem_supp_of_qFree hq hy]
    exact ha ρ hP _ (eval_mem_supp_of_qFree hqa ρ)
  · have hp : ExprOps IsPureE2EOp (Expr.op (Γ := (KO).dom o :: Γ) o (.var .zero)) :=
      ⟨untabled_isPureE2EOp ℓ Pt (keyIndSpec S) MP o ho, trivial⟩
    refine kESuppNF_iff_cSuppNF.2 ?_
    rw [lowerKindE_opU_nq S ℓ MP w hw o ho a (Bool.eq_false_iff.2 hq) hp]
    refine CSuppNF.bind (kESuppNF_iff_cSuppNF.1 ha) (CSuppNF.ret _ fun ρ' hp' => ?_)
    match ρ', hp' with
    | .cons x ρ, hp' =>
      rw [pureifyExpr_eval]
      exact hp'.2

/-- **Expression `ite`** (both `qFree` cases). `Rc` is the condition's support post. -/
theorem KESuppNF.ite {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {ec : Expr KO Γ .bool} {ea eb : Expr KO Γ t}
    {Rc : Env Γ → Bool → Prop} {R : Env Γ → t.denote → Prop}
    (hc : KESuppNF S ℓ MP w hw A P ec Rc)
    (ha : KESuppNF S ℓ MP w hw A (fun ρ => P ρ ∧ Rc ρ true) ea R)
    (hb : KESuppNF S ℓ MP w hw A (fun ρ => P ρ ∧ Rc ρ false) eb R) :
    KESuppNF S ℓ MP w hw A P (.ite ec ea eb) R := by
  by_cases hq : qFree KT (.ite ec ea eb) = true
  · intro ρ hP y hy
    obtain ⟨hqcb, hqe⟩ := Bool.and_eq_true_iff.1 hq
    obtain ⟨hqc, hqt⟩ := Bool.and_eq_true_iff.1 hqcb
    rw [mem_supp_of_qFree hq hy]
    have hRc := hc ρ hP _ (eval_mem_supp_of_qFree hqc ρ)
    cases hce : ec.eval ρ
    · rw [hce] at hRc
      have hev : (Expr.ite ec ea eb).eval ρ = eb.eval ρ := by
        simp only [Expr.eval, hce, Bool.false_eq_true, ↓reduceIte]
      rw [hev]
      exact hb ρ ⟨hP, hRc⟩ _ (eval_mem_supp_of_qFree hqe ρ)
    · rw [hce] at hRc
      have hev : (Expr.ite ec ea eb).eval ρ = ea.eval ρ := by
        simp only [Expr.eval, hce, ↓reduceIte]
      rw [hev]
      exact ha ρ ⟨hP, hRc⟩ _ (eval_mem_supp_of_qFree hqt ρ)
  · exact KESuppNF.ite_nq ec ea eb (Bool.eq_false_iff.2 hq) hc ha hb

/-- **Expression `caseOpt`** (both `qFree` cases). `Re` is the scrutinee's support post. -/
theorem KESuppNF.caseOpt {a t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {ee : Expr KO Γ (.opt a)} {en : Expr KO Γ t} {es : Expr KO (a :: Γ) t}
    {Re : Env Γ → Option a.denote → Prop} {R : Env Γ → t.denote → Prop}
    (he : KESuppNF S ℓ MP w hw A P ee Re)
    (hn : KESuppNF S ℓ MP w hw A (fun ρ => P ρ ∧ Re ρ none) en R)
    (hs : KESuppNF S ℓ MP w hw A (fun ρ' => P (envTl ρ') ∧ Re (envTl ρ') (some (envHd ρ'))) es
      (fun ρ' y => R (envTl ρ') y)) :
    KESuppNF S ℓ MP w hw A P (.caseOpt ee en es) R := by
  by_cases hq : qFree KT (.caseOpt ee en es) = true
  · intro ρ hP y hy
    obtain ⟨hqen, hqs⟩ := Bool.and_eq_true_iff.1 hq
    obtain ⟨hqe, hqn⟩ := Bool.and_eq_true_iff.1 hqen
    rw [mem_supp_of_qFree hq hy]
    have hRe := he ρ hP _ (eval_mem_supp_of_qFree hqe ρ)
    rcases hee : ee.eval ρ with _ | x
    · rw [hee] at hRe
      have hev : (Expr.caseOpt ee en es).eval ρ = en.eval ρ := by
        simp only [Expr.eval, hee]
      rw [hev]
      exact hn ρ ⟨hP, hRe⟩ _ (eval_mem_supp_of_qFree hqn ρ)
    · rw [hee] at hRe
      have hev : (Expr.caseOpt ee en es).eval ρ = es.eval (.cons x ρ) := by
        simp only [Expr.eval, hee]
      rw [hev]
      exact hs (.cons x ρ) ⟨hP, hRe⟩ _ (eval_mem_supp_of_qFree hqs _)
  · exact KESuppNF.caseOpt_nq ee en es (Bool.eq_false_iff.2 hq) he hn hs

/-! ## §3. Computation-level congruence rules -/

/-- **`ret`** of any expression is the expression's `KESuppNF` (definitional). -/
theorem KSuppNF.ret {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop} {e : Expr KO Γ t}
    {R : Env Γ → t.denote → Prop} (he : KESuppNF S ℓ MP w hw A P e R) :
    KSuppNF S ℓ MP w hw A P (Comp.ret (I := e2eKeyIndTargetIface S ℓ Pt) e) R :=
  he

/-- **`Comp.ite`** with any condition. `Rb` is the condition's support post. -/
theorem KSuppNF.ite {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop} {b : Expr KO Γ .bool}
    {c d : Comp KO (e2eKeyIndTargetIface S ℓ Pt) Γ t}
    {Rb : Env Γ → Bool → Prop} {R : Env Γ → t.denote → Prop}
    (hb : KESuppNF S ℓ MP w hw A P b Rb)
    (hc : KSuppNF S ℓ MP w hw A (fun ρ => P ρ ∧ Rb ρ true) c R)
    (hd : KSuppNF S ℓ MP w hw A (fun ρ => P ρ ∧ Rb ρ false) d R) :
    KSuppNF S ℓ MP w hw A P (.ite b c d) R := by
  by_cases hq : qFree KT b = true
  · refine KSuppNF.ite_pure b (isPureE2EOp_of_qFree (keyIndSpec S) MP b hq)
      (hc.conseq (fun ρ hp => ⟨hp.1, ?_⟩) fun _ _ _ h => h)
      (hd.conseq (fun ρ hp => ⟨hp.1, ?_⟩) fun _ _ _ h => h)
    · have h := hb ρ hp.1 _ (eval_mem_supp_of_qFree hq ρ)
      rw [hp.2] at h
      exact h
    · have h := hb ρ hp.1 _ (eval_mem_supp_of_qFree hq ρ)
      rw [hp.2] at h
      exact h
  · exact KSuppNF.ite_nq b (Bool.eq_false_iff.2 hq) hb hc hd

/-- **`Comp.caseOpt`** with any scrutinee. `Re` is the scrutinee's support post. -/
theorem KSuppNF.caseOpt {a t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop} {e : Expr KO Γ (.opt a)}
    {n : Comp KO (e2eKeyIndTargetIface S ℓ Pt) Γ t}
    {s : Comp KO (e2eKeyIndTargetIface S ℓ Pt) (a :: Γ) t}
    {Re : Env Γ → Option a.denote → Prop} {R : Env Γ → t.denote → Prop}
    (he : KESuppNF S ℓ MP w hw A P e Re)
    (hn : KSuppNF S ℓ MP w hw A (fun ρ => P ρ ∧ Re ρ none) n R)
    (hs : KSuppNF S ℓ MP w hw A (fun ρ' => P (envTl ρ') ∧ Re (envTl ρ') (some (envHd ρ'))) s
      (fun ρ' y => R (envTl ρ') y)) :
    KSuppNF S ℓ MP w hw A P (.caseOpt e n s) R := by
  by_cases hq : qFree KT e = true
  · refine KSuppNF.caseOpt_pure e (isPureE2EOp_of_qFree (keyIndSpec S) MP e hq)
      (hn.conseq (fun ρ hp => ⟨hp.1, ?_⟩) fun _ _ _ h => h)
      (hs.conseq (fun ρ' hp => ⟨hp.1, ?_⟩) fun _ _ _ h => h)
    · have h := he ρ hp.1 _ (eval_mem_supp_of_qFree hq ρ)
      rw [hp.2] at h
      exact h
    · have h := he (envTl ρ') hp.1 _ (eval_mem_supp_of_qFree hq (envTl ρ'))
      rw [hp.2] at h
      exact h
  · exact KSuppNF.caseOpt_nq e (Bool.eq_false_iff.2 hq) he hn hs

end Rules

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong
