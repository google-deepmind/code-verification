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
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK

/-!
# qFree-agnostic congruence rules for `KSuppNF` / `KESuppNF` (`HaltedKindKSuppCong`, #66 Track B)

Untrusted, proofs only.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong

open _root_.MainSecurity (BitCodec)
open _root_.SignalPqxdh (Setup keyIndSpec)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Comp Env Expr Ty atomicE2EOps atomicSig e2eKeyIndTargetIface)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (lowerKindE_pair_nq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (isPureE2EOp_of_qFree)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (CSuppNF KSuppNF KESuppNF
  kESuppNF_iff_cSuppNF KSuppNF.ite_pure KSuppNF.ite_nq KSuppNF.caseOpt_pure
  KSuppNF.caseOpt_nq KESuppNF.ite_nq KESuppNF.caseOpt_nq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr (mem_supp_of_qFree
  eval_mem_supp_of_qFree)

section Rules

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}
  {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)} {Γ : List (Ty (atomicSig ℓ Pt))}

set_option hygiene false in
local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

set_option hygiene false in
local notation "KT" => modelRawTbl ℓ Pt (keyIndSpec S) MP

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
    cases hce : ec.eval ρ <;> rw [hce] at hRc
    · simpa only [Expr.eval, hce, Bool.false_eq_true, ↓reduceIte] using
        hb ρ ⟨hP, hRc⟩ _ (eval_mem_supp_of_qFree hqe ρ)
    · simpa only [Expr.eval, hce, ↓reduceIte] using
        ha ρ ⟨hP, hRc⟩ _ (eval_mem_supp_of_qFree hqt ρ)
  · exact KESuppNF.ite_nq ec ea eb (Bool.eq_false_iff.2 hq) hc ha hb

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
    rcases hee : ee.eval ρ with _ | x <;> rw [hee] at hRe
    · simpa only [Expr.eval, hee] using hn ρ ⟨hP, hRe⟩ _ (eval_mem_supp_of_qFree hqn ρ)
    · rw [show (Expr.caseOpt ee en es).eval ρ = es.eval (.cons x ρ) by simp only [Expr.eval, hee]]
      exact hs (.cons x ρ) ⟨hP, hRe⟩ _ (eval_mem_supp_of_qFree hqs _)
  · exact KESuppNF.caseOpt_nq ee en es (Bool.eq_false_iff.2 hq) he hn hs

theorem KSuppNF.ret {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop} {e : Expr KO Γ t}
    {R : Env Γ → t.denote → Prop} (he : KESuppNF S ℓ MP w hw A P e R) :
    KSuppNF S ℓ MP w hw A P (Comp.ret (I := e2eKeyIndTargetIface S ℓ Pt) e) R := he

theorem KSuppNF.ite {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop} {b : Expr KO Γ .bool}
    {c d : Comp KO (e2eKeyIndTargetIface S ℓ Pt) Γ t}
    {Rb : Env Γ → Bool → Prop} {R : Env Γ → t.denote → Prop}
    (hb : KESuppNF S ℓ MP w hw A P b Rb)
    (hc : KSuppNF S ℓ MP w hw A (fun ρ => P ρ ∧ Rb ρ true) c R)
    (hd : KSuppNF S ℓ MP w hw A (fun ρ => P ρ ∧ Rb ρ false) d R) :
    KSuppNF S ℓ MP w hw A P (.ite b c d) R := by
  by_cases hq : qFree KT b = true
  · exact KSuppNF.ite_pure b (isPureE2EOp_of_qFree (keyIndSpec S) MP b hq)
      (hc.conseq (fun ρ hp => ⟨hp.1, hp.2 ▸ hb ρ hp.1 _ (eval_mem_supp_of_qFree hq ρ)⟩) fun _ _ _ h => h)
      (hd.conseq (fun ρ hp => ⟨hp.1, hp.2 ▸ hb ρ hp.1 _ (eval_mem_supp_of_qFree hq ρ)⟩) fun _ _ _ h => h)
  · exact KSuppNF.ite_nq b (Bool.eq_false_iff.2 hq) hb hc hd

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
  · exact KSuppNF.caseOpt_pure e (isPureE2EOp_of_qFree (keyIndSpec S) MP e hq)
      (hn.conseq (fun ρ hp => ⟨hp.1, hp.2 ▸ he ρ hp.1 _ (eval_mem_supp_of_qFree hq ρ)⟩) fun _ _ _ h => h)
      (hs.conseq (fun ρ' hp => ⟨hp.1, hp.2 ▸ he (envTl ρ') hp.1 _ (eval_mem_supp_of_qFree hq (envTl ρ'))⟩)
        fun _ _ _ h => h)
  · exact KSuppNF.caseOpt_nq e (Bool.eq_false_iff.2 hq) he hn hs

end Rules

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong
