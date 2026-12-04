/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KSuppNF`, `KESuppNF`, `CSuppNF` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr

/-!
# `KSuppNF` answer-predicate antitonicity and `sample` (`HaltedKindKSuppMono`, #66 Track B)

Untrusted, proofs only.

* `gsupp_anti_A`: if `A ⊆ A'` then `gsupp I A oa ⊆ gsupp I A' oa`. A smaller answer predicate gives
  a smaller guarded support.
* `CSuppNF.anti_A`, `KSuppNF.anti_A`, `KESuppNF.anti_A`: a triple proved under a larger `A'`
  transfers to any smaller `A`.
* `KSuppNF.ite_gen`, `KSuppNF.caseOpt_gen`: `ite` / `caseOpt` over an arbitrary condition /
  scrutinee (pure or tabled), forgetting its value.
* `KSuppNF.sample_pure`: source `sample` with a pure argument (support of the lowered sampler).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppMono

open _root_.MainSecurity (BitCodec)
open _root_.SignalPqxdh (Setup keyIndSpec)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open OracleComp OracleSpec
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty atomicE2EOps atomicSig
  e2eKeyIndTargetIface)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompileSim (run_simulateQ_ansGuard_inl
  run_simulateQ_ansGuard_inr)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireSpec)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (lowerKindC_sample_pure
  pureifyExpr_eval)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (CSuppNF KESuppNF KSuppNF
  kSuppNF_iff_cSuppNF CSuppNF.sample KSuppNF.conseq KSuppNF.ite_nq KSuppNF.ite_pure
  KSuppNF.caseOpt_nq KSuppNF.caseOpt_pure)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (isPureE2EOp_of_qFree)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envTl)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)

/-! ## §1. Generic antitonicity -/

section Generic

variable {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}

open Classical in
/-- Guarded support is monotone in the answer predicate. -/
theorem gsupp_anti_A {A A' : AnsPred I} (hA : ∀ g x y, A g x y → A' g x y) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) α) : gsupp I A oa ⊆ gsupp I A' oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ hz; exact hz
  | query_bind q mx ih =>
    intro z hz
    rcases q with u | ⟨g, x⟩
    · simp only [gsupp, Set.mem_ofPred_eq, run_simulateQ_ansGuard_inl,
        support_bind, Set.mem_iUnion] at hz ⊢
      obtain ⟨v, hv, hmx⟩ := hz
      exact ⟨v, hv, ih v hmx⟩
    · simp only [gsupp, Set.mem_ofPred_eq, run_simulateQ_ansGuard_inr,
        support_bind, Set.mem_iUnion] at hz ⊢
      obtain ⟨y, hy, hmx⟩ := hz
      refine ⟨y, hy, ?_⟩
      by_cases h1 : A g x y
      · rw [ite_eq_left h1] at hmx
        rw [ite_eq_left (hA g x y h1)]
        exact ih y hmx
      · rw [ite_eq_right h1] at hmx
        simp at hmx

/-- `CSuppNF` is antitone in `A`. -/
theorem CSuppNF.anti_A {A A' : AnsPred I} (hA : ∀ g x y, A g x y → A' g x y)
    {Γ : List (Ty S₀)} {t : Ty S₀} {P : Env Γ → Prop} {c : Comp O I Γ t}
    {R : Env Γ → t.denote → Prop} (h : CSuppNF A' P c R) : CSuppNF A P c R :=
  fun ρ hp y hy => h ρ hp y (gsupp_anti_A hA _ hy)

end Generic

/-! ## §2. `KSuppNF` / `KESuppNF` -/

section Kind

variable {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {hw : 0 < w}

set_option hygiene false in
/-- Local abbreviation for the E2E op set (section-variable capture). -/
local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

set_option hygiene false in
/-- Local abbreviation for the source interface (section-variable capture). -/
local notation "KI" => e2eKeyIndTargetIface S ℓ Pt

theorem KSuppNF.anti_A {A A' : AnsPred (compKindIface S ℓ Pt MP w hw)}
    (hA : ∀ g x y, A g x y → A' g x y) {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop} {c : Comp KO KI Γ t}
    {R : Env Γ → t.denote → Prop} (h : KSuppNF S ℓ MP w hw A' P c R) :
    KSuppNF S ℓ MP w hw A P c R :=
  CSuppNF.anti_A hA h

theorem KESuppNF.anti_A {A A' : AnsPred (compKindIface S ℓ Pt MP w hw)}
    (hA : ∀ g x y, A g x y → A' g x y) {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop} {e : Expr KO Γ t}
    {R : Env Γ → t.denote → Prop} (h : KESuppNF S ℓ MP w hw A' P e R) :
    KESuppNF S ℓ MP w hw A P e R :=
  CSuppNF.anti_A hA h

/-- Source `sample` with a pure argument. -/
theorem KSuppNF.sample_pure {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (s : (KI).smp.Samp)
    (e : Expr KO Γ ((KI).smp.sDom s)) (he : ExprOps IsPureE2EOp e)
    {R : Env Γ → ((KI).smp.sTy s).denote → Prop}
    (h : ∀ ρ, P ρ → ∀ y ∈ support ((compKindIface S ℓ Pt MP w hw).smp.samp s (e.eval ρ)), R ρ y) :
    KSuppNF S ℓ MP w hw A P (.sample s e) R := by
  refine kSuppNF_iff_cSuppNF.2 ?_
  rw [lowerKindC_sample_pure S ℓ MP w hw s e he]
  exact CSuppNF.sample _ _ fun ρ hp y hy =>
    h ρ hp y (Eq.mp (congrArg (fun z => y ∈ support ((compKindIface S ℓ Pt MP w hw).smp.samp s z))
      (pureifyExpr_eval e he ρ)) hy)

/-- `ite` over any condition (pure or tabled); both branches must hold from `P` alone. -/
theorem KSuppNF.ite_gen {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (b : Expr KO Γ .bool) {c d : Comp KO KI Γ t} {R : Env Γ → t.denote → Prop}
    (hc : KSuppNF S ℓ MP w hw A P c R) (hd : KSuppNF S ℓ MP w hw A P d R) :
    KSuppNF S ℓ MP w hw A P (.ite b c d) R := by
  cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) b
  · exact KSuppNF.ite_nq b hq (Rb := fun _ _ => True) (fun _ _ _ _ => trivial)
      (hc.conseq (fun _ h => h.1) fun _ _ _ h => h) (hd.conseq (fun _ h => h.1) fun _ _ _ h => h)
  · exact KSuppNF.ite_pure b (isPureE2EOp_of_qFree (keyIndSpec S) MP b hq)
      (hc.conseq (fun _ h => h.1) fun _ _ _ h => h) (hd.conseq (fun _ h => h.1) fun _ _ _ h => h)

/-- `caseOpt` over any scrutinee (pure or tabled), forgetting the scrutinee's value. -/
theorem KSuppNF.caseOpt_gen {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr KO Γ (.opt a)) {n : Comp KO KI Γ t} {s : Comp KO KI (a :: Γ) t}
    {R : Env Γ → t.denote → Prop}
    (hn : KSuppNF S ℓ MP w hw A P n R)
    (hs : KSuppNF S ℓ MP w hw A (fun ρ' => P (envTl ρ')) s (fun ρ' y => R (envTl ρ') y)) :
    KSuppNF S ℓ MP w hw A P (.caseOpt e n s) R := by
  cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) e
  · exact KSuppNF.caseOpt_nq e hq (Re := fun _ _ => True) (fun _ _ _ _ => trivial)
      (hn.conseq (fun _ h => h.1) fun _ _ _ h => h) (hs.conseq (fun _ h => h.1) fun _ _ _ h => h)
  · exact KSuppNF.caseOpt_pure e (isPureE2EOp_of_qFree (keyIndSpec S) MP e hq)
      (hn.conseq (fun _ h => h.1) fun _ _ _ h => h) (hs.conseq (fun _ h => h.1) fun _ _ _ h => h)

end Kind

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppMono
