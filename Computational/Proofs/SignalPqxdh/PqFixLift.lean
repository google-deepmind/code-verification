/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.PqFixRename -- proof-setup: allow-public-import

/-!
# Fixed-width operator side conditions for lifted legacy reductions

**Checked by Lean.** Reduces `allOpsE pqFixOkE` on a lifted program `mapComp tl c` to the legacy
argument predicate `legFixOkE` on `c`: only over-long byte literals and statically unbounded
varints are rejected, so the legacy check is a small structural computation that does not
traverse the atomic translation.
-/

public section

set_option autoImplicit false

open Computational.Proofs.SignalPqxdh.AtomicLift (AtomicIface TagLift aop embedTy finKeyIndQToNatExpr liftAuth1Stage liftAuth2Stage liftKeyInd1Stage liftKeyInd2Stage mapComp mapExpr mapOpExpr mapSamp mapSampH tlAuthEufCma tlAuthGapDh tlAuthPrim tlEufCmaKeyInd tlGapDhKeyInd tlPrfHmac tlPrfMk tlPrimKeyInd tlSigDdhKeyInd)
open ReductionDsl (Comp CostedReduction Expr Iface TwoStageCostedReduction Ty pqAtomicOps pqAtomicSig pqKeyIndCodec)
open SignalPqxdh.LegacyCosted (pqSig pqxdhOps)

namespace Computational.Proofs.SignalPqxdh.PqFixLift

open Computational.Proofs.ReductionDsl.RunFixFits (OpArgPred)
open Computational.Proofs.SignalPqxdh.PqFixFacts (pqFixOk pqFixOkE pqLenBound pqNatArgBound)

open OracleSpec
open _root_.ReductionDsl (Sig Ty Var Ops Expr Comp Iface CostedReduction TwoStageCostedReduction GameCodec pqAtomicSig pqAtomicOps pqKeyIndCodec)
open Computational.Proofs.ReductionDsl.RunFixFits (OpArgPred)
open Computational.Proofs.SignalPqxdh.PqFixFacts (pqFixOkE pqFixOk pqNatArgBound pqLenBound)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps BOp UOp)

/-- Static bound on a legacy `.nat` operand: `len w` (at most `w`) or a literal. -/
@[expose] def legLenBound : pqxdhOps.Op → Option ℕ
  | .inl (.len w) => some (w : ℕ)
  | _ => Option.none

@[expose] def legNatArgBound : {Γ : List (Ty pqSig)} → {t : Ty pqSig} →
    Expr pqxdhOps Γ t → Option ℕ
  | _, _, .op o _ => legLenBound o
  | _, _, .nat k => some k
  | _, _, _ => Option.none

/-- Legacy argument predicate matching `pqFixOkE` through `mapOpExpr`. -/
@[expose] def legFixOkE : OpArgPred pqxdhOps := fun {_} (o : pqxdhOps.Op) a =>
  match o, a with
  | .inl (.lit w v), _ => decide (v.length ≤ (w : ℕ))
  | .inl .varint, a =>
    match legNatArgBound a with
    | some w => decide (w < 2 ^ 64)
    | Option.none => false
  | _, _ => true

theorem pqNatArgBound_mapExpr {Γ : List (Ty pqSig)} {t : Ty pqSig} (a : Expr pqxdhOps Γ t) :
    pqNatArgBound (mapExpr a) = legNatArgBound a := by
  cases a with
  | op o b =>
    rcases o with p | p <;> cases p <;> rfl
  | _ => rfl

theorem mapExpr_allOpsE {Γ : List (Ty pqSig)} {t : Ty pqSig} (e : Expr pqxdhOps Γ t) :
    (mapExpr e).allOpsE pqFixOkE = e.allOpsE legFixOkE := by
  induction e with
  | op o a ih =>
    have hb := pqNatArgBound_mapExpr a
    rcases o with p | p <;> cases p <;>
      simp only [mapExpr, mapOpExpr, aop, _root_.ReductionDsl.Expr.allOpsE, pqFixOkE, legFixOkE, pqFixOk] <;>
      first
      | exact congrArg _ ih
      | exact congrArg₂ (· && ·)
          (congrArg (fun o : Option ℕ => match o with
            | some w => decide (w < 2 ^ 64)
            | Option.none => false) hb) ih
  | _ => simp only [mapExpr, _root_.ReductionDsl.Expr.allOpsE, *]

theorem mapSamp_allOpsE {ι : Type} {T : OracleSpec ι} (A : AtomicIface T)
    {Γ : List (Ty pqAtomicSig)} (s : SignalPqxdh.LegacyCosted.PSamp) :
    (mapSamp A (Γ := Γ) s).allOpsE pqFixOkE = true := by
  cases s <;> rfl

theorem mapSampH_allOpsE {ι : Type} {T : OracleSpec ι}
    {I : Iface pqSig T} (A : AtomicIface T)
    (hsmp : I.smp = SignalPqxdh.LegacyCosted.pqSamplers)
    {Γ : List (Ty pqAtomicSig)} (s : I.smp.Samp) :
    (mapSampH A hsmp (Γ := Γ) s).allOpsE pqFixOkE = true := by
  revert hsmp s
  rcases I with ⟨_, _, _, _, _, _, _, _, smp⟩
  intro hsmp
  dsimp only at hsmp ⊢
  cases hsmp
  intro s
  exact mapSamp_allOpsE A s

/-- Every lifted query of `tl` is `pqFixOkE`-clean whenever its operand is. -/
@[expose] def QueryFixOk {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {A : AtomicIface T}
    (tl : TagLift I A) : Prop :=
  ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag) (e : Expr pqAtomicOps Γ (embedTy (I.dom g))),
    e.allOpsE pqFixOkE = true → (tl.mapQuery g e).allOpsE pqFixOkE = true

theorem mapComp_allOpsE {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {A : AtomicIface T}
    {tl : TagLift I A} (htl : QueryFixOk tl) {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps I Γ t) (h : c.allOpsE legFixOkE = true) :
    (mapComp tl c).allOpsE pqFixOkE = true := by
  induction c with
  | sample s e =>
    exact mapSampH_allOpsE A tl.hsmp s
  | query g e =>
    simp only [_root_.ReductionDsl.Comp.allOpsE] at h
    exact htl g _ ((mapExpr_allOpsE e).trans h)
  | _ =>
    simp only [_root_.ReductionDsl.Comp.allOpsE, Bool.and_eq_true] at h
    simp only [mapComp, _root_.ReductionDsl.Comp.allOpsE, mapExpr_allOpsE, Bool.and_eq_true] at *
    first
    | exact h
    | (refine ⟨?_, ?_⟩ <;> simp_all)

/-! ## Query lifts -/

theorem queryFixOk_tlPrimKeyInd : QueryFixOk tlPrimKeyInd := by
  intro Γ g e he
  cases g <;> first | exact he | rfl

theorem queryFixOk_tlSigDdhKeyInd : QueryFixOk tlSigDdhKeyInd := by
  intro Γ g e he
  rcases g with t | t <;> (try cases t) <;> first | exact he | rfl

theorem queryFixOk_tlEufCmaKeyInd : QueryFixOk tlEufCmaKeyInd := by
  intro Γ g e he
  rcases g with t | t <;> (try cases t) <;> first | exact he | rfl

theorem queryFixOk_tlGapDhKeyInd : QueryFixOk tlGapDhKeyInd := by
  intro Γ g e he
  rcases g with t | t <;> (try cases t) <;> first | exact he | rfl

theorem queryFixOk_tlAuthPrim : QueryFixOk tlAuthPrim := by
  intro Γ g e he
  cases g <;> exact he

theorem queryFixOk_tlAuthEufCma : QueryFixOk tlAuthEufCma := by
  intro Γ g e he
  rcases g with t | t <;> (try cases t) <;> exact he

theorem queryFixOk_tlAuthGapDh : QueryFixOk tlAuthGapDh := by
  intro Γ g e he
  rcases g with t | t <;> (try cases t) <;> exact he

theorem queryFixOk_tlPrfMk : QueryFixOk tlPrfMk := by
  intro Γ g e he
  rcases g with t | t <;> (try cases t) <;> exact he

theorem queryFixOk_tlPrfHmac : QueryFixOk tlPrfHmac := by
  intro Γ g e he
  rcases g with t | t <;> (try cases t) <;> exact he

/-! ## Stage lifters -/

theorem finKeyIndQToNatExpr_allOpsE (S : SignalPqxdh.Setup) {σ : Ty pqAtomicSig} :
    (finKeyIndQToNatExpr S (Γ := [σ, (pqKeyIndCodec S).Q]) .v1).allOpsE pqFixOkE = true := rfl

theorem liftKeyInd1Stage_allOpsE {ι : Type} {T : OracleSpec ι}
    {I : Iface pqSig T} {A : AtomicIface T} {tl : TagLift I A} (htl : QueryFixOk tl)
    (S : SignalPqxdh.Setup) {rIn out : Ty pqSig}
    (R : CostedReduction pqxdhOps I (SignalPqxdh.keyIndSpec S)
      (SignalPqxdh.LegacyCosted.keyIndCodec S) rIn .unit .bool out)
    (h : R.allOpsE legFixOkE = true) :
    (liftKeyInd1Stage tl S R).allOpsE pqFixOkE = true := by
  simp only [_root_.ReductionDsl.CostedReduction.allOpsE, Bool.and_eq_true] at h ⊢
  refine ⟨mapComp_allOpsE htl _ h.1, ?_, mapComp_allOpsE htl _ h.2.2⟩
  refine Bool.and_eq_true_iff.mpr ⟨finKeyIndQToNatExpr_allOpsE S, ?_⟩
  exact (PqFixRename.compRename_allOpsE_pqFixOkE _ _).trans (mapComp_allOpsE htl _ h.2.1)

theorem liftAuth1Stage_allOpsE {ι : Type} {T : OracleSpec ι}
    {I : Iface pqSig T} {A : AtomicIface T} {tl : TagLift I A} (htl : QueryFixOk tl)
    (S : SignalPqxdh.Setup) {rIn out : Ty pqSig}
    (R : CostedReduction pqxdhOps I (SignalPqxdh.authSpec S)
      (SignalPqxdh.LegacyCosted.authCodec S) rIn .unit .bool out)
    (h : R.allOpsE legFixOkE = true) :
    (liftAuth1Stage tl S R).allOpsE pqFixOkE = true := by
  simp only [_root_.ReductionDsl.CostedReduction.allOpsE, Bool.and_eq_true] at h ⊢
  exact ⟨mapComp_allOpsE htl _ h.1, mapComp_allOpsE htl _ h.2.1, mapComp_allOpsE htl _ h.2.2⟩

theorem liftKeyInd2Stage_allOpsE {ι : Type} {T : OracleSpec ι}
    {I : Iface pqSig T} {A : AtomicIface T} {tl : TagLift I A} (htl : QueryFixOk tl)
    (S : SignalPqxdh.Setup) {rIn ch rIn2 out : Ty pqSig}
    (R : TwoStageCostedReduction pqxdhOps I (SignalPqxdh.keyIndSpec S)
      (SignalPqxdh.LegacyCosted.keyIndCodec S) rIn .unit .bool ch rIn2 out)
    (h : R.allOpsE legFixOkE = true) :
    (liftKeyInd2Stage tl S R).allOpsE pqFixOkE = true := by
  simp only [_root_.ReductionDsl.TwoStageCostedReduction.allOpsE, Bool.and_eq_true] at h ⊢
  refine ⟨mapComp_allOpsE htl _ h.1, ?_, ?_, mapComp_allOpsE htl _ h.2.2.2.1,
    mapComp_allOpsE htl _ h.2.2.2.2.1, mapComp_allOpsE htl _ h.2.2.2.2.2⟩
  · refine Bool.and_eq_true_iff.mpr ⟨finKeyIndQToNatExpr_allOpsE S, ?_⟩
    exact (PqFixRename.compRename_allOpsE_pqFixOkE _ _).trans (mapComp_allOpsE htl _ h.2.1)
  · refine Bool.and_eq_true_iff.mpr ⟨finKeyIndQToNatExpr_allOpsE S, ?_⟩
    exact (PqFixRename.compRename_allOpsE_pqFixOkE _ _).trans (mapComp_allOpsE htl _ h.2.2.1)

theorem liftAuth2Stage_allOpsE {ι : Type} {T : OracleSpec ι}
    {I : Iface pqSig T} {A : AtomicIface T} {tl : TagLift I A} (htl : QueryFixOk tl)
    (S : SignalPqxdh.Setup) {rIn ch rIn2 out : Ty pqSig}
    (R : TwoStageCostedReduction pqxdhOps I (SignalPqxdh.authSpec S)
      (SignalPqxdh.LegacyCosted.authCodec S) rIn .unit .bool ch rIn2 out)
    (h : R.allOpsE legFixOkE = true) :
    (liftAuth2Stage tl S R).allOpsE pqFixOkE = true := by
  simp only [_root_.ReductionDsl.TwoStageCostedReduction.allOpsE, Bool.and_eq_true] at h ⊢
  exact ⟨mapComp_allOpsE htl _ h.1, mapComp_allOpsE htl _ h.2.1, mapComp_allOpsE htl _ h.2.2.1,
    mapComp_allOpsE htl _ h.2.2.2.1, mapComp_allOpsE htl _ h.2.2.2.2.1,
    mapComp_allOpsE htl _ h.2.2.2.2.2⟩

end Computational.Proofs.SignalPqxdh.PqFixLift
