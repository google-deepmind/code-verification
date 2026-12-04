/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimFinDynX  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXBase  -- proof-setup: allow-public-import

/-!
# `.finish` of `canonAuMkR`: canonicalizer elimination (`AuthMkSimFinTop`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

The only queries in `(prfMsgKeys1KeyKindProgH S b).finish` are `.pow8` / `.x25519Base`, on which
`canonPrfMkQuery` is the identity, so `canonPrfMkC tightWidths` fixes the finish syntactically.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimFinTop

open _root_.ReductionDsl (Comp Env Expr Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Costed (pqPrfMkIface)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (mapQueryComp canonPrfMkC tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuMkR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (prfMsgKeys1KeyKindProgH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (compRename_queriesIn)
open Computational.Proofs.SignalPqxdh.AtomicLift (mapComp)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatPrfMkG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXBase (MkStTy auMkAns)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (prfMsgKeysFinishDsl liftPrimComp
  finalizeAuthFixedDsl finalizeAuthFixedBodyDsl allHonestEcPksAuthDslK queryPrim letV)

/-- `mapQueryComp fQ` fixes every computation all of whose queries satisfy `U`, provided `fQ` is the
bare query on `U`-tags. -/
theorem mapQueryComp_eq_self {ι : Type} {T : _root_.OracleSpec ι}
    {I : _root_.ReductionDsl.Iface pqAtomicSig T}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (U : I.Tag → Prop)
    (hU : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag) (e : Expr pqAtomicOps Γ (I.dom g)),
      U g → fQ g e = .query g e) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      QueriesIn U c → mapQueryComp fQ c = c := by
  intro Γ t c
  induction c with
  | ret _ | sample _ _ => intro _; rfl
  | query g e => intro h; exact hU g e h
  | bind _ _ ih1 ih2 => intro h; exact congrArg₂ Comp.bind (ih1 h.1) (ih2 h.2)
  | ite _ _ _ ih1 ih2 => intro h; exact congrArg₂ (Comp.ite _) (ih1 h.1) (ih2 h.2)
  | caseOpt _ _ _ ih1 ih2 => intro h; exact congrArg₂ (Comp.caseOpt _) (ih1 h.1) (ih2 h.2)
  | caseSum _ _ _ ih1 ih2 => intro h; exact congrArg₂ (Comp.caseSum _) (ih1 h.1) (ih2 h.2)
  | iter n _ _ ih => intro h; exact congrArg (Comp.iter n _) (ih h)
  | findM K _ _ ih => intro h; exact congrArg (Comp.findM K _) (ih h)
  | anyM K _ _ ih => intro h; exact congrArg (Comp.anyM K _) (ih h)
  | mapM K _ _ ih => intro h; exact congrArg (Comp.mapM K _) (ih h)
  | consumeFirstM K _ _ _ ih => intro h; exact congrArg (fun q => Comp.consumeFirstM K _ q _) (ih h)
  | foldM K _ _ _ ih => intro h; exact congrArg (Comp.foldM K _ _) (ih h)

/-- The finish-phase query tags: `.pow8` and `.x25519Base`. -/
@[expose] def FinTag : pqPrfMkIface.Tag → Prop
  | .inl (.inl .pow8) => True
  | .inl (.inl .x25519Base) => True
  | _ => False

theorem canonPrfMkC_eq_self {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfMkIface Γ t) (h : QueriesIn FinTag c) :
    canonPrfMkC tightWidths c = c := by
  refine mapQueryComp_eq_self _ FinTag ?_ c h
  intro Γ g e hg
  rcases g with (t0 | t0) | s
  · cases t0 <;> first | rfl | exact hg.elim
  · exact hg.elim
  · exact hg.elim

theorem canonAuMkR_finish_eq (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    (canonAuMkR S b w hw).finish =
      reSampC (pqBaseSampFn w hw) (canonPrfMkC tightWidths (prfMsgKeys1KeyKindProgH S b).finish) :=
  rfl

theorem finish_queriesIn (S : Setup) (b : QueryBudget) :
    QueriesIn FinTag (prfMsgKeys1KeyKindProgH S b).finish := by
  refine ⟨trivial, (compRename_queriesIn _ _ _).2 ⟨trivial, (compRename_queriesIn _ _ _).2 ?_⟩⟩
  simp [prfMsgKeysFinishDsl, liftPrimComp, mapComp, finalizeAuthFixedDsl, finalizeAuthFixedBodyDsl,
    allHonestEcPksAuthDslK, queryPrim, QueriesIn, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Computational.Proofs.SignalPqxdh.AtomicLift.tlPrfMk, Computational.Proofs.SignalPqxdh.AtomicLift.mapAuthPrimQuery,
    Computational.Proofs.SignalPqxdh.AtomicLift.mapSampCast, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.samplePrim, FinTag]
  exact trivial

/-- Canonicalizer-free form of the `canonAuMkR` finish. -/
theorem canonAuMkR_finish_eq_reSamp (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    (canonAuMkR S b w hw).finish =
      reSampC (pqBaseSampFn w hw) (prfMsgKeys1KeyKindProgH S b).finish := by
  rw [canonAuMkR_finish_eq, canonPrfMkC_eq_self _ (finish_queriesIn S b)]

/-- **`exactX` transfer**: the finish cost of `canonAuMkR` is the cost of the bare re-sampled
program `reSampC f (prfMsgKeys1KeyKindProgH S b).finish` (no canonicalizer). -/
theorem canonAuMkR_finish_exactX_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw6 : 6 ≤ w)
    (ρ : Env [MkStTy, .bool]) :
    exactX (auMkAns w (by omega)) (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap)
        (canonAuMkR S b w (by omega)).finish ρ =
      exactX (auMkAns w (by omega)) (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap)
        (reSampC (pqBaseSampFn w (by omega)) (prfMsgKeys1KeyKindProgH S b).finish) ρ := by
  rw [canonAuMkR_finish_eq_reSamp]
  rfl

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimFinTop
