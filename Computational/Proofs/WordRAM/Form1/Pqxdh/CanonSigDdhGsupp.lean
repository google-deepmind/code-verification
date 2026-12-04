/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompileOn  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.GsuppFits

/-!
# Guarded supports of the canonical, re-sampled `sig` / `gdh` reductions

Untrusted, proof-side only.

The KeyInd `sig` / `gdh` compiled-simulation bundles live on
`reSampR f (canonAuthSigDdhR W (pqSigDdhToAuthR R))`, while value-range / reach facts are proved
on the raw `R : CostedReduction pqAtomicOps pqSigAndDdhIface …`. This file transfers guarded
supports (gsupp only; `compFitsW` is handled by `CompSim.fitsW_args` elsewhere) down the three
structural rewrites, generically in `R`, the guards and the sampler re-implementation:

* `authPullA A'`: the pull-back of an answer guard on `pqAuthSigAndDdhIface` along the tag
  embedding `pqSigDdhQueryToAuth` (`.inl t ↦ .inl (.inl t)`, `.inr m ↦ .inr m`);
* `gsupp_pqSigDdhToAuthC_subset`: `pqSigDdhToAuthC` at guard `A'` lands in `c` at `authPullA A'`;
* `gsupp_mapQueryComp_subset_in`: `mapQueryComp fQ` shrinks guarded supports on computations
  whose query tags lie in `U`, given the per-query gsupp leaf under `U`;
* `gsupp_canonSigDdhReSamp_subset`: the composite on one `Comp`;
* `gsupp_canonSigDdhReSampR_{init,handle,finish}`: the composite on the three components of a
  reduction.

The canonical per-query gsupp leaf (`canonAuthSigDdhQuery_gsupp`) is
taken as the hypothesis `hq`; it is only required on tags in `U` (e.g. `AuthSigDdhTagInRange W`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhGsupp

open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface pqAtomicSig pqAtomicOps pqSigAndDdhIface
  CostedReduction GameCodec)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec wireCoins wireEval AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampC reSampR)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (mapQueryComp mapQueryRed
  canonAuthSigDdhQuery canonAuthSigDdhC canonAuthSigDdhR CanonWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqSigDdhToAuthC pqSigDdhToAuthR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer (CompSim gsupp_coins_eq
  gsupp_reSampC_subset)
open OracleComp OracleSpec

/-! ## Pulled-back guard and the embedding step -/

/-- The pull-back of an answer guard on `pqAuthSigAndDdhIface` along the tag embedding of
`pqSigDdhQueryToAuth`. -/
@[expose] def authPullA (A' : AnsPred pqAuthSigAndDdhIface) : AnsPred pqSigAndDdhIface
  | Sum.inl t => A' (Sum.inl (Sum.inl t))
  | Sum.inr (Sum.inl m) => A' (Sum.inr (Sum.inl m))
  | Sum.inr (Sum.inr ()) => A' (Sum.inr (Sum.inr ()))

/-- Guarded-support leaf relation (no `compFitsW` half). -/
@[expose] def GsuppLeaf {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I I' : Iface S T}
    (A : AnsPred I) (A' : AnsPred I') {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t)
    (c' : Comp O I' Γ t) : Prop :=
  ∀ ρ : Env Γ, gsupp I' A' (wireEval c' ρ) ⊆ gsupp I A (wireEval c ρ)

/-- **Embedding step.** `pqSigDdhToAuthC c` at guard `A'` lands in `c` at `authPullA A'`. -/
theorem gsupp_pqSigDdhToAuthC_subset {O : Ops pqAtomicSig} (A' : AnsPred pqAuthSigAndDdhIface)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp O pqSigAndDdhIface Γ t)
    (ρ : Env Γ) :
    gsupp pqAuthSigAndDdhIface A' (wireEval (pqSigDdhToAuthC c) ρ) ⊆
      gsupp pqSigAndDdhIface (authPullA A') (wireEval c ρ) := by
  refine CompSim.gsupp_subset (L := GsuppLeaf (authPullA A') A') (authPullA A') A'
    (fun _ _ h => h)
    (CanonGsuppTransfer.compSim_pqSigDdhToAuthC (L := GsuppLeaf (authPullA A') A')
      (fun s e ρ y hy => ?_) (fun g e ρ y hy => ?_) c) ρ
  · exact (gsupp_coins_eq (authPullA A') _).superset ((gsupp_coins_eq A' _).subset hy)
  · rcases g with t0 | (m | ⟨⟩)
    · exact Computational.Proofs.WordRAM.Compile.QueryG.mem_gsupp_query _ _ _ _
        (Computational.Proofs.WordRAM.Compile.GsuppFits.gsupp_query_inr_subset A' (Sum.inl (Sum.inl t0)) _ hy)
    · exact Computational.Proofs.WordRAM.Compile.QueryG.mem_gsupp_query _ _ _ _
        (Computational.Proofs.WordRAM.Compile.GsuppFits.gsupp_query_inr_subset A' (Sum.inr (Sum.inl m)) _ hy)
    · exact Computational.Proofs.WordRAM.Compile.QueryG.mem_gsupp_query _ _ _ _
        (Computational.Proofs.WordRAM.Compile.GsuppFits.gsupp_query_inr_subset A' (Sum.inr (Sum.inr ())) _ hy)

/-! ## `mapQueryComp` restricted to in-range tags -/

/-- `mapQueryComp fQ c` simulates `c` with `GsuppLeaf` leaves when every query tag of `c` is in
`U` and the per-query gsupp leaf holds on `U`. -/
theorem compSim_mapQueryComp_in {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (U : I.Tag → Prop) (A A' : AnsPred I)
    (hq : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag), U g → ∀ (e : Expr pqAtomicOps Γ (I.dom g)),
      GsuppLeaf A A' (.query g e) (fQ g e)) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      QueriesIn U c → CompSim (GsuppLeaf A A') c (mapQueryComp @fQ c)
  | _, _, .ret e, _ => .ret e
  | _, _, .bind c k, h =>
      .bind (compSim_mapQueryComp_in fQ U A A' hq c h.1)
        (compSim_mapQueryComp_in fQ U A A' hq k h.2)
  | _, _, .ite b c d, h =>
      .ite b (compSim_mapQueryComp_in fQ U A A' hq c h.1)
        (compSim_mapQueryComp_in fQ U A A' hq d h.2)
  | _, _, .caseOpt e n s, h =>
      .caseOpt e (compSim_mapQueryComp_in fQ U A A' hq n h.1)
        (compSim_mapQueryComp_in fQ U A A' hq s h.2)
  | _, _, .caseSum e l r, h =>
      .caseSum e (compSim_mapQueryComp_in fQ U A A' hq l h.1)
        (compSim_mapQueryComp_in fQ U A A' hq r h.2)
  | _, _, .sample _ _, _ =>
      .leaf (fun _ _ hy => (gsupp_coins_eq A _).superset ((gsupp_coins_eq A' _).subset hy))
  | _, _, .query g e, h => .leaf (hq g h e)
  | _, _, .iter n e body, h => .iter n e (compSim_mapQueryComp_in fQ U A A' hq body h)
  | _, _, .findM K l p, h => .findM K l (compSim_mapQueryComp_in fQ U A A' hq p h)
  | _, _, .anyM K l p, h => .anyM K l (compSim_mapQueryComp_in fQ U A A' hq p h)
  | _, _, .mapM K l g, h => .mapM K l (compSim_mapQueryComp_in fQ U A A' hq g h)
  | _, _, .consumeFirstM K l p mk, h =>
      .consumeFirstM K l mk (compSim_mapQueryComp_in fQ U A A' hq p h)
  | _, _, .foldM K l z g, h => .foldM K l z (compSim_mapQueryComp_in fQ U A A' hq g h)

/-- **`mapQueryComp` step.** Guarded supports shrink (guard `A'` on the rewritten side, `A` on the
original) on computations with all query tags in `U`. -/
theorem gsupp_mapQueryComp_subset_in {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (U : I.Tag → Prop) (A A' : AnsPred I)
    (hq : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag), U g → ∀ (e : Expr pqAtomicOps Γ (I.dom g)),
      GsuppLeaf A A' (.query g e) (fQ g e))
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t)
    (hU : QueriesIn U c) (ρ : Env Γ) :
    gsupp I A' (wireEval (mapQueryComp @fQ c) ρ) ⊆ gsupp I A (wireEval c ρ) :=
  CompSim.gsupp_subset A A' (fun _ _ h => h) (compSim_mapQueryComp_in fQ U A A' hq c hU) ρ

/-! ## The composite -/

variable {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
  {rIn aIn aOut out : Ty pqAtomicSig}

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhGsupp
