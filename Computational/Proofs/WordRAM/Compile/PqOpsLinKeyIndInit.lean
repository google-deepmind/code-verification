/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (statement dependencies)
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
-- proof-setup: allow-public-import (statement dependencies)
public import Computational.Proofs.WordRAM.Compile.PqSitesBudget
-- proof-setup: allow-public-import (statement dependencies)
public import Computational.Proofs.WordRAM.Compile.LenAIRfl
-- proof-setup: allow-public-import (statement dependencies)
public import Computational.Proofs.WordRAM.Compile.PqBlobOps
-- proof-setup: allow-public-import (statement dependencies)
public import Computational.Proofs.WordRAM.Compile.CompOpsBLemmas

/-!
# `opBlobB 2` / `opLinB` op filters: `init` of the 1-key KeyInd kind programs

`opBlobB_opLinB` (each `_lin` theorem follows from its `opBlobB 2` counterpart `_blob` by
`compOpsB_mono`), `compOpsB_dispatch` (the `dispatchKeyIndQ` weakenings preserve ops, by
`compOpsB_rename`), `sig_init_blob`, and `gdh_init_blob` via the
structural lemmas `gdhF_bern`, `gdhF_choose`, `gdhF_params` for the symbolic `if n = 0` branches.
-/

public section

namespace Computational.Proofs.WordRAM.Compile.PqOpsLinKeyIndInit

open _root_.ReductionDsl (Ty Expr Comp Iface pqAtomicSig pqAtomicOps pqKeyIndCodec)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (fgKeyInd1KeyGapDhKindAtomicProg
  gdh1KeyKindInitC initParams1KeyKindC sig1KeyKindBaseInit sig1KeyKindInitC
  sigKeyInd1KeyKindAtomicProg)
open Computational.Proofs.WordRAM.Compile.SitesBudgetV (compOpsB exprOpsB)
open Computational.Proofs.WordRAM.Compile.PqSitesBudget (opLinB)
open Computational.Proofs.WordRAM.Compile.PqBlobOps (opBlobB)
open Computational.Proofs.WordRAM.Compile.CompOpsBLemmas (compOpsB_bind compOpsB_iteD compOpsB_mono
  compOpsB_rename)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (dispatchKeyIndQ)

/-- The leaf-block filter is stronger than op-linearity. -/
theorem opBlobB_opLinB : ∀ o, opBlobB 2 o = true → opLinB o = true := by
  intro o h
  cases o <;> simp_all [opBlobB, opLinB]

/-- `compOpsB` through the 14-way `dispatchKeyIndQ`: the `compRename` weakenings are
    op-preserving, so only the scrutinee and the unweakened arms are checked. -/
theorem compOpsB_dispatch {p : pqAtomicOps.Op → Bool} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (S : SignalPqxdh.Setup) {Γ : List (Ty pqAtomicSig)}
    {R : Ty pqAtomicSig} {qE : Expr pqAtomicOps Γ ((pqKeyIndCodec S).Q)}
    {a1 : Comp pqAtomicOps I _ R} {a2 : Comp pqAtomicOps I _ R} {a3 : Comp pqAtomicOps I _ R}
    {a4 : Comp pqAtomicOps I _ R} {a5 : Comp pqAtomicOps I _ R} {a6 : Comp pqAtomicOps I _ R}
    {a7 : Comp pqAtomicOps I _ R} {a8 : Comp pqAtomicOps I _ R} {a9 : Comp pqAtomicOps I _ R}
    {a10 : Comp pqAtomicOps I _ R} {a11 : Comp pqAtomicOps I _ R} {a12 : Comp pqAtomicOps I _ R}
    {a13 : Comp pqAtomicOps I _ R} {a14 : Comp pqAtomicOps I _ R}
    (hq : exprOpsB p qE = true) (h1 : compOpsB p a1 = true) (h2 : compOpsB p a2 = true)
    (h3 : compOpsB p a3 = true) (h4 : compOpsB p a4 = true) (h5 : compOpsB p a5 = true)
    (h6 : compOpsB p a6 = true) (h7 : compOpsB p a7 = true) (h8 : compOpsB p a8 = true)
    (h9 : compOpsB p a9 = true) (h10 : compOpsB p a10 = true) (h11 : compOpsB p a11 = true)
    (h12 : compOpsB p a12 = true) (h13 : compOpsB p a13 = true) (h14 : compOpsB p a14 = true) :
    compOpsB p (dispatchKeyIndQ S qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14) = true := by
  simp [dispatchKeyIndQ, compOpsB, compOpsB_rename, Expr.v0, exprOpsB, *]

theorem sig_init_blob (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compOpsB (opBlobB 2) (sigKeyInd1KeyKindAtomicProg S b).init = true := by
  show compOpsB (opBlobB 2) (sig1KeyKindInitC S b) = true
  simp only [sig1KeyKindInitC, sig1KeyKindBaseInit,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV]
  split <;> as_aux_lemma => kernel_rfl

open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (Ext PT bindV chooseArm2C bernoulliRatioGdhC)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp)
open Computational.Proofs.SignalPqxdh.AtomicLift (mapComp tlSigDdhKeyInd)
open _root_.SignalPqxdh.LegacyCosted (pqxdhOps pqGapDhIface)

theorem gdhF_bern {Δ : List PT} (A B : Nat) :
    compOpsB (opBlobB 2) (mapComp tlSigDdhKeyInd (liftGdhComp (bernoulliRatioGdhC (Δ := Δ) A B)))
      = true := by
  unfold bernoulliRatioGdhC
  split
  · as_aux_lemma => kernel_rfl
  split
  · as_aux_lemma => kernel_rfl
  split <;> as_aux_lemma => kernel_rfl

theorem gdhF_choose {Γ₁ Δ : List PT} {α : PT} [Ext Γ₁ Δ] (w1 w2 : Nat)
    (c1 c2 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], Comp pqxdhOps pqGapDhIface Δ' α)
    (h1 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'],
      compOpsB (opBlobB 2) (mapComp tlSigDdhKeyInd (liftGdhComp (c1 (Δ' := Δ')))) = true)
    (h2 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'],
      compOpsB (opBlobB 2) (mapComp tlSigDdhKeyInd (liftGdhComp (c2 (Δ' := Δ')))) = true) :
    compOpsB (opBlobB 2) (mapComp tlSigDdhKeyInd
      (liftGdhComp (chooseArm2C (Γ₁ := Γ₁) (Δ := Δ) w1 w2 c1 c2))) = true := by
  unfold chooseArm2C
  split
  · exact h2
  split
  · exact h1
  exact compOpsB_bind (gdhF_bern w1 w2) (compOpsB_iteD rfl h1 h2)

theorem gdhF_params (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) {Γ₁ Δ : List PT}
    [Ext Γ₁ Δ] (uv : _root_.ReductionDsl.Var Γ₁ (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
      (_root_.SignalPqxdh.LegacyCosted.B 32))) :
    compOpsB (opBlobB 2) (mapComp tlSigDdhKeyInd
      (liftGdhComp (initParams1KeyKindC S b (Δ := Δ) uv))) = true := by
  unfold initParams1KeyKindC
  split
  · as_aux_lemma => kernel_rfl
  refine gdhF_choose _ _ _ _ ?_ ?_ <;> intros <;> refine gdhF_choose _ _ _ _ ?_ ?_ <;>
    intros <;> (split <;> as_aux_lemma => kernel_rfl)

theorem gdh_init_blob (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compOpsB (opBlobB 2) (fgKeyInd1KeyGapDhKindAtomicProg S b).init = true := by
  show compOpsB (opBlobB 2) (gdh1KeyKindInitC S b) = true
  refine compOpsB_bind ?_ (by as_aux_lemma => kernel_rfl)
  refine compOpsB_bind (by as_aux_lemma => kernel_rfl) ?_
  refine compOpsB_bind (gdhF_params S b _) (by as_aux_lemma => kernel_rfl)

theorem sig_init_lin (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compOpsB opLinB (sigKeyInd1KeyKindAtomicProg S b).init = true :=
  compOpsB_mono opBlobB_opLinB _ (sig_init_blob S b)

theorem gdh_init_lin (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compOpsB opLinB (fgKeyInd1KeyGapDhKindAtomicProg S b).init = true :=
  compOpsB_mono opBlobB_opLinB _ (gdh_init_blob S b)

end Computational.Proofs.WordRAM.Compile.PqOpsLinKeyIndInit
