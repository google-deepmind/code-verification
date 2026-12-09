/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseFix -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.LegFixOkBase
import Computational.Proofs.SignalPqxdh.PqFixRename
import Computational.Proofs.WordRAM.Compile.LenAIRfl

/-!
# `allOpsE legFixOkE` / `pqFixOkE` Lemmas for `AuthM5KBaseH` and `AuthShadowWrapH`

Proves fixed-width operator side conditions for every hoisted Audit M5 building block in
`AuthM5KBaseH` (`prepareAuthM5SendHC`, `finishAuthM5SendNoPHC`, `finishNonIdealSendHC`,
`finishUnifSendHC`, `prepareAuthM5RecvHC`) and for the `AuthShadowWrapH` combinators
(`shadowArmC`, `shadowFstC`, `shadowInitC`, `shadowBindC`, `shadowBind2C`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHFix

open _root_.SignalPqxdh (Setup authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface B)
open _root_.ReductionDsl (Ty Var Expr Comp Iface pqAtomicSig pqAtomicOps)
open _root_.Computational.Proofs.SignalPqxdh.PqFixFacts (pqFixOkE)
open _root_.Computational.Proofs.SignalPqxdh.PqFixLift (legFixOkE)
open _root_.Computational.Proofs.SignalPqxdh.PqFixRename (compRename_allOpsE_pqFixOkE)
open _root_.Computational.Proofs.SignalPqxdh.LegFixOkBase (allOpsE_bind_of)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext msgKeysTy idealShadowTy sendQTy recvQTy)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (
  shadowArmC shadowFstC shadowInitC shadowBindC shadowBind2C)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5StateTy preparedM5SendTy)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (
  prepareAuthM5SendHC finishAuthM5SendNoPHC finishNonIdealSendHC finishUnifSendHC
  prepareAuthM5RecvHC)

/-! ## `AuthShadowWrapH` fixed-width preservation -/

theorem shadowArmC_allOpsE {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T}
    {a σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (arm : Comp pqAtomicOps I (a :: σR :: Γ) (.prod r σR))
    (h : arm.allOpsE pqFixOkE = true) :
    (shadowArmC (sh := sh) arm).allOpsE pqFixOkE = true := by
  simp only [shadowArmC, Comp.allOpsE, Expr.allOpsE, Bool.and_true, Bool.true_and]
  exact (compRename_allOpsE_pqFixOkE _ _).trans h

theorem shadowFstC_allOpsE {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T}
    {σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqAtomicOps I (σR :: Γ) r)
    (h : c.allOpsE pqFixOkE = true) :
    (shadowFstC (sh := sh) c).allOpsE pqFixOkE = true := by
  simp only [shadowFstC, Comp.allOpsE, Expr.allOpsE, Bool.true_and]
  exact (compRename_allOpsE_pqFixOkE _ _).trans h

theorem shadowInitC_allOpsE {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T}
    {u σR sh : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqAtomicOps I Γ (.prod u σR))
    (sh0 : Expr pqAtomicOps (.prod u σR :: Γ) sh)
    (hc : c.allOpsE pqFixOkE = true) (hsh : sh0.allOpsE pqFixOkE = true) :
    (shadowInitC c sh0).allOpsE pqFixOkE = true := by
  simp only [shadowInitC, Comp.allOpsE, Expr.allOpsE, hc, hsh, Bool.and_self]

theorem shadowBindC_allOpsE {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T}
    {a σR sh t r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (pre : Comp pqAtomicOps I (a :: σR :: sh :: Γ) (.prod t sh))
    (post : Comp pqAtomicOps I (t :: a :: σR :: Γ) (.prod r σR))
    (hpre : pre.allOpsE pqFixOkE = true) (hpost : post.allOpsE pqFixOkE = true) :
    (shadowBindC pre post).allOpsE pqFixOkE = true := by
  simp only [shadowBindC, Comp.allOpsE, Expr.allOpsE, Bool.and_true, Bool.true_and,
    Bool.and_eq_true]
  exact ⟨(compRename_allOpsE_pqFixOkE _ _).trans hpre,
    (compRename_allOpsE_pqFixOkE _ _).trans hpost⟩

theorem shadowBind2C_allOpsE {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T}
    {a σR sh t r₁ r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (pre : Comp pqAtomicOps I (a :: σR :: sh :: Γ) (.prod t sh))
    (post1 : Comp pqAtomicOps I (t :: a :: σR :: Γ) r₁)
    (post2 : Comp pqAtomicOps I (r₁ :: a :: σR :: Γ) (.prod r σR))
    (hpre : pre.allOpsE pqFixOkE = true)
    (hpost1 : post1.allOpsE pqFixOkE = true)
    (hpost2 : post2.allOpsE pqFixOkE = true) :
    (shadowBind2C pre post1 post2).allOpsE pqFixOkE = true := by
  simp only [shadowBind2C, Comp.allOpsE, Expr.allOpsE, Bool.and_true, Bool.true_and,
    Bool.and_eq_true]
  exact ⟨(compRename_allOpsE_pqFixOkE _ _).trans hpre,
    (compRename_allOpsE_pqFixOkE _ _).trans hpost1,
    (compRename_allOpsE_pqFixOkE _ _).trans hpost2⟩

/-! ## `AuthM5KBaseH` `legFixOkE` lemmas -/

theorem prepareAuthM5SendHC_legFixOkE (checkAuth : Bool) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (idealFreshAead : Expr pqxdhOps Δ .bool)
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (hId : idealFreshAead.allOpsE legFixOkE = true) :
    (prepareAuthM5SendHC checkAuth S K_on K_ro opk idealFreshAead mst x).allOpsE legFixOkE = true := by
  unfold prepareAuthM5SendHC
  refine allOpsE_bind_of (by simp only [Comp.allOpsE, hId]) ?_
  cases checkAuth <;> cases opk
  · as_aux_lemma => kernel_rfl
  · as_aux_lemma => kernel_rfl
  · as_aux_lemma => kernel_rfl
  · as_aux_lemma => kernel_rfl

theorem finishAuthM5SendNoPHC_legFixOkE {Γ : List PT}
    (p : Expr pqxdhOps Γ preparedM5SendTy)
    (mkSeed ck1_1 : Expr pqxdhOps Γ (B 32))
    (spqrSalt? : Expr pqxdhOps Γ (.opt (B 32)))
    (pqMsg : Expr pqxdhOps Γ (B authMaxWireLen))
    (mk : Expr pqxdhOps Γ msgKeysTy)
    (ad : Expr pqxdhOps Γ (B 8318))
    (aeadCt : Expr pqxdhOps Γ (B authMaxWireLen))
    (msgPlain : Expr pqxdhOps Γ (B authMaxMsgLen))
    (mst : Expr pqxdhOps Γ authM5StateTy)
    (sh : Expr pqxdhOps Γ idealShadowTy)
    (h1 : p.allOpsE legFixOkE = true) (h2 : mkSeed.allOpsE legFixOkE = true)
    (h3 : ck1_1.allOpsE legFixOkE = true) (h4 : spqrSalt?.allOpsE legFixOkE = true)
    (h5 : pqMsg.allOpsE legFixOkE = true) (h6 : mk.allOpsE legFixOkE = true)
    (h7 : ad.allOpsE legFixOkE = true) (h8 : aeadCt.allOpsE legFixOkE = true)
    (h9 : msgPlain.allOpsE legFixOkE = true) (h10 : mst.allOpsE legFixOkE = true)
    (h11 : sh.allOpsE legFixOkE = true) :
    (finishAuthM5SendNoPHC p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain mst sh).allOpsE
      legFixOkE = true := by
  unfold finishAuthM5SendNoPHC
  refine allOpsE_bind_of
    (by simp only [Comp.allOpsE, Expr.allOpsE, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      Bool.and_self]) ?_
  as_aux_lemma => kernel_rfl

theorem finishNonIdealSendHC_legFixOkE {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (finishNonIdealSendHC p mst sh (Δ := Δ)).allOpsE legFixOkE = true := by
  as_aux_lemma => kernel_rfl

theorem finishUnifSendHC_legFixOkE {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (nonB2 : Var Γ₃ (.list (B 32))) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (finishUnifSendHC p mst nonB2 sh (Δ := Δ)).allOpsE legFixOkE = true := by
  as_aux_lemma => kernel_rfl

theorem prepareAuthM5RecvHC_legFixOkE (checkAuth : Bool) (S : Setup) (K_on : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (prepareAuthM5RecvHC checkAuth S K_on opk mst x sh (Δ := Δ)).allOpsE legFixOkE = true := by
  cases checkAuth <;> cases opk
  · as_aux_lemma => kernel_rfl
  · as_aux_lemma => kernel_rfl
  · as_aux_lemma => kernel_rfl
  · as_aux_lemma => kernel_rfl

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHFix
