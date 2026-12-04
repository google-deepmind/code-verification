/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (statement dependencies)
public import Computational.Proofs.WordRAM.Compile.CompOpsBLemmas
-- proof-setup: allow-public-import (statement dependencies)
public import Computational.Proofs.WordRAM.Compile.PqOpsLinKeyIndInit
-- proof-setup: allow-public-import (statement dependencies)
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH

/-!
# `compOpsB` through the shadow wrappers and `dispatchAuthQ` (`PqOpsShadowAuth`)

Untrusted, proof-side only. Structural `compOpsB` lemmas for `shadowArmC` / `shadowFstC` /
`shadowInitC` / `shadowBindC` / `shadowBind2C` (the shadow plumbing is op-free: projections,
pairs and `compRename`) and for the 12-way `dispatchAuthQ`. Used to split the hoisted Auth
handlers per arm, keeping each `kernel_rfl` small.
-/

public section

namespace Computational.Proofs.WordRAM.Form1.PqOpsShadowAuth

open _root_.ReductionDsl (Sig Ops Iface Ty Var Expr Comp pqAtomicSig pqAtomicOps)
open Computational.Proofs.WordRAM.Compile.SitesBudgetV (compOpsB exprOpsB)
open Computational.Proofs.WordRAM.Compile.CompOpsBLemmas (compOpsB_rename)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH
  (shadowArmC shadowFstC shadowInitC shadowBindC shadowBind2C)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (dispatchAuthQ
  authQueryAtomicTy)

section
variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

theorem compOpsB_shadowArmC {p : O.Op → Bool} {a σR sh r : Ty S} {Γ : List (Ty S)}
    {arm : Comp O I (a :: σR :: Γ) (.prod r σR)} (h : compOpsB p arm = true) :
    compOpsB p (shadowArmC (sh := sh) arm) = true := by
  simp [shadowArmC, compOpsB, exprOpsB, compOpsB_rename, h]

theorem compOpsB_shadowFstC {p : O.Op → Bool} {σR sh r : Ty S} {Γ : List (Ty S)}
    {c : Comp O I (σR :: Γ) r} (h : compOpsB p c = true) :
    compOpsB p (shadowFstC (sh := sh) c) = true := by
  simp [shadowFstC, compOpsB, exprOpsB, compOpsB_rename, h]

theorem compOpsB_shadowInitC {p : O.Op → Bool} {u σR sh : Ty S} {Γ : List (Ty S)}
    {c : Comp O I Γ (.prod u σR)} {sh0 : Expr O (.prod u σR :: Γ) sh}
    (h : compOpsB p c = true) (h0 : exprOpsB p sh0 = true) :
    compOpsB p (shadowInitC c sh0) = true := by
  simp [shadowInitC, compOpsB, exprOpsB, h, h0]

theorem compOpsB_shadowBindC {p : O.Op → Bool} {a σR sh t r : Ty S} {Γ : List (Ty S)}
    {pre : Comp O I (a :: σR :: sh :: Γ) (.prod t sh)}
    {post : Comp O I (t :: a :: σR :: Γ) (.prod r σR)}
    (h1 : compOpsB p pre = true) (h2 : compOpsB p post = true) :
    compOpsB p (shadowBindC pre post) = true := by
  simp [shadowBindC, compOpsB, exprOpsB, compOpsB_rename, h1, h2]

theorem compOpsB_shadowBind2C {p : O.Op → Bool} {a σR sh t r₁ r : Ty S} {Γ : List (Ty S)}
    {pre : Comp O I (a :: σR :: sh :: Γ) (.prod t sh)}
    {post1 : Comp O I (t :: a :: σR :: Γ) r₁}
    {post2 : Comp O I (r₁ :: a :: σR :: Γ) (.prod r σR)}
    (h1 : compOpsB p pre = true) (h2 : compOpsB p post1 = true)
    (h3 : compOpsB p post2 = true) :
    compOpsB p (shadowBind2C pre post1 post2) = true := by
  simp [shadowBind2C, compOpsB, exprOpsB, compOpsB_rename, h1, h2, h3]
end

/-- `compOpsB` through the 12-way `dispatchAuthQ`: the `compRename` weakenings are op-preserving,
so only the scrutinee and the unweakened arms are checked. -/
theorem compOpsB_dispatchAuthQ {p : pqAtomicOps.Op → Bool} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    {qE : Expr pqAtomicOps Γ authQueryAtomicTy}
    {a1 : Comp pqAtomicOps I _ out} {a2 : Comp pqAtomicOps I _ out}
    {a3 : Comp pqAtomicOps I _ out} {a4 : Comp pqAtomicOps I _ out}
    {a5 : Comp pqAtomicOps I _ out} {a6 : Comp pqAtomicOps I _ out}
    {a7 : Comp pqAtomicOps I _ out} {a8 : Comp pqAtomicOps I _ out}
    {a9 : Comp pqAtomicOps I _ out} {a10 : Comp pqAtomicOps I _ out}
    {a11 : Comp pqAtomicOps I _ out} {a12 : Comp pqAtomicOps I _ out}
    (hq : exprOpsB p qE = true) (h1 : compOpsB p a1 = true) (h2 : compOpsB p a2 = true)
    (h3 : compOpsB p a3 = true) (h4 : compOpsB p a4 = true) (h5 : compOpsB p a5 = true)
    (h6 : compOpsB p a6 = true) (h7 : compOpsB p a7 = true) (h8 : compOpsB p a8 = true)
    (h9 : compOpsB p a9 = true) (h10 : compOpsB p a10 = true) (h11 : compOpsB p a11 = true)
    (h12 : compOpsB p a12 = true) :
    compOpsB p (dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) = true := by
  simp [dispatchAuthQ, compOpsB, compOpsB_rename, Expr.v0, exprOpsB, *]

end Computational.Proofs.WordRAM.Form1.PqOpsShadowAuth
