/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.AtomicLift

/-!
# Cost, Query and Size Equations for the Shadow Pass-Through Wrappers

Generic static `cost`, `queries` and `size` equations for `shadowArmC`, `shadowFstC`,
`shadowInitC`, `shadowBindC` and `shadowBind2C`: each wrapper adds a fixed constant to the cost
and size of its components and leaves the queries unchanged.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost

open _root_.ReductionDsl (Sig Ops Iface Ty Var Expr Comp)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (compRename compRename_cost
  compRename_queries compRename_size)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH
  (shadowArmC shadowFstC shadowInitC shadowBindC shadowBind2C)

variable {S : Sig} {O : Ops S} {ι : Type} {T : _root_.OracleSpec ι} {I : Iface S T}

@[simp] theorem shadowArmC_cost {a σR sh r : Ty S} {Γ : List (Ty S)}
    (arm : Comp O I (a :: σR :: Γ) (.prod r σR)) :
    (shadowArmC (sh := sh) arm).cost = arm.cost + 14 := by
  simp only [shadowArmC, Comp.cost, Expr.cost, compRename_cost]; omega

@[simp] theorem shadowArmC_size {a σR sh r : Ty S} {Γ : List (Ty S)}
    (arm : Comp O I (a :: σR :: Γ) (.prod r σR)) :
    (shadowArmC (sh := sh) arm).size = arm.size + 14 := by
  simp only [shadowArmC, Comp.size, Expr.size, compRename_size]; omega

@[simp] theorem shadowArmC_queries {a σR sh r : Ty S} {Γ : List (Ty S)}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (arm : Comp O I (a :: σR :: Γ) (.prod r σR)) :
    (shadowArmC (sh := sh) arm).queries w ws = arm.queries w ws := by
  simp only [shadowArmC, Comp.queries, compRename_queries]; omega

@[simp] theorem shadowFstC_cost {σR sh r : Ty S} {Γ : List (Ty S)} (c : Comp O I (σR :: Γ) r) :
    (shadowFstC (sh := sh) c).cost = c.cost + 4 := by
  simp only [shadowFstC, Comp.cost, Expr.cost, compRename_cost]; omega

@[simp] theorem shadowFstC_size {σR sh r : Ty S} {Γ : List (Ty S)} (c : Comp O I (σR :: Γ) r) :
    (shadowFstC (sh := sh) c).size = c.size + 4 := by
  simp only [shadowFstC, Comp.size, Expr.size, compRename_size]; omega

@[simp] theorem shadowFstC_queries {σR sh r : Ty S} {Γ : List (Ty S)}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (c : Comp O I (σR :: Γ) r) :
    (shadowFstC (sh := sh) c).queries w ws = c.queries w ws := by
  simp only [shadowFstC, Comp.queries, compRename_queries]; omega

@[simp] theorem shadowInitC_cost {u σR sh : Ty S} {Γ : List (Ty S)}
    (c : Comp O I Γ (.prod u σR)) (sh0 : Expr O (.prod u σR :: Γ) sh) :
    (shadowInitC c sh0).cost = c.cost + sh0.cost + 8 := by
  simp only [shadowInitC, Comp.cost, Expr.cost]; omega

@[simp] theorem shadowInitC_size {u σR sh : Ty S} {Γ : List (Ty S)}
    (c : Comp O I Γ (.prod u σR)) (sh0 : Expr O (.prod u σR :: Γ) sh) :
    (shadowInitC c sh0).size = c.size + sh0.size + 8 := by
  simp only [shadowInitC, Comp.size, Expr.size]; omega

@[simp] theorem shadowInitC_queries {u σR sh : Ty S} {Γ : List (Ty S)}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    (c : Comp O I Γ (.prod u σR)) (sh0 : Expr O (.prod u σR :: Γ) sh) :
    (shadowInitC c sh0).queries w ws = c.queries w ws := by
  simp only [shadowInitC, Comp.queries]; omega

@[simp] theorem shadowBindC_cost {a σR sh t r : Ty S} {Γ : List (Ty S)}
    (pre : Comp O I (a :: σR :: sh :: Γ) (.prod t sh))
    (post : Comp O I (t :: a :: σR :: Γ) (.prod r σR)) :
    (shadowBindC pre post).cost = pre.cost + post.cost + 23 := by
  simp only [shadowBindC, Comp.cost, Expr.cost, compRename_cost]; omega

@[simp] theorem shadowBindC_size {a σR sh t r : Ty S} {Γ : List (Ty S)}
    (pre : Comp O I (a :: σR :: sh :: Γ) (.prod t sh))
    (post : Comp O I (t :: a :: σR :: Γ) (.prod r σR)) :
    (shadowBindC pre post).size = pre.size + post.size + 23 := by
  simp only [shadowBindC, Comp.size, Expr.size, compRename_size]; omega

@[simp] theorem shadowBindC_queries {a σR sh t r : Ty S} {Γ : List (Ty S)}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    (pre : Comp O I (a :: σR :: sh :: Γ) (.prod t sh))
    (post : Comp O I (t :: a :: σR :: Γ) (.prod r σR)) :
    (shadowBindC pre post).queries w ws = pre.queries w ws + post.queries w ws := by
  simp only [shadowBindC, Comp.queries, compRename_queries]; omega

@[simp] theorem shadowBind2C_cost {a σR sh t r₁ r : Ty S} {Γ : List (Ty S)}
    (pre : Comp O I (a :: σR :: sh :: Γ) (.prod t sh))
    (post1 : Comp O I (t :: a :: σR :: Γ) r₁)
    (post2 : Comp O I (r₁ :: a :: σR :: Γ) (.prod r σR)) :
    (shadowBind2C pre post1 post2).cost = pre.cost + post1.cost + post2.cost + 24 := by
  simp only [shadowBind2C, Comp.cost, Expr.cost, compRename_cost]; omega

@[simp] theorem shadowBind2C_size {a σR sh t r₁ r : Ty S} {Γ : List (Ty S)}
    (pre : Comp O I (a :: σR :: sh :: Γ) (.prod t sh))
    (post1 : Comp O I (t :: a :: σR :: Γ) r₁)
    (post2 : Comp O I (r₁ :: a :: σR :: Γ) (.prod r σR)) :
    (shadowBind2C pre post1 post2).size = pre.size + post1.size + post2.size + 24 := by
  simp only [shadowBind2C, Comp.size, Expr.size, compRename_size]; omega

@[simp] theorem shadowBind2C_queries {a σR sh t r₁ r : Ty S} {Γ : List (Ty S)}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    (pre : Comp O I (a :: σR :: sh :: Γ) (.prod t sh))
    (post1 : Comp O I (t :: a :: σR :: Γ) r₁)
    (post2 : Comp O I (r₁ :: a :: σR :: Γ) (.prod r σR)) :
    (shadowBind2C pre post1 post2).queries w ws =
      pre.queries w ws + post1.queries w ws + post2.queries w ws := by
  simp only [shadowBind2C, Comp.queries, compRename_queries]; omega

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost

-- AUTO-BRIDGE BEGIN
namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH
export Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost
  (shadowArmC_cost shadowArmC_size shadowArmC_queries shadowFstC_cost shadowFstC_size
   shadowFstC_queries shadowInitC_cost shadowInitC_size shadowInitC_queries shadowBindC_cost
   shadowBindC_size shadowBindC_queries shadowBind2C_cost shadowBind2C_size shadowBind2C_queries)
end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH
-- AUTO-BRIDGE END
