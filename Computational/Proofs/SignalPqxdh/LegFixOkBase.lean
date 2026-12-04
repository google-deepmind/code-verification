/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.PqFixLift -- proof-setup: allow-public-import

/-!
# LegFixOkBase

**Checked by Lean.** Congruence lemmas for `allOpsE` (bind / if / cond) and the reduction-level combinators.
Split out of `LegFixOk` (which re-exports it) to keep each module under the 10G build cap.
-/
open ReductionDsl (Comp CostedReduction Expr Iface TwoStageCostedReduction Ty)

public section

namespace Computational.Proofs.SignalPqxdh.LegFixOkBase

open Computational.Proofs.ReductionDsl.RunFixFits (OpArgPred)

set_option autoImplicit false

open _root_.ReductionDsl (Comp Expr Var Ty Iface CostedReduction TwoStageCostedReduction)

section Congr
variable {S : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S} {ι : Type} {T : OracleSpec ι}
  {I : Iface S T} {pe : OpArgPred O}

theorem allOpsE_bind_of {Γ t u} {c : Comp O I Γ t} {k : Comp O I (t :: Γ) u}
    (h₁ : c.allOpsE pe = true) (h₂ : k.allOpsE pe = true) :
    (ReductionDsl.Comp.bind c k).allOpsE pe = true := by
  simp only [_root_.ReductionDsl.Comp.allOpsE, h₁, h₂, Bool.and_self]

theorem allOpsE_ite_of {Γ t} {p : Prop} [Decidable p] {a b : Comp O I Γ t}
    (ha : a.allOpsE pe = true) (hb : b.allOpsE pe = true) :
    (if p then a else b).allOpsE pe = true := by
  split <;> assumption

theorem allOpsE_cite_of {Γ t} {b : Expr O Γ .bool} {c d : Comp O I Γ t}
    (h₀ : b.allOpsE pe = true) (h₁ : c.allOpsE pe = true) (h₂ : d.allOpsE pe = true) :
    (ReductionDsl.Comp.ite b c d).allOpsE pe = true := by
  simp only [_root_.ReductionDsl.Comp.allOpsE, h₀, h₁, h₂, Bool.and_self]

/-- `allOpsE` of a `caseSum` from its scrutinee and both branches. Used to split `dispatchAuthQ`
handlers arm by arm, so that each `kernel_rfl` check stays small. -/
theorem allOpsE_caseSum_of {Γ a b t} {e : Expr O Γ (.sum a b)} {l : Comp O I (a :: Γ) t}
    {r : Comp O I (b :: Γ) t} (he : e.allOpsE pe = true) (hl : l.allOpsE pe = true)
    (hr : r.allOpsE pe = true) : (ReductionDsl.Comp.caseSum e l r).allOpsE pe = true := by
  simp only [_root_.ReductionDsl.Comp.allOpsE, he, hl, hr, Bool.and_self]

variable {κ : Type} {G : OracleSpec κ} {C : _root_.ReductionDsl.GameCodec S G}
  {rIn aIn aOut out ch rIn2 : Ty S}

theorem CostedReduction.allOpsE_of {R : CostedReduction O I G C rIn aIn aOut out}
    (h₁ : R.init.allOpsE pe = true) (h₂ : R.handle.allOpsE pe = true)
    (h₃ : R.finish.allOpsE pe = true) : R.allOpsE pe = true := by
  simp only [_root_.ReductionDsl.CostedReduction.allOpsE, h₁, h₂, h₃, Bool.and_self]

theorem TwoStageCostedReduction.allOpsE_of
    {R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out}
    (h₁ : R.init.allOpsE pe = true) (h₂ : R.handlePre.allOpsE pe = true)
    (h₃ : R.handlePost.allOpsE pe = true) (h₄ : R.chDone.allOpsE pe = true)
    (h₅ : R.resume.allOpsE pe = true) (h₆ : R.finish.allOpsE pe = true) :
    R.allOpsE pe = true := by
  simp only [_root_.ReductionDsl.TwoStageCostedReduction.allOpsE, h₁, h₂, h₃, h₄, h₅, h₆, Bool.and_self]

end Congr

end Computational.Proofs.SignalPqxdh.LegFixOkBase
