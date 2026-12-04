/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFSimSuppCCore  -- proof-setup: allow-public-import SuppE / SuppC / OpQTbl appear in exported signatures

/-!
# Answer-aware structural support `SuppCA` (`#22`, `F8ChalNatInv`)

**Not trusted.** `SuppCA tbl Qa` is `OuterDFSimSuppCCore.SuppC tbl` with the `.query g e` node
refined: the output `v` satisfies `Qa g x v` for some argument `x` in the support of `e`
(instead of `True`). This lets state invariants that depend on challenger answer bounds
(e.g. `fig8CapNat`) be proved structurally. `suppC_of_suppCA` forgets the refinement.
-/

public section

set_option autoImplicit false

open _root_.ReductionDsl (Sig Ty Expr Comp Iface Env)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCCore (SuppE SuppC)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimSuppCA

/-- `SuppC` with query outputs constrained by `Qa`. -/
@[expose] def SuppCA {S₀ : Sig} {O : _root_.ReductionDsl.Ops S₀} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} {I : Iface S₀ T} (tbl : OpQTbl O T')
    (Qa : (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → Prop) :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → Comp O I Γ t → Env Γ → t.denote → Prop
  | _, _, .ret e, ρ, v => SuppE tbl e ρ v
  | _, _, .bind c k, ρ, v => ∃ vc, SuppCA tbl Qa c ρ vc ∧ SuppCA tbl Qa k (.cons vc ρ) v
  | _, _, .ite b c d, ρ, v =>
      ∃ vb, SuppE tbl b ρ vb ∧ (if vb then SuppCA tbl Qa c ρ v else SuppCA tbl Qa d ρ v)
  | _, _, .caseOpt e n s, ρ, v =>
      ∃ ve, SuppE tbl e ρ ve ∧ match ve with
        | none => SuppCA tbl Qa n ρ v
        | some x => SuppCA tbl Qa s (.cons x ρ) v
  | _, _, .caseSum e l r, ρ, v =>
      ∃ ve, SuppE tbl e ρ ve ∧ match ve with
        | .inl x => SuppCA tbl Qa l (.cons x ρ) v
        | .inr y => SuppCA tbl Qa r (.cons y ρ) v
  | _, _, .query g e, ρ, v => ∃ x, SuppE tbl e ρ x ∧ Qa g x v
  | _, _, _, _, _ => True

/-- Forget the query refinement. -/
theorem suppC_of_suppCA {S₀ : Sig} {O : _root_.ReductionDsl.Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface S₀ T} (tbl : OpQTbl O T')
    (Qa : (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → Prop) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) (ρ : Env Γ) {v : t.denote},
      SuppCA tbl Qa c ρ v → SuppC tbl c ρ v
  | _, _, .ret _, _, _, h => h
  | _, _, .bind c k, ρ, _, h => by
      obtain ⟨vc, hc, hk⟩ := h
      exact ⟨vc, suppC_of_suppCA tbl Qa c ρ hc, suppC_of_suppCA tbl Qa k _ hk⟩
  | _, _, .ite b c d, ρ, _, h => by
      obtain ⟨vb, hb, hbr⟩ := h
      refine ⟨vb, hb, ?_⟩
      cases vb
      · exact suppC_of_suppCA tbl Qa d ρ hbr
      · exact suppC_of_suppCA tbl Qa c ρ hbr
  | _, _, .caseOpt e n s, ρ, _, h => by
      obtain ⟨ve, he, hbr⟩ := h
      refine ⟨ve, he, ?_⟩
      cases ve with
      | none => exact suppC_of_suppCA tbl Qa n ρ hbr
      | some x => exact suppC_of_suppCA tbl Qa s _ hbr
  | _, _, .caseSum e l r, ρ, _, h => by
      obtain ⟨ve, he, hbr⟩ := h
      refine ⟨ve, he, ?_⟩
      cases ve with
      | inl x => exact suppC_of_suppCA tbl Qa l _ hbr
      | inr y => exact suppC_of_suppCA tbl Qa r _ hbr
  | _, _, .query _ _, _, _, _ => trivial
  | _, _, .sample _ _, _, _, _ | _, _, .iter _ _ _, _, _, _
  | _, _, .findM _ _ _, _, _, _ | _, _, .anyM _ _ _, _, _, _ | _, _, .mapM _ _ _, _, _, _
  | _, _, .consumeFirstM _ _ _ _, _, _, _ | _, _, .foldM _ _ _ _, _, _, _ => trivial

end Computational.Proofs.WordRAM.Session.OuterDFSimSuppCA
