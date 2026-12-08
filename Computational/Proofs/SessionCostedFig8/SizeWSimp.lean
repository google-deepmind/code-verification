/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Tactics.RdslBoundsAttr -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.CostWBounds -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.ProgSizeBounds -- proof-setup: allow-public-import

/-!
# `@[rdsl_sizeW]` Simp Set & `rdsl_sizeW_le` Tactic

Tags all `ProgSizeBounds.exprSizeW_*`, `ProgSizeBounds.compSizeW_*`, and `Bundles.*SizeW_renameM`
lemmas with `@[rdsl_sizeW]` and provides the one-line `rdsl_sizeW_le` tactic for weighted AST-size
bounds.
-/

set_option autoImplicit false

public section

namespace Computational.Proofs.SessionCostedFig8.SizeWSimp

attribute [rdsl_sizeW]
  Bundles.exprSizeW_renameM Bundles.compSizeW_renameM
  ProgSizeBounds.exprSizeW_var ProgSizeBounds.exprSizeW_v0 ProgSizeBounds.exprSizeW_v1
  ProgSizeBounds.exprSizeW_v2 ProgSizeBounds.exprSizeW_v3 ProgSizeBounds.exprSizeW_v4
  ProgSizeBounds.exprSizeW_v5 ProgSizeBounds.exprSizeW_v6 ProgSizeBounds.exprSizeW_v7
  ProgSizeBounds.exprSizeW_unit ProgSizeBounds.exprSizeW_bool ProgSizeBounds.exprSizeW_nat
  ProgSizeBounds.exprSizeW_none ProgSizeBounds.exprSizeW_nil ProgSizeBounds.exprSizeW_add
  ProgSizeBounds.exprSizeW_sub ProgSizeBounds.exprSizeW_mulK ProgSizeBounds.exprSizeW_divK
  ProgSizeBounds.exprSizeW_modK ProgSizeBounds.exprSizeW_lt ProgSizeBounds.exprSizeW_eqN
  ProgSizeBounds.exprSizeW_not ProgSizeBounds.exprSizeW_and ProgSizeBounds.exprSizeW_ite
  ProgSizeBounds.exprSizeW_pair ProgSizeBounds.exprSizeW_fst ProgSizeBounds.exprSizeW_snd
  ProgSizeBounds.exprSizeW_inl ProgSizeBounds.exprSizeW_inr ProgSizeBounds.exprSizeW_some
  ProgSizeBounds.exprSizeW_caseOpt ProgSizeBounds.exprSizeW_caseSum ProgSizeBounds.exprSizeW_letE
  ProgSizeBounds.exprSizeW_op ProgSizeBounds.exprSizeW_cons ProgSizeBounds.exprSizeW_len
  ProgSizeBounds.exprSizeW_take ProgSizeBounds.exprSizeW_appendL ProgSizeBounds.exprSizeW_findB
  ProgSizeBounds.exprSizeW_anyB ProgSizeBounds.exprSizeW_mapB ProgSizeBounds.exprSizeW_foldrB
  ProgSizeBounds.exprSizeW_tconst ProgSizeBounds.exprSizeW_tget ProgSizeBounds.exprSizeW_tset
  ProgSizeBounds.compSizeW_ret ProgSizeBounds.compSizeW_bind ProgSizeBounds.compSizeW_ite
  ProgSizeBounds.compSizeW_caseOpt ProgSizeBounds.compSizeW_caseSum ProgSizeBounds.compSizeW_sample
  ProgSizeBounds.compSizeW_query ProgSizeBounds.compSizeW_iter ProgSizeBounds.compSizeW_findM
  ProgSizeBounds.compSizeW_anyM ProgSizeBounds.compSizeW_mapM
  ProgSizeBounds.compSizeW_consumeFirstM ProgSizeBounds.compSizeW_foldM

/-- Discharge `exprSizeW` / `compSizeW` upper-bound goals. -/
syntax "rdsl_sizeW_le" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| rdsl_sizeW_le) =>
    `(tactic| (simp only [rdsl_sizeW, Nat.reduceAdd, Nat.reduceMul]; omega))
  | `(tactic| rdsl_sizeW_le [$ls,*]) =>
    `(tactic| (simp only [$ls,*, rdsl_sizeW, Nat.reduceAdd, Nat.reduceMul]; omega))

end Computational.Proofs.SessionCostedFig8.SizeWSimp
