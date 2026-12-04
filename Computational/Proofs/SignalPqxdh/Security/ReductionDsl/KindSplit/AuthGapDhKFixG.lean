/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.LenAIRfl
import Computational.Proofs.SignalPqxdh.PqFixLift
import Computational.Proofs.SignalPqxdh.LegFixOkBase

/-!
# `allOpsE pqFixOkE` for the kind-split one-key `Auth` gap-DH (`a1g2KindProg`) program

**Checked by Lean.** The elaborator's `whnf` times out on `rfl` for these programs (open in
`S`, `b`), so each stage is closed by `kernel_rfl` (kernel-checked `Eq.refl`), with the handler
split per `dispatchAuthQ` arm. Kept in its own module because the per-arm checks are
memory-heavy and Lean checks the theorems of one file in parallel.
-/
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2KindFinish a1g2KindHandle a1g2KindInit a1g2KindProg)
open ReductionDsl (Comp Expr Iface Ops Sig Ty)
open SignalPqxdh (QueryBudget Setup)
open SignalPqxdh.Security.ReductionDsl.AuthHs (a1g2InitDsl bernoulliRatioC bindV fgInit2Dsl sampleRole2C sampleSpkPair2C)

public section

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKFixG

open Computational.Proofs.ReductionDsl.RunFixFits (OpArgPred)
open Computational.Proofs.SignalPqxdh.LegFixOkBase (allOpsE_bind_of allOpsE_caseSum_of)
open Computational.Proofs.SignalPqxdh.PqFixFacts (pqFixOkE)

set_option autoImplicit false

open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.ReductionDsl (Sig Ops Ty Expr Comp Iface CostedReduction)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.AtomicLift (tlAuthSigDdh)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (a1g2InitDsl fgInit2Dsl sampleRole2C sampleSpkPair2C
  bernoulliRatioC bindV)

/-- `tlAuthSigDdh` lifts `legFixOkE`-clean query operands to `pqFixOkE`-clean queries (as
`PqFixLift.queryFixOk_tlAuthGapDh`). -/
private theorem queryFixOk_tlAuthSigDdh : PqFixLift.QueryFixOk tlAuthSigDdh := by
  intro Γ g e he
  rcases g with t | (m | u) <;> (try cases t) <;> exact he

variable (S : Setup) (b : QueryBudget)

private theorem a1g_init : (a1g2KindInit S b).allOpsE pqFixOkE = true := by
  refine allOpsE_bind_of (PqFixLift.mapComp_allOpsE queryFixOk_tlAuthSigDdh _ ?_) rfl
  simp only [a1g2InitDsl, fgInit2Dsl, sampleRole2C, sampleSpkPair2C, bernoulliRatioC, bindV]
  repeat' split
  all_goals rfl

private theorem a1g_handle : (a1g2KindHandle S b).allOpsE pqFixOkE = true := by
  simp only [a1g2KindHandle, dispatchAuthQ]
  generalize Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.AuthKindFuels.ofBudget S b = F
  repeat' with_reducible refine allOpsE_caseSum_of ?_ ?_ ?_
  all_goals as_aux_lemma => kernel_rfl

private theorem a1g_finish : (a1g2KindFinish S b).allOpsE pqFixOkE = true := by
  kernel_rfl

theorem a1g2KindProg_fix : (a1g2KindProg S b).allOpsE pqFixOkE = true := by
  simp only [_root_.ReductionDsl.CostedReduction.allOpsE, Bool.and_eq_true]
  exact ⟨a1g_init S b, a1g_handle S b, a1g_finish S b⟩

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKFixG
