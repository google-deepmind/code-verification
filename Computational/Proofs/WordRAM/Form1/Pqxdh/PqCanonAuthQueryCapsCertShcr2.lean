/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsAIDefs
import Computational.Proofs.WordRAM.Compile.LenAIRfl
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK

/-!
# `PqCanonAuthQueryCapsCertShcr2`

Untrusted proof helper module (`std3` axioms only) extracted from `PqCanonAuthQueryCaps`.
Stage-2 (`resume`, `handlePost`, `finish`) `kernel_rfl` certificates for `shcrAuth1KeyKindProgH`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsCertShcr2

open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (shcrAuth1KeyKindProgH shcrKindHandlePostC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsAIDefs (BLen authQSh compPostOK
  compPostOK_caseSum_var post1_join ptagArgChk ptagOutLev stInv tyLevLeB tyLevNormL)

theorem shcr_res_ok (S : Setup) (b : QueryBudget) :
    (let R := clampIn2 (shcrAuth1KeyKindProgH S b)
     compPostOK ptagArgChk ptagOutLev
       (.cons (stInv R.σ) (.cons (stInv R.π)
         (.cons ((⟨0, 0, 1, 0, 0, 0, 0⟩ : BLen), (⟨0, 0, 1, 0, 0, 0, 0⟩ : BLen)) .nil)))
       R.resume (fun p => tyLevLeB R.σ (tyLevNormL R.σ p.2) (stInv R.σ))) = true := by
  as_aux_lemma => kernel_rfl

theorem shcr_post_ok (S : Setup) (b : QueryBudget) :
    (let R := clampIn2 (shcrAuth1KeyKindProgH S b)
     compPostOK ptagArgChk ptagOutLev (.cons (stInv R.σ) (.cons (authQSh S) .nil)) R.handlePost
       (fun p => tyLevLeB R.σ (tyLevNormL R.σ p.2) (stInv R.σ))) = true := by
  have hj := post1_join (authCodec S).R (shcrAuth1KeyKindProgH S b).σ
  dsimp only [clampIn2, shcrAuth1KeyKindProgH, shcrKindHandlePostC, dispatchAuthQ]
  refine compPostOK_caseSum_var _ _ _ _ _ _ _ hj (by as_aux_lemma => kernel_rfl) ?_
  refine compPostOK_caseSum_var _ _ _ _ _ _ _ hj (by as_aux_lemma => kernel_rfl) ?_
  refine compPostOK_caseSum_var _ _ _ _ _ _ _ hj (by as_aux_lemma => kernel_rfl) ?_
  refine compPostOK_caseSum_var _ _ _ _ _ _ _ hj (by as_aux_lemma => kernel_rfl) ?_
  refine compPostOK_caseSum_var _ _ _ _ _ _ _ hj (by as_aux_lemma => kernel_rfl) ?_
  refine compPostOK_caseSum_var _ _ _ _ _ _ _ hj (by as_aux_lemma => kernel_rfl) ?_
  refine compPostOK_caseSum_var _ _ _ _ _ _ _ hj (by as_aux_lemma => kernel_rfl) ?_
  refine compPostOK_caseSum_var _ _ _ _ _ _ _ hj (by as_aux_lemma => kernel_rfl) ?_
  refine compPostOK_caseSum_var _ _ _ _ _ _ _ hj (by as_aux_lemma => kernel_rfl) ?_
  refine compPostOK_caseSum_var _ _ _ _ _ _ _ hj (by as_aux_lemma => kernel_rfl) ?_
  exact compPostOK_caseSum_var _ _ _ _ _ _ _ hj
    (by as_aux_lemma => kernel_rfl) (by as_aux_lemma => kernel_rfl)

theorem shcr_fin_ok (S : Setup) (b : QueryBudget) :
    (let R := clampIn2 (shcrAuth1KeyKindProgH S b)
     compPostOK ptagArgChk ptagOutLev
       (.cons (stInv R.σ) (.cons ()
         (.cons ((⟨0, 0, 1, 0, 0, 0, 0⟩ : BLen), (⟨0, 0, 1, 0, 0, 0, 0⟩ : BLen)) .nil)))
       R.finish (fun _ => true)) = true := by
  as_aux_lemma => kernel_rfl


end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsCertShcr2
