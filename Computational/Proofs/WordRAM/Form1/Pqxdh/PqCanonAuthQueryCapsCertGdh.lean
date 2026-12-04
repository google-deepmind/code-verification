/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsAIDefs
import Computational.Proofs.WordRAM.Compile.LenAIRfl
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK

/-!
# `PqCanonAuthQueryCapsCertGdh`

Untrusted proof helper module (`std3` axioms only) extracted from `PqCanonAuthQueryCaps`.
Abstract-interpreter `kernel_rfl` certificates for `a1g2KindProgH` (`Auth.gdh`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsCertGdh

open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2KindInit)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (a1g2KindHandleH a1g2KindProgH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsAIDefs (BLen authQSh compPostOK
  compPostOK_caseSum_var post1_join sigDdhArgChk sigDdhOutLev stInv tyLevLeB tyLevNormL)

theorem gdh_init_ok (S : Setup) (b : QueryBudget) :
    compPostOK sigDdhArgChk sigDdhOutLev (.cons (BLen.const 32, BLen.const 32) .nil)
      (clampIn1 (a1g2KindProgH S b)).init
      (fun p => tyLevLeB (a1g2KindProgH S b).σ
        (tyLevNormL (a1g2KindProgH S b).σ p.2) (stInv (a1g2KindProgH S b).σ)) = true := by
  simp only [clampIn1, a1g2KindProgH, a1g2KindInit,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1g2InitDsl,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgInit2Dsl,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleRole2C,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleSpkPair2C,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bernoulliRatioC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV]
  split_ifs <;> (as_aux_lemma => kernel_rfl)

theorem gdh_handle_ok (S : Setup) (b : QueryBudget) :
    compPostOK sigDdhArgChk sigDdhOutLev
      (.cons (stInv (a1g2KindProgH S b).σ) (.cons (authQSh S) .nil))
      (clampIn1 (a1g2KindProgH S b)).handle
      (fun p => tyLevLeB (a1g2KindProgH S b).σ
        (tyLevNormL (a1g2KindProgH S b).σ p.2) (stInv (a1g2KindProgH S b).σ)) = true := by
  have hj := post1_join (authCodec S).R (a1g2KindProgH S b).σ
  dsimp only [clampIn1, a1g2KindProgH, a1g2KindHandleH, dispatchAuthQ]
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

theorem gdh_fin_ok (S : Setup) (b : QueryBudget) :
    compPostOK sigDdhArgChk sigDdhOutLev
      (.cons (stInv (a1g2KindProgH S b).σ) (.cons () .nil))
      (clampIn1 (a1g2KindProgH S b)).finish (fun _ => true) = true := by
  as_aux_lemma => kernel_rfl


end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsCertGdh
