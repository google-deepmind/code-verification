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
public import Computational.Proofs.WordRAM.Compile.PqIteNatSafe
import Computational.Proofs.WordRAM.Compile.CompIteChkRLemmas
public import Computational.Proofs.WordRAM.Compile.LenAIRfl  -- proof-setup: allow-public-import (re-exports kernel_rfl tactic)

/-!
# Per-reduction `compIteChkR pqAnyB pqLenB` bundle (`PqIteChkRBBundle`)

Untrusted, proofs-only. Checks `compIteChkR pqAnyB pqLenB` on all three phases of
`sigKeyInd1KeyKindAtomicProg`.
-/

public section

namespace Computational.Proofs.WordRAM.Compile.PqIteChkRBBundle

open _root_.ReductionDsl (Ty Expr Comp Iface pqAtomicSig pqAtomicOps pqKeyIndCodec)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (sig1KeyKindBaseInit sig1KeyKindHandleC sig1KeyKindInitC sigKeyInd1KeyKindAtomicProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (dispatchKeyIndQ)
open Computational.Proofs.WordRAM.Compile.CompIteChkRLemmas (compIteChkR_rename)
open Computational.Proofs.WordRAM.Compile.PqIteNatSafe (compIteChkR exprIteChkR pqAnyB pqLenB)

private theorem compIteChkR_dispatch {qa ql : pqAtomicOps.Op → Bool} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (S : SignalPqxdh.Setup) {Γ : List (Ty pqAtomicSig)}
    {R : Ty pqAtomicSig} {qE : Expr pqAtomicOps Γ ((pqKeyIndCodec S).Q)}
    {a1 : Comp pqAtomicOps I _ R} {a2 : Comp pqAtomicOps I _ R} {a3 : Comp pqAtomicOps I _ R}
    {a4 : Comp pqAtomicOps I _ R} {a5 : Comp pqAtomicOps I _ R} {a6 : Comp pqAtomicOps I _ R}
    {a7 : Comp pqAtomicOps I _ R} {a8 : Comp pqAtomicOps I _ R} {a9 : Comp pqAtomicOps I _ R}
    {a10 : Comp pqAtomicOps I _ R} {a11 : Comp pqAtomicOps I _ R} {a12 : Comp pqAtomicOps I _ R}
    {a13 : Comp pqAtomicOps I _ R} {a14 : Comp pqAtomicOps I _ R}
    (hq : exprIteChkR qa ql qE = true) (h1 : compIteChkR qa ql a1 = true)
    (h2 : compIteChkR qa ql a2 = true) (h3 : compIteChkR qa ql a3 = true)
    (h4 : compIteChkR qa ql a4 = true) (h5 : compIteChkR qa ql a5 = true)
    (h6 : compIteChkR qa ql a6 = true) (h7 : compIteChkR qa ql a7 = true)
    (h8 : compIteChkR qa ql a8 = true) (h9 : compIteChkR qa ql a9 = true)
    (h10 : compIteChkR qa ql a10 = true) (h11 : compIteChkR qa ql a11 = true)
    (h12 : compIteChkR qa ql a12 = true) (h13 : compIteChkR qa ql a13 = true)
    (h14 : compIteChkR qa ql a14 = true) :
    compIteChkR qa ql
      (dispatchKeyIndQ S qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14) = true := by
  simp [dispatchKeyIndQ, compIteChkR, compIteChkR_rename, Expr.v0, exprIteChkR, *]

/-- Every phase of `sigKeyInd1KeyKindAtomicProg` passes `compIteChkR pqAnyB pqLenB`. -/
theorem sig_iteRB1 (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    compIteChkR pqAnyB pqLenB (sigKeyInd1KeyKindAtomicProg S b).init = true ∧
      compIteChkR pqAnyB pqLenB (sigKeyInd1KeyKindAtomicProg S b).handle = true ∧
      compIteChkR pqAnyB pqLenB (sigKeyInd1KeyKindAtomicProg S b).finish = true := by
  refine ⟨?_, ?_, by as_aux_lemma => kernel_rfl⟩
  · show compIteChkR pqAnyB pqLenB (sig1KeyKindInitC S b) = true
    simp only [sig1KeyKindInitC, sig1KeyKindBaseInit,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV]
    split <;> as_aux_lemma => kernel_rfl
  · show compIteChkR pqAnyB pqLenB (sig1KeyKindHandleC S b) = true
    refine compIteChkR_dispatch S rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals as_aux_lemma => kernel_rfl

end Computational.Proofs.WordRAM.Compile.PqIteChkRBBundle
