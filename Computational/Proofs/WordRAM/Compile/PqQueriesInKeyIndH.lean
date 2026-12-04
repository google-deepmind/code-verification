/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqQueriesInKeyInd  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqQueriesIn2  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth

/-!
# `RedQueriesIn` for the hoisted KeyInd kind reductions (`PqQueriesInKeyIndH`, E8 lane A1)

Untrusted. Mirrors `PqQueriesInKeyInd` (sig, gdh) and `PqQueriesIn2` (§1, KeyInd shcr) for the
hoisted programs of `KeyInd1KeyKindProgsH`, by the same structural walker `qin_pq`.
-/

public section

namespace Computational.Proofs.WordRAM.Compile.PqQueriesInKeyIndH

set_option autoImplicit false

open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (TagSmall)
open Computational.Proofs.WordRAM.Compile.PqQueryInst (TagCode pqSigAndDdhTC pqPrimTC)
open Computational.Proofs.WordRAM.Compile.PqQueriesInKeyInd (sig_init sig_finish gdh_init)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (sigKeyInd1KeyKindAtomicProgH fgKeyInd1KeyGapDhKindAtomicProgH shcrKeyInd1KeyKindAtomicProgH
   sig1KeyKindHandleCH gdh1KeyKindHandleCH gdh1KeyKindFinishCH)
open _root_.SignalPqxdh (Setup QueryBudget)

variable {w : Nat} (S : Setup) (b : QueryBudget)

theorem sigH_handle (hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqSigAndDdhTC.enc) (sig1KeyKindHandleCH S b) := by
  qin_pq hw

theorem gdhH_handle (hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqSigAndDdhTC.enc) (gdh1KeyKindHandleCH S b) := by
  qin_pq hw

theorem gdhH_finish (hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqSigAndDdhTC.enc) (gdh1KeyKindFinishCH S b) := by
  qin_pq hw

theorem sigH_red (hw : 64 ≤ w) :
    RedQueriesIn (TagSmall w pqSigAndDdhTC.enc) (sigKeyInd1KeyKindAtomicProgH S b) :=
  ⟨sig_init S b, sigH_handle S b hw, sig_finish⟩

theorem gdhH_red (hw : 64 ≤ w) :
    RedQueriesIn (TagSmall w pqSigAndDdhTC.enc) (fgKeyInd1KeyGapDhKindAtomicProgH S b) :=
  ⟨gdh_init S b, gdhH_handle S b hw, gdhH_finish S b hw⟩

theorem shcrKH_handlePre (_hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqPrimTC.enc) (shcrKeyInd1KeyKindAtomicProgH S b).handlePre := by
  qin_pq _hw

theorem shcrKH_resume (_hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqPrimTC.enc) (shcrKeyInd1KeyKindAtomicProgH S b).resume := by
  qin_pq _hw

theorem shcrKH_handlePost (_hw : 64 ≤ w) :
    QueriesIn (TagSmall w pqPrimTC.enc) (shcrKeyInd1KeyKindAtomicProgH S b).handlePost := by
  qin_pq _hw

theorem shcrKH_red (hw : 64 ≤ w) :
    RedQueriesIn2 (TagSmall w pqPrimTC.enc) (shcrKeyInd1KeyKindAtomicProgH S b) :=
  ⟨Computational.Proofs.WordRAM.Compile.PqQueriesIn2.shcrK_init S b hw, shcrKH_handlePre S b hw,
    Computational.Proofs.WordRAM.Compile.PqQueriesIn2.shcrK_chDone S b hw,
    shcrKH_resume S b hw, shcrKH_handlePost S b hw,
    Computational.Proofs.WordRAM.Compile.PqQueriesIn2.shcrK_finish S b hw⟩

end Computational.Proofs.WordRAM.Compile.PqQueriesInKeyIndH
