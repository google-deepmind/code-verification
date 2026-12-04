/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqQueriesInLift  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqQueryInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSimOn  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs -- proof-setup: allow-public-import

/-!
# `RedQueriesIn (TagSmall w enc)` for the one-key KeyInd kind reductions (`PqQueriesInKeyInd`)

Untrusted. For `64 ≤ w`, every (static) query tag of the single-stage one-key KeyInd kind
reductions `sig` and `gdh` of `pqxdhKeyInd1KeyKindCostedSims` has a code `≤ wordCap w` under
`pqSigAndDdhTC`. Proved by the structural walker `qin_tac` (through the PQXDH lifting
combinators), closing each distinct tag obligation by `decide`.
-/

public section

namespace Computational.Proofs.WordRAM.Compile.PqQueriesInKeyInd

set_option autoImplicit false

open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (TagSmall)
open Computational.Proofs.WordRAM.Compile.PqQueryInst (TagCode pqSigAndDdhTC)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)

/-- A tag whose code fits in 64 bits is word-small for every `w ≥ 64`. -/
theorem tagSmall_of64 {τ : Type} {enc : τ → Nat} {g : τ} {w : Nat} (hw : 64 ≤ w)
    (h : enc g ≤ 2 ^ 64 - 1) : TagSmall w enc g := by
  unfold TagSmall wordCap
  have : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  omega

/-- `qin_pq hw`: walk a `QueriesIn (TagSmall w enc) c` goal through the PQXDH lifting
combinators and close each tag obligation by `decide` (`hw : 64 ≤ w`). -/
macro "qin_pq0" : tactic => `(tactic| (
  qin_tac [Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_mapComp,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_liftBase,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_liftGdhToSigDdh,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_liftGdhComp]
  done))

/-- As `qin_pq0`, closing the remaining tag obligations by `decide` (`hw : 64 ≤ w`). -/
macro "qin_pq" hw:term : tactic => `(tactic| (
  qin_tac [Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_mapComp,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_liftBase,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_liftGdhToSigDdh,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_liftGdhComp]
  all_goals exact Computational.Proofs.WordRAM.Compile.PqQueriesInKeyInd.tagSmall_of64 $hw (by decide)))

section KeyInd

open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (fgKeyInd1KeyGapDhKindAtomicProg
  gdh1KeyKindFinishC gdh1KeyKindHandleC gdh1KeyKindInitC sig1KeyKindFinishC sig1KeyKindHandleC
  sig1KeyKindInitC sigKeyInd1KeyKindAtomicProg)
open _root_.SignalPqxdh (Setup QueryBudget)

variable {w : Nat} (S : Setup) (b : QueryBudget)

theorem sig_init : QueriesIn (TagSmall w pqSigAndDdhTC.enc) (sig1KeyKindInitC S b) := by
  qin_pq0

theorem sig_handle (hw : 64 ≤ w) : QueriesIn (TagSmall w pqSigAndDdhTC.enc) (sig1KeyKindHandleC S b) := by
  qin_pq hw

theorem sig_finish : QueriesIn (TagSmall w pqSigAndDdhTC.enc) sig1KeyKindFinishC := by
  qin_pq0

theorem gdh_init : QueriesIn (TagSmall w pqSigAndDdhTC.enc) (gdh1KeyKindInitC S b) := by
  qin_pq0

theorem gdh_handle (hw : 64 ≤ w) : QueriesIn (TagSmall w pqSigAndDdhTC.enc) (gdh1KeyKindHandleC S b) := by
  qin_pq hw

theorem gdh_finish (hw : 64 ≤ w) : QueriesIn (TagSmall w pqSigAndDdhTC.enc) (gdh1KeyKindFinishC S b) := by
  qin_pq hw

theorem sig_red (hw : 64 ≤ w) : RedQueriesIn (TagSmall w pqSigAndDdhTC.enc) (sigKeyInd1KeyKindAtomicProg S b) :=
  ⟨sig_init S b, sig_handle S b hw, sig_finish⟩

theorem gdh_red (hw : 64 ≤ w) :
    RedQueriesIn (TagSmall w pqSigAndDdhTC.enc) (fgKeyInd1KeyGapDhKindAtomicProg S b) :=
  ⟨gdh_init S b, gdh_handle S b hw, gdh_finish S b hw⟩

end KeyInd

end Computational.Proofs.WordRAM.Compile.PqQueriesInKeyInd
