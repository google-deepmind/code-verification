/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.PqTagCap  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.PqT1TightHalts  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigBoundsH  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhBoundsH  -- proof-setup: allow-public-import

/-!
# Per-tag answer caps and total-cost bounds for KeyInd `sig` & `gap-DH` (`PqTagCapSig`)

Untrusted, proofs only. Provides `sigBg`, `bool_encode_length`, `sigH_totalCost_le_RAM`, and
`gdhH_totalCost_le_RAM`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.PqTagCapSig

open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (PTag)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (sigKeyInd1KeyKindAtomicProgH fgKeyInd1KeyGapDhKindAtomicProgH)

/-- **Per-tag answer caps for `pqSigAndDdhIface`**: one word (`w` bits) at the `bool` codomains,
`nAns` elsewhere. -/
@[expose] def sigBg (w nAns : Nat) : PTag ⊕ (ℕ+ ⊕ Unit) → Nat
  | .inl .isCanonical => w
  | .inl (.sigVerify _) => w
  | .inr (.inr ()) => w
  | _ => nAns

/-- A `bool` answer is one word: `w` bits for `0 < w`. -/
theorem bool_encode_length (w : Nat) (hw : 0 < w) (y : Bool) :
    (@BitCodec.encode _
      ((_root_.ReductionDsl.Ty.bool : _root_.ReductionDsl.Ty _root_.ReductionDsl.pqAtomicSig).wordCodec
        w) y).length = w := by
  refine (Computational.Proofs.WordRAM.DslWordCodecProofs.encode_length (S := _) w
    _root_.ReductionDsl.Ty.bool y).trans ?_
  simp only [_root_.ReductionDsl.Ty.wordEnc, List.length_singleton, Nat.one_mul]
  omega

/-- The hoisted KeyInd sig reduction's total cost is within the trusted form-1 cost budget. -/
theorem sigH_totalCost_le_RAM (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    (sigKeyInd1KeyKindAtomicProgH S b).totalCost b.q_total ≤
      SignalPqxdh.Security.stepCostBudgetRAM S b :=
  Computational.Proofs.WordRAM.Form1.PqT1TightHalts.stepCostBudget_eq_RAM S b ▸
    Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigBoundsH.sigKeyInd1KeyKindAtomicProgH_totalCost_le
      S b

/-- The hoisted KeyInd gap-DH reduction's total cost is within the trusted form-1 cost budget. -/
theorem gdhH_totalCost_le_RAM (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    (fgKeyInd1KeyGapDhKindAtomicProgH S b).totalCost b.q_total ≤
      SignalPqxdh.Security.stepCostBudgetRAM S b :=
  Computational.Proofs.WordRAM.Form1.PqT1TightHalts.stepCostBudget_eq_RAM S b ▸
    Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhBoundsH.fgKeyInd1KeyGapDhKindAtomicProgH_totalCost_le
      S b

end Computational.Proofs.WordRAM.Form1.PqTagCapSig
