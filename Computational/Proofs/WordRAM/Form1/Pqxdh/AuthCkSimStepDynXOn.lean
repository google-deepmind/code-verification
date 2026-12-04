/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXBase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXSR  -- proof-setup: allow-public-import

/-!
# Kind-`0` (`on`) per-step `exactX` glue for `canonAuCkR.handle`
(`AuthCkSimStepDynXOn`, `#17 PQ-AU-SIM-ck`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

**Internal intermediate.** `canonAuCk_handle_exactX_on_le_of_sr` combines the base-arm bound
`canonAuCk_handle_exactX_base_le` with an *explicitly supplied* send/recv-arm bound `hSR` (bound function `srB`) (same
shape as `canonAuCk_handle_exactX_sr_le` of `AuthCkSimStepDynXSR`). The argument-free,
consumer-facing **`canonAuCk_handle_exactX_on_le`** instantiates `hSR` with that lemma
(`srB Lq := max (ckSendPoly.eval ..) (ckRecvPoly.eval ..)`); consumers (#17/#18 ledgers) must use
only that version. No wire caps, no `n`
bound.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXOn

open _root_.SignalPqxdh (AuthQuery QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec)
open _root_.SignalPqxdh.Security.RAM (authGame)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuCkR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatAuthPrimG)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimFinX (auCkAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimFinClose (CkStTy pos64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (FuelPoly.eval)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXCore (CkDynStInv)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXBase (IsBaseAuthQ ckBasePoly
  canonAuCk_handle_exactX_base_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXSR (ckSendPoly ckRecvPoly
  canonAuCk_handle_exactX_sr_le)

/-- The four `send`/`recv` (kind-`0`) queries. -/
@[expose] def IsCkSRAuthQ {S : Setup} : AuthQuery S → Prop
  | .sendOPK .. | .sendNoOPK .. | .recvOPK .. | .recvNoOPK .. => True
  | _ => False

/-- The ten kind-`0` (`on`) queries: base arms plus `send`/`recv`. -/
@[expose] def IsOnAuthQ {S : Setup} (t : AuthQuery S) : Prop :=
  IsBaseAuthQ t ∨ IsCkSRAuthQ t

/-- The send/recv per-step bound, as a hypothesis shape, for an arbitrary bound function
`srB : ℕ → ℕ` of `Lq` (instantiated with the max of the separate send/recv `.eval`s, which is
tighter than `.eval` of their coefficient-wise `FuelPoly.max`). -/
@[expose] def CkSRStepBound (S : Setup) (b : QueryBudget) (srB : ℕ → ℕ) : Prop :=
  ∀ {w : ℕ} (hw : 64 ≤ w), w ≤ 192 → ∀ {Lq : ℕ} {s : CkStTy.denote} (t : AuthQuery S),
    IsCkSRAuthQ t → CkDynStInv Lq s → ((authGame S).encQ t).length / 9 ≤ Lq →
    exactX (auCkAns w (pos64 hw)) (pqAuthEMF w) (pqECNatAuthPrimG w (pos64 hw) authAnsCap)
        (canonAuCkR S b w (pos64 hw)).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      srB Lq

/-- **Kind-`0` per-step bound, cap-free (internal; SR bound supplied as `hSR`).** -/
theorem canonAuCk_handle_exactX_on_le_of_sr (S : Setup) (b : QueryBudget) (srB : ℕ → ℕ)
    (hSR : CkSRStepBound S b srB) {w : ℕ} (hw : 64 ≤ w) (hw2 : w ≤ 192) {Lq : ℕ}
    {s : CkStTy.denote} (t : AuthQuery S) (ht : IsOnAuthQ t) (hs : CkDynStInv Lq s)
    (hq : ((authGame S).encQ t).length / 9 ≤ Lq) :
    exactX (auCkAns w (pos64 hw)) (pqAuthEMF w) (pqECNatAuthPrimG w (pos64 hw) authAnsCap)
        (canonAuCkR S b w (pos64 hw)).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      max (ckBasePoly.eval (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh Lq)
        (srB Lq) := by
  rcases ht with ht | ht
  · exact (canonAuCk_handle_exactX_base_le S b hw hw2 t ht hs hq).trans (le_max_left _ _)
  · exact (hSR hw hw2 t ht hs hq).trans (le_max_right _ _)

/-- **Kind-`0` per-step bound, cap-free, argument-free (consumer-facing).** -/
theorem canonAuCk_handle_exactX_on_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (hw2 : w ≤ 192) {Lq : ℕ} {s : CkStTy.denote} (t : AuthQuery S) (ht : IsOnAuthQ t)
    (hs : CkDynStInv Lq s) (hq : ((authGame S).encQ t).length / 9 ≤ Lq) :
    exactX (auCkAns w (pos64 hw)) (pqAuthEMF w) (pqECNatAuthPrimG w (pos64 hw) authAnsCap)
        (canonAuCkR S b w (pos64 hw)).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      max (ckBasePoly.eval (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh Lq)
        (max (ckSendPoly.eval (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh Lq)
          (ckRecvPoly.eval (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh Lq)) :=
  canonAuCk_handle_exactX_on_le_of_sr S b _
    (fun {_} hw hw2 {_} {_} t ht hs hq => canonAuCk_handle_exactX_sr_le S b hw hw2 t
      (by cases t <;> trivial) hs hq)
    hw hw2 t ht hs hq

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXOn
