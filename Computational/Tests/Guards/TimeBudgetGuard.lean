/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Game.StatementBinaryHarnessCore
public import Computational.Proofs.LegacySpec.Pqxdh.Security.CostedBudgets

/-!
# Honest-Time Bounds in Headline Reduction Predicates

**Checked by Lean.** `totalCost` is an op count: one table entry `O.cost o` pays for `O.eval o`
on inputs of any width, so it is not a running time. This module checks that
`ReductionDsl.timeBudget c W = c * 2 ^ 12 * (W + 1) ^ 4`, that `atomicSig` carries the honest I/O
size `AtomicSort.io` and cap `AtomicSort.ioCap`, that `CostedReduction.ioTotal` charges each
handled query the codec caps, and that `GRedBounded`, `GRed2Bounded`, `GTwoStageBounded`,
`GRedBlockBounded`, and `GRed2BlockBounded` each require `SigIoCapSound`/`OpsNoTbl` (the
`GRed*Bounded` forms) and bound `totalCost + ioTotal` at the run width by `timeBudget`; the PQXDH
`GRedBlockBounded`/`GRed2BlockBounded` instead bound `totalCost + ioTotalF (pqFix S b)` by
`timeBudgetDeg _ pqTimeDeg`, with `pqTimeDeg = 1` and `pqFix S b = ⟨AtomicSort.fixed, none⟩`.
-/

@[expose] public section

set_option autoImplicit false

namespace CryptoVerification.E2E.Guards.TimeBudget

open OracleSpec OracleComp

theorem timeBudget_eq (c W : ℕ) : ReductionDsl.timeBudget c W = c * 2 ^ 12 * (W + 1) ^ 4 := rfl

theorem timeBudgetDeg_eq (c d W : ℕ) :
    ReductionDsl.timeBudgetDeg c d W = c * 2 ^ 12 * (W + 1) ^ d := rfl

theorem pqTimeDeg_eq : SignalPqxdh.Security.pqTimeDeg = 1 := rfl

theorem pqFix_eq (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) :
    SignalPqxdh.Security.pqFix S b = ⟨ReductionDsl.AtomicSort.fixed, none⟩ := rfl

theorem atomicSig_io_eq (ℓ : ℕ) (Pt : Type) :
    (ReductionDsl.atomicSig ℓ Pt).io = ReductionDsl.AtomicSort.io ℓ Pt := rfl

theorem atomicSig_ioCap_eq (ℓ : ℕ) (Pt : Type) :
    (ReductionDsl.atomicSig ℓ Pt).ioCap = ReductionDsl.AtomicSort.ioCap := rfl

theorem ioTotal_eq {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : ReductionDsl.Iface S T} {G : OracleSpec κ}
    {C : ReductionDsl.GameCodec S G} {rIn aIn aOut out : ReductionDsl.Ty S}
    (R : ReductionDsl.CostedReduction O I G C rIn aIn aOut out) (q W : ℕ) :
    R.ioTotal q W = R.init.ioCharge W + q * (R.handle.ioCharge W + C.Q.ioCap W + C.R.ioCap W) +
      R.finish.ioCharge W := rfl

theorem time_le_of_GRedBounded {S : ReductionDsl.Sig}
    {O : ReductionDsl.Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : ReductionDsl.Iface S T} {G : OracleSpec κ}
    {C : ReductionDsl.GameCodec S G} {rIn aIn aOut out : ReductionDsl.Ty S}
    (R : ReductionDsl.CostedReduction O I G C rIn aIn aOut out)
    (wTag : I.Tag → ℕ) (wSamp : I.smp.Samp → ℕ) (q qOut costBudget : ℕ)
    (h : CryptoVerification.LibsignalSession.GRedBounded R wTag wSamp q qOut costBudget) :
    ReductionDsl.SigIoCapSound S ∧ ReductionDsl.OpsNoTbl O ∧
      ∀ B, R.totalCost q + R.ioTotal q (2 * (costBudget + q + 1) * (B + 1)) ≤
        ReductionDsl.timeBudget costBudget (2 * (costBudget + q + 1) * (B + 1)) :=
  ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

theorem time_le_of_GTwoStageBounded {S : ReductionDsl.Sig}
    {O : ReductionDsl.Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : ReductionDsl.Iface S T} {G : OracleSpec κ}
    {C : ReductionDsl.GameCodec S G} {rIn aIn aOut ch rIn2 out : ReductionDsl.Ty S}
    (R : ReductionDsl.TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (wTag : I.Tag → ℕ) (wSamp : I.smp.Samp → ℕ) (q qOut costBudget : ℕ)
    (h : CryptoVerification.LibsignalSession.GTwoStageBounded R wTag wSamp q qOut costBudget) :
    ReductionDsl.SigIoCapSound S ∧ ReductionDsl.OpsNoTbl O ∧
      ∀ B, R.totalCost q + R.ioTotal q (2 * (costBudget + 2 * q + 1) * (B + 1)) ≤
        ReductionDsl.timeBudget costBudget (2 * (costBudget + 2 * q + 1) * (B + 1)) :=
  ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

theorem time_le_of_GRed2Bounded {S : ReductionDsl.Sig}
    {O : ReductionDsl.Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : ReductionDsl.Iface S T} {G : OracleSpec κ}
    {C : ReductionDsl.GameCodec S G} {rIn aIn aOut ch rIn2 out : ReductionDsl.Ty S}
    (R : ReductionDsl.TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (wTag : I.Tag → ℕ) (wSamp : I.smp.Samp → ℕ) (q qOut costBudget : ℕ) (dflt : aOut.denote)
    (h : CryptoVerification.E2E.GRed2Bounded R wTag wSamp q qOut costBudget dflt) :
    ReductionDsl.SigIoCapSound S ∧ ReductionDsl.OpsNoTbl O ∧
      ∀ B, R.totalCost q + R.ioTotal q (2 * (costBudget + q + 1) * (B + 1)) ≤
        ReductionDsl.timeBudget costBudget (2 * (costBudget + q + 1) * (B + 1)) :=
  ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩

theorem time_le_of_GRedBlockBounded {ι κ : Type} {T : OracleSpec ι}
    {I : ReductionDsl.Iface SignalPqxdh.Costed.pqAtomicSig T} {G : OracleSpec κ}
    {C : ReductionDsl.GameCodec SignalPqxdh.Costed.pqAtomicSig G}
    {rIn out : ReductionDsl.Ty SignalPqxdh.Costed.pqAtomicSig}
    (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) (ℓ : ℕ)
    (R : ReductionDsl.CostedReduction SignalPqxdh.Costed.pqAtomicOps I G C rIn .unit .bool out)
    (h : SignalPqxdh.Security.GRedBlockBounded S b ℓ R) :
    R.totalCost b.q_total +
        R.ioTotalF (SignalPqxdh.Security.pqFix S b) b.q_total
          (SignalPqxdh.Security.outputSizeBudget S b ℓ) ≤
      ReductionDsl.timeBudgetDeg (SignalPqxdh.Security.stepCostBudget S b)
        SignalPqxdh.Security.pqTimeDeg (SignalPqxdh.Security.outputSizeBudget S b ℓ) :=
  h.2.1

theorem time_le_of_GRed2BlockBounded {ι κ : Type} {T : OracleSpec ι}
    {I : ReductionDsl.Iface SignalPqxdh.Costed.pqAtomicSig T} {G : OracleSpec κ}
    {C : ReductionDsl.GameCodec SignalPqxdh.Costed.pqAtomicSig G}
    {rIn ch rIn2 out : ReductionDsl.Ty SignalPqxdh.Costed.pqAtomicSig}
    (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) (ℓ : ℕ)
    (R : ReductionDsl.TwoStageCostedReduction SignalPqxdh.Costed.pqAtomicOps I G C rIn .unit .bool
      ch rIn2 out)
    (h : SignalPqxdh.Security.GRed2BlockBounded S b ℓ R) :
    R.totalCost b.q_total +
        R.ioTotalF (SignalPqxdh.Security.pqFix S b) b.q_total
          (SignalPqxdh.Security.outputSizeBudget S b ℓ) ≤
      ReductionDsl.timeBudgetDeg (SignalPqxdh.Security.stepCostBudget S b)
        SignalPqxdh.Security.pqTimeDeg (SignalPqxdh.Security.outputSizeBudget S b ℓ) :=
  h.2.1

end CryptoVerification.E2E.Guards.TimeBudget
