/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Pqxdh.Security.Auth.Game
public import Computational.Proofs.IntermediateSpecs.ReductionDsl.TargetCodecs

/-!
# Step-cost and block-size budgets for the PQXDH reductions

**Not trusted (moved out of `Specifications/`, D-14b).** No headline theorem depends on
this module; it was moved verbatim during the `ReductionDsl` retirement and is kept for the
existing proofs that use it.

**Checked by Lean.**

Explicit polynomial resource budgets, size-honesty predicates, and oracle query weights for the
deep-embedded `ReductionDsl` PQXDH reductions (`KeyInd` and `Auth`) over `pqAtomicOps` and
`pqAtomicSamplers`.

The quadratic lead `stepCostLead = 2 ^ 16 + 64 * (authMaxWireLen - 32)` scales with the
first-message wire length, covering per-query byte work on `pqRatchetMsg` / `aeadCt`.

In `stepCostBudget S b`, dynamic DH-key and session tables start empty and grow by at most one
entry per game query, so their sizes are bounded by `M_dh = min q_total N_dh` and
`M_sess = min q_total N_sess_tot`. Each of the at most `q_total` game queries incurs `O(q_total)`
work for random-oracle and adversarial-key scans, `O(M_dh + M_sess)` for key and session scans,
and `O(⌊log₂ N_dh⌋ + ⌊log₂ N_sess_tot⌋)` for `Ty.tbl` index arithmetic; final extraction adds a
one-shot `O(M_dh² + M_dh · M_sess)` pass.

In `stepCostBudgetSplit S b q_off`, online queries (`M_on = min q_on q_total`) and offline
random-oracle queries (`M_off = min q_off q_total`) are accounted separately via
`CostBoundedByKind`: only online queries allocate keys and sessions (clamping `M_dh` and `M_sess`
against `M_on`), while random-oracle lookups and bilinear random-oracle-by-session consistency
checks (`O(M_off · M_on)`) are charged separately. Because neither budget dominates the
other across all `b`, the headline reduction bundles state both bounds.
-/

@[expose] public section

set_option autoImplicit false

namespace SignalPqxdh.Security

open _root_.ReductionDsl
open OracleSpec OracleComp
open SignalPqxdh.Costed

/-- Size-proportional part of `stepCostLead`: `64` steps per first-message wire byte beyond the
    32-byte baseline. This is the only line that fixes the per-byte coefficient. -/
def stepCostLeadExtra : Nat := 64 * ((authMaxWireLen : Nat) - 32)

/-- Leading per-query coefficient of the step-cost budgets: `2 ^ 16` plus `64` steps per byte of
    first-message wire length beyond a 32-byte baseline. Each game query may scan, hash, or
    re-encode `O(authMaxWireLen)` bytes of `pqRatchetMsg` / `aeadCt` (word-level byte loops in
    HMAC, AEAD, and wire codecs), so the lead grows linearly in `authMaxWireLen`; at
    `authMaxWireLen = 32` it is exactly `2 ^ 16`. -/
def stepCostLead : Nat := 2 ^ 16 + stepCostLeadExtra

/-- Splits `stepCostLead` into the `2 ^ 16` baseline and the size-proportional part. -/
theorem stepCostLead_eq_add : stepCostLead = 2 ^ 16 + stepCostLeadExtra := rfl


/-- `stepCostLead` is at least the `authMaxWireLen = 32` baseline `2 ^ 16`. -/
theorem two_pow_16_le_stepCostLead : 2 ^ 16 ≤ stepCostLead := Nat.le_add_right _ _

/-- Floor on `stepCostLead` used by the gates whose `authMaxWireLen = 8192` cost genuinely exceeds
    the `2 ^ 16` baseline (binding: the `prfHmac` gate, which needs a lead of about `492369`).
    `498016 = 2 ^ 16 + 53 * 8160`, so this holds for every per-byte coefficient `≥ 53`. -/
theorem stepCostLead_floor_le : 498016 ≤ stepCostLead := by decide

/-- Polynomial syntactic step-cost budget for `CostedReduction.totalCost` and
    `TwoStageCostedReduction.totalCost` across all PQXDH reductions. -/
def stepCostBudget (S : Setup) (b : QueryBudget) : Nat :=
  let M_dh := min b.q_total S.N_dh
  let M_sess := min b.q_total S.N_sess_tot
  stepCostLead * (b.q_total + 1) * (b.q_total + 1) +
    2 ^ 15 * (b.q_total + 1) * (M_dh + M_sess) +
    2 ^ 10 * (b.q_total + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
    2 ^ 11 * M_dh ^ 2 + 2 ^ 8 * M_dh * M_sess

/-- Polynomial block-, bit-, and list-size budget for reduction outputs when challenge inputs,
    encoded game queries, and target answers fit in `ℓ` blocks. -/
def outputSizeBudget (S : Setup) (b : QueryBudget) (ℓ : Nat) : Nat :=
  2 * stepCostBudget S b * (ℓ + 1) + 2 * (b.q_total + 1) * ℓ

/-- Per-kind syntactic step-cost budget for `totalCostByKind` when the adversary makes at most
    `M_on = min b.q_on b.q_total` online queries and `M_off = min q_off b.q_total` offline
    random-oracle queries (`q_off = b.q_ro` for `KeyInd`, `b.q_ro + b.q_roRoot` for `Auth`).
    Because only online queries create keys and sessions, `M_dh` and `M_sess` clamp against `M_on`,
    while random-oracle lookups over at most `K = M_off + 2 * M_on + 1` entries (`O(bits K)` per
    balanced-tree lookup/insert) and bilinear random-oracle-by-session consistency checks
    (`2 ^ 13 * M_off * M_on`) are charged separately. -/
def stepCostBudgetSplit (S : Setup) (b : QueryBudget) (q_off : Nat) : Nat :=
  let M_on := min b.q_on b.q_total
  let M_off := min q_off b.q_total
  let M_dh := min M_on S.N_dh
  let M_sess := min M_on S.N_sess_tot
  stepCostLead * (M_on + 1) * (M_on + 1) +
    2 ^ 15 * (M_on + 1) * (M_dh + M_sess) +
    2 ^ 10 * (M_on + M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
    2 ^ 13 * (M_off + M_on) * (bits (M_off + 2 * M_on + 1) + 4) +
    2 ^ 13 * M_off * M_on +
    2 ^ 11 * M_dh ^ 2 + 2 ^ 8 * M_dh * M_sess

/-- `stepCostBudget` dominates its unfolded shape with any lead `L ≤ stepCostLead`. Lower-bound
    proofs state their polynomial against `L` (`2 ^ 16`, or `498016` via `stepCostLead_floor_le`)
    and close the gap with this lemma, so they never mention the value of `stepCostLead`. -/
theorem le_stepCostBudget_of_lead_le {L : Nat} (hL : L ≤ stepCostLead) (S : Setup)
    (b : QueryBudget) :
    L * (b.q_total + 1) * (b.q_total + 1) +
        2 ^ 15 * (b.q_total + 1) * (min b.q_total S.N_dh + min b.q_total S.N_sess_tot) +
        2 ^ 10 * (b.q_total + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
        2 ^ 11 * min b.q_total S.N_dh ^ 2 + 2 ^ 8 * min b.q_total S.N_dh * min b.q_total S.N_sess_tot ≤
      stepCostBudget S b := by
  unfold stepCostBudget; dsimp only
  have := Nat.mul_le_mul_right (b.q_total + 1) (Nat.mul_le_mul_right (b.q_total + 1) hL)
  omega

/-- `stepCostBudgetSplit` analogue of `le_stepCostBudget_of_lead_le`. -/
theorem le_stepCostBudgetSplit_of_lead_le {L : Nat} (hL : L ≤ stepCostLead) (S : Setup)
    (b : QueryBudget) (q_off : Nat) :
    L * (min b.q_on b.q_total + 1) * (min b.q_on b.q_total + 1) +
        2 ^ 15 * (min b.q_on b.q_total + 1) *
          (min (min b.q_on b.q_total) S.N_dh + min (min b.q_on b.q_total) S.N_sess_tot) +
        2 ^ 10 * (min b.q_on b.q_total + min q_off b.q_total + 1) *
          (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
        2 ^ 13 * (min q_off b.q_total + min b.q_on b.q_total) *
          (bits (min q_off b.q_total + 2 * min b.q_on b.q_total + 1) + 4) +
        2 ^ 13 * min q_off b.q_total * min b.q_on b.q_total +
        2 ^ 11 * min (min b.q_on b.q_total) S.N_dh ^ 2 +
        2 ^ 8 * min (min b.q_on b.q_total) S.N_dh * min (min b.q_on b.q_total) S.N_sess_tot ≤
      stepCostBudgetSplit S b q_off := by
  unfold stepCostBudgetSplit; dsimp only
  have := Nat.mul_le_mul_right (min b.q_on b.q_total + 1)
    (Nat.mul_le_mul_right (min b.q_on b.q_total + 1) hL)
  omega

export _root_.ReductionDsl (ValFits)

/-- Degree in the run-local value width of the honest time budget `timeBudgetDeg` for every PQXDH
reduction (fixed by the headline, independent of the reduction). -/
def pqTimeDeg : Nat := 1

/-- Headline fixity of the PQXDH reductions (chosen by the statement, never by a reduction):
`AtomicSort.fixed` sorts are fixed-width (at most one block); run `.nat` values carry no bit-length
bound (`natBits = none`, so `.nat` leaves are charged at the run width `W`, still degree 1). -/
def pqFix (_S : Setup) (_b : QueryBudget) : Ty.Fix pqAtomicSig :=
  ⟨AtomicSort.fixed, none⟩

/-- Operator size-honesty: every operator `o` in `O` increases the `ValFits` size bound by at most
    its declared cost `O.cost o`. -/
abbrev PqOpsSizeHonest {S : Sig}
    (O : Ops S) : Prop :=
  ∀ (o : O.Op) (x : (O.dom o).denote) (B : ℕ),
    ValFits B (O.dom o) x → ValFits (B + O.cost o) (O.cod o) (O.eval o x)

/-- Sampler size-honesty: every output in the support of `X.samp s x` increases the `ValFits` size
    bound by at most `X.sCost s`. -/
abbrev PqSampSizeHonest {S : Sig} (X : Samplers S) : Prop :=
  ∀ (s : X.Samp) (x : (X.sDom s).denote) (B : ℕ),
    ValFits B (X.sDom s) x →
    ∀ y ∈ support (X.samp s x), ValFits (B + X.sCost s) (X.sTy s) y

/-- Program-size, honest-time, and run-local output-size bound for a one-stage reduction `R`:
    bounds `R.size`, bounds `totalCost + ioTotalF (pqFix S b)` (fixed-width sorts charged one
    block) at width `outputSizeBudget S b ℓ` by `timeBudgetDeg` at degree `pqTimeDeg`,
    and requires every run value (`CostedReduction.RunFits`: `init` outputs, adversary output
    and handler state after `A`, and final output) to fit in `outputSizeBudget S b ℓ` whenever
    the challenge input, all at most `b.q_total` adversary game queries, and all target answers
    on the run fit in `ℓ` and every encoded game query is fixed-width under `pqFix S b`
    (`AllGameQueriesFixFits`, option D-P). -/
def GRedBlockBounded {ι κ : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {G : OracleSpec κ} {C : GameCodec pqAtomicSig G}
    {rIn out : Ty pqAtomicSig}
    (S : Setup) (b : QueryBudget) (ℓ : Nat)
    (R : CostedReduction pqAtomicOps I G C rIn .unit .bool out) : Prop :=
  R.size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) ∧
  R.totalCost b.q_total + R.ioTotalF (pqFix S b) b.q_total (outputSizeBudget S b ℓ) ≤
    timeBudgetDeg (stepCostBudget S b) pqTimeDeg (outputSizeBudget S b ℓ) ∧ (
  ∀ (A : Unit → OracleComp (unifSpec + G) Bool),
    (∀ u, (A u).IsQueryBoundP (fun q => SignalPqxdh.isGameQuery q = true) b.q_total) →
    (∀ u, AllGameQueriesFit ℓ C (A u)) →
    (∀ u, AllGameQueriesFixFits (pqFix S b) C (A u)) →
    ∀ (x : rIn.denote), ValFits ℓ rIn x → rIn.FixFits (pqFix S b) x →
      R.RunFits ℓ (outputSizeBudget S b ℓ) A x ∧ R.RunFixFits (pqFix S b) ℓ A x)

/-- Program-size, honest-time, and run-local output-size bound for a two-stage reduction `R`:
    bounds `R.size`, bounds `totalCost + ioTotalF (pqFix S b)` (fixed-width sorts charged one
    block) at width `outputSizeBudget S b ℓ` by `timeBudgetDeg` at degree `pqTimeDeg`,
    and requires every run value (`TwoStageCostedReduction.RunFits`: `init` outputs, stage-1
    challenge, `Mid` state, `resume` and `handlePost` results, and final output) to fit in
    `outputSizeBudget S b ℓ` whenever inputs, adversary game queries, and target answers on the run
    fit in `ℓ` and encoded game queries are fixed-width under `pqFix S b` (`AllGameQueriesFixFits`,
    option D-P). -/
def GRed2BlockBounded {ι κ : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {G : OracleSpec κ} {C : GameCodec pqAtomicSig G}
    {rIn ch rIn2 out : Ty pqAtomicSig}
    (S : Setup) (b : QueryBudget) (ℓ : Nat)
    (R : TwoStageCostedReduction pqAtomicOps I G C rIn .unit .bool ch rIn2 out) : Prop :=
  R.size ≤ reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) ∧
  R.totalCost b.q_total + R.ioTotalF (pqFix S b) b.q_total (outputSizeBudget S b ℓ) ≤
    timeBudgetDeg (stepCostBudget S b) pqTimeDeg (outputSizeBudget S b ℓ) ∧ (
  ∀ (A : Unit → OracleComp (unifSpec + G) Bool),
    (∀ u, AllGameQueriesFit ℓ C (A u)) →
    (∀ u, AllGameQueriesFixFits (pqFix S b) C (A u)) →
    ∀ (x : rIn.denote), ValFits ℓ rIn x → rIn.FixFits (pqFix S b) x →
      R.RunFits ℓ (outputSizeBudget S b ℓ) b.q_total false A x ∧
      R.RunFixFits (pqFix S b) ℓ b.q_total false A x)

/-- Unit primitive-query weight on `pqPrimIface`. -/
def primIfacePrimQueryWeight : PTag → ℕ := fun _ => 1

/-- Primitive-query weight on `PTag ⊕ ChalTag` (1 on `PTag`, 0 on `ChalTag`). -/
def chalIfacePrimQueryWeight {ChalTag : Type} : PTag ⊕ ChalTag → ℕ
  | .inl _ => 1
  | .inr _ => 0

/-- Signing-query weight on `pqSigAndDdhIface` (1 on `.inr (.inl _)`, 0 otherwise). -/
def chalIfaceSigQueryWeight : PTag ⊕ (ℕ+ ⊕ Unit) → ℕ
  | .inr (.inl _) => 1
  | _ => 0

/-- DDH-query weight on `pqSigAndDdhIface` (1 on `.inr (.inr ())`, 0 otherwise). -/
def chalIfaceDdhQueryWeight : PTag ⊕ (ℕ+ ⊕ Unit) → ℕ
  | .inr (.inr ()) => 1
  | _ => 0

/-- Zero query weight on pure coin samplers. -/
def samplerZeroQueryWeight {Samp : Type} : Samp → ℕ := fun _ => 0

end SignalPqxdh.Security

namespace SignalPqxdh.Costed

export SignalPqxdh.Security (
  stepCostLead stepCostLeadExtra stepCostLead_eq_add two_pow_16_le_stepCostLead stepCostLead_floor_le
  le_stepCostBudget_of_lead_le le_stepCostBudgetSplit_of_lead_le
  stepCostBudget outputSizeBudget stepCostBudgetSplit ValFits PqOpsSizeHonest
  PqSampSizeHonest pqTimeDeg pqFix
  GRedBlockBounded GRed2BlockBounded
  primIfacePrimQueryWeight chalIfacePrimQueryWeight chalIfaceSigQueryWeight
  chalIfaceDdhQueryWeight samplerZeroQueryWeight
)

end SignalPqxdh.Costed

namespace SignalPqxdh.Security.Costed

export SignalPqxdh.Security (
  stepCostLead stepCostLeadExtra stepCostLead_eq_add two_pow_16_le_stepCostLead stepCostLead_floor_le
  le_stepCostBudget_of_lead_le le_stepCostBudgetSplit_of_lead_le
  stepCostBudget outputSizeBudget stepCostBudgetSplit ValFits PqOpsSizeHonest
  PqSampSizeHonest pqTimeDeg pqFix
  GRedBlockBounded GRed2BlockBounded
  primIfacePrimQueryWeight chalIfacePrimQueryWeight chalIfaceSigQueryWeight
  chalIfaceDdhQueryWeight samplerZeroQueryWeight
)

end SignalPqxdh.Security.Costed
