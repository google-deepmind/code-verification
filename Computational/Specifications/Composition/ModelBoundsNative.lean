/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Game.ModelIface

/-!
# Model-adversary query bounds (DSL-free)

**Trusted: definitions used by the statement.** Defines `composedIsInstQuery` and
`ModelAdversaryPerInstanceBounded`, used by `Composition/HeadlineClean.lean`
without importing `Proofs/ReductionDsl/`. See
`Computational/docs/TRUSTED_BASE.md`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open OracleComp OracleSpec MeasureTheory ENNReal
open CryptoGames CryptoGames.LibsignalSM Ratchet LibsignalInst LibsignalSession
  CryptoGames.LibsignalSessionApi HMAC HKDF CBC LibsignalAead SM SM.Construction CKA AEADScheme
  MACScheme WireAEAD FSAEAD CryptoGames.Ratchet.LibsignalSim CryptoGames.FSAEAD.Thm5
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.LibsignalSpqrV1

namespace CryptoVerification.E2E

/-- Whether a `composedSpec` query targets secure-messaging instance `k`. -/
def composedIsInstQuery {S : SignalPqxdh.Setup} {ℓ : ℕ} {St : Type} (k : ℕ) :
    (composedSpec S ℓ St).Domain → Bool
  | .inr ⟨i, _⟩ => i == k
  | _ => false

/-- Query bounds for an adversary `A` of `G(Σ_model)`: bounds random-oracle, initiator, responder,
total `KeyInd`, non-RO `KeyInd`, `startDR` (`≤ S.N_send_tot` and `≤ qStart`), per-instance ratchet
(`≤ qs k` for `k < qStart`), and total ratchet (`≤ ∑ k < qStart, qs k`) queries. -/
def ModelAdversaryPerInstanceBounded {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (A : OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool)
    (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) : Prop :=
  A.IsQueryBoundP (fun q => q matches .inl (.inl (.inr (.roQuery _)))) b.q_ro ∧
  A.IsQueryBoundP (fun q => q matches .inl (.inl (.inr (.initiateOPK ..)))
      || q matches .inl (.inl (.inr (.initiateNoOPK ..)))) S.N_send_tot ∧
  A.IsQueryBoundP (fun q => q matches .inl (.inl (.inr (.acceptOPK ..)))
      || q matches .inl (.inl (.inr (.acceptNoOPK ..)))) S.N_recv_tot ∧
  A.IsQueryBoundP (fun q => q matches .inl (.inl (.inr _))) b.q_total ∧
  A.IsQueryBoundP (fun q => q matches .inl (.inl (.inr _))
      && !(q matches .inl (.inl (.inr (.roQuery _))))) b.q_on ∧
  A.IsQueryBoundP (fun q => q matches .inl (.inr _)) S.N_send_tot ∧
  A.IsQueryBoundP (fun q => q matches .inr _) (∑ k ∈ Finset.range qStart, qs k) ∧
  A.IsQueryBoundP (fun q => q matches .inl (.inr _)) qStart ∧
  ∀ k < qStart, A.IsQueryBoundP (fun q => composedIsInstQuery k q) (qs k)

/-- Split-aware uniform composition step-cost budget: clamps per-step table scans and driver state
at the online query count `M_on = min b.q_on b.q_total` (matching the online-clamped composition
reductions) while multiplying by total queries `b.q_total + qStart + qDR + 1`. Strictly linear in
offline random-oracle queries `b.q_ro`, dominates `bhE2ECostBudget` at `onlineClampedBudget b`, and
satisfies `bhE2ECostBudgetByKindN ≤ 2 * bhE2ECostBudgetSplit` when `w ≤ 192` and
`3 * qTot + 1 < 2 ^ w`. -/
def bhE2ECostBudgetSplit (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget)
    (qStart qDR qInst qep ℓ : ℕ) : ℕ :=
  let M_on := min b.q_on b.q_total
  let nId := min M_on S.N_id
  let nSpk := min M_on S.N_spk_tot
  let nOpk := min M_on S.N_opk_tot
  let nSend := min M_on S.N_send_tot
  let nRecv := min M_on S.N_recv_tot
  let nInst := min qStart nSend
  2 ^ 11 * (b.q_total + qStart + qDR + 1) *
      (M_on + nOpk + nInst + qInst + Nat.log 2 qep +
        10 * (nId + nSpk + nSend + nRecv) + maxForwardJumps + ℓ + 1) +
    2 ^ 13 * nInst * (nId + nSpk + nRecv + 1)

/-- Strict-strengthening split-aware uniform composition step-cost budget:
`min (bhE2ECostBudget ...) (bhE2ECostBudgetSplit ...)`. Never exceeds the unsplit
`bhE2ECostBudget` (equality whenever `b.q_total ≤ b.q_on`, in particular `b.q_ro = 0`), while
staying strictly linear in offline random-oracle queries `b.q_ro` via `bhE2ECostBudgetSplit`. -/
def bhE2ECostBudgetMin (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget)
    (qStart qDR qInst qep ℓ : ℕ) : ℕ :=
  min (bhE2ECostBudget S b qStart qDR qInst qep ℓ)
      (bhE2ECostBudgetSplit S b qStart qDR qInst qep ℓ)

/-- The combined cost budget never exceeds the unsplit `bhE2ECostBudget`. -/
theorem bhE2ECostBudgetMin_le_unsplit (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget)
    (qStart qDR qInst qep ℓ : ℕ) :
    bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ ≤
      bhE2ECostBudget S b qStart qDR qInst qep ℓ :=
  Nat.min_le_left _ _

/-- The combined cost budget never exceeds the split-aware `bhE2ECostBudgetSplit`. -/
theorem bhE2ECostBudgetMin_le_split (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget)
    (qStart qDR qInst qep ℓ : ℕ) :
    bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ ≤
      bhE2ECostBudgetSplit S b qStart qDR qInst qep ℓ :=
  Nat.min_le_right _ _

end CryptoVerification.E2E
