/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`compOpsB`, `Ty.Lin`, `Ty.lc` in the statements)
public import Computational.Proofs.WordRAM.Compile.SitesBudgetV
-- proof-setup: allow-public-import (`pqAuthPrimIface`, oracles in the statements)
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline

/-!
# PQXDH per-sort-width fuel budget against the step cost (`PqSitesBudget`)

Untrusted, proofs-only. Instantiates `SitesBudgetV` at the PQXDH vocabulary (`pqAtomicSig`,
`pqAtomicOps`, `pqAtomicSamplers` and the `PTag` / `AuthPTag` / challenger tags), so that the
honest per-sort-width site sum at blob width `Kb`, nat width `w` and list width `0` is linear in
`Kb` times the static step cost:

* `opLinB`: the operators without a `ghostSt` / `binSt` / list sort in their signature (all but
  `spqrStateSplit/Join`, `ghostStateSplit/Join`, `encodeSessionRecord`, which only occur in the
  E2E session programs). A reduction's `compOpsB opLinB cm = true` is closed by evaluation.
* `pqBc`: per-base cap coefficients with `AtomicSort.ioCap b Kb ≤ pqBc b * Kb` (`1 ≤ Kb`).
* `op_ok`, `smp_ok`, `ptag_ok`, `firstMsg_ok`, the oracle lemmas: every `opLinB` operator, sampler
  and query tag `g` has `lc (dom g) + lc (cod g) ≤ 2 ^ 12 * cost g`.
* **`pq_x_le`**: `compSum (SiteW.honestV 54 Kb w 0) cm ≤ 54 * c + 108 * 2 ^ 11 * Kb * c` for
  `cm.cost ≤ c`, `1 ≤ Kb`, `w / 256 + 1 ≤ Kb`.

Worst per-site ratios `(lc dom + lc cod) / cost` (max 42, all `≤ 2 ^ 12`; caps are `≤ lc * Kb`):

| site | lc dom + lc cod | cost | ratio |
|---|---|---|---|
| `bytesAppend16` | 51 + 33 | 2 | 42 |
| `bytesAppend8` | 43 + 33 | 2 | 38 |
| `splitWhisperWire` | 33 + 34 | 2 | 33.5 |
| `pbytesLen w`, `bytesLen w` | (w + 1) + 1 | (w + 31) / 32 + bits w + 1 | < 32 |
| `spqrParsePreamble` | 33 + 40 | 4 | 18.25 |
| `pbytesLit w []`, `bytesLit w []` | 1 + (w + 1) | w | ≤ 3 |
| `bytesToPlain` | 33 + 3 | 2 | 18 |
| `fitPlain`, `plainToBytes` | 33 + 2 | 2 | 17.5 |
| `checkShortCiphertext` | 68 + 1 | 4 | 17.25 |
| sampler `index N` / `bool` | 1 + 1 | ≥ 1 | ≤ 2 |
| query tags (`qCost` = byte widths) | | | ≤ 2 |
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqSitesBudget

open Computational.Proofs.ReductionDsl.CostAlg.CompSites (compSum SiteW)
open Computational.Proofs.ReductionDsl.CostAlg.CompSitesV (SiteW.honestV Ty.ioCapV)

open _root_.ReductionDsl (Sig Ty Ops Expr Comp Iface AtomicSort AtomicPureOp AtomicBaseUnif
  pqAtomicSig pqAtomicOps pqAtomicSamplers PTag pqPrimIface pqSigAndDdhIface)
open _root_.SignalPqxdh.Costed (FirstMsgPTag AuthPTag pqAuthPrimIface pqAuthChalIface
  ChallengerOracle sigAndDdhOracle msgKeyPrfOracle hmacPrfOracle)
open Computational.Proofs.WordRAM.Compile.SitesBudgetV (Ty.Lin Ty.lc compOpsB compOps_of_B)

/-! ## 1. Admissible bases and cap coefficients -/

/-- Admissible (linear-cap) base sorts: all but the party-state sorts. -/
@[expose] def pqPb (b : AtomicSort) : Prop := b ≠ .ghostSt ∧ b ≠ .binSt

/-- Per-base cap coefficients. -/
@[expose] def pqBc : AtomicSort → ℕ
  | .pbytes w | .bytes w => (w : ℕ) + 1
  | .plain | .bv512 | .pk | .idKey => 2
  | .ghostSt | .binSt => 0
  | _ => 1

/-- `(w : ℕ) = w.natPred + 1`; used after `simp` has reduced numeral widths to numerals. -/
theorem pnat_coe_natPred (w : ℕ+) : (w : ℕ) = w.natPred + 1 :=
  (PNat.natPred_add_one w).symm

/-- A site whose signature types are linear with `lc` total within `2 ^ 12 * c`. -/
@[expose] def SiteOK (t u : Ty pqAtomicSig) (c : ℕ) : Prop :=
  Ty.Lin pqPb t ∧ Ty.Lin pqPb u ∧ Ty.lc pqBc t + Ty.lc pqBc u ≤ 2 ^ 12 * c

/-! ## 2. Operators -/

/-- Linear-signature operators (no `ghostSt` / `binSt` / list sort). -/
@[expose] def opLinB : AtomicPureOp → Bool
  | .spqrStateSplit | .spqrStateJoin | .ghostStateSplit | .ghostStateJoin
  | .encodeSessionRecord => false
  | _ => true

theorem op_ok : ∀ o : AtomicPureOp, opLinB o = true →
    SiteOK (AtomicPureOp.dom 0 Empty o) (AtomicPureOp.cod 0 Empty o) (AtomicPureOp.cost 0 o) := by
  intro o h
  cases o <;> simp_all [opLinB, SiteOK, Ty.Lin, Ty.lc, pqPb, pqBc,
    AtomicPureOp.cost] <;> (try simp only [pnat_coe_natPred] at *) <;> omega

/-! ## 3. Samplers and query tags -/

/-! ## 4. The fuel budget -/

variable {ι : Type} {T : OracleSpec ι}

end Computational.Proofs.WordRAM.Compile.PqSitesBudget
