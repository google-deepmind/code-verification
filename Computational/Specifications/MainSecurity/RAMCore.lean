/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib.Data.Nat.Log

/-!
# Shared word-RAM step budget, advice cap, and word-width side conditions

**Trusted in part.** See `Computational/docs/TRUSTED_BASE.md`. All definitions except
`adviceBudget` (used only by intermediate `HeadlineRAM.lean`) are unfolded by the promoted abstract
word-RAM headlines (`HeadlineAbstract.lean`). It imports only
`Mathlib.Data.Nat.Log` and nothing from `Reductions/ReductionDsl/`. It holds the definitions shared
by the word-RAM ("form 1") vocabulary `RAMNative.lean` and the form-2 vocabulary `RAMWire.lean`,
which previously each carried byte-identical copies in the same namespace (so both could not be
imported together). Each definition below is moved verbatim (same term); only the
`RAMWordWindow` docstring merges the two copies' wording (the window floor was later raised from
`35` to `64`, and `ramWireMax` added, as approved trusted edits).

* `ramTimeK`, `ramTime0`, `ramQueryIOK`, `ramTime c q n = 2 ^ 16 · c + 1024 · (q + 1)(n + 1) +
  1024`: the **linear** word-RAM step budget for a reduction whose abstract per-run cost is `c`,
  handling `q` adversary queries at wire-bit bound `n`.
* `adviceBudget = 2 ^ 64`: the description-size allowance.
* `RAMWordWindow` (`64 ≤ w ≤ 192`), `RAMWidthOK`: side conditions on the word size `w`.
* `ramWireMax = 2 ^ 20`: the wire-bit upper bound `n ≤ ramWireMax` used by Lemma 1, Clause 2 of
  Lemma 3 and the Main CLI theorem (Clause 1 and Lemma 2 carry no `n ≤ ramWireMax` cap), and all
  four intermediate Form-1 `HeadlineRAM.lean` statements.
-/

@[expose] public section

set_option autoImplicit false

namespace MainSecurity.RAMBound

/-! ## Word-RAM step budget, advice cap, and word-width side conditions -/

/-- Trusted RAM step multiplier per abstract cost unit (`2 ^ 16 = 65536`). -/
def ramTimeK : Nat := 2 ^ 16

/-- Trusted additive RAM step constant covering fixed phase prologue/epilogue overhead. -/
def ramTime0 : Nat := 1024

/-- Trusted per-word query and boundary I/O step multiplier (`1024`, decoupled from `ramTimeK`). -/
def ramQueryIOK : Nat := 1024

/-- **Linear word-RAM step budget**:
`ramTimeK * costBudget + ramQueryIOK * ((q + 1) * (n + 1)) + ramTime0`,
scaling `costBudget` by `ramTimeK` (`2 ^ 16`) plus `ramQueryIOK` (`1024`) per wire bit across `q`
adversary queries and boundary input/output at wire bit bound `n`. -/
def ramTime (costBudget q n : Nat) : Nat :=
  ramTimeK * costBudget + ramQueryIOK * ((q + 1) * (n + 1)) + ramTime0

/-- Trusted program-plus-defaults description-bit budget (`2 ^ 64` bits) bounding the non-uniform
advice and compiled code carried by each existential word-RAM reduction. -/
def adviceBudget : Nat := 2 ^ 64

/-- **Permitted word-width window** (`64 ≤ w ≤ 192`) for the abstract word-RAM model parameter `w`:
1. **Wire/counter floor (`64 ≤ w`)**: `2 ^ (w - 2) ≥ 2 ^ 62 > 2 ^ 32`, accommodating all 32-bit
   protocol, setup, and ratchet counters (in form 2, the `.nat` counters under
   `NatsLt (2 ^ (w - 2))` of `RAMWire.lean`), and every `Fin` index of a setup within
   `2 ^ 32` (form 1) fits one word.
2. **Transdichotomous time/addressability floor (`RAMWidthOK w (16 * …) nIO`)**: per-statement
   addressability under the current unsplit quadratic `pqxdhAddrBudget` / `cliAddrBudget` enforces
   `w ≥ 178` at `deploymentSetup` with `q_ro = 2 ^ 64` (`178–180` across L1/CLI; hitting the
   `w ≤ 192` ceiling around `q_ro ≥ 2 ^ 71`–`2 ^ 72`), while `w ≥ 130` suffices at `q_total = 2 ^ 40`
   (L1 `deploymentSetup` and Main CLI deploy at `q_ro = 2 ^ 40`).
3. **Compiler/description-size cap (`w ≤ 192`)**: bounds bit-trie and constant materialization so
   compiled programs stay below `adviceBudget` (form 2:
   `2 · ramDescH ≈ 2 ^ 63.88 < 2 ^ 64 = adviceBudget`).
4. **Model parameter vs. device word size**: `w` parameterizes the abstract word-RAM cost model
   (not the physical target device's 64-bit word width), and a wider-word RAM simulates a
   narrower-word RAM cleanly. -/
def RAMWordWindow (w : Nat) : Prop :=
  64 ≤ w ∧ w ≤ 192

/-- **Wire-bit upper bound `n`** (`2 ^ 20` bits = 128 KiB): imposed on Lemma 1
(`PqxdhKeyIndAbstractδAt`, `PqxdhAuth1KeyAbstractδAt`) and on **Clause 2 only** of Lemma 3
(`ModelSecureAbstractAt`) and the Main CLI theorem (`CliAbstractConclusion`), as well as all four
intermediate Form-1 `HeadlineRAM.lean` statements (alongside each statement's lower bound, e.g.
`ramWireMin = 2 ^ 16`). Promoted Lemma 2 (`SessionSecureAbstractAt`) and Clause 1 of Lemma 3 and
the Main CLI theorem carry **no** `n ≤ ramWireMax` cap. The bound keeps `n` far below every word
width in the window (`n < 2 ^ 64 ≤ 2 ^ w`) and covers every honest PQXDH handshake wire value. -/
def ramWireMax : Nat := 2 ^ 20

/-- **Transdichotomous addressability side condition**: word width `w` addresses every memory cell
reachable within step budget `T` at wire bit bound `n`. -/
def RAMWidthOK (w T n : Nat) : Prop :=
  Nat.log 2 ((T + n + 1) * (w + 1)) + 1 ≤ w

end MainSecurity.RAMBound

namespace MainSecurity
export RAMBound (ramTimeK ramTime0 ramQueryIOK ramTime adviceBudget RAMWordWindow RAMWidthOK
  ramWireMax)
end MainSecurity
