/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Complexity.Machine
public import Computational.Specifications.Composition.AbstractInSec
public import Computational.Specifications.LibsignalCli.CliBudgets
public import Computational.Specifications.Pqxdh.Security.AbstractInSec
public import Computational.Specifications.Pqxdh.Security.HndlInSec
public import Computational.Specifications.Session.AbstractInSec

/-!
# Named Oracle Answer-Bit & Boundary I/O Budgets (`AnswerBudgets`)

**Checked by Lean.** Layer 1 complexity-model module (`Computational/Specifications/Complexity/`),
strictly additive and outside `Computational/Theorems/` closure. Its import closure contains only
`Complexity/Machine`, the DSL-free `*AbstractInSec` / `HndlInSec` / `CliBudgets` specifications,
`MainSecurity/*`, and Mathlib/VCVio — nothing from `ReductionDsl/` or `Proofs/`.

Collects and documents every oracle answer-bit allowance (`ShortAnsAt` / `nAns`) and boundary I/O
bit ceiling (`nIO`) across all five headline families in one auditable place:

1. **`PqxdhAnswerBudgets`** (Lemma 1a `KeyInd` and Lemma 1b `Auth1Key`): wire floors `2 ^ 16` /
   `2 ^ 19`, wire ceiling `2 ^ 20`, I/O bounds `n + 2 ^ 18` and `max (n + 2 ^ 18) (2 ^ 20)`,
   stage-2 AEAD input bound `n + 2 ^ 16`, and per-query target budgets (`primAnsBudget`,
   `sigAndDdhAnsBudget`, `prfMsgKeysAnsBudget`, `prfHmacAnsBudget`, `keyIndAnsBudget`).
2. **`SessionAnswerBudgets`** (Lemma 2 `SessionSecure`): wire floor `2 ^ 16` (no `ramWireMax`
   cap), honest `.corr` state slack `sessionAnsSlack ℓ qep` (`18 * ℓ + 2 ^ 28 + 64 * (log₂(qep + 1) + 1)`),
   SPQR chain I/O slack `2 ^ 23`, and per-query target budgets (`sessPrimAnsBudget`, `wireAnsBudget`,
   `ckaAnsBudget`, `prngAnsBudget`, `saltPrfAnsBudget`, `ptPrfAnsBudget`).
3. **`ModelAnswerBudgets`** (Lemma 3 `ModelSecure`): wire floor `2 ^ 16` (Clause 2 adds
   `n ≤ ramWireMax = 2 ^ 20`), game answer & I/O allowances shared with Lemma 2, and combined
   `MPrimGA` budgets (`mprimAnsBudget`, `ansBudgetSum (mprimAnsBudget ℓ) (keyIndAnsBudget S)`).
4. **`CliAnswerBudgets`** (Main Theorem `CliBinaryCorrectAndSecure`): wire floor `2 ^ 16`
   (Clause 2 adds `n ≤ ramWireMax = 2 ^ 20`), `X25519Pt`-specialized `MPrimGA` budgets, and
   honest wire-game answer & I/O bounds.
5. **`HndlAnswerBudgets`** (Lemma 1 HNDL & Hybrid companion): `.revealDhSecrets` answer allowance
   `hndlKeyIndAnsBound` (`n + 290 * min (min q_on q_total) N_dh + 2 ^ 16`), I/O bound
   `hndlKeyIndIOBound`, and per-query `2 ^ 17` budgets on `kemCcaSpec`, `hkdfPrfSpec`, and
   `rootKdfPrfSpec`.

**Per-Query Game Answer Budgets (Audit M4):** `GameAdvRAMWithinAt`
(`MainSecurity/RAMAdversaryNative.lean`) accepts a per-query `ansBudget : G.Domain → ℕ` (mirroring
`TargetRAMWithin`), instantiated with `sessGameAnsBudget`, `modelGameAnsBudget`, and
`cliGameAnsBudget` so lightweight queries (`deliver`, `inject`, `initPrin`, `startDR`, `transmit`,
`chall`, `roQuery`) are charged only their actual answer-bit allowance rather than the uniform
`sessionGameAnsBound` `.corr` workspace envelope. The named records below track both the
boundary I/O envelope (`sessionGameAnsBound` / `sessionIOBound`) and the per-query target budgets
verbatim via `rfl` bridge lemmas.
-/

@[expose] public section

set_option autoImplicit false

namespace MainSecurity.Complexity

open MainSecurity
open SignalPqxdh SignalPqxdh.Security.Abstract SignalPqxdh.Hndl
open CryptoGames.RFC7748
open CryptoVerification.E2E.Abstract

/-! ## 1. Named Scalar Answer-Bit & Wire Constants and Exact `wordsFor 64` Counts -/

/-- Fixed-size target oracle answer-bit cap (`2 ^ 17 = 131,072` bits = `16 KiB`), covering all
15 fixed-size `PrimQuery` tags, `sigAndDdhSpec`, `prfMsgKeysSpec`, `prfHmacSpec`, `keyIndSpec`,
`CkaGA`, `PrngGA`, `SaltPrfGA`, `PtPrfGA`, `kemCcaSpec`, `hkdfPrfSpec`, and `rootKdfPrfSpec`. -/
def fixedTargetAnsCap : ℕ := 2 ^ 17

/-- Variable-length oracle answer-bit slack (`2 ^ 18 = 262,144` bits = `32 KiB`), added above input
length on `spqrInitSend`/`spqrInitRecv`/`aeadEnc`/`aeadDec`, `aes256CbcEnc`/`Dec`,
`signalMsgEncode`, `WireGA`, and PQXDH/HNDL boundary I/O. -/
def varLenAnsSlack : ℕ := 2 ^ 18

/-- Per-query answer-bit cap (`2 ^ 20 = 1,048,576` bits = `128 KiB`) for SPQR V1 braid operations
(`spqrNegotiateInit`, `spqrBraidSend`, `spqrBraidRecv`). -/
def spqrBraidAnsCap : ℕ := 2 ^ 20

/-- Per-query answer-bit cap (`2 ^ 23 = 8,388,608` bits = `1 MiB`) for SPQR V1 chain operations
(`spqrChainFromVn`, `spqrChainAddEpoch`) and the matching boundary I/O slack in `sessionIOBound`. -/
def spqrChainAnsCap : ℕ := 2 ^ 23

/-- Worst-case honest `.corr` state dump slack (`2 ^ 28 = 268,435,456` bits = `32 MiB`) in
`sessionAnsSlack`, covering up to 5 receiver chains × 25,000 skipped message keys plus SPQR V1
state. -/
def sessionCorrStateSlack : ℕ := 2 ^ 28

/-- General `w = 64` word-count identity for any power of two `2 ^ k` with `6 ≤ k`:
`wordsFor 64 (2 ^ k) = 2 ^ (k - 6)`. -/
theorem wordsFor64_two_pow {k : ℕ} (hk : 6 ≤ k) :
    wordsFor 64 (2 ^ k) = 2 ^ (k - 6) := by
  unfold wordsFor
  have hsplit : 2 ^ k = 64 * 2 ^ (k - 6) := by
    have h : k = (k - 6) + 6 := by omega
    conv_lhs => rw [h, Nat.pow_add, Nat.mul_comm]
  simp only [show (64 : ℕ) ≠ 0 by omega, ↓reduceIte, hsplit]
  omega

/-- `ramWireMin = 2 ^ 16` bits (`8 KiB`) occupies exactly `1,024` 64-bit words. -/
theorem wordsFor64_ramWireMin : wordsFor 64 ramWireMin = 1024 :=
  wordsFor64_two_pow (k := 16) (by omega)

/-- `fixedTargetAnsCap = 2 ^ 17` bits (`16 KiB`) occupies exactly `2,048` 64-bit words. -/
theorem wordsFor64_fixedTargetAnsCap : wordsFor 64 fixedTargetAnsCap = 2048 :=
  wordsFor64_two_pow (k := 17) (by omega)

/-- `varLenAnsSlack = 2 ^ 18` bits (`32 KiB`) occupies exactly `4,096` 64-bit words. -/
theorem wordsFor64_varLenAnsSlack : wordsFor 64 varLenAnsSlack = 4096 :=
  wordsFor64_two_pow (k := 18) (by omega)

/-- `authWireMin = 2 ^ 19` bits (`64 KiB`, covering `8,192`-byte `PreKeyMsg` blobs) occupies
exactly `8,192` 64-bit words. -/
theorem wordsFor64_authWireMin : wordsFor 64 authWireMin = 8192 :=
  wordsFor64_two_pow (k := 19) (by omega)

/-- `ramWireMax = spqrBraidAnsCap = 2 ^ 20` bits (`128 KiB`) occupies exactly `16,384` 64-bit
words. -/
theorem wordsFor64_ramWireMax : wordsFor 64 ramWireMax = 16384 :=
  wordsFor64_two_pow (k := 20) (by omega)

/-- `spqrChainAnsCap = 2 ^ 23` bits (`1 MiB`) occupies exactly `131,072` 64-bit words. -/
theorem wordsFor64_spqrChainAnsCap : wordsFor 64 spqrChainAnsCap = 131072 :=
  wordsFor64_two_pow (k := 23) (by omega)

/-- `sessionCorrStateSlack = 2 ^ 28` bits (`32 MiB`) occupies exactly `4,194,304` 64-bit words. -/
theorem wordsFor64_sessionCorrStateSlack : wordsFor 64 sessionCorrStateSlack = 4194304 :=
  wordsFor64_two_pow (k := 28) (by omega)

/-- Concrete `w = 64` word count for `sessionGameAnsBound 64 1 (2 ^ 16)`:
`65,536 + 1,152 + 268,435,456 + 128 = 268,502,272` bits = `4,195,348` 64-bit words. -/
theorem wordsFor64_sessionGameAnsBound_small :
    wordsFor 64 (sessionGameAnsBound 64 1 (2 ^ 16)) = 4195348 := by
  have hLog2 : Nat.log 2 2 = 1 := by decide
  simp only [wordsFor, sessionGameAnsBound, sessionAnsSlack, hLog2,
    show (64 : ℕ) ≠ 0 by omega, ↓reduceIte]
  omega

/-- Concrete `w = 64` word count for `sessionIOBound 64 1 (2 ^ 16)`:
`4,195,348 + 131,072 = 4,326,420` 64-bit words. -/
theorem wordsFor64_sessionIOBound_small :
    wordsFor 64 (sessionIOBound 64 1 (2 ^ 16)) = 4326420 := by
  have hLog2 : Nat.log 2 2 = 1 := by decide
  simp only [wordsFor, sessionIOBound, sessionGameAnsBound, sessionAnsSlack, hLog2,
    show (64 : ℕ) ≠ 0 by omega, ↓reduceIte]
  omega

/-- Concrete `w = 64` word count for `hndlKeyIndAnsBound ⟨2,2,2,2,2,2⟩ ⟨1,0,2,1⟩ (2 ^ 16)`:
`65,536 + 290 + 65,536 = 131,362` bits = `2,053` 64-bit words (ceiling division). -/
theorem wordsFor64_hndlKeyIndAnsBound_small :
    wordsFor 64 (hndlKeyIndAnsBound ⟨2, 2, 2, 2, 2, 2⟩ ⟨1, 0, 2, 1⟩ (2 ^ 16)) = 2053 := by
  simp only [wordsFor, hndlKeyIndAnsBound, Setup.N_dh, Setup.N_spk_tot, Setup.N_opk_tot,
    Setup.N_send_tot, Setup.N_send_opk_tot, Setup.N_send_no_opk_tot,
    show (64 : ℕ) ≠ 0 by omega, ↓reduceIte]
  omega

/-! ## 2. Headline Family 1 — Lemma 1 Classical PQXDH (`PqxdhAnswerBudgets`) -/

/-- All wire, I/O, and per-query target answer-bit bounds for Lemma 1a (`KeyInd`) and Lemma 1b
(`Auth1Key`) in `Pqxdh/Security/HeadlineAbstract.lean`. -/
structure PqxdhAnswerBudgets where
  /-- Wire-bit floor for Lemma 1a `KeyInd` and fixed-size primitive challenges (`2 ^ 16`). -/
  keyIndWireMin : ℕ
  /-- Wire-bit floor for Lemma 1b `Auth1Key` (`2 ^ 19`, covering `8,192`-byte `PreKeyMsg`). -/
  authWireMin : ℕ
  /-- Wire-bit ceiling `ramWireMax` (`2 ^ 20`) enforced by Lemma 1. -/
  wireMax : ℕ
  /-- Uniform game-side answer allowance for Lemma 1a & 1b (`nAns = n`). -/
  gameAns : ℕ → ℕ
  /-- Boundary I/O bit allowance for Lemma 1a `KeyInd` (`n + 2 ^ 18`). -/
  keyIndIO : ℕ → ℕ
  /-- Boundary I/O bit allowance for Lemma 1b `Auth1Key` (`max (n + 2 ^ 18) (2 ^ 20)`). -/
  authIO : ℕ → ℕ
  /-- Stage-2 challenge ciphertext input bound for `AeadCpaNativeRAMWithin` (`n + 2 ^ 16`). -/
  aeadStage2In : ℕ → ℕ
  /-- Per-query answer-bit budget on `primSpec` (`2 * |encode q| + 2 ^ 18` or `2 ^ 17`). -/
  primAns : PrimQuery → ℕ
  /-- Per-query answer-bit budget on `sigAndDdhSpec` (`2 ^ 17`). -/
  sigAndDdhAns : (SigQuery ⊕ DdhQuery) → ℕ
  /-- Per-query answer-bit budget on `prfMsgKeysSpec` (`2 ^ 17`). -/
  prfMsgKeysAns : PrfMsgKeysQuery → ℕ
  /-- Per-query answer-bit budget on `prfHmacSpec` (`2 ^ 17`). -/
  prfHmacAns : PrfHmacQuery → ℕ
  /-- Per-query answer-bit budget on `keyIndSpec S` (`2 ^ 17`). -/
  keyIndTargetAns : (S : Setup) → KeyIndQuery S → ℕ

/-- Live Lemma 1 answer-bit and I/O budget profile matching `Pqxdh/Security/HeadlineAbstract.lean`. -/
def PqxdhAnswerBudgets.default : PqxdhAnswerBudgets where
  keyIndWireMin := ramWireMin
  authWireMin := SignalPqxdh.Security.Abstract.authWireMin
  wireMax := ramWireMax
  gameAns := fun n => n
  keyIndIO := fun n => n + varLenAnsSlack
  authIO := fun n => max (n + varLenAnsSlack) (2 ^ 20)
  aeadStage2In := fun n => n + ramWireMin
  primAns := primAnsBudget
  sigAndDdhAns := sigAndDdhAnsBudget
  prfMsgKeysAns := prfMsgKeysAnsBudget
  prfHmacAns := prfHmacAnsBudget
  keyIndTargetAns := keyIndAnsBudget

theorem pqxdhAnswerBudgets_bridges (S : Setup) (n : ℕ) :
    PqxdhAnswerBudgets.default.keyIndWireMin = ramWireMin ∧
    PqxdhAnswerBudgets.default.authWireMin = authWireMin ∧
    PqxdhAnswerBudgets.default.wireMax = ramWireMax ∧
    PqxdhAnswerBudgets.default.keyIndIO n = n + 2 ^ 18 ∧
    PqxdhAnswerBudgets.default.authIO n = max (n + 2 ^ 18) (2 ^ 20) ∧
    PqxdhAnswerBudgets.default.aeadStage2In n = n + 2 ^ 16 ∧
    PqxdhAnswerBudgets.default.primAns = primAnsBudget ∧
    PqxdhAnswerBudgets.default.sigAndDdhAns = sigAndDdhAnsBudget ∧
    PqxdhAnswerBudgets.default.prfMsgKeysAns = prfMsgKeysAnsBudget ∧
    PqxdhAnswerBudgets.default.prfHmacAns = prfHmacAnsBudget ∧
    PqxdhAnswerBudgets.default.keyIndTargetAns S = keyIndAnsBudget S :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 3. Headline Family 2 — Lemma 2 Single-Session (`SessionAnswerBudgets`) -/

/-- All wire, I/O, and per-query target answer-bit bounds for Lemma 2 (`SessionSecure`) in
`Session/HeadlineAbstract.lean` (no `ramWireMax` ceiling). -/
structure SessionAnswerBudgets (ℓ : ℕ) (Pt : Type) [BitCodec Pt] where
  /-- Wire-bit floor `sessionWireMin` (`2 ^ 16`; no upper wire cap). -/
  wireMin : ℕ
  /-- Honest game-side slack above `n` as a function of epoch depth `qep`. -/
  ansSlack : ℕ → ℕ
  /-- Uniform game-side answer allowance `sessionGameAnsBound ℓ qep n`. -/
  gameAns : ℕ → ℕ → ℕ
  /-- Combined game + SPQR chain boundary I/O allowance `sessionIOBound ℓ qep n`. -/
  ioBound : ℕ → ℕ → ℕ
  /-- Per-query answer-bit budget on `sessPrimSpec ℓ Pt`. -/
  sessPrimAns : SessionPrim.SessPrimQuery ℓ Pt → ℕ
  /-- Per-query answer-bit budget on `WireGA ℓ` (`|encode q| + 9 * ℓ + 2 ^ 18`). -/
  wireAns : (WireGA ℓ).Domain → ℕ
  /-- Per-query answer-bit budget on `CkaGA Pt` (`2 ^ 17`). -/
  ckaAns : (CkaGA Pt).Domain → ℕ
  /-- Per-query answer-bit budget on `PrngGA Pt` (`2 ^ 17`). -/
  prngAns : (PrngGA Pt).Domain → ℕ
  /-- Per-query answer-bit budget on `SaltPrfGA` (`2 ^ 17`). -/
  saltPrfAns : SaltPrfGA.Domain → ℕ
  /-- Per-query answer-bit budget on `PtPrfGA Pt` (`2 ^ 17`). -/
  ptPrfAns : (PtPrfGA Pt).Domain → ℕ

/-- Live Lemma 2 answer-bit and I/O budget profile matching `Session/HeadlineAbstract.lean`. -/
def SessionAnswerBudgets.default (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    SessionAnswerBudgets ℓ Pt where
  wireMin := sessionWireMin
  ansSlack := fun qep => sessionAnsSlack ℓ qep
  gameAns := fun qep n => sessionGameAnsBound ℓ qep n
  ioBound := fun qep n => sessionIOBound ℓ qep n
  sessPrimAns := sessPrimAnsBudget ℓ
  wireAns := wireAnsBudget ℓ
  ckaAns := ckaAnsBudget
  prngAns := prngAnsBudget
  saltPrfAns := saltPrfAnsBudget
  ptPrfAns := ptPrfAnsBudget

theorem sessionAnswerBudgets_bridges (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (qep n : ℕ) :
    (SessionAnswerBudgets.default ℓ Pt).wireMin = sessionWireMin ∧
    (SessionAnswerBudgets.default ℓ Pt).ansSlack qep = sessionAnsSlack ℓ qep ∧
    (SessionAnswerBudgets.default ℓ Pt).gameAns qep n = sessionGameAnsBound ℓ qep n ∧
    (SessionAnswerBudgets.default ℓ Pt).ioBound qep n = sessionIOBound ℓ qep n ∧
    (SessionAnswerBudgets.default ℓ Pt).sessPrimAns = sessPrimAnsBudget ℓ ∧
    (SessionAnswerBudgets.default ℓ Pt).wireAns = wireAnsBudget ℓ ∧
    (SessionAnswerBudgets.default ℓ Pt).ckaAns = ckaAnsBudget ∧
    (SessionAnswerBudgets.default ℓ Pt).prngAns = prngAnsBudget ∧
    (SessionAnswerBudgets.default ℓ Pt).saltPrfAns = saltPrfAnsBudget ∧
    (SessionAnswerBudgets.default ℓ Pt).ptPrfAns = ptPrfAnsBudget :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 4. Headline Family 3 — Lemma 3 Composed Model (`ModelAnswerBudgets`) -/

/-- All wire, I/O, and `MPrimGA` answer-bit bounds for Lemma 3 (`ModelSecure`) in
`Composition/HeadlineAbstract.lean`. -/
structure ModelAnswerBudgets (ℓ : ℕ) (Pt : Type) [BitCodec Pt] where
  /-- Wire-bit floor `modelWireMin` (`2 ^ 16`; Clause 1 carries no upper wire cap). -/
  wireMin : ℕ
  /-- Clause-2-only wire-bit ceiling `ramWireMax` (`2 ^ 20`). -/
  clause2WireMax : ℕ
  /-- Uniform game-side answer allowance `sessionGameAnsBound ℓ qep n`. -/
  gameAns : ℕ → ℕ → ℕ
  /-- Boundary I/O allowance `sessionIOBound ℓ qep n`. -/
  ioBound : ℕ → ℕ → ℕ
  /-- Clause-2 inner PQXDH reduction I/O allowance (`n + 2 ^ 18`). -/
  clause2KeyIndIO : ℕ → ℕ
  /-- Combined per-query answer-bit budget on `MPrimGA ℓ Pt = primSpec + sessPrimSpec ℓ Pt`. -/
  mprimAns : (MPrimGA ℓ Pt).Domain → ℕ
  /-- Combined per-query answer-bit budget on `MPrimGA ℓ Pt + keyIndSpec S`. -/
  keyIndMPrimAns : (S : Setup) → (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ

/-- Live Lemma 3 answer-bit and I/O budget profile matching `Composition/HeadlineAbstract.lean`. -/
def ModelAnswerBudgets.default (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    ModelAnswerBudgets ℓ Pt where
  wireMin := modelWireMin
  clause2WireMax := ramWireMax
  gameAns := fun qep n => sessionGameAnsBound ℓ qep n
  ioBound := fun qep n => sessionIOBound ℓ qep n
  clause2KeyIndIO := fun n => n + varLenAnsSlack
  mprimAns := mprimAnsBudget ℓ
  keyIndMPrimAns := fun S => ansBudgetSum (mprimAnsBudget ℓ) (keyIndAnsBudget S)

theorem modelAnswerBudgets_bridges (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (S : Setup) (qep n : ℕ) :
    (ModelAnswerBudgets.default ℓ Pt).wireMin = modelWireMin ∧
    (ModelAnswerBudgets.default ℓ Pt).clause2WireMax = ramWireMax ∧
    (ModelAnswerBudgets.default ℓ Pt).gameAns qep n = sessionGameAnsBound ℓ qep n ∧
    (ModelAnswerBudgets.default ℓ Pt).ioBound qep n = sessionIOBound ℓ qep n ∧
    (ModelAnswerBudgets.default ℓ Pt).clause2KeyIndIO n = n + 2 ^ 18 ∧
    (ModelAnswerBudgets.default ℓ Pt).mprimAns = mprimAnsBudget ℓ ∧
    (ModelAnswerBudgets.default ℓ Pt).keyIndMPrimAns S =
      ansBudgetSum (mprimAnsBudget ℓ) (keyIndAnsBudget S) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 5. Headline Family 4 — Main CLI Binary (`CliAnswerBudgets`) -/

/-- All wire, I/O, and `X25519Pt`-specialized `MPrimGA` answer-bit bounds for the Main CLI
theorem (`CliBinaryCorrectAndSecure`) in `LibsignalCli/HeadlineAbstract.lean`. -/
structure CliAnswerBudgets (ℓ : ℕ) where
  /-- Wire-bit floor `cliWireMin` (`2 ^ 16`; Clause 1 carries no upper wire cap). -/
  wireMin : ℕ
  /-- Clause-2-only wire-bit ceiling `ramWireMax` (`2 ^ 20`). -/
  clause2WireMax : ℕ
  /-- Uniform CLI wire-game answer allowance `sessionGameAnsBound ℓ qep n`. -/
  gameAns : ℕ → ℕ → ℕ
  /-- Boundary I/O allowance `sessionIOBound ℓ qep n`. -/
  ioBound : ℕ → ℕ → ℕ
  /-- Clause-2 inner PQXDH reduction I/O allowance (`n + 2 ^ 18`). -/
  clause2KeyIndIO : ℕ → ℕ
  /-- Combined per-query answer-bit budget on `MPrimGA ℓ X25519Pt`. -/
  mprimAns : (MPrimGA ℓ X25519Pt).Domain → ℕ
  /-- Combined per-query answer-bit budget on `MPrimGA ℓ X25519Pt + keyIndSpec S`. -/
  keyIndMPrimAns : (S : Setup) → (MPrimGA ℓ X25519Pt + keyIndSpec S).Domain → ℕ

/-- Live Main CLI answer-bit and I/O budget profile matching `LibsignalCli/HeadlineAbstract.lean`. -/
def CliAnswerBudgets.default (ℓ : ℕ) : CliAnswerBudgets ℓ where
  wireMin := cliWireMin
  clause2WireMax := ramWireMax
  gameAns := fun qep n => sessionGameAnsBound ℓ qep n
  ioBound := fun qep n => sessionIOBound ℓ qep n
  clause2KeyIndIO := fun n => n + varLenAnsSlack
  mprimAns := mprimAnsBudget ℓ
  keyIndMPrimAns := fun S => ansBudgetSum (mprimAnsBudget ℓ) (keyIndAnsBudget S)

theorem cliAnswerBudgets_bridges (ℓ : ℕ) (S : Setup) (qep n : ℕ) :
    (CliAnswerBudgets.default ℓ).wireMin = cliWireMin ∧
    (CliAnswerBudgets.default ℓ).clause2WireMax = ramWireMax ∧
    (CliAnswerBudgets.default ℓ).gameAns qep n = sessionGameAnsBound ℓ qep n ∧
    (CliAnswerBudgets.default ℓ).ioBound qep n = sessionIOBound ℓ qep n ∧
    (CliAnswerBudgets.default ℓ).clause2KeyIndIO n = n + 2 ^ 18 ∧
    (CliAnswerBudgets.default ℓ).mprimAns = mprimAnsBudget ℓ (Pt := X25519Pt) ∧
    (CliAnswerBudgets.default ℓ).keyIndMPrimAns S =
      ansBudgetSum (mprimAnsBudget ℓ (Pt := X25519Pt)) (keyIndAnsBudget S) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 6. Headline Family 5 — Lemma 1 Post-Quantum HNDL & Hybrid (`HndlAnswerBudgets`) -/

/-- All wire, I/O, and per-query target answer-bit bounds for the post-quantum HNDL and hybrid
companions in `Pqxdh/Security/HeadlineHndlAbstract.lean` and `Assumptions/HndlAssumptions.lean`. -/
structure HndlAnswerBudgets where
  /-- Wire-bit floor `ramWireMin` (`2 ^ 16`). -/
  wireMin : ℕ
  /-- Wire-bit ceiling `ramWireMax` (`2 ^ 20`). -/
  wireMax : ℕ
  /-- Per-scalar bit encoding allowance (`290` bits per 32-byte X25519 secret) for `.revealDhSecrets`. -/
  dhScalarBits : ℕ
  /-- Game-side answer allowance `hndlKeyIndAnsBound S b n` (covering `.revealDhSecrets`). -/
  gameAns : Setup → QueryBudget → ℕ → ℕ
  /-- Boundary I/O allowance `hndlKeyIndIOBound S b n` (`hndlKeyIndAnsBound S b n + 2 ^ 18`). -/
  ioBound : Setup → QueryBudget → ℕ → ℕ
  /-- Per-query answer-bit budget on `kemCcaSpec` (`2 ^ 17`). -/
  kemCcaAns : KemCcaQuery → ℕ
  /-- Per-query answer-bit budget on `hkdfPrfSpec` (`2 ^ 17`). -/
  hkdfPrfAns : HkdfPrfQuery → ℕ
  /-- Per-query answer-bit budget on `rootKdfPrfSpec` (`2 ^ 17`). -/
  rootKdfPrfAns : RootKdfPrfQuery → ℕ
  /-- Per-query answer-bit budget on `primSpec`. -/
  primAns : PrimQuery → ℕ

/-- Live HNDL/Hybrid answer-bit and I/O budget profile matching `HeadlineHndlAbstract.lean`. -/
def HndlAnswerBudgets.default : HndlAnswerBudgets where
  wireMin := ramWireMin
  wireMax := ramWireMax
  dhScalarBits := 290
  gameAns := hndlKeyIndAnsBound
  ioBound := hndlKeyIndIOBound
  kemCcaAns := kemCcaAnsBudget
  hkdfPrfAns := hkdfPrfAnsBudget
  rootKdfPrfAns := rootKdfPrfAnsBudget
  primAns := primAnsBudget

theorem hndlAnswerBudgets_bridges (S : Setup) (b : QueryBudget) (n : ℕ) :
    HndlAnswerBudgets.default.wireMin = ramWireMin ∧
    HndlAnswerBudgets.default.wireMax = ramWireMax ∧
    HndlAnswerBudgets.default.gameAns S b n = hndlKeyIndAnsBound S b n ∧
    HndlAnswerBudgets.default.ioBound S b n = hndlKeyIndIOBound S b n ∧
    HndlAnswerBudgets.default.kemCcaAns = kemCcaAnsBudget ∧
    HndlAnswerBudgets.default.hkdfPrfAns = hkdfPrfAnsBudget ∧
    HndlAnswerBudgets.default.rootKdfPrfAns = rootKdfPrfAnsBudget ∧
    HndlAnswerBudgets.default.primAns = primAnsBudget :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end MainSecurity.Complexity
