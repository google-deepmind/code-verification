/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.HeadlineClean

/-!
# AArch64 ELF Execution Model & `DEV-CLI22` `SampleNTT` Excuse (`BinaryModel`)

**Checked by Lean.** Layer 2 modular specification module (`Computational/Specifications/LibsignalCli/`),
strictly additive and outside `Computational/Theorems/` closure. Its import closure contains only
`LibsignalCli/HeadlineClean`, `Composition/HeadlineClean`, `Complexity/*`, `MainSecurity/*`,
`LibsignalBinary.Specifications.*` (excluding `CliElf`), and Mathlib/VCVio — nothing from
`Reductions/ReductionDsl/` or `Proofs/`.

## Whole-Process ARM64 Machine Model

Isolates the two binary-execution ingredients of `CliBinaryCorrectAndSecure` and
`CliBinaryCorrectAndSecureAnyKem` (`LibsignalCli/HeadlineClean.lean`) in self-documenting records:

1. **`ElfExecutionModel bytes`:**
   * **ELF parsing:** `ElfImage.parse bytes = .ok elf`.
   * **Unpatched `Program.pureMem` execution (`cliRun elf`):** every `init` / `send` / `recv` call
     starts directly from plain `elf.loadState (cliProcessInputs i)` with zero instruction
     overrides, zero external hooks, and zero initial `.data` patches, under a fixed 1 GiB
     physical-memory budget (`2 ^ 30` bytes, **zero `.OutOfMemory` excuse**) and pinned Armv8.2-A
     crypto auxiliary vector (`AT_HWCAP = 0x2319fb`, `AT_HWCAP2 = 0`, `AT_RANDOM = 0^16`;
     `DEV-M6`, `DEV-CLI10`).
   * **Whole-process functional correctness (`CliPqxdhElfCorrect elf`):** every call in
     `CliPqxdhInputs realPEParams` terminates without `.OutOfMemory` and matches `CliSpecPqxdh` /
     `CliSpecPqxdhNoMatch`, except on non-terminating `SampleNTT` rejection-sampling seeds.
2. **`SampleNttExcuse` (`DEV-CLI22`):**
   * Under hook-free `Program.pureMem`, the 5 `libcrux_ml_kem` matrix-sampling entry points
     (resolved uniquely via `Obj.lookupUnique` in `elf.symbols`: Kyber-1024 `encapsulate` /
     `decapsulate` and incremental ML-KEM-768 `from_seed` / `encapsulate1` /
     `decapsulate_compressed_key`) execute an unbounded `while !done` rejection loop over
     SHAKE-128 12-bit candidates `< 3329`.
   * Inputs whose trajectory reaches one of these 5 entry points with a non-terminating seed
     (`CliReachesSampleNttStuck elf`) are excused from termination and accounted explicitly via
     `2 * CliPqxdhFlagProb` (`excusedAbortTerm`) in the security bound.
-/

@[expose] public section

set_option autoImplicit false

namespace CryptoVerification.LibsignalCli.Abstract

open scoped ENNReal
open Arm64.Process
open MainSecurity.Complexity
open SignalPqxdh
open CryptoVerification.E2E CryptoVerification.E2E.Abstract CryptoVerification.SignalSession

/-! ## 1. `DEV-CLI22` Optional `SampleNTT` Divergence Excuse -/

/-- Optional `DEV-CLI22` divergence excuse attached to a CLI runner:
* `SampleNttExcuse.none`: no divergence excuse (`abortTerm = 0`).
* `SampleNttExcuse.forElf elf`: excuses only inputs reaching one of the 5 uniquely resolved
  `libcrux_ml_kem` `SampleNTT` entry points with a non-terminating SHAKE-128 matrix seed
  (`CliReachesSampleNttStuck elf`), contributing an explicit `2 * CliPqxdhFlagProb` term
  (`excusedAbortTerm`) to the security bound. -/
structure SampleNttExcuse where
  /-- Optional input predicate selecting `DEV-CLI22` excused non-terminating `SampleNTT` runs. -/
  exc? : Option (Inputs → Prop)

namespace SampleNttExcuse

/-- Zero-excuse configuration (`exc? = none`, contributing `0` to the security bound). -/
def none : SampleNttExcuse :=
  ⟨Option.none⟩

/-- Canonical `DEV-CLI22` `SampleNTT` divergence excuse for a parsed AArch64 `ElfImage`. -/
def forElf (elf : ElfImage) : SampleNttExcuse :=
  ⟨some (CliReachesSampleNttStuck elf)⟩

/-- Security-bound contribution of excuse `e` on CLI runner `run` against adversary `A`. -/
noncomputable def abortTerm {kem : KemChoice} {S : Setup} {ℓ : ℕ}
    (e : SampleNttExcuse) (sc : CliScenario kem S ℓ) (run : CliRun)
    (A : CliGameAdversary S ℓ (BitVec 512)) : ℝ≥0∞ :=
  sc.excusedAbortTerm run e.exc? A

/-- Under `SampleNttExcuse.none`, the excused-abort term is identically `0`. -/
@[simp] theorem abortTerm_none {kem : KemChoice} {S : Setup} {ℓ : ℕ}
    (sc : CliScenario kem S ℓ) (run : CliRun) (A : CliGameAdversary S ℓ (BitVec 512)) :
    SampleNttExcuse.none.abortTerm sc run A = 0 :=
  rfl

/-- Under `SampleNttExcuse.forElf elf`, `abortTerm` equals `2 * CliPqxdhFlagProb` on
`CliPqxdhExcusedAbort (CliReachesSampleNttStuck elf) run realPEParams`. -/
theorem abortTerm_forElf {kem : KemChoice} {S : Setup} {ℓ : ℕ}
    (elf : ElfImage) (sc : CliScenario kem S ℓ) (run : CliRun)
    (A : CliGameAdversary S ℓ (BitVec 512)) :
    (SampleNttExcuse.forElf elf).abortTerm sc run A =
      2 * CliPqxdhFlagProb S run kem.unreachedPrims realPEParams ℓ sc.qep
        CryptoGames.RFC7748.x25519DecT CryptoGames.RFC7748.x25519EncT A
        (CliPqxdhExcusedAbort (CliReachesSampleNttStuck elf) run realPEParams) :=
  rfl

end SampleNttExcuse

/-! ## 2. Self-Contained AArch64 `ElfExecutionModel` -/

/-- Self-contained whole-process AArch64 ELF execution model for raw binary bytes `bytes`:
bundles ELF parsing (`ElfImage.parse bytes = .ok elf`) and whole-process unpatched
`Program.pureMem` functional correctness (`CliPqxdhElfCorrect elf`, 1 GiB physical memory, zero
OOM excuse, sole `DEV-CLI22` `SampleNTT` divergence excuse). -/
structure ElfExecutionModel (bytes : List (BitVec 8)) where
  /-- Parsed AArch64 ELF image. -/
  elf : ElfImage
  /-- Raw bytes parse cleanly as `elf`. -/
  hParse : ElfImage.parse bytes = .ok elf
  /-- Hook-free `Program.pureMem` correctness at `realPEParams` up to `CliReachesSampleNttStuck`. -/
  hCorrect : CliPqxdhElfCorrect elf

namespace ElfExecutionModel

/-- Physical-memory budget (`2 ^ 30` bytes = `1 GiB`) enforced with zero `.OutOfMemory` excuse
by `elf.loadState` (`DEV-M6`, `CliBinaryPq.lean`). -/
def physMemBytes : ℕ := 2 ^ 30

/-- `physMemBytes = 1,073,741,824` bytes (`1 GiB`). -/
theorem physMemBytes_eq : physMemBytes = 1073741824 := rfl

/-- Unpatched `Program.pureMem` whole-process CLI runner (`cliRun m.elf`). -/
noncomputable def runner {bytes : List (BitVec 8)} (m : ElfExecutionModel bytes) : CliRun :=
  cliRun m.elf

/-- Sole `DEV-CLI22` `SampleNTT` divergence excuse attached to `m.elf`. -/
def excuse {bytes : List (BitVec 8)} (m : ElfExecutionModel bytes) : SampleNttExcuse :=
  SampleNttExcuse.forElf m.elf

/-- Computational security of `m`'s unpatched `Program.pureMem` runner at `(advice, kem)` for all
setups `S` and plaintext lengths `ℓ`. -/
def SecureAt {bytes : List (BitVec 8)} (m : ElfExecutionModel bytes)
    (advice : CliAdvice) (kem : KemChoice) : Prop :=
  ∀ (S : Setup) (ℓ : ℕ), CliRunnerSecure advice kem m.runner m.excuse.exc? S ℓ

/-- KEM-generic computational security of `m`'s unpatched `Program.pureMem` runner at `advice` for
all valid-length KEM key generators, setups `S`, and plaintext lengths `ℓ`. -/
def SecureAnyKemAt {bytes : List (BitVec 8)} (m : ElfExecutionModel bytes)
    (advice : CliAdvice) : Prop :=
  ∀ (S : Setup) (ℓ : ℕ) (kemKeyGen : List UInt8 → List UInt8 × List UInt8),
    CliRunnerSecure advice (.anyValid kemKeyGen) m.runner m.excuse.exc? S ℓ

end ElfExecutionModel

/-! ## 3. Exact Bridge Equivalences to `LibsignalCli/HeadlineClean.lean` -/

/-- Exact equivalence between inhabiting `ElfExecutionModel bytes` and Lemma 4
(`CliPqxdhBinaryCorrect bytes`). -/
theorem nonempty_elfExecutionModel_iff (bytes : List (BitVec 8)) :
    Nonempty (ElfExecutionModel bytes) ↔ CliPqxdhBinaryCorrect bytes :=
  ⟨fun ⟨m⟩ => ⟨m.elf, m.hParse, m.hCorrect⟩,
   fun ⟨elf, hParse, hCorr⟩ => ⟨⟨elf, hParse, hCorr⟩⟩⟩

/-- Exact equivalence between clean `CliBinaryCorrectAndSecureAt` (`LibsignalCli/HeadlineClean.lean`)
and existence of a concrete Kyber-1024-secure `ElfExecutionModel bytes`. -/
theorem cliBinaryCorrectAndSecureAt_iff_model (advice : CliAdvice) (bytes : List (BitVec 8)) :
    CliBinaryCorrectAndSecureAt advice bytes ↔
      ∃ m : ElfExecutionModel bytes, m.SecureAt advice .kyber1024 :=
  ⟨fun ⟨elf, hParse, hCorr, hSec⟩ => ⟨⟨elf, hParse, hCorr⟩, hSec⟩,
   fun ⟨m, hSec⟩ => ⟨m.elf, m.hParse, m.hCorrect, hSec⟩⟩

/-- Exact equivalence at `CliAdvice.default = (2 ^ 29, 2 ^ 31, 2 ^ 33)`. -/
theorem cliBinaryCorrectAndSecure_iff_model (bytes : List (BitVec 8)) :
    CliBinaryCorrectAndSecure bytes ↔
      ∃ m : ElfExecutionModel bytes, m.SecureAt CliAdvice.default .kyber1024 :=
  cliBinaryCorrectAndSecureAt_iff_model CliAdvice.default bytes

/-- Exact equivalence between clean `CliBinaryCorrectAndSecureAnyKemAt`
(`LibsignalCli/HeadlineClean.lean`) and existence of a KEM-generic-secure
`ElfExecutionModel bytes`. -/
theorem cliBinaryCorrectAndSecureAnyKemAt_iff_model (advice : CliAdvice) (bytes : List (BitVec 8)) :
    CliBinaryCorrectAndSecureAnyKemAt advice bytes ↔
      ∃ m : ElfExecutionModel bytes, m.SecureAnyKemAt advice :=
  ⟨fun ⟨elf, hParse, hCorr, hSec⟩ => ⟨⟨elf, hParse, hCorr⟩, hSec⟩,
   fun ⟨m, hSec⟩ => ⟨m.elf, m.hParse, m.hCorrect, hSec⟩⟩

/-- Exact KEM-generic equivalence at `CliAdvice.default = (2 ^ 29, 2 ^ 31, 2 ^ 33)`. -/
theorem cliBinaryCorrectAndSecureAnyKem_iff_model (bytes : List (BitVec 8)) :
    CliBinaryCorrectAndSecureAnyKem bytes ↔
      ∃ m : ElfExecutionModel bytes, m.SecureAnyKemAt CliAdvice.default :=
  cliBinaryCorrectAndSecureAnyKemAt_iff_model CliAdvice.default bytes

end CryptoVerification.LibsignalCli.Abstract
