/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.ComputationalDisproof
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import BugInjection.Proofs.Computational.SynOpk.RecvRefute

/-!
# Clause-6 Malformed / Untyped Pre-Key Refutation Carrier (`PrekeyReject.RecvRefute`)

Image-free carrier lemma refuting `CliPqxdhElfCorrect` (`BinaryRefinementRefuted`) from a single
Clause-6 `recv` execution on `wirePrekey :: body` satisfying `PksmRejectedAt st body` (PR #1730)
with zero `SampleNTT` hypotheses.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.PrekeyReject.RecvRefute

open Arm64.Process (ElfImage)
open CryptoVerification.E2E (wirePrekey)
open CryptoVerification.SignalSession (
  Outcome PksmRejectedAt PqParty PqxdhPartyInSpecDomain
  cliRun filesOf pqRecvInputs realPEParams stdinCapBytes
)
open BugInjection.Computational (
  BinaryRefinementRefuted binaryRefinementRefuted_of_not_correct
)
open BugInjection.Proofs.Computational.SynOpk.RecvRefute (dummyUnreachedPrims)

/-- A single `recv` execution on a domain-valid `PqParty` and a Clause-6 rejected pre-key body
`wirePrekey :: body` (`PksmRejectedAt st body`, within `stdinCapBytes`) whose `cliRun elf` outcome
differs from `.exited 1 [] (filesOf inp.files)` unconditionally proves
`BinaryRefinementRefuted bytes` with zero `SampleNTT` hypotheses. -/
theorem binaryRefinementRefuted_of_recv_pksm_rejected_ne {bytes : List (BitVec 8)}
    {elf : ElfImage} (hParse : ElfImage.parse bytes = .ok elf)
    (st : PqParty) (hDom : PqxdhPartyInSpecDomain realPEParams st)
    (body : List (BitVec 8)) (rc : BitVec 256)
    (hCap : (wirePrekey :: body).length ≤ stdinCapBytes)
    (hRej : PksmRejectedAt st body)
    {o : Outcome}
    (hRun : cliRun elf (pqRecvInputs realPEParams st (wirePrekey :: body) rc) = some o)
    (hNe : o ≠ .exited 1 [] (filesOf (pqRecvInputs realPEParams st (wirePrekey :: body) rc).files)) :
    BinaryRefinementRefuted bytes := by
  refine binaryRefinementRefuted_of_not_correct hParse ?_
  intro hCorr
  have hSpec := (hCorr dummyUnreachedPrims).1
  have hBodyLt : body.length < 2 ^ 32 := by
    have hcapLen : stdinCapBytes < 2 ^ 32 := by decide
    simp only [List.length_cons] at hCap
    omega
  have hRecv := (hSpec st hDom).2.2.2.2.2 body rc hBodyLt hRej
  rcases hRecv with ⟨o', hRun', hEq'⟩ | ⟨hNone, _⟩
  · have hOeq : o' = o := Option.some.inj (hRun'.symm.trans hRun)
    subst hOeq
    have hNotCap : ¬ (wirePrekey :: body).length > stdinCapBytes := Nat.not_lt.mpr hCap
    simp only [hNotCap, ↓reduceIte] at hEq'
    exact hNe hEq'
  · rw [hRun] at hNone
    cases hNone

end BugInjection.Proofs.Computational.PrekeyReject.RecvRefute
