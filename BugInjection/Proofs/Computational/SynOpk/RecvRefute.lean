/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.ComputationalDisproof
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq

/-!
# Single-Call `recv` Pre-Key Refutation Carrier (`SynOpk.RecvRefute`)

Image-free carrier lemma refuting `CliPqxdhElfCorrect` (`BinaryRefinementRefuted`) from a single
Clause-4 `recv` execution on a typed `PreKeyMessageFields` (`wirePrekey :: m.bytes`) with zero
`SampleNTT` hypotheses.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.SynOpk.RecvRefute

open Arm64.Process (ElfImage)
open CryptoVerification.E2E (PreKeyMessageFields UnreachedPqxdhPrimitives wirePrekey)
open CryptoVerification.SignalSession (
  Outcome PqParty PqSessionMatches PqxdhPartyInSpecDomain
  cliRun pqRecvInputs pqRecvPrekeyModel pqxdhExpectedOutcome realPEParams stdinCapBytes
)
open BugInjection.Computational (
  BinaryRefinementRefuted binaryRefinementRefuted_of_not_correct
)

/-- A trivial `UnreachedPqxdhPrimitives` witness for Clause-4 refutations whose model branch
does not depend on `X`. -/
def dummyUnreachedPrims : UnreachedPqxdhPrimitives where
  sigPkGen := fun _ => []
  sigSign := fun _ _ _ => []
  scalarMul := fun _ _ => []
  scalarAdd := fun _ _ => []
  kemKeyGen := fun _ => ([], [])
  pow8 := fun _ => []
  isValidDhTriple := fun _ _ _ => false

/-- A single `recv` execution on a domain-valid `PqParty` and typed `PreKeyMessageFields` `m`
(within `stdinCapBytes` and matching any active session via `PqSessionMatches`) whose `cliRun elf`
outcome differs from `pqxdhExpectedOutcome` on `pqRecvPrekeyModel` unconditionally proves
`BinaryRefinementRefuted bytes` with zero `SampleNTT` hypotheses. -/
theorem binaryRefinementRefuted_of_recv_prekey_ne {bytes : List (BitVec 8)}
    {elf : ElfImage} (hParse : ElfImage.parse bytes = .ok elf)
    (X : UnreachedPqxdhPrimitives)
    (st : PqParty) (hDom : PqxdhPartyInSpecDomain realPEParams st)
    (m : PreKeyMessageFields) (rc : BitVec 256)
    (hCap : (wirePrekey :: m.bytes).length ≤ stdinCapBytes)
    (hInner : m.inner.length + 2048 < 2 ^ 32)
    (hMatch : ∀ x g, st.session = some (x, g) → PqSessionMatches x g m)
    {o : Outcome}
    (hRun : cliRun elf (pqRecvInputs realPEParams st (wirePrekey :: m.bytes) rc) = some o)
    (hNe : o ≠ pqxdhExpectedOutcome realPEParams
      (pqRecvInputs realPEParams st (wirePrekey :: m.bytes) rc)
      (pqRecvPrekeyModel X realPEParams st m rc)) :
    BinaryRefinementRefuted bytes := by
  refine binaryRefinementRefuted_of_not_correct hParse ?_
  intro hCorr
  have hSpec := (hCorr X).1
  have hRecv := (hSpec st hDom).2.2.2.1 m rc hInner hMatch
  rcases hRecv with ⟨o', hRun', hEq'⟩ | ⟨hNone, _⟩
  · have hOeq : o' = o := Option.some.inj (hRun'.symm.trans hRun)
    subst hOeq
    have hNotCap : ¬ (wirePrekey :: m.bytes).length > stdinCapBytes :=
      Nat.not_lt.mpr hCap
    simp only [hNotCap, ↓reduceIte] at hEq'
    exact hNe hEq'
  · rw [hRun] at hNone
    cases hNone

end BugInjection.Proofs.Computational.SynOpk.RecvRefute
