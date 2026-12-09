/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.ComputationalDisproof
public import LibsignalBinary.Specifications.LibsignalE2E.PqxdhSessionModel
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq

/-!
# Clause 1 (`init`) & Clause 4 (`recv` PreKey) Tier 1a Refutation Helpers (`SynPqxdh.RefuteHelpers`)

Image-free refutation carrier lemmas deriving `BinaryRefinementRefuted bytes` from a single
divergent `init` (`pqInitInputs`) or `recv` pre-key (`pqRecvInputs`) CLI execution, with zero
`SampleNTT` or cryptographic hypotheses.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.SynPqxdh.RefuteHelpers

open Arm64.Process (ElfImage)
open CryptoVerification.E2E (
  PreKeyBundleFields PreKeyMessageFields UnreachedPqxdhPrimitives initiateTapeLen wirePrekey
)
open CryptoVerification.SignalSession (
  Outcome PqParty PqSessionMatches PqxdhPartyInSpecDomain cliRun
  pqInitInputs pqInitModel pqRecvInputs pqRecvPrekeyModel
  pqxdhExpectedOutcome realPEParams stdinCapBytes
)
open BugInjection.Computational (BinaryRefinementRefuted binaryRefinementRefuted_of_not_correct)

/-- A single `init` execution (`st.session = none`) on a domain-valid `PqParty` whose `cliRun elf`
outcome differs from `pqxdhExpectedOutcome` unconditionally proves `BinaryRefinementRefuted bytes`. -/
theorem binaryRefinementRefuted_of_init_ne {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    (X : UnreachedPqxdhPrimitives) (st : PqParty)
    (hDom : PqxdhPartyInSpecDomain realPEParams st) (hNone : st.session = none)
    (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen) {o : Outcome}
    (hRun : cliRun elf (pqInitInputs realPEParams st b t) = some o)
    (hNe : o ≠ pqxdhExpectedOutcome realPEParams (pqInitInputs realPEParams st b t)
      (pqInitModel X realPEParams st b t)) :
    BinaryRefinementRefuted bytes := by
  refine binaryRefinementRefuted_of_not_correct hParse ?_
  intro hCorr
  have hInit := ((hCorr X).1 st hDom).1 b t hNone
  rcases hInit with ⟨o', hRun', hEq'⟩ | ⟨hNull, _⟩
  · have hOeq : o' = o := Option.some.inj (hRun'.symm.trans hRun)
    subst hOeq
    exact hNe hEq'
  · rw [hRun] at hNull
    cases hNull

/-- A single `recv` pre-key execution (`3 ‖ m.bytes`, within `stdinCapBytes`) on a domain-valid
`PqParty` (`st.session = none` or matching) whose `cliRun elf` outcome differs from
`pqxdhExpectedOutcome` unconditionally proves `BinaryRefinementRefuted bytes`. -/
theorem binaryRefinementRefuted_of_recv_prekey_ne {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    (X : UnreachedPqxdhPrimitives) (st : PqParty)
    (hDom : PqxdhPartyInSpecDomain realPEParams st)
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
  have hRecv := ((hCorr X).1 st hDom).2.2.2.1 m rc hInner hMatch
  rcases hRecv with ⟨o', hRun', hEq'⟩ | ⟨hNull, _⟩
  · have hOeq : o' = o := Option.some.inj (hRun'.symm.trans hRun)
    subst hOeq
    have hNotCap : ¬ (wirePrekey :: m.bytes).length > stdinCapBytes := Nat.not_lt.mpr hCap
    simp only [hNotCap, ↓reduceIte] at hEq'
    exact hNe hEq'
  · rw [hRun] at hNull
    cases hNull

end BugInjection.Proofs.Computational.SynPqxdh.RefuteHelpers
