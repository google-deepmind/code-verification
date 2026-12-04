/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Refinement.Statement
public import Symbolic.Specifications.Security.Model

/-!
# Hardware Attacker and Explained-Trace Security Queries (`keygen`)

**Trusted: definitions used by the statement.**

Defines the hardware-level Dolev-Yao attacker (`HwAttackerObservesKeygen`,
`HwAttackerKnowsKeygen`) and instantiates `Security.AllSecurityQueriesHold` over explained
directory-opaque `keygen` CLI event traces (`AllSecurityQueriesHoldOnHwTraceKeygen`).
-/

public section

set_option autoImplicit false

namespace DY.Libsignal.Composed.Refinement.Keygen

open DY DY.Comparse
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (Inputs Outcome)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (OpaqueSymbolSemantics VisEntry)

/-- Terms observed by the hardware adversary on a `keygen`-bootstrapped trace: all `setupSentN ks`
public terms plus terms in `.send`, `.recv`, or `.leak` entries. -/
@[expose] def HwAttackerObservesKeygen (ks : KeygenSetup) (vis : List VisEntry) (t : DY.Bytes) :
    Prop :=
  t ∈ setupSentN ks ∨
  ∃ v ∈ vis, t ∈ v.terms ∧
    match v.kind with
    | .send | .recv | .leak => True
    | .pt | .rng | .accept => False

/-- Dolev-Yao deduction closure of `HwAttackerObservesKeygen ks vis`. -/
@[expose] def HwAttackerKnowsKeygen (ks : KeygenSetup) (vis : List VisEntry) (t : DY.Bytes) :
    Prop :=
  Fixpoint.mkLeastFixpoint
    (fun known b => AttackerKnowledge.attackerKnowledge.pred known b ∨
      HwAttackerObservesKeygen ks vis b) t

/-- Under every explanation `(g, ss, vis)` of post-boot trace `evs`, all ten composed symbolic
security queries hold on `runTraceN ks ss` against `HwAttackerKnowsKeygen ks vis`. -/
@[expose] def AllSecurityQueriesHoldOnHwTraceKeygen {Rel : Inputs → Option Outcome → Prop}
    (interp : ExternInterpretation) (kemKeyGen : HwBytes → HwBytes × HwBytes) (ks : KeygenSetup)
    (kb : KeygenBoot Rel ks) (S : OpaqueSymbolSemantics) (evs : List CliEventKg) : Prop :=
  ∀ g ss vis, ExplainsKeygen interp kemKeyGen ks kb S g ss vis evs →
    DY.Libsignal.Composed.Security.AllSecurityQueriesHold (runTraceN ks ss)
      (HwAttackerKnowsKeygen ks vis)

end DY.Libsignal.Composed.Refinement.Keygen
