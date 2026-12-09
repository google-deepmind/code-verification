/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.PtSymKemShared
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.DefsI0

/-!
# `SymKemRowOK` Invariant on `.send` Prefixes of `rcprTrace` (`RealPtSymKem.lean`)

Thin instantiation of `Symbolic.BugInjection.Proofs.Common.PtSymKemShared` for `RecvChainPrivRetainedCli`.
-/

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RealPtSymKem

public abbrev SymKemRowOK :=
  Symbolic.BugInjection.Proofs.Common.PtSymKemShared.SymKemRowOK

public abbrev TermSymKemOK :=
  Symbolic.BugInjection.Proofs.Common.PtSymKemShared.TermSymKemOK

public theorem prefixTerms_symKemOK
    {i : CryptoProofLib.Refinement.ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : DY.Libsignal.Composed.Refinement.ProtocolSetup}
    {S : DY.Libsignal.Composed.Refinement.OpaqueSymbolSemantics}
    {g : DY.Libsignal.Composed.Refinement.Ghost}
    {ss : List DY.Libsignal.Composed.Refinement.Step}
    {vis : List DY.Libsignal.Composed.Refinement.VisEntry}
    {evs₁ : List DY.Libsignal.HwEvents.CliEvent}
    {evSend : DY.Libsignal.HwEvents.RunEvent}
    {evs₂ : List DY.Libsignal.HwEvents.CliEvent}
    (hfit : Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.DefsI0.CliSetupMatchesRealPinned
      Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.DefsI0.rcprSetup (i, W) r)
    (_hsplit : Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.DefsI0.rcprTrace =
      evs₁ ++ .run evSend :: evs₂)
    (_hsend : ∃ peer, evSend.cmd = .send peer)
    (hex : DY.Libsignal.Composed.Refinement.Explains i r S g ss vis evs₁)
    {t : DY.Bytes}
    (ht : t ∈ DY.Libsignal.Composed.Refinement.prefixTerms r
      (DY.Libsignal.Composed.Refinement.runTrace r ss) vis) :
    TermSymKemOK i S g (DY.Libsignal.Composed.Refinement.runTrace r ss) t :=
  Symbolic.BugInjection.Proofs.Common.PtSymKemShared.prefixTerms_symKemOK hfit.1.1.1 hex ht

end Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RealPtSymKem
