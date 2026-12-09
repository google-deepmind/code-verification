/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.PtSymKemShared
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.RealSetup

/-!
# `SymKemRowOK` Invariant on Explained Prefixes of `KeepOpkCli`

Thin instantiation of `Symbolic.BugInjection.Proofs.Common.PtSymKemShared` for `KeepOpkCli`.
-/

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticKeepOpk.NoFullExplains.PtSymKem

public abbrev SymKemRowOK :=
  Symbolic.BugInjection.Proofs.Common.PtSymKemShared.SymKemRowOK

public abbrev TermSymKemOK :=
  Symbolic.BugInjection.Proofs.Common.PtSymKemShared.TermSymKemOK

public theorem prefixTerms_symKemOK
    {iw : Symbolic.BugInjection.cliCompShape.Interp}
    {r : DY.Libsignal.Composed.Refinement.ProtocolSetup}
    {S : DY.Libsignal.Composed.Refinement.OpaqueSymbolSemantics}
    {g : DY.Libsignal.Composed.Refinement.Ghost}
    {ss : List DY.Libsignal.Composed.Refinement.Step}
    {vis : List DY.Libsignal.Composed.Refinement.VisEntry}
    {evs₁ : List DY.Libsignal.HwEvents.CliEvent}
    {ev : DY.Libsignal.HwEvents.RunEvent}
    {evs₂ : List DY.Libsignal.HwEvents.CliEvent}
    (hfit : Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RealSetup.keepOpkCompFitsRealPinned iw r)
    (_hsplit : Symbolic.BugInjection.Synthetic.Witnesses.KeepOpkCli.trace =
      evs₁ ++ .run ev :: evs₂)
    (hex : DY.Libsignal.Composed.Refinement.Explains iw.1 r S g ss vis evs₁)
    {t : DY.Bytes}
    (ht : t ∈ DY.Libsignal.Composed.Refinement.prefixTerms r
      (DY.Libsignal.Composed.Refinement.runTrace r ss) vis) :
    TermSymKemOK iw.1 S g (DY.Libsignal.Composed.Refinement.runTrace r ss) t :=
  Symbolic.BugInjection.Proofs.Common.PtSymKemShared.prefixTerms_symKemOK hfit.1.1.1 hex ht

end Symbolic.BugInjection.Proofs.SyntheticKeepOpk.NoFullExplains.PtSymKem
