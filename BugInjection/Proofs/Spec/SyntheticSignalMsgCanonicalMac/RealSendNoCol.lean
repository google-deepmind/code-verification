/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.Defs -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.Common.PtSymKemShared

/-!
# Real-Primitive `.send` Plaintext Non-Collision for `SignalMsgCanonicalMacCli`
-/

namespace Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealSendNoCol

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.Composed.Refinement
  (Explains Ghost OpaqueSymbolSemantics ProtocolSetup ProtocolSetupWF Step VisEntry)
open DY.Libsignal.Composed.Refinement.Cli (ExternContractsHoldCli NextEventCollides RealPrimsMatch)
open Symbolic.BugInjection.Proofs.Common.PtSymKemShared
  (sendInputsValid not_nextEventCollides_send_real_of)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.Defs
  (ev0 ev1_m2 ev2_m2 ev3_m2 ev4_m2 m2Events)

public section
set_option autoImplicit false

private theorem m2SendInputsValid_eq_true : sendInputsValid m2Events = true := by
  decide +kernel

theorem not_nextEventCollides_ev1_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hwf : ProtocolSetupWF r) (hex : Explains interp r S g ss vis [.run ev0]) :
    ¬ NextEventCollides interp r S g ss vis [.run ev0] ev1_m2 :=
  not_nextEventCollides_send_real_of hwf hc.1 hReal m2SendInputsValid_eq_true
    (show m2Events = [.run ev0] ++ .run ev1_m2 :: [.run ev2_m2, .run ev3_m2, .run ev4_m2] from rfl)
    hex ⟨_, rfl⟩

theorem not_nextEventCollides_ev3_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hwf : ProtocolSetupWF r) (hex : Explains interp r S g ss vis [.run ev0, .run ev1_m2, .run ev2_m2]) :
    ¬ NextEventCollides interp r S g ss vis [.run ev0, .run ev1_m2, .run ev2_m2] ev3_m2 :=
  not_nextEventCollides_send_real_of hwf hc.1 hReal m2SendInputsValid_eq_true
    (show m2Events = [.run ev0, .run ev1_m2, .run ev2_m2] ++ .run ev3_m2 :: [.run ev4_m2] from rfl)
    hex ⟨_, rfl⟩

end

end Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealSendNoCol
