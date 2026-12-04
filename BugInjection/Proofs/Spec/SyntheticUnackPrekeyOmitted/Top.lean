/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticUnackPrekeyOmitted.Defs
public import BugInjection.Proofs.Spec.SyntheticUnackPrekeyOmitted.NoSendCollision
public import BugInjection.Proofs.Spec.SyntheticUnackPrekeyOmitted.NoFullExplains
public import BugInjection.Proofs.Spec.Common.CoinsFresh
public import BugInjection.Proofs.Spec.Common.RealPrimsMemoInjGt

/-!
# Spec-Half Disproof for `UnackPrekeyOmittedCli`

Proves `spec_half_pinned_uoEvents`, `spec_half_pinned`, `spec_half_unpinned`, `spec_half_real`,
`cliSetupMatchesPinned_satisfiable`, and `not_signalSessionSecureReal_of_implHalf` for
`UnackPrekeyOmittedCli`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticUnackPrekeyOmitted.Top

open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup ProtocolSetupWF OpaqueSymbolSemantics Explains)
open DY.Libsignal.Composed.Refinement.Cli (CollisionAfterExplainedPrefix)
open Symbolic.BugInjection
  (CliSetupMatches CliSetupMatchesReal cliCompShape cliCompShapeReal
   not_signalSessionSecureReal_of_witness)
open Symbolic.BugInjection.Proofs.Common.CompFitsSatisfiable (CliSetupMatchesPinned)
open Symbolic.BugInjection.Proofs.Common.RealPrimsMemoInjGt
  (not_collisionAfterExplainedPrefix_init_send_lt32)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443 (compI0)
open Symbolic.BugInjection.Proofs.SyntheticUnackPrekeyOmitted.Defs
  (evInit_eq_cliBridge uoSendOut uoSendOut_head? uoEvents uoEvents_eq cliCompFitsPinned_satisfiable_uo)
open Symbolic.BugInjection.Proofs.SyntheticUnackPrekeyOmitted.NoSendCollision
  (not_collisionAfterExplainedPrefix_uo)
open Symbolic.BugInjection.Proofs.SyntheticUnackPrekeyOmitted.NoFullExplains
  (not_explains_uo not_explains_uo_any)

/-- Parameterized spec-half disproof for any 2-call `uoEvents out1` whose Call 1 `send` stdout
starts with `0x02` (`wireWhisperTag`). -/
theorem spec_half_pinned_uoEvents {out1 : HwBytes} (hhead : out1.head? = some 0x02#8) :
    cliCompShape.SpecHalf
      (CliSetupMatchesPinned Symbolic.BugInjection.Synthetic.Witnesses.UnackPrekeyOmittedCli.setup)
      (uoEvents out1) := by
  intro (iw : cliCompShape.Interp) (r : ProtocolSetup) hfits
  have hwf : ProtocolSetupWF r := hfits.1.1.1
  have hiw : iw.1 = compI0 := hfits.1.2.1
  refine ⟨hwf, fun (S : OpaqueSymbolSemantics) _ hdisj => ?_⟩
  change (∃ g ss vis, Explains iw.1 r S g ss vis (uoEvents out1)) ∨
    CollisionAfterExplainedPrefix iw.1 r S (uoEvents out1) at hdisj
  rw [hiw] at hdisj
  rcases hdisj with ⟨g, ss, vis, hex⟩ | hcol
  · exact not_explains_uo hwf hhead hex
  · exact not_collisionAfterExplainedPrefix_uo out1 hwf hcol

/-- Machine-checked spec-half disproof on the recorded witness trace `UnackPrekeyOmittedCli.trace`. -/
theorem spec_half_pinned :
    cliCompShape.SpecHalf
      (CliSetupMatchesPinned Symbolic.BugInjection.Synthetic.Witnesses.UnackPrekeyOmittedCli.setup)
      Symbolic.BugInjection.Synthetic.Witnesses.UnackPrekeyOmittedCli.trace := by
  rw [← uoEvents_eq]
  exact spec_half_pinned_uoEvents uoSendOut_head?

theorem cliSetupMatchesPinned_satisfiable :
    ∃ iw r,
      CliSetupMatchesPinned Symbolic.BugInjection.Synthetic.Witnesses.UnackPrekeyOmittedCli.setup iw r :=
  cliCompFitsPinned_satisfiable_uo

private theorem ptB_lt_32 :
    Symbolic.BugInjection.Proofs.Common443.CompRX0SS38.ptB.length < 32 := by
  rw [Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge.ptB_eq_ptMsg35,
    Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ptMsg35_length]
  decide

/-- Unpinned spec-half disproof for any 2-call `uoEvents out1` whose Call 1 `send` stdout starts
with `0x02` (`wireWhisperTag`), without `compI0`. -/
theorem spec_half_unpinned_uoEvents {out1 : HwBytes} (hhead : out1.head? = some 0x02#8) :
    cliCompShape.SpecHalf
      (CliSetupMatches Symbolic.BugInjection.Synthetic.Witnesses.UnackPrekeyOmittedCli.setup)
      (uoEvents out1) := by
  intro (iw : cliCompShape.Interp) (r : ProtocolSetup) hfits
  have hwf : ProtocolSetupWF r := hfits.1.1
  refine ⟨hwf, fun (S : OpaqueSymbolSemantics) _ hdisj => ?_⟩
  rcases hdisj with ⟨g, ss, vis, hex⟩ | hcol
  · exact not_explains_uo_any hhead hex
  · exact not_collisionAfterExplainedPrefix_init_send_lt32 hfits.2.1.1 hfits.2.2 hwf
      evInit_eq_cliBridge rfl ptB_lt_32 hcol

/-- Unpinned spec-half disproof on the recorded witness trace `UnackPrekeyOmittedCli.trace`. -/
theorem spec_half_unpinned :
    cliCompShape.SpecHalf
      (CliSetupMatches Symbolic.BugInjection.Synthetic.Witnesses.UnackPrekeyOmittedCli.setup)
      Symbolic.BugInjection.Synthetic.Witnesses.UnackPrekeyOmittedCli.trace := by
  rw [← uoEvents_eq]
  exact spec_half_unpinned_uoEvents uoSendOut_head?

/-- Real-primitive spec-half disproof for `uoEvents out1` at `CliSetupMatchesReal`. -/
theorem spec_half_real_uoEvents {out1 : HwBytes} (hhead : out1.head? = some 0x02#8) :
    cliCompShape.SpecHalf
      (CliSetupMatchesReal Symbolic.BugInjection.Synthetic.Witnesses.UnackPrekeyOmittedCli.setup)
      (uoEvents out1) := by
  intro (iw : cliCompShape.Interp) (r : ProtocolSetup) hfits
  have hwf : ProtocolSetupWF r := hfits.1.1
  refine ⟨hwf, fun (S : OpaqueSymbolSemantics) _ hdisj => ?_⟩
  rcases hdisj with ⟨g, ss, vis, hex⟩ | hcol
  · exact not_explains_uo_any hhead hex
  · exact not_collisionAfterExplainedPrefix_init_send_lt32 hfits.2.1.1 hfits.2.2 hwf
      evInit_eq_cliBridge rfl ptB_lt_32 hcol

/-- Real-primitive spec-half disproof on the recorded witness trace `UnackPrekeyOmittedCli.trace`. -/
theorem spec_half_real :
    cliCompShape.SpecHalf
      (CliSetupMatchesReal Symbolic.BugInjection.Synthetic.Witnesses.UnackPrekeyOmittedCli.setup)
      Symbolic.BugInjection.Synthetic.Witnesses.UnackPrekeyOmittedCli.trace := by
  rw [← uoEvents_eq]
  exact spec_half_real_uoEvents uoSendOut_head?

/-- Refutes `SignalSessionSecureLegacy bytes` from a real-primitive direct-ELF `ImplHalf` on
`UnackPrekeyOmittedCli.trace`. -/
theorem not_signalSessionSecureReal_of_implHalf {bytes : List (BitVec 8)}
    (hi : ∀ (elf : Arm64.Process.ElfImage) (addrs : CryptoVerification.SignalSession.CliElfAddrs),
      Arm64.Process.ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      (cliCompShapeReal addrs).ImplHalf
        (CliSetupMatchesReal Symbolic.BugInjection.Synthetic.Witnesses.UnackPrekeyOmittedCli.setup)
        elf Symbolic.BugInjection.Synthetic.Witnesses.UnackPrekeyOmittedCli.trace) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  not_signalSessionSecureReal_of_witness spec_half_real hi
    (fun _ _ hf =>
      Symbolic.BugInjection.Proofs.Common.CoinsFresh.coinsFresh_of_compFits hf.1 (by decide +kernel))

end Symbolic.BugInjection.Proofs.SyntheticUnackPrekeyOmitted.Top
