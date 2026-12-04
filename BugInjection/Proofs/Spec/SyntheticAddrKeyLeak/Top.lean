/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticAddrKeyLeak.Defs
public import BugInjection.Proofs.Spec.SyntheticAddrKeyLeak.NoSendCollision
public import BugInjection.Proofs.Spec.SyntheticAddrKeyLeak.NoFullExplains
public import BugInjection.Proofs.Spec.Common.CoinsFresh
public import BugInjection.Proofs.Spec.Common.RealPrimsMemoInjGt

/-!
# Spec-Half Disproof for `AddrKeyLeakCli`

Proves `spec_half_pinned_akEvents`, `spec_half_pinned`, `spec_half_unpinned`, `spec_half_real`,
`cliSetupMatchesPinned_satisfiable`, and `not_signalSessionSecureReal_of_implHalf` for
`AddrKeyLeakCli`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticAddrKeyLeak.Top

open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup ProtocolSetupWF OpaqueSymbolSemantics Explains)
open DY.Libsignal.Composed.Refinement.Cli (CollisionAfterExplainedPrefix)
open Symbolic.BugInjection
  (CliSetupMatches CliSetupMatchesReal cliCompShape cliCompShapeReal
   not_signalSessionSecureReal_of_witness)
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 (compI0)
open Symbolic.BugInjection.Proofs.Common.CompFitsSatisfiable (CliSetupMatchesPinned)
open Symbolic.BugInjection.Proofs.Common.RealPrimsMemoInjGt
  (not_collisionAfterExplainedPrefix_init_send_lt32)
open Symbolic.BugInjection.Proofs.SyntheticAddrKeyLeak.Defs
  (akEvents akEvents_eq evInit evInit_eq_hb bunBytes_eq_bundleBytes pt1_length
   cliCompFitsPinned_satisfiable_ak)
open Symbolic.BugInjection.Proofs.SyntheticAddrKeyLeak.NoSendCollision
  (evInitAk not_collisionAfterExplainedPrefix_two_runs
   not_collisionAfterExplainedPrefix_of_wf)
open Symbolic.BugInjection.Proofs.SyntheticAddrKeyLeak.NoFullExplains
  (invalidPreKeySendAddr invalidPreKeySendAddr_sentWire1 not_explains_akEvents_invalidAddr
   not_explains_akTrace not_explains_any_interp)

private theorem evInit_eq_evInitAk : evInit = evInitAk := by
  unfold evInit evInitAk
  rw [bunBytes_eq_bundleBytes]
  rfl

/-- Parameterized spec-half disproof for any 2-call `akEvents out1` whose Call 1 `send` stdout
`out1` satisfies `invalidPreKeySendAddr out1 = true`. -/
theorem spec_half_pinned_akEvents {out1 : HwBytes} (hbad : invalidPreKeySendAddr out1 = true) :
    cliCompShape.SpecHalf
      (CliSetupMatchesPinned Symbolic.BugInjection.Synthetic.Witnesses.AddrKeyLeakCli.setup)
      (akEvents out1) := by
  intro (iw : cliCompShape.Interp) (r : ProtocolSetup) hfits
  have hwf : ProtocolSetupWF r := hfits.1.1.1
  have hiw : iw.1 = compI0 := hfits.1.2.1
  refine ⟨hwf, fun (S : OpaqueSymbolSemantics) _ hdisj => ?_⟩
  change (∃ g ss vis, Explains iw.1 r S g ss vis (akEvents out1)) ∨
    CollisionAfterExplainedPrefix iw.1 r S (akEvents out1) at hdisj
  rw [hiw] at hdisj
  rcases hdisj with hex | hcol
  · exact not_explains_akEvents_invalidAddr hbad hex
  · exact not_collisionAfterExplainedPrefix_two_runs hwf evInit_eq_evInitAk rfl pt1_length hcol

/-- Machine-checked spec-half disproof on the recorded witness trace `AddrKeyLeakCli.trace`. -/
theorem spec_half_pinned :
    cliCompShape.SpecHalf
      (CliSetupMatchesPinned Symbolic.BugInjection.Synthetic.Witnesses.AddrKeyLeakCli.setup)
      Symbolic.BugInjection.Synthetic.Witnesses.AddrKeyLeakCli.trace := by
  intro (iw : cliCompShape.Interp) (r : ProtocolSetup) hfits
  have hwf : ProtocolSetupWF r := hfits.1.1.1
  have hiw : iw.1 = compI0 := hfits.1.2.1
  refine ⟨hwf, fun (S : OpaqueSymbolSemantics) _ hdisj => ?_⟩
  change
    (∃ g ss vis,
      Explains iw.1 r S g ss vis Symbolic.BugInjection.Synthetic.Witnesses.AddrKeyLeakCli.trace) ∨
    CollisionAfterExplainedPrefix iw.1 r S
      Symbolic.BugInjection.Synthetic.Witnesses.AddrKeyLeakCli.trace at hdisj
  rw [hiw] at hdisj
  rcases hdisj with hex | hcol
  · exact not_explains_akTrace hex
  · exact not_collisionAfterExplainedPrefix_of_wf hwf hcol

theorem cliSetupMatchesPinned_satisfiable :
    ∃ iw r,
      CliSetupMatchesPinned Symbolic.BugInjection.Synthetic.Witnesses.AddrKeyLeakCli.setup iw r :=
  cliCompFitsPinned_satisfiable_ak

private theorem pt1_lt_32 : Symbolic.BugInjection.Proofs.SyntheticAddrKeyLeak.Defs.pt1.length < 32 := by
  rw [pt1_length]; decide

/-- Unpinned spec-half disproof for any 2-call `akEvents out1` whose Call 1 `send` stdout `out1`
satisfies `invalidPreKeySendAddr out1 = true`, without `compI0`. -/
theorem spec_half_unpinned_akEvents {out1 : HwBytes} (hbad : invalidPreKeySendAddr out1 = true) :
    cliCompShape.SpecHalf
      (CliSetupMatches Symbolic.BugInjection.Synthetic.Witnesses.AddrKeyLeakCli.setup)
      (akEvents out1) := by
  intro (iw : cliCompShape.Interp) (r : ProtocolSetup) hfits
  have hwf : ProtocolSetupWF r := hfits.1.1
  refine ⟨hwf, fun (S : OpaqueSymbolSemantics) _ hdisj => ?_⟩
  rcases hdisj with hex | hcol
  · exact not_explains_akEvents_invalidAddr hbad hex
  · exact not_collisionAfterExplainedPrefix_init_send_lt32 hfits.2.1.1 hfits.2.2 hwf
      evInit_eq_hb rfl pt1_lt_32 hcol

/-- Unpinned spec-half disproof on the recorded witness trace `AddrKeyLeakCli.trace`. -/
theorem spec_half_unpinned :
    cliCompShape.SpecHalf
      (CliSetupMatches Symbolic.BugInjection.Synthetic.Witnesses.AddrKeyLeakCli.setup)
      Symbolic.BugInjection.Synthetic.Witnesses.AddrKeyLeakCli.trace := by
  intro (iw : cliCompShape.Interp) (r : ProtocolSetup) hfits
  have hwf : ProtocolSetupWF r := hfits.1.1
  refine ⟨hwf, fun (S : OpaqueSymbolSemantics) _ hdisj => ?_⟩
  rcases hdisj with hex | hcol
  · exact not_explains_any_interp hex
  · change CollisionAfterExplainedPrefix iw.1 r S Defs.akTrace at hcol
    rw [← akEvents_eq] at hcol
    exact not_collisionAfterExplainedPrefix_init_send_lt32 hfits.2.1.1 hfits.2.2 hwf
      evInit_eq_hb rfl pt1_lt_32 hcol

/-- Real-primitive spec-half disproof on `akEvents out1` at `CliSetupMatchesReal`. -/
theorem spec_half_real_akEvents {out1 : HwBytes} (hbad : invalidPreKeySendAddr out1 = true) :
    cliCompShape.SpecHalf
      (CliSetupMatchesReal Symbolic.BugInjection.Synthetic.Witnesses.AddrKeyLeakCli.setup)
      (akEvents out1) := by
  intro (iw : cliCompShape.Interp) (r : ProtocolSetup) hfits
  have hwf : ProtocolSetupWF r := hfits.1.1
  refine ⟨hwf, fun (S : OpaqueSymbolSemantics) _ hdisj => ?_⟩
  rcases hdisj with hex | hcol
  · exact not_explains_akEvents_invalidAddr hbad hex
  · exact not_collisionAfterExplainedPrefix_init_send_lt32 hfits.2.1.1 hfits.2.2 hwf
      evInit_eq_hb rfl pt1_lt_32 hcol

/-- Real-primitive spec-half disproof on the recorded witness trace `AddrKeyLeakCli.trace`. -/
theorem spec_half_real :
    cliCompShape.SpecHalf
      (CliSetupMatchesReal Symbolic.BugInjection.Synthetic.Witnesses.AddrKeyLeakCli.setup)
      Symbolic.BugInjection.Synthetic.Witnesses.AddrKeyLeakCli.trace := by
  intro (iw : cliCompShape.Interp) (r : ProtocolSetup) hfits
  have hwf : ProtocolSetupWF r := hfits.1.1
  refine ⟨hwf, fun (S : OpaqueSymbolSemantics) _ hdisj => ?_⟩
  rcases hdisj with hex | hcol
  · exact not_explains_any_interp hex
  · change CollisionAfterExplainedPrefix iw.1 r S Defs.akTrace at hcol
    rw [← akEvents_eq] at hcol
    exact not_collisionAfterExplainedPrefix_init_send_lt32 hfits.2.1.1 hfits.2.2 hwf
      evInit_eq_hb rfl pt1_lt_32 hcol

/-- Refutes `SignalSessionSecureLegacy bytes` from a real-primitive direct-ELF `ImplHalf` on
`AddrKeyLeakCli.trace`. -/
theorem not_signalSessionSecureReal_of_implHalf {bytes : List (BitVec 8)}
    (hi : ∀ (elf : Arm64.Process.ElfImage) (addrs : CryptoVerification.SignalSession.CliElfAddrs),
      Arm64.Process.ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      (cliCompShapeReal addrs).ImplHalf
        (CliSetupMatchesReal Symbolic.BugInjection.Synthetic.Witnesses.AddrKeyLeakCli.setup)
        elf Symbolic.BugInjection.Synthetic.Witnesses.AddrKeyLeakCli.trace) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  not_signalSessionSecureReal_of_witness spec_half_real hi
    (fun _ _ hf =>
      Symbolic.BugInjection.Proofs.Common.CoinsFresh.coinsFresh_of_compFits hf.1 (by decide +kernel))

end Symbolic.BugInjection.Proofs.SyntheticAddrKeyLeak.Top
