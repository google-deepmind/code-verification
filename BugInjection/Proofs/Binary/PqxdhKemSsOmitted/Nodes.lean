/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.KeygenShape
public import BugInjection.Mutants.Synthetic.Bug10.Witness
public import BugInjection.Proofs.Binary.PqxdhKemSsOmitted.Files
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendRecvNoCol
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.Common443.CliCoinSplitClose
import BugInjection.Proofs.Spec.Common443.CompRX0SS38
import BugInjection.Proofs.Spec.SyntheticPqxdhKemSsOmitted.ImplTrace
import BugInjection.Proofs.Spec.SyntheticPqxdhKemSsOmitted.RealDisproof

/-!
Machine-free directory-opaque `keygen` specification premise (`spec_half_keygen`, `(S)`) and coin
freshness (`coinsFresh_keygen`) of the direct-ELF `SignalSessionSecure` disproof for the
`PqxdhKemSsOmittedCli` witness `traceKg` under `synthetic-pqxdh-kem-ss-omitted`. The companion
direct-ELF implementation half lives in `NodesPlaced`.
-/

public section

set_option autoImplicit false
set_option Elab.async false

namespace Symbolic.BugInjection.Disproofs.Impl.PqxdhKemSsOmitted.Nodes

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (filesOf)
open DY.Libsignal.HwEvents (RunEvent)
open DY.Libsignal.Composed.Refinement.Keygen (CliEventKg CoinsFreshKeygen)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.PqxdhKemSsOmittedCli (keygenSetup setup trace traceKg)
open Symbolic.BugInjection.Disproofs.Impl.PqxdhKemSsOmitted.Files (pqKgFilesA pqKgFilesB)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (evInit nil_eq_hexBytes rngMsg39 rngMsg39_eq_hex)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose (cliCoins0)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38
  (bunBytes bunBytes_eq bunBytes_eq_hex bunFast cB cB_eq_hex)
open Symbolic.BugInjection.Proofs.SyntheticPqxdhKemSsOmitted.ImplTrace
  (pqC1Out pqC1Pt pqC1Pt_eq_hex pqEv0 pqEv1 pqEv1Out pqEv1Out_eq_pqC1Out pqEv2)
open Symbolic.BugInjection.Proofs.SyntheticPqxdhKemSsOmitted.RealDisproof
  (not_explains_prefix2_real)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (KeygenCompatLegacy checkEventsCompat checkKeygenCompatLegacy keygenCompatLegacy_of_check)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
  (not_explainsKeygen_of_legacy)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendRecvNoCol
  (not_nextEventCollidesKeygen_init)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
  (checkNoExit0SendRecv not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv)

private def dummyRunEvent : RunEvent :=
  { party := "", cmd := .send ⟨"", 0⟩, input := [], coins := [], exit := none }

private def pqEv0Kg : RunEvent :=
  match traceKg with
  | .run e0 :: _ => e0
  | _ => dummyRunEvent

private def pqEv1Kg : RunEvent :=
  match traceKg with
  | _ :: .run e1 :: _ => e1
  | _ => dummyRunEvent

private def pqEv2Kg : RunEvent :=
  match traceKg with
  | _ :: _ :: .run e2 :: _ => e2
  | _ => dummyRunEvent

private theorem pqTraceKg_eq : traceKg = [.run pqEv0Kg, .run pqEv1Kg, .run pqEv2Kg] := rfl

private theorem pqTrace_eq : trace = [.run pqEv0, .run pqEv1, .run pqEv2] := rfl

private def pqEv0Fast : RunEvent :=
  { party := "alice"
    cmd := .init ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ "bundle"
    input := bunFast
    coins := cliCoins0
    exit := some (0, []) }

private def pqEv1Fast : RunEvent :=
  { party := "alice"
    cmd := .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩
    input := pqC1Pt
    coins := cB
    exit := some (0, pqC1Out) }

private def pqEv2Fast : RunEvent :=
  { party := "bob"
    cmd := .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩
    input := pqC1Out
    coins := rngMsg39
    exit := some (0, pqC1Pt) }

section FastPqEvents
attribute [local irreducible] Symbolic.BugInjection.hexBytes

private theorem pqEv0_eq_fast : pqEv0 = pqEv0Fast := by
  unfold pqEv0 trace pqEv0Fast cliCoins0
  dsimp only
  rw [← bunBytes_eq_hex, bunBytes_eq, ← nil_eq_hexBytes]
  rfl

private theorem pqEv1_eq_fast : pqEv1 = pqEv1Fast := by
  unfold pqEv1 trace pqEv1Fast
  dsimp only
  change
    ({ party := "alice"
       cmd := .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩
       input := Symbolic.BugInjection.hexBytes "70717864682d6b656d2d646f776e6772616465"
       coins := Symbolic.BugInjection.hexBytes
         "23251f46b973b8989c462587d02a8056f38d75b313c67290aa215b5b52df0e3ee1f2c0f23cdbb316da32ab9063b3f652f24ac6d065a0889afbc534bb1e4b9fd2"
       exit := some (0, pqEv1Out) } : RunEvent) = _
  rw [← pqC1Pt_eq_hex, ← cB_eq_hex, pqEv1Out_eq_pqC1Out]

private theorem pqEv2_eq_fast : pqEv2 = pqEv2Fast := by
  unfold pqEv2 trace pqEv2Fast
  dsimp only
  change
    ({ party := "bob"
       cmd := .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩
       input := pqEv1Out
       coins := Symbolic.BugInjection.hexBytes
         "277e2a7f356d98732990e6c96848114813f782d86b9349fbf714af9e97857fdc"
       exit := some (0, Symbolic.BugInjection.hexBytes "70717864682d6b656d2d646f776e6772616465") } : RunEvent) = _
  rw [pqEv1Out_eq_pqC1Out, ← rngMsg39_eq_hex, ← pqC1Pt_eq_hex]

end FastPqEvents

set_option maxRecDepth 200000 in
/-- Dual-list coin freshness for `PqxdhKemSsOmittedCli.keygenSetup` and
`PqxdhKemSsOmittedCli.traceKg`. -/
theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg := by
  decide +kernel

set_option maxRecDepth 400000 in
private theorem pq_compat :
    checkKeygenCompatLegacy keygenSetup setup (filesOf pqKgFilesA) (filesOf pqKgFilesB) = true := by
  rfl_kernel

set_option maxRecDepth 400000 in
private theorem pq_events_compat_full :
    checkEventsCompat keygenSetup setup traceKg trace = true := by
  rw [pqTrace_eq, pqEv0_eq_fast, pqEv1_eq_fast, pqEv2_eq_fast]
  rfl_kernel

set_option maxRecDepth 400000 in
private theorem pq_events_compat_prefix2 :
    checkEventsCompat keygenSetup setup [.run pqEv0Kg, .run pqEv1Kg] [.run pqEv0, .run pqEv1] =
      true := by
  rw [pqEv0_eq_fast, pqEv1_eq_fast]
  rfl_kernel

/-- `PqxdhKemSsOmittedCli.traceKg` admits no valid symbolic explanation or collision excuse under
`cliCompShapeKeygen` for any ELF image `elf`, interpretation, and record state permitted by
`KeygenFitsPinned keygenSetup (filesOf pqKgFilesA) (filesOf pqKgFilesB) elf`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf pqKgFilesA) (filesOf pqKgFilesB) elf)
      traceKg := by
  intro interp r hfit
  obtain ⟨hwf, hks, hdirA, hdirB, hc, hreal⟩ := hfit
  refine ⟨hwf, fun _ _ hexpOrCol => ?_⟩
  rcases r with ⟨ks', kb⟩
  dsimp only at hwf hks hdirA hdirB hexpOrCol
  subst hks
  have hcompat' : KeygenCompatLegacy keygenSetup setup kb.rawDirA kb.rawDirB := by
    rw [hdirA, hdirB]; exact keygenCompatLegacy_of_check pq_compat
  rcases hexpOrCol with ⟨gN, ssN, visN, hexp⟩ |
      ⟨evs₁, ev, evs₂, gN, ssN, visN, hsplit, hexp, hnext⟩
  · exact not_explainsKeygen_of_legacy hc hreal hcompat' pq_events_compat_full
      (fun _ _ _ _ _ _ hpinned hspqr hex0 => not_explains_prefix2_real hpinned hspqr hex0)
      gN ssN visN hexp
  · have hsp := pqTraceKg_eq.symm.trans hsplit
    rcases evs₁ with _ | ⟨x0, _ | ⟨x1, rest⟩⟩
    · simp only [List.nil_append, List.cons.injEq, CliEventKg.run.injEq] at hsp
      rcases hsp with ⟨rfl, _⟩
      exact not_nextEventCollidesKeygen_init
        (rfl : pqEv0Kg.cmd = .init ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ "bundle") hnext
    · simp only [List.cons_append, List.nil_append, List.cons.injEq, CliEventKg.run.injEq] at hsp
      rcases hsp with ⟨rfl, rfl, _⟩
      exact not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv hc hreal hwf
        (rfl : keygenSetup.nA = 0) (Or.inl (rfl : keygenSetup.nB = 0))
        (rfl : checkNoExit0SendRecv [.run pqEv0Kg] = true)
        (rfl : pqEv1Kg.cmd = .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩)
        (by decide : pqEv1Kg.input.length < 32)
        hexp hnext
    · rcases rest with _ | ⟨x2, rest'⟩
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hsp
        rcases hsp with ⟨rfl, rfl, _⟩
        exact not_explainsKeygen_of_legacy hc hreal hcompat' pq_events_compat_prefix2
          (fun _ _ _ _ _ _ hpinned hspqr hex0 => not_explains_prefix2_real hpinned hspqr hex0)
          gN ssN visN hexp
      · have hlen := congrArg List.length hsp
        simp at hlen

end Symbolic.BugInjection.Disproofs.Impl.PqxdhKemSsOmitted.Nodes
