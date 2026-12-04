/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.KeygenShape
public import BugInjection.Mutants.Synthetic.Bug16.Witness
public import BugInjection.Proofs.Binary.Exit1EagerSessionCommit.Files
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendRecvNoCol
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.Common443.CliCoinSplitClose
import BugInjection.Proofs.Spec.Common443.CompRX0SS38
import BugInjection.Proofs.Spec.Common443.CompSmallSubgroupTrace
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.SyntheticExit1EagerSessionCommit.Defs
import BugInjection.Proofs.Spec.SyntheticExit1EagerSessionCommit.ImplTrace
import BugInjection.Proofs.Spec.SyntheticExit1EagerSessionCommit.NoSendCollision
import BugInjection.Proofs.Spec.SyntheticExit1EagerSessionCommit.Top

/-!
Machine-free directory-opaque `keygen` specification premise (`spec_half_keygen`, `(S)`) and coin
freshness (`coinsFresh_keygen`) of the direct-ELF `SignalSessionSecure` disproof for the
`Exit1EagerSessionCommitCli` witness `traceKg` under `synthetic-exit1-eager-session-commit`. The
companion direct-ELF implementation half lives in `NodesPlaced`.
-/

public section

set_option autoImplicit false
set_option Elab.async false

namespace Symbolic.BugInjection.Disproofs.Impl.Exit1EagerSessionCommit.Nodes

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (filesOf)
open DY.Libsignal.HwEvents (RunEvent)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetupWF gamma' plaintextTerms randTerm runTrace)
open DY.Libsignal.Composed.Refinement.Keygen (CliEventKg CoinsFreshKeygen)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.Exit1EagerSessionCommitCli
  (keygenSetup setup trace traceKg)
open Symbolic.BugInjection.Disproofs.Impl.Exit1EagerSessionCommit.Files
  (eescKgFilesA eescKgFilesB)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (evInit nil_eq_hexBytes rngMsg39 rngMsg39_eq_hex)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose (cliCoins0)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38
  (bunBytes bunBytes_eq bunBytes_eq_hex bunFast cB cB_eq_hex ptB ptB_eq_hex)
open Symbolic.BugInjection.Proofs.Common443.CompSmallSubgroupTrace (bundleFast)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (gamma'_randTerm_nz)
open Symbolic.BugInjection.Proofs.SyntheticPrekeyStartV3Accept (hexDigit hexBytes_ofList)
open Symbolic.BugInjection.Proofs.SyntheticExit1EagerSessionCommit
  (ev0 ev0_eq_hb_evInit ev1 ev1OutFast ev1_exit_eq_fast ev2Rej ev3BobSend
   explains_drop_rejected_recv not_explains_unpinned prefixTerms_memoInjNe9Excl_ev0_ev1_placed
   trace_eq_evs)
open Symbolic.BugInjection.Proofs.SyntheticExit1EagerSessionCommit.ImplTrace
  (eescC2Chars eescC2Msg eescC3Coins eescC3CoinsChars eescC3Out eescC3OutChars rawC2Msg
   rawC3Coins rawC3Out)
open Symbolic.BugInjection.Proofs.SyntheticExit1EagerSessionCommit.Top (list_eq_four_splits)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (KeygenCompatLegacy checkEventsCompat checkKeygenCompatLegacy keygenCompatLegacy_of_check)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
  (not_explainsKeygen_of_legacy)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendRecvNoCol
  (not_nextEventCollidesKeygen_init not_nextEventCollidesKeygen_recv_rejected
   not_nextEventCollidesKeygen_send_of_legacy_noMemo)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
  (checkNoExit0SendRecv not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv)

private def dummyRunEvent : RunEvent :=
  { party := "", cmd := .send ⟨"", 0⟩, input := [], coins := [], exit := none }

private def eescEv0Kg : RunEvent :=
  match traceKg with
  | [.run e, _, _, _] => e | _ => dummyRunEvent

private def eescEv1Kg : RunEvent :=
  match traceKg with
  | [_, .run e, _, _] => e | _ => dummyRunEvent

private def eescEv2Kg : RunEvent :=
  match traceKg with
  | [_, _, .run e, _] => e | _ => dummyRunEvent

private def eescEv3Kg : RunEvent :=
  match traceKg with
  | [_, _, _, .run e] => e | _ => dummyRunEvent

private theorem eescTraceKg_eq :
    traceKg = [.run eescEv0Kg, .run eescEv1Kg, .run eescEv2Kg, .run eescEv3Kg] := rfl

private def eescEv0Fast : RunEvent :=
  { party := "alice"
    cmd := .init ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ "bundle"
    input := bunFast
    coins := cliCoins0
    exit := some (0, []) }

private def eescEv1Fast : RunEvent :=
  { party := "alice"
    cmd := .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩
    input := ptB
    coins := cB
    exit := some (0, ev1OutFast) }

private def eescEv2Fast : RunEvent :=
  { party := "bob"
    cmd := .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩
    input := eescC2Msg
    coins := rngMsg39
    exit := some (1, []) }

private def eescEv3Fast : RunEvent :=
  { party := "bob"
    cmd := .send ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩
    input := ptB
    coins := eescC3Coins
    exit := some (0, eescC3Out) }

section FastEescEvents
set_option maxRecDepth 200000
attribute [local irreducible] Symbolic.BugInjection.hexBytes

private theorem eescEv0_eq_fast : ev0 = eescEv0Fast := by
  rw [ev0_eq_hb_evInit]
  unfold evInit eescEv0Fast
  rw [bunBytes_eq]
  rfl

private theorem eescEv1_eq_fast : ev1 = eescEv1Fast := by
  have h1 : ev1 =
      { party := "alice"
        cmd := .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩
        input := ev1.input
        coins := ev1.coins
        exit := ev1.exit } := rfl
  rw [h1, ev1_exit_eq_fast]
  unfold eescEv1Fast
  have hin : ev1.input = ptB := ptB_eq_hex.symm
  have hco : ev1.coins = cB := cB_eq_hex.symm
  rw [hin, hco]

private theorem rawC2Msg_eq_eescC2Msg : rawC2Msg = eescC2Msg := by
  have hstr : rawC2Msg = Symbolic.BugInjection.hexBytes (String.ofList eescC2Chars) := rfl
  rw [hstr, hexBytes_ofList]
  rfl

private theorem rawC3Coins_eq_eescC3Coins : rawC3Coins = eescC3Coins := by
  have hstr : rawC3Coins = Symbolic.BugInjection.hexBytes (String.ofList eescC3CoinsChars) := rfl
  rw [hstr, hexBytes_ofList]
  rfl

private theorem rawC3Out_eq_eescC3Out : rawC3Out = eescC3Out := by
  have hstr : rawC3Out = Symbolic.BugInjection.hexBytes (String.ofList eescC3OutChars) := rfl
  rw [hstr, hexBytes_ofList]
  rfl

private theorem eescEv2_eq_fast : ev2Rej = eescEv2Fast := by
  have h2 : ev2Rej =
      { party := "bob"
        cmd := .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩
        input := rawC2Msg
        coins := ev2Rej.coins
        exit := some (1, Symbolic.BugInjection.hexBytes "") } := rfl
  rw [h2, rawC2Msg_eq_eescC2Msg, ← nil_eq_hexBytes]
  have hco : ev2Rej.coins = rngMsg39 := rngMsg39_eq_hex.symm
  rw [hco]
  rfl

private theorem eescEv3_eq_fast : ev3BobSend = eescEv3Fast := by
  have h3 : ev3BobSend =
      { party := "bob"
        cmd := .send ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩
        input := ev3BobSend.input
        coins := rawC3Coins
        exit := some (0, rawC3Out) } := rfl
  rw [h3, rawC3Coins_eq_eescC3Coins, rawC3Out_eq_eescC3Out]
  have hin : ev3BobSend.input = ptB := ptB_eq_hex.symm
  rw [hin]
  rfl

end FastEescEvents

set_option maxRecDepth 200000 in
/-- Dual-list coin freshness for `Exit1EagerSessionCommitCli.keygenSetup` and
`Exit1EagerSessionCommitCli.traceKg`. -/
theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg := by
  decide +kernel

set_option maxRecDepth 400000 in
private theorem eesc_compat :
    checkKeygenCompatLegacy keygenSetup setup (filesOf eescKgFilesA) (filesOf eescKgFilesB) =
      true := by
  rfl_kernel

private theorem eesc_trace_eq_fast :
    trace = [.run eescEv0Fast, .run eescEv1Fast, .run eescEv2Fast, .run eescEv3Fast] := by
  have htr : trace = [.run ev0, .run ev1, .run ev2Rej, .run ev3BobSend] := trace_eq_evs
  rw [htr, eescEv0_eq_fast, eescEv1_eq_fast, eescEv2_eq_fast, eescEv3_eq_fast]

set_option maxRecDepth 400000 in
private theorem eesc_events_compat_full :
    checkEventsCompat keygenSetup setup traceKg trace = true := by
  rw [eesc_trace_eq_fast]
  rfl_kernel

set_option maxRecDepth 400000 in
private theorem eesc_events_compat_prefix3 :
    checkEventsCompat keygenSetup setup
      [.run eescEv0Kg, .run eescEv1Kg, .run eescEv2Kg]
      [.run ev0, .run ev1, .run ev2Rej] = true := by
  rw [eescEv0_eq_fast, eescEv1_eq_fast, eescEv2_eq_fast]
  rfl_kernel

/-- `Exit1EagerSessionCommitCli.traceKg` admits no valid symbolic explanation or collision excuse
under `cliCompShapeKeygen` for any ELF image `elf`, interpretation, and record state permitted by
`KeygenFitsPinned keygenSetup (filesOf eescKgFilesA) (filesOf eescKgFilesB) elf`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf eescKgFilesA) (filesOf eescKgFilesB) elf)
      traceKg := by
  intro interp r hfit
  obtain ⟨hwf, hks, hdirA, hdirB, hc, hreal⟩ := hfit
  refine ⟨hwf, fun _ _ hexpOrCol => ?_⟩
  rcases r with ⟨ks', kb⟩
  dsimp only at hwf hks hdirA hdirB hexpOrCol
  subst hks
  have hcompat' : KeygenCompatLegacy keygenSetup setup kb.rawDirA kb.rawDirB := by
    rw [hdirA, hdirB]; exact keygenCompatLegacy_of_check eesc_compat
  rcases hexpOrCol with ⟨gN, ssN, visN, hexp⟩ |
      ⟨evs₁, ev, evs₂, gN, ssN, visN, hsplit, hexp, hnext⟩
  · exact not_explainsKeygen_of_legacy hc hreal hcompat' eesc_events_compat_full
      (fun _ _ _ _ _ _ _ _ hex0 => not_explains_unpinned hex0)
      gN ssN visN hexp
  · rw [eescTraceKg_eq] at hsplit
    rcases list_eq_four_splits hsplit with
      ⟨rfl, hev, _⟩ | ⟨rfl, hev, _⟩ | ⟨rfl, hev, _⟩ | ⟨rfl, hev, _⟩
    · injection hev with hev'; subst hev'
      exact not_nextEventCollidesKeygen_init
        (rfl : eescEv0Kg.cmd = .init ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ "bundle") hnext
    · injection hev with hev'; subst hev'
      exact not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv hc hreal hwf
        (rfl : keygenSetup.nA = 0) (Or.inl (rfl : keygenSetup.nB = 0))
        (rfl : checkNoExit0SendRecv [.run eescEv0Kg] = true)
        (rfl : eescEv1Kg.cmd = .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩)
        (by decide : eescEv1Kg.input.length < 32)
        hexp hnext
    · injection hev with hev'; subst hev'
      exact not_nextEventCollidesKeygen_recv_rejected
        (rfl : eescEv2Kg.cmd = .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩)
        (fun out h => by cases h) hnext
    · injection hev with hev'; subst hev'
      refine not_nextEventCollidesKeygen_send_of_legacy_noMemo hc hreal hcompat'
        eesc_events_compat_prefix3
        (rfl : eescEv3Kg.cmd = .send ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩)
        (by decide : eescEv3Kg.input.length ≠ 32)
        (by decide : eescEv3Kg.input.length ≠ 64)
        hexp ?_ hnext
      intro interp' r0 S g0 ss0 vis0 hpinned _ hex0 hσ0 hmc
      have hex01 := explains_drop_rejected_recv hex0
      have hwf0 : ProtocolSetupWF r0 := hpinned.1.1.1
      set tr0 := runTrace r0 ss0
      have hrand : gamma' interp' S g0 (randTerm tr0.length 32) =
          { bytes := g0.σ tr0.length 32, shape := randTerm tr0.length 32,
            memo := [(randTerm tr0.length 32, randTerm tr0.length 32, g0.σ tr0.length 32)] } :=
        gamma'_randTerm_nz interp' S g0 (by decide)
      obtain ⟨x₁, hx₁, x₂, hx₂, hsh_ne, _, hpts₁, _, hbytes_eq⟩ := hmc
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hrand,
        List.mem_singleton] at hx₁
      subst hx₁
      have hx₁_pts : randTerm tr0.length 32 ∈
          plaintextTerms vis0 ++ [randTerm tr0.length 32] :=
        List.mem_append_right _ (List.mem_singleton.mpr rfl)
      obtain ⟨hx₂_not_pts, hinj₂, _⟩ := hpts₁ hx₁_pts
      have hx₂_not_excl : x₂.1 ∉ plaintextTerms vis0 :=
        fun hm => hx₂_not_pts (List.mem_append_left _ hm)
      rcases List.mem_append.mp hx₂ with hx₂_pfx | hx₂_new
      · obtain ⟨t, ht_mem, hx₂_mem⟩ := List.mem_flatMap.mp hx₂_pfx
        have hne9 : x₂.2.2.length ≠ 9 :=
          prefixTerms_memoInjNe9Excl_ev0_ev1_placed hpinned.1.2.1 ⟨hpinned.1.2.2, rfl, rfl⟩
            hwf0 hex01 t ht_mem x₂ hx₂_mem hinj₂ hx₂_not_excl
        have hlen9 : x₂.2.2.length = 9 := by
          rw [← hbytes_eq, hσ0]
          dsimp only
          decide
        exact hne9 hlen9
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hrand,
          List.mem_singleton] at hx₂_new
        subst hx₂_new
        exact hsh_ne rfl

end Symbolic.BugInjection.Disproofs.Impl.Exit1EagerSessionCommit.Nodes
