/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.KeygenShape
public import BugInjection.Mutants.Synthetic.Bug04.Witness
public import BugInjection.Proofs.Binary.KeepOpk.Files
import BugInjection.Proofs.Binary.KeepOpk.NodesHelper
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
import BugInjection.Proofs.Spec.SyntheticKeepOpk.NoFullExplains
import BugInjection.Proofs.Spec.SyntheticKeepOpk.RealSetup
import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.CleanGhost
import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.CleanPrefix
import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.CleanTrace
import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.CleanVis
import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.WitnessParse

/-!
Machine-free directory-opaque `keygen` specification premise (`spec_half_keygen`, `(S)`) and coin
freshness (`coinsFresh_keygen`) of the direct-ELF `SignalSessionSecure` disproof for the
`KeepOpkCli` witness `traceKg` under `synthetic-keep-opk`. The companion direct-ELF implementation
half lives in `NodesPlaced`.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 400000

namespace Symbolic.BugInjection.Disproofs.Impl.KeepOpk.Nodes

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (filesOf)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.PQXDH.Refinement (PreKeyFields parsePreKeyWire)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement (runTrace setupTrace)
open DY.Libsignal.Composed.Refinement.Cli (RealSpqrMatch realCliHooks)
open DY.Libsignal.Composed.Refinement.Keygen
  (ActiveBobBaseKeyMatchesKg CliEventKg CoinsFreshKeygen ExplainsKeygen activeBobBaseKeyKg
   keygenLrKyberSeed realOpaqueSem)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.KeepOpkCli (keygenSetup setup trace traceKg)
open Symbolic.BugInjection.Disproofs.Impl.KeepOpk.Files (koKgFilesA koKgFilesB)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (compRecordsReal)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (mhOpk)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.NoFullExplains (not_explains_full_real)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RealSetup (keepOpkCompFitsRealPinned)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.WitnessParse
  (w0 trace0 trace_eq_evs ev
   ev0InF ev0CoinsF ev0OutF ev1InF ev1CoinsF ev1OutF ev2InF ev2CoinsF ev2OutF
   ev3InF ev3CoinsF ev3OutF ev4InF ev4CoinsF ev4OutF ev5InF ev5CoinsF ev5OutF
   ev0In_eq ev0Coins_eq ev0Out_exit_eq ev1In_eq ev1Coins_eq ev1Out_exit_eq
   ev2In_eq ev2Coins_eq ev2Out_exit_eq ev3In_eq ev3Coins_eq ev3Out_exit_eq
   ev4In_eq ev4Coins_eq ev4Out_exit_eq ev5In_eq ev5Coins_eq ev5Out_exit_eq
   p2 p5 parse_ev2 parse_ev5)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanTrace
  (cleanCallSteps s0Clean s1Clean s2Clean s3Clean s4Clean ssClean trClean2 cleanPreKeyRep
   runTrace_ssClean_eqs)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanVis (visClean)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanGhost
  (r_facts_of_fit gClean not_kyberMismatchOn_2)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanPrefix
  (extract_clean_2 extract_clean_5)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (KeygenCompatLegacy bridgeSem patchInterpForKeygen
   checkEventsCompat checkKeygenCompatLegacy keygenCompatLegacy_of_check
   cliSetupMatchesRealPinned_of_keygen realSpqrMatch_bridgeSem)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
  (explainsKeygen_to_legacy not_explainsKeygen_of_legacy)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore (shiftGhost)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace
  (shiftStep shiftVisEntry shiftTraceRel_setup)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftStep (sim_steps)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftExplain
  (checkBobBaseKeyConsistent checkBobBaseKeyConsistent_prefix
   explainsKeygen_of_shift preKeyRep_mem_of_shift stepsShiftOk_of_matchesEventsAt)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol
  (shiftPreKeyRep shift_context_of_explains
   not_kyberMismatchOnKeygen_of_shift not_readCollisionKeygen_of_no_recv_steps
   not_readCollisionKeygen_of_recvSplits not_stepReadsCollision_bobStart_of_shift)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
  (noCollisionFromKg_clear noCollisionFromKg_init noCollisionFromKg_nil
   noCollisionFromKg_run noCollisionFromKg_send_of_legacy
   not_nextEventCollidesKeygen_prekey_start specHalfKeygen_of_noFull_and_noCol)
open Symbolic.BugInjection.Disproofs.Impl.KeepOpk.NodesHelper
  (not_memoCollisionOn_send_real stepsNetSafe_ssClean ssClean_clean_bool trClean2_mhOpk_at
   strictShiftSafe_and_macLenOk_cleanPreKeyRep_2 strictShiftSafe_and_macLenOk_cleanPreKeyRep_5
   not_bobStartCollidesKeygen_2 not_bobStartCollidesKeygen_5)

/-! ## 1. Coin Freshness & Fast-Trace Compatibility Certificates -/

/-- Dual-list coin freshness for `KeepOpkCli.keygenSetup` and `KeepOpkCli.traceKg`. -/
theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg := by
  decide +kernel

private theorem ko_compat :
    checkKeygenCompatLegacy keygenSetup setup (filesOf koKgFilesA) (filesOf koKgFilesB) = true := by
  rfl_kernel

private def kgDummy : RunEvent :=
  { party := "", cmd := .init ⟨"", 0⟩ "", input := [], coins := [], exit := none }

private def kgAt (i : Nat) : RunEvent :=
  match traceKg[i]? with
  | some (.run e) => e
  | _ => kgDummy

private abbrev kg0 : RunEvent := kgAt 0
private abbrev kg1 : RunEvent := kgAt 1
private abbrev kg2 : RunEvent := kgAt 2
private abbrev kg3 : RunEvent := kgAt 4
private abbrev kg4 : RunEvent := kgAt 5
private abbrev kg5 : RunEvent := kgAt 6

private theorem traceKg_eq :
    traceKg = [.run kg0, .run kg1, .run kg2, .clear "alice", .run kg3, .run kg4, .run kg5] :=
  rfl

private def traceFast : List CliEvent :=
  [.run ⟨"alice", .init ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ "bundle", ev0InF, ev0CoinsF, some (0, ev0OutF)⟩,
   .run ⟨"alice", .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩, ev1InF, ev1CoinsF, some (0, ev1OutF)⟩,
   .run ⟨"bob", .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩, ev2InF, ev2CoinsF, some (0, ev2OutF)⟩,
   .run ⟨"alice", .init ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ "bundle", ev3InF, ev3CoinsF, some (0, ev3OutF)⟩,
   .run ⟨"alice", .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩, ev4InF, ev4CoinsF, some (0, ev4OutF)⟩,
   .run ⟨"bob", .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩, ev5InF, ev5CoinsF, some (0, ev5OutF)⟩]

private theorem trace_eq_traceFast : trace = traceFast := by
  change trace0 = traceFast
  rw [trace_eq_evs]
  have h0 : ev 0 = ⟨"alice", .init ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ "bundle",
      ev0InF, ev0CoinsF, some (0, ev0OutF)⟩ := by
    cases h : ev 0
    have hi := ev0In_eq; have hc := ev0Coins_eq; have ho := ev0Out_exit_eq
    rw [h] at hi hc ho
    have hp : (ev 0).party = "alice" := rfl
    have hcmd : (ev 0).cmd = .init ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ "bundle" := rfl
    rw [h] at hp hcmd; dsimp only at hi hc ho hp hcmd; subst hp hcmd hi hc ho; rfl
  have h1 : ev 1 = ⟨"alice", .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩,
      ev1InF, ev1CoinsF, some (0, ev1OutF)⟩ := by
    cases h : ev 1
    have hi := ev1In_eq; have hc := ev1Coins_eq; have ho := ev1Out_exit_eq
    rw [h] at hi hc ho
    have hp : (ev 1).party = "alice" := rfl
    have hcmd : (ev 1).cmd = .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ := rfl
    rw [h] at hp hcmd; dsimp only at hi hc ho hp hcmd; subst hp hcmd hi hc ho; rfl
  have h2 : ev 2 = ⟨"bob", .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩,
      ev2InF, ev2CoinsF, some (0, ev2OutF)⟩ := by
    cases h : ev 2
    have hi := ev2In_eq; have hc := ev2Coins_eq; have ho := ev2Out_exit_eq
    rw [h] at hi hc ho
    have hp : (ev 2).party = "bob" := rfl
    have hcmd : (ev 2).cmd = .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩ := rfl
    rw [h] at hp hcmd; dsimp only at hi hc ho hp hcmd; subst hp hcmd hi hc ho; rfl
  have h3 : ev 3 = ⟨"alice", .init ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ "bundle",
      ev3InF, ev3CoinsF, some (0, ev3OutF)⟩ := by
    cases h : ev 3
    have hi := ev3In_eq; have hc := ev3Coins_eq; have ho := ev3Out_exit_eq
    rw [h] at hi hc ho
    have hp : (ev 3).party = "alice" := rfl
    have hcmd : (ev 3).cmd = .init ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ "bundle" := rfl
    rw [h] at hp hcmd; dsimp only at hi hc ho hp hcmd; subst hp hcmd hi hc ho; rfl
  have h4 : ev 4 = ⟨"alice", .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩,
      ev4InF, ev4CoinsF, some (0, ev4OutF)⟩ := by
    cases h : ev 4
    have hi := ev4In_eq; have hc := ev4Coins_eq; have ho := ev4Out_exit_eq
    rw [h] at hi hc ho
    have hp : (ev 4).party = "alice" := rfl
    have hcmd : (ev 4).cmd = .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ := rfl
    rw [h] at hp hcmd; dsimp only at hi hc ho hp hcmd; subst hp hcmd hi hc ho; rfl
  have h5 : ev 5 = ⟨"bob", .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩,
      ev5InF, ev5CoinsF, some (0, ev5OutF)⟩ := by
    cases h : ev 5
    have hi := ev5In_eq; have hc := ev5Coins_eq; have ho := ev5Out_exit_eq
    rw [h] at hi hc ho
    have hp : (ev 5).party = "bob" := rfl
    have hcmd : (ev 5).cmd = .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩ := rfl
    rw [h] at hp hcmd; dsimp only at hi hc ho hp hcmd; subst hp hcmd hi hc ho; rfl
  rw [h0, h1, h2, h3, h4, h5]; rfl

private theorem ko_events_compat_full_fast :
    checkEventsCompat keygenSetup setup traceKg traceFast = true := by rfl_kernel
private theorem ko_events_compat_1_fast :
    checkEventsCompat keygenSetup setup (traceKg.take 1) (traceFast.take 1) = true := by rfl_kernel
private theorem ko_events_compat_2_fast :
    checkEventsCompat keygenSetup setup (traceKg.take 2) (traceFast.take 2) = true := by rfl_kernel
private theorem ko_events_compat_5_fast :
    checkEventsCompat keygenSetup setup (traceKg.take 5) (traceFast.take 4) = true := by rfl_kernel
private theorem ko_events_compat_6_fast :
    checkEventsCompat keygenSetup setup (traceKg.take 6) (traceFast.take 5) = true := by rfl_kernel

private theorem ko_events_compat_full :
    checkEventsCompat keygenSetup setup traceKg trace = true := by
  rw [trace_eq_traceFast]; exact ko_events_compat_full_fast
private theorem ko_events_compat_1 :
    checkEventsCompat keygenSetup setup (traceKg.take 1) (trace.take 1) = true := by
  rw [trace_eq_traceFast]; exact ko_events_compat_1_fast
private theorem ko_events_compat_2 :
    checkEventsCompat keygenSetup setup (traceKg.take 2) (trace.take 2) = true := by
  rw [trace_eq_traceFast]; exact ko_events_compat_2_fast
private theorem ko_events_compat_5 :
    checkEventsCompat keygenSetup setup (traceKg.take 5) (trace.take 4) = true := by
  rw [trace_eq_traceFast]; exact ko_events_compat_5_fast
private theorem ko_events_compat_6 :
    checkEventsCompat keygenSetup setup (traceKg.take 6) (trace.take 5) = true := by
  rw [trace_eq_traceFast]; exact ko_events_compat_6_fast

private theorem ko_bobBk_full :
    checkBobBaseKeyConsistent keygenSetup traceKg = true := by rfl_kernel

private theorem ko_bobBk_2 :
    checkBobBaseKeyConsistent keygenSetup (traceKg.take 2) = true :=
  checkBobBaseKeyConsistent_prefix (evs₂ := traceKg.drop 2) (by simpa using ko_bobBk_full)

private theorem ko_bobBk_6 :
    checkBobBaseKeyConsistent keygenSetup (traceKg.take 6) = true :=
  checkBobBaseKeyConsistent_prefix (evs₂ := traceKg.drop 6) (by simpa using ko_bobBk_full)

/-! ## 2. Concrete Wire & Input Certificates for `kg1`, `kg2`, `kg4`, `kg5` -/

private theorem kg1_in_eq : kg1.input = (ev 1).input := by rw [ev1In_eq]; rfl_kernel
private theorem kg4_in_eq : kg4.input = (ev 4).input := by rw [ev4In_eq]; rfl_kernel

private theorem kg1_len_ne32 : kg1.input.length ≠ 32 := by decide +kernel
private theorem kg1_len_ne64 : kg1.input.length ≠ 64 := by decide +kernel
private theorem kg4_len_ne32 : kg4.input.length ≠ 32 := by decide +kernel
private theorem kg4_len_ne64 : kg4.input.length ≠ 64 := by decide +kernel

private theorem kg2_input_cons : kg2.input = 0x03#8 :: kg2.input.tail := by rfl_kernel
private theorem kg5_input_cons : kg5.input = 0x03#8 :: kg5.input.tail := by rfl_kernel

private theorem parse_kg2_isSome : (parsePreKeyWire kg2.input).isSome = true := by rfl_kernel
private def pKg2 : PreKeyFields := (parsePreKeyWire kg2.input).get parse_kg2_isSome
private theorem parse_kg2 : parsePreKeyWire kg2.input = some pKg2 :=
  (Option.some_get parse_kg2_isSome).symm

private theorem parse_kg5_isSome : (parsePreKeyWire kg5.input).isSome = true := by rfl_kernel
private def pKg5 : PreKeyFields := (parsePreKeyWire kg5.input).get parse_kg5_isSome
private theorem parse_kg5 : parsePreKeyWire kg5.input = some pKg5 :=
  (Option.some_get parse_kg5_isSome).symm

private theorem pKg2_baseKey_eq : pKg2.baseKey = p2.baseKey := by rfl_kernel
private theorem pKg2_kyberCt_eq : pKg2.kyberCiphertext = p2.kyberCiphertext := by rfl_kernel
private theorem pKg2_message_eq : pKg2.message = p2.message := by rfl_kernel
private theorem pKg2_version_eq : pKg2.version = p2.version := by rfl_kernel
private theorem pKg2_idKey_eq : pKg2.identityKey = p2.identityKey := by rfl_kernel
private theorem pKg2_inner_eq : pKg2.inner = p2.inner := by rfl_kernel
private theorem pKg2_spkId_eq : pKg2.signedPreKeyId = 1#32 := by rfl_kernel
private theorem pKg2_kpkId_eq : pKg2.kyberPreKeyId = some 1#32 := by rfl_kernel
private theorem pKg2_opkId_eq : pKg2.preKeyId = some 1#32 := by rfl_kernel
private theorem p2_opkId_eq : p2.preKeyId = some w0.opkId := by rfl_kernel

private theorem pKg5_baseKey_eq : pKg5.baseKey = p5.baseKey := by rfl_kernel
private theorem pKg5_kyberCt_eq : pKg5.kyberCiphertext = p5.kyberCiphertext := by rfl_kernel
private theorem pKg5_message_eq : pKg5.message = p5.message := by rfl_kernel
private theorem pKg5_version_eq : pKg5.version = p5.version := by rfl_kernel
private theorem pKg5_idKey_eq : pKg5.identityKey = p5.identityKey := by rfl_kernel
private theorem pKg5_inner_eq : pKg5.inner = p5.inner := by rfl_kernel
private theorem pKg5_spkId_eq : pKg5.signedPreKeyId = 1#32 := by rfl_kernel
private theorem pKg5_kpkId_eq : pKg5.kyberPreKeyId = some 1#32 := by rfl_kernel
private theorem pKg5_opkId_eq : pKg5.preKeyId = some 1#32 := by rfl_kernel
private theorem p5_opkId_eq : p5.preKeyId = some w0.opkId := by rfl_kernel

private theorem activeBobBaseKey_take2 :
    activeBobBaseKeyKg keygenSetup (traceKg.take 2) = none := by rfl_kernel

private theorem not_activeBobBaseKey_2 :
    ¬ ActiveBobBaseKeyMatchesKg (activeBobBaseKeyKg keygenSetup (traceKg.take 2)) pKg2 := by
  rintro ⟨h, _⟩
  rw [activeBobBaseKey_take2] at h
  cases h

private theorem activeBobBaseKey_take6_ne :
    (activeBobBaseKeyKg keygenSetup (traceKg.take 6) == some (pKg5.baseKey.take 33)) = false := by
  rfl_kernel

private theorem not_activeBobBaseKey_5 :
    ¬ ActiveBobBaseKeyMatchesKg (activeBobBaseKeyKg keygenSetup (traceKg.take 6)) pKg5 := by
  rintro ⟨h, _⟩
  have h1 := activeBobBaseKey_take6_ne
  rw [h, beq_self_eq_true] at h1
  cases h1

private theorem traceKg_take6_recv_eq {evs₁ evs₂ : List CliEventKg} {e : RunEvent}
    (hsplit : traceKg.take 6 = evs₁ ++ .run e :: evs₂)
    (hcmd : ∃ peer, e.cmd = .recv peer) :
    e = kg2 := by
  have hlen : evs₁.length < 6 := by
    have h := congrArg List.length hsplit
    simp only [traceKg_eq, List.take, List.length_cons, List.length_nil, List.length_append] at h
    omega
  have hget : (traceKg.take 6)[evs₁.length]? = some (.run e) := by
    rw [hsplit, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  obtain ⟨peer, hpeer⟩ := hcmd
  match hm : evs₁.length with
  | 0 | 1 | 4 | 5 =>
    rw [hm, traceKg_eq] at hget
    injection hget with hrun; injection hrun with he; subst he; cases hpeer
  | 3 =>
    rw [hm, traceKg_eq] at hget; cases hget
  | 2 =>
    rw [hm, traceKg_eq] at hget
    injection hget with hrun; injection hrun with he; exact he.symm
  | n + 6 => omega

/-! ## 3. Top-Level `spec_half_keygen` Theorem -/

attribute [local irreducible] koKgFilesA koKgFilesB

/-- `KeepOpkCli.traceKg` admits no valid symbolic explanation or collision excuse under
`cliCompShapeKeygen` for any ELF image `elf`, interpretation, and record state permitted by
`KeygenFitsPinned keygenSetup (filesOf koKgFilesA) (filesOf koKgFilesB) elf`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf koKgFilesA) (filesOf koKgFilesB) elf)
      traceKg := by
  refine specHalfKeygen_of_noFull_and_noCol (fun _ _ hf => hf.1) ?_ ?_
  · -- Full-trace refutation via `ForwardProj.not_explainsKeygen_of_legacy`
    intro interp r hfit
    rcases r with ⟨ks, kb⟩
    obtain ⟨_, hks, hdirA, hdirB, hc, hreal⟩ := hfit
    dsimp only at hks hdirA hdirB; subst hks
    have hcompat : KeygenCompatLegacy keygenSetup setup kb.rawDirA kb.rawDirB := by
      rw [hdirA, hdirB]; exact keygenCompatLegacy_of_check ko_compat
    exact not_explainsKeygen_of_legacy hc hreal hcompat ko_events_compat_full
      (fun interp' r0 S g ss vis hfit0 _ => not_explains_full_real hfit0.1 g ss vis)
  · -- Step-by-step `NoCollisionFromKg` chain over all 7 events of `traceKg`
    intro interp r hfit
    rcases r with ⟨ks, kb⟩
    obtain ⟨hKwf, hks, hdirA, hdirB, hc, hreal⟩ := hfit
    dsimp only at hKwf hks hdirA hdirB; subst hks
    have hcompat : KeygenCompatLegacy keygenSetup setup kb.rawDirA kb.rawDirB := by
      rw [hdirA, hdirB]; exact keygenCompatLegacy_of_check ko_compat
    set interp' := patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB)
    let r0 := compRecordsReal interp' w0
    let S0 := bridgeSem interp keygenSetup
    have hfit0 : keepOpkCompFitsRealPinned (interp', realCliHooks) r0 :=
      cliSetupMatchesRealPinned_of_keygen hc hreal hcompat
    have hSpqr0 : RealSpqrMatch S0 := realSpqrMatch_bridgeSem interp keygenSetup
    have hf := r_facts_of_fit hfit0
    have hNe : r0.alice ≠ r0.bob := by rw [hf.alice_eq, hf.bob_eq]; decide
    rw [traceKg_eq]
    -- Event 0 (`kg0`: Alice `.init`)
    refine noCollisionFromKg_init rfl ?_
    -- Event 1 (`kg1`: Alice `.send`, 2-byte plaintext `"m1"`)
    refine noCollisionFromKg_send_of_legacy (evs₁0 := trace.take 1) hc hreal hcompat
      ko_events_compat_1 rfl kg1_len_ne32 kg1_len_ne64
      (fun interp₁ r₁ S₁ g₁ ss₁ vis₁ hfit₁ hSpqr₁ hex₁ hσ₁ =>
        not_memoCollisionOn_send_real (evs₁ := trace.take 1) (ev := ev 1) (evs₂ := trace.drop 2)
          rfl ⟨_, rfl⟩ interp₁ r₁ S₁ g₁ ss₁ vis₁ hfit₁ hSpqr₁ hex₁ (hσ₁.trans kg1_in_eq)) ?_
    -- Event 2 (`kg2`: Bob fresh PreKey `.recv`)
    refine noCollisionFromKg_run (fun g ss vis hex => ?_) ?_
    · have hex2 : ExplainsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair keygenSetup kb
          (realOpaqueSem interp) g ss vis (traceKg.take 2) := hex
      obtain ⟨_, hp⟩ := explainsKeygen_to_legacy hc hreal hcompat ko_events_compat_2 hex2
      obtain ⟨cls, hv, hexClean2, hrep0_2, hm0⟩ := extract_clean_2 hfit0 hSpqr0 hp.hExp0
      have hexKg2 := explainsKeygen_of_shift hc hreal hKwf hex2.1 hcompat ko_events_compat_2
        ko_bobBk_2 (stepsNetSafe_ssClean cls 2) hexClean2
      obtain ⟨hr2, _, _, _, _, _⟩ :=
        shift_context_of_explains hcompat (ssClean_clean_bool cls 2) (stepsNetSafe_ssClean cls 2)
          hexClean2
      have hstr2 := strictShiftSafe_and_macLenOk_cleanPreKeyRep_2 cls
      have hNoRead2 := not_readCollisionKeygen_of_no_recv_steps
        (interp := interp) (kemKeyGen := CryptoGames.MLKEM.kyber1024KeyPair) (ks := keygenSetup)
        (S := realOpaqueSem interp) (g := shiftGhost keygenSetup 26 18 (gClean r0 cls))
        (L₀ := 26) (Δ := 18) (ss0 := ssClean cls 2) (evsKg := traceKg.take 2)
        (by intro s hs; simp only [ssClean, cleanCallSteps, List.take, List.mem_cons,
              List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl <;> rfl)
      have hRepKg2 : shiftPreKeyRep 26 18 (cleanPreKeyRep cls 2) ∈
          DY.Libsignal.Composed.Refinement.Keygen.preKeyRepresentationsOnKeygen interp keygenSetup
            (realOpaqueSem interp) (shiftGhost keygenSetup 26 18 (gClean r0 cls))
            (DY.Libsignal.Composed.Refinement.Keygen.runTraceN keygenSetup
              ((ssClean cls 2).map (shiftStep 26 18)))
            (0x03#8 :: kg2.input.tail) := by
        rw [← kg2_input_cons]
        refine preKeyRep_mem_of_shift hc hcompat hexClean2.1 hr2
          hstr2.2.1 hstr2.2.2.1 hstr2.2.2.2.1 hstr2.2.2.2.2 ?_ hrep0_2
        intro p0 hp0 _
        rw [parse_ev2] at hp0; injection hp0 with h; subst h
        exact ⟨pKg2, parse_kg2, pKg2_baseKey_eq, pKg2_kyberCt_eq, pKg2_message_eq,
          pKg2_version_eq, pKg2_idKey_eq, pKg2_inner_eq, pKg2_spkId_eq, pKg2_kpkId_eq,
          Or.inr ⟨rfl, pKg2_opkId_eq, p2_opkId_eq⟩⟩
      exact not_nextEventCollidesKeygen_prekey_start rfl kg2_input_cons
        (by decide) (kg2_input_cons ▸ parse_kg2) not_activeBobBaseKey_2
        hexKg2 hNoRead2 hRepKg2
        (not_bobStartCollidesKeygen_2 hc hreal hex2.1 hcompat hv hexClean2 hm0
          pKg2_kpkId_eq pKg2_opkId_eq (congrArg (List.take 33) pKg2_baseKey_eq)
          pKg2_kyberCt_eq pKg2_inner_eq)
    -- Event 3 (`.clear "alice"`)
    refine noCollisionFromKg_clear ?_
    -- Event 4 (`kg3`: Alice `.init`)
    refine noCollisionFromKg_init rfl ?_
    -- Event 5 (`kg4`: Alice `.send`, 2-byte plaintext `"m2"`)
    refine noCollisionFromKg_send_of_legacy (evs₁0 := trace.take 4) hc hreal hcompat
      ko_events_compat_5 rfl kg4_len_ne32 kg4_len_ne64
      (fun interp₁ r₁ S₁ g₁ ss₁ vis₁ hfit₁ hSpqr₁ hex₁ hσ₁ =>
        not_memoCollisionOn_send_real (evs₁ := trace.take 4) (ev := ev 4) (evs₂ := trace.drop 5)
          rfl ⟨_, rfl⟩ interp₁ r₁ S₁ g₁ ss₁ vis₁ hfit₁ hSpqr₁ hex₁ (hσ₁.trans kg4_in_eq)) ?_
    -- Event 6 (`kg5`: Bob fresh PreKey `.recv`)
    refine noCollisionFromKg_run (fun g ss vis hex => ?_) ?_
    · have hex6 : ExplainsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair keygenSetup kb
          (realOpaqueSem interp) g ss vis (traceKg.take 6) := hex
      obtain ⟨_, hp⟩ := explainsKeygen_to_legacy hc hreal hcompat ko_events_compat_6 hex6
      obtain ⟨cls, hv, hexClean5, hrep0_5, hm0, hm1⟩ := extract_clean_5 hfit0 hSpqr0 hp.hExp0
      have hexKg6 := explainsKeygen_of_shift hc hreal hKwf hex6.1 hcompat ko_events_compat_6
        ko_bobBk_6 (stepsNetSafe_ssClean cls 5) hexClean5
      obtain ⟨hr5, _, _, _, _, _⟩ :=
        shift_context_of_explains hcompat (ssClean_clean_bool cls 5) (stepsNetSafe_ssClean cls 5)
          hexClean5
      have hstr2 := strictShiftSafe_and_macLenOk_cleanPreKeyRep_2 cls
      have hstr5 := strictShiftSafe_and_macLenOk_cleanPreKeyRep_5 cls
      -- `¬ ReadCollisionKeygen` at `m = 5`: only split is `([s0Clean, s1Clean cls], s2Clean, ...)`
      have hNoRead5 :
          ¬ DY.Libsignal.Composed.Refinement.Keygen.ReadCollisionKeygen interp
              CryptoGames.MLKEM.kyber1024KeyPair keygenSetup (realOpaqueSem interp)
              (shiftGhost keygenSetup 26 18 (gClean r0 cls))
              ((ssClean cls 5).map (shiftStep 26 18)) (traceKg.take 6) := by
        refine not_readCollisionKeygen_of_recvSplits ?_
        intro p hp evs₁ ev' evs₂ vis₁N out hevs hcmd _ _ _
        have hp_eq : p = (ssClean cls 2, s2Clean, [s3Clean, s4Clean cls]) := by
          change p ∈ [([s0Clean, s1Clean cls], s2Clean, [s3Clean, s4Clean cls])] at hp
          exact List.mem_singleton.mp hp
        subst hp_eq
        have hev_eq : ev' = kg2 := traceKg_take6_recv_eq hevs hcmd
        subst hev_eq
        have hwf5 := hexClean5.2.2.1.2.2.1
        have hsh5 := stepsShiftOk_of_matchesEventsAt hexClean5.2.2.2
        have hwf2 : DY.Libsignal.Composed.Refinement.StepsWF (ssClean cls 2) (setupTrace r0) :=
          ⟨hwf5.1, hwf5.2.1, hwf5.2.2.1, hwf5.2.2.2.1, trivial⟩
        have hsh2 : BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftStep.StepsShiftOk
            (ssClean cls 2) (setupTrace r0) :=
          ⟨hsh5.1, hsh5.2.1, hsh5.2.2.1, hsh5.2.2.2.1, trivial⟩
        have hr2 := (sim_steps (ssClean cls 2)
          (shiftTraceRel_setup keygenSetup r0 hcompat.1 hcompat.2.1 hNe
            hcompat.2.2.2.2.1 hcompat.2.2.2.2.2.1) hwf2 hsh2).2
        have htr2_eq :
            DY.Libsignal.Composed.Refinement.runSteps (ssClean cls 2) (setupTrace r0) =
            trClean2 cls :=
          (runTrace_ssClean_eqs cls hf.alice_eq hf.bob_eq hf.withOpk_eq).2.2.1
        obtain ⟨hmk_ek, hmk_ct, hmk_msg⟩ := trClean2_mhOpk_at cls
        exact not_stepReadsCollision_bobStart_of_shift hr2 parse_kg2
          (by rw [htr2_eq]; exact hmk_ek)
          (by rw [htr2_eq]; exact hmk_ct)
          (by rw [htr2_eq]; exact hmk_msg)
          (not_kyberMismatchOnKeygen_of_shift hc hreal hex6.1 hcompat hexClean5.1
            pKg2_kpkId_eq pKg2_kyberCt_eq hstr2.1 hstr2.2.2.1 (not_kyberMismatchOn_2 p2 hfit0))
      have hRepKg5 : shiftPreKeyRep 26 18 (cleanPreKeyRep cls 5) ∈
          DY.Libsignal.Composed.Refinement.Keygen.preKeyRepresentationsOnKeygen interp keygenSetup
            (realOpaqueSem interp) (shiftGhost keygenSetup 26 18 (gClean r0 cls))
            (DY.Libsignal.Composed.Refinement.Keygen.runTraceN keygenSetup
              ((ssClean cls 5).map (shiftStep 26 18)))
            (0x03#8 :: kg5.input.tail) := by
        rw [← kg5_input_cons]
        refine preKeyRep_mem_of_shift hc hcompat hexClean5.1 hr5
          hstr5.2.1 hstr5.2.2.1 hstr5.2.2.2.1 hstr5.2.2.2.2 ?_ hrep0_5
        intro p0 hp0 _
        rw [parse_ev5] at hp0; injection hp0 with h; subst h
        exact ⟨pKg5, parse_kg5, pKg5_baseKey_eq, pKg5_kyberCt_eq, pKg5_message_eq,
          pKg5_version_eq, pKg5_idKey_eq, pKg5_inner_eq, pKg5_spkId_eq, pKg5_kpkId_eq,
          Or.inr ⟨rfl, pKg5_opkId_eq, p5_opkId_eq⟩⟩
      exact not_nextEventCollidesKeygen_prekey_start rfl kg5_input_cons
        (by decide) (kg5_input_cons ▸ parse_kg5) not_activeBobBaseKey_5
        hexKg6 hNoRead5 hRepKg5
        (not_bobStartCollidesKeygen_5 hc hreal hex6.1 hcompat hv hexClean5 hm0 hm1
          pKg5_kpkId_eq pKg5_opkId_eq (congrArg (List.take 33) pKg5_baseKey_eq)
          pKg5_kyberCt_eq pKg5_inner_eq)
    exact noCollisionFromKg_nil

end Symbolic.BugInjection.Disproofs.Impl.KeepOpk.Nodes
