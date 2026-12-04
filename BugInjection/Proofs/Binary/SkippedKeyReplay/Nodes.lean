/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.KeygenShape
public import BugInjection.Mutants.Synthetic.Bug15.Witness
public import BugInjection.Proofs.Binary.SkippedKeyReplay.Files
import BugInjection.Proofs.Binary.SkippedKeyReplay.NodesHelper
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealNoFullExplains
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealStep2
import DyLeanLemmas.DY.Trace.Basic

/-!
Machine-free directory-opaque `keygen` specification premise (`spec_half_keygen`, `(S)`) and coin
freshness (`coinsFresh_keygen`) of the direct-ELF `SignalSessionSecure` disproof for the
`SkippedKeyReplayCli` witness `traceKg` under `synthetic-skipped-key-replay`. The companion
direct-ELF implementation half lives in `NodesPlaced`.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.Nodes

open scoped LibsignalBinary.Proofs.Common.RflKernel
open scoped DY.Libsignal.Composed
open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (filesOf)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.PQXDH.Refinement (PreKeyFields parsePreKeyWire wirePrekeyTag)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement
  (Step honestSaltsOf plaintextTerms runTrace storedStates)
open DY.Libsignal.Composed.Refinement.Keygen
  (ActiveBobBaseKeyMatchesKg CliEventKg CoinsFreshKeygen activeBobBaseKeyKg realOpaqueSem)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.SkippedKeyReplayCli
  (keygenSetup setup trace traceKg)
open Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.Files (skrKgFilesA skrKgFilesB)
open Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.NodesHelper
  (dhFlipKeysOk5_newTerms_c1 dhFlipKeysOk5_newTerms_ev3 dhFlipKeysOk5_proxyRoots_a
   dhFlipKeysOk5_proxyRoots_all_of_not_le dhFlipKeysOk5_pts_clean dhFlipKeysOk5_sends_clean
   dhFlipKeysOk6_of_5 dhFlipKeysOk6_proxyRoots_all dhKeysDisjoint_c1_real_of_le
   dhKeysDisjoint_c1_real_of_not_le dhKeysDisjoint_ev3_real extraLeavesDisjoint_c1_real
   extraLeavesDisjoint_ev3_real noPostPqSt_tr3Clean noPostPqSt_tr4Clean noPostPqSt_tr5Clean
   not_memoCollisionOn_ev2_real rk_inj_c1_real shiftTermOk_ct shiftTermOk_ek shiftTermOk_m1
   shiftTermOk_m2 shiftTermOk_newTerms_c1 shiftTermOk_newTerms_ev3 shiftTermOk_proxyRoots_all
   shiftTermOk_pts_clean shiftTermOk_sends_clean tr3Clean_net_25_26_44)
open Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay hiding setup
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (checkEventsCompat checkEventsCompatAt checkKeygenCompatLegacy
   cliSetupMatchesRealPinned_of_keygen keygenCompatLegacy_of_check realSpqrMatch_bridgeSem)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
  (explainsKeygen_to_legacy not_explainsKeygen_of_legacy)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
  (not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
  (noCollisionFromKg_init noCollisionFromKg_nil noCollisionFromKg_run
   noCollisionFromKg_send_of_legacy not_nextEventCollidesKeygen_prekey_promoted_of_accepts
   not_nextEventCollidesKeygen_prekey_promoted_of_noFullExplains
   not_nextEventCollidesKeygen_prekey_start specHalfKeygen_of_noFull_and_noCol)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftExplain
  (checkBobBaseKeyConsistent explainsKeygen_of_shift matchesEventsKeygen_vis_unique
   modelAccepts_of_step_shift preKeyRep_mem_of_shift recvRep_mem_of_shift)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol
  (isRecvReadStep not_kyberMismatchOnKeygen_of_shift not_readCollisionKeygen_of_no_recv_steps
   not_readCollisionKeygen_of_recvSplits not_reselectCollisionOnKeygen_of_shift_rk_inj
   not_stepReadsCollision_bobStart_of_shift not_stepReadsCollision_decryptSkipped_of_shift
   recvSplits shiftPreKeyRep shift_context_of_explains stepsClean_of_bool)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
  (not_bobStartCollidesOrImplicitRejectsOnKeygen_of_shift_noOrd
   not_recvCollisionOnKeygen_of_shift_noOrd)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
  (StepsNetSafe macLenOk_computeMac)

private def dummyEv : RunEvent :=
  { party := "", cmd := .recv ⟨"", 0⟩, input := [], coins := [], exit := none }

private def ev0Kg : RunEvent := match traceKg with | .run e :: _ => e | _ => dummyEv
private def ev1Kg : RunEvent := match traceKg with | _ :: .run e :: _ => e | _ => dummyEv
private def ev2Kg : RunEvent := match traceKg with | _ :: _ :: .run e :: _ => e | _ => dummyEv
private def ev3Kg : RunEvent := match traceKg with | _ :: _ :: _ :: .run e :: _ => e | _ => dummyEv
private def ev4Kg : RunEvent := match traceKg with | _ :: _ :: _ :: _ :: .run e :: _ => e | _ => dummyEv
private def ev5Kg : RunEvent := match traceKg with | _ :: _ :: _ :: _ :: _ :: .run e :: _ => e | _ => dummyEv

private theorem traceKg_eq :
    traceKg = [.run ev0Kg, .run ev1Kg, .run ev2Kg, .run ev3Kg, .run ev4Kg, .run ev5Kg] := rfl

set_option maxRecDepth 200000 in
/-- Dual-list coin freshness for `SkippedKeyReplayCli.keygenSetup` and `traceKg`. -/
theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg := by
  decide +kernel

set_option maxRecDepth 400000 in
private theorem skr_compat :
    checkKeygenCompatLegacy keygenSetup setup (filesOf skrKgFilesA) (filesOf skrKgFilesB) = true := by
  rfl_kernel

private theorem ev0_fast :
    ev0 = {
      party := ev0.party, cmd := ev0.cmd,
      input := ev0InFast, coins := ev0CoinsLit, exit := ev0.exit } := by
  rw [← ev0_input_eq_fast, ← ev0_coins_eq_lit]

private theorem ev1_fast :
    ev1 = {
      party := ev1.party, cmd := ev1.cmd,
      input := ev1.input, coins := ev1.coins, exit := some (0, c1Fast) } := by
  rw [← ev1_exit_eq_fast]

private theorem ev2_fast :
    ev2 = {
      party := ev2.party, cmd := ev2.cmd,
      input := ev2.input, coins := ev2.coins, exit := some (0, c2Fast) } := by
  rw [← ev2_exit_eq_fast]

private theorem ev3_fast :
    ev3 = {
      party := ev3.party, cmd := ev3.cmd,
      input := c2Fast, coins := ev3.coins, exit := ev3.exit } := by
  rw [← ev3_input_eq_fast]

private theorem ev4_fast :
    ev4 = {
      party := ev4.party, cmd := ev4.cmd,
      input := c1Fast, coins := ev4.coins, exit := ev4.exit } := by
  rw [← ev4_input_eq_fast]

private theorem ev5_fast :
    ev5 = {
      party := ev5.party, cmd := ev5.cmd,
      input := c1Fast, coins := ev5.coins, exit := ev5.exit } := by
  rw [← ev4_input_eq_fast, ev4_input_eq_ev5_input]

set_option maxRecDepth 400000 in
private theorem skr_events_compat_full :
    checkEventsCompat keygenSetup setup
      [.run ev0Kg, .run ev1Kg, .run ev2Kg, .run ev3Kg, .run ev4Kg, .run ev5Kg]
      [.run ev0, .run ev1, .run ev2, .run ev3, .run ev4, .run ev5] = true := by
  rw [ev0_fast, ev1_fast, ev2_fast, ev3_fast, ev4_fast, ev5_fast]
  rfl_kernel

private theorem skr_events_compat_2 :
    checkEventsCompat keygenSetup setup [.run ev0Kg, .run ev1Kg] [.run ev0, .run ev1] = true := by
  have h := skr_events_compat_full
  simp only [checkEventsCompat, checkEventsCompatAt, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, h.2.1, trivial⟩

private theorem skr_events_compat_3 :
    checkEventsCompat keygenSetup setup
      [.run ev0Kg, .run ev1Kg, .run ev2Kg] [.run ev0, .run ev1, .run ev2] = true := by
  have h := skr_events_compat_full
  simp only [checkEventsCompat, checkEventsCompatAt, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, trivial⟩

private theorem skr_events_compat_4 :
    checkEventsCompat keygenSetup setup
      [.run ev0Kg, .run ev1Kg, .run ev2Kg, .run ev3Kg]
      [.run ev0, .run ev1, .run ev2, .run ev3] = true := by
  have h := skr_events_compat_full
  simp only [checkEventsCompat, checkEventsCompatAt, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, trivial⟩

private theorem skr_events_compat_5 :
    checkEventsCompat keygenSetup setup
      [.run ev0Kg, .run ev1Kg, .run ev2Kg, .run ev3Kg, .run ev4Kg]
      [.run ev0, .run ev1, .run ev2, .run ev3, .run ev4] = true := by
  have h := skr_events_compat_full
  simp only [checkEventsCompat, checkEventsCompatAt, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, trivial⟩

/-! ## PreKey Parsing & Structural Prefix Checks -/

private theorem ev3Kg_inp_cons : ev3Kg.input = wirePrekeyTag :: ev3Kg.input.tail := by rfl_kernel
private theorem ev4Kg_inp_cons : ev4Kg.input = wirePrekeyTag :: ev4Kg.input.tail := by rfl_kernel
private theorem ev5Kg_inp_eq_ev4Kg : ev5Kg.input = ev4Kg.input := by rfl_kernel

private theorem ev3Kg_parses : (parsePreKeyWire (wirePrekeyTag :: ev3Kg.input.tail)).isSome = true := by
  rfl_kernel
private def p_c2Kg : PreKeyFields := (parsePreKeyWire (wirePrekeyTag :: ev3Kg.input.tail)).get ev3Kg_parses
private theorem parse_ev3Kg_cons : parsePreKeyWire (wirePrekeyTag :: ev3Kg.input.tail) = some p_c2Kg :=
  (Option.some_get ev3Kg_parses).symm

private theorem ev4Kg_parses : (parsePreKeyWire (wirePrekeyTag :: ev4Kg.input.tail)).isSome = true := by
  rfl_kernel
private def p_c1Kg : PreKeyFields := (parsePreKeyWire (wirePrekeyTag :: ev4Kg.input.tail)).get ev4Kg_parses
private theorem parse_ev4Kg_cons : parsePreKeyWire (wirePrekeyTag :: ev4Kg.input.tail) = some p_c1Kg :=
  (Option.some_get ev4Kg_parses).symm

private theorem p_c2Kg_compat_facts :
    p_c2Kg.baseKey = p_c2.baseKey ∧
    p_c2Kg.kyberCiphertext = p_c2.kyberCiphertext ∧
    p_c2Kg.message = p_c2.message ∧
    p_c2Kg.version = p_c2.version ∧
    p_c2Kg.identityKey = p_c2.identityKey ∧
    p_c2Kg.inner = p_c2.inner ∧
    p_c2Kg.signedPreKeyId = 1#32 ∧
    p_c2Kg.kyberPreKeyId = some 1#32 ∧
    p_c2Kg.preKeyId = none :=
  ⟨by rfl_kernel, by rfl_kernel, by rfl_kernel, by rfl_kernel, by rfl_kernel,
   by rfl_kernel, by rfl_kernel, by rfl_kernel, by rfl_kernel⟩

private theorem p_c1Kg_msg_eq : p_c1Kg.message = p_c1.message := by rfl_kernel

private theorem skr_bobBk_3 :
    checkBobBaseKeyConsistent keygenSetup [.run ev0Kg, .run ev1Kg, .run ev2Kg] = true := by
  rfl_kernel

private theorem skr_bobBk_4 :
    checkBobBaseKeyConsistent keygenSetup [.run ev0Kg, .run ev1Kg, .run ev2Kg, .run ev3Kg] = true := by
  rfl_kernel

private theorem skr_bobBk_5 :
    checkBobBaseKeyConsistent keygenSetup
      [.run ev0Kg, .run ev1Kg, .run ev2Kg, .run ev3Kg, .run ev4Kg] = true := by
  rfl_kernel

private theorem skr_notAct_3_bool :
    (activeBobBaseKeyKg keygenSetup [.run ev0Kg, .run ev1Kg, .run ev2Kg] ==
      some (p_c2Kg.baseKey.take 33)) = false := by
  rfl_kernel

private theorem skr_notAct_3 :
    ¬ ActiveBobBaseKeyMatchesKg
        (activeBobBaseKeyKg keygenSetup [.run ev0Kg, .run ev1Kg, .run ev2Kg]) p_c2Kg := by
  intro ⟨heq, _⟩
  have h := skr_notAct_3_bool
  rw [heq, beq_self_eq_true] at h
  cases h

private theorem skr_act_4_bool :
    (activeBobBaseKeyKg keygenSetup [.run ev0Kg, .run ev1Kg, .run ev2Kg, .run ev3Kg] ==
      some (p_c1Kg.baseKey.take 33)) = true := by
  rfl_kernel

private theorem skr_act_5_bool :
    (activeBobBaseKeyKg keygenSetup
      [.run ev0Kg, .run ev1Kg, .run ev2Kg, .run ev3Kg, .run ev4Kg] ==
      some (p_c1Kg.baseKey.take 33)) = true := by
  rfl_kernel

private theorem p_c1Kg_ver : p_c1Kg.version = 4 := by rfl_kernel

private theorem skr_act_4 :
    ActiveBobBaseKeyMatchesKg
      (activeBobBaseKeyKg keygenSetup [.run ev0Kg, .run ev1Kg, .run ev2Kg, .run ev3Kg]) p_c1Kg :=
  ⟨beq_iff_eq.mp skr_act_4_bool, p_c1Kg_ver⟩

private theorem skr_act_5 :
    ActiveBobBaseKeyMatchesKg
      (activeBobBaseKeyKg keygenSetup [.run ev0Kg, .run ev1Kg, .run ev2Kg, .run ev3Kg, .run ev4Kg])
      p_c1Kg :=
  ⟨beq_iff_eq.mp skr_act_5_bool, p_c1Kg_ver⟩

private theorem ev2Kg_inp_eq : ev2Kg.input = ev2.input := by decide +kernel
private theorem ev2Kg_len32 : ev2Kg.input.length ≠ 32 := by decide +kernel
private theorem ev2Kg_len64 : ev2Kg.input.length ≠ 64 := by decide +kernel

private theorem ss3Clean_clean : ∀ s ∈ ss3Clean 64 64,
    BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe.IsCleanShiftStep s :=
  stepsClean_of_bool (by decide)

private theorem ss4Clean_clean : ∀ s ∈ ss4Clean 64 64,
    BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe.IsCleanShiftStep s :=
  stepsClean_of_bool (by decide)

private theorem ss5Clean_clean : ∀ s ∈ ss5Clean 64 64,
    BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe.IsCleanShiftStep s :=
  stepsClean_of_bool (by decide)

private theorem ss3Clean_netSafe : StepsNetSafe (ss3Clean 64 64) := by
  intro s hs msg hm
  simp only [ss3Clean, s0Clean, s1Clean, s2Clean, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> cases hm

private theorem ss4Clean_netSafe : StepsNetSafe (ss4Clean 64 64) := by
  intro s hs msg hm
  simp only [ss4Clean, s0Clean, s1Clean, s2Clean, s3Clean, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> cases hm

private theorem ss5Clean_netSafe : StepsNetSafe (ss5Clean 64 64) := by
  intro s hs msg hm
  simp only [ss5Clean, s0Clean, s1Clean, s2Clean, s3Clean, s4Clean,
    List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> cases hm

private theorem isExitZero_ev0Kg :
    BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol.isExitZeroRunKg (.run ev0Kg) = true := rfl
private theorem isExitZero_ev1Kg :
    BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol.isExitZeroRunKg (.run ev1Kg) = true := rfl
private theorem isExitZero_ev2Kg :
    BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol.isExitZeroRunKg (.run ev2Kg) = true := rfl
private theorem isExitZero_ev3Kg :
    BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol.isExitZeroRunKg (.run ev3Kg) = true := rfl

private theorem ss3Clean_party_len :
    ((ss3Clean 64 64).filter (fun s => s.cls == .party)).length = 3 := rfl
private theorem ss4Clean_party_len :
    ((ss4Clean 64 64).filter (fun s => s.cls == .party)).length = 4 := rfl
private theorem recvSplits_ss4Clean :
    recvSplits (ss4Clean 64 64) = [(ss3Clean 64 64, s3Clean, [])] := rfl
private theorem recvSplits_ss5Clean :
    recvSplits (ss5Clean 64 64) =
      [(ss3Clean 64 64, s3Clean, [s4Clean]), (ss4Clean 64 64, s4Clean, [])] := rfl

private theorem ss3Clean_no_recv : ∀ s ∈ ss3Clean 64 64, isRecvReadStep s = false := by
  intro s hs
  simp only [ss3Clean, s0Clean, s1Clean, s2Clean, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> rfl

/-! ## `spec_half_keygen` -/

/-- `SkippedKeyReplayCli.traceKg` admits no valid symbolic explanation or collision excuse under
`cliCompShapeKeygen` for any ELF image `elf`, interpretation, and record state permitted by
`KeygenFitsPinned keygenSetup (filesOf skrKgFilesA) (filesOf skrKgFilesB) elf`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf skrKgFilesA) (filesOf skrKgFilesB) elf)
      traceKg := by
  have hcompat0 := keygenCompatLegacy_of_check skr_compat
  refine specHalfKeygen_of_noFull_and_noCol (fun _ _ hfit => hfit.1) ?_ ?_
  · -- Full trace refutation via `ForwardProj` + `not_explains_trace_real`
    intro interp r hfit g ss vis hex
    obtain ⟨_, hks, hdirA, hdirB, hc, hreal⟩ := hfit
    rcases r with ⟨ks, kb⟩; dsimp only at hks hdirA hdirB; subst hks
    have hcompat := hdirA ▸ hdirB ▸ hcompat0
    refine not_explainsKeygen_of_legacy hc hreal hcompat
      (by rw [traceKg_eq, trace_eq]; exact skr_events_compat_full)
      (fun interp' r0 S g0 ss0 vis0 hfit0 _ hex0 =>
        not_explains_trace_real hfit0.2.2.1 hfit0.2.2.2 S g0 ss0 vis0 hex0)
      g ss vis hex
  · -- `NoCollisionFromKg` across all 6 calls
    intro interp r hfit
    obtain ⟨hKwf, hks, hdirA, hdirB, hc, hreal⟩ := hfit
    rcases r with ⟨ks, kb⟩; dsimp only at hKwf hks hdirA hdirB; subst hks
    have hcompat := hdirA ▸ hdirB ▸ hcompat0
    have hfit0 := cliSetupMatchesRealPinned_of_keygen hc hreal hcompat
    let interp0 := BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge.patchInterpForKeygen
      interp setup (DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberSeed keygenSetup.coinsB)
    let rec0 := Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.compRecordsReal interp0 setup
    have hp0 := fitsPins_of_realPinned hfit0
    have hSpqr0 := realSpqrMatch_bridgeSem interp keygenSetup
    have hc0 := hfit0.1.2.1
    have hReal0 := hfit0.1.2.2
    have hNoFull : ∀ g' ss' vis',
        ¬ DY.Libsignal.Composed.Refinement.Keygen.ExplainsKeygen interp
            CryptoGames.MLKEM.kyber1024KeyPair keygenSetup kb (realOpaqueSem interp)
            g' ss' vis'
            ([.run ev0Kg, .run ev1Kg, .run ev2Kg, .run ev3Kg, .run ev4Kg] ++ [.run ev5Kg]) :=
      fun g' ss' vis' hex' =>
        not_explainsKeygen_of_legacy hc hreal hcompat
          (by rw [trace_eq]; exact skr_events_compat_full)
          (fun _ _ S g0 ss0 vis0 hfit' _ hex0 =>
            not_explains_trace_real hfit'.2.2.1 hfit'.2.2.2 S g0 ss0 vis0 hex0)
          g' ss' vis' hex'
    rw [traceKg_eq]
    -- Call 0 (`ev0Kg`, `.init`)
    refine noCollisionFromKg_init rfl ?_
    -- Call 1 (`ev1Kg`, `.send` `"first"`, 5B, zero prior send/recv)
    refine noCollisionFromKg_run (fun g ss vis hex =>
      not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv hc hreal hKwf rfl (Or.inl rfl)
        (evs₁Kg := [.run ev0Kg]) (ev := ev1Kg) (by decide) rfl (by decide) hex) ?_
    -- Call 2 (`ev2Kg`, `.send` `"second"`, 6B)
    refine noCollisionFromKg_send_of_legacy hc hreal hcompat skr_events_compat_2
      rfl ev2Kg_len32 ev2Kg_len64
      (fun interp' r0 S g0 ss0 vis0 hfit' _ hex0 hσ =>
        not_memoCollisionOn_ev2_real hfit' hex0 (hσ.trans ev2Kg_inp_eq)) ?_
    -- Call 3 (`ev3Kg`, fresh PreKey `c2`, `bobStart`)
    refine noCollisionFromKg_run (fun g ss vis hex => ?_) ?_
    · have hPub := hex.1
      obtain ⟨M3, hp_proj3⟩ := explainsKeygen_to_legacy hc hreal hcompat skr_events_compat_3 hex
      let g0_3 := BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjDefs.projGhost
        { interp := interp, ks := keygenSetup, w := setup, gN := g, M := M3 }
      have hex0_3 := hp_proj3.hExp0
      obtain ⟨hexClean3, hrep0_3⟩ := explains_clean_ev012_real hc0 hReal0 hSpqr0 hp0 hex0_3
      obtain ⟨hr3, _, hsalts3, hsalts3_ok, hpref0_3, hprefN_3⟩ :=
        shift_context_of_explains hcompat ss3Clean_clean ss3Clean_netSafe hexClean3
      have hexKg3 := explainsKeygen_of_shift hc hreal hKwf hPub hcompat skr_events_compat_3
        skr_bobBk_3 ss3Clean_netSafe hexClean3
      have hNoRead3 := not_readCollisionKeygen_of_no_recv_steps
        (interp := interp) (kemKeyGen := CryptoGames.MLKEM.kyber1024KeyPair)
        (ks := keygenSetup) (S := realOpaqueSem interp)
        (g := BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore.shiftGhost
          keygenSetup 22 12 (gClean g0_3))
        (L₀ := 22) (Δ := 12) (evsKg := [.run ev0Kg, .run ev1Kg, .run ev2Kg]) ss3Clean_no_recv
      have hfacts2 := p_c2Kg_compat_facts
      have hrepKg3 :
          shiftPreKeyRep 22 12 ⟨oClean.ek, oClean.ct, m2Clean 64 64⟩ ∈
            DY.Libsignal.Composed.Refinement.Keygen.preKeyRepresentationsOnKeygen interp keygenSetup
              (realOpaqueSem interp)
              (BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore.shiftGhost
                keygenSetup 22 12 (gClean g0_3))
              (DY.Libsignal.Composed.Refinement.Keygen.runTraceN keygenSetup
                ((ss3Clean 64 64).map
                  (BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace.shiftStep 22 12)))
              (wirePrekeyTag :: ev3Kg.input.tail) :=
        preKeyRep_mem_of_shift hc hcompat hexClean3.1 hr3
          shiftTermOk_ek.2.2.1 shiftTermOk_ct.2.2.1 shiftTermOk_m2.2.2.1
          (fun m hm => by
            rw [parse_m2Clean] at hm; injection hm with hm; subst hm
            exact macLenOk_computeMac _ _ _ _)
          (fun p0 hp0 _ => by
            have heq : p0 = p_c2 := Option.some.inj (hp0.symm.trans parsePreKeyWire_ev3)
            subst heq
            exact ⟨p_c2Kg, parse_ev3Kg_cons, hfacts2.1, hfacts2.2.1, hfacts2.2.2.1,
              hfacts2.2.2.2.1, hfacts2.2.2.2.2.1, hfacts2.2.2.2.2.2.1,
              hfacts2.2.2.2.2.2.2.1, hfacts2.2.2.2.2.2.2.2.1,
              Or.inl ⟨hfacts2.2.2.2.2.2.2.2.2, by decide⟩⟩)
          hrep0_3
      have hNoBob3 := not_bobStartCollidesOrImplicitRejectsOnKeygen_of_shift_noOrd hc hreal hPub hcompat
        hexClean3.1 hpref0_3 hprefN_3 hr3
        (fun i hi => by rw [runTrace_ss3Clean hp0]; exact noPostPqSt_tr3Clean i hi)
        hfacts2.2.2.2.2.2.2.2.1 (Or.inl ⟨hfacts2.2.2.2.2.2.2.2.2, by decide⟩)
        (congrArg (List.take 33) hfacts2.1) hfacts2.2.1 hfacts2.2.2.2.2.2.1
        hsalts3_ok (parse_m2Clean 64 64) (macLenOk_computeMac _ _ _ _)
        (by
          rw [honestSaltsOf_ss3Clean hp0]
          exact shiftTermOk_newTerms_ev3 hp0)
        (by
          rw [honestSaltsOf_ss3Clean hp0]
          exact dhFlipKeysOk5_newTerms_ev3 hp0)
        (by rw [sendTerms_vis3Clean]; exact shiftTermOk_sends_clean)
        (by rw [sendTerms_vis3Clean]; exact dhFlipKeysOk5_sends_clean)
        (fun ls hls => by
          rw [runTrace_ss3Clean hp0, storedStates_eq_of_parties hp0.ha hp0.hb hp0.hopk,
              storedStates_tr3Clean_eq] at hls
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
          exact shiftTermOk_proxyRoots_all
            (by rcases hls with rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))))
        (fun ls hls => by
          rw [runTrace_ss3Clean hp0, storedStates_eq_of_parties hp0.ha hp0.hb hp0.hopk,
              storedStates_tr3Clean_eq] at hls
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
          exact dhFlipKeysOk5_proxyRoots_a hls)
        (by rw [plaintextTerms_vis3Clean]; exact shiftTermOk_pts_clean)
        (by rw [plaintextTerms_vis3Clean]; exact dhFlipKeysOk5_pts_clean)
        (not_bobSessionStartCollides_c2_real hc0 hReal0 hSpqr0 hp0 hex0_3.1)
        (by
          rw [runTrace_ss3Clean hp0, honestSaltsOf_ss3Clean hp0]
          exact extraLeavesDisjoint_ev3_real hc0 hReal0 hSpqr0 hp0 hex0_3.1)
        (by
          rw [runTrace_ss3Clean hp0, honestSaltsOf_ss3Clean hp0]
          exact dhKeysDisjoint_ev3_real hc0 hReal0 hSpqr0 hp0 hex0_3.1)
      rw [← hsalts3] at hNoBob3
      exact not_nextEventCollidesKeygen_prekey_start rfl ev3Kg_inp_cons (by decide)
        parse_ev3Kg_cons skr_notAct_3 hexKg3 hNoRead3 hrepKg3 hNoBob3
    -- Call 4 (`ev4Kg`, accepting promoted PreKey `c1`)
    refine noCollisionFromKg_run (fun g ss vis hex => ?_) ?_
    · have hPub := hex.1
      obtain ⟨M4, hp_proj4⟩ := explainsKeygen_to_legacy hc hreal hcompat skr_events_compat_4 hex
      let g0_4 := BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjDefs.projGhost
        { interp := interp, ks := keygenSetup, w := setup, gN := g, M := M4 }
      have hex0_4 := hp_proj4.hExp0
      obtain ⟨_, _, hex0_3⟩ := explains_prefix_real
        (evs₁ := [.run ev0, .run ev1, .run ev2]) (evs₂ := [.run ev3]) hex0_4
      have hexClean3 := (explains_clean_ev012_real hc0 hReal0 hSpqr0 hp0 hex0_3).1
      have hexClean4 := explains_clean_ev0123_real hc0 hReal0 hSpqr0 hp0 hex0_3
      have hexClean5 := explains_clean_ev01234_real hc0 hReal0 hSpqr0 hp0 hex0_3
      obtain ⟨hr3, _, _, _, _, _⟩ :=
        shift_context_of_explains hcompat ss3Clean_clean ss3Clean_netSafe hexClean3
      obtain ⟨hr4, hts4, hsalts4, hsalts4_ok, hpref0_4, hprefN_4⟩ :=
        shift_context_of_explains hcompat ss4Clean_clean ss4Clean_netSafe hexClean4
      have hexKg4 := explainsKeygen_of_shift hc hreal hKwf hPub hcompat skr_events_compat_4
        skr_bobBk_4 ss4Clean_netSafe hexClean4
      have hfacts2 := p_c2Kg_compat_facts
      have hNoKyber3 := not_kyberMismatchOnKeygen_of_shift hc hreal hPub hcompat hexClean3.1
        hfacts2.2.2.2.2.2.2.2.1 hfacts2.2.1 shiftTermOk_ct.1 shiftTermOk_ct.2.2.1
        (fun h => not_bobSessionStartCollides_c2_real hc0 hReal0 hSpqr0 hp0 hex0_3.1 (Or.inl h))
      have hNoRead4 :
          ¬ DY.Libsignal.Composed.Refinement.Keygen.ReadCollisionKeygen interp
              CryptoGames.MLKEM.kyber1024KeyPair keygenSetup (realOpaqueSem interp)
              (BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore.shiftGhost
                keygenSetup 22 12 (gClean g0_4))
              ((ss4Clean 64 64).map
                (BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace.shiftStep 22 12))
              [.run ev0Kg, .run ev1Kg, .run ev2Kg, .run ev3Kg] := by
        refine not_readCollisionKeygen_of_recvSplits fun p hp evs₁ ev evs₂ vis₁N out hevs _ _ hcnt _ => ?_
        have hp_eq : p = (ss3Clean 64 64, s3Clean, []) := by
          rw [recvSplits_ss4Clean, List.mem_singleton] at hp
          exact hp
        subst hp_eq
        have hev_eq : ev = ev3Kg := by
          rw [ss3Clean_party_len] at hcnt
          cases evs₁ with
          | nil => cases hcnt
          | cons a0 r0 =>
            simp only [List.cons_append, List.cons.injEq] at hevs; rcases hevs with ⟨rfl, hevs⟩
            cases r0 with
            | nil =>
              simp only [List.filter, isExitZero_ev0Kg, List.length] at hcnt
              cases hcnt
            | cons a1 r1 =>
              simp only [List.cons_append, List.cons.injEq] at hevs; rcases hevs with ⟨rfl, hevs⟩
              cases r1 with
              | nil =>
                simp only [List.filter, isExitZero_ev0Kg, isExitZero_ev1Kg, List.length] at hcnt
                cases hcnt
              | cons a2 r2 =>
                simp only [List.cons_append, List.cons.injEq] at hevs; rcases hevs with ⟨rfl, hevs⟩
                cases r2 with
                | nil => simp only [List.nil_append, List.cons.injEq, CliEventKg.run.injEq] at hevs; exact hevs.1.symm
                | cons _ _ =>
                  simp only [List.cons_append, List.cons.injEq] at hevs
                  exact absurd (List.append_eq_nil_iff.mp hevs.2.symm).2 (List.cons_ne_nil _ _)
        subst hev_eq
        refine not_stepReadsCollision_bobStart_of_shift hr3
          (by rw [ev3Kg_inp_cons]; exact parse_ev3Kg_cons)
          (by rw [runTrace_ss3Clean hp0]; exact tr3Clean_net_25_26_44.1)
          (by rw [runTrace_ss3Clean hp0]; exact tr3Clean_net_25_26_44.2.1)
          (by rw [runTrace_ss3Clean hp0]; exact tr3Clean_net_25_26_44.2.2)
          hNoKyber3
      have hrep0_4 : m1Clean 64 ∈
          DY.Libsignal.Composed.Refinement.recvRepresentationsOn interp0
            (BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge.bridgeSem interp keygenSetup)
            (gClean g0_4) (runTrace rec0 (ss4Clean 64 64)) p_c1.message := by
        rw [runTrace_ss4Clean hp0]
        exact m1Clean_mem_recvReps_of_ak_real hc0 hReal0 hSpqr0 hp0 hex0_3.1
          (attackerKnows_c1_tr4Clean 64 64)
      have hrepKg4 := recvRep_mem_of_shift hc hexClean4.1 hr4 shiftTermOk_m1.2.2.1
        (fun m hm => by rw [parse_m1Clean] at hm; injection hm with hm; subst hm; exact macLenOk_computeMac _ _ _ _)
        hrep0_4
      rw [← p_c1Kg_msg_eq] at hrepKg4
      have hAcc4 := modelAccepts_of_step_shift hc hreal hKwf hPub hcompat
        (evs₁Kg := [.run ev0Kg, .run ev1Kg, .run ev2Kg, .run ev3Kg])
        (evs₁0 := [.run ev0, .run ev1, .run ev2, .run ev3])
        (evKg := ev4Kg) (ev0 := ev4)
        (ss0 := ss4Clean 64 64) (m := s4Clean) (msgIdx := 37) (t0 := m1Clean 64)
        skr_events_compat_5 skr_bobBk_5 ss5Clean_netSafe rfl rfl (fun _ _ => rfl)
        (by rw [runTrace_ss4Clean hp0, DY.Trace.getMessageSentAt_eq_1, hat37_tr4Clean])
        hexClean5
      have hst4 : ∀ ls ∈ storedStates r0 (tr4Clean 64 64),
          ls = ⟨"alice", stA0Clean⟩ ∨ ls = ⟨"alice", stA1Clean 64⟩ ∨
          ls = ⟨"alice", stA2Clean 64 64⟩ ∨ ls = ⟨"bob", stB3Clean 64 64⟩ ∨
          ls = ⟨"bob", stB4Clean 64 64⟩ := by
        intro ls hls; rw [storedStates_tr4Clean_eq] at hls
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
        rcases hls with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      have hNoRecv4 := Classical.byCases (p := dhsBClean ≤ stA0Clean.dhs)
        (fun hle => not_recvCollisionOnKeygen_of_shift_noOrd hc hcompat hexClean4.1
            hpref0_4 hprefN_4 hr4 hts4
            (fun i hi => by rw [runTrace_ss4Clean hp0]; exact noPostPqSt_tr4Clean i hi)
            hsalts4_ok (parse_m1Clean 64) (macLenOk_computeMac _ _ _ _)
            (by
              rw [runTrace_ss4Clean hp0, honestSaltsOf_ss4Clean hp0]
              exact shiftTermOk_newTerms_c1 hc0 hReal0 hSpqr0 hp0 hex0_3.1
                (availableStates_tr4Clean_mem 64 64) (skippedKeyStored_tr4Clean_only 64 64))
            (fun u hu => by
              rw [runTrace_ss4Clean hp0, honestSaltsOf_ss4Clean hp0] at hu
              exact dhFlipKeysOk6_of_5 (dhFlipKeysOk5_newTerms_c1 hc0 hReal0 hSpqr0 hp0 hex0_3.1
                (availableStates_tr4Clean_mem 64 64) (skippedKeyStored_tr4Clean_only 64 64) u hu))
            (by rw [sendTerms_vis4Clean]; exact shiftTermOk_sends_clean)
            (fun u hu => by
              rw [sendTerms_vis4Clean] at hu
              exact dhFlipKeysOk6_of_5 (dhFlipKeysOk5_sends_clean u hu))
            (fun ls hls => by
              rw [runTrace_ss4Clean hp0, storedStates_eq_of_parties hp0.ha hp0.hb hp0.hopk] at hls
              exact shiftTermOk_proxyRoots_all (hst4 ls hls))
            (fun ls hls => by
              rw [runTrace_ss4Clean hp0, storedStates_eq_of_parties hp0.ha hp0.hb hp0.hopk] at hls
              exact dhFlipKeysOk6_proxyRoots_all (hst4 ls hls))
            (by rw [plaintextTerms_vis4Clean]; exact shiftTermOk_pts_clean)
            (fun u hu => by
              rw [plaintextTerms_vis4Clean] at hu
              exact dhFlipKeysOk6_of_5 (dhFlipKeysOk5_pts_clean u hu))
            (by
              rw [runTrace_ss4Clean hp0, honestSaltsOf_ss4Clean hp0]
              exact not_recvCollisionOn_c1_of_clean_real hc0 hReal0 hSpqr0 hp0 hex0_3.1
                (plaintextTerms_vis4Clean 64 64) (sendTerms_vis4Clean 64 64) hst4
                (storedSecrets_tr4Clean_eq 64 64)
                (availableStates_tr4Clean_mem 64 64) (skippedKeyStored_tr4Clean_only 64 64))
            (by
              rw [runTrace_ss4Clean hp0, honestSaltsOf_ss4Clean hp0]
              exact extraLeavesDisjoint_c1_real hc0 hReal0 hSpqr0 hp0 hex0_3.1
                (plaintextTerms_vis4Clean 64 64) (sendTerms_vis4Clean 64 64) hst4
                (storedSecrets_tr4Clean_eq 64 64)
                (availableStates_tr4Clean_mem 64 64) (skippedKeyStored_tr4Clean_only 64 64))
            (by
              rw [runTrace_ss4Clean hp0, honestSaltsOf_ss4Clean hp0]
              exact dhKeysDisjoint_c1_real_of_le hc0 hReal0 hSpqr0 hp0 hex0_3.1 hle
                (plaintextTerms_vis4Clean 64 64) (sendTerms_vis4Clean 64 64) hst4
                (storedSecrets_tr4Clean_eq 64 64)
                (availableStates_tr4Clean_mem 64 64) (skippedKeyStored_tr4Clean_only 64 64)))
        (fun hle => not_recvCollisionOnKeygen_of_shift_noOrd hc hcompat hexClean4.1
            hpref0_4 hprefN_4 hr4 hts4
            (fun i hi => by rw [runTrace_ss4Clean hp0]; exact noPostPqSt_tr4Clean i hi)
            hsalts4_ok (parse_m1Clean 64) (macLenOk_computeMac _ _ _ _)
            (by
              rw [runTrace_ss4Clean hp0, honestSaltsOf_ss4Clean hp0]
              exact shiftTermOk_newTerms_c1 hc0 hReal0 hSpqr0 hp0 hex0_3.1
                (availableStates_tr4Clean_mem 64 64) (skippedKeyStored_tr4Clean_only 64 64))
            (by
              rw [runTrace_ss4Clean hp0, honestSaltsOf_ss4Clean hp0]
              exact dhFlipKeysOk5_newTerms_c1 hc0 hReal0 hSpqr0 hp0 hex0_3.1
                (availableStates_tr4Clean_mem 64 64) (skippedKeyStored_tr4Clean_only 64 64))
            (by rw [sendTerms_vis4Clean]; exact shiftTermOk_sends_clean)
            (by rw [sendTerms_vis4Clean]; exact dhFlipKeysOk5_sends_clean)
            (fun ls hls => by
              rw [runTrace_ss4Clean hp0, storedStates_eq_of_parties hp0.ha hp0.hb hp0.hopk] at hls
              exact shiftTermOk_proxyRoots_all (hst4 ls hls))
            (fun ls hls => by
              rw [runTrace_ss4Clean hp0, storedStates_eq_of_parties hp0.ha hp0.hb hp0.hopk] at hls
              exact dhFlipKeysOk5_proxyRoots_all_of_not_le hle (hst4 ls hls))
            (by rw [plaintextTerms_vis4Clean]; exact shiftTermOk_pts_clean)
            (by rw [plaintextTerms_vis4Clean]; exact dhFlipKeysOk5_pts_clean)
            (by
              rw [runTrace_ss4Clean hp0, honestSaltsOf_ss4Clean hp0]
              exact not_recvCollisionOn_c1_of_clean_real hc0 hReal0 hSpqr0 hp0 hex0_3.1
                (plaintextTerms_vis4Clean 64 64) (sendTerms_vis4Clean 64 64) hst4
                (storedSecrets_tr4Clean_eq 64 64)
                (availableStates_tr4Clean_mem 64 64) (skippedKeyStored_tr4Clean_only 64 64))
            (by
              rw [runTrace_ss4Clean hp0, honestSaltsOf_ss4Clean hp0]
              exact extraLeavesDisjoint_c1_real hc0 hReal0 hSpqr0 hp0 hex0_3.1
                (plaintextTerms_vis4Clean 64 64) (sendTerms_vis4Clean 64 64) hst4
                (storedSecrets_tr4Clean_eq 64 64)
                (availableStates_tr4Clean_mem 64 64) (skippedKeyStored_tr4Clean_only 64 64))
            (by
              rw [runTrace_ss4Clean hp0, honestSaltsOf_ss4Clean hp0]
              exact dhKeysDisjoint_c1_real_of_not_le hc0 hReal0 hSpqr0 hp0 hex0_3.1
                (plaintextTerms_vis4Clean 64 64) (sendTerms_vis4Clean 64 64) hst4
                (storedSecrets_tr4Clean_eq 64 64)
                (availableStates_tr4Clean_mem 64 64) (skippedKeyStored_tr4Clean_only 64 64)))
      rw [← hsalts4] at hNoRecv4
      refine not_nextEventCollidesKeygen_prekey_promoted_of_accepts rfl ev4Kg_inp_cons (by decide)
        parse_ev4Kg_cons skr_act_4 hexKg4 hNoRead4 hrepKg4 hAcc4 hNoRecv4 ?_
      exact not_reselectCollisionOnKeygen_of_shift_rk_inj hc hcompat hexClean4.1
        hr4 hts4 shiftTermOk_m1.1 shiftTermOk_m1.2.2.1
        (parse_m1Clean 64) (macLenOk_computeMac _ _ _ _)
        (by
          rw [runTrace_ss4Clean hp0]
          exact rk_inj_c1_real hc0 hReal0 hSpqr0 hp0 hex0_3.1
            (availableStates_tr4Clean_mem 64 64) (skippedKeyStored_tr4Clean_only 64 64))
    -- Call 5 (`ev5Kg`, final failing replayed promoted PreKey `c1`)
    refine noCollisionFromKg_run (fun g ss vis hex => ?_) noCollisionFromKg_nil
    · have hPub := hex.1
      obtain ⟨M5, hp_proj5⟩ := explainsKeygen_to_legacy hc hreal hcompat skr_events_compat_5 hex
      let g0_5 := BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjDefs.projGhost
        { interp := interp, ks := keygenSetup, w := setup, gN := g, M := M5 }
      have hex0_5 := hp_proj5.hExp0
      obtain ⟨_, _, hex0_3⟩ := explains_prefix_real
        (evs₁ := [.run ev0, .run ev1, .run ev2]) (evs₂ := [.run ev3, .run ev4]) hex0_5
      have hexClean3 := (explains_clean_ev012_real hc0 hReal0 hSpqr0 hp0 hex0_3).1
      have hexClean4 := explains_clean_ev0123_real hc0 hReal0 hSpqr0 hp0 hex0_3
      have hexClean5 := explains_clean_ev01234_real hc0 hReal0 hSpqr0 hp0 hex0_3
      obtain ⟨hr3, _, _, _, _, _⟩ :=
        shift_context_of_explains hcompat ss3Clean_clean ss3Clean_netSafe hexClean3
      obtain ⟨hr4, hts4, hsalts4, hsalts4_ok, hpref0_4, hprefN_4⟩ :=
        shift_context_of_explains hcompat ss4Clean_clean ss4Clean_netSafe hexClean4
      obtain ⟨hr5, hts5, hsalts5, hsalts5_ok, hpref0_5, hprefN_5⟩ :=
        shift_context_of_explains hcompat ss5Clean_clean ss5Clean_netSafe hexClean5
      have hexKg4 := explainsKeygen_of_shift hc hreal hKwf hPub hcompat skr_events_compat_4
        skr_bobBk_4 ss4Clean_netSafe hexClean4
      have hexKg5 := explainsKeygen_of_shift hc hreal hKwf hPub hcompat skr_events_compat_5
        skr_bobBk_5 ss5Clean_netSafe hexClean5
      have hfacts2 := p_c2Kg_compat_facts
      have hNoKyber3 := not_kyberMismatchOnKeygen_of_shift hc hreal hPub hcompat hexClean3.1
        hfacts2.2.2.2.2.2.2.2.1 hfacts2.2.1 shiftTermOk_ct.1 shiftTermOk_ct.2.2.1
        (fun h => not_bobSessionStartCollides_c2_real hc0 hReal0 hSpqr0 hp0 hex0_3.1 (Or.inl h))
      have hst4 : ∀ ls ∈ storedStates r0 (tr4Clean 64 64),
          ls = ⟨"alice", stA0Clean⟩ ∨ ls = ⟨"alice", stA1Clean 64⟩ ∨
          ls = ⟨"alice", stA2Clean 64 64⟩ ∨ ls = ⟨"bob", stB3Clean 64 64⟩ ∨
          ls = ⟨"bob", stB4Clean 64 64⟩ := by
        intro ls hls; rw [storedStates_tr4Clean_eq] at hls
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
        rcases hls with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      have hNoRecv4 := Classical.byCases (p := dhsBClean ≤ stA0Clean.dhs)
        (fun hle => not_recvCollisionOnKeygen_of_shift_noOrd hc hcompat hexClean4.1
            hpref0_4 hprefN_4 hr4 hts4
            (fun i hi => by rw [runTrace_ss4Clean hp0]; exact noPostPqSt_tr4Clean i hi)
            hsalts4_ok (parse_m1Clean 64) (macLenOk_computeMac _ _ _ _)
            (by
              rw [runTrace_ss4Clean hp0, honestSaltsOf_ss4Clean hp0]
              exact shiftTermOk_newTerms_c1 hc0 hReal0 hSpqr0 hp0 hex0_3.1
                (availableStates_tr4Clean_mem 64 64) (skippedKeyStored_tr4Clean_only 64 64))
            (fun u hu => by
              rw [runTrace_ss4Clean hp0, honestSaltsOf_ss4Clean hp0] at hu
              exact dhFlipKeysOk6_of_5 (dhFlipKeysOk5_newTerms_c1 hc0 hReal0 hSpqr0 hp0 hex0_3.1
                (availableStates_tr4Clean_mem 64 64) (skippedKeyStored_tr4Clean_only 64 64) u hu))
            (by rw [sendTerms_vis4Clean]; exact shiftTermOk_sends_clean)
            (fun u hu => by
              rw [sendTerms_vis4Clean] at hu
              exact dhFlipKeysOk6_of_5 (dhFlipKeysOk5_sends_clean u hu))
            (fun ls hls => by
              rw [runTrace_ss4Clean hp0, storedStates_eq_of_parties hp0.ha hp0.hb hp0.hopk] at hls
              exact shiftTermOk_proxyRoots_all (hst4 ls hls))
            (fun ls hls => by
              rw [runTrace_ss4Clean hp0, storedStates_eq_of_parties hp0.ha hp0.hb hp0.hopk] at hls
              exact dhFlipKeysOk6_proxyRoots_all (hst4 ls hls))
            (by rw [plaintextTerms_vis4Clean]; exact shiftTermOk_pts_clean)
            (fun u hu => by
              rw [plaintextTerms_vis4Clean] at hu
              exact dhFlipKeysOk6_of_5 (dhFlipKeysOk5_pts_clean u hu))
            (by
              rw [runTrace_ss4Clean hp0, honestSaltsOf_ss4Clean hp0]
              exact not_recvCollisionOn_c1_of_clean_real hc0 hReal0 hSpqr0 hp0 hex0_3.1
                (plaintextTerms_vis4Clean 64 64) (sendTerms_vis4Clean 64 64) hst4
                (storedSecrets_tr4Clean_eq 64 64)
                (availableStates_tr4Clean_mem 64 64) (skippedKeyStored_tr4Clean_only 64 64))
            (by
              rw [runTrace_ss4Clean hp0, honestSaltsOf_ss4Clean hp0]
              exact extraLeavesDisjoint_c1_real hc0 hReal0 hSpqr0 hp0 hex0_3.1
                (plaintextTerms_vis4Clean 64 64) (sendTerms_vis4Clean 64 64) hst4
                (storedSecrets_tr4Clean_eq 64 64)
                (availableStates_tr4Clean_mem 64 64) (skippedKeyStored_tr4Clean_only 64 64))
            (by
              rw [runTrace_ss4Clean hp0, honestSaltsOf_ss4Clean hp0]
              exact dhKeysDisjoint_c1_real_of_le hc0 hReal0 hSpqr0 hp0 hex0_3.1 hle
                (plaintextTerms_vis4Clean 64 64) (sendTerms_vis4Clean 64 64) hst4
                (storedSecrets_tr4Clean_eq 64 64)
                (availableStates_tr4Clean_mem 64 64) (skippedKeyStored_tr4Clean_only 64 64)))
        (fun hle => not_recvCollisionOnKeygen_of_shift_noOrd hc hcompat hexClean4.1
            hpref0_4 hprefN_4 hr4 hts4
            (fun i hi => by rw [runTrace_ss4Clean hp0]; exact noPostPqSt_tr4Clean i hi)
            hsalts4_ok (parse_m1Clean 64) (macLenOk_computeMac _ _ _ _)
            (by
              rw [runTrace_ss4Clean hp0, honestSaltsOf_ss4Clean hp0]
              exact shiftTermOk_newTerms_c1 hc0 hReal0 hSpqr0 hp0 hex0_3.1
                (availableStates_tr4Clean_mem 64 64) (skippedKeyStored_tr4Clean_only 64 64))
            (by
              rw [runTrace_ss4Clean hp0, honestSaltsOf_ss4Clean hp0]
              exact dhFlipKeysOk5_newTerms_c1 hc0 hReal0 hSpqr0 hp0 hex0_3.1
                (availableStates_tr4Clean_mem 64 64) (skippedKeyStored_tr4Clean_only 64 64))
            (by rw [sendTerms_vis4Clean]; exact shiftTermOk_sends_clean)
            (by rw [sendTerms_vis4Clean]; exact dhFlipKeysOk5_sends_clean)
            (fun ls hls => by
              rw [runTrace_ss4Clean hp0, storedStates_eq_of_parties hp0.ha hp0.hb hp0.hopk] at hls
              exact shiftTermOk_proxyRoots_all (hst4 ls hls))
            (fun ls hls => by
              rw [runTrace_ss4Clean hp0, storedStates_eq_of_parties hp0.ha hp0.hb hp0.hopk] at hls
              exact dhFlipKeysOk5_proxyRoots_all_of_not_le hle (hst4 ls hls))
            (by rw [plaintextTerms_vis4Clean]; exact shiftTermOk_pts_clean)
            (by rw [plaintextTerms_vis4Clean]; exact dhFlipKeysOk5_pts_clean)
            (by
              rw [runTrace_ss4Clean hp0, honestSaltsOf_ss4Clean hp0]
              exact not_recvCollisionOn_c1_of_clean_real hc0 hReal0 hSpqr0 hp0 hex0_3.1
                (plaintextTerms_vis4Clean 64 64) (sendTerms_vis4Clean 64 64) hst4
                (storedSecrets_tr4Clean_eq 64 64)
                (availableStates_tr4Clean_mem 64 64) (skippedKeyStored_tr4Clean_only 64 64))
            (by
              rw [runTrace_ss4Clean hp0, honestSaltsOf_ss4Clean hp0]
              exact extraLeavesDisjoint_c1_real hc0 hReal0 hSpqr0 hp0 hex0_3.1
                (plaintextTerms_vis4Clean 64 64) (sendTerms_vis4Clean 64 64) hst4
                (storedSecrets_tr4Clean_eq 64 64)
                (availableStates_tr4Clean_mem 64 64) (skippedKeyStored_tr4Clean_only 64 64))
            (by
              rw [runTrace_ss4Clean hp0, honestSaltsOf_ss4Clean hp0]
              exact dhKeysDisjoint_c1_real_of_not_le hc0 hReal0 hSpqr0 hp0 hex0_3.1
                (plaintextTerms_vis4Clean 64 64) (sendTerms_vis4Clean 64 64) hst4
                (storedSecrets_tr4Clean_eq 64 64)
                (availableStates_tr4Clean_mem 64 64) (skippedKeyStored_tr4Clean_only 64 64)))
      rw [← hsalts4] at hNoRecv4
      have hNoRead5 :
          ¬ DY.Libsignal.Composed.Refinement.Keygen.ReadCollisionKeygen interp
              CryptoGames.MLKEM.kyber1024KeyPair keygenSetup (realOpaqueSem interp)
              (BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore.shiftGhost
                keygenSetup 22 12 (gClean g0_5))
              ((ss5Clean 64 64).map
                (BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace.shiftStep 22 12))
              [.run ev0Kg, .run ev1Kg, .run ev2Kg, .run ev3Kg, .run ev4Kg] := by
        refine not_readCollisionKeygen_of_recvSplits fun p hp evs₁ ev evs₂ vis₁N out hevs _ _ hcnt hmatch => ?_
        have hp_cases : p = (ss3Clean 64 64, s3Clean, [s4Clean]) ∨ p = (ss4Clean 64 64, s4Clean, []) := by
          rw [recvSplits_ss5Clean, List.mem_cons, List.mem_singleton] at hp
          exact hp
        rcases hp_cases with rfl | rfl
        · have hev_eq : ev = ev3Kg := by
            rw [ss3Clean_party_len] at hcnt
            cases evs₁ with
            | nil => cases hcnt
            | cons a0 r0 =>
              simp only [List.cons_append, List.cons.injEq] at hevs; rcases hevs with ⟨rfl, hevs⟩
              cases r0 with
              | nil =>
                simp only [List.filter, isExitZero_ev0Kg, List.length] at hcnt
                cases hcnt
              | cons a1 r1 =>
                simp only [List.cons_append, List.cons.injEq] at hevs; rcases hevs with ⟨rfl, hevs⟩
                cases r1 with
                | nil =>
                  simp only [List.filter, isExitZero_ev0Kg, isExitZero_ev1Kg, List.length] at hcnt
                  cases hcnt
                | cons a2 r2 =>
                  simp only [List.cons_append, List.cons.injEq] at hevs; rcases hevs with ⟨rfl, hevs⟩
                  cases r2 with
                  | nil => simp only [List.nil_append, List.cons.injEq, CliEventKg.run.injEq] at hevs; exact hevs.1.symm
                  | cons a3 r3 =>
                    simp only [List.cons_append, List.cons.injEq] at hevs; rcases hevs with ⟨rfl, hevs⟩
                    cases r3 with
                    | nil =>
                      simp only [List.filter, isExitZero_ev0Kg, isExitZero_ev1Kg, isExitZero_ev2Kg,
                        isExitZero_ev3Kg, List.length] at hcnt
                      cases hcnt
                    | cons _ _ =>
                      simp only [List.cons_append, List.cons.injEq] at hevs
                      exact absurd (List.append_eq_nil_iff.mp hevs.2.symm).2 (List.cons_ne_nil _ _)
          subst hev_eq
          refine not_stepReadsCollision_bobStart_of_shift hr3
            (by rw [ev3Kg_inp_cons]; exact parse_ev3Kg_cons)
            (by rw [runTrace_ss3Clean hp0]; exact tr3Clean_net_25_26_44.1)
            (by rw [runTrace_ss3Clean hp0]; exact tr3Clean_net_25_26_44.2.1)
            (by rw [runTrace_ss3Clean hp0]; exact tr3Clean_net_25_26_44.2.2)
            hNoKyber3
        · have hevs1_eq : evs₁ = [.run ev0Kg, .run ev1Kg, .run ev2Kg, .run ev3Kg] := by
            rw [ss4Clean_party_len] at hcnt
            cases evs₁ with
            | nil => cases hcnt
            | cons a0 r0 =>
              simp only [List.cons_append, List.cons.injEq] at hevs; rcases hevs with ⟨rfl, hevs⟩
              cases r0 with
              | nil =>
                simp only [List.filter, isExitZero_ev0Kg, List.length] at hcnt
                cases hcnt
              | cons a1 r1 =>
                simp only [List.cons_append, List.cons.injEq] at hevs; rcases hevs with ⟨rfl, hevs⟩
                cases r1 with
                | nil =>
                  simp only [List.filter, isExitZero_ev0Kg, isExitZero_ev1Kg, List.length] at hcnt
                  cases hcnt
                | cons a2 r2 =>
                  simp only [List.cons_append, List.cons.injEq] at hevs; rcases hevs with ⟨rfl, hevs⟩
                  cases r2 with
                  | nil =>
                    simp only [List.filter, isExitZero_ev0Kg, isExitZero_ev1Kg, isExitZero_ev2Kg,
                      List.length] at hcnt
                    cases hcnt
                  | cons a3 r3 =>
                    simp only [List.cons_append, List.cons.injEq] at hevs; rcases hevs with ⟨rfl, hevs⟩
                    cases r3 with
                    | nil => rfl
                    | cons _ _ =>
                      simp only [List.cons_append, List.cons.injEq] at hevs
                      exact absurd (List.append_eq_nil_iff.mp hevs.2.symm).2 (List.cons_ne_nil _ _)
          subst hevs1_eq
          have hvis_eq := matchesEventsKeygen_vis_unique hmatch hexKg4.2.2.2.2
          subst hvis_eq
          refine not_stepReadsCollision_decryptSkipped_of_shift hr4
            (by rw [runTrace_ss4Clean hp0, DY.Trace.getMessageSentAt_eq_1, hat37_tr4Clean])
            hNoRecv4
      have hrep0_5 : m1Clean 64 ∈
          DY.Libsignal.Composed.Refinement.recvRepresentationsOn interp0
            (BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge.bridgeSem interp keygenSetup)
            (gClean g0_5) (runTrace rec0 (ss5Clean 64 64)) p_c1.message := by
        rw [runTrace_ss5Clean hp0]
        exact m1Clean_mem_recvReps_of_ak_real hc0 hReal0 hSpqr0 hp0 hex0_3.1
          (attackerKnows_c1_tr5Clean 64 64)
      have hrepKg5 := recvRep_mem_of_shift hc hexClean5.1 hr5 shiftTermOk_m1.2.2.1
        (fun m hm => by rw [parse_m1Clean] at hm; injection hm with hm; subst hm; exact macLenOk_computeMac _ _ _ _)
        hrep0_5
      rw [← p_c1Kg_msg_eq] at hrepKg5
      have hst5 : ∀ ls ∈ storedStates r0 (tr5Clean 64 64),
          ls = ⟨"alice", stA0Clean⟩ ∨ ls = ⟨"alice", stA1Clean 64⟩ ∨
          ls = ⟨"alice", stA2Clean 64 64⟩ ∨ ls = ⟨"bob", stB3Clean 64 64⟩ ∨
          ls = ⟨"bob", stB4Clean 64 64⟩ := by
        intro ls hls; rw [storedStates_tr5Clean_eq] at hls
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
        exact hls
      have hNoRecv5 := Classical.byCases (p := dhsBClean ≤ stA0Clean.dhs)
        (fun hle => not_recvCollisionOnKeygen_of_shift_noOrd hc hcompat hexClean5.1
            hpref0_5 hprefN_5 hr5 hts5
            (fun i hi => by rw [runTrace_ss5Clean hp0]; exact noPostPqSt_tr5Clean i hi)
            hsalts5_ok (parse_m1Clean 64) (macLenOk_computeMac _ _ _ _)
            (by
              rw [runTrace_ss5Clean hp0, honestSaltsOf_ss5Clean hp0]
              exact shiftTermOk_newTerms_c1 hc0 hReal0 hSpqr0 hp0 hex0_3.1
                (availableStates_tr5Clean_mem 64 64) (skippedKeyStored_tr5Clean_only 64 64))
            (fun u hu => by
              rw [runTrace_ss5Clean hp0, honestSaltsOf_ss5Clean hp0] at hu
              exact dhFlipKeysOk6_of_5 (dhFlipKeysOk5_newTerms_c1 hc0 hReal0 hSpqr0 hp0 hex0_3.1
                (availableStates_tr5Clean_mem 64 64) (skippedKeyStored_tr5Clean_only 64 64) u hu))
            (by rw [sendTerms_vis5Clean]; exact shiftTermOk_sends_clean)
            (fun u hu => by
              rw [sendTerms_vis5Clean] at hu
              exact dhFlipKeysOk6_of_5 (dhFlipKeysOk5_sends_clean u hu))
            (fun ls hls => by
              rw [runTrace_ss5Clean hp0, storedStates_eq_of_parties hp0.ha hp0.hb hp0.hopk] at hls
              exact shiftTermOk_proxyRoots_all (hst5 ls hls))
            (fun ls hls => by
              rw [runTrace_ss5Clean hp0, storedStates_eq_of_parties hp0.ha hp0.hb hp0.hopk] at hls
              exact dhFlipKeysOk6_proxyRoots_all (hst5 ls hls))
            (by rw [plaintextTerms_vis5Clean]; exact shiftTermOk_pts_clean)
            (fun u hu => by
              rw [plaintextTerms_vis5Clean] at hu
              exact dhFlipKeysOk6_of_5 (dhFlipKeysOk5_pts_clean u hu))
            (by
              rw [runTrace_ss5Clean hp0, honestSaltsOf_ss5Clean hp0]
              exact not_recvCollisionOn_c1_of_clean_real hc0 hReal0 hSpqr0 hp0 hex0_3.1
                (plaintextTerms_vis5Clean 64 64) (sendTerms_vis5Clean 64 64) hst5
                (storedSecrets_tr5Clean_eq 64 64)
                (availableStates_tr5Clean_mem 64 64) (skippedKeyStored_tr5Clean_only 64 64))
            (by
              rw [runTrace_ss5Clean hp0, honestSaltsOf_ss5Clean hp0]
              exact extraLeavesDisjoint_c1_real hc0 hReal0 hSpqr0 hp0 hex0_3.1
                (plaintextTerms_vis5Clean 64 64) (sendTerms_vis5Clean 64 64) hst5
                (storedSecrets_tr5Clean_eq 64 64)
                (availableStates_tr5Clean_mem 64 64) (skippedKeyStored_tr5Clean_only 64 64))
            (by
              rw [runTrace_ss5Clean hp0, honestSaltsOf_ss5Clean hp0]
              exact dhKeysDisjoint_c1_real_of_le hc0 hReal0 hSpqr0 hp0 hex0_3.1 hle
                (plaintextTerms_vis5Clean 64 64) (sendTerms_vis5Clean 64 64) hst5
                (storedSecrets_tr5Clean_eq 64 64)
                (availableStates_tr5Clean_mem 64 64) (skippedKeyStored_tr5Clean_only 64 64)))
        (fun hle => not_recvCollisionOnKeygen_of_shift_noOrd hc hcompat hexClean5.1
            hpref0_5 hprefN_5 hr5 hts5
            (fun i hi => by rw [runTrace_ss5Clean hp0]; exact noPostPqSt_tr5Clean i hi)
            hsalts5_ok (parse_m1Clean 64) (macLenOk_computeMac _ _ _ _)
            (by
              rw [runTrace_ss5Clean hp0, honestSaltsOf_ss5Clean hp0]
              exact shiftTermOk_newTerms_c1 hc0 hReal0 hSpqr0 hp0 hex0_3.1
                (availableStates_tr5Clean_mem 64 64) (skippedKeyStored_tr5Clean_only 64 64))
            (by
              rw [runTrace_ss5Clean hp0, honestSaltsOf_ss5Clean hp0]
              exact dhFlipKeysOk5_newTerms_c1 hc0 hReal0 hSpqr0 hp0 hex0_3.1
                (availableStates_tr5Clean_mem 64 64) (skippedKeyStored_tr5Clean_only 64 64))
            (by rw [sendTerms_vis5Clean]; exact shiftTermOk_sends_clean)
            (by rw [sendTerms_vis5Clean]; exact dhFlipKeysOk5_sends_clean)
            (fun ls hls => by
              rw [runTrace_ss5Clean hp0, storedStates_eq_of_parties hp0.ha hp0.hb hp0.hopk] at hls
              exact shiftTermOk_proxyRoots_all (hst5 ls hls))
            (fun ls hls => by
              rw [runTrace_ss5Clean hp0, storedStates_eq_of_parties hp0.ha hp0.hb hp0.hopk] at hls
              exact dhFlipKeysOk5_proxyRoots_all_of_not_le hle (hst5 ls hls))
            (by rw [plaintextTerms_vis5Clean]; exact shiftTermOk_pts_clean)
            (by rw [plaintextTerms_vis5Clean]; exact dhFlipKeysOk5_pts_clean)
            (by
              rw [runTrace_ss5Clean hp0, honestSaltsOf_ss5Clean hp0]
              exact not_recvCollisionOn_c1_of_clean_real hc0 hReal0 hSpqr0 hp0 hex0_3.1
                (plaintextTerms_vis5Clean 64 64) (sendTerms_vis5Clean 64 64) hst5
                (storedSecrets_tr5Clean_eq 64 64)
                (availableStates_tr5Clean_mem 64 64) (skippedKeyStored_tr5Clean_only 64 64))
            (by
              rw [runTrace_ss5Clean hp0, honestSaltsOf_ss5Clean hp0]
              exact extraLeavesDisjoint_c1_real hc0 hReal0 hSpqr0 hp0 hex0_3.1
                (plaintextTerms_vis5Clean 64 64) (sendTerms_vis5Clean 64 64) hst5
                (storedSecrets_tr5Clean_eq 64 64)
                (availableStates_tr5Clean_mem 64 64) (skippedKeyStored_tr5Clean_only 64 64))
            (by
              rw [runTrace_ss5Clean hp0, honestSaltsOf_ss5Clean hp0]
              exact dhKeysDisjoint_c1_real_of_not_le hc0 hReal0 hSpqr0 hp0 hex0_3.1
                (plaintextTerms_vis5Clean 64 64) (sendTerms_vis5Clean 64 64) hst5
                (storedSecrets_tr5Clean_eq 64 64)
                (availableStates_tr5Clean_mem 64 64) (skippedKeyStored_tr5Clean_only 64 64)))
      rw [← hsalts5] at hNoRecv5
      refine not_nextEventCollidesKeygen_prekey_promoted_of_noFullExplains rfl
        (ev5Kg_inp_eq_ev4Kg.trans ev4Kg_inp_cons) (by decide)
        parse_ev4Kg_cons skr_act_5 hexKg5 hNoRead5 hrepKg5 hNoFull hNoRecv5 ?_
      exact not_reselectCollisionOnKeygen_of_shift_rk_inj hc hcompat hexClean5.1
        hr5 hts5 shiftTermOk_m1.1 shiftTermOk_m1.2.2.1
        (parse_m1Clean 64) (macLenOk_computeMac _ _ _ _)
        (by
          rw [runTrace_ss5Clean hp0]
          exact rk_inj_c1_real hc0 hReal0 hSpqr0 hp0 hex0_3.1
            (availableStates_tr5Clean_mem 64 64) (skippedKeyStored_tr5Clean_only 64 64))

end Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.Nodes
