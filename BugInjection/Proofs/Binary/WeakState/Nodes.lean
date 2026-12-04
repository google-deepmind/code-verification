/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.KeygenShape
public import BugInjection.Historical.WeakState.Witness
public import BugInjection.Proofs.Binary.WeakState.Files
import BugInjection.Proofs.Binary.SkippedKeyReplay.NodesHelper
import BugInjection.Proofs.Binary.WeakState.NodesHelper
import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.CliBridge
import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealBsc
import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.TraceFacts
import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.Wire80
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealStep2

/-!
Machine-free directory-opaque `keygen` specification premise (`spec_half_keygen`, `(S)`) and coin
freshness (`coinsFresh_keygen`) of the direct-ELF `SignalSessionSecure` disproof for the
`Cheval26WeakStateIdx1Cli` witness `traceKg` under `cheval26-weak-state`. The companion direct-ELF
implementation half lives in `NodesPlaced`.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Disproofs.Impl.WeakState.Nodes

open scoped LibsignalBinary.Proofs.Common.RflKernel
open scoped DY.Libsignal.Composed
open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (filesOf)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.PQXDH.Refinement (PreKeyFields parsePreKeyWire wirePrekeyTag)
open DY.Libsignal.Composed.Refinement
  (Step honestSaltsOf plaintextTerms runTrace storedStates)
open DY.Libsignal.Composed.Refinement.Keygen
  (ActiveBobBaseKeyMatchesKg CliEventKg CoinsFreshKeygen activeBobBaseKeyKg realOpaqueSem)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Witnesses.Cheval26WeakStateIdx1Cli
  (keygenSetup setup trace traceKg)
open Symbolic.BugInjection.Disproofs.Impl.WeakState.Files (wsKgFilesA wsKgFilesB)
open Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.NodesHelper
  (dhFlipKeysOk5_newTerms_ev3 dhFlipKeysOk5_proxyRoots_a dhFlipKeysOk5_pts_clean
   dhFlipKeysOk5_sends_clean dhKeysDisjoint_ev3_real extraLeavesDisjoint_ev3_real
   noPostPqSt_tr3Clean not_memoCollisionOn_ev2_real shiftTermOk_ct shiftTermOk_ek shiftTermOk_m2
   shiftTermOk_newTerms_ev3 shiftTermOk_proxyRoots_all shiftTermOk_pts_clean
   shiftTermOk_sends_clean tr3Clean_net_25_26_44)
open Symbolic.BugInjection.Disproofs.Impl.WeakState.NodesHelper
  (dhFlipKeysOk_newTerms_ws6 dhFlipKeysOk_pts_ws6 dhFlipKeysOk_sends_ws6
   dhFlipKeysOk_storedStates_ws6 dhKeysDisjoint_ev6_ws_real explains_clean6_ws_real
   extraLeavesDisjoint_ev6_ws_real fitsPins_of_ws gClean6 noPostPqSt_tr6WsClean
   not_bobStartCollides_clean6_ws_real not_kyberMismatchOn_c2_gClean6_real
   not_memoCollisionOn_ev5_ws_real runTrace_ss6WsClean s4WsClean s5WsClean
   shiftTermOk_newTerms_ws6 shiftTermOk_pts_ws6 shiftTermOk_sends_ws6
   shiftTermOk_storedStates_ws6 shiftTermOk_x81Clean ss6WsClean vis6WsClean
   wsEv4CoinsLit wsEv4_coins_eq_lit wsEv4_input_eq_fast ws_setup_to_skr x81Clean
   x81Clean_mem_preKeyReps_ws_real x81Clean_msg)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge (cliEvents cliEvents_eq)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.TraceFacts
  (wire81Fast wireAt wireAt81_eq_fast)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.Wire80 (sendAt80_eq_fast wire80Fast)
open Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay
  (c1Fast c2Fast ev0CoinsLit ev0InFast ev0_coins_eq_lit ev0_input_eq_fast ev1_exit_eq_fast
   ev2_exit_eq_fast ev3_input_eq_fast explains_clean_ev012_real explains_prefix_real gClean
   honestSaltsOf_ss3Clean not_bobSessionStartCollides_c2_real oClean p_c2 parsePreKeyWire_ev3
   parse_m1Clean parse_m2Clean plaintextTerms_vis3Clean runTrace_ss3Clean s0Clean s1Clean s2Clean
   s3Clean sendTerms_vis3Clean ss3Clean storedStates_eq_of_parties storedStates_tr3Clean_eq
   vis3Clean)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (checkEventsCompat checkEventsCompatAt checkKeygenCompatLegacy
   cliSetupMatchesRealPinned_of_keygen keygenCompatLegacy_of_check realSpqrMatch_bridgeSem)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
  (explainsKeygen_to_legacy not_explainsKeygen_of_legacy)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
  (not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
  (noCollisionFromKg_clear noCollisionFromKg_init noCollisionFromKg_nil noCollisionFromKg_run
   noCollisionFromKg_send_of_legacy not_nextEventCollidesKeygen_prekey_start
   specHalfKeygen_of_noFull_and_noCol)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftExplain
  (checkBobBaseKeyConsistent explainsKeygen_of_shift preKeyRep_mem_of_shift)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol
  (isRecvReadStep not_kyberMismatchOnKeygen_of_shift not_readCollisionKeygen_of_no_recv_steps
   not_readCollisionKeygen_of_recvSplits not_stepReadsCollision_bobStart_of_shift recvSplits
   shiftPreKeyRep shift_context_of_explains stepsClean_of_bool)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
  (not_bobStartCollidesOrImplicitRejectsOnKeygen_of_shift_noOrd)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
  (StepsNetSafe macLenOk_computeMac)

private def dummyEv : RunEvent :=
  { party := "", cmd := .recv ⟨"", 0⟩, input := [], coins := [], exit := none }

private def wsEv0Kg : RunEvent := match traceKg with | .run e :: _ => e | _ => dummyEv
private def wsEv1Kg : RunEvent := match traceKg with | _ :: .run e :: _ => e | _ => dummyEv
private def wsEv2Kg : RunEvent := match traceKg with | _ :: _ :: .run e :: _ => e | _ => dummyEv
private def wsEv3Kg : RunEvent := match traceKg with | _ :: _ :: _ :: .run e :: _ => e | _ => dummyEv
private def wsEv4Kg : RunEvent := match traceKg with | _ :: _ :: _ :: _ :: _ :: .run e :: _ => e | _ => dummyEv
private def wsEv5Kg : RunEvent := match traceKg with | _ :: _ :: _ :: _ :: _ :: _ :: .run e :: _ => e | _ => dummyEv
private def wsEv6Kg : RunEvent := match traceKg with | _ :: _ :: _ :: _ :: _ :: _ :: _ :: .run e :: _ => e | _ => dummyEv

private theorem traceKg_eq :
    traceKg = [.run wsEv0Kg, .run wsEv1Kg, .run wsEv2Kg, .run wsEv3Kg, .clear "alice",
      .run wsEv4Kg, .run wsEv5Kg, .run wsEv6Kg] := rfl

private abbrev wsEv0 := Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev0
private abbrev wsEv1 := Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev1
private abbrev wsEv2 := Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev2
private abbrev wsEv3 := Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev3
private abbrev wsEv4 := Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev4
private abbrev wsEv5 := Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev5
private abbrev wsEv6 := Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev6

set_option maxRecDepth 200000 in
/-- Dual-list coin freshness for `Cheval26WeakStateIdx1Cli.keygenSetup` and `traceKg`. -/
theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg := by
  decide +kernel

set_option maxRecDepth 400000 in
private theorem ws_compat :
    checkKeygenCompatLegacy keygenSetup setup (filesOf wsKgFilesA) (filesOf wsKgFilesB) = true := by
  rfl_kernel

attribute [local irreducible] Symbolic.BugInjection.hexBytes in
private theorem wsEv0_fast :
    wsEv0 = {
      party := wsEv0.party, cmd := wsEv0.cmd,
      input := ev0InFast, coins := ev0CoinsLit, exit := wsEv0.exit } := by
  rw [← show wsEv0.input = ev0InFast from ev0_input_eq_fast,
      ← show wsEv0.coins = ev0CoinsLit from ev0_coins_eq_lit]

attribute [local irreducible] Symbolic.BugInjection.hexBytes in
private theorem wsEv1_fast :
    wsEv1 = {
      party := wsEv1.party, cmd := wsEv1.cmd,
      input := wsEv1.input, coins := wsEv1.coins, exit := some (0, c1Fast) } := by
  rw [← show wsEv1.exit = some (0, c1Fast) from ev1_exit_eq_fast]

attribute [local irreducible] Symbolic.BugInjection.hexBytes in
private theorem wsEv2_fast :
    wsEv2 = {
      party := wsEv2.party, cmd := wsEv2.cmd,
      input := wsEv2.input, coins := wsEv2.coins, exit := some (0, c2Fast) } := by
  rw [← show wsEv2.exit = some (0, c2Fast) from ev2_exit_eq_fast]

attribute [local irreducible] Symbolic.BugInjection.hexBytes in
private theorem wsEv3_fast :
    wsEv3 = {
      party := wsEv3.party, cmd := wsEv3.cmd,
      input := c2Fast, coins := wsEv3.coins, exit := wsEv3.exit } := by
  rw [← show wsEv3.input = c2Fast from ev3_input_eq_fast]

attribute [local irreducible] Symbolic.BugInjection.hexBytes in
private theorem wsEv4_fast :
    wsEv4 = {
      party := wsEv4.party, cmd := wsEv4.cmd,
      input := ev0InFast, coins := wsEv4CoinsLit, exit := wsEv4.exit } := by
  rw [← wsEv4_input_eq_fast, ← wsEv4_coins_eq_lit]

attribute [local irreducible] Symbolic.BugInjection.hexBytes in
private theorem wsEv5_fast :
    wsEv5 = {
      party := wsEv5.party, cmd := wsEv5.cmd,
      input := wsEv5.input, coins := wsEv5.coins, exit := some (0, wire80Fast) } := by
  have h : wsEv5.exit = some (0, wire80Fast) := congrArg (fun b => some (0, b)) sendAt80_eq_fast
  rw [← h]

attribute [local irreducible] Symbolic.BugInjection.hexBytes in
private theorem wsEv6_fast :
    wsEv6 = {
      party := wsEv6.party, cmd := wsEv6.cmd,
      input := wire81Fast, coins := wsEv6.coins, exit := wsEv6.exit } := by
  have h : wsEv6.input = wire81Fast := wireAt81_eq_fast
  rw [← h]

set_option maxRecDepth 400000 in
private theorem ws_events_compat_full :
    checkEventsCompat keygenSetup setup
      [.run wsEv0Kg, .run wsEv1Kg, .run wsEv2Kg, .run wsEv3Kg, .clear "alice",
       .run wsEv4Kg, .run wsEv5Kg, .run wsEv6Kg]
      [.run wsEv0, .run wsEv1, .run wsEv2, .run wsEv3, .run wsEv4, .run wsEv5, .run wsEv6] = true := by
  rw [wsEv0_fast, wsEv1_fast, wsEv2_fast, wsEv3_fast, wsEv4_fast, wsEv5_fast, wsEv6_fast]
  rfl_kernel

private theorem ws_events_compat_2 :
    checkEventsCompat keygenSetup setup [.run wsEv0Kg, .run wsEv1Kg] [.run wsEv0, .run wsEv1] = true := by
  have h := ws_events_compat_full
  simp only [checkEventsCompat, checkEventsCompatAt, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, h.2.1, trivial⟩

private theorem ws_events_compat_3 :
    checkEventsCompat keygenSetup setup
      [.run wsEv0Kg, .run wsEv1Kg, .run wsEv2Kg] [.run wsEv0, .run wsEv1, .run wsEv2] = true := by
  have h := ws_events_compat_full
  simp only [checkEventsCompat, checkEventsCompatAt, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, trivial⟩

private theorem ws_events_compat_5 :
    checkEventsCompat keygenSetup setup
      [.run wsEv0Kg, .run wsEv1Kg, .run wsEv2Kg, .run wsEv3Kg, .clear "alice", .run wsEv4Kg]
      [.run wsEv0, .run wsEv1, .run wsEv2, .run wsEv3, .run wsEv4] = true := by
  have h := ws_events_compat_full
  simp only [checkEventsCompat, checkEventsCompatAt, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, trivial⟩

private theorem ws_events_compat_6 :
    checkEventsCompat keygenSetup setup
      [.run wsEv0Kg, .run wsEv1Kg, .run wsEv2Kg, .run wsEv3Kg, .clear "alice",
       .run wsEv4Kg, .run wsEv5Kg]
      [.run wsEv0, .run wsEv1, .run wsEv2, .run wsEv3, .run wsEv4, .run wsEv5] = true := by
  have h := ws_events_compat_full
  simp only [checkEventsCompat, checkEventsCompatAt, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, trivial⟩

/-! ## PreKey Parsing & Structural Prefix Checks -/

private theorem wsEv3Kg_inp_cons : wsEv3Kg.input = wirePrekeyTag :: wsEv3Kg.input.tail := by rfl_kernel
private theorem wsEv6Kg_inp_cons : wsEv6Kg.input = wirePrekeyTag :: wsEv6Kg.input.tail := by rfl_kernel

private theorem wsEv3Kg_parses :
    (parsePreKeyWire (wirePrekeyTag :: wsEv3Kg.input.tail)).isSome = true := by rfl_kernel
private def p_40Kg : PreKeyFields :=
  (parsePreKeyWire (wirePrekeyTag :: wsEv3Kg.input.tail)).get wsEv3Kg_parses
private theorem parse_wsEv3Kg_cons :
    parsePreKeyWire (wirePrekeyTag :: wsEv3Kg.input.tail) = some p_40Kg :=
  (Option.some_get wsEv3Kg_parses).symm

private theorem wsEv6Kg_parses :
    (parsePreKeyWire (wirePrekeyTag :: wsEv6Kg.input.tail)).isSome = true := by rfl_kernel
private def p_81Kg : PreKeyFields :=
  (parsePreKeyWire (wirePrekeyTag :: wsEv6Kg.input.tail)).get wsEv6Kg_parses
private theorem parse_wsEv6Kg_cons :
    parsePreKeyWire (wirePrekeyTag :: wsEv6Kg.input.tail) = some p_81Kg :=
  (Option.some_get wsEv6Kg_parses).symm

private theorem wire81Fast_parses : (parsePreKeyWire wire81Fast).isSome = true := by rfl_kernel
private def p_81 : PreKeyFields := (parsePreKeyWire wire81Fast).get wire81Fast_parses
private theorem parse_wire81 : parsePreKeyWire (wireAt 81) = some p_81 := by
  rw [wireAt81_eq_fast]
  exact (Option.some_get wire81Fast_parses).symm

private theorem p_40Kg_compat_facts :
    p_40Kg.baseKey = p_c2.baseKey ∧
    p_40Kg.kyberCiphertext = p_c2.kyberCiphertext ∧
    p_40Kg.message = p_c2.message ∧
    p_40Kg.version = p_c2.version ∧
    p_40Kg.identityKey = p_c2.identityKey ∧
    p_40Kg.inner = p_c2.inner ∧
    p_40Kg.signedPreKeyId = 1#32 ∧
    p_40Kg.kyberPreKeyId = some 1#32 ∧
    p_40Kg.preKeyId = none :=
  ⟨by rfl_kernel, by rfl_kernel, by rfl_kernel, by rfl_kernel, by rfl_kernel,
   by rfl_kernel, by rfl_kernel, by rfl_kernel, by rfl_kernel⟩

private theorem p_81Kg_compat_facts :
    p_81Kg.baseKey = p_81.baseKey ∧
    p_81Kg.kyberCiphertext = p_81.kyberCiphertext ∧
    p_81Kg.message = p_81.message ∧
    p_81Kg.version = p_81.version ∧
    p_81Kg.identityKey = p_81.identityKey ∧
    p_81Kg.inner = p_81.inner ∧
    p_81Kg.signedPreKeyId = 1#32 ∧
    p_81Kg.kyberPreKeyId = some 1#32 ∧
    p_81Kg.preKeyId = none :=
  ⟨by rfl_kernel, by rfl_kernel, by rfl_kernel, by rfl_kernel, by rfl_kernel,
   by rfl_kernel, by rfl_kernel, by rfl_kernel, by rfl_kernel⟩

private theorem ws_bobBk_3 :
    checkBobBaseKeyConsistent keygenSetup [.run wsEv0Kg, .run wsEv1Kg, .run wsEv2Kg] = true := by
  rfl_kernel

private theorem ws_bobBk_6 :
    checkBobBaseKeyConsistent keygenSetup
      [.run wsEv0Kg, .run wsEv1Kg, .run wsEv2Kg, .run wsEv3Kg, .clear "alice",
       .run wsEv4Kg, .run wsEv5Kg] = true := by
  rfl_kernel

private theorem ws_notAct_3_bool :
    (activeBobBaseKeyKg keygenSetup [.run wsEv0Kg, .run wsEv1Kg, .run wsEv2Kg] ==
      some (p_40Kg.baseKey.take 33)) = false := by
  rfl_kernel

private theorem ws_notAct_3 :
    ¬ ActiveBobBaseKeyMatchesKg
        (activeBobBaseKeyKg keygenSetup [.run wsEv0Kg, .run wsEv1Kg, .run wsEv2Kg]) p_40Kg := by
  intro ⟨heq, _⟩
  have h := ws_notAct_3_bool
  rw [heq, beq_self_eq_true] at h
  cases h

private theorem ws_notAct_6_bool :
    (activeBobBaseKeyKg keygenSetup
      [.run wsEv0Kg, .run wsEv1Kg, .run wsEv2Kg, .run wsEv3Kg, .clear "alice",
       .run wsEv4Kg, .run wsEv5Kg] ==
      some (p_81Kg.baseKey.take 33)) = false := by
  rfl_kernel

private theorem ws_notAct_6 :
    ¬ ActiveBobBaseKeyMatchesKg
        (activeBobBaseKeyKg keygenSetup
          [.run wsEv0Kg, .run wsEv1Kg, .run wsEv2Kg, .run wsEv3Kg, .clear "alice",
           .run wsEv4Kg, .run wsEv5Kg]) p_81Kg := by
  intro ⟨heq, _⟩
  have h := ws_notAct_6_bool
  rw [heq, beq_self_eq_true] at h
  cases h

private theorem wsEv2Kg_inp_eq : wsEv2Kg.input = wsEv2.input := by decide +kernel
private theorem wsEv2Kg_len32 : wsEv2Kg.input.length ≠ 32 := by decide +kernel
private theorem wsEv2Kg_len64 : wsEv2Kg.input.length ≠ 64 := by decide +kernel

private theorem wsEv5Kg_inp_eq : wsEv5Kg.input = wsEv5.input := by decide +kernel
private theorem wsEv5Kg_len32 : wsEv5Kg.input.length ≠ 32 := by decide +kernel
private theorem wsEv5Kg_len64 : wsEv5Kg.input.length ≠ 64 := by decide +kernel

private theorem ss3Clean_clean : ∀ s ∈ ss3Clean 64 64,
    BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe.IsCleanShiftStep s :=
  stepsClean_of_bool (by decide)

private theorem ss6WsClean_clean : ∀ s ∈ ss6WsClean,
    BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe.IsCleanShiftStep s :=
  stepsClean_of_bool (by decide)

private theorem ss3Clean_netSafe : StepsNetSafe (ss3Clean 64 64) := by
  intro s hs msg hm
  simp only [ss3Clean, s0Clean, s1Clean, s2Clean, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> cases hm

private theorem ss6WsClean_netSafe : StepsNetSafe ss6WsClean := by
  intro s hs msg hm
  simp only [ss6WsClean, s0Clean, s1Clean, s2Clean, s3Clean, s4WsClean, s5WsClean,
    List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> cases hm

private theorem ss3Clean_no_recv : ∀ s ∈ ss3Clean 64 64, isRecvReadStep s = false := by
  intro s hs
  simp only [ss3Clean, s0Clean, s1Clean, s2Clean, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> rfl

private theorem recvSplits_ss6WsClean :
    recvSplits ss6WsClean = [(ss3Clean 64 64, s3Clean, [s4WsClean, s5WsClean])] := rfl

/-! ## `spec_half_keygen` -/

/-- `Cheval26WeakStateIdx1Cli.traceKg` admits no valid symbolic explanation or collision excuse
under `cliCompShapeKeygen` for any ELF image `elf`, interpretation, and record state permitted by
`KeygenFitsPinned keygenSetup (filesOf wsKgFilesA) (filesOf wsKgFilesB) elf`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf wsKgFilesA) (filesOf wsKgFilesB) elf)
      traceKg := by
  have hcompat0 := keygenCompatLegacy_of_check ws_compat
  refine specHalfKeygen_of_noFull_and_noCol (fun _ _ hfit => hfit.1) ?_ ?_
  · -- Full trace refutation via `ForwardProj` + `RealBsc.spec_half_real_spqr`
    intro interp r hfit g ss vis hex
    obtain ⟨_, hks, hdirA, hdirB, hc, hreal⟩ := hfit
    rcases r with ⟨ks, kb⟩; dsimp only at hks hdirA hdirB; subst hks
    have hcompat := hdirA ▸ hdirB ▸ hcompat0
    refine not_explainsKeygen_of_legacy hc hreal hcompat
      (by rw [traceKg_eq, ← cliEvents_eq]; exact ws_events_compat_full)
      (fun interp' r0 S g0 ss0 vis0 hfit0 hSpqr hex0 =>
        (Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBsc.spec_half_real_spqr
          (interp', DY.Libsignal.Composed.Refinement.Cli.realCliHooks) r0 hfit0).2
          S hSpqr (Or.inl ⟨g0, ss0, vis0, hex0⟩))
      g ss vis hex
  · -- `NoCollisionFromKg` across all 7 calls + `.clear "alice"`
    intro interp r hfit
    obtain ⟨hKwf, hks, hdirA, hdirB, hc, hreal⟩ := hfit
    rcases r with ⟨ks, kb⟩; dsimp only at hKwf hks hdirA hdirB; subst hks
    have hcompat := hdirA ▸ hdirB ▸ hcompat0
    have hfit0 := cliSetupMatchesRealPinned_of_keygen hc hreal hcompat
    let interp0 := BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge.patchInterpForKeygen
      interp setup (DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberSeed keygenSetup.coinsB)
    let rec0 := Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.compRecordsReal interp0 setup
    have hp0 := fitsPins_of_ws hfit0
    have hSpqr0 := realSpqrMatch_bridgeSem interp keygenSetup
    have hc0 := hfit0.1.2.1
    have hReal0 := hfit0.1.2.2
    rw [traceKg_eq]
    -- Call 0 (`wsEv0Kg`, `.init`)
    refine noCollisionFromKg_init rfl ?_
    -- Call 1 (`wsEv1Kg`, `.send` `"first"`, 5B, zero prior send/recv)
    refine noCollisionFromKg_run (fun g ss vis hex =>
      not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv hc hreal hKwf rfl (Or.inl rfl)
        (evs₁Kg := [.run wsEv0Kg]) (ev := wsEv1Kg) (by decide) rfl (by decide) hex) ?_
    -- Call 2 (`wsEv2Kg`, `.send` `"second"`, 6B)
    refine noCollisionFromKg_send_of_legacy hc hreal hcompat ws_events_compat_2
      rfl wsEv2Kg_len32 wsEv2Kg_len64
      (fun interp' r0 S g0 ss0 vis0 hfit' _ hex0 hσ =>
        not_memoCollisionOn_ev2_real (ws_setup_to_skr hfit') hex0 (hσ.trans wsEv2Kg_inp_eq)) ?_
    -- Call 3 (`wsEv3Kg`, fresh PreKey `wireAt 40`, `bobStart`)
    refine noCollisionFromKg_run (fun g ss vis hex => ?_) ?_
    · have hPub := hex.1
      obtain ⟨M3, hp_proj3⟩ := explainsKeygen_to_legacy hc hreal hcompat ws_events_compat_3 hex
      let g0_3 := BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjDefs.projGhost
        { interp := interp, ks := keygenSetup, w := setup, gN := g, M := M3 }
      have hex0_3 := hp_proj3.hExp0
      obtain ⟨hexClean3, hrep0_3⟩ := explains_clean_ev012_real hc0 hReal0 hSpqr0 hp0 hex0_3
      obtain ⟨hr3, _, hsalts3, hsalts3_ok, hpref0_3, hprefN_3⟩ :=
        shift_context_of_explains hcompat ss3Clean_clean ss3Clean_netSafe hexClean3
      have hexKg3 := explainsKeygen_of_shift hc hreal hKwf hPub hcompat ws_events_compat_3
        ws_bobBk_3 ss3Clean_netSafe hexClean3
      have hNoRead3 := not_readCollisionKeygen_of_no_recv_steps
        (interp := interp) (kemKeyGen := CryptoGames.MLKEM.kyber1024KeyPair)
        (ks := keygenSetup) (S := realOpaqueSem interp)
        (g := BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore.shiftGhost
          keygenSetup 22 12 (gClean g0_3))
        (L₀ := 22) (Δ := 12) (evsKg := [.run wsEv0Kg, .run wsEv1Kg, .run wsEv2Kg]) ss3Clean_no_recv
      have hfacts40 := p_40Kg_compat_facts
      have hrepKg3 :
          shiftPreKeyRep 22 12 ⟨oClean.ek, oClean.ct, Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.m2Clean 64 64⟩ ∈
            DY.Libsignal.Composed.Refinement.Keygen.preKeyRepresentationsOnKeygen interp keygenSetup
              (realOpaqueSem interp)
              (BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore.shiftGhost
                keygenSetup 22 12 (gClean g0_3))
              (DY.Libsignal.Composed.Refinement.Keygen.runTraceN keygenSetup
                ((ss3Clean 64 64).map
                  (BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace.shiftStep 22 12)))
              (wirePrekeyTag :: wsEv3Kg.input.tail) :=
        preKeyRep_mem_of_shift hc hcompat hexClean3.1 hr3
          shiftTermOk_ek.2.2.1 shiftTermOk_ct.2.2.1 shiftTermOk_m2.2.2.1
          (fun m hm => by
            rw [parse_m2Clean] at hm; injection hm with hm; subst hm
            exact macLenOk_computeMac _ _ _ _)
          (fun p0 hp0 _ => by
            have heq : p0 = p_c2 := Option.some.inj (hp0.symm.trans parsePreKeyWire_ev3)
            subst heq
            exact ⟨p_40Kg, parse_wsEv3Kg_cons, hfacts40.1, hfacts40.2.1, hfacts40.2.2.1,
              hfacts40.2.2.2.1, hfacts40.2.2.2.2.1, hfacts40.2.2.2.2.2.1,
              hfacts40.2.2.2.2.2.2.1, hfacts40.2.2.2.2.2.2.2.1,
              Or.inl ⟨hfacts40.2.2.2.2.2.2.2.2, by decide⟩⟩)
          hrep0_3
      have hNoBob3 := not_bobStartCollidesOrImplicitRejectsOnKeygen_of_shift_noOrd hc hreal hPub hcompat
        hexClean3.1 hpref0_3 hprefN_3 hr3
        (fun i hi => by rw [runTrace_ss3Clean hp0]; exact noPostPqSt_tr3Clean i hi)
        hfacts40.2.2.2.2.2.2.2.1 (Or.inl ⟨hfacts40.2.2.2.2.2.2.2.2, by decide⟩)
        (congrArg (List.take 33) hfacts40.1) hfacts40.2.1 hfacts40.2.2.2.2.2.1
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
      exact not_nextEventCollidesKeygen_prekey_start rfl wsEv3Kg_inp_cons (by decide)
        parse_wsEv3Kg_cons ws_notAct_3 hexKg3 hNoRead3 hrepKg3 hNoBob3
    -- `.clear "alice"`
    refine noCollisionFromKg_clear ?_
    -- Call 4 (`wsEv4Kg`, `.init`)
    refine noCollisionFromKg_init rfl ?_
    -- Call 5 (`wsEv5Kg`, `.send` `"other"`, 5B)
    refine noCollisionFromKg_send_of_legacy hc hreal hcompat ws_events_compat_5
      rfl wsEv5Kg_len32 wsEv5Kg_len64
      (fun interp' r0 S g0 ss0 vis0 hfit' _ hex0 hσ =>
        not_memoCollisionOn_ev5_ws_real hfit' hex0 (hσ.trans wsEv5Kg_inp_eq)) ?_
    -- Call 6 (`wsEv6Kg`, final fresh PreKey `wireAt 81`, `bobStart`)
    refine noCollisionFromKg_run (fun g ss vis hex => ?_) noCollisionFromKg_nil
    · have hPub := hex.1
      obtain ⟨M6, hp_proj6⟩ := explainsKeygen_to_legacy hc hreal hcompat ws_events_compat_6 hex
      let g0_6 := BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjDefs.projGhost
        { interp := interp, ks := keygenSetup, w := setup, gN := g, M := M6 }
      have hex0_6 := hp_proj6.hExp0
      obtain ⟨_, _, hex0_3⟩ := explains_prefix_real
        (evs₁ := [.run wsEv0, .run wsEv1, .run wsEv2])
        (evs₂ := [.run wsEv3, .run wsEv4, .run wsEv5]) hex0_6
      have hexClean3 := (explains_clean_ev012_real hc0 hReal0 hSpqr0 hp0 hex0_3).1
      have hexClean6 := explains_clean6_ws_real hfit0 hSpqr0 hex0_3
      obtain ⟨hr3, _, _, _, _, _⟩ :=
        shift_context_of_explains hcompat ss3Clean_clean ss3Clean_netSafe hexClean3
      obtain ⟨hr6, _, hsalts6, hsalts6_ok, hpref0_6, hprefN_6⟩ :=
        shift_context_of_explains hcompat ss6WsClean_clean ss6WsClean_netSafe hexClean6
      have hexKg6 := explainsKeygen_of_shift hc hreal hKwf hPub hcompat ws_events_compat_6
        ws_bobBk_6 ss6WsClean_netSafe hexClean6
      have hfacts40 := p_40Kg_compat_facts
      have hNoKyber3_g6 := not_kyberMismatchOnKeygen_of_shift hc hreal hPub hcompat hexClean6.1
        hfacts40.2.2.2.2.2.2.2.1 hfacts40.2.1 shiftTermOk_ct.1 shiftTermOk_ct.2.2.1
        (not_kyberMismatchOn_c2_gClean6_real hfit0 hex0_3.1)
      have hNoRead6 :
          ¬ DY.Libsignal.Composed.Refinement.Keygen.ReadCollisionKeygen interp
              CryptoGames.MLKEM.kyber1024KeyPair keygenSetup (realOpaqueSem interp)
              (BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore.shiftGhost
                keygenSetup 22 12 (gClean6 g0_6))
              (ss6WsClean.map
                (BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace.shiftStep 22 12))
              [.run wsEv0Kg, .run wsEv1Kg, .run wsEv2Kg, .run wsEv3Kg, .clear "alice",
               .run wsEv4Kg, .run wsEv5Kg] := by
        refine not_readCollisionKeygen_of_recvSplits fun p hp evs₁ ev evs₂ vis₁N out hevs hcmd _ _ _ => ?_
        have hp_eq : p = (ss3Clean 64 64, s3Clean, [s4WsClean, s5WsClean]) := by
          rw [recvSplits_ss6WsClean, List.mem_singleton] at hp
          exact hp
        subst hp_eq
        obtain ⟨peer, hcmd'⟩ := hcmd
        have hev_eq : ev = wsEv3Kg := by
          rcases evs₁ with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, r⟩⟩⟩⟩⟩⟩⟩
          · simp only [List.nil_append, List.cons.injEq, CliEventKg.run.injEq] at hevs
            rcases hevs with ⟨rfl, _⟩; cases hcmd'
          · simp only [List.cons_append, List.nil_append, List.cons.injEq, CliEventKg.run.injEq] at hevs
            rcases hevs with ⟨_, rfl, _⟩; cases hcmd'
          · simp only [List.cons_append, List.nil_append, List.cons.injEq, CliEventKg.run.injEq] at hevs
            rcases hevs with ⟨_, _, rfl, _⟩; cases hcmd'
          · simp only [List.cons_append, List.nil_append, List.cons.injEq, CliEventKg.run.injEq] at hevs
            exact hevs.2.2.2.1.symm
          · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hevs
            cases hevs.2.2.2.2.1
          · simp only [List.cons_append, List.nil_append, List.cons.injEq, CliEventKg.run.injEq] at hevs
            rcases hevs with ⟨_, _, _, _, _, rfl, _⟩; cases hcmd'
          · simp only [List.cons_append, List.nil_append, List.cons.injEq, CliEventKg.run.injEq] at hevs
            rcases hevs with ⟨_, _, _, _, _, _, rfl, _⟩; cases hcmd'
          · simp only [List.cons_append, List.cons.injEq] at hevs
            exact absurd (List.append_eq_nil_iff.mp hevs.2.2.2.2.2.2.2.symm).2 (List.cons_ne_nil _ _)
        subst hev_eq
        refine not_stepReadsCollision_bobStart_of_shift hr3
          (by rw [wsEv3Kg_inp_cons]; exact parse_wsEv3Kg_cons)
          (by rw [runTrace_ss3Clean hp0]; exact tr3Clean_net_25_26_44.1)
          (by rw [runTrace_ss3Clean hp0]; exact tr3Clean_net_25_26_44.2.1)
          (by rw [runTrace_ss3Clean hp0]; exact tr3Clean_net_25_26_44.2.2)
          hNoKyber3_g6
      have hfacts81 := p_81Kg_compat_facts
      have hrep0_6 : x81Clean ∈
          DY.Libsignal.Composed.Refinement.preKeyRepresentationsOn interp0 rec0
            (BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge.bridgeSem interp keygenSetup)
            (gClean6 g0_6)
            (runTrace rec0 ss6WsClean) (wireAt 81) := by
        rw [runTrace_ss6WsClean hp0]
        exact x81Clean_mem_preKeyReps_ws_real hfit0 hSpqr0 hex0_3.1
      have hrepKg6 :
          shiftPreKeyRep 22 12 x81Clean ∈
            DY.Libsignal.Composed.Refinement.Keygen.preKeyRepresentationsOnKeygen interp keygenSetup
              (realOpaqueSem interp)
              (BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore.shiftGhost
                keygenSetup 22 12 (gClean6 g0_6))
              (DY.Libsignal.Composed.Refinement.Keygen.runTraceN keygenSetup
                (ss6WsClean.map
                  (BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace.shiftStep 22 12)))
              (wirePrekeyTag :: wsEv6Kg.input.tail) :=
        preKeyRep_mem_of_shift hc hcompat hexClean6.1 hr6
          shiftTermOk_x81Clean.1.2.2.1 shiftTermOk_x81Clean.2.1.2.2.1
          shiftTermOk_x81Clean.2.2.2.2.1
          (fun m hm => by
            rw [x81Clean_msg, parse_m1Clean] at hm; injection hm with hm; subst hm
            exact macLenOk_computeMac _ _ _ _)
          (fun p0 hp0 _ => by
            have heq : p0 = p_81 := Option.some.inj (hp0.symm.trans parse_wire81)
            subst heq
            exact ⟨p_81Kg, parse_wsEv6Kg_cons, hfacts81.1, hfacts81.2.1, hfacts81.2.2.1,
              hfacts81.2.2.2.1, hfacts81.2.2.2.2.1, hfacts81.2.2.2.2.2.1,
              hfacts81.2.2.2.2.2.2.1, hfacts81.2.2.2.2.2.2.2.1,
              Or.inl ⟨hfacts81.2.2.2.2.2.2.2.2, by decide⟩⟩)
          hrep0_6
      have hNoBob6 := not_bobStartCollidesOrImplicitRejectsOnKeygen_of_shift_noOrd hc hreal hPub hcompat
        hexClean6.1 hpref0_6 hprefN_6 hr6
        (fun i hi => by rw [runTrace_ss6WsClean hp0]; exact noPostPqSt_tr6WsClean i hi)
        hfacts81.2.2.2.2.2.2.2.1 (Or.inl ⟨hfacts81.2.2.2.2.2.2.2.2, by decide⟩)
        (congrArg (List.take 33) hfacts81.1) hfacts81.2.1 hfacts81.2.2.2.2.2.1
        hsalts6_ok (by rw [x81Clean_msg]; exact parse_m1Clean 64) (macLenOk_computeMac _ _ _ _)
        (by
          rw [runTrace_ss6WsClean hp0]
          exact shiftTermOk_newTerms_ws6 hp0 parse_wire81)
        (by
          rw [runTrace_ss6WsClean hp0]
          exact dhFlipKeysOk_newTerms_ws6 hp0 parse_wire81)
        shiftTermOk_sends_ws6
        dhFlipKeysOk_sends_ws6
        (fun ls hls => by
          rw [runTrace_ss6WsClean hp0] at hls
          exact shiftTermOk_storedStates_ws6 hp0 ls hls)
        (fun ls hls => by
          rw [runTrace_ss6WsClean hp0] at hls
          exact dhFlipKeysOk_storedStates_ws6 hp0 ls hls)
        shiftTermOk_pts_ws6
        dhFlipKeysOk_pts_ws6
        (by
          rw [runTrace_ss6WsClean hp0]
          exact not_bobStartCollides_clean6_ws_real hfit0 hSpqr0 hex0_3.1 parse_wire81)
        (by
          rw [runTrace_ss6WsClean hp0]
          exact extraLeavesDisjoint_ev6_ws_real hfit0 hSpqr0 hex0_3.1 parse_wire81)
        (by
          rw [runTrace_ss6WsClean hp0]
          exact dhKeysDisjoint_ev6_ws_real hfit0 hSpqr0 hex0_3.1 parse_wire81)
      rw [← hsalts6] at hNoBob6
      exact not_nextEventCollidesKeygen_prekey_start rfl wsEv6Kg_inp_cons (by decide)
        parse_wsEv6Kg_cons ws_notAct_6 hexKg6 hNoRead6 hrepKg6 hNoBob6

end Symbolic.BugInjection.Disproofs.Impl.WeakState.Nodes
