/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.KeygenShape
public import BugInjection.Mutants.Synthetic.Bug11.Witness
public import BugInjection.Proofs.Binary.DhRatchetNoSendStep.Files
import BugInjection.Proofs.Binary.DhRatchetNoSendStep.NodesHelper
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.NoPrefixExplains
import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.RecvCleanExplain
import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.RecvMemoBobStart
import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.RecvPeelPins
import DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Basic
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import Symbolic.Proofs.Tests.Shared.Composed.HonestSession

/-!
Machine-free directory-opaque `keygen` specification premise (`spec_half_keygen`, `(S)`) and coin
freshness (`coinsFresh_keygen`) of the direct-ELF `SignalSessionSecure` disproof for the
`DhRatchetNoSendStepCli` witness `traceKg` under `synthetic-dh-ratchet-no-send-step`. The companion
direct-ELF implementation half lives in `NodesPlaced`.
-/

public section

set_option autoImplicit false
set_option Elab.async false

namespace Symbolic.BugInjection.Disproofs.Impl.DhRatchetNoSendStep.Nodes

open scoped LibsignalBinary.Proofs.Common.RflKernel
open scoped DY.Libsignal.Composed
open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (filesOf)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.PQXDH.Refinement (PreKeyFields parsePreKeyWire wirePrekeyTag)
open DY.Libsignal.TripleRatchet (TRState parseTrSignalMsg)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement (Step honestSaltsOf plaintextTerms runTrace setupTrace
  storedSecrets storedStates)
open DY.Libsignal.Composed.Refinement.Keygen
  (ActiveBobBaseKeyMatchesKg CliEventKg CoinsFreshKeygen activeBobBaseKeyKg realOpaqueSem)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.DhRatchetNoSendStepCli
  (keygenSetup setup trace traceKg)
open Symbolic.BugInjection.Disproofs.Impl.DhRatchetNoSendStep.Files (dhKgFilesA dhKgFilesB)
open Symbolic.BugInjection.Disproofs.Impl.DhRatchetNoSendStep.NodesHelper
  (dhKeysDh dhKeysDisjoint_dhEv2 extraLeavesDisjoint_dhEv2 not_memoCollisionOn_dhEv3_real)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.NoPrefixExplains
  (dhEv0 dhEv1 dhEv2 dhEv3 dhEv4 not_explains_prefix4_real)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvPeelPins
  (dhEv0_coins_eq dhEv0_inp_eq dhEv1_coins_eq dhEv1_exit_eq dhEv1_inp_eq dhEv2_inp_cons
   dhEv2_inp_eq dhP0 dhP0_preKeyId parse_dhEv2_cons)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvCleanExplain
  (bobTrialTermsClean bobTrialTerms_clean2 bobTrials_clean2 gClean honestSaltsOf_ssClean2
   plaintextTerms_visClean2 runTrace_ssClean2 sendTerms_visClean2 ssClean2 storedSecretsClean
   storedSecrets_t6Clean storedStatesClean storedStates_t6Clean t6Clean visClean2 xClean)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoBobStart
  (encMac_clean_eq encOut_clean_eq encWire_clean_eq explains_clean2_real key0_eq keys1_eq
   not_bobStartCollides_clean2_real o1_eq pins_of_real_spqr stA0_eq xClean_mem_real)
open Symbolic.Proofs.Tests.Shared.Composed
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag (recvTailTerm stateAnchorPair trStateProxyRoots)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (checkEventsCompat checkEventsCompatAt checkKeygenCompatLegacy
   cliSetupMatchesRealPinned_of_keygen keygenCompatLegacy_of_check realSpqrMatch_bridgeSem)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
  (explainsKeygen_to_legacy not_explainsKeygen_of_legacy)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
  (not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
  (noCollisionFromKg_init noCollisionFromKg_of_noPrefixExplains noCollisionFromKg_run
   noCollisionFromKg_send_of_legacy not_nextEventCollidesKeygen_prekey_start
   specHalfKeygen_of_noFull_and_noCol)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
  (transparent_dhPk transparent_randTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftExplain
  (explainsKeygen_of_shift preKeyRep_mem_of_shift)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol
  (isRecvReadStep not_readCollisionKeygen_of_no_recv_steps shiftPreKeyRep shift_context_of_explains
   stepsClean_of_bool)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
  (DhFlipKeysOk ShiftTermOk dhFlipKeysOk_agree_dhPk dhFlipKeysOk_computeMac dhFlipKeysOk_concat
   dhFlipKeysOk_dhPk dhFlipKeysOk_hkdfBlock1 dhFlipKeysOk_hkdfBlock2 dhFlipKeysOk_hmac
   dhFlipKeysOk_kdfCk dhFlipKeysOk_kemEncap dhFlipKeysOk_kemPk dhFlipKeysOk_kemSS dhFlipKeysOk_lit
   dhFlipKeysOk_pqxdhIkm dhFlipKeysOk_pqxdhKdf dhFlipKeysOk_randTerm dhFlipKeysOk_serializedIk
   dhFlipKeysOk_spqrChainKey dhFlipKeysOk_spqrInit dhFlipKeysOk_spqrSend dhFlipKeysOk_sym
   dhFlipKeysOk_trHonestWireMsg dhFlipKeysOk_trMsgKeys dhFlipKeysOk_trStateProxyRoots
   not_bobStartCollidesOrImplicitRejectsOnKeygen_of_shift_noOrd shiftTermOk_agree_of_transparent
   shiftTermOk_computeMac shiftTermOk_concat shiftTermOk_createChain_of_transparent shiftTermOk_dhPk
   shiftTermOk_kdfCk shiftTermOk_kemEncap shiftTermOk_kemPk_16 shiftTermOk_kemSS shiftTermOk_lit
   shiftTermOk_pqxdhIkm shiftTermOk_pqxdhKdf shiftTermOk_randTerm_of_ok shiftTermOk_serializedIk
   shiftTermOk_spqrChainKey shiftTermOk_spqrInit shiftTermOk_spqrSend shiftTermOk_sym
   shiftTermOk_trHonestWireMsg shiftTermOk_trMsgKeys shiftTermOk_trStateProxyRoots)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
  (StepsNetSafe macLenOk_computeMac)

private def dummyRunEvent : RunEvent :=
  { party := "", cmd := .recv ⟨"", 0⟩, input := [], coins := [], exit := none }

private def dhEv0Kg : RunEvent :=
  match traceKg with | .run e :: _ => e | _ => dummyRunEvent
private def dhEv1Kg : RunEvent :=
  match traceKg with | _ :: .run e :: _ => e | _ => dummyRunEvent
private def dhEv2Kg : RunEvent :=
  match traceKg with | _ :: _ :: .run e :: _ => e | _ => dummyRunEvent
private def dhEv3Kg : RunEvent :=
  match traceKg with | _ :: _ :: _ :: .run e :: _ => e | _ => dummyRunEvent
private def dhEv4Kg : RunEvent :=
  match traceKg with | _ :: _ :: _ :: _ :: .run e :: _ => e | _ => dummyRunEvent

private theorem traceKg_eq :
    traceKg = [.run dhEv0Kg, .run dhEv1Kg, .run dhEv2Kg, .run dhEv3Kg, .run dhEv4Kg] := rfl

private theorem trace_eq :
    trace = [.run dhEv0, .run dhEv1, .run dhEv2, .run dhEv3, .run dhEv4] := rfl

set_option maxRecDepth 200000 in
/-- Dual-list coin freshness for `DhRatchetNoSendStepCli.keygenSetup` and `traceKg`. -/
theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg := by
  decide +kernel

set_option maxRecDepth 400000 in
private theorem dh_compat :
    checkKeygenCompatLegacy keygenSetup setup (filesOf dhKgFilesA) (filesOf dhKgFilesB) = true := by
  rfl_kernel

private theorem dhEv0_fast :
    dhEv0 = {
      party := dhEv0.party, cmd := dhEv0.cmd,
      input := Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvPeelPins.dhEv0InpFast,
      coins := Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvPeelPins.dhEv0CoinsFast,
      exit := dhEv0.exit } := by
  rw [← dhEv0_inp_eq, ← dhEv0_coins_eq]

private theorem dhEv1_fast :
    dhEv1 = {
      party := dhEv1.party, cmd := dhEv1.cmd,
      input := Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvPeelPins.dhEv1InpFast,
      coins := Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvPeelPins.dhEv1CoinsFast,
      exit := some (0, Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvPeelPins.dhEv1OutFast) } := by
  rw [← dhEv1_inp_eq, ← dhEv1_coins_eq, ← dhEv1_exit_eq]

private theorem dhEv2_fast :
    dhEv2 = {
      party := dhEv2.party, cmd := dhEv2.cmd,
      input := Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvPeelPins.dhEv1OutFast,
      coins := dhEv2.coins, exit := dhEv2.exit } := by
  rw [← dhEv2_inp_eq]

set_option maxRecDepth 400000 in
private theorem dh_events_compat_full :
    checkEventsCompat keygenSetup setup
      [.run dhEv0Kg, .run dhEv1Kg, .run dhEv2Kg, .run dhEv3Kg, .run dhEv4Kg]
      [.run dhEv0, .run dhEv1, .run dhEv2, .run dhEv3, .run dhEv4] = true := by
  rw [dhEv0_fast, dhEv1_fast, dhEv2_fast]
  rfl_kernel

private theorem dh_events_compat_2 :
    checkEventsCompat keygenSetup setup [.run dhEv0Kg, .run dhEv1Kg] [.run dhEv0, .run dhEv1] = true := by
  have h := dh_events_compat_full
  simp only [checkEventsCompat, checkEventsCompatAt, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, h.2.1, trivial⟩

private theorem dh_events_compat_3 :
    checkEventsCompat keygenSetup setup
      [.run dhEv0Kg, .run dhEv1Kg, .run dhEv2Kg]
      [.run dhEv0, .run dhEv1, .run dhEv2] = true := by
  have h := dh_events_compat_full
  simp only [checkEventsCompat, checkEventsCompatAt, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, trivial⟩

private theorem dh_events_compat_4 :
    checkEventsCompat keygenSetup setup
      [.run dhEv0Kg, .run dhEv1Kg, .run dhEv2Kg, .run dhEv3Kg]
      [.run dhEv0, .run dhEv1, .run dhEv2, .run dhEv3] = true := by
  have h := dh_events_compat_full
  simp only [checkEventsCompat, checkEventsCompatAt, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, trivial⟩

/-! ## Call 2 (`dhEv2Kg`) PreKey Parsing & Structural `ShiftTermOk` / `DhFlipKeysOk` Checks -/

private theorem dhEv2Kg_inp_cons : dhEv2Kg.input = wirePrekeyTag :: dhEv2Kg.input.tail := by
  rfl_kernel

private theorem dhEv2Kg_parses : (parsePreKeyWire (wirePrekeyTag :: dhEv2Kg.input.tail)).isSome = true := by
  rfl_kernel

private def dhP0Kg : PreKeyFields :=
  (parsePreKeyWire (wirePrekeyTag :: dhEv2Kg.input.tail)).get dhEv2Kg_parses

private theorem parse_dhEv2Kg_cons :
    parsePreKeyWire (wirePrekeyTag :: dhEv2Kg.input.tail) = some dhP0Kg :=
  (Option.some_get dhEv2Kg_parses).symm

private theorem dhP0Kg_compat_facts :
    dhP0Kg.baseKey = dhP0.baseKey ∧
    dhP0Kg.kyberCiphertext = dhP0.kyberCiphertext ∧
    dhP0Kg.message = dhP0.message ∧
    dhP0Kg.version = dhP0.version ∧
    dhP0Kg.identityKey = dhP0.identityKey ∧
    dhP0Kg.inner = dhP0.inner ∧
    dhP0Kg.signedPreKeyId = 1#32 ∧
    dhP0Kg.kyberPreKeyId = some 1#32 ∧
    dhP0Kg.preKeyId = none := by
  refine ⟨by rfl_kernel, by rfl_kernel, by rfl_kernel, by rfl_kernel,
    by rfl_kernel, by rfl_kernel, by rfl_kernel, by rfl_kernel, by rfl_kernel⟩

private theorem dh_bobBk_2 :
    BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftExplain.checkBobBaseKeyConsistent
      keygenSetup [.run dhEv0Kg, .run dhEv1Kg] = true := by
  rfl_kernel

private theorem dh_notAct_2_bool :
    (activeBobBaseKeyKg keygenSetup [.run dhEv0Kg, .run dhEv1Kg] ==
      some (dhP0Kg.baseKey.take 33)) = false := by
  rfl_kernel

private theorem dh_notAct_2 :
    ¬ ActiveBobBaseKeyMatchesKg (activeBobBaseKeyKg keygenSetup [.run dhEv0Kg, .run dhEv1Kg]) dhP0Kg := by
  intro ⟨heq, _⟩
  have h := dh_notAct_2_bool
  rw [heq, beq_self_eq_true] at h
  cases h

private theorem dhEv3Kg_inp_eq : dhEv3Kg.input = dhEv3.input := by decide +kernel
private theorem dhEv3Kg_len32 : dhEv3Kg.input.length ≠ 32 := by decide +kernel
private theorem dhEv3Kg_len64 : dhEv3Kg.input.length ≠ 64 := by decide +kernel

private theorem ssClean2_clean : ∀ s ∈ ssClean2 64,
    BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe.IsCleanShiftStep s :=
  stepsClean_of_bool (by decide)

private theorem ssClean2_netSafe : StepsNetSafe (ssClean2 64) := by
  intro s hs msg hm
  simp only [ssClean2, Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps.m0Of,
    Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvCleanExplain.m1Clean,
    List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> cases hm

private theorem ssClean2_no_recv : ∀ s ∈ ssClean2 64, isRecvReadStep s = false := by
  intro s hs
  simp only [ssClean2, Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps.m0Of,
    Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvCleanExplain.m1Clean,
    List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> rfl

private theorem dhFlipKeysOk_createChain_dhPk {P : DY.Bytes → Prop} {rk a b : DY.Bytes}
    (hrk : DhFlipKeysOk P rk) (ha : DhFlipKeysOk P a) (hb : DhFlipKeysOk P b)
    (ha_in : P a) (hb_in : P b) :
    DhFlipKeysOk P (DY.Libsignal.TripleRatchet.createChain rk (DY.DiffieHellman.dhPk a) b).1 ∧
    DhFlipKeysOk P (DY.Libsignal.TripleRatchet.createChain rk (DY.DiffieHellman.dhPk a) b).2 := by
  have hprk := dhFlipKeysOk_hmac hrk (dhFlipKeysOk_agree_dhPk ha hb ha_in hb_in)
  exact ⟨dhFlipKeysOk_hkdfBlock1 hprk (dhFlipKeysOk_lit P _),
         dhFlipKeysOk_hkdfBlock2 hprk (dhFlipKeysOk_lit P _)⟩

private theorem dh2_shiftTermOk_bundle :
    let o1 := Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoBobStart.o1Pure
    let stA0 := Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoBobStart.stA0Pure
    let key0 := Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoBobStart.key0Pure
    let wire := Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoBobStart.encWirePure 64
    let out := Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoBobStart.encOutPure 64
    ShiftTermOk o1.ek ∧ ShiftTermOk o1.ct ∧ ShiftTermOk out ∧
    ShiftTermOk o1.keys.rk ∧ ShiftTermOk o1.keys.ck ∧ ShiftTermOk o1.keys.pqr ∧
    ShiftTermOk stA0.myIk ∧ ShiftTermOk stA0.peerIk ∧ ShiftTermOk stA0.rk ∧
    ShiftTermOk stA0.dhs ∧ ShiftTermOk stA0.cks ∧
    ShiftTermOk (DY.Libsignal.TripleRatchet.kdfCk stA0.cks).1 ∧
    ShiftTermOk (DY.Libsignal.TripleRatchet.kdfCk stA0.cks).2 ∧
    ShiftTermOk stA0.sid ∧ ShiftTermOk stA0.spqr ∧
    ShiftTermOk (DY.Spqr.spqrSend stA0.spqr (DY.Libsignal.Composed.Refinement.randTerm 32 64)).1 ∧
    ShiftTermOk (DY.DiffieHellman.dhPk HonestSession.spkB) ∧
    ShiftTermOk key0 ∧ ShiftTermOk wire := by
  have hikA : ShiftTermOk HonestSession.ikA := shiftTermOk_randTerm_of_ok (by decide)
  have hikB : ShiftTermOk HonestSession.ikB := shiftTermOk_randTerm_of_ok (by decide)
  have hspkB : ShiftTermOk HonestSession.spkB := shiftTermOk_randTerm_of_ok (by decide)
  have hr22 : ShiftTermOk (DY.Libsignal.Composed.Refinement.randTerm 22 32) :=
    shiftTermOk_randTerm_of_ok (by decide)
  have hr23 : ShiftTermOk (DY.Libsignal.Composed.Refinement.randTerm 23 32) :=
    shiftTermOk_randTerm_of_ok (by decide)
  have hdhsA : ShiftTermOk HonestSession.dhsA := shiftTermOk_randTerm_of_ok (by decide)
  have hm0 : ShiftTermOk HonestSession.m0 := shiftTermOk_randTerm_of_ok (by decide)
  have hc32 : ShiftTermOk (DY.Libsignal.Composed.Refinement.randTerm 32 64) :=
    shiftTermOk_randTerm_of_ok (by decide)
  have htr_ikA := (transparent_randTerm 0 32).mpr (by decide)
  have htr_ikB := (transparent_randTerm 5 32).mpr (by decide)
  have htr_spkB := (transparent_randTerm 10 32).mpr (by decide)
  have htr_r22 := (transparent_randTerm 22 32).mpr (by decide)
  have htr_dhsA := (transparent_randTerm 24 32).mpr (by decide)
  have hpk_ikA := shiftTermOk_dhPk hikA
  have hpk_ikB := shiftTermOk_dhPk hikB
  have hpk_spkB := shiftTermOk_dhPk hspkB
  have hek := shiftTermOk_dhPk hr22
  have hpk_dhsA := shiftTermOk_dhPk hdhsA
  have hpqpk : ShiftTermOk (DY.PQKem.kemPk HonestSession.pqskB) := shiftTermOk_kemPk_16
  have hct : ShiftTermOk Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoBobStart.o1Pure.ct :=
    shiftTermOk_kemEncap hpqpk hr23
  have hikm : ShiftTermOk (DY.Libsignal.PQXDH.pqxdhIkm
      (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk HonestSession.spkB) HonestSession.ikA)
      (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk HonestSession.ikB) (DY.Libsignal.Composed.Refinement.randTerm 22 32))
      (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk HonestSession.spkB) (DY.Libsignal.Composed.Refinement.randTerm 22 32))
      none
      (DY.PQKem.kemEncap (DY.PQKem.kemPk HonestSession.pqskB) (DY.Libsignal.Composed.Refinement.randTerm 23 32)).2) :=
    shiftTermOk_pqxdhIkm
      (shiftTermOk_agree_of_transparent hpk_spkB hikA (transparent_dhPk.mpr htr_spkB) htr_ikA)
      (shiftTermOk_agree_of_transparent hpk_ikB hr22 (transparent_dhPk.mpr htr_ikB) htr_r22)
      (shiftTermOk_agree_of_transparent hpk_spkB hr22 (transparent_dhPk.mpr htr_spkB) htr_r22)
      (fun _ h => nomatch h)
      (shiftTermOk_kemSS hpqpk hr23)
  have hkdf := shiftTermOk_pqxdhKdf hikm
  have hcc := shiftTermOk_createChain_of_transparent hkdf.1 hpk_spkB hdhsA
    (transparent_dhPk.mpr htr_spkB) htr_dhsA
  have hmyIk := shiftTermOk_serializedIk hpk_ikA
  have hpeerIk := shiftTermOk_serializedIk hpk_ikB
  have hsid := shiftTermOk_concat hpk_dhsA hkdf.1
  have hspqr : ShiftTermOk Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoBobStart.stA0Pure.spqr :=
    shiftTermOk_spqrInit hkdf.2.2 (shiftTermOk_lit _)
  have hspqrSend := shiftTermOk_spqrSend hspqr hc32
  have hkck := shiftTermOk_kdfCk hcc.2
  have hkey0 : ShiftTermOk Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoBobStart.key0Pure :=
    shiftTermOk_spqrChainKey hkdf.2.2 (shiftTermOk_lit _) (shiftTermOk_lit _)
  have hmk := shiftTermOk_trMsgKeys hkey0 hkck.2
  have hwire : ShiftTermOk (Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoBobStart.encWirePure 64) :=
    shiftTermOk_trHonestWireMsg 0 0 hpk_dhsA (shiftTermOk_sym hmk.1 hmk.2.2 hm0) hspqrSend.2.2
  have hmac : ShiftTermOk (Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoBobStart.encMacPure 64) :=
    shiftTermOk_computeMac hmk.2.1 hmyIk hpeerIk hwire
  have hout : ShiftTermOk (Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoBobStart.encOutPure 64) :=
    shiftTermOk_concat hwire hmac
  exact ⟨hek, hct, hout, hkdf.1, hkdf.2.1, hkdf.2.2, hmyIk, hpeerIk, hcc.1, hdhsA, hcc.2,
    hkck.1, hkck.2, hsid, hspqr, hspqrSend.1, hpk_spkB, hkey0, hwire⟩

private theorem dh2_dhFlipKeysOk_bundle :
    let P := (· ∈ dhKeysDh)
    let o1 := Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoBobStart.o1Pure
    let stA0 := Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoBobStart.stA0Pure
    let key0 := Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoBobStart.key0Pure
    let wire := Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoBobStart.encWirePure 64
    let out := Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoBobStart.encOutPure 64
    DhFlipKeysOk P o1.ek ∧ DhFlipKeysOk P o1.ct ∧ DhFlipKeysOk P out ∧
    DhFlipKeysOk P o1.keys.rk ∧ DhFlipKeysOk P o1.keys.ck ∧ DhFlipKeysOk P o1.keys.pqr ∧
    DhFlipKeysOk P stA0.myIk ∧ DhFlipKeysOk P stA0.peerIk ∧ DhFlipKeysOk P stA0.rk ∧
    DhFlipKeysOk P stA0.dhs ∧ DhFlipKeysOk P stA0.cks ∧
    DhFlipKeysOk P (DY.Libsignal.TripleRatchet.kdfCk stA0.cks).1 ∧
    DhFlipKeysOk P (DY.Libsignal.TripleRatchet.kdfCk stA0.cks).2 ∧
    DhFlipKeysOk P stA0.sid ∧ DhFlipKeysOk P stA0.spqr ∧
    DhFlipKeysOk P (DY.Spqr.spqrSend stA0.spqr (DY.Libsignal.Composed.Refinement.randTerm 32 64)).1 ∧
    DhFlipKeysOk P (DY.DiffieHellman.dhPk HonestSession.spkB) ∧
    DhFlipKeysOk P key0 ∧ DhFlipKeysOk P wire := by
  let P := (· ∈ dhKeysDh)
  have hin_ikA : P HonestSession.ikA := by simp [P, dhKeysDh]
  have hin_ikB : P HonestSession.ikB := by simp [P, dhKeysDh]
  have hin_spkB : P HonestSession.spkB := by simp [P, dhKeysDh]
  have hin_r22 : P (DY.Libsignal.Composed.Refinement.randTerm 22 32) := by simp [P, dhKeysDh]
  have hin_dhsA : P HonestSession.dhsA := by simp [P, dhKeysDh]
  have hikA := dhFlipKeysOk_randTerm P 0 32
  have hikB := dhFlipKeysOk_randTerm P 5 32
  have hspkB := dhFlipKeysOk_randTerm P 10 32
  have hpqskB := dhFlipKeysOk_randTerm P 16 64
  have hr22 := dhFlipKeysOk_randTerm P 22 32
  have hr23 := dhFlipKeysOk_randTerm P 23 32
  have hdhsA := dhFlipKeysOk_randTerm P 24 32
  have hm0 := dhFlipKeysOk_randTerm P 31 32
  have hc32 := dhFlipKeysOk_randTerm P 32 64
  have hpk_ikA := dhFlipKeysOk_dhPk.mpr hikA
  have hpk_ikB := dhFlipKeysOk_dhPk.mpr hikB
  have hpk_spkB := dhFlipKeysOk_dhPk.mpr hspkB
  have hek := dhFlipKeysOk_dhPk.mpr hr22
  have hpk_dhsA := dhFlipKeysOk_dhPk.mpr hdhsA
  have hpqpk := dhFlipKeysOk_kemPk.mpr hpqskB
  have hct : DhFlipKeysOk P Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoBobStart.o1Pure.ct :=
    (dhFlipKeysOk_kemEncap (x := {
      pk := DY.PQKem.kemPk HonestSession.pqskB,
      entropy := DY.Libsignal.Composed.Refinement.randTerm 23 32 })).mpr ⟨hpqpk, hr23⟩
  have hss : DhFlipKeysOk P (DY.PQKem.kemEncap (DY.PQKem.kemPk HonestSession.pqskB)
      (DY.Libsignal.Composed.Refinement.randTerm 23 32)).2 :=
    (dhFlipKeysOk_kemSS (x := {
      pk := DY.PQKem.kemPk HonestSession.pqskB,
      entropy := DY.Libsignal.Composed.Refinement.randTerm 23 32 })).mpr ⟨hpqpk, hr23⟩
  have hikm : DhFlipKeysOk P (DY.Libsignal.PQXDH.pqxdhIkm
      (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk HonestSession.spkB) HonestSession.ikA)
      (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk HonestSession.ikB) (DY.Libsignal.Composed.Refinement.randTerm 22 32))
      (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk HonestSession.spkB) (DY.Libsignal.Composed.Refinement.randTerm 22 32))
      none
      (DY.PQKem.kemEncap (DY.PQKem.kemPk HonestSession.pqskB) (DY.Libsignal.Composed.Refinement.randTerm 23 32)).2) :=
    dhFlipKeysOk_pqxdhIkm
      (dhFlipKeysOk_agree_dhPk hspkB hikA hin_spkB hin_ikA)
      (dhFlipKeysOk_agree_dhPk hikB hr22 hin_ikB hin_r22)
      (dhFlipKeysOk_agree_dhPk hspkB hr22 hin_spkB hin_r22)
      (fun _ h => nomatch h) hss
  have hkdf := dhFlipKeysOk_pqxdhKdf hikm
  have hcc := dhFlipKeysOk_createChain_dhPk hkdf.1 hspkB hdhsA hin_spkB hin_dhsA
  have hmyIk := dhFlipKeysOk_serializedIk hpk_ikA
  have hpeerIk := dhFlipKeysOk_serializedIk hpk_ikB
  have hsid := dhFlipKeysOk_concat.mpr ⟨hpk_dhsA, hkdf.1⟩
  have hspqr : DhFlipKeysOk P Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoBobStart.stA0Pure.spqr :=
    (dhFlipKeysOk_spqrInit (x := {
      authKey := Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoBobStart.o1Pure.keys.pqr,
      params := DY.Libsignal.TripleRatchet.spqrA2B })).mpr ⟨hkdf.2.2, dhFlipKeysOk_lit P _⟩
  have hspqrSend := dhFlipKeysOk_spqrSend hspqr hc32
  have hkck := dhFlipKeysOk_kdfCk hcc.2
  have hkey0 : DhFlipKeysOk P Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoBobStart.key0Pure :=
    (dhFlipKeysOk_spqrChainKey (x := {
      authKey := Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoBobStart.o1Pure.keys.pqr,
      params := DY.Libsignal.TripleRatchet.spqrA2B,
      idx := DY.Literal.literalToBytes ⟨#[1, 0, 0, 0]⟩ })).mpr
      ⟨hkdf.2.2, dhFlipKeysOk_lit P _, dhFlipKeysOk_lit P _⟩
  have hmk := dhFlipKeysOk_trMsgKeys hkey0 hkck.2
  have hwire : DhFlipKeysOk P (Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoBobStart.encWirePure 64) :=
    dhFlipKeysOk_trHonestWireMsg 0 0 hpk_dhsA
      (dhFlipKeysOk_sym.mpr ⟨hmk.1, hmk.2.2, hm0⟩) hspqrSend.2.2
  have hmac : DhFlipKeysOk P (Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoBobStart.encMacPure 64) :=
    dhFlipKeysOk_computeMac hmk.2.1 hmyIk hpeerIk hwire
  have hout : DhFlipKeysOk P (Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoBobStart.encOutPure 64) :=
    dhFlipKeysOk_concat.mpr ⟨hwire, hmac⟩
  exact ⟨hek, hct, hout, hkdf.1, hkdf.2.1, hkdf.2.2, hmyIk, hpeerIk, hcc.1, hdhsA, hcc.2,
    hkck.1, hkck.2, hsid, hspqr, hspqrSend.1, hpk_spkB, hkey0, hwire⟩

private theorem shiftTermOk_newTerms_dh2 :
    ∀ u ∈ ([(xClean 64).ek, (xClean 64).ct, (xClean 64).msg] ++ bobTrialTermsClean 64),
      ShiftTermOk u := by
  obtain ⟨hek, hct, hout, hrk1, hck1, hpqr1, hmyIk, hpeerIk, _, _, hcks, hnck, hseed, _, _, _, _,
    hkey0, hwire⟩ := dh2_shiftTermOk_bundle
  have hzk : ShiftTermOk DY.Spqr.zeroKey := shiftTermOk_lit _
  have hmkZ := shiftTermOk_trMsgKeys hzk hseed
  have hmk0 := shiftTermOk_trMsgKeys hkey0 hseed
  intro u hu
  dsimp only [bobTrialTermsClean, xClean,
    Symbolic.BugInjection.Proofs.Common443.CompRFaithfulInner.encParsedMsg] at hu
  rw [encWire_clean_eq, encOut_clean_eq, o1_eq, keys1_eq, stA0_eq, key0_eq] at hu
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact hek
  · exact hct
  · exact hout
  · exact hrk1
  · exact hck1
  · exact hpqr1
  · exact hcks
  · exact hnck
  · exact hmkZ.1
  · exact hmkZ.2.1
  · exact hmkZ.2.2
  · exact shiftTermOk_computeMac hmkZ.2.1 hmyIk hpeerIk hwire
  · exact hmk0.1
  · exact hmk0.2.1
  · exact hmk0.2.2
  · exact shiftTermOk_computeMac hmk0.2.1 hmyIk hpeerIk hwire
  · exact shiftTermOk_randTerm_of_ok (by decide)

private theorem dhFlipKeysOk_newTerms_dh2 :
    ∀ u ∈ ([(xClean 64).ek, (xClean 64).ct, (xClean 64).msg] ++ bobTrialTermsClean 64),
      DhFlipKeysOk (· ∈ dhKeysDh) u := by
  obtain ⟨hek, hct, hout, hrk1, hck1, hpqr1, hmyIk, hpeerIk, _, _, hcks, hnck, hseed, _, _, _, _,
    hkey0, hwire⟩ := dh2_dhFlipKeysOk_bundle
  have hzk : DhFlipKeysOk (· ∈ dhKeysDh) DY.Spqr.zeroKey := dhFlipKeysOk_lit _ _
  have hmkZ := dhFlipKeysOk_trMsgKeys hzk hseed
  have hmk0 := dhFlipKeysOk_trMsgKeys hkey0 hseed
  intro u hu
  dsimp only [bobTrialTermsClean, xClean,
    Symbolic.BugInjection.Proofs.Common443.CompRFaithfulInner.encParsedMsg] at hu
  rw [encWire_clean_eq, encOut_clean_eq, o1_eq, keys1_eq, stA0_eq, key0_eq] at hu
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact hek
  · exact hct
  · exact hout
  · exact hrk1
  · exact hck1
  · exact hpqr1
  · exact hcks
  · exact hnck
  · exact hmkZ.1
  · exact hmkZ.2.1
  · exact hmkZ.2.2
  · exact dhFlipKeysOk_computeMac hmkZ.2.1 hmyIk hpeerIk hwire
  · exact hmk0.1
  · exact hmk0.2.1
  · exact hmk0.2.2
  · exact dhFlipKeysOk_computeMac hmk0.2.1 hmyIk hpeerIk hwire
  · exact dhFlipKeysOk_randTerm _ 31 32

private theorem shiftTermOk_sends_dh2 :
    ∀ u ∈ (((visClean2 64).filter (·.kind == .send)).flatMap (·.terms)), ShiftTermOk u := by
  obtain ⟨hek, hct, hout, _⟩ := dh2_shiftTermOk_bundle
  intro u hu
  rw [sendTerms_visClean2, o1_eq] at hu
  simp only [xClean, encOut_clean_eq, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl
  · exact hek
  · exact hct
  · exact hout

private theorem dhFlipKeysOk_sends_dh2 :
    ∀ u ∈ (((visClean2 64).filter (·.kind == .send)).flatMap (·.terms)),
      DhFlipKeysOk (· ∈ dhKeysDh) u := by
  obtain ⟨hek, hct, hout, _⟩ := dh2_dhFlipKeysOk_bundle
  intro u hu
  rw [sendTerms_visClean2, o1_eq] at hu
  simp only [xClean, encOut_clean_eq, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl
  · exact hek
  · exact hct
  · exact hout

private theorem shiftTermOk_storedStates_dh2 :
    ∀ ls ∈ storedStatesClean 64, ∀ r ∈ trStateProxyRoots ls, ShiftTermOk r := by
  obtain ⟨_, _, _, _, hck1, _, hmyIk, hpeerIk, hrk, hdhsA, hcks, hnck, _, hsid, hspqr, hspqr1,
    hpk_spkB, _, _⟩ := dh2_shiftTermOk_bundle
  intro ls hls
  dsimp only [storedStatesClean] at hls
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
  rcases hls with rfl | rfl
  · rw [stA0_eq]
    refine shiftTermOk_trStateProxyRoots _ hmyIk hpeerIk hrk hdhsA hcks hsid hspqr ?_
    intro c hc; rcases List.mem_singleton.mp hc with rfl; exact ⟨hpk_spkB, hck1⟩
  · unfold Symbolic.BugInjection.Proofs.Common443.Census443Defs.encSt
    rw [HonestSession.t5_length, stA0_eq]
    refine shiftTermOk_trStateProxyRoots _ hmyIk hpeerIk hrk hdhsA hnck hsid hspqr1 ?_
    intro c hc; rcases List.mem_singleton.mp hc with rfl; exact ⟨hpk_spkB, hck1⟩

private theorem dhFlipKeysOk_storedStates_dh2 :
    ∀ ls ∈ storedStatesClean 64, ∀ r ∈ trStateProxyRoots ls, DhFlipKeysOk (· ∈ dhKeysDh) r := by
  obtain ⟨_, _, _, _, hck1, _, hmyIk, hpeerIk, hrk, hdhsA, hcks, hnck, _, hsid, hspqr, hspqr1,
    hpk_spkB, _, _⟩ := dh2_dhFlipKeysOk_bundle
  intro ls hls
  dsimp only [storedStatesClean] at hls
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
  rcases hls with rfl | rfl
  · rw [stA0_eq]
    refine dhFlipKeysOk_trStateProxyRoots _ hmyIk hpeerIk hrk hdhsA hcks hsid hspqr ?_
    intro c hc; rcases List.mem_singleton.mp hc with rfl; exact ⟨hpk_spkB, hck1⟩
  · unfold Symbolic.BugInjection.Proofs.Common443.Census443Defs.encSt
    rw [HonestSession.t5_length, stA0_eq]
    refine dhFlipKeysOk_trStateProxyRoots _ hmyIk hpeerIk hrk hdhsA hnck hsid hspqr1 ?_
    intro c hc; rcases List.mem_singleton.mp hc with rfl; exact ⟨hpk_spkB, hck1⟩

private theorem pqSt_at?_ge_len (tr : DY.ExecTrace) {i : Nat} (hi : tr.length ≤ i) :
    tr.getLocalStateAt DY.Libsignal.PQXDH.PQXDHState i = none := by
  unfold DY.ExecTrace.getLocalStateAt DY.Trace.at?
  have hlt : ¬ i < tr.length := by omega
  simp [hlt]

private theorem pqSt_append_ne {E : Type} [DY.ExecTraceTypes.Has E]
    (tr : DY.ExecTrace) (e : E)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : DY.ExecTrace.Entry) :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState))) = none)
    {i : Nat} (hprev : DY.ExecTrace.getLocalStateAt DY.Libsignal.PQXDH.PQXDHState tr i = none) :
    DY.ExecTrace.getLocalStateAt DY.Libsignal.PQXDH.PQXDHState (tr.append e) i = none := by
  unfold DY.ExecTrace.getLocalStateAt at hprev ⊢
  by_cases hlt : i < tr.length
  · have hlt' : i < (tr.append e).length := by
      rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.length_append_entry_eq]; omega
    have hat : ((tr.append e).at? i :
        Option (DY.PersistentGlobalState.State.ExecEntryT
          (DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState))) = tr.at? i := by
      simp only [DY.Trace.at?, hlt, hlt', ↓reduceDIte]
      exact congrArg DY.TraceEntryHas.proj
        (DY.Trace.at_le tr (tr.append e) i hlt (DY.Trace.append_le tr e)).symm
    rw [hat]; exact hprev
  · by_cases heq : i = tr.length
    · subst heq
      have hat : ((tr.append e).at? tr.length :
          Option (DY.PersistentGlobalState.State.ExecEntryT
            (DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState))) = none := by
        rw [DY.Trace.append_eq_1]
        have hlt' : tr.length < (tr.snoc (DY.TraceEntryHas.inj e)).length := by
          rw [DY.Trace.length_eq_2]; omega
        simp only [DY.Trace.at?, hlt', DY.Trace.at_eq_2, ↓reduceDIte]
        exact hnone
      rw [hat]; rfl
    · have hge : (tr.append e).length ≤ i := by
        rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.length_append_entry_eq]; omega
      exact pqSt_at?_ge_len (tr.append e) hge

private theorem noPostPqSt_t6Clean :
    ∀ i, 22 ≤ i → (t6Clean 64).getLocalStateAt DY.Libsignal.PQXDH.PQXDHState i = none := by
  intro i hi
  have h4 : HonestSession.t4.getLocalStateAt DY.Libsignal.PQXDH.PQXDHState i = none :=
    pqSt_at?_ge_len HonestSession.t4 (by rw [HonestSession.t4_length]; exact hi)
  unfold t6Clean Symbolic.BugInjection.Proofs.Common443.Census443Defs.encNextTr
    Symbolic.BugInjection.Proofs.Common443.Census443Defs.encPreSaltTr
    HonestSession.t5 Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTr
    Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTrOpt
  dsimp only
  repeat apply pqSt_append_ne _ _ rfl
  exact h4

/-- `DhRatchetNoSendStepCli.traceKg` admits no valid symbolic explanation or collision excuse under
`cliCompShapeKeygen` for any ELF image `elf`, interpretation, and record state permitted by
`KeygenFitsPinned keygenSetup (filesOf dhKgFilesA) (filesOf dhKgFilesB) elf`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf dhKgFilesA) (filesOf dhKgFilesB) elf)
      traceKg := by
  rw [traceKg_eq]
  refine specHalfKeygen_of_noFull_and_noCol
    (fun _ _ hfit => hfit.1)
    (fun interp r hfit => ?_)
    (fun interp r hfit => ?_)
  · obtain ⟨_, hks, hdirA, hdirB, hc, hreal⟩ := hfit
    rcases r with ⟨ks, kb⟩; dsimp only at hks hdirA hdirB; subst hks
    have hcompat := hdirA ▸ hdirB ▸ keygenCompatLegacy_of_check dh_compat
    exact not_explainsKeygen_of_legacy hc hreal hcompat dh_events_compat_full
      fun interp' r0 S g ss vis hfit0 _ hex =>
        not_explains_prefix4_real r0 S g ss vis [.run dhEv4] hfit0.1.2.2 hfit0.2.2.1 hex
  · obtain ⟨hKwf, hks, hdirA, hdirB, hc, hreal⟩ := hfit
    rcases r with ⟨ks, kb⟩; dsimp only at hKwf hks hdirA hdirB; subst hks
    have hcompat := hdirA ▸ hdirB ▸ keygenCompatLegacy_of_check dh_compat
    -- Call 0: `alice init`
    refine noCollisionFromKg_init rfl ?_
    -- Call 1: `alice send` (19 bytes < 32, no prior send/recv)
    refine noCollisionFromKg_run (fun g ss vis hex =>
      not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv hc hreal hKwf rfl (Or.inl rfl)
        rfl rfl (by decide) hex) ?_
    -- Call 2: `bob recv` (fresh PreKey `bobStart`)
    refine noCollisionFromKg_run (fun g ss vis hex => ?_) ?_
    · have hfit0 := cliSetupMatchesRealPinned_of_keygen hc hreal hcompat
      have hSpqr := realSpqrMatch_bridgeSem interp keygenSetup
      obtain ⟨_, hp⟩ := explainsKeygen_to_legacy hc hreal hcompat dh_events_compat_2 hex
      obtain ⟨hpqpk, hck, hpqm⟩ := pins_of_real_spqr hfit0 hSpqr hp.hExp0.1
      have hex0 := explains_clean2_real hfit0 hp.hExp0 hpqpk hck hpqm
      have hexKg := explainsKeygen_of_shift hc hreal hKwf hex.1 hcompat dh_events_compat_2
        dh_bobBk_2 ssClean2_netSafe hex0
      obtain ⟨hr, _, hsalts, hsalts_ok, hpref0, hprefN⟩ :=
        shift_context_of_explains hcompat ssClean2_clean ssClean2_netSafe hex0
      have hparse0 := Symbolic.BugInjection.Proofs.Common443.CompRFaithfulInner.parseTrSignalMsg_encOut
        HonestSession.t5 HonestSession.stA0 64 33
      have hOkX : ShiftTermOk (xClean 64).ek ∧ ShiftTermOk (xClean 64).ct ∧
          ShiftTermOk (xClean 64).msg :=
        ⟨shiftTermOk_newTerms_dh2 _ (by simp),
         shiftTermOk_newTerms_dh2 _ (by simp),
         shiftTermOk_newTerms_dh2 _ (by simp)⟩
      have hRepKg : shiftPreKeyRep 22 12 (xClean 64) ∈
          DY.Libsignal.Composed.Refinement.Keygen.preKeyRepresentationsOnKeygen
            interp keygenSetup (realOpaqueSem interp)
            (BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore.shiftGhost
              keygenSetup 22 12 (gClean 64))
            (DY.Libsignal.Composed.Refinement.Keygen.runTraceN keygenSetup
              ((ssClean2 64).map (BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace.shiftStep 22 12)))
            (wirePrekeyTag :: dhEv2Kg.input.tail) := by
        refine preKeyRep_mem_of_shift (w := setup) hc hcompat hex0.1 hr
          hOkX.1.2.2.1 hOkX.2.1.2.2.1 hOkX.2.2.2.2.1
          (fun m hm => by
            dsimp only [xClean] at hm
            rw [hparse0] at hm; injection hm with hm; subst hm
            exact macLenOk_computeMac _ _ _ _)
          (fun p0 hp0 _ => by
            rw [parse_dhEv2_cons] at hp0; injection hp0 with hp0; subst hp0
            exact ⟨dhP0Kg, parse_dhEv2Kg_cons, dhP0Kg_compat_facts.1, dhP0Kg_compat_facts.2.1,
              dhP0Kg_compat_facts.2.2.1, dhP0Kg_compat_facts.2.2.2.1,
              dhP0Kg_compat_facts.2.2.2.2.1, dhP0Kg_compat_facts.2.2.2.2.2.1,
              dhP0Kg_compat_facts.2.2.2.2.2.2.1, dhP0Kg_compat_facts.2.2.2.2.2.2.2.1,
              Or.inl ⟨dhP0Kg_compat_facts.2.2.2.2.2.2.2.2, dhP0_preKeyId⟩⟩)
          (xClean_mem_real hfit0 hpqpk hck hpqm)
      have hNoBobKg := not_bobStartCollidesOrImplicitRejectsOnKeygen_of_shift_noOrd
        (w := setup) (dhKeys := dhKeysDh) (pKg := dhP0Kg) (p0 := dhP0) (x0 := xClean 64)
        hc hreal hex.1 hcompat hex0.1 hpref0 hprefN hr
        (fun i hi => by
          rw [runTrace_ssClean2 hfit0.2.2.1 hfit0.2.2.2 hfit0.1.1.2.1]
          exact noPostPqSt_t6Clean i hi)
        dhP0Kg_compat_facts.2.2.2.2.2.2.2.1
        (Or.inl ⟨dhP0Kg_compat_facts.2.2.2.2.2.2.2.2, dhP0_preKeyId⟩)
        (congrArg (List.take 33) dhP0Kg_compat_facts.1)
        dhP0Kg_compat_facts.2.1
        dhP0Kg_compat_facts.2.2.2.2.2.1
        hsalts_ok
        hparse0 (macLenOk_computeMac _ _ _ _)
        (by
          rw [runTrace_ssClean2 hfit0.2.2.1 hfit0.2.2.2 hfit0.1.1.2.1,
              bobTrials_clean2 hfit0.2.2.1 hfit0.2.2.2 hfit0.1.1.2.1 (t6Clean 64),
              honestSaltsOf_ssClean2 hfit0.2.2.1 hfit0.2.2.2 hfit0.1.1.2.1,
              bobTrialTerms_clean2]
          exact shiftTermOk_newTerms_dh2)
        (by
          rw [runTrace_ssClean2 hfit0.2.2.1 hfit0.2.2.2 hfit0.1.1.2.1,
              bobTrials_clean2 hfit0.2.2.1 hfit0.2.2.2 hfit0.1.1.2.1 (t6Clean 64),
              honestSaltsOf_ssClean2 hfit0.2.2.1 hfit0.2.2.2 hfit0.1.1.2.1,
              bobTrialTerms_clean2]
          exact dhFlipKeysOk_newTerms_dh2)
        shiftTermOk_sends_dh2
        dhFlipKeysOk_sends_dh2
        (by
          rw [runTrace_ssClean2 hfit0.2.2.1 hfit0.2.2.2 hfit0.1.1.2.1,
              storedStates_t6Clean hfit0.2.2.1 hfit0.2.2.2 hfit0.1.1.2.1]
          exact shiftTermOk_storedStates_dh2)
        (by
          rw [runTrace_ssClean2 hfit0.2.2.1 hfit0.2.2.2 hfit0.1.1.2.1,
              storedStates_t6Clean hfit0.2.2.1 hfit0.2.2.2 hfit0.1.1.2.1]
          exact dhFlipKeysOk_storedStates_dh2)
        (by
          intro u hu; rw [plaintextTerms_visClean2] at hu
          rcases List.mem_singleton.mp hu with rfl
          exact shiftTermOk_randTerm_of_ok (by decide))
        (by
          intro u hu; rw [plaintextTerms_visClean2] at hu
          rcases List.mem_singleton.mp hu with rfl
          exact dhFlipKeysOk_randTerm _ 31 32)
        (not_bobStartCollides_clean2_real hfit0 hpqpk hck hpqm)
        (extraLeavesDisjoint_dhEv2 hfit0.1.2.2 hfit0.2.2.1 hfit0.2.2.2 hfit0.1.1.2.1 hpqpk hck hpqm)
        (dhKeysDisjoint_dhEv2 hfit0.1.2.2 hfit0.2.2.1 hfit0.2.2.2 hfit0.1.1.2.1 hpqpk hck hpqm)
      rw [← hsalts] at hNoBobKg
      exact not_nextEventCollidesKeygen_prekey_start
        rfl dhEv2Kg_inp_cons (by decide) parse_dhEv2Kg_cons dh_notAct_2
        hexKg (not_readCollisionKeygen_of_no_recv_steps ssClean2_no_recv) hRepKg hNoBobKg
    -- Call 3: `bob send` (21 bytes)
    refine noCollisionFromKg_send_of_legacy hc hreal hcompat dh_events_compat_3
      rfl dhEv3Kg_len32 dhEv3Kg_len64
      (fun interp' r0 S g0 ss0 vis0 hfit0 hSpqr hex0 hpt =>
        not_memoCollisionOn_dhEv3_real interp' r0 S g0 ss0 vis0 hfit0 hSpqr hex0
          (hpt.trans dhEv3Kg_inp_eq)) ?_
    -- Call 4: `alice recv` (prefix of Calls 0..3 already has no `ExplainsKeygen`!)
    refine noCollisionFromKg_of_noPrefixExplains fun δ ev evs₂ hsplit g ss vis hex => ?_
    cases δ with
    | nil =>
      rw [List.append_nil] at hex
      exact not_explainsKeygen_of_legacy hc hreal hcompat dh_events_compat_4
        (fun interp' r0 S g0 ss0 vis0 hfit0 _ hex0 =>
          not_explains_prefix4_real r0 S g0 ss0 vis0 [] hfit0.1.2.2 hfit0.2.2.1 hex0)
        g ss vis hex
    | cons d δ' =>
      cases δ' <;> cases hsplit

end Symbolic.BugInjection.Disproofs.Impl.DhRatchetNoSendStep.Nodes
