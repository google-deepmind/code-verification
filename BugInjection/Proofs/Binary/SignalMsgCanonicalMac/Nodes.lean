/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.KeygenShape
public import BugInjection.Mutants.Synthetic.Bug13.Witness
public import BugInjection.Proofs.Binary.SignalMsgCanonicalMac.Files
import BugInjection.Proofs.Binary.SignalMsgCanonicalMac.NodesHelper
import BugInjection.Proofs.Spec.Common.KeygenImplHalf
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Dag7003States
import BugInjection.Proofs.Spec.SyntheticRecvCommon.PrefixPins7003
import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealClean4
import Symbolic.Proofs.Swarm.CREF.Sem
import Symbolic.Proofs.Tests.Shared.Composed.Runs

/-!
# Directory-Opaque `keygen` Spec-Half Disproof for `synthetic-signal-msg-canonical-mac`

Machine-free `keygen` specification premise (`spec_half_keygen`, `(S)`) and dual-list coin
freshness (`coinsFresh_keygen`) for `SignalMsgCanonicalMacCli.traceKg` under
`cliCompShapeKeygen` (`SignalSessionSecure`), lifted from the legacy real-primitive
clean-prefix disproof (`SyntheticSignalMsgCanonicalMac.{RealNoExplains,RealClean2,RealClean4}`)
via `KeygenSpecBridge.ShiftLift` (`withOpk = false`, `L₀ = 22, Δ = 12`).

The companion direct-ELF implementation half is `NodesPlaced.impl_half_elf`.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 400000

namespace Symbolic.BugInjection.Disproofs.Impl.SignalMsgCanonicalMac.Nodes

open scoped LibsignalBinary.Proofs.Common.RflKernel
open scoped DY.Libsignal.Composed
open Arm64.Process (ElfImage)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (filesOf)
open DY (ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.PQXDH.Refinement (PreKeyFields parsePreKeyWire wirePrekeyTag)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.TripleRatchet
  (TREvent TRSignalMsg TRState computeMac kdfCk parseTrSignalMsg trMsgKeys)
open DY.Libsignal.Composed.Refinement
  (Ghost KyberMismatchOn OpaqueSymbolSemantics ProtocolSetup Step VisEntry availableStates
   bobTrials gamma honestSaltsOf ownKeys plaintextTerms randTerm runTrace setupTrace
   storedRatchetKeys storedSecrets storedStates trialTerms whisperTrials)
open DY.Libsignal.Composed.Refinement.Keygen
  (CliEventKg CoinsFreshKeygen activeBobBaseKeyKg honestSaltsOfKeygen keygenLrKyberSeed
   realOpaqueSem runTraceN)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.SignalMsgCanonicalMacCli
  (keygenSetup setup traceKg)
open Symbolic.BugInjection.Disproofs.Impl.SignalMsgCanonicalMac.Files
  (smKgFilesA smKgFilesB)
open Symbolic.BugInjection.Disproofs.Impl.SignalMsgCanonicalMac.NodesShiftReady
  (ShiftTermReady not_bobStartCollidesOrImplicitRejectsOnKeygen_of_shift_ready
   not_recvCollisionOnKeygen_of_shift_ready shiftTermReady_computeMac shiftTermReady_lit
   shiftTermReady_rand_32 shiftTermReady_spqrRecvKey shiftTermReady_trMsgKeys
   shiftTermReady_trStateProxyRoots_oneRecv)
open Symbolic.BugInjection.Disproofs.Impl.SignalMsgCanonicalMac.NodesHelper
  (IsDhSk7003 bobTrials_clean2_m2_own_sub clean2_extraLeavesAndM3 clean4_extraLeavesAndM3
   not_memoCollisionOn_send_pt smTermsReady)
open Symbolic.BugInjection.Proofs.Common.KeygenImplHalf
  (evalFileListKg filesOf_eq_evalFileListKg)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned compRecordsReal)
open Symbolic.Swarm.CREF (b1_setupPublic_6)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (t4 t4_length t5 t5_length)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (parse_encMsg)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps (m0Of)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm (tRnd)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (gamma_randTerm_nz)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Nodes
  (cB'Pure dhsBPure encMsg1Pure encMsg3Pure encSig1Pure key0Pure key3Pure o1Pure pqMsg3Pure
   stA0Pure stA1Pure stB1Pure stB2Pure tMut4M2Pure wire4MutPure)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003States
  (pqSecrets7003 symDec_symEnc_mem_eq)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean2BobStart7003
  (bobTrials_clean2_exists eq_cons_tail_of_head? getMessageSentAt_le honestSaltsOf_ssClean2
   lastSent_t5_t6Clean m1Clean m1Clean_props p1Of parse_out1Of plaintextTerms_visClean2
   runTrace_ssClean2 sendTerms_visClean2 setupTrace_eq_t4 ssClean2 storedSecrets_append
   storedSecrets_t5 storedSecrets_t6Clean storedStates_t6Clean t5_sent_25_26 t6Clean visClean2
   xClean)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean3BobStart7003
  (m2Clean t6Clean_length)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac
  (honestSaltsOf_ssClean4 m3Clean noSkippedKeys_t8Clean plaintextTerms_visClean4 runTrace_ssClean4
   sendTerms_visClean4 ssClean4 storedSecrets_t8Clean storedStates_t8Clean t8Clean visClean4)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.Defs
  (body4M2Bytes bun0Raw_eq coins0Raw_eq coins1Raw_eq coins2Raw_eq coins3M2Raw_eq coins4M2Raw_eq
   ent0Bytes ev0 ev1_m2 ev2_m2 ev3_m2 ev4_m2 in4M2Bytes in4M2Raw_eq in4M2_split_eq m2Events
   out0Raw_eq out1M2Raw_eq out3M2Raw_eq pt1M2Bytes pt1M2Raw_eq pt3M2Bytes pt3M2Raw_eq
   pt_noncollision_m2)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealHelpers
  (not_kyberMismatchOn_of_kemEncap_bounded)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEval
  (kyber_decaps_7003 kyber_encaps_7003 kyber_lengths_7003)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealNoExplains
  (not_explains_real)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealClean2
  (explains_clean2_real gClean gClean_σ_facts ghostAndSemMatchSetup_gClean_real
   not_bobStartCollides_clean2_real xClean_mem_real)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealClean4Steps
  (ckBB0Pure explains_clean4_real mkCall4Bundle msgMut4Pure parseTrSignalMsg_tMut4M2Pure
   tMut4M2Pure_mem_recvReps_real whisperTrials_clean4_real)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealClean4
  (not_recvCollisionOn_clean4_real)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (KeygenCompatLegacy baseLen bridgeSem checkEventsCompat checkKeygenCompatLegacy
   cliSetupMatchesRealPinned_of_keygen extraDelta keygenCompatLegacy_of_check patchInterpForKeygen
   realSpqrMatch_bridgeSem)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
  (explainsKeygen_to_legacy not_explainsKeygen_of_legacy)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace
  (shiftStep shiftTraceRel_setup shiftVisEntry)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftStep (sim_steps)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
  (StepsNetSafe macLenOk_computeMac)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftExplain
  (checkBobBaseKeyConsistent checkBobBaseKeyConsistent_prefix explainsKeygen_of_shift
   preKeyRep_mem_of_shift recvRep_mem_of_shift stepsShiftOk_of_matchesEventsAt)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
  (noPostPqSt_of_storedSecrets_len)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol
  (not_kyberMismatchOnKeygen_of_shift
   not_readCollisionKeygen_of_no_recv_steps not_readCollisionKeygen_of_recvSplits
   not_reselectCollisionOnKeygen_of_shift_rk_inj
   not_stepReadsCollision_bobStart_of_shift shift_context_of_explains stepsClean_of_bool)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
  (noCollisionFromKg_init noCollisionFromKg_nil noCollisionFromKg_run
   noCollisionFromKg_send_of_legacy not_nextEventCollidesKeygen_prekey_start
   not_nextEventCollidesKeygen_whisper_of_noFullExplains specHalfKeygen_of_noFull_and_noCol)

/-! ## 1. Witness Event Projections & Kernel Certificates -/

private def evKgAt (i : Nat) : RunEvent :=
  match traceKg[i]? with
  | some (.run ev) => ev
  | _ => { party := "", cmd := .send ⟨"", 0⟩, input := [], coins := [], exit := none }

private theorem traceKg_eq :
    traceKg = [.run (evKgAt 0), .run (evKgAt 1), .run (evKgAt 2),
      .run (evKgAt 3), .run (evKgAt 4)] := rfl

/-- Dual-list coin freshness for `SignalMsgCanonicalMacCli.keygenSetup` and `traceKg`. -/
theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg := by
  decide +kernel

private theorem sm_compat :
    checkKeygenCompatLegacy keygenSetup setup (evalFileListKg smKgFilesA)
      (evalFileListKg smKgFilesB) = true := by
  rfl_kernel

private theorem sm_events_compat_full :
    checkEventsCompat keygenSetup setup traceKg m2Events = true := by
  unfold m2Events ev0 ev1_m2 ev2_m2 ev3_m2 ev4_m2
  rw [bun0Raw_eq, coins0Raw_eq, out0Raw_eq, pt1M2Raw_eq, coins1Raw_eq,
      out1M2Raw_eq, coins2Raw_eq, pt3M2Raw_eq, coins3M2Raw_eq, out3M2Raw_eq,
      in4M2Raw_eq, coins4M2Raw_eq]
  rfl_kernel

private theorem sm_events_compat_1 :
    checkEventsCompat keygenSetup setup [.run (evKgAt 0)] [.run ev0] = true := by
  unfold ev0
  rw [bun0Raw_eq, coins0Raw_eq, out0Raw_eq]
  rfl_kernel

private theorem sm_events_compat_2 :
    checkEventsCompat keygenSetup setup
      [.run (evKgAt 0), .run (evKgAt 1)] [.run ev0, .run ev1_m2] = true := by
  unfold ev0 ev1_m2
  rw [bun0Raw_eq, coins0Raw_eq, out0Raw_eq, pt1M2Raw_eq, coins1Raw_eq, out1M2Raw_eq]
  rfl_kernel

private theorem sm_events_compat_3 :
    checkEventsCompat keygenSetup setup
      [.run (evKgAt 0), .run (evKgAt 1), .run (evKgAt 2)]
      [.run ev0, .run ev1_m2, .run ev2_m2] = true := by
  unfold ev0 ev1_m2 ev2_m2
  rw [bun0Raw_eq, coins0Raw_eq, out0Raw_eq, pt1M2Raw_eq, coins1Raw_eq,
      out1M2Raw_eq, coins2Raw_eq]
  rfl_kernel

private theorem sm_events_compat_4 :
    checkEventsCompat keygenSetup setup
      [.run (evKgAt 0), .run (evKgAt 1), .run (evKgAt 2), .run (evKgAt 3)]
      [.run ev0, .run ev1_m2, .run ev2_m2, .run ev3_m2] = true := by
  unfold ev0 ev1_m2 ev2_m2 ev3_m2
  rw [bun0Raw_eq, coins0Raw_eq, out0Raw_eq, pt1M2Raw_eq, coins1Raw_eq,
      out1M2Raw_eq, coins2Raw_eq, pt3M2Raw_eq, coins3M2Raw_eq, out3M2Raw_eq]
  rfl_kernel

private theorem sm_bobBk_consistent :
    checkBobBaseKeyConsistent keygenSetup traceKg = true := by
  rfl_kernel

private theorem not_infix_of_mem_not_contains {b : BitVec 8} {pt coins : HwBytes}
    (hmem : b ∈ pt) (hnc : !(coins.contains b) = true) : ¬ (pt <:+: coins) := by
  rintro ⟨s, t, rfl⟩
  have hc : (s ++ pt ++ t).contains b = true :=
    List.contains_iff_mem.mpr (List.mem_append_left _ (List.mem_append_right _ hmem))
  rw [hc] at hnc
  cases hnc

private theorem ev1Kg_input_eq : (evKgAt 1).input = pt1M2Bytes := by
  rfl_kernel

private theorem ev3Kg_input_eq : (evKgAt 3).input = pt3M2Bytes := by
  rfl_kernel

private theorem ev4Kg_input_eq : (evKgAt 4).input = wireWhisperTag :: body4M2Bytes :=
  (show (evKgAt 4).input = in4M2Bytes by rfl_kernel).trans in4M2_split_eq.1

private theorem ev2Kg_head_eq : (evKgAt 2).input.head? = some wirePrekeyTag := by
  rfl_kernel

private def ev2KgBody : HwBytes := (evKgAt 2).input.tail

private theorem ev2Kg_input_eq : (evKgAt 2).input = wirePrekeyTag :: ev2KgBody :=
  eq_cons_tail_of_head? ev2Kg_head_eq

private theorem ev2Kg_parses : (parsePreKeyWire (wirePrekeyTag :: ev2KgBody)).isSome = true := by
  rfl_kernel

private def pKg1 : PreKeyFields := (parsePreKeyWire (wirePrekeyTag :: ev2KgBody)).get ev2Kg_parses

private theorem parse_ev2Kg : parsePreKeyWire (wirePrekeyTag :: ev2KgBody) = some pKg1 :=
  (Option.some_get ev2Kg_parses).symm

private theorem sm_pKg1_align :
    (pKg1.baseKey == (p1Of true).baseKey) &&
    (pKg1.kyberCiphertext == (p1Of true).kyberCiphertext) &&
    (pKg1.message == (p1Of true).message) &&
    (pKg1.version == (p1Of true).version) &&
    (pKg1.identityKey == (p1Of true).identityKey) &&
    (pKg1.inner == (p1Of true).inner) &&
    (pKg1.signedPreKeyId == 1#32) &&
    (pKg1.kyberPreKeyId == some 1#32) &&
    (pKg1.preKeyId == none) &&
    ((p1Of true).preKeyId == none) &&
    (activeBobBaseKeyKg keygenSetup [.run (evKgAt 0), .run (evKgAt 1)] == none) = true := by
  rfl_kernel

private theorem sm_pKg1_props :
    pKg1.baseKey = (p1Of true).baseKey ∧
    pKg1.kyberCiphertext = (p1Of true).kyberCiphertext ∧
    pKg1.message = (p1Of true).message ∧
    pKg1.version = (p1Of true).version ∧
    pKg1.identityKey = (p1Of true).identityKey ∧
    pKg1.inner = (p1Of true).inner ∧
    pKg1.signedPreKeyId = 1#32 ∧
    pKg1.kyberPreKeyId = some 1#32 ∧
    pKg1.preKeyId = none ∧
    (p1Of true).preKeyId = none ∧
    activeBobBaseKeyKg keygenSetup [.run (evKgAt 0), .run (evKgAt 1)] = none := by
  have h := sm_pKg1_align
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-! ## 2. No-Post-PQXDH, Kyber, & Ratchet-Key Helpers -/

private theorem storedSecrets_t4 : storedSecrets t4 = pqSecrets7003 := by
  have h45 : storedSecrets t5 = storedSecrets t4 := by
    unfold t5 Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTr
      Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTrOpt
    dsimp only
    simp only [storedSecrets_append]; repeat erw [List.append_nil]
  exact h45.symm.trans storedSecrets_t5

private theorem sm_noPostPqSt {r0 : ProtocolSetup} {tr0 : ExecTrace}
    (ha : r0.alice = "alice") (hb : r0.bob = "bob") (hopk : r0.withOpk = false)
    (hpref : setupTrace r0 ≤ tr0) (hsec : storedSecrets tr0 = pqSecrets7003) :
    ∀ i, baseLen false ≤ i → tr0.getLocalStateAt DY.Libsignal.PQXDH.PQXDHState i = none := by
  have hlen4 : (setupTrace r0).length = baseLen false := by
    rw [setupTrace_eq_t4 ha hb hopk, t4_length]; rfl
  have hsec0 : storedSecrets (setupTrace r0) = pqSecrets7003 := by
    rw [setupTrace_eq_t4 ha hb hopk]; exact storedSecrets_t4
  intro i hi
  exact noPostPqSt_of_storedSecrets_len hpref (by rw [hsec, hsec0]) i (hlen4.symm ▸ hi)

private theorem not_kyberMismatchOn_xClean_real {iw : Symbolic.BugInjection.cliCompShape.Interp}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} (p : PreKeyFields)
    (hFits : CliSetupMatchesRealPinned setup iw r) :
    ¬ KyberMismatchOn iw.1 r S gClean p (xClean 64) := by
  have hReal := hFits.1.2.2
  have hwf := hFits.1.1.1
  have ho6 : r.opaqueBytes r.pqpkPubTerm = setup.kyberPk := hFits.1.1.2.2.2.2.2.2.2.2.2.2.1
  have hksec : r.kyberSecB = setup.kyberSec := hFits.1.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h6_eq : r.pqpkPubTerm = DY.PQKem.kemPk (randTerm 16 64) := b1_setupPublic_6 r hwf.1
  have hxct : (xClean 64).ct = (DY.PQKem.kemEncap r.pqpkPubTerm (randTerm 23 32)).1 := by
    rw [h6_eq]; rfl
  have he_gam : gamma iw.1 S gClean (randTerm 23 32) = ent0Bytes := by
    rw [gamma_randTerm_nz iw.1 S gClean (by decide), gClean_σ_facts.2.2.2.2.2.2.2.1]
  exact not_kyberMismatchOn_of_kemEncap_bounded hReal hxct
    (by rw [ho6]; exact kyber_lengths_7003.1)
    (by rw [hksec]; exact kyber_lengths_7003.2.1)
    (by rw [he_gam]; exact kyber_lengths_7003.2.2.1)
    (by rw [ho6, he_gam]; exact kyber_encaps_7003)
    (by rw [hksec]; exact kyber_decaps_7003)

private theorem storedRatchetKeys_of_noSkippedKeys {r : ProtocolSetup} {tr : ExecTrace}
    (hno : Symbolic.BugInjection.Proofs.SyntheticRecvCommon.TraceState7003.NoSkippedKeys tr)
    (msg : TRSignalMsg) :
    storedRatchetKeys r tr msg =
      (availableStates r tr).flatMap fun st => st.toDRState.recv.map (·.ratchetKey) := by
  unfold storedRatchetKeys
  refine List.append_right_eq_self.mpr (List.filterMap_eq_nil_iff.mpr fun i _ => ?_)
  rcases he : tr.getEventAt TREvent i with _ | e
  · rfl
  · cases e with
    | SkippedKeyStored s pk n seed rIdx child => exact absurd he (hno i s pk n seed rIdx child)
    | _ => rfl

/-! ## 3. Main Theorem `spec_half_keygen` -/

/-- `SignalMsgCanonicalMacCli.traceKg` admits no valid symbolic explanation or collision excuse
under `cliCompShapeKeygen` for any ELF image `elf`, interpretation, and record state permitted by
`KeygenFitsPinned keygenSetup (filesOf smKgFilesA) (filesOf smKgFilesB) elf`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf smKgFilesA) (filesOf smKgFilesB) elf)
      traceKg := by
  have hA : filesOf smKgFilesA = evalFileListKg smKgFilesA :=
    funext (filesOf_eq_evalFileListKg (by decide))
  have hB : filesOf smKgFilesB = evalFileListKg smKgFilesB :=
    funext (filesOf_eq_evalFileListKg (by decide))
  have hcompat0 : KeygenCompatLegacy keygenSetup setup
      (filesOf smKgFilesA) (filesOf smKgFilesB) := by
    rw [hA, hB]
    exact keygenCompatLegacy_of_check sm_compat
  have hNoFull : ∀ interp (r : Symbolic.BugInjection.KeygenWitnessRec elf),
      KeygenFitsPinned keygenSetup (filesOf smKgFilesA) (filesOf smKgFilesB) elf interp r →
      ∀ g ss vis, ¬ DY.Libsignal.Composed.Refinement.Keygen.ExplainsKeygen
        interp CryptoGames.MLKEM.kyber1024KeyPair r.ks r.kb (realOpaqueSem interp) g ss vis traceKg := by
    intro interp r ⟨_, hks, hdA, hdB, hc, hreal⟩
    rcases r with ⟨ks, kb⟩
    dsimp only at hks hdA hdB
    subst hks
    have hcompat : KeygenCompatLegacy keygenSetup setup kb.rawDirA kb.rawDirB := by
      rw [hdA, hdB]; exact hcompat0
    exact not_explainsKeygen_of_legacy hc hreal hcompat sm_events_compat_full
      (fun _ _ _ _ _ _ hfits _ hex => not_explains_real hfits hex)
  refine specHalfKeygen_of_noFull_and_noCol (fun _ _ hf => hf.1) hNoFull ?_
  intro interp r ⟨hKwf, hks, hdA, hdB, hc, hreal⟩
  have hFull := hNoFull interp r ⟨hKwf, hks, hdA, hdB, hc, hreal⟩
  rcases r with ⟨ks, kb⟩
  dsimp only at hKwf hks hdA hdB hFull
  subst hks
  have hcompat : KeygenCompatLegacy keygenSetup setup kb.rawDirA kb.rawDirB := by
    rw [hdA, hdB]; exact hcompat0
  let interp' := patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB)
  let r0 := compRecordsReal interp' setup
  let S0 := bridgeSem interp keygenSetup
  have hfits0 := cliSetupMatchesRealPinned_of_keygen hc hreal hcompat
  have hSpqr0 := realSpqrMatch_bridgeSem interp keygenSetup
  have hc0 := hfits0.1.2.1
  have hReal0 := hfits0.1.2.2
  have ha0 : r0.alice = "alice" := rfl
  have hb0 : r0.bob = "bob" := rfl
  have hopk0 : r0.withOpk = false := rfl
  have tr := smTermsReady
  have hzeroR := shiftTermReady_lit (P := IsDhSk7003) (ByteArray.mk (Array.replicate 32 0))
  have hpt31R := shiftTermReady_rand_32 (P := IsDhSk7003) 31
  have hpt47R := shiftTermReady_rand_32 (P := IsDhSk7003) 47
  obtain ⟨hp_bk, hp_ct, hp_msg, hp_ver, hp_ik, hp_inn, hp_spk, hp_kpk, hp_opkKg, hp_opk0, hact2⟩ :=
    sm_pKg1_props
  obtain ⟨hpt1_gt8, hpt1_mod16, hpt1_mem, hpt3_gt8, hpt3_mod16, hpt3_mem,
      hc0_nc, hc1_nc, hc2_nc⟩ := pt_noncollision_m2
  rw [traceKg_eq]
  -- Event 0: `.init`
  refine noCollisionFromKg_init rfl ?_
  dsimp only [List.nil_append]
  -- Event 1: `.send` (17-byte plaintext `pt1M2Bytes`)
  refine noCollisionFromKg_send_of_legacy hc hreal hcompat sm_events_compat_1 rfl
    (by rw [ev1Kg_input_eq]; decide) (by rw [ev1Kg_input_eq]; decide) ?_ ?_
  · intro interp1 r1 S1 g1 ss1 vis1 hf1 _ hex1 hg_pt
    rw [ev1Kg_input_eq] at hg_pt
    refine not_memoCollisionOn_send_pt hf1.1.2.1 hf1.1.2.2 hf1.1.1.1 hex1
      hpt1_gt8 (by decide) hpt1_mod16 ?_ hg_pt
    intro rEv hrEv
    simp only [List.mem_singleton, CliEvent.run.injEq] at hrEv
    subst hrEv
    dsimp only [ev0]; rw [coins0Raw_eq]
    exact not_infix_of_mem_not_contains hpt1_mem hc0_nc
  -- Event 2: fresh PreKey `.recv` (`bobStart`)
  dsimp only [List.cons_append, List.nil_append]
  refine noCollisionFromKg_run ?_ ?_
  · intro gAdv ssAdv visAdv hexAdv
    obtain ⟨_, hproj⟩ := explainsKeygen_to_legacy hc hreal hcompat sm_events_compat_2 hexAdv
    have hexClean2 := explains_clean2_real hfits0 hSpqr0 hproj.hExp0
    obtain ⟨_, hkpk⟩ := ghostAndSemMatchSetup_gClean_real hfits0 hexClean2.1
    have hNet2 : StepsNetSafe (ssClean2 64) := by
      intro s hs msg hm
      simp only [ssClean2, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> cases hm
    have hBobBk2 : checkBobBaseKeyConsistent keygenSetup [.run (evKgAt 0), .run (evKgAt 1)] = true :=
      checkBobBaseKeyConsistent_prefix (evs₂ := [.run (evKgAt 2), .run (evKgAt 3), .run (evKgAt 4)])
        sm_bobBk_consistent
    have hexKg2 := explainsKeygen_of_shift hc hreal hKwf hexAdv.1 hcompat sm_events_compat_2
      hBobBk2 hNet2 hexClean2
    obtain ⟨hr2, _, hsalts2, hsalts2_ok, hpref0_2, hprefN_2⟩ :=
      shift_context_of_explains hcompat (stepsClean_of_bool (by decide)) hNet2 hexClean2
    have hNoRead2 := not_readCollisionKeygen_of_no_recv_steps
      (interp := interp) (kemKeyGen := CryptoGames.MLKEM.kyber1024KeyPair)
      (ks := keygenSetup) (S := realOpaqueSem interp)
      (g := BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore.shiftGhost
        keygenSetup (baseLen setup.withOpk) (extraDelta setup.withOpk) gClean)
      (L₀ := baseLen setup.withOpk) (Δ := extraDelta setup.withOpk)
      (ss0 := ssClean2 64) (evsKg := [.run (evKgAt 0), .run (evKgAt 1)])
      (fun s hs => by
        simp only [ssClean2, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> rfl)
    have hparse1 : parseTrSignalMsg (xClean 64).msg = some (encSig1Pure 64).2 :=
      parse_encMsg stA0Pure (tRnd 32 64) key0Pure (tRnd 31 32)
    have hRep2 := preKeyRep_mem_of_shift hc hcompat hexClean2.1 hr2
      tr.ek.1.2.2.1 tr.ct.1.2.2.1 tr.encMsg1.1.2.2.1
      (fun msg hm => by
        rw [hparse1] at hm; injection hm with hm; subst hm
        exact macLenOk_computeMac _ _ _ _)
      (fun p0 hp0 _ => by
        erw [parse_out1Of true] at hp0; injection hp0 with hp0; subst hp0
        exact ⟨pKg1, parse_ev2Kg, hp_bk, hp_ct, hp_msg, hp_ver, hp_ik, hp_inn, hp_spk, hp_kpk,
          Or.inl ⟨hp_opkKg, hp_opk0⟩⟩)
      (xClean_mem_real hfits0 hSpqr0 hkpk)
    have hNoPost2 := sm_noPostPqSt ha0 hb0 hopk0 hpref0_2
      (by rw [runTrace_ssClean2 ha0 hb0 hopk0]; exact storedSecrets_t6Clean 64)
    obtain ⟨hEx2, hM3_eq2, hM3_ex2, hM3_nb2, hM3_inj2⟩ := clean2_extraLeavesAndM3 hfits0 hSpqr0 hkpk
    have hmkZ2 := shiftTermReady_trMsgKeys hzeroR tr.seedA0
    have hmkK2 := shiftTermReady_trMsgKeys tr.key0 tr.seedA0
    have hNoBob2 := not_bobStartCollidesOrImplicitRejectsOnKeygen_of_shift_ready
      (pKg := pKg1) (p0 := p1Of true) (x0 := xClean 64) (msg0 := (encSig1Pure 64).2)
      (P := IsDhSk7003)
      hc hreal hexAdv.1 hcompat hexClean2.1 hpref0_2 hprefN_2 hr2 hNoPost2
      hp_kpk (Or.inl ⟨hp_opkKg, hp_opk0⟩) (congrArg (List.take 33) hp_bk) hp_ct hp_inn
      hsalts2_ok tr.ct.1.1 tr.ct.1.2.2.1 tr.encMsg1.1.1 tr.encMsg1.1.2.2.1
      hparse1 (macLenOk_computeMac _ _ _ _)
      (by
        rw [runTrace_ssClean2 ha0 hb0 hopk0]
        obtain ⟨own, htrials⟩ := bobTrials_clean2_exists ha0 hb0 hopk0 (t6Clean 64) true 64
        have hown := bobTrials_clean2_m2_own_sub ha0 hb0 hopk0 htrials
        rw [htrials]
        intro ctx hctx
        rcases List.mem_singleton.mp hctx with rfl
        exact ⟨tr.stA0MyIk.1.1, tr.stA0MyIk.1.2.2.1,
          tr.stA0PeerIk.1.1, tr.stA0PeerIk.1.2.2.1,
          fun s hs => by rw [hown s hs]; exact ⟨tr.key0.1.1, tr.key0.1.2.2.1⟩,
          fun sd hsd => by injection hsd with h; subst h; exact ⟨tr.seedA0.1.1, tr.seedA0.1.2.2.1⟩⟩)
      (by
        rw [runTrace_ssClean2 ha0 hb0 hopk0, honestSaltsOf_ssClean2 ha0 hb0 hopk0]
        obtain ⟨own, htrials⟩ := bobTrials_clean2_exists ha0 hb0 hopk0 (t6Clean 64) true 64
        rw [htrials]
        intro u hu
        simp only [xClean, trialTerms, List.flatMap_cons, List.flatMap_nil, List.cons_append,
          List.nil_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | hdec0 | rfl | rfl | rfl | rfl | hdec1
        · exact tr.ek
        · exact tr.ct
        · exact tr.encMsg1
        · exact tr.rkInit
        · exact tr.ckInit
        · exact tr.pqrInit
        · exact tr.stA0Cks
        · exact tr.stA1Cks
        · exact hmkZ2.1
        · exact hmkZ2.2.1
        · exact hmkZ2.2.2
        · exact shiftTermReady_computeMac hmkZ2.2.1 tr.stA0MyIk tr.stA0PeerIk tr.wire1
        · rw [symDec_symEnc_mem_eq hdec0]; exact hpt31R
        · exact hmkK2.1
        · exact hmkK2.2.1
        · exact hmkK2.2.2
        · exact shiftTermReady_computeMac hmkK2.2.1 tr.stA0MyIk tr.stA0PeerIk tr.wire1
        · rw [symDec_symEnc_mem_eq hdec1]; exact hpt31R)
      (by
        rw [sendTerms_visClean2 64]
        intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact tr.ek
        · exact tr.ct
        · exact tr.encMsg1)
      (by
        rw [runTrace_ssClean2 ha0 hb0 hopk0, storedStates_t6Clean ha0 hb0 hopk0]
        intro ls hls
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
        rcases hls with rfl | rfl
        · exact shiftTermReady_trStateProxyRoots_oneRecv "alice" stA0Pure _ rfl
            (fun u hu => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact tr.stA0MyIk
              · exact tr.stA0PeerIk
              · exact tr.stA0Rk
              · exact tr.stA0Dhs
              · exact tr.stA0Cks
              · exact tr.stA0Sid
              · exact tr.stA0Spqr
              · exact tr.spk
              · exact tr.ckInit)
        · exact shiftTermReady_trStateProxyRoots_oneRecv "alice" (stA1Pure 64) _ rfl
            (fun u hu => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact tr.stA0MyIk
              · exact tr.stA0PeerIk
              · exact tr.stA0Rk
              · exact tr.stA0Dhs
              · exact tr.stA1Cks
              · exact tr.stA0Sid
              · exact tr.stA1Spqr
              · exact tr.spk
              · exact tr.ckInit))
      (by
        rw [plaintextTerms_visClean2 64]
        intro u hu
        rcases List.mem_singleton.mp hu with rfl
        exact hpt31R)
      (by
        rw [runTrace_ssClean2 ha0 hb0 hopk0, honestSaltsOf_ssClean2 ha0 hb0 hopk0]
        exact hM3_eq2)
      hM3_ex2
      (by rw [runTrace_ssClean2 ha0 hb0 hopk0]; exact hM3_nb2)
      hM3_inj2
      (not_bobStartCollides_clean2_real hfits0 hSpqr0 hkpk)
      (by
        rw [runTrace_ssClean2 ha0 hb0 hopk0, honestSaltsOf_ssClean2 ha0 hb0 hopk0]
        exact hEx2)
    rw [← hsalts2] at hNoBob2
    exact not_nextEventCollidesKeygen_prekey_start rfl ev2Kg_input_eq (by decide) parse_ev2Kg
      (by rintro ⟨h1, _⟩; rw [hact2] at h1; cases h1)
      hexKg2 hNoRead2 hRep2 hNoBob2
  -- Event 3: `.send` (19-byte plaintext `pt3M2Bytes`)
  dsimp only [List.cons_append, List.nil_append]
  refine noCollisionFromKg_send_of_legacy hc hreal hcompat sm_events_compat_3 rfl
    (by rw [ev3Kg_input_eq]; decide) (by rw [ev3Kg_input_eq]; decide) ?_ ?_
  · intro interp1 r1 S1 g1 ss1 vis1 hf1 _ hex1 hg_pt
    rw [ev3Kg_input_eq] at hg_pt
    refine not_memoCollisionOn_send_pt hf1.1.2.1 hf1.1.2.2 hf1.1.1.1 hex1
      hpt3_gt8 (by decide) hpt3_mod16 ?_ hg_pt
    intro rEv hrEv
    simp only [List.mem_cons, List.not_mem_nil, or_false, CliEvent.run.injEq] at hrEv
    rcases hrEv with rfl | rfl | rfl
    · dsimp only [ev0]; rw [coins0Raw_eq]
      exact not_infix_of_mem_not_contains hpt3_mem hc0_nc
    · dsimp only [ev1_m2]; rw [coins1Raw_eq]
      exact not_infix_of_mem_not_contains hpt3_mem hc1_nc
    · dsimp only [ev2_m2]; rw [coins2Raw_eq]
      exact not_infix_of_mem_not_contains hpt3_mem hc2_nc
  -- Event 4: final failing non-canonical Whisper `.recv`
  dsimp only [List.cons_append, List.nil_append]
  refine noCollisionFromKg_run ?_ noCollisionFromKg_nil
  intro gAdv ssAdv visAdv hexAdv
  obtain ⟨_, hproj⟩ := explainsKeygen_to_legacy hc hreal hcompat sm_events_compat_4 hexAdv
  have hexClean4 := explains_clean4_real hfits0 hSpqr0 hproj.hExp0
  obtain ⟨_, hkpk⟩ := ghostAndSemMatchSetup_gClean_real hfits0 hexClean4.1
  have hNet4 : StepsNetSafe (ssClean4 64 0) := by
    intro s hs msg hm
    simp only [ssClean4, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> cases hm
  have hBobBk4 : checkBobBaseKeyConsistent keygenSetup
      [.run (evKgAt 0), .run (evKgAt 1), .run (evKgAt 2), .run (evKgAt 3)] = true :=
    checkBobBaseKeyConsistent_prefix (evs₂ := [.run (evKgAt 4)]) sm_bobBk_consistent
  have hexKg4 := explainsKeygen_of_shift hc hreal hKwf hexAdv.1 hcompat sm_events_compat_4
    hBobBk4 hNet4 hexClean4
  obtain ⟨hr4, hts4, hsalts4, hsalts4_ok, hpref0_4, hprefN_4⟩ :=
    shift_context_of_explains hcompat (stepsClean_of_bool (by decide)) hNet4 hexClean4
  have hNoRead4 : ¬ DY.Libsignal.Composed.Refinement.Keygen.ReadCollisionKeygen
      interp CryptoGames.MLKEM.kyber1024KeyPair keygenSetup (realOpaqueSem interp)
      (BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore.shiftGhost
        keygenSetup (baseLen setup.withOpk) (extraDelta setup.withOpk) gClean)
      ((ssClean4 64 0).map (shiftStep (baseLen setup.withOpk) (extraDelta setup.withOpk)))
      [.run (evKgAt 0), .run (evKgAt 1), .run (evKgAt 2), .run (evKgAt 3)] := by
    refine not_readCollisionKeygen_of_recvSplits ?_
    intro ⟨ss₁0, m0, ss₂0⟩ hmem evs₁ ev evs₂ vis₁N out hevs _ _ hcnt _
    simp only [BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol.recvSplits,
      BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol.recvSplitsAux,
      ssClean4, m0Of, m1Clean, m2Clean, m3Clean,
      BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol.isRecvReadStep,
      Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append, List.append_nil,
      List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    have hev_eq : ev = evKgAt 2 := by
      rcases evs₁ with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, rest⟩⟩⟩⟩
      · simp only [DY.Libsignal.Composed.Refinement.Step.cls] at hcnt
        exact absurd hcnt (by decide)
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hevs
        rcases hevs with ⟨rfl, _⟩
        simp only [BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol.isExitZeroRunKg,
          DY.Libsignal.Composed.Refinement.Step.cls, evKgAt, traceKg] at hcnt
        exact absurd hcnt (by decide)
      · simp only [List.cons_append, List.nil_append, List.cons.injEq,
          CliEventKg.run.injEq] at hevs
        exact hevs.2.2.1.symm
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hevs
        rcases hevs with ⟨rfl, rfl, rfl, _⟩
        simp only [BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol.isExitZeroRunKg,
          DY.Libsignal.Composed.Refinement.Step.cls, evKgAt, traceKg] at hcnt
        exact absurd hcnt (by decide)
      · have hlen := congrArg List.length hevs
        simp at hlen
    subst hev_eq
    have hsetupRel := shiftTraceRel_setup keygenSetup r0 hcompat.1 hcompat.2.1
      (by simp [r0, compRecordsReal]) hcompat.2.2.2.2.1 hcompat.2.2.2.2.2.1
    have hwf4 := hexClean4.2.2.1.2.2.1
    have hwf2 : DY.Libsignal.Composed.Refinement.StepsWF (ssClean2 64) (setupTrace r0) :=
      ⟨hwf4.1, hwf4.2.1, hwf4.2.2.1, hwf4.2.2.2.1, trivial⟩
    have hsh4 := stepsShiftOk_of_matchesEventsAt hexClean4.2.2.2
    have hsh2 : BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftStep.StepsShiftOk
        (ssClean2 64) (setupTrace r0) :=
      ⟨hsh4.1, hsh4.2.1, hsh4.2.2.1, hsh4.2.2.2.1, trivial⟩
    have hr2 := (sim_steps (ssClean2 64) hsetupRel hwf2 hsh2).2
    have hle56 : t5 ≤ t6Clean 64 := (m1Clean_props 64).2.2.2.2.1
    have hek25 : (runTrace r0 (ssClean2 64)).getMessageSentAt 25 = some (xClean 64).ek := by
      rw [runTrace_ssClean2 ha0 hb0 hopk0]; exact getMessageSentAt_le hle56 t5_sent_25_26.1
    have hct26 : (runTrace r0 (ssClean2 64)).getMessageSentAt 26 = some (xClean 64).ct := by
      rw [runTrace_ssClean2 ha0 hb0 hopk0]; exact getMessageSentAt_le hle56 t5_sent_25_26.2
    have hmsg37 : (runTrace r0 (ssClean2 64)).getMessageSentAt 37 = some (xClean 64).msg := by
      rw [runTrace_ssClean2 ha0 hb0 hopk0]
      have hls := lastSent_t5_t6Clean 64
      unfold DY.Libsignal.Composed.Refinement.lastSent at hls
      rw [t6Clean_length, Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003.if_pos'
        (by rw [t5_length]; omega)] at hls
      exact hls
    have hNoKyber := not_kyberMismatchOnKeygen_of_shift (pKg := pKg1) (p0 := p1Of true)
      (x0 := xClean 64) hc hreal hexAdv.1 hcompat hexClean4.1 hp_kpk hp_ct
      tr.ct.1.1 tr.ct.1.2.2.1 (not_kyberMismatchOn_xClean_real (p1Of true) hfits0)
    exact not_stepReadsCollision_bobStart_of_shift hr2
      (by rw [ev2Kg_input_eq]; exact parse_ev2Kg) hek25 hct26 hmsg37 hNoKyber
  have hRep4 := recvRep_mem_of_shift hc hexClean4.1 hr4 tr.tMut4.1.2.2.1
    (fun msg hm => by
      rw [parseTrSignalMsg_tMut4M2Pure] at hm; injection hm with hm; subst hm
      exact macLenOk_computeMac _ _ _ _)
    (by
      rw [runTrace_ssClean4 ha0 hb0 hopk0]
      exact tMut4M2Pure_mem_recvReps_real hfits0 hSpqr0 hkpk)
  have hNoPost4 := sm_noPostPqSt ha0 hb0 hopk0 hpref0_4
    (by rw [runTrace_ssClean4 ha0 hb0 hopk0]; exact storedSecrets_t8Clean 64 0)
  obtain ⟨hEx4, hM3_eq4, hM3_ex4, hM3_nb4, hM3_inj4⟩ := clean4_extraLeavesAndM3 hfits0 hSpqr0 hkpk
  have hmkZ4B := shiftTermReady_trMsgKeys hzeroR tr.seedB0
  have hmkK04B := shiftTermReady_trMsgKeys tr.key0 tr.seedB0
  have hmkK34B := shiftTermReady_trMsgKeys tr.key3 tr.seedB0
  have hmkZ4BB := shiftTermReady_trMsgKeys hzeroR tr.seedBB0
  have hmkK04BB := shiftTermReady_trMsgKeys tr.key0 tr.seedBB0
  have hmkK34BB := shiftTermReady_trMsgKeys tr.key3 tr.seedBB0
  have hNoRecv4 := not_recvCollisionOnKeygen_of_shift_ready
    (t0 := tMut4M2Pure 64 0) (msg0 := msgMut4Pure) (P := IsDhSk7003)
    hc hcompat hexClean4.1 hpref0_4 hprefN_4 hr4 hts4 hNoPost4 hsalts4_ok
    tr.tMut4.1.1 tr.tMut4.1.2.2.1 parseTrSignalMsg_tMut4M2Pure (macLenOk_computeMac _ _ _ _)
    (by
      rw [runTrace_ssClean4 ha0 hb0 hopk0, whisperTrials_clean4_real hfits0 hSpqr0 hkpk]
      have hav : availableStates r0 (t8Clean 64 0) =
          [stA0Pure, stA1Pure 64, stB1Pure 64, stB2Pure 64 0] := by
        unfold availableStates; rw [storedStates_t8Clean ha0 hb0 hopk0]; rfl
      have hownA : ∀ st : TRState, st.initiator = true →
          ∀ s ∈ ownKeys r0 (t8Clean 64 0) st msgMut4Pure,
            BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore.DhNormalized s ∧
            BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe.StrictShiftSafe s := by
        intro st hinit s hs
        have hEq : ownKeys r0 (t8Clean 64 0) st msgMut4Pure =
            [ ({ st := stA0Pure.spqr, msg := pqMsg3Pure 64 0 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack,
              ({ st := (stA1Pure 64).spqr, msg := pqMsg3Pure 64 0 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack ] := by
          unfold ownKeys; rw [hav, hinit]; rfl
        rw [hEq] at hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · have h := shiftTermReady_spqrRecvKey tr.stA0Spqr tr.pqMsg3
          exact ⟨h.1.1, h.1.2.2.1⟩
        · have h := shiftTermReady_spqrRecvKey tr.stA1Spqr tr.pqMsg3
          exact ⟨h.1.1, h.1.2.2.1⟩
      have hownB : ∀ st : TRState, st.initiator = false →
          ∀ s ∈ ownKeys r0 (t8Clean 64 0) st msgMut4Pure,
            BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore.DhNormalized s ∧
            BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe.StrictShiftSafe s := by
        intro st hinit s hs
        have hEq : ownKeys r0 (t8Clean 64 0) st msgMut4Pure =
            [ ({ st := (stB1Pure 64).spqr, msg := pqMsg3Pure 64 0 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack,
              ({ st := (stB2Pure 64 0).spqr, msg := pqMsg3Pure 64 0 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack ] := by
          unfold ownKeys; rw [hav, hinit]; rfl
        rw [hEq] at hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · have h := shiftTermReady_spqrRecvKey tr.stB1Spqr tr.pqMsg3
          exact ⟨h.1.1, h.1.2.2.1⟩
        · have h := shiftTermReady_spqrRecvKey tr.stB2Spqr tr.pqMsg3
          exact ⟨h.1.1, h.1.2.2.1⟩
      intro ctx hctx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hctx
      rcases hctx with rfl | rfl | rfl | rfl
      · exact ⟨tr.stA0PeerIk.1.1, tr.stA0PeerIk.1.2.2.1,
          tr.stA0MyIk.1.1, tr.stA0MyIk.1.2.2.1, hownA stA0Pure rfl,
          fun sd hsd => by injection hsd with h; subst h; exact ⟨tr.seedB0.1.1, tr.seedB0.1.2.2.1⟩⟩
      · exact ⟨tr.stA0PeerIk.1.1, tr.stA0PeerIk.1.2.2.1,
          tr.stA0MyIk.1.1, tr.stA0MyIk.1.2.2.1, hownA (stA1Pure 64) rfl,
          fun sd hsd => by injection hsd with h; subst h; exact ⟨tr.seedB0.1.1, tr.seedB0.1.2.2.1⟩⟩
      · exact ⟨tr.stA0MyIk.1.1, tr.stA0MyIk.1.2.2.1,
          tr.stA0PeerIk.1.1, tr.stA0PeerIk.1.2.2.1, hownB (stB1Pure 64) rfl,
          fun sd hsd => by injection hsd with h; subst h; exact ⟨tr.seedBB0.1.1, tr.seedBB0.1.2.2.1⟩⟩
      · exact ⟨tr.stA0MyIk.1.1, tr.stA0MyIk.1.2.2.1,
          tr.stA0PeerIk.1.1, tr.stA0PeerIk.1.2.2.1, hownB (stB2Pure 64 0) rfl,
          fun sd hsd => by injection hsd with h; subst h; exact ⟨tr.seedBB0.1.1, tr.seedBB0.1.2.2.1⟩⟩)
    (by
      rw [runTrace_ssClean4 ha0 hb0 hopk0, whisperTrials_clean4_real hfits0 hSpqr0 hkpk,
          honestSaltsOf_ssClean4 ha0 hb0 hopk0]
      intro u hu
      have hTrialAB_ok : ∀ own t,
          t ∈ trialTerms [DY.Spqr.zeroKey, key0Pure, key3Pure 64 0] msgMut4Pure
            { peerIk := stA0Pure.peerIk, myIk := stA0Pure.myIk,
              extra := [(stB1Pure 64).cks, (kdfCk (stB1Pure 64).cks).1],
              ownSalts := own, seed? := some (kdfCk (stB1Pure 64).cks).2 } →
          ShiftTermReady IsDhSk7003 t := by
        intro own t ht
        dsimp only [trialTerms, msgMut4Pure] at ht
        simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl |
          rfl | rfl | rfl | rfl | hdec0 |
          rfl | rfl | rfl | rfl | hdec1 |
          rfl | rfl | rfl | rfl | hdec2
        · exact tr.stB1Cks
        · exact tr.stB2Cks
        · exact hmkZ4B.1
        · exact hmkZ4B.2.1
        · exact hmkZ4B.2.2
        · exact shiftTermReady_computeMac hmkZ4B.2.1 tr.stA0PeerIk tr.stA0MyIk tr.wire4Mut
        · rw [symDec_symEnc_mem_eq hdec0]; exact hpt47R
        · exact hmkK04B.1
        · exact hmkK04B.2.1
        · exact hmkK04B.2.2
        · exact shiftTermReady_computeMac hmkK04B.2.1 tr.stA0PeerIk tr.stA0MyIk tr.wire4Mut
        · rw [symDec_symEnc_mem_eq hdec1]; exact hpt47R
        · exact hmkK34B.1
        · exact hmkK34B.2.1
        · exact hmkK34B.2.2
        · exact shiftTermReady_computeMac hmkK34B.2.1 tr.stA0PeerIk tr.stA0MyIk tr.wire4Mut
        · rw [symDec_symEnc_mem_eq hdec2]; exact hpt47R
      have hTrialBB_ok : ∀ own t,
          t ∈ trialTerms [DY.Spqr.zeroKey, key0Pure, key3Pure 64 0] msgMut4Pure
            { peerIk := stA0Pure.myIk, myIk := stA0Pure.peerIk,
              extra := [ckBB0Pure, (kdfCk ckBB0Pure).1],
              ownSalts := own, seed? := some (kdfCk ckBB0Pure).2 } →
          ShiftTermReady IsDhSk7003 t := by
        intro own t ht
        dsimp only [trialTerms, msgMut4Pure] at ht
        simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl |
          rfl | rfl | rfl | rfl | hdec0 |
          rfl | rfl | rfl | rfl | hdec1 |
          rfl | rfl | rfl | rfl | hdec2
        · exact tr.ckBB0
        · exact tr.ckBB1
        · exact hmkZ4BB.1
        · exact hmkZ4BB.2.1
        · exact hmkZ4BB.2.2
        · exact shiftTermReady_computeMac hmkZ4BB.2.1 tr.stA0MyIk tr.stA0PeerIk tr.wire4Mut
        · rw [symDec_symEnc_mem_eq hdec0]; exact hpt47R
        · exact hmkK04BB.1
        · exact hmkK04BB.2.1
        · exact hmkK04BB.2.2
        · exact shiftTermReady_computeMac hmkK04BB.2.1 tr.stA0MyIk tr.stA0PeerIk tr.wire4Mut
        · rw [symDec_symEnc_mem_eq hdec1]; exact hpt47R
        · exact hmkK34BB.1
        · exact hmkK34BB.2.1
        · exact hmkK34BB.2.2
        · exact shiftTermReady_computeMac hmkK34BB.2.1 tr.stA0MyIk tr.stA0PeerIk tr.wire4Mut
        · rw [symDec_symEnc_mem_eq hdec2]; exact hpt47R
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append] at hu
      rcases hu with rfl | ht0 | ht1 | ht2 | ht3
      · exact tr.tMut4
      · exact hTrialAB_ok _ u ht0
      · exact hTrialAB_ok _ u ht1
      · exact hTrialBB_ok _ u ht2
      · exact hTrialBB_ok _ u ht3)
    (by
      rw [sendTerms_visClean4 64 0]
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact tr.ek
      · exact tr.ct
      · exact tr.encMsg1
      · exact tr.encMsg3)
    (by
      rw [runTrace_ssClean4 ha0 hb0 hopk0, storedStates_t8Clean ha0 hb0 hopk0]
      intro ls hls
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
      rcases hls with rfl | rfl | rfl | rfl
      · exact shiftTermReady_trStateProxyRoots_oneRecv "alice" stA0Pure _ rfl
          (fun u hu => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact tr.stA0MyIk
            · exact tr.stA0PeerIk
            · exact tr.stA0Rk
            · exact tr.stA0Dhs
            · exact tr.stA0Cks
            · exact tr.stA0Sid
            · exact tr.stA0Spqr
            · exact tr.spk
            · exact tr.ckInit)
      · exact shiftTermReady_trStateProxyRoots_oneRecv "alice" (stA1Pure 64) _ rfl
          (fun u hu => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact tr.stA0MyIk
            · exact tr.stA0PeerIk
            · exact tr.stA0Rk
            · exact tr.stA0Dhs
            · exact tr.stA1Cks
            · exact tr.stA0Sid
            · exact tr.stA1Spqr
            · exact tr.spk
            · exact tr.ckInit)
      · exact shiftTermReady_trStateProxyRoots_oneRecv "bob" (stB1Pure 64) (cB'Pure 64) rfl
          (fun u hu => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact tr.stB1MyIk
            · exact tr.stB1PeerIk
            · exact tr.stB1Rk
            · exact tr.stB1Dhs
            · exact tr.stB1Cks
            · exact tr.stB1Sid
            · exact tr.stB1Spqr
            · exact tr.pk4
            · exact tr.cB'Ck)
      · exact shiftTermReady_trStateProxyRoots_oneRecv "bob" (stB2Pure 64 0) (cB'Pure 64) rfl
          (fun u hu => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact tr.stB1MyIk
            · exact tr.stB1PeerIk
            · exact tr.stB1Rk
            · exact tr.stB1Dhs
            · exact tr.stB2Cks
            · exact tr.stB1Sid
            · exact tr.stB2Spqr
            · exact tr.pk4
            · exact tr.cB'Ck))
    (by
      rw [plaintextTerms_visClean4 64 0]
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact hpt31R
      · exact hpt47R)
    (by
      rw [runTrace_ssClean4 ha0 hb0 hopk0, honestSaltsOf_ssClean4 ha0 hb0 hopk0]
      exact hM3_eq4)
    hM3_ex4
    (by rw [runTrace_ssClean4 ha0 hb0 hopk0]; exact hM3_nb4)
    hM3_inj4
    (by
      rw [runTrace_ssClean4 ha0 hb0 hopk0, honestSaltsOf_ssClean4 ha0 hb0 hopk0]
      exact not_recvCollisionOn_clean4_real hfits0 hSpqr0 hkpk)
    (by
      rw [runTrace_ssClean4 ha0 hb0 hopk0, honestSaltsOf_ssClean4 ha0 hb0 hopk0]
      exact hEx4)
  have hNoResel4 := not_reselectCollisionOnKeygen_of_shift_rk_inj
    (visN := (visClean4 64 0).map (shiftVisEntry (baseLen setup.withOpk) (extraDelta setup.withOpk)))
    (saltsN := honestSaltsOfKeygen keygenSetup
      ((ssClean4 64 0).map (shiftStep (baseLen setup.withOpk) (extraDelta setup.withOpk))))
    (t0 := tMut4M2Pure 64 0) (msg0 := msgMut4Pure)
    hc hcompat hexClean4.1 hr4 hts4 tr.tMut4.1.1 tr.tMut4.1.2.2.1 parseTrSignalMsg_tMut4M2Pure
    (macLenOk_computeMac _ _ _ _)
    (by
      have b4 := mkCall4Bundle hc0 hReal0 hSpqr0 hkpk
      intro rk hrk hgamEq
      rw [runTrace_ssClean4 ha0 hb0 hopk0,
          storedRatchetKeys_of_noSkippedKeys (noSkippedKeys_t8Clean 64 0)] at hrk
      have hav : availableStates r0 (t8Clean 64 0) =
          [stA0Pure, stA1Pure 64, stB1Pure 64, stB2Pure 64 0] := by
        unfold availableStates; rw [storedStates_t8Clean ha0 hb0 hopk0]; rfl
      rw [hav] at hrk
      simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append,
        List.nil_append, List.append_nil, List.map,
        stA0Pure, stA1Pure, stB1Pure, stB2Pure, cB'Pure,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.encSt,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.ratchetState,
        Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Nodes.cBPure,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt, o1Pure,
        List.mem_cons, List.not_mem_nil, or_false] at hrk
      have hmrk : msgMut4Pure.ratchetKey = dhPk dhsBPure := rfl
      rw [hmrk] at hgamEq
      rcases hrk with rfl | rfl | rfl | rfl
      · rw [b4.hb.cPk2.1, b4.cPk5.1] at hgamEq; exact absurd hgamEq (by decide +kernel)
      · rw [b4.hb.cPk2.1, b4.cPk5.1] at hgamEq; exact absurd hgamEq (by decide +kernel)
      · rw [b4.hb.cPk4.1, b4.cPk5.1] at hgamEq; exact absurd hgamEq (by decide +kernel)
      · rw [b4.hb.cPk4.1, b4.cPk5.1] at hgamEq; exact absurd hgamEq (by decide +kernel))
  rw [← hsalts4] at hNoRecv4
  exact not_nextEventCollidesKeygen_whisper_of_noFullExplains rfl ev4Kg_input_eq
    (by rw [← in4M2_split_eq.1]; exact in4M2_split_eq.2.2.2.2.2)
    hexKg4 hNoRead4 hRep4
    (by
      have heq_full : [.run (evKgAt 0), .run (evKgAt 1), .run (evKgAt 2), .run (evKgAt 3)] ++
          [.run (evKgAt 4)] = traceKg := rfl
      rw [heq_full]; exact hFull)
    hNoRecv4 hNoResel4

end Symbolic.BugInjection.Disproofs.Impl.SignalMsgCanonicalMac.Nodes
