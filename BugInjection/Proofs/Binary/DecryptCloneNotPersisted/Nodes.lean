/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.KeygenShape
public import BugInjection.Mutants.Synthetic.Bug12.Witness
public import BugInjection.Proofs.Binary.DecryptCloneNotPersisted.Files
import BugInjection.Proofs.Binary.DecryptCloneNotPersisted.NodesHelper
import BugInjection.Proofs.Spec.Common.KeygenImplHalf
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
import BugInjection.Proofs.Spec.SyntheticDecryptCloneNotPersisted.RealCleanNoCol
import BugInjection.Proofs.Spec.SyntheticDecryptCloneNotPersisted.RealSpqr7003
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import Symbolic.Proofs.Tests.Shared.Composed.Runs

/-!
# Directory-Opaque `keygen` Spec-Half Disproof for `synthetic-decrypt-clone-not-persisted`

Machine-free `keygen` specification premise (`spec_half_keygen`, `(S)`) and dual-list coin
freshness (`coinsFresh_keygen`) for `DecryptCloneNotPersistedCli.traceKg` under
`cliCompShapeKeygen` (`SignalSessionSecure`), lifted from the legacy real-primitive
clean-prefix disproof (`SyntheticDecryptCloneNotPersisted.RealCleanNoCol`) via
`KeygenSpecBridge.ShiftLift` (`withOpk = false`, `L₀ = 22, Δ = 12`).

The companion direct-ELF implementation half is `NodesPlaced.impl_half_elf`.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 400000

namespace Symbolic.BugInjection.Disproofs.Impl.DecryptCloneNotPersisted.Nodes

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
open DY.Libsignal.TripleRatchet (RecvChain TREvent TRSignalMsg TRState createChain kdfCk parseTrSignalMsg)
open DY.Libsignal.Composed.Refinement
  (Ghost OpaqueSymbolSemantics ProtocolSetup Step VisEntry availableStates bobTrials gamma
   honestSaltsOf plaintextTerms randTerm runTrace setupTrace storedRatchetKeys storedSecrets
   storedStates trialTerms whisperTrials)
open DY.Libsignal.Composed.Refinement.Keygen
  (CliEventKg CoinsFreshKeygen activeBobBaseKeyKg honestSaltsOfKeygen keygenLrKyberSeed
   realOpaqueSem runTraceN)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.DecryptCloneNotPersistedCli
  (keygenSetup setup traceKg)
open Symbolic.BugInjection.Disproofs.Impl.DecryptCloneNotPersisted.Files
  (dcpKgFilesA dcpKgFilesB)
open Symbolic.BugInjection.Disproofs.Impl.DecryptCloneNotPersisted.NodesShiftReady
  (not_bobStartCollidesOrImplicitRejectsOnKeygen_of_shift_ready
   not_recvCollisionOnKeygen_of_shift_ready
   shiftTermReady_computeMac shiftTermReady_lit shiftTermReady_rand_32
   shiftTermReady_spqrRecvKey shiftTermReady_trMsgKeys
   shiftTermReady_trStateProxyRoots_oneRecv)
open Symbolic.BugInjection.Disproofs.Impl.DecryptCloneNotPersisted.NodesHelper
  (IsDhSk7003 dcpAnchorSfxs dcpTermsReady dcpU32SmallList dcp_extraLeaves_disj
   dcp_m3_of_realSafeMemo extraLeavesDisjoint_of_realSafeMemo noRandSize1Bool
   noRandSize1_computeMac noRandSize1_lit noRandSize1_rand noRandSize1_trMsgKeys
   not_memoCollisionOn_send_pt)
open Symbolic.BugInjection.Proofs.Common.KeygenImplHalf
  (evalFileListKg filesOf_eq_evalFileListKg)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (compRecordsReal)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (t4 t4_length t5 t5_length)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (parse_encMsg)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps (m0Of)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag (recvTailTerm stateAnchorPair)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm (tRnd)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.TraceEvents7003
  (bun0Raw_eq coins0Bytes coins0Raw_eq coins1Raw_eq coins2Raw_eq coins3M1Raw_eq
   ev0 ev1_m1 ev2_m1 ev3_m1 m1Events msg1M1Bytes out0Raw_eq out1M1Bytes out1M1Raw_eq
   pt1M1Bytes pt1M1Raw_eq)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Data (ckInitId pqpkId pqskBId stA1CksId)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Nodes
  (cB'Pure cB'Pure_chainKey_eq encMsg1Pure encSig1Pure gClean7003 key0Pure o1Pure pqMsg1Pure
   stA0Pure stA1Pure stB1Pure)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003States (pqSecrets7003 symDec_symEnc_mem_eq)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean2BobStart7003
  (eq_cons_tail_of_head? getMessageSentAt_le honestSaltsOf_ssClean2 lastSent_t5_t6Clean m1Clean
   m1Clean_props p1Of parse_out1Of plaintextTerms_visClean2 runTrace_ssClean2 sendTerms_visClean2
   setupTrace_eq_t4 ssClean2 storedSecrets_append storedSecrets_t5 storedSecrets_t6Clean
   storedStates_t6Clean t5_sent_25_26 t6Clean visClean2 xClean)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean3BobStart7003
  (honestSaltsOf_ssClean3 m2Clean noSkippedKeys_t7Clean plaintextTerms_visClean3 runTrace_ssClean3
   sendTerms_visClean3 ssClean3 storedSecrets_t7Clean storedStates_t7Clean t6Clean_length t7Clean
   visClean3)
open Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealDag7003
  (gamma_of_realTermAt ghostAndSemMatchSetup_gClean7003_real mkRealCommonNodes mkRealM1Nodes
   realBytesOf realSafeMemo_of_termAt realSafeMemo_plaintext realSafeMemo_pqSecrets7003
   realSafeMemo_recvTailTerm_0_1 realSafeMemo_recvTailTerm_1_2 realSafeMemo_stA0
   realSafeMemo_stA1 realSafeMemo_stB1)
open Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealSpqr7003
  (semPinned2_64_of_realSpqrMatch)
open Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted
  (bobTrials_clean2_exact encMsg1_mem_recvReps_clean3_real explains_clean2_real
   explains_clean3_real not_bobStartCollides_clean2_real not_explains_m1_real
   not_kyberMismatchOn_xClean_real not_recvCollisionOn_clean3_m1_real realSafeMemo_trialAA
   whisperTrials_clean3_m1_real xClean_mem_real)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (KeygenCompatLegacy baseLen bridgeSem checkEventsCompat checkKeygenCompatLegacy
   cliSetupMatchesRealPinned_of_keygen extraDelta keygenCompatLegacy_of_check patchInterpForKeygen
   realSpqrMatch_bridgeSem)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
  (explainsKeygen_to_legacy not_explainsKeygen_of_legacy)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore (shiftTerm)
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
   not_stepReadsCollision_bobStart_of_shift shift_context_of_explains
   stepsClean_of_bool)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
  (noCollisionFromKg_init noCollisionFromKg_nil noCollisionFromKg_run
   noCollisionFromKg_send_of_legacy not_nextEventCollidesKeygen_prekey_promoted_of_noFullExplains
   not_nextEventCollidesKeygen_prekey_start specHalfKeygen_of_noFull_and_noCol)

/-! ## 1. Witness Event Projections & Kernel Certificates -/

private def evKgAt (i : Nat) : RunEvent :=
  match traceKg[i]? with
  | some (.run ev) => ev
  | _ => { party := "", cmd := .send ⟨"", 0⟩, input := [], coins := [], exit := none }

private theorem traceKg_eq :
    traceKg = [.run (evKgAt 0), .run (evKgAt 1), .run (evKgAt 2), .run (evKgAt 3)] := rfl

/-- Dual-list coin freshness for `DecryptCloneNotPersistedCli.keygenSetup` and `traceKg`. -/
theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg := by
  decide +kernel

private theorem dcp_compat :
    checkKeygenCompatLegacy keygenSetup setup (evalFileListKg dcpKgFilesA)
      (evalFileListKg dcpKgFilesB) = true := by
  rfl_kernel

private theorem dcp_events_compat_full :
    checkEventsCompat keygenSetup setup traceKg m1Events = true := by
  unfold m1Events ev0 ev1_m1 ev2_m1 ev3_m1
  rw [bun0Raw_eq, coins0Raw_eq, out0Raw_eq, pt1M1Raw_eq, coins1Raw_eq,
      out1M1Raw_eq, coins2Raw_eq, coins3M1Raw_eq]
  rfl_kernel

private theorem dcp_events_compat_1 :
    checkEventsCompat keygenSetup setup [.run (evKgAt 0)] [.run ev0] = true := by
  unfold ev0
  rw [bun0Raw_eq, coins0Raw_eq, out0Raw_eq]
  rfl_kernel

private theorem dcp_events_compat_2 :
    checkEventsCompat keygenSetup setup
      [.run (evKgAt 0), .run (evKgAt 1)] [.run ev0, .run ev1_m1] = true := by
  unfold ev0 ev1_m1
  rw [bun0Raw_eq, coins0Raw_eq, out0Raw_eq, pt1M1Raw_eq, coins1Raw_eq, out1M1Raw_eq]
  rfl_kernel

private theorem dcp_events_compat_3 :
    checkEventsCompat keygenSetup setup
      [.run (evKgAt 0), .run (evKgAt 1), .run (evKgAt 2)]
      [.run ev0, .run ev1_m1, .run ev2_m1] = true := by
  unfold ev0 ev1_m1 ev2_m1
  rw [bun0Raw_eq, coins0Raw_eq, out0Raw_eq, pt1M1Raw_eq, coins1Raw_eq,
      out1M1Raw_eq, coins2Raw_eq]
  rfl_kernel

private theorem dcp_bobBk_consistent :
    checkBobBaseKeyConsistent keygenSetup traceKg = true := by
  rfl_kernel

private def hasInfixBool (a : HwBytes) : HwBytes → Bool
  | [] => a.isEmpty
  | x :: xs => List.isPrefixOf a (x :: xs) || hasInfixBool a xs

private theorem hasInfixBool_append_left (a : HwBytes) :
    ∀ (s t : HwBytes), hasInfixBool a t = true → hasInfixBool a (s ++ t) = true
  | [], _, h => h
  | _ :: xs, t, h => by
    simp only [List.cons_append, hasInfixBool, Bool.or_eq_true]
    exact Or.inr (hasInfixBool_append_left a xs t h)

private theorem isPrefixOf_of_isPrefix {a b : HwBytes} (h : a <+: b) :
    List.isPrefixOf a b = true := by
  obtain ⟨t, rfl⟩ := h
  induction a with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem not_isInfix_of_hasInfixBool_false {a b : HwBytes}
    (hf : hasInfixBool a b = false) : ¬ (a <:+: b) := by
  rintro ⟨s, t, rfl⟩
  have ht : hasInfixBool a (a ++ t) = true := by
    cases hat : a ++ t with
    | nil =>
      have ha : a = [] := (List.append_eq_nil_iff.mp hat).1
      subst ha; rfl
    | cons x xs =>
      simp only [hasInfixBool, Bool.or_eq_true]
      exact Or.inl (isPrefixOf_of_isPrefix ⟨t, hat⟩)
  have h1 := hasInfixBool_append_left a s (a ++ t) ht
  rw [← List.append_assoc, hf] at h1
  cases h1

private theorem pt1M1_not_infix_coins0 : ¬ (pt1M1Bytes <:+: coins0Bytes) :=
  not_isInfix_of_hasInfixBool_false (by rfl_kernel)

private theorem ev1Kg_input_eq : (evKgAt 1).input = pt1M1Bytes := by
  rfl_kernel

private theorem ev2Kg_head_eq : (evKgAt 2).input.head? = some wirePrekeyTag := by
  rfl_kernel

private def ev2KgBody : HwBytes := (evKgAt 2).input.tail

private theorem ev2Kg_input_eq : (evKgAt 2).input = wirePrekeyTag :: ev2KgBody :=
  eq_cons_tail_of_head? ev2Kg_head_eq

private theorem ev3Kg_input_eq : (evKgAt 3).input = wirePrekeyTag :: ev2KgBody :=
  (show (evKgAt 3).input = (evKgAt 2).input by rfl_kernel).trans ev2Kg_input_eq

private theorem ev2Kg_parses : (parsePreKeyWire (wirePrekeyTag :: ev2KgBody)).isSome = true := by
  rfl_kernel

private def pKg1 : PreKeyFields := (parsePreKeyWire (wirePrekeyTag :: ev2KgBody)).get ev2Kg_parses

private theorem parse_ev2Kg : parsePreKeyWire (wirePrekeyTag :: ev2KgBody) = some pKg1 :=
  (Option.some_get ev2Kg_parses).symm

private theorem dcp_pKg1_align :
    (pKg1.baseKey == (p1Of false).baseKey) &&
    (pKg1.kyberCiphertext == (p1Of false).kyberCiphertext) &&
    (pKg1.message == (p1Of false).message) &&
    (pKg1.version == (p1Of false).version) &&
    (pKg1.identityKey == (p1Of false).identityKey) &&
    (pKg1.inner == (p1Of false).inner) &&
    (pKg1.signedPreKeyId == 1#32) &&
    (pKg1.kyberPreKeyId == some 1#32) &&
    (pKg1.preKeyId == none) &&
    ((p1Of false).preKeyId == none) &&
    (pKg1.message == msg1M1Bytes) &&
    (pKg1.version == 4) &&
    (activeBobBaseKeyKg keygenSetup [.run (evKgAt 0), .run (evKgAt 1)] == none) &&
    (activeBobBaseKeyKg keygenSetup [.run (evKgAt 0), .run (evKgAt 1), .run (evKgAt 2)] ==
      some (pKg1.baseKey.take 33)) = true := by
  rfl_kernel

private theorem dcp_pKg1_props :
    pKg1.baseKey = (p1Of false).baseKey ∧
    pKg1.kyberCiphertext = (p1Of false).kyberCiphertext ∧
    pKg1.message = (p1Of false).message ∧
    pKg1.version = (p1Of false).version ∧
    pKg1.identityKey = (p1Of false).identityKey ∧
    pKg1.inner = (p1Of false).inner ∧
    pKg1.signedPreKeyId = 1#32 ∧
    pKg1.kyberPreKeyId = some 1#32 ∧
    pKg1.preKeyId = none ∧
    (p1Of false).preKeyId = none ∧
    pKg1.message = msg1M1Bytes ∧
    pKg1.version = 4 ∧
    activeBobBaseKeyKg keygenSetup [.run (evKgAt 0), .run (evKgAt 1)] = none ∧
    activeBobBaseKeyKg keygenSetup [.run (evKgAt 0), .run (evKgAt 1), .run (evKgAt 2)] =
      some (pKg1.baseKey.take 33) := by
  have h := dcp_pKg1_align
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

/-! ## 2. No-Post-PQXDH, Anchor Suffix, & Ratchet-Key Helpers -/

private theorem storedSecrets_t4 : storedSecrets t4 = pqSecrets7003 := by
  have h45 : storedSecrets t5 = storedSecrets t4 := by
    unfold t5 Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTr
      Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTrOpt
    dsimp only
    simp only [storedSecrets_append]; repeat erw [List.append_nil]
  exact h45.symm.trans storedSecrets_t5

private theorem dcp_noPostPqSt {r0 : ProtocolSetup} {tr0 : ExecTrace}
    (ha : r0.alice = "alice") (hb : r0.bob = "bob") (hopk : r0.withOpk = false)
    (hpref : setupTrace r0 ≤ tr0) (hsec : storedSecrets tr0 = pqSecrets7003) :
    ∀ i, baseLen false ≤ i → tr0.getLocalStateAt DY.Libsignal.PQXDH.PQXDHState i = none := by
  have hlen4 : (setupTrace r0).length = baseLen false := by
    rw [setupTrace_eq_t4 ha hb hopk, t4_length]; rfl
  have hsec0 : storedSecrets (setupTrace r0) = pqSecrets7003 := by
    rw [setupTrace_eq_t4 ha hb hopk]; exact storedSecrets_t4
  intro i hi
  exact noPostPqSt_of_storedSecrets_len hpref (by rw [hsec, hsec0]) i (hlen4.symm ▸ hi)

private theorem dcp_anchor_mem_stA0 {interp' : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {pts : List DY.Bytes}
    (cn : Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealDag7003.RealCommonNodes
      interp' S0 pts 64) :
    (gamma interp' S0 (gClean7003 false 64 0) (stateAnchorPair ⟨"alice", stA0Pure⟩).1 ++
     gamma interp' S0 (gClean7003 false 64 0) (stateAnchorPair ⟨"alice", stA0Pure⟩).2) ∈
      dcpAnchorSfxs := by
  obtain ⟨_, u, hu, hgt⟩ := realSafeMemo_recvTailTerm_0_1 (interp := interp') (S := S0)
    (g := gClean7003 false 64 0) (pts := pts) o1Pure.spk o1Pure.keys.ck
  dsimp only [stateAnchorPair, stA0Pure, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt,
    List.getLast?_singleton]
  change gamma interp' S0 (gClean7003 false 64 0) o1Pure.keys.ck ++
      gamma interp' S0 (gClean7003 false 64 0) (recvTailTerm _) ∈ dcpAnchorSfxs
  rw [gamma_of_realTermAt cn.ckInit, hgt]
  refine List.mem_append_left _ (List.mem_map_of_mem ?_)
  rcases hu with rfl | rfl | rfl | rfl | rfl <;> simp [dcpU32SmallList]

private theorem dcp_anchor_mem_stA1 {interp' : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {pts : List DY.Bytes}
    (cn : Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealDag7003.RealCommonNodes
      interp' S0 pts 64) :
    (gamma interp' S0 (gClean7003 false 64 0) (stateAnchorPair ⟨"alice", stA1Pure 64⟩).1 ++
     gamma interp' S0 (gClean7003 false 64 0) (stateAnchorPair ⟨"alice", stA1Pure 64⟩).2) ∈
      dcpAnchorSfxs := by
  obtain ⟨_, u, hu, hgt⟩ := realSafeMemo_recvTailTerm_0_1 (interp := interp') (S := S0)
    (g := gClean7003 false 64 0) (pts := pts) o1Pure.spk o1Pure.keys.ck
  dsimp only [stateAnchorPair, stA1Pure, Symbolic.Proofs.Tests.Shared.Composed.Runs.encSt,
    stA0Pure, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt, List.getLast?_singleton]
  change gamma interp' S0 (gClean7003 false 64 0) o1Pure.keys.ck ++
      gamma interp' S0 (gClean7003 false 64 0) (recvTailTerm _) ∈ dcpAnchorSfxs
  rw [gamma_of_realTermAt cn.ckInit, hgt]
  refine List.mem_append_left _ (List.mem_map_of_mem ?_)
  rcases hu with rfl | rfl | rfl | rfl | rfl <;> simp [dcpU32SmallList]

private theorem dcp_anchor_mem_stB1 {interp' : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {pts : List DY.Bytes}
    (cn : Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealDag7003.RealCommonNodes
      interp' S0 pts 64) :
    (gamma interp' S0 (gClean7003 false 64 0) (stateAnchorPair ⟨"bob", stB1Pure 64⟩).1 ++
     gamma interp' S0 (gClean7003 false 64 0) (stateAnchorPair ⟨"bob", stB1Pure 64⟩).2) ∈
      dcpAnchorSfxs := by
  have hcB'_eq : cB'Pure 64 =
      { ratchetKey := dhPk (tRnd 24 32), chainKey := (cB'Pure 64).chainKey, index := 1, rIdx := 2 } := rfl
  obtain ⟨_, u, hu, hgt⟩ := realSafeMemo_recvTailTerm_1_2 (interp := interp') (S := S0)
    (g := gClean7003 false 64 0) (pts := pts) (dhPk (tRnd 24 32)) (cB'Pure 64).chainKey
  dsimp only [stateAnchorPair, stB1Pure, List.getLast?_singleton]
  change gamma interp' S0 (gClean7003 false 64 0) (cB'Pure 64).chainKey ++
      gamma interp' S0 (gClean7003 false 64 0) (recvTailTerm (cB'Pure 64)) ∈ dcpAnchorSfxs
  rw [cB'Pure_chainKey_eq, gamma_of_realTermAt cn.stA1Cks, hcB'_eq, hgt]
  refine List.mem_append_right _ (List.mem_map_of_mem ?_)
  rcases hu with rfl | rfl | rfl | rfl | rfl <;> simp [dcpU32SmallList]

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

/-- `DecryptCloneNotPersistedCli.traceKg` admits no valid symbolic explanation or collision excuse
under `cliCompShapeKeygen` for any ELF image `elf`, interpretation, and record state permitted by
`KeygenFitsPinned keygenSetup (filesOf dcpKgFilesA) (filesOf dcpKgFilesB) elf`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf dcpKgFilesA) (filesOf dcpKgFilesB) elf)
      traceKg := by
  have hA : filesOf dcpKgFilesA = evalFileListKg dcpKgFilesA :=
    funext (filesOf_eq_evalFileListKg (by decide))
  have hB : filesOf dcpKgFilesB = evalFileListKg dcpKgFilesB :=
    funext (filesOf_eq_evalFileListKg (by decide))
  have hcompat0 : KeygenCompatLegacy keygenSetup setup
      (filesOf dcpKgFilesA) (filesOf dcpKgFilesB) := by
    rw [hA, hB]
    exact keygenCompatLegacy_of_check dcp_compat
  have hNoFull : ∀ interp (r : Symbolic.BugInjection.KeygenWitnessRec elf),
      KeygenFitsPinned keygenSetup (filesOf dcpKgFilesA) (filesOf dcpKgFilesB) elf interp r →
      ∀ g ss vis, ¬ DY.Libsignal.Composed.Refinement.Keygen.ExplainsKeygen
        interp CryptoGames.MLKEM.kyber1024KeyPair r.ks r.kb (realOpaqueSem interp) g ss vis traceKg := by
    intro interp r ⟨_, hks, hdA, hdB, hc, hreal⟩
    rcases r with ⟨ks, kb⟩
    dsimp only at hks hdA hdB
    subst hks
    have hcompat : KeygenCompatLegacy keygenSetup setup kb.rawDirA kb.rawDirB := by
      rw [hdA, hdB]; exact hcompat0
    exact not_explainsKeygen_of_legacy hc hreal hcompat dcp_events_compat_full
      (fun _ _ _ _ _ _ hfits _ hex => not_explains_m1_real hfits.2.2.1 hfits.2.2.2 hfits.1.1.2.1 hex)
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
  have hsem2 := semPinned2_64_of_realSpqrMatch hSpqr0
  have hc0 := hfits0.1.2.1
  have hReal0 := hfits0.1.2.2
  have ha0 : r0.alice = "alice" := rfl
  have hb0 : r0.bob = "bob" := rfl
  have hopk0 : r0.withOpk = false := rfl
  have tr := dcpTermsReady
  have hzeroR := shiftTermReady_lit (P := IsDhSk7003) (ByteArray.mk (Array.replicate 32 0))
  have hzeroN : noRandSize1Bool DY.Spqr.zeroKey = true := noRandSize1_lit _
  have hpt31R := shiftTermReady_rand_32 (P := IsDhSk7003) 31
  have hpt31N : noRandSize1Bool (tRnd 31 32) = true := noRandSize1_rand (by decide)
  obtain ⟨hp_bk, hp_ct, hp_msg, hp_ver, hp_ik, hp_inn, hp_spk, hp_kpk, hp_opkKg, hp_opk0,
      hp_msg1, hp_ver4, hact2, hact3⟩ := dcp_pKg1_props
  rw [traceKg_eq]
  -- Event 0: `.init`
  refine noCollisionFromKg_init rfl ?_
  dsimp only [List.nil_append]
  -- Event 1: `.send` (20-byte plaintext)
  refine noCollisionFromKg_send_of_legacy hc hreal hcompat dcp_events_compat_1 rfl
    (by rw [ev1Kg_input_eq]; decide) (by rw [ev1Kg_input_eq]; decide) ?_ ?_
  · intro interp1 r1 S1 g1 ss1 vis1 hf1 _ hex1 hg_pt
    rw [ev1Kg_input_eq] at hg_pt
    refine not_memoCollisionOn_send_pt hf1.1.2.1 hf1.1.2.2 hf1.1.1.1 hex1
      (by decide) (by decide) (by decide) ?_ hg_pt
    intro rEv hrEv
    simp only [List.mem_singleton, CliEvent.run.injEq] at hrEv
    subst hrEv
    dsimp only [ev0]
    rw [coins0Raw_eq]
    exact pt1M1_not_infix_coins0
  -- Event 2: fresh PreKey `.recv` (`bobStart`)
  dsimp only [List.cons_append, List.nil_append]
  refine noCollisionFromKg_run ?_ ?_
  · intro gAdv ssAdv visAdv hexAdv
    obtain ⟨_, hproj⟩ := explainsKeygen_to_legacy hc hreal hcompat dcp_events_compat_2 hexAdv
    have hexClean2 := explains_clean2_real hfits0 hSpqr0 hproj.hExp0
    obtain ⟨_, hkpk⟩ := ghostAndSemMatchSetup_gClean7003_real 64 hfits0 hexClean2.1
    have hNet2 : StepsNetSafe (ssClean2 64) := by
      intro s hs msg hm
      simp only [ssClean2, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> cases hm
    have hBobBk2 : checkBobBaseKeyConsistent keygenSetup [.run (evKgAt 0), .run (evKgAt 1)] = true :=
      checkBobBaseKeyConsistent_prefix (evs₂ := [.run (evKgAt 2), .run (evKgAt 3)]) dcp_bobBk_consistent
    have hexKg2 := explainsKeygen_of_shift hc hreal hKwf hexAdv.1 hcompat dcp_events_compat_2
      hBobBk2 hNet2 hexClean2
    obtain ⟨hr2, hts2, hsalts2, hsalts2_ok, hpref0_2, hprefN_2⟩ :=
      shift_context_of_explains hcompat (stepsClean_of_bool (by decide)) hNet2 hexClean2
    have hNoRead2 := not_readCollisionKeygen_of_no_recv_steps
      (interp := interp) (kemKeyGen := CryptoGames.MLKEM.kyber1024KeyPair)
      (ks := keygenSetup) (S := realOpaqueSem interp)
      (g := BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore.shiftGhost
        keygenSetup (baseLen setup.withOpk) (extraDelta setup.withOpk) (gClean7003 false 64 0))
      (L₀ := baseLen setup.withOpk) (Δ := extraDelta setup.withOpk)
      (ss0 := ssClean2 64) (evsKg := [.run (evKgAt 0), .run (evKgAt 1)])
      (fun s hs => by
        simp only [ssClean2, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> rfl)
    have hparse1 : parseTrSignalMsg (xClean 64).msg = some (encSig1Pure 64).2 :=
      parse_encMsg stA0Pure (tRnd 32 64) key0Pure (tRnd 31 32)
    have hRep2 := preKeyRep_mem_of_shift hc hcompat hexClean2.1 hr2
      tr.ek.1.1.2.2.1 tr.ct.1.1.2.2.1 tr.encMsg1.1.1.2.2.1
      (fun msg hm => by
        rw [hparse1] at hm; injection hm with hm; subst hm
        exact macLenOk_computeMac _ _ _ _)
      (fun p0 hp0 _ => by
        erw [parse_out1Of false] at hp0; injection hp0 with hp0; subst hp0
        exact ⟨pKg1, parse_ev2Kg, hp_bk, hp_ct, hp_msg, hp_ver, hp_ik, hp_inn, hp_spk, hp_kpk,
          Or.inl ⟨hp_opkKg, hp_opk0⟩⟩)
      (xClean_mem_real hfits0 hkpk hsem2)
    have hNoPost2 := dcp_noPostPqSt ha0 hb0 hopk0 hpref0_2
      (by rw [runTrace_ssClean2 ha0 hb0 hopk0]; exact storedSecrets_t6Clean 64)
    have cn := mkRealCommonNodes (interp := interp') (S := S0) (pts := [tRnd 31 32]) (cl₁ := 64)
      hc0 hReal0 hkpk hsem2
    have mn := mkRealM1Nodes hc0 hReal0 cn List.mem_cons_self
    have hSend2 : ∀ t ∈ ((visClean2 64).filter (·.kind == .send)).flatMap (·.terms),
        Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealDag7003.RealSafeMemo
          interp' S0 (gClean7003 false 64 0) [tRnd 31 32] t := by
      intro t ht; rw [sendTerms_visClean2 64] at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact realSafeMemo_of_termAt cn.ek
      · exact realSafeMemo_of_termAt cn.ctKem
      · exact realSafeMemo_of_termAt mn.out1
    have hSts2 : ∀ ls ∈ storedStates r0 (runTrace r0 (ssClean2 64)),
        Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealDag7003.RealSafeMemo
          interp' S0 (gClean7003 false 64 0) [tRnd 31 32] (DY.Comparse.serialize ls) := by
      rw [runTrace_ssClean2 ha0 hb0 hopk0, storedStates_t6Clean ha0 hb0 hopk0]
      intro ls hls
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
      rcases hls with rfl | rfl
      · exact realSafeMemo_stA0 cn
      · exact realSafeMemo_stA1 cn
    have hSec2 : ∀ t ∈ storedSecrets (runTrace r0 (ssClean2 64)),
        Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealDag7003.RealSafeMemo
          interp' S0 (gClean7003 false 64 0) [tRnd 31 32] t := by
      rw [runTrace_ssClean2 ha0 hb0 hopk0, storedSecrets_t6Clean]; exact realSafeMemo_pqSecrets7003 cn
    have hPts2 : ∀ t ∈ [tRnd 31 32],
        Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealDag7003.RealSafeMemo
          interp' S0 (gClean7003 false 64 0) [tRnd 31 32] t := by
      intro t ht; rcases List.mem_singleton.mp ht with rfl
      exact realSafeMemo_plaintext List.mem_cons_self (Or.inl rfl) rfl
    have hNew2 : ∀ t ∈ [(xClean 64).ek, (xClean 64).ct, (xClean 64).msg] ++
          (bobTrials r0 (runTrace r0 (ssClean2 64)) (p1Of false) (xClean 64) (encSig1Pure 64).2).flatMap
            (trialTerms (honestSaltsOf r0 (ssClean2 64)) (encSig1Pure 64).2),
        Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealDag7003.RealSafeMemo
          interp' S0 (gClean7003 false 64 0) [tRnd 31 32] t := by
      rw [runTrace_ssClean2 ha0 hb0 hopk0, bobTrials_clean2_exact ha0 hb0 hopk0 (t6Clean 64),
          honestSaltsOf_ssClean2 ha0 hb0 hopk0]
      intro t ht
      simp only [xClean, trialTerms, List.flatMap_cons, List.flatMap_nil, List.cons_append,
        List.nil_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | hdec0 | rfl | rfl | rfl | rfl | hdec1
      · exact realSafeMemo_of_termAt cn.ek
      · exact realSafeMemo_of_termAt cn.ctKem
      · exact realSafeMemo_of_termAt mn.out1
      · exact realSafeMemo_of_termAt cn.rkInit
      · exact realSafeMemo_of_termAt cn.ckInit
      · exact realSafeMemo_of_termAt cn.pqrInit
      · exact realSafeMemo_of_termAt cn.stA0Cks
      · exact realSafeMemo_of_termAt cn.stA1Cks
      · exact realSafeMemo_of_termAt cn.zA0Ckey
      · exact realSafeMemo_of_termAt cn.zA0Mkey
      · exact realSafeMemo_of_termAt cn.zA0Iv
      · exact realSafeMemo_of_termAt mn.zMac1
      · rw [symDec_symEnc_mem_eq hdec0]
        exact realSafeMemo_plaintext List.mem_cons_self (Or.inl rfl) rfl
      · exact realSafeMemo_of_termAt cn.a0Ckey
      · exact realSafeMemo_of_termAt cn.a0Mkey
      · exact realSafeMemo_of_termAt cn.a0Iv
      · exact realSafeMemo_of_termAt mn.mac1
      · rw [symDec_symEnc_mem_eq hdec1]
        exact realSafeMemo_plaintext List.mem_cons_self (Or.inl rfl) rfl
    have hAnc2 : ∀ ls ∈ storedStates r0 (runTrace r0 (ssClean2 64)),
        (gamma interp' S0 (gClean7003 false 64 0) (stateAnchorPair ls).1 ++
         gamma interp' S0 (gClean7003 false 64 0) (stateAnchorPair ls).2) ∈ dcpAnchorSfxs := by
      rw [runTrace_ssClean2 ha0 hb0 hopk0, storedStates_t6Clean ha0 hb0 hopk0]
      intro ls hls
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
      rcases hls with rfl | rfl
      · exact dcp_anchor_mem_stA0 cn
      · exact dcp_anchor_mem_stA1 cn
    obtain ⟨hM3_eq2, hM3_ex2, hM3_nb2, hM3_inj2⟩ := dcp_m3_of_realSafeMemo cn
      (plaintextTerms_visClean2 64) hSend2 hSts2 hSec2 hPts2 hNew2 hAnc2 dcp_extraLeaves_disj.1
    have hmkZ2R := shiftTermReady_trMsgKeys hzeroR tr.seedA0.1
    have hmkK2R := shiftTermReady_trMsgKeys tr.key0.1 tr.seedA0.1
    have hmkZ2N := noRandSize1_trMsgKeys hzeroN tr.seedA0.2
    have hmkK2N := noRandSize1_trMsgKeys tr.key0.2 tr.seedA0.2
    have hNoBob2 := not_bobStartCollidesOrImplicitRejectsOnKeygen_of_shift_ready
      (pKg := pKg1) (p0 := p1Of false) (x0 := xClean 64) (msg0 := (encSig1Pure 64).2)
      (P := IsDhSk7003)
      hc hreal hexAdv.1 hcompat hexClean2.1 hpref0_2 hprefN_2 hr2 hNoPost2
      hp_kpk (Or.inl ⟨hp_opkKg, hp_opk0⟩) (congrArg (List.take 33) hp_bk) hp_ct hp_inn
      hsalts2_ok tr.ct.1.1.1 tr.ct.1.1.2.2.1 tr.encMsg1.1.1.1 tr.encMsg1.1.1.2.2.1
      hparse1 (macLenOk_computeMac _ _ _ _)
      (by
        rw [runTrace_ssClean2 ha0 hb0 hopk0, bobTrials_clean2_exact ha0 hb0 hopk0 (t6Clean 64)]
        intro ctx hctx
        rcases List.mem_singleton.mp hctx with rfl
        exact ⟨tr.stA0MyIk.1.1.1, tr.stA0MyIk.1.1.2.2.1,
          tr.stA0PeerIk.1.1.1, tr.stA0PeerIk.1.1.2.2.1,
          fun s hs => by rcases List.mem_singleton.mp hs with rfl; exact ⟨tr.key0.1.1.1, tr.key0.1.1.2.2.1⟩,
          fun sd hsd => by injection hsd with h; subst h; exact ⟨tr.seedA0.1.1.1, tr.seedA0.1.1.2.2.1⟩⟩)
      (by
        rw [runTrace_ssClean2 ha0 hb0 hopk0, bobTrials_clean2_exact ha0 hb0 hopk0 (t6Clean 64),
            honestSaltsOf_ssClean2 ha0 hb0 hopk0]
        intro u hu
        simp only [xClean, trialTerms, List.flatMap_cons, List.flatMap_nil, List.cons_append,
          List.nil_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | hdec0 | rfl | rfl | rfl | rfl | hdec1
        · exact tr.ek.1
        · exact tr.ct.1
        · exact tr.encMsg1.1
        · exact tr.rkInit.1
        · exact tr.ckInit.1
        · exact tr.pqrInit.1
        · exact tr.stA0Cks.1
        · exact tr.stA1Cks.1
        · exact hmkZ2R.1
        · exact hmkZ2R.2.1
        · exact hmkZ2R.2.2
        · exact shiftTermReady_computeMac hmkZ2R.2.1 tr.stA0MyIk.1 tr.stA0PeerIk.1 tr.wire1.1
        · rw [symDec_symEnc_mem_eq hdec0]; exact hpt31R
        · exact hmkK2R.1
        · exact hmkK2R.2.1
        · exact hmkK2R.2.2
        · exact shiftTermReady_computeMac hmkK2R.2.1 tr.stA0MyIk.1 tr.stA0PeerIk.1 tr.wire1.1
        · rw [symDec_symEnc_mem_eq hdec1]; exact hpt31R)
      (by
        rw [sendTerms_visClean2 64]
        intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact tr.ek.1
        · exact tr.ct.1
        · exact tr.encMsg1.1)
      (by
        rw [runTrace_ssClean2 ha0 hb0 hopk0, storedStates_t6Clean ha0 hb0 hopk0]
        intro ls hls
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
        rcases hls with rfl | rfl
        · exact shiftTermReady_trStateProxyRoots_oneRecv "alice" stA0Pure _ rfl
            (fun u hu => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact tr.stA0MyIk.1
              · exact tr.stA0PeerIk.1
              · exact tr.stA0Rk.1
              · exact tr.stA0Dhs.1
              · exact tr.stA0Cks.1
              · exact tr.stA0Sid.1
              · exact tr.stA0Spqr.1
              · exact tr.spk.1
              · exact tr.ckInit.1)
        · exact shiftTermReady_trStateProxyRoots_oneRecv "alice" (stA1Pure 64) _ rfl
            (fun u hu => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact tr.stA0MyIk.1
              · exact tr.stA0PeerIk.1
              · exact tr.stA0Rk.1
              · exact tr.stA0Dhs.1
              · exact tr.stA1Cks.1
              · exact tr.stA0Sid.1
              · exact tr.stA1Spqr.1
              · exact tr.spk.1
              · exact tr.ckInit.1))
      (by
        rw [plaintextTerms_visClean2 64]
        intro u hu
        rcases List.mem_singleton.mp hu with rfl
        exact hpt31R)
      hM3_eq2 hM3_ex2 hM3_nb2 hM3_inj2
      (not_bobStartCollides_clean2_real hfits0 hkpk hsem2)
      (by
        refine extraLeavesDisjoint_of_realSafeMemo (pts := [tRnd 31 32])
          (plaintextTerms_visClean2 64) hSend2 hSts2 hSec2 hPts2 hNew2 ?_ hAnc2
          dcp_extraLeaves_disj.1 dcp_extraLeaves_disj.2
        rw [runTrace_ssClean2 ha0 hb0 hopk0, bobTrials_clean2_exact ha0 hb0 hopk0 (t6Clean 64),
            honestSaltsOf_ssClean2 ha0 hb0 hopk0]
        intro u hu
        simp only [xClean, trialTerms, List.flatMap_cons, List.flatMap_nil, List.cons_append,
          List.nil_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | hdec0 | rfl | rfl | rfl | rfl | hdec1
        · exact tr.ek.2
        · exact tr.ct.2
        · exact tr.encMsg1.2
        · exact tr.rkInit.2
        · exact tr.ckInit.2
        · exact tr.pqrInit.2
        · exact tr.stA0Cks.2
        · exact tr.stA1Cks.2
        · exact hmkZ2N.1
        · exact hmkZ2N.2.1
        · exact hmkZ2N.2.2
        · exact noRandSize1_computeMac hmkZ2N.2.1 tr.stA0MyIk.2 tr.stA0PeerIk.2 tr.wire1.2
        · rw [symDec_symEnc_mem_eq hdec0]; exact hpt31N
        · exact hmkK2N.1
        · exact hmkK2N.2.1
        · exact hmkK2N.2.2
        · exact noRandSize1_computeMac hmkK2N.2.1 tr.stA0MyIk.2 tr.stA0PeerIk.2 tr.wire1.2
        · rw [symDec_symEnc_mem_eq hdec1]; exact hpt31N)
    rw [← hsalts2] at hNoBob2
    exact not_nextEventCollidesKeygen_prekey_start rfl ev2Kg_input_eq (by decide) parse_ev2Kg
      (by rintro ⟨h1, _⟩; rw [hact2] at h1; cases h1)
      hexKg2 hNoRead2 hRep2 hNoBob2
  -- Event 3: final failing promoted PreKey replay `.recv`
  dsimp only [List.cons_append, List.nil_append]
  refine noCollisionFromKg_run ?_ noCollisionFromKg_nil
  intro gAdv ssAdv visAdv hexAdv
  obtain ⟨_, hproj⟩ := explainsKeygen_to_legacy hc hreal hcompat dcp_events_compat_3 hexAdv
  have hexClean3 := explains_clean3_real hfits0 hSpqr0 hproj.hExp0
  obtain ⟨_, hkpk⟩ := ghostAndSemMatchSetup_gClean7003_real 64 hfits0 hexClean3.1
  have hNet3 : StepsNetSafe (ssClean3 64) := by
    intro s hs msg hm
    simp only [ssClean3, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> cases hm
  have hBobBk3 : checkBobBaseKeyConsistent keygenSetup
      [.run (evKgAt 0), .run (evKgAt 1), .run (evKgAt 2)] = true :=
    checkBobBaseKeyConsistent_prefix (evs₂ := [.run (evKgAt 3)]) dcp_bobBk_consistent
  have hexKg3 := explainsKeygen_of_shift hc hreal hKwf hexAdv.1 hcompat dcp_events_compat_3
    hBobBk3 hNet3 hexClean3
  obtain ⟨hr3, hts3, hsalts3, hsalts3_ok, hpref0_3, hprefN_3⟩ :=
    shift_context_of_explains hcompat (stepsClean_of_bool (by decide)) hNet3 hexClean3
  have hNoRead3 : ¬ DY.Libsignal.Composed.Refinement.Keygen.ReadCollisionKeygen
      interp CryptoGames.MLKEM.kyber1024KeyPair keygenSetup (realOpaqueSem interp)
      (BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore.shiftGhost
        keygenSetup (baseLen setup.withOpk) (extraDelta setup.withOpk) (gClean7003 false 64 0))
      ((ssClean3 64).map (shiftStep (baseLen setup.withOpk) (extraDelta setup.withOpk)))
      [.run (evKgAt 0), .run (evKgAt 1), .run (evKgAt 2)] := by
    refine not_readCollisionKeygen_of_recvSplits ?_
    intro ⟨ss₁0, m0, ss₂0⟩ hmem evs₁ ev evs₂ vis₁N out hevs _ _ hcnt _
    simp only [BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol.recvSplits,
      BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol.recvSplitsAux,
      ssClean3, m0Of, m1Clean, m2Clean,
      BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol.isRecvReadStep,
      Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append, List.append_nil,
      List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    have hev_eq : ev = evKgAt 2 := by
      rcases evs₁ with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, rest⟩⟩⟩
      · simp only [DY.Libsignal.Composed.Refinement.Step.cls] at hcnt
        exact absurd hcnt (by decide)
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hevs
        rcases hevs with ⟨rfl, _⟩
        simp only [BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol.isExitZeroRunKg,
          DY.Libsignal.Composed.Refinement.Step.cls, evKgAt, traceKg] at hcnt
        exact absurd hcnt (by decide)
      · simp only [List.cons_append, List.nil_append, List.cons.injEq,
          DY.Libsignal.Composed.Refinement.Keygen.CliEventKg.run.injEq] at hevs
        exact hevs.2.2.1.symm
      · have hlen := congrArg List.length hevs
        simp at hlen
    subst hev_eq
    have hsetupRel := shiftTraceRel_setup keygenSetup r0 hcompat.1 hcompat.2.1
      (by simp [r0, compRecordsReal]) hcompat.2.2.2.2.1 hcompat.2.2.2.2.2.1
    have hwf3 := hexClean3.2.2.1.2.2.1
    have hwf2 : DY.Libsignal.Composed.Refinement.StepsWF (ssClean2 64) (setupTrace r0) :=
      ⟨hwf3.1, hwf3.2.1, hwf3.2.2.1, hwf3.2.2.2.1, trivial⟩
    have hsh3 := stepsShiftOk_of_matchesEventsAt hexClean3.2.2.2
    have hsh2 : BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftStep.StepsShiftOk
        (ssClean2 64) (setupTrace r0) :=
      ⟨hsh3.1, hsh3.2.1, hsh3.2.2.1, hsh3.2.2.2.1, trivial⟩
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
    have hNoKyber := not_kyberMismatchOnKeygen_of_shift (pKg := pKg1) (p0 := p1Of false)
      (x0 := xClean 64) hc hreal hexAdv.1 hcompat hexClean3.1 hp_kpk hp_ct
      tr.ct.1.1.1 tr.ct.1.1.2.2.1 (not_kyberMismatchOn_xClean_real (p1Of false) hfits0)
    exact not_stepReadsCollision_bobStart_of_shift hr2
      (by rw [ev2Kg_input_eq]; exact parse_ev2Kg) hek25 hct26 hmsg37 hNoKyber
  have hparse1 : parseTrSignalMsg (encMsg1Pure 64) = some (encSig1Pure 64).2 :=
    parse_encMsg stA0Pure (tRnd 32 64) key0Pure (tRnd 31 32)
  have hRep3 := recvRep_mem_of_shift hc hexClean3.1 hr3 tr.encMsg1.1.1.2.2.1
    (fun msg hm => by
      rw [hparse1] at hm; injection hm with hm; subst hm
      exact macLenOk_computeMac _ _ _ _)
    (by
      rw [runTrace_ssClean3 ha0 hb0 hopk0]
      exact encMsg1_mem_recvReps_clean3_real hc0 hReal0 hkpk hsem2)
  have hNoPost3 := dcp_noPostPqSt ha0 hb0 hopk0 hpref0_3
    (by rw [runTrace_ssClean3 ha0 hb0 hopk0]; exact storedSecrets_t7Clean 64)
  have cn := mkRealCommonNodes (interp := interp') (S := S0) (pts := [tRnd 31 32]) (cl₁ := 64)
    hc0 hReal0 hkpk hsem2
  have mn := mkRealM1Nodes hc0 hReal0 cn List.mem_cons_self
  have hSend3 : ∀ t ∈ ((visClean3 64).filter (·.kind == .send)).flatMap (·.terms),
      Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealDag7003.RealSafeMemo
        interp' S0 (gClean7003 false 64 0) [tRnd 31 32] t := by
    intro t ht; rw [sendTerms_visClean3 64] at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact realSafeMemo_of_termAt cn.ek
    · exact realSafeMemo_of_termAt cn.ctKem
    · exact realSafeMemo_of_termAt mn.out1
  have hSts3 : ∀ ls ∈ storedStates r0 (runTrace r0 (ssClean3 64)),
      Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealDag7003.RealSafeMemo
        interp' S0 (gClean7003 false 64 0) [tRnd 31 32] (DY.Comparse.serialize ls) := by
    rw [runTrace_ssClean3 ha0 hb0 hopk0, storedStates_t7Clean ha0 hb0 hopk0]
    intro ls hls
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
    rcases hls with rfl | rfl | rfl
    · exact realSafeMemo_stA0 cn
    · exact realSafeMemo_stA1 cn
    · exact realSafeMemo_stB1 cn
  have hSec3 : ∀ t ∈ storedSecrets (runTrace r0 (ssClean3 64)),
      Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealDag7003.RealSafeMemo
        interp' S0 (gClean7003 false 64 0) [tRnd 31 32] t := by
    rw [runTrace_ssClean3 ha0 hb0 hopk0, storedSecrets_t7Clean]; exact realSafeMemo_pqSecrets7003 cn
  have hPts3 : ∀ t ∈ [tRnd 31 32],
      Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealDag7003.RealSafeMemo
        interp' S0 (gClean7003 false 64 0) [tRnd 31 32] t := by
    intro t ht; rcases List.mem_singleton.mp ht with rfl
    exact realSafeMemo_plaintext List.mem_cons_self (Or.inl rfl) rfl
  have hNew3 : ∀ t ∈ encMsg1Pure 64 ::
        (whisperTrials interp' r0 S0 (gClean7003 false 64 0) (runTrace r0 (ssClean3 64))
          (encSig1Pure 64).2).flatMap
          (trialTerms (honestSaltsOf r0 (ssClean3 64)) (encSig1Pure 64).2),
      Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealDag7003.RealSafeMemo
        interp' S0 (gClean7003 false 64 0) [tRnd 31 32] t := by
    rw [runTrace_ssClean3 ha0 hb0 hopk0,
        whisperTrials_clean3_m1_real hc0 hReal0 ha0 hb0 hopk0 hkpk hsem2,
        honestSaltsOf_ssClean3 ha0 hb0 hopk0]
    intro t ht
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append] at ht
    rcases ht with rfl | ht0 | ht1 | htB
    · exact realSafeMemo_of_termAt mn.out1
    · exact realSafeMemo_trialAA mn _ t ht0
    · exact realSafeMemo_trialAA mn _ t ht1
    · simp only [trialTerms, List.append_nil, List.mem_singleton] at htB
      rw [htB, cB'Pure_chainKey_eq]; exact realSafeMemo_of_termAt cn.stA1Cks
  have hAnc3 : ∀ ls ∈ storedStates r0 (runTrace r0 (ssClean3 64)),
      (gamma interp' S0 (gClean7003 false 64 0) (stateAnchorPair ls).1 ++
       gamma interp' S0 (gClean7003 false 64 0) (stateAnchorPair ls).2) ∈ dcpAnchorSfxs := by
    rw [runTrace_ssClean3 ha0 hb0 hopk0, storedStates_t7Clean ha0 hb0 hopk0]
    intro ls hls
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
    rcases hls with rfl | rfl | rfl
    · exact dcp_anchor_mem_stA0 cn
    · exact dcp_anchor_mem_stA1 cn
    · exact dcp_anchor_mem_stB1 cn
  obtain ⟨hM3_eq3, hM3_ex3, hM3_nb3, hM3_inj3⟩ := dcp_m3_of_realSafeMemo cn
    (plaintextTerms_visClean3 64) hSend3 hSts3 hSec3 hPts3 hNew3 hAnc3 dcp_extraLeaves_disj.1
  have hmkZ3R := shiftTermReady_trMsgKeys hzeroR tr.seedAA0.1
  have hmkK3R := shiftTermReady_trMsgKeys tr.key0.1 tr.seedAA0.1
  have hmkZ3N := noRandSize1_trMsgKeys hzeroN tr.seedAA0.2
  have hmkK3N := noRandSize1_trMsgKeys tr.key0.2 tr.seedAA0.2
  have hNoRecv3 := not_recvCollisionOnKeygen_of_shift_ready
    (t0 := encMsg1Pure 64) (msg0 := (encSig1Pure 64).2) (P := IsDhSk7003)
    hc hcompat hexClean3.1 hpref0_3 hprefN_3 hr3 hts3 hNoPost3 hsalts3_ok
    tr.encMsg1.1.1.1 tr.encMsg1.1.1.2.2.1 hparse1 (macLenOk_computeMac _ _ _ _)
    (by
      rw [runTrace_ssClean3 ha0 hb0 hopk0,
          whisperTrials_clean3_m1_real hc0 hReal0 ha0 hb0 hopk0 hkpk hsem2]
      intro ctx hctx
      have hownA : ∀ s ∈
          [ ({ st := stA0Pure.spqr, msg := pqMsg1Pure 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack,
            ({ st := (stA1Pure 64).spqr, msg := pqMsg1Pure 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack ],
          BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore.DhNormalized s ∧
          BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe.StrictShiftSafe s := by
        intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · have h := shiftTermReady_spqrRecvKey tr.stA0Spqr.1 tr.pqMsg1.1
          exact ⟨h.1.1, h.1.2.2.1⟩
        · have h := shiftTermReady_spqrRecvKey tr.stA1Spqr.1 tr.pqMsg1.1
          exact ⟨h.1.1, h.1.2.2.1⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hctx
      rcases hctx with rfl | rfl | rfl
      · exact ⟨tr.stA0PeerIk.1.1.1, tr.stA0PeerIk.1.1.2.2.1,
          tr.stA0MyIk.1.1.1, tr.stA0MyIk.1.1.2.2.1, hownA,
          fun sd hsd => by injection hsd with h; subst h; exact ⟨tr.seedAA0.1.1.1, tr.seedAA0.1.1.2.2.1⟩⟩
      · exact ⟨tr.stA0PeerIk.1.1.1, tr.stA0PeerIk.1.1.2.2.1,
          tr.stA0MyIk.1.1.1, tr.stA0MyIk.1.1.2.2.1, hownA,
          fun sd hsd => by injection hsd with h; subst h; exact ⟨tr.seedAA0.1.1.1, tr.seedAA0.1.1.2.2.1⟩⟩
      · exact ⟨tr.stB1PeerIk.1.1, tr.stB1PeerIk.1.2.2.1,
          tr.stB1MyIk.1.1, tr.stB1MyIk.1.2.2.1,
          (fun _ hs => by cases hs), (fun _ hsd => by cases hsd)⟩)
    (by
      rw [runTrace_ssClean3 ha0 hb0 hopk0,
          whisperTrials_clean3_m1_real hc0 hReal0 ha0 hb0 hopk0 hkpk hsem2,
          honestSaltsOf_ssClean3 ha0 hb0 hopk0]
      intro u hu
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append] at hu
      have hTrialAA_ok : ∀ own t,
          t ∈ trialTerms [DY.Spqr.zeroKey, key0Pure] (encSig1Pure 64).2
            { peerIk := stA0Pure.peerIk, myIk := stA0Pure.myIk,
              extra := [(createChain stA0Pure.rk (dhPk (tRnd 24 32)) (tRnd 24 32)).2,
                        (kdfCk (createChain stA0Pure.rk (dhPk (tRnd 24 32)) (tRnd 24 32)).2).1],
              ownSalts := own,
              seed? := some (kdfCk (createChain stA0Pure.rk (dhPk (tRnd 24 32)) (tRnd 24 32)).2).2 } →
          Symbolic.BugInjection.Disproofs.Impl.DecryptCloneNotPersisted.NodesShiftReady.ShiftTermReady
            IsDhSk7003 t := by
        intro own t ht
        simp only [trialTerms, List.flatMap_cons, List.flatMap_nil, List.cons_append,
          List.nil_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | hdec0 | rfl | rfl | rfl | rfl | hdec1
        · exact tr.ckAA0.1
        · exact tr.ckAA1.1
        · exact hmkZ3R.1
        · exact hmkZ3R.2.1
        · exact hmkZ3R.2.2
        · exact shiftTermReady_computeMac hmkZ3R.2.1 tr.stA0PeerIk.1 tr.stA0MyIk.1 tr.wire1.1
        · rw [symDec_symEnc_mem_eq hdec0]; exact hpt31R
        · exact hmkK3R.1
        · exact hmkK3R.2.1
        · exact hmkK3R.2.2
        · exact shiftTermReady_computeMac hmkK3R.2.1 tr.stA0PeerIk.1 tr.stA0MyIk.1 tr.wire1.1
        · rw [symDec_symEnc_mem_eq hdec1]; exact hpt31R
      rcases hu with rfl | ht0 | ht1 | htB
      · exact tr.encMsg1.1
      · exact hTrialAA_ok _ u ht0
      · exact hTrialAA_ok _ u ht1
      · simp only [trialTerms, List.append_nil, List.mem_singleton] at htB
        rw [htB]; exact tr.cB'Ck.1)
    (by
      rw [sendTerms_visClean3 64]
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      · exact tr.ek.1
      · exact tr.ct.1
      · exact tr.encMsg1.1)
    (by
      rw [runTrace_ssClean3 ha0 hb0 hopk0, storedStates_t7Clean ha0 hb0 hopk0]
      intro ls hls
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
      rcases hls with rfl | rfl | rfl
      · exact shiftTermReady_trStateProxyRoots_oneRecv "alice" stA0Pure _ rfl
          (fun u hu => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact tr.stA0MyIk.1
            · exact tr.stA0PeerIk.1
            · exact tr.stA0Rk.1
            · exact tr.stA0Dhs.1
            · exact tr.stA0Cks.1
            · exact tr.stA0Sid.1
            · exact tr.stA0Spqr.1
            · exact tr.spk.1
            · exact tr.ckInit.1)
      · exact shiftTermReady_trStateProxyRoots_oneRecv "alice" (stA1Pure 64) _ rfl
          (fun u hu => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact tr.stA0MyIk.1
            · exact tr.stA0PeerIk.1
            · exact tr.stA0Rk.1
            · exact tr.stA0Dhs.1
            · exact tr.stA1Cks.1
            · exact tr.stA0Sid.1
            · exact tr.stA1Spqr.1
            · exact tr.spk.1
            · exact tr.ckInit.1)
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
            · exact tr.pk4.1
            · exact tr.cB'Ck.1))
    (by
      rw [plaintextTerms_visClean3 64]
      intro u hu
      rcases List.mem_singleton.mp hu with rfl
      exact hpt31R)
    hM3_eq3 hM3_ex3 hM3_nb3 hM3_inj3
    (by
      rw [runTrace_ssClean3 ha0 hb0 hopk0, honestSaltsOf_ssClean3 ha0 hb0 hopk0]
      exact not_recvCollisionOn_clean3_m1_real hc0 hReal0 hSpqr0 ha0 hb0 hopk0 hkpk hsem2)
    (by
      refine extraLeavesDisjoint_of_realSafeMemo (pts := [tRnd 31 32])
        (plaintextTerms_visClean3 64) hSend3 hSts3 hSec3 hPts3 hNew3 ?_ hAnc3
        dcp_extraLeaves_disj.1 dcp_extraLeaves_disj.2
      rw [runTrace_ssClean3 ha0 hb0 hopk0,
          whisperTrials_clean3_m1_real hc0 hReal0 ha0 hb0 hopk0 hkpk hsem2,
          honestSaltsOf_ssClean3 ha0 hb0 hopk0]
      intro u hu
      have hTrialAA_nr : ∀ own t,
          t ∈ trialTerms [DY.Spqr.zeroKey, key0Pure] (encSig1Pure 64).2
            { peerIk := stA0Pure.peerIk, myIk := stA0Pure.myIk,
              extra := [(createChain stA0Pure.rk (dhPk (tRnd 24 32)) (tRnd 24 32)).2,
                        (kdfCk (createChain stA0Pure.rk (dhPk (tRnd 24 32)) (tRnd 24 32)).2).1],
              ownSalts := own,
              seed? := some (kdfCk (createChain stA0Pure.rk (dhPk (tRnd 24 32)) (tRnd 24 32)).2).2 } →
          noRandSize1Bool t = true := by
        intro own t ht
        simp only [trialTerms, List.flatMap_cons, List.flatMap_nil, List.cons_append,
          List.nil_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | hdec0 | rfl | rfl | rfl | rfl | hdec1
        · exact tr.ckAA0.2
        · exact tr.ckAA1.2
        · exact hmkZ3N.1
        · exact hmkZ3N.2.1
        · exact hmkZ3N.2.2
        · exact noRandSize1_computeMac hmkZ3N.2.1 tr.stA0PeerIk.2 tr.stA0MyIk.2 tr.wire1.2
        · rw [symDec_symEnc_mem_eq hdec0]; exact hpt31N
        · exact hmkK3N.1
        · exact hmkK3N.2.1
        · exact hmkK3N.2.2
        · exact noRandSize1_computeMac hmkK3N.2.1 tr.stA0PeerIk.2 tr.stA0MyIk.2 tr.wire1.2
        · rw [symDec_symEnc_mem_eq hdec1]; exact hpt31N
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append] at hu
      rcases hu with rfl | ht0 | ht1 | htB
      · exact tr.encMsg1.2
      · exact hTrialAA_nr _ u ht0
      · exact hTrialAA_nr _ u ht1
      · simp only [trialTerms, List.append_nil, List.mem_singleton] at htB
        rw [htB]; exact tr.cB'Ck.2)
  have hNoResel3 := not_reselectCollisionOnKeygen_of_shift_rk_inj
    (visN := (visClean3 64).map (shiftVisEntry (baseLen setup.withOpk) (extraDelta setup.withOpk)))
    (saltsN := honestSaltsOfKeygen keygenSetup
      ((ssClean3 64).map (shiftStep (baseLen setup.withOpk) (extraDelta setup.withOpk))))
    (t0 := encMsg1Pure 64) (msg0 := (encSig1Pure 64).2)
    hc hcompat hexClean3.1 hr3 hts3 tr.encMsg1.1.1.1 tr.encMsg1.1.1.2.2.1 hparse1
    (macLenOk_computeMac _ _ _ _)
    (by
      intro rk hrk hgamEq
      rw [runTrace_ssClean3 ha0 hb0 hopk0,
          storedRatchetKeys_of_noSkippedKeys (noSkippedKeys_t7Clean 64)] at hrk
      have hav : availableStates r0 (t7Clean 64) = [stA0Pure, stA1Pure 64, stB1Pure 64] := by
        unfold availableStates; rw [storedStates_t7Clean ha0 hb0 hopk0]; rfl
      rw [hav] at hrk
      simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append,
        List.nil_append, List.append_nil, List.map,
        stA0Pure, stA1Pure, stB1Pure, cB'Pure, Symbolic.Proofs.Tests.Shared.Composed.Runs.encSt,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.ratchetState,
        Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Nodes.cBPure,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt, o1Pure,
        List.mem_cons, List.not_mem_nil, or_false] at hrk
      have hmrk : (encSig1Pure 64).2.ratchetKey = dhPk (tRnd 24 32) := rfl
      rw [hmrk] at hgamEq ⊢
      rcases hrk with rfl | rfl | rfl
      · rw [gamma_of_realTermAt cn.pk2, gamma_of_realTermAt cn.pk4] at hgamEq
        exact absurd hgamEq (by decide)
      · rw [gamma_of_realTermAt cn.pk2, gamma_of_realTermAt cn.pk4] at hgamEq
        exact absurd hgamEq (by decide)
      · rfl)
  rw [← hsalts3] at hNoRecv3
  exact not_nextEventCollidesKeygen_prekey_promoted_of_noFullExplains rfl ev3Kg_input_eq
    (by decide) parse_ev2Kg ⟨hact3, hp_ver4⟩ hexKg3 hNoRead3
    (by rw [hp_msg1]; exact hRep3)
    (by
      have heq_full : [.run (evKgAt 0), .run (evKgAt 1), .run (evKgAt 2)] ++ [.run (evKgAt 3)] =
          traceKg := rfl
      rw [heq_full]; exact hFull)
    hNoRecv3 hNoResel3

end Symbolic.BugInjection.Disproofs.Impl.DecryptCloneNotPersisted.Nodes
