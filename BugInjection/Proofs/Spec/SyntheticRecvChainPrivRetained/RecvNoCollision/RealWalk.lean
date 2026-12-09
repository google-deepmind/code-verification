/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.DefsI0
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.Schedule
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.Gamma
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.RealLeak
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.DagData
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.HandshakeWalk
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.SendTrials
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.RealDag
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.RealSpqrDefs
public import BugInjection.Proofs.Spec.RealPrims.SpqrEval -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.FastHex
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.RealSpqrCert0
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.RealSpqrCert1
import DyLeanLemmas.DY.Bytes.Basic
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse

/-!
# Real-Primitive + Real-SPQR 4-Call DAG Walk (`RecvNoCollision/RealWalk.lean`)
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealWalk

open scoped DY.Libsignal.Composed
attribute [local instance]
  DY.Libsignal.Composed.instBytesFunctor_symbolic
  DY.Libsignal.Composed.instBytesLength_symbolic
  DY.Libsignal.Composed.instAttackerKnowledge_symbolic
  DY.Libsignal.Composed.instExecTraceTypes_symbolic
  DY.Libsignal.Composed.instBaseAttackerKnowledge_symbolic
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecEntryT
  DY.Libsignal.Composed.instHasExecEntryTBaseAttackerKnowledge
  DY.Libsignal.Composed.instHasExecTrace
  DY.Libsignal.Composed.instHasSubF
  DY.Libsignal.Composed.instHasSubFAttackerKnowledge
  DY.Libsignal.Composed.instHasSubFLength

open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (CliHooks)
open DY (Bytes ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.PQKem (kemPk kemEncap)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH (PQXDHState serializedIk pqxdhIkm pqxdhKdf pqxdhLabel discontinuity)
open DY.Libsignal.TripleRatchet
  (TRState TRSignalMsg lit litByte zeroSalt messageVersion hmac kdfCk kdfRk createChain
   trMsgKeys computeMac parseTrSignalMsg spqrA2B spqrB2A)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost VisEntry TrialCtx PreKeyFields PreKeyRep Step
   GhostAndSemMatchSetup MemoCollisionOn RecvCollisionOn
   setupTrace setupRandoms setupSent setupSecret setupPublic secretBytes pubBytes ecKey preKeyWire
   runTrace storedStates availableStates ownKeys principalTerms prefixTerms honestSaltsOf
   whisperTrials bobTrials trialTerms plaintextTerms randTerm litOf spqrKeyBytes gamma' gamma)
open DY.Libsignal.Composed.Refinement.Cli (RealPrimsMatch)
open Symbolic.BugInjection (fillFresh)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (rnd encSig parse_encMsg createChain_comm)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (ikA ikB spkB pqskB t4_length o1 keys1 dhsA stA0)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (serialize_local_pqxdh_eq_bridge slowString_serialize_eq slowNat_serialize_succ
   slowNat_serialize_zero concatPrefixes_cons concatPrefixes_nil alice_utf8_sizes bob_utf8_sizes)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
  (RealSpqrSemantics spqrInitFast spqrChainKeyFast spqrSendFuelOk spqrSendStateFast
   spqrSendKeyFast spqrSendMsgFast spqrRecvFuelOk spqrRecvStateFast
   gamma'_spqrInit_real gamma'_spqrChainKey_real gamma'_spqrSendState_real
   gamma'_spqrSendKey_real gamma'_spqrSendMsg_real gamma'_spqrRecvState_real)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.DefsI0 (rcprSetup rcprPubOfIdx CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained
  (ev ev0Coins_eq ev0KyberEnt_eq ev1_to_ev2 ev3_to_ev4 ev2Coins_eq
   ValidCoinLens pt0Clean coins0Clean key0Clean pqm0Clean m0Clean stA1Clean
   dhsB1Clean cBClean cB'Clean stB2Clean pt1Clean coins1Clean key1Clean pqm1Clean m1Clean stB3Clean
   pqAddrBytes gClean gClean_sigma_lt22 gClean_sigma_22 gClean_sigma_23 gClean_sigma_24
   gClean_sigma_31 gClean_sigma_32 gClean_sigma_38 gClean_sigma_47 gClean_sigma_48
   gClean_addr_m0 gClean_addr_m1 setupRandomsAt_of_realFit gamma_kemPk_pqskB_gClean_real real_pub_of_secretIdx)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.FastHex
  (ev1In_eq ev1Coins_eq ev2In_eq ev3In_eq ev3Coins_eq ev4In_eq ev2InFast_eq_preKeyWire ev4InFast_eq_whisper)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealSpqrDefs
  (stA0SpqrBytes stA1SpqrBytes stB0SpqrBytes stB2SpqrBytes stB3SpqrBytes)
export Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealSpqrDefs
  (stA0SpqrBytes stA1SpqrBytes stB0SpqrBytes stB2SpqrBytes stB3SpqrBytes)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.DagData
  (dagSize dagOp dagBytes honestSaltIds aliceBobAddrBytes sendPtTs sendPtBytes sendWmacId getSendRow getTrialRow allSeedEntries)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.HandshakeWalk
  (r0 bool_ser_false bool_ser_true pqSecretsList
   isKdfOp isConcatOp isTrunc8Op isLitOp isSymEncPtOp isTrWireOp
   kdf_of_isKdfOp concat_of_isConcatOp trunc8_of_isTrunc8Op norm_dhPk agree_dhPk createChain_dhPk)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.SendTrials
  (pqKeyOf pqMsgOf sendStOf sendMsgOf cleanSendMsg sendPtBytes_len_lt8
   sendRowOk all_send_rows_ok trialRowMatches seedEntryOk allSeedTuples all_seed_entries_ok checkCreateChain)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealDag
  (realDagBytes SafeMemoReal TermAtReal
   termAtReal_litOf termAtReal_concat termAtReal_symEncPt termAtReal_trWire termAtReal_of_opaque
   safeMemoReal_kemPk safeMemoReal_spqrInit safeMemoReal_spqrSend safeMemoReal_spqrRecvState_pack
   safeMemoReal_lit_short termAtReal_lit_b termAtReal_strLit termAtReal_rand_b termAtReal_concat_b
   termAtReal_dhPk_b termAtReal_dh_b termAtReal_dh_symm_b termAtReal_kdf_b termAtReal_kemEncap_b
   wmkInfo_termAtReal termAtReal_computeMac termAtReal_trMsgKeys safeMemoReal_trialTerms)

/-! ## 1. Canonical Coin Schedule `cls₀` & `r0` Normalization -/

def cls₀ : Nat → Nat := fun _ => 64
theorem validCoinLens_cls₀ : ValidCoinLens cls₀ := fun _ _ => Or.inr (Or.inr rfl)

attribute [local irreducible] Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.ev

theorem r_alice_eq_real {iw : ExternInterpretation × CliHooks} {r : ProtocolSetup} (hfit : CliSetupMatchesRealPinned rcprSetup iw r) : r.alice = "alice" := hfit.2.2.1
theorem r_bob_eq_real {iw : ExternInterpretation × CliHooks} {r : ProtocolSetup} (hfit : CliSetupMatchesRealPinned rcprSetup iw r) : r.bob = "bob" := hfit.2.2.2
theorem r_withOpk_eq_real {iw : ExternInterpretation × CliHooks} {r : ProtocolSetup} (hfit : CliSetupMatchesRealPinned rcprSetup iw r) : r.withOpk = false := hfit.1.1.2.1
theorem r_secret3_eq_real {iw : ExternInterpretation × CliHooks} {r : ProtocolSetup} (hfit : CliSetupMatchesRealPinned rcprSetup iw r) : secretBytes r 3 = fillFresh 11 64 := hfit.2.1.1
theorem r_secret4_eq_real {iw : ExternInterpretation × CliHooks} {r : ProtocolSetup} (hfit : CliSetupMatchesRealPinned rcprSetup iw r) : secretBytes r 4 = fillFresh 16 64 := hfit.2.1.2.1
theorem r_secret5_eq_real {iw : ExternInterpretation × CliHooks} {r : ProtocolSetup} (hfit : CliSetupMatchesRealPinned rcprSetup iw r) : secretBytes r 5 = fillFresh 17 64 := hfit.2.1.2.2

theorem setupTrace_eq_r0_real {iw : ExternInterpretation × CliHooks} {r : ProtocolSetup} (hfit : CliSetupMatchesRealPinned rcprSetup iw r) :
    setupTrace r = setupTrace r0 := by unfold setupTrace; rw [hfit.2.2.1, hfit.2.2.2, hfit.1.1.2.1]; rfl
theorem runTrace_eq_r0_real {iw : ExternInterpretation × CliHooks} {r : ProtocolSetup} (hfit : CliSetupMatchesRealPinned rcprSetup iw r) (ss : List Step) :
    runTrace r ss = runTrace r0 ss := by unfold runTrace; rw [setupTrace_eq_r0_real hfit]
theorem storedStates_eq_r0_real {iw : ExternInterpretation × CliHooks} {r : ProtocolSetup} (hfit : CliSetupMatchesRealPinned rcprSetup iw r) (tr : ExecTrace) :
    storedStates r tr = storedStates r0 tr := by unfold storedStates; rw [setupTrace_eq_r0_real hfit]
theorem availableStates_eq_r0_real {iw : ExternInterpretation × CliHooks} {r : ProtocolSetup} (hfit : CliSetupMatchesRealPinned rcprSetup iw r) (tr : ExecTrace) :
    availableStates r tr = availableStates r0 tr := by unfold availableStates; rw [storedStates_eq_r0_real hfit]
theorem honestSaltsOf_eq_r0_real {iw : ExternInterpretation × CliHooks} {r : ProtocolSetup} (hfit : CliSetupMatchesRealPinned rcprSetup iw r) (ss : List Step) :
    honestSaltsOf r ss = honestSaltsOf r0 ss := by unfold honestSaltsOf; rw [setupTrace_eq_r0_real hfit]
theorem setupSecret_eq_r0_real {iw : ExternInterpretation × CliHooks} {r : ProtocolSetup} (hfit : CliSetupMatchesRealPinned rcprSetup iw r) (i : Nat) :
    setupSecret r i = setupSecret r0 i := by unfold setupSecret setupRandoms; rw [setupTrace_eq_r0_real hfit]
theorem setupPublic_eq_r0_real {iw : ExternInterpretation × CliHooks} {r : ProtocolSetup} (hfit : CliSetupMatchesRealPinned rcprSetup iw r) (i : Nat) :
    setupPublic r i = setupPublic r0 i := by unfold setupPublic setupSent; rw [setupTrace_eq_r0_real hfit]
theorem principalTerms_eq_r0_real {iw : ExternInterpretation × CliHooks} {r : ProtocolSetup} (hfit : CliSetupMatchesRealPinned rcprSetup iw r) (tr : ExecTrace) (vis : List VisEntry) :
    principalTerms r tr vis = principalTerms r0 tr vis := by unfold principalTerms; rw [storedStates_eq_r0_real hfit]
theorem prefixTerms_eq_r0_real {iw : ExternInterpretation × CliHooks} {r : ProtocolSetup} (hfit : CliSetupMatchesRealPinned rcprSetup iw r) (tr : ExecTrace) (vis : List VisEntry) :
    prefixTerms r tr vis = prefixTerms r0 tr vis := by unfold prefixTerms; rw [principalTerms_eq_r0_real hfit]
theorem memoCollisionOn_eq_r0_real {iw : ExternInterpretation × CliHooks} {r : ProtocolSetup} (hfit : CliSetupMatchesRealPinned rcprSetup iw r)
    (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) (known : Bytes → Prop) (tr : ExecTrace) (vis : List VisEntry) (newTerms newPts : List Bytes) :
    MemoCollisionOn i r S g known tr vis newTerms newPts ↔ MemoCollisionOn i r0 S g known tr vis newTerms newPts := by
  unfold MemoCollisionOn; rw [prefixTerms_eq_r0_real hfit]
theorem ownKeys_eq_r0_real {iw : ExternInterpretation × CliHooks} {r : ProtocolSetup} (hfit : CliSetupMatchesRealPinned rcprSetup iw r) (tr : ExecTrace) (st : TRState) (msg : TRSignalMsg) :
    ownKeys r tr st msg = ownKeys r0 tr st msg := by unfold ownKeys; rw [availableStates_eq_r0_real hfit]
theorem whisperTrials_eq_r0_real {iw : ExternInterpretation × CliHooks} {r : ProtocolSetup} (hfit : CliSetupMatchesRealPinned rcprSetup iw r)
    (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) (msg : TRSignalMsg) :
    whisperTrials i r S g tr msg = whisperTrials i r0 S g tr msg := by
  unfold whisperTrials; simp only [availableStates_eq_r0_real hfit, ownKeys_eq_r0_real hfit]
theorem bobTrials_eq_r0_real {iw : ExternInterpretation × CliHooks} {r : ProtocolSetup} (hfit : CliSetupMatchesRealPinned rcprSetup iw r)
    (tr : ExecTrace) (p : PreKeyFields) (x : PreKeyRep) (msg : TRSignalMsg) :
    bobTrials r tr p x msg = bobTrials r0 tr p x msg := by
  unfold bobTrials ProtocolSetup.opkSecTerm ProtocolSetup.ikAPubTerm ProtocolSetup.spkSecTerm
    ProtocolSetup.pqskSecTerm ProtocolSetup.ikBSecTerm ProtocolSetup.ikBPubTerm
  rw [hfit.1.1.2.1, show r0.withOpk = false from rfl]
  cases p.preKeyId <;> simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.all_none,
    setupPublic_eq_r0_real hfit, setupSecret_eq_r0_real hfit]
theorem recvCollisionOn_eq_r0_real {iw : ExternInterpretation × CliHooks} {r : ProtocolSetup} (hfit : CliSetupMatchesRealPinned rcprSetup iw r)
    (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) (vis : List VisEntry) (salts : List Bytes) (t : Bytes) :
    RecvCollisionOn i r S g tr vis salts t ↔ RecvCollisionOn i r0 S g tr vis salts t := by
  unfold RecvCollisionOn
  cases parseTrSignalMsg t with
  | none => exact memoCollisionOn_eq_r0_real hfit i S g _ tr vis [t] []
  | some _ => dsimp only; rw [whisperTrials_eq_r0_real hfit, memoCollisionOn_eq_r0_real hfit]

/-! ## 2. Real-Primitive Handshake DAG Walk (`HandshakeAtReal`) -/

structure HandshakeAtReal (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (pts : List Bytes) : Prop where
  t_ikA : TermAtReal interp S g pts ikA 21
  t_ikB : TermAtReal interp S g pts ikB 22
  t_spkB : TermAtReal interp S g pts spkB 23
  t_pqskB : TermAtReal interp S g pts pqskB 25
  t_r22 : TermAtReal interp S g pts (rnd 22 32) 65
  t_dhsA : TermAtReal interp S g pts dhsA 67
  pk0 : TermAtReal interp S g pts (dhPk ikA) 27
  pk1 : TermAtReal interp S g pts (dhPk ikB) 28
  pk2 : TermAtReal interp S g pts (dhPk spkB) 29
  ek : TermAtReal interp S g pts o1.ek 68
  pk4 : TermAtReal interp S g pts (dhPk dhsA) 69
  ik0s : TermAtReal interp S g pts (serializedIk (dhPk ikA)) 30
  ik1s : TermAtReal interp S g pts (serializedIk (dhPk ikB)) 31
  ct : TermAtReal interp S g pts o1.ct 73
  rk_init : TermAtReal interp S g pts keys1.rk 83
  ck_init : TermAtReal interp S g pts keys1.ck 85
  pqr : TermAtReal interp S g pts keys1.pqr 87
  stA0_rk : TermAtReal interp S g pts stA0.rk 93
  stA0_cks : TermAtReal interp S g pts stA0.cks 95
  stA0_sid : TermAtReal interp S g pts stA0.sid 88

private theorem gClean_setup_sigmas {iw : ExternInterpretation × CliHooks} {r : ProtocolSetup}
    (hfit : CliSetupMatchesRealPinned rcprSetup iw r) :
    (gClean r cls₀).σ 0 32 = realDagBytes 21 ∧ (gClean r cls₀).σ 5 32 = realDagBytes 22 ∧
    (gClean r cls₀).σ 10 32 = realDagBytes 23 ∧ (gClean r cls₀).σ 11 64 = realDagBytes 24 ∧
    (gClean r cls₀).σ 16 64 = realDagBytes 25 ∧ (gClean r cls₀).σ 17 64 = realDagBytes 26 ∧
    (gClean r cls₀).σ 22 32 = realDagBytes 65 ∧ (gClean r cls₀).σ 23 32 = realDagBytes 66 ∧
    (gClean r cls₀).σ 24 32 = realDagBytes 67 := by
  have hrandAt := setupRandomsAt_of_realFit hfit
  have hsec : ∀ i ts sz, (DY.Libsignal.Composed.Refinement.setupRandomsAt r)[i]? = some (ts, sz) → secretBytes r i = r.fresh ts sz := fun i ts sz h => by
    unfold secretBytes; rw [h]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by rw [gClean_sigma_22, ev0Coins_eq]; decide +kernel,
    by rw [gClean_sigma_23, ev0KyberEnt_eq]; decide +kernel, by rw [gClean_sigma_24, ev0Coins_eq]; decide +kernel⟩
  · rw [gClean_sigma_lt22 r cls₀ (by decide), ← hsec 0 0 32 (by rw [hrandAt]; rfl), hfit.1.1.2.2.2.2.2.2.1]; decide +kernel
  · rw [gClean_sigma_lt22 r cls₀ (by decide), ← hsec 1 5 32 (by rw [hrandAt]; rfl), hfit.1.1.2.2.2.2.2.2.2.1]; decide +kernel
  · rw [gClean_sigma_lt22 r cls₀ (by decide), ← hsec 2 10 32 (by rw [hrandAt]; rfl), hfit.1.1.2.2.2.2.2.2.2.2.1]; decide +kernel
  · rw [gClean_sigma_lt22 r cls₀ (by decide), ← hsec 3 11 64 (by rw [hrandAt]; rfl), hfit.2.1.1]; decide +kernel
  · rw [gClean_sigma_lt22 r cls₀ (by decide), ← hsec 4 16 64 (by rw [hrandAt]; rfl), hfit.2.1.2.1]; decide +kernel
  · rw [gClean_sigma_lt22 r cls₀ (by decide), ← hsec 5 17 64 (by rw [hrandAt]; rfl), hfit.2.1.2.2]; decide +kernel

theorem handshake_termAtReal {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g₀ : Ghost} (pts : List Bytes)
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r)
    (hCompat : GhostAndSemMatchSetup interp r S g₀) :
    HandshakeAtReal interp S (gClean r cls₀) pts := by
  set g := gClean r cls₀; have hReal : RealPrimsMatch interp := hfit.1.2.2
  obtain ⟨h0, h5, h10, _, h16, _, h22, h23, h24⟩ := gClean_setup_sigmas hfit
  have tikA : TermAtReal interp S g pts ikA 21 := termAtReal_rand_b h0 (by decide +kernel)
  have tikB : TermAtReal interp S g pts ikB 22 := termAtReal_rand_b h5 (by decide +kernel)
  have tspkB : TermAtReal interp S g pts spkB 23 := termAtReal_rand_b h10 (by decide +kernel)
  have tpqskB : TermAtReal interp S g pts pqskB 25 := termAtReal_rand_b h16 (by decide +kernel)
  have tr22 : TermAtReal interp S g pts (rnd 22 32) 65 := termAtReal_rand_b h22 (by decide +kernel)
  have tr23 : TermAtReal interp S g pts (rnd 23 32) 66 := termAtReal_rand_b h23 (by decide +kernel)
  have tdhsA : TermAtReal interp S g pts dhsA 67 := termAtReal_rand_b h24 (by decide +kernel)
  have tpk0 := termAtReal_dhPk_b hReal (id := 27) (by decide +kernel) tikA
  have tpk1 := termAtReal_dhPk_b hReal (id := 28) (by decide +kernel) tikB
  have tpk2 := termAtReal_dhPk_b hReal (id := 29) (by decide +kernel) tspkB
  have hek_eq : o1.ek = dhPk (rnd 22 32) := by
    dsimp only [o1, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOut,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpt,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt]; rw [t4_length]; rfl
  have tek : TermAtReal interp S g pts o1.ek 68 := hek_eq ▸ termAtReal_dhPk_b hReal (id := 68) (by decide +kernel) tr22
  have tpk4 := termAtReal_dhPk_b hReal (id := 69) (by decide +kernel) tdhsA
  have tb05 : TermAtReal interp S g pts (litByte 5) 5 := termAtReal_lit_b (by decide +kernel)
  have tik0s := termAtReal_concat_b (id := 30) (by decide +kernel) tb05 tpk0
  have tik1s := termAtReal_concat_b (id := 31) (by decide +kernel) tb05 tpk1
  have hpqpk_bs : gamma interp S g (kemPk pqskB) = dagBytes 71 :=
    (gamma_kemPk_pqskB_gClean_real cls₀ hfit hCompat).trans (by decide +kernel)
  have hpqpk_sh : (gamma' interp S g (kemPk pqskB)).shape = litOf (dagBytes 71) := by
    have hg : (gamma' interp S g (kemPk pqskB)).bytes = dagBytes 71 := hpqpk_bs
    unfold gamma' at hg ⊢; dsimp only [DY.PQKem.kemPk, DY.PQKem.instCanPQKemBytes] at hg ⊢
    rw [DY.Bytes.rec_eq (DY.Libsignal.Composed.Refinement.concretizeKemPk S)
      (DY.Libsignal.Composed.Refinement.concretizeAll interp S g)] at hg ⊢
    dsimp only [DY.Libsignal.Composed.Refinement.concretizeKemPk, DY.Libsignal.Composed.Refinement.opaqueNode] at hg ⊢
    rw [hg]
  have tpqpk : TermAtReal interp S g pts (kemPk pqskB) 71 :=
    termAtReal_of_opaque (by decide) (HandshakeWalk.lit_of_isLitOp (by decide +kernel)) hpqpk_bs hpqpk_sh (safeMemoReal_kemPk tpqskB.safeMemo)
  have hkem := termAtReal_kemEncap_b hReal (id1 := 73) (id2 := 74) (by decide +kernel) tpqpk tr23
  have hct_eq : o1.ct = (kemEncap (kemPk pqskB) (rnd 23 32)).1 := by
    dsimp only [o1, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOut,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpt,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
      DY.Libsignal.PQXDH.aliceAgreement]; rw [t4_length]; rfl
  have hkeys_eq : keys1 = pqxdhKdf (pqxdhIkm (DY.DiffieHellman.dh (dhPk spkB) ikA)
      (DY.DiffieHellman.dh (dhPk ikB) (rnd 22 32)) (DY.DiffieHellman.dh (dhPk spkB) (rnd 22 32))
      none (kemEncap (kemPk pqskB) (rnd 23 32)).2) := by
    dsimp only [keys1, o1, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOut,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpt,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
      DY.Libsignal.PQXDH.aliceAgreement]; rw [t4_length]; dsimp only [Option.map]; rw [agree_dhPk, agree_dhPk, agree_dhPk]; rfl
  have tdh02 := termAtReal_dh_symm_b hReal (id := 75) (by decide +kernel) tikA tpk0 tspkB tpk2
  have tdh13 := termAtReal_dh_b hReal (id := 76) (by decide +kernel) tikB tpk1 tr22 (hek_eq ▸ tek)
  have tdh23 := termAtReal_dh_b hReal (id := 77) (by decide +kernel) tspkB tpk2 tr22 (hek_eq ▸ tek)
  have tdisc : TermAtReal interp S g pts discontinuity 7 := termAtReal_lit_b (by decide +kernel)
  have tikm := termAtReal_concat_b (id := 81) (by decide +kernel) tdisc
    (termAtReal_concat_b (id := 80) (by decide +kernel) tdh02
      (termAtReal_concat_b (id := 79) (by decide +kernel) tdh13 (termAtReal_concat_b (id := 78) (by decide +kernel) tdh23 hkem.2)))
  have tz32 : TermAtReal interp S g pts zeroSalt 8 := termAtReal_lit_b (by decide +kernel)
  have tb01 : TermAtReal interp S g pts (litByte 1) 2 := termAtReal_lit_b (by decide +kernel)
  have tb02 : TermAtReal interp S g pts (litByte 2) 3 := termAtReal_lit_b (by decide +kernel)
  have tb03 : TermAtReal interp S g pts (litByte 3) 4 := termAtReal_lit_b (by decide +kernel)
  have tpqlbl : TermAtReal interp S g pts pqxdhLabel 12 := termAtReal_strLit (by decide) (by decide +kernel)
  have tprk := termAtReal_kdf_b hReal (id := 82) (by decide +kernel) tz32 tikm
  have trk0 := termAtReal_kdf_b hReal (id := 83) (by decide +kernel) tprk (termAtReal_concat_b (id := 18) (by decide +kernel) tpqlbl tb01)
  have tck0 := termAtReal_kdf_b hReal (id := 85) (by decide +kernel) tprk (termAtReal_concat_b (id := 84) (by decide +kernel) trk0 (termAtReal_concat_b (id := 19) (by decide +kernel) tpqlbl tb02))
  have tpqr0 := termAtReal_kdf_b hReal (id := 87) (by decide +kernel) tprk (termAtReal_concat_b (id := 86) (by decide +kernel) tck0 (termAtReal_concat_b (id := 20) (by decide +kernel) tpqlbl tb03))
  have trk_k1 : TermAtReal interp S g pts keys1.rk 83 := hkeys_eq ▸ trk0
  have twrlbl : TermAtReal interp S g pts (lit "WhisperRatchet") 10 := termAtReal_strLit (by decide) (by decide +kernel)
  have tprkA := termAtReal_kdf_b hReal (id := 92) (by decide +kernel) trk_k1 (termAtReal_dh_b hReal (id := 91) (by decide +kernel) tspkB tpk2 tdhsA tpk4)
  have trkA := termAtReal_kdf_b hReal (id := 93) (by decide +kernel) tprkA (termAtReal_concat_b (id := 16) (by decide +kernel) twrlbl tb01)
  have tcksA := termAtReal_kdf_b hReal (id := 95) (by decide +kernel) tprkA (termAtReal_concat_b (id := 94) (by decide +kernel) trkA (termAtReal_concat_b (id := 17) (by decide +kernel) twrlbl tb02))
  have hstA0_cc : createChain keys1.rk o1.spk dhsA = kdfRk keys1.rk (DY.DiffieHellman.dh (dhPk spkB) dhsA) :=
    createChain_dhPk keys1.rk spkB dhsA
  exact ⟨tikA, tikB, tspkB, tpqskB, tr22, tdhsA, tpk0, tpk1, tpk2, tek, tpk4, tik0s, tik1s, hct_eq ▸ hkem.1,
    trk_k1, hkeys_eq ▸ tck0, hkeys_eq ▸ tpqr0,
    by change TermAtReal interp S g pts (createChain keys1.rk o1.spk dhsA).1 93; rw [hstA0_cc]; exact trkA,
    by change TermAtReal interp S g pts (createChain keys1.rk o1.spk dhsA).2 95; rw [hstA0_cc]; exact tcksA,
    termAtReal_concat_b (id := 88) (by decide +kernel) tpk4 trk_k1⟩

theorem pqSecrets_safeMemoReal {interp S g pts} (hh : HandshakeAtReal interp S g pts) :
    ∀ t ∈ pqSecretsList, SafeMemoReal interp S g pts t := by
  have tb00 : TermAtReal interp S g pts (litByte 0) 1 := termAtReal_lit_b (by decide +kernel)
  have tb01 : TermAtReal interp S g pts (litByte 1) 2 := termAtReal_lit_b (by decide +kernel)
  have talice : TermAtReal interp S g pts (lit "alice") 33 := termAtReal_strLit (by decide) (by decide +kernel)
  have tbob : TermAtReal interp S g pts (lit "bob") 43 := termAtReal_strLit (by decide) (by decide +kernel)
  have ta : TermAtReal interp S g pts (DY.Comparse.serialize (⟨"alice", { kind := .identity, sk := ikA }⟩ : DY.PersistentLocalState.LocalState PQXDHState)) 42 := by
    rw [serialize_local_pqxdh_eq_bridge]; dsimp only [DY.Libsignal.PQXDH.KeyKind.toBits]; rw [slowString_serialize_eq, alice_utf8_sizes.1]
    simp only [slowNat_serialize_succ, slowNat_serialize_zero, bool_ser_false, bool_ser_true, List.cons_append, List.nil_append, concatPrefixes_cons, concatPrefixes_nil]
    exact termAtReal_concat_b (id := 42) (by decide +kernel) tb01 (termAtReal_concat_b (id := 41) (by decide +kernel) tb01
      (termAtReal_concat_b (id := 40) (by decide +kernel) tb01 (termAtReal_concat_b (id := 39) (by decide +kernel) tb01
      (termAtReal_concat_b (id := 38) (by decide +kernel) tb01 (termAtReal_concat_b (id := 37) (by decide +kernel) tb00
      (termAtReal_concat_b (id := 36) (by decide +kernel) talice (termAtReal_concat_b (id := 35) (by decide +kernel) tb00
      (termAtReal_concat_b (id := 34) (by decide +kernel) tb00 hh.t_ikA))))))))
  have hbob_entry : ∀ (kind : DY.Libsignal.PQXDH.KeyKind) (sk : Bytes) (s_id b0 b1 id0 id1 id2 id3 id4 id5 id6 : Nat),
      TermAtReal interp S g pts sk s_id →
      (kind.toBits = (b0 == 1, b1 == 1)) →
      TermAtReal interp S g pts (litByte (if b0 == 1 then 1 else 0)) (if b0 == 1 then 2 else 1) →
      TermAtReal interp S g pts (litByte (if b1 == 1 then 1 else 0)) (if b1 == 1 then 2 else 1) →
      (decide (id0 < dagSize) && isConcatOp (dagOp id0) (if b1 == 1 then 2 else 1) s_id) = true →
      (decide (id1 < dagSize) && isConcatOp (dagOp id1) (if b0 == 1 then 2 else 1) id0) = true →
      (decide (id2 < dagSize) && isConcatOp (dagOp id2) 43 id1) = true →
      (decide (id3 < dagSize) && isConcatOp (dagOp id3) 1 id2) = true →
      (decide (id4 < dagSize) && isConcatOp (dagOp id4) 2 id3) = true →
      (decide (id5 < dagSize) && isConcatOp (dagOp id5) 2 id4) = true →
      (decide (id6 < dagSize) && isConcatOp (dagOp id6) 2 id5) = true →
      SafeMemoReal interp S g pts (DY.Comparse.serialize (⟨"bob", { kind := kind, sk := sk }⟩ : DY.PersistentLocalState.LocalState PQXDHState)) := by
    intro kind sk _ b0 b1 _ _ _ _ _ _ id6 hsk hbits ht0 ht1 h0 h1 h2 h3 h4 h5 h6
    rw [serialize_local_pqxdh_eq_bridge, hbits, slowString_serialize_eq, bob_utf8_sizes.1]
    simp only [slowNat_serialize_succ, slowNat_serialize_zero, bool_ser_false, bool_ser_true, List.cons_append, List.nil_append, concatPrefixes_cons]
    have hb_eq : ∀ b : Nat, (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := Bytes)).serialize (b == 1) =
        [litByte (if b == 1 then 1 else 0)] := fun b => by cases hb : (b == 1) <;> simp [bool_ser_true, bool_ser_false]
    rw [hb_eq b0, hb_eq b1]; simp only [List.cons_append, List.nil_append, concatPrefixes_cons, concatPrefixes_nil]
    exact (termAtReal_concat_b (id := id6) h6 tb01 (termAtReal_concat_b h5 tb01 (termAtReal_concat_b h4 tb01
      (termAtReal_concat_b h3 tb00 (termAtReal_concat_b h2 tbob (termAtReal_concat_b h1 ht0 (termAtReal_concat_b h0 ht1 hsk))))))).safeMemo
  intro t ht; simp only [pqSecretsList, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ta.safeMemo
  · exact hbob_entry .identity ikB 22 0 0 44 45 46 47 48 49 50 hh.t_ikB rfl tb00 tb00 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hbob_entry .signedPrekey spkB 23 0 1 51 52 53 54 55 56 57 hh.t_spkB rfl tb00 tb01 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hbob_entry .pqPrekey pqskB 25 1 0 58 59 60 61 62 63 64 hh.t_pqskB rfl tb01 tb00 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## 3. Real SPQR V1 Evaluations on `gClean r cls₀` -/

private theorem gamma_spqrA2B (interp S g) : gamma interp S g spqrA2B = [0x00#8] := by
  unfold spqrA2B DY.Spqr.encodeSpqrDirectionParams gamma; rw [Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.gamma'_literalToBytes]; rfl
private theorem gamma_spqrB2A (interp S g) : gamma interp S g spqrB2A = [0x01#8] := by
  unfold spqrB2A DY.Spqr.encodeSpqrDirectionParams gamma; rw [Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.gamma'_literalToBytes]; rfl
private theorem gamma_spqrIdx1 (interp S g) : gamma interp S g (DY.Spqr.encodeSpqrIndexTerm 1) = [0x01#8, 0x00#8, 0x00#8, 0x00#8] := by
  unfold DY.Spqr.encodeSpqrIndexTerm gamma; rw [Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.gamma'_literalToBytes]; rfl

theorem spqr_send0_real {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {r : ProtocolSetup} {pts : List Bytes}
    (hSpqr : RealSpqrSemantics S) (hh : HandshakeAtReal interp S (gClean r cls₀) pts) :
    SafeMemoReal interp S (gClean r cls₀) pts stA0.spqr ∧ SafeMemoReal interp S (gClean r cls₀) pts (stA1Clean cls₀).spqr ∧
    gamma interp S (gClean r cls₀) stA0.spqr = stA0SpqrBytes ∧ gamma interp S (gClean r cls₀) (stA1Clean cls₀).spqr = stA1SpqrBytes ∧
    TermAtReal interp S (gClean r cls₀) pts (key0Clean cls₀) 100 ∧ TermAtReal interp S (gClean r cls₀) pts (pqm0Clean cls₀) 101 := by
  set g := gClean r cls₀
  have hspqr0_sm : SafeMemoReal interp S g pts stA0.spqr := safeMemoReal_spqrInit hh.pqr.safeMemo (safeMemoReal_lit_short (by decide))
  have tc0 : TermAtReal interp S g pts (coins0Clean cls₀) 97 := termAtReal_rand_b (by rw [gClean_sigma_32, ev1Coins_eq]; decide +kernel) (by decide +kernel)
  obtain ⟨hspqr1_sm, hpqKey0_sm, hpqMsg0_sm⟩ := safeMemoReal_spqrSend hspqr0_sm tc0.safeMemo
  have hstA0_g : gamma interp S g stA0.spqr = stA0SpqrBytes := by
    change (gamma' interp S g (DY.Spqr.spqrInit keys1.pqr spqrA2B)).bytes = _
    rw [gamma'_spqrInit_real interp g hSpqr]; change spqrInitFast (gamma interp S g keys1.pqr) (gamma interp S g spqrA2B) = _
    rw [hh.pqr.gamma_eq, gamma_spqrA2B]; exact RealSpqrCert0.stA0SpqrBytes_eq
  have hfuel0 : spqrSendFuelOk 4 (gamma interp S g stA0.spqr) (gamma interp S g (coins0Clean cls₀)) = true := by
    rw [hstA0_g, tc0.gamma_eq]; exact RealSpqrCert0.spqr_send0_fuel
  have hstA1_g : gamma interp S g (stA1Clean cls₀).spqr = stA1SpqrBytes := by
    change (gamma' interp S g (({ st := stA0.spqr, coins := coins0Clean cls₀ } : DY.Spqr.SendState.SubF Bytes).pack)).bytes = _
    rw [gamma'_spqrSendState_real interp g hSpqr hfuel0]
    change spqrSendStateFast 4 (gamma interp S g stA0.spqr) (gamma interp S g (coins0Clean cls₀)) = _
    rw [hstA0_g, tc0.gamma_eq]; exact RealSpqrCert0.spqr_send0_state
  have hkey0_g' : gamma' interp S g (key0Clean cls₀) = DY.Libsignal.Composed.Refinement.opaqueNode (dagBytes 100)
      [gamma' interp S g keys1.pqr, gamma' interp S g spqrA2B, gamma' interp S g (DY.Spqr.encodeSpqrIndexTerm 1)] := by
    have hkey0_def : key0Clean cls₀ = DY.Spqr.spqrChainKey keys1.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1) := by
      unfold key0Clean DY.Spqr.spqrSend
      have hv : stA0.spqr.view? DY.Spqr.InitState.SubF = some { authKey := keys1.pqr, params := spqrA2B } := DY.BytesView.view_pack _
      rw [hv]
    rw [hkey0_def, gamma'_spqrChainKey_real interp g hSpqr]
    change DY.Libsignal.Composed.Refinement.opaqueNode (spqrKeyBytes (spqrChainKeyFast (gamma interp S g keys1.pqr)
      (gamma interp S g spqrA2B) (gamma interp S g (DY.Spqr.encodeSpqrIndexTerm 1)))) _ = _
    rw [hh.pqr.gamma_eq, gamma_spqrA2B, gamma_spqrIdx1, RealSpqrCert0.spqr_ck0_eval]
  have hpqm0_g' : gamma' interp S g (pqm0Clean cls₀) = DY.Libsignal.Composed.Refinement.opaqueNode (dagBytes 101)
      [gamma' interp S g stA0.spqr, gamma' interp S g (coins0Clean cls₀)] := by
    change gamma' interp S g (({ st := stA0.spqr, coins := coins0Clean cls₀ } : DY.Spqr.SendMsg.SubF Bytes).pack) = _
    rw [gamma'_spqrSendMsg_real interp g hSpqr hfuel0]
    change DY.Libsignal.Composed.Refinement.opaqueNode (spqrSendMsgFast 4 (gamma interp S g stA0.spqr) (gamma interp S g (coins0Clean cls₀))) _ = _
    rw [hstA0_g, tc0.gamma_eq, RealSpqrCert0.spqr_send0_msg]
  exact ⟨hspqr0_sm, hspqr1_sm, hstA0_g, hstA1_g,
    termAtReal_of_opaque (by decide) (HandshakeWalk.lit_of_isLitOp (v := dagBytes 100) (by decide +kernel)) (by rw [hkey0_g']; rfl) (by rw [hkey0_g']; rfl) hpqKey0_sm,
    termAtReal_of_opaque (by decide) (HandshakeWalk.lit_of_isLitOp (v := dagBytes 101) (by decide +kernel)) (by rw [hpqm0_g']; rfl) (by rw [hpqm0_g']; rfl) hpqMsg0_sm⟩

theorem spqr_send1_real {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {r : ProtocolSetup} {pts : List Bytes}
    (hSpqr : RealSpqrSemantics S) (hh : HandshakeAtReal interp S (gClean r cls₀) pts)
    (tpqm0 : TermAtReal interp S (gClean r cls₀) pts (pqm0Clean cls₀) 101) :
    SafeMemoReal interp S (gClean r cls₀) pts (stB2Clean cls₀).spqr ∧ SafeMemoReal interp S (gClean r cls₀) pts (stB3Clean cls₀).spqr ∧
    gamma interp S (gClean r cls₀) (stB2Clean cls₀).spqr = stB2SpqrBytes ∧ gamma interp S (gClean r cls₀) (stB3Clean cls₀).spqr = stB3SpqrBytes ∧
    TermAtReal interp S (gClean r cls₀) pts (key1Clean cls₀) 126 ∧ TermAtReal interp S (gClean r cls₀) pts (pqm1Clean cls₀) 127 := by
  set g := gClean r cls₀
  have hspqr_b2_sm : SafeMemoReal interp S g pts (stB2Clean cls₀).spqr :=
    safeMemoReal_spqrRecvState_pack (safeMemoReal_spqrInit hh.pqr.safeMemo (safeMemoReal_lit_short (by decide))) tpqm0.safeMemo
  have tc1 : TermAtReal interp S g pts (coins1Clean cls₀) 123 := termAtReal_rand_b (by rw [gClean_sigma_48, ev3Coins_eq]; decide +kernel) (by decide +kernel)
  obtain ⟨hspqr_b3_sm, hpqKey1_sm, hpqMsg1_sm⟩ := safeMemoReal_spqrSend hspqr_b2_sm tc1.safeMemo
  have hstB0_g : gamma interp S g (DY.Spqr.spqrInit keys1.pqr spqrB2A) = stB0SpqrBytes := by
    unfold gamma; rw [gamma'_spqrInit_real interp g hSpqr]
    change spqrInitFast (gamma interp S g keys1.pqr) (gamma interp S g spqrB2A) = _
    rw [hh.pqr.gamma_eq, gamma_spqrB2A]; exact RealSpqrCert1.stB0SpqrBytes_eq
  have hfuel_recv0 : spqrRecvFuelOk 4 (gamma interp S g (DY.Spqr.spqrInit keys1.pqr spqrB2A)) (gamma interp S g (pqm0Clean cls₀)) = true := by
    rw [hstB0_g, tpqm0.gamma_eq]; exact RealSpqrCert1.spqr_recv0_fuel
  have hstB2_g : gamma interp S g (stB2Clean cls₀).spqr = stB2SpqrBytes := by
    change (gamma' interp S g (({ st := DY.Spqr.spqrInit keys1.pqr spqrB2A, msg := pqm0Clean cls₀ } : DY.Spqr.RecvState.SubF Bytes).pack)).bytes = _
    rw [gamma'_spqrRecvState_real interp g hSpqr hfuel_recv0]
    change spqrRecvStateFast 4 (gamma interp S g (DY.Spqr.spqrInit keys1.pqr spqrB2A)) (gamma interp S g (pqm0Clean cls₀)) = _
    rw [hstB0_g, tpqm0.gamma_eq]; exact RealSpqrCert1.spqr_recv0_state
  have hfuel1 : spqrSendFuelOk 4 (gamma interp S g (stB2Clean cls₀).spqr) (gamma interp S g (coins1Clean cls₀)) = true := by
    rw [hstB2_g, tc1.gamma_eq]; exact RealSpqrCert1.spqr_send1_fuel
  have hstB3_g : gamma interp S g (stB3Clean cls₀).spqr = stB3SpqrBytes := by
    change (gamma' interp S g (({ st := (stB2Clean cls₀).spqr, coins := coins1Clean cls₀ } : DY.Spqr.SendState.SubF Bytes).pack)).bytes = _
    rw [gamma'_spqrSendState_real interp g hSpqr hfuel1]
    change spqrSendStateFast 4 (gamma interp S g (stB2Clean cls₀).spqr) (gamma interp S g (coins1Clean cls₀)) = _
    rw [hstB2_g, tc1.gamma_eq]; exact RealSpqrCert1.spqr_send1_state
  have hkey1_g' : gamma' interp S g (key1Clean cls₀) = DY.Libsignal.Composed.Refinement.opaqueNode (dagBytes 126)
      [gamma' interp S g (stB2Clean cls₀).spqr, gamma' interp S g (coins1Clean cls₀)] := by
    have hkey1_def : key1Clean cls₀ = (({ st := (stB2Clean cls₀).spqr, coins := coins1Clean cls₀ } : DY.Spqr.SendKey.SubF Bytes).pack) := by
      unfold key1Clean DY.Spqr.spqrSend
      have hv : (stB2Clean cls₀).spqr.view? DY.Spqr.InitState.SubF = none := DY.BytesView.view?_pack_eq_none DY.Spqr.InitState.SubF _
      rw [hv]
    rw [hkey1_def, gamma'_spqrSendKey_real interp g hSpqr hfuel1]
    change DY.Libsignal.Composed.Refinement.opaqueNode (spqrKeyBytes (spqrSendKeyFast 4 (gamma interp S g (stB2Clean cls₀).spqr) (gamma interp S g (coins1Clean cls₀)))) _ = _
    rw [hstB2_g, tc1.gamma_eq, RealSpqrCert1.spqr_send1_key]
  have hpqm1_g' : gamma' interp S g (pqm1Clean cls₀) = DY.Libsignal.Composed.Refinement.opaqueNode (dagBytes 127)
      [gamma' interp S g (stB2Clean cls₀).spqr, gamma' interp S g (coins1Clean cls₀)] := by
    change gamma' interp S g (({ st := (stB2Clean cls₀).spqr, coins := coins1Clean cls₀ } : DY.Spqr.SendMsg.SubF Bytes).pack) = _
    rw [gamma'_spqrSendMsg_real interp g hSpqr hfuel1]
    change DY.Libsignal.Composed.Refinement.opaqueNode (spqrSendMsgFast 4 (gamma interp S g (stB2Clean cls₀).spqr) (gamma interp S g (coins1Clean cls₀))) _ = _
    rw [hstB2_g, tc1.gamma_eq, RealSpqrCert1.spqr_send1_msg]
  exact ⟨hspqr_b2_sm, hspqr_b3_sm, hstB2_g, hstB3_g,
    termAtReal_of_opaque (by decide) (HandshakeWalk.lit_of_isLitOp (v := dagBytes 126) (by decide +kernel)) (by rw [hkey1_g']; rfl) (by rw [hkey1_g']; rfl) hpqKey1_sm,
    termAtReal_of_opaque (by decide) (HandshakeWalk.lit_of_isLitOp (v := dagBytes 127) (by decide +kernel)) (by rw [hpqm1_g']; rfl) (by rw [hpqm1_g']; rfl) hpqMsg1_sm⟩

/-! ## 4. Real Send-Step, Trial Checkers, and 4-Call DAG Walk -/

structure SendStepOutReal (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (pts : List Bytes) (st : TRState) (j : Nat) : Prop where
  spqr_sm : SafeMemoReal interp S g pts (sendStOf st 64 (sendPtTs j)).spqr
  pqKey : TermAtReal interp S g pts (pqKeyOf st 64 (sendPtTs j)) (getSendRow j).salt_id
  pqMsg : TermAtReal interp S g pts (pqMsgOf st 64 (sendPtTs j)) (getSendRow j).pq_id
  cks_next : TermAtReal interp S g pts (sendStOf st 64 (sendPtTs j)).cks (getSendRow j).nck_id
  seed : TermAtReal interp S g pts (kdfCk st.cks).2 (getSendRow j).seed_id
  ct : TermAtReal interp S g pts (encSig st (rnd (sendPtTs j + 1) 64) (pqKeyOf st 64 (sendPtTs j)) (rnd (sendPtTs j) 32)).ciphertext (getSendRow j).ct_id
  wire : TermAtReal interp S g pts (encSig st (rnd (sendPtTs j + 1) 64) (pqKeyOf st 64 (sendPtTs j)) (rnd (sendPtTs j) 32)).wire (getSendRow j).wire_id
  mac : TermAtReal interp S g pts (encSig st (rnd (sendPtTs j + 1) 64) (pqKeyOf st 64 (sendPtTs j)) (rnd (sendPtTs j) 32)).mac (getSendRow j).mac_id
  wmac : TermAtReal interp S g pts (cleanSendMsg cls₀ j) (sendWmacId j)

theorem send_step_at_real {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {r : ProtocolSetup} {pts : List Bytes} {j : Nat} {st : TRState} (hReal : RealPrimsMatch interp)
    (hj2 : j < 2) (hpt_mem : randTerm (sendPtTs j) 32 ∈ pts) (hclean : cleanSendMsg cls₀ j = sendMsgOf st 64 (sendPtTs j))
    (hspqr_next : SafeMemoReal interp S (gClean r cls₀) pts (sendStOf st 64 (sendPtTs j)).spqr)
    (tpqKey : TermAtReal interp S (gClean r cls₀) pts (pqKeyOf st 64 (sendPtTs j)) (getSendRow j).salt_id)
    (tpqMsg : TermAtReal interp S (gClean r cls₀) pts (pqMsgOf st 64 (sendPtTs j)) (getSendRow j).pq_id)
    (tpk : TermAtReal interp S (gClean r cls₀) pts (dhPk st.dhs) (getSendRow j).pk_id)
    (tmyIk : TermAtReal interp S (gClean r cls₀) pts st.myIk (getSendRow j).myIk_id)
    (tpeerIk : TermAtReal interp S (gClean r cls₀) pts st.peerIk (getSendRow j).peerIk_id)
    (tcks : TermAtReal interp S (gClean r cls₀) pts st.cks (getSendRow j).old_cks_id)
    (hns : st.ns = (getSendRow j).ctr) (hpn : st.pn = (getSendRow j).prev) :
    SendStepOutReal interp S (gClean r cls₀) pts st j := by
  set g := gClean r cls₀; have hrow := List.all_eq_true.mp all_send_rows_ok j (List.mem_range.mpr hj2)
  set row := getSendRow j; unfold sendRowOk at hrow; simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩,
    hseed_lt⟩, hnck_lt⟩, _⟩, _⟩, hprk_lt⟩, hckey_lt⟩, hc2_lt⟩, hmkey_lt⟩, hc3_lt⟩, hiv_lt⟩,
    hct_lt⟩, hwire_lt⟩, hmir_lt⟩, hmi_lt⟩, hfmac_lt⟩, hmac_lt⟩, hwmac_lt⟩,
    hseed_op⟩, hnck_op⟩, _⟩, _⟩, _⟩, hprk_op⟩, hckey_op⟩, hc2_op⟩, hmkey_op⟩, hc3_op⟩, hiv_op⟩,
    hct_op⟩, hwire_op⟩, hmir_op⟩, hmi_op⟩, hfmac_op⟩, hmac_op⟩, hwmac_op⟩, _⟩, _⟩, _⟩ := hrow
  have tb01 : TermAtReal interp S g pts (litByte 1) 2 := termAtReal_lit_b (by decide +kernel)
  have tb02 : TermAtReal interp S g pts (litByte 2) 3 := termAtReal_lit_b (by decide +kernel)
  have tseed : TermAtReal interp S g pts (kdfCk st.cks).2 row.seed_id :=
    termAtReal_kdf_b hReal (Bool.and_eq_true_iff.mpr ⟨decide_eq_true hseed_lt, hseed_op⟩) tcks tb01
  have tnck : TermAtReal interp S g pts (kdfCk st.cks).1 row.nck_id :=
    termAtReal_kdf_b hReal (Bool.and_eq_true_iff.mpr ⟨decide_eq_true hnck_lt, hnck_op⟩) tcks tb02
  obtain ⟨hi1, hi2, hi3⟩ := wmkInfo_termAtReal interp S g pts
  obtain ⟨tck, tmk, tiv⟩ := termAtReal_trMsgKeys hReal hi1 hi2 hi3
    ⟨hprk_lt, kdf_of_isKdfOp hprk_op⟩ ⟨hckey_lt, kdf_of_isKdfOp hckey_op⟩ ⟨hc2_lt, concat_of_isConcatOp hc2_op⟩
    ⟨hmkey_lt, kdf_of_isKdfOp hmkey_op⟩ ⟨hc3_lt, concat_of_isConcatOp hc3_op⟩ ⟨hiv_lt, kdf_of_isKdfOp hiv_op⟩ tpqKey tseed
  have hpt_sig : g.σ (sendPtTs j) 32 = sendPtBytes j := by
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · change (gClean r cls₀).σ 31 32 = sendPtBytes 0; rw [gClean_sigma_31, ev1In_eq]; decide +kernel
    · change (gClean r cls₀).σ 47 32 = sendPtBytes 1; rw [gClean_sigma_47, ev3In_eq]; decide +kernel
  have tct := termAtReal_symEncPt hReal hct_lt
    (by cases hd : dagOp row.ct_id <;> simp [isSymEncPtOp, hd] at hct_op; obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hct_op; rfl)
    tck tiv hpt_mem hpt_sig (sendPtBytes_len_lt8 hj2)
  have haddr : g.addr (encSig st (rnd (sendPtTs j + 1) 64) (pqKeyOf st 64 (sendPtTs j)) (rnd (sendPtTs j) 32)).wire =
      (if j = 0 then aliceBobAddrBytes else []) := by
    have hparse : parseTrSignalMsg (cleanSendMsg cls₀ j) =
        some (encSig st (rnd (sendPtTs j + 1) 64) (pqKeyOf st 64 (sendPtTs j)) (rnd (sendPtTs j) 32)) := by rw [hclean]; exact parse_encMsg ..
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · rw [show cleanSendMsg cls₀ 0 = m0Clean cls₀ from rfl, m0Clean, parse_encMsg] at hparse
      injection hparse with hmsg; rw [← hmsg]; simp only [↓reduceIte]
      exact (gClean_addr_m0 r cls₀).trans (by decide +kernel : pqAddrBytes = aliceBobAddrBytes)
    · rw [show cleanSendMsg cls₀ 1 = m1Clean cls₀ from rfl, m1Clean, parse_encMsg] at hparse
      injection hparse with hmsg; rw [← hmsg]; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
      exact gClean_addr_m1 r cls₀
  have twire : TermAtReal interp S g pts (encSig st (rnd (sendPtTs j + 1) 64) (pqKeyOf st 64 (sendPtTs j)) (rnd (sendPtTs j) 32)).wire row.wire_id := by
    dsimp only [encSig] at haddr ⊢
    exact termAtReal_trWire hwire_lt (by rw [hns, hpn]; cases hd : dagOp row.wire_id <;> simp [isTrWireOp, hd] at hwire_op; obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hwire_op; rfl)
      tpk tct tpqMsg haddr
  have tmac := termAtReal_computeMac hReal ⟨hmir_lt, concat_of_isConcatOp hmir_op⟩ ⟨hmi_lt, concat_of_isConcatOp hmi_op⟩
    ⟨hfmac_lt, kdf_of_isKdfOp hfmac_op⟩ ⟨hmac_lt, trunc8_of_isTrunc8Op hmac_op⟩ tmk tmyIk tpeerIk twire
  exact ⟨hspqr_next, tpqKey, tpqMsg, tnck, tseed, tct, twire, tmac,
    by rw [hclean]; exact termAtReal_concat hwmac_lt (concat_of_isConcatOp hwmac_op) twire tmac⟩

theorem safeMemoReal_of_trialRowMatches {interp S g pts} (hReal : RealPrimsMatch interp)
    {salt seed pIk mIk wire : Bytes} {salt_id seed_id pIk_id mIk_id wire_id : Nat} {row : DagData.TrialRow}
    (hrow : trialRowMatches salt_id seed_id pIk_id mIk_id wire_id row = true)
    (hsalt : TermAtReal interp S g pts salt salt_id) (hseed : TermAtReal interp S g pts seed seed_id)
    (hpIk : TermAtReal interp S g pts pIk pIk_id) (hmIk : TermAtReal interp S g pts mIk mIk_id)
    (hwire : TermAtReal interp S g pts wire wire_id) :
    SafeMemoReal interp S g pts (trMsgKeys salt seed).cipherKey ∧ SafeMemoReal interp S g pts (trMsgKeys salt seed).macKey ∧
    SafeMemoReal interp S g pts (trMsgKeys salt seed).iv ∧ SafeMemoReal interp S g pts (computeMac (trMsgKeys salt seed).macKey pIk mIk wire) := by
  unfold trialRowMatches at hrow; simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hprk_lt⟩, hprk_op⟩, hck_lt⟩, hck_op⟩, hc2_lt⟩, hc2_op⟩,
    hmk_lt⟩, hmk_op⟩, hc3_lt⟩, hc3_op⟩, hiv_lt⟩, hiv_op⟩, hmiR_lt⟩, hmiR_op⟩, hmi_lt⟩, hmi_op⟩,
    hfmac_lt⟩, hfmac_op⟩, hmac_lt⟩, hmac_op⟩ := hrow
  obtain ⟨hi1, hi2, hi3⟩ := wmkInfo_termAtReal interp S g pts
  obtain ⟨tck, tmk, tiv⟩ := termAtReal_trMsgKeys hReal hi1 hi2 hi3
    ⟨hprk_lt, kdf_of_isKdfOp hprk_op⟩ ⟨hck_lt, kdf_of_isKdfOp hck_op⟩ ⟨hc2_lt, concat_of_isConcatOp hc2_op⟩
    ⟨hmk_lt, kdf_of_isKdfOp hmk_op⟩ ⟨hc3_lt, concat_of_isConcatOp hc3_op⟩ ⟨hiv_lt, kdf_of_isKdfOp hiv_op⟩ hsalt hseed
  exact ⟨tck.safeMemo, tmk.safeMemo, tiv.safeMemo, (termAtReal_computeMac hReal
    ⟨hmiR_lt, concat_of_isConcatOp hmiR_op⟩ ⟨hmi_lt, concat_of_isConcatOp hmi_op⟩
    ⟨hfmac_lt, kdf_of_isKdfOp hfmac_op⟩ ⟨hmac_lt, trunc8_of_isTrunc8Op hmac_op⟩ tmk hpIk hmIk hwire).safeMemo⟩

theorem safeMemoReal_of_seedTrialOk {interp S g pts} (hReal : RealPrimsMatch interp)
    {salts : List Bytes} {msg : TRSignalMsg} {ctx : TrialCtx} {nSalts seed_id pIk_id mIk_id wire_id : Nat}
    (htup : (nSalts, seed_id, pIk_id, mIk_id, wire_id) ∈ allSeedTuples)
    (hsalts : ∀ salt ∈ salts, ∃ s_id ∈ honestSaltIds.take nSalts, TermAtReal interp S g pts salt s_id)
    (hextra : ∀ t ∈ ctx.extra, SafeMemoReal interp S g pts t) (hct : SafeMemoReal interp S g pts msg.ciphertext)
    (hpIk : TermAtReal interp S g pts ctx.peerIk pIk_id) (hmIk : TermAtReal interp S g pts ctx.myIk mIk_id)
    (hwire : TermAtReal interp S g pts msg.wire wire_id)
    (hseed : ∀ seed, ctx.seed? = some seed → TermAtReal interp S g pts seed seed_id) :
    ∀ t ∈ trialTerms salts msg ctx, SafeMemoReal interp S g pts t := by
  obtain ⟨⟨_, _, _, _, _, ris⟩, hent, heq⟩ := List.mem_map.mp htup
  simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
  have hok := all_seed_entries_ok _ hent; unfold seedEntryOk at hok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  refine safeMemoReal_trialTerms hextra hct fun seed hs salt hsalt_mem => ?_
  obtain ⟨s_id, hs_mem, tsalt⟩ := hsalts salt hsalt_mem
  rw [← hok.1] at hs_mem; obtain ⟨ri, hri_mem, rfl⟩ := List.mem_map.mp hs_mem
  exact safeMemoReal_of_trialRowMatches hReal (List.all_eq_true.mp hok.2 ri hri_mem) tsalt (hseed seed hs) hpIk hmIk hwire

theorem termAtReal_createChain_dhPk {interp S g pts} (hReal : RealPrimsMatch interp)
    {rk : Bytes} {rk_id s1 pk1 ts1 s2 pk2 ts2 dh_id prk_id rk2_id c2_id cks_id : Nat}
    (hok : checkCreateChain rk_id s1 pk1 ts1 s2 pk2 ts2 dh_id prk_id rk2_id c2_id cks_id = true)
    (trk : TermAtReal interp S g pts rk rk_id)
    (tsk1 : TermAtReal interp S g pts (rnd ts1 32) s1) (tpk1 : TermAtReal interp S g pts (dhPk (rnd ts1 32)) pk1)
    (tsk2 : TermAtReal interp S g pts (rnd ts2 32) s2) (tpk2 : TermAtReal interp S g pts (dhPk (rnd ts2 32)) pk2) :
    TermAtReal interp S g pts (DY.DiffieHellman.dh (dhPk (rnd ts1 32)) (rnd ts2 32)) dh_id ∧
    TermAtReal interp S g pts (hmac rk (DY.DiffieHellman.dh (dhPk (rnd ts1 32)) (rnd ts2 32))) prk_id ∧
    TermAtReal interp S g pts (createChain rk (dhPk (rnd ts1 32)) (rnd ts2 32)).1 rk2_id ∧
    TermAtReal interp S g pts (createChain rk (dhPk (rnd ts1 32)) (rnd ts2 32)).2 cks_id := by
  unfold checkCreateChain at hok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hprk_lt, hrk2_lt⟩, hc2_lt⟩, hcks_lt⟩, hdh_op⟩, hprk_op⟩, hrk2_op⟩, hc2_op⟩, hcks_op⟩ := hok
  have tb01 : TermAtReal interp S g pts (litByte 1) 2 := termAtReal_lit_b (by decide +kernel)
  have tb02 : TermAtReal interp S g pts (litByte 2) 3 := termAtReal_lit_b (by decide +kernel)
  have twrlbl : TermAtReal interp S g pts (lit "WhisperRatchet") 10 := termAtReal_strLit (by decide) (by decide +kernel)
  have twri1 := termAtReal_concat_b (id := 16) (by decide +kernel) twrlbl tb01
  have twri2 := termAtReal_concat_b (id := 17) (by decide +kernel) twrlbl tb02
  have tdh := termAtReal_dh_b hReal hdh_op tsk1 tpk1 tsk2 tpk2
  have tprk := termAtReal_kdf_b hReal (Bool.and_eq_true_iff.mpr ⟨decide_eq_true hprk_lt, hprk_op⟩) trk tdh
  have trk2 := termAtReal_kdf_b hReal (Bool.and_eq_true_iff.mpr ⟨decide_eq_true hrk2_lt, hrk2_op⟩) tprk twri1
  have tcks := termAtReal_kdf_b hReal (Bool.and_eq_true_iff.mpr ⟨decide_eq_true hcks_lt, hcks_op⟩) tprk
    (termAtReal_concat_b (Bool.and_eq_true_iff.mpr ⟨decide_eq_true hc2_lt, hc2_op⟩) trk2 twri2)
  rw [createChain_dhPk rk (rnd ts1 32) (rnd ts2 32)]; exact ⟨tdh, tprk, trk2, tcks⟩

structure Calls0to3AtReal (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (pts : List Bytes) : Prop where
  hh : HandshakeAtReal interp S g pts
  spqr_stA0 : SafeMemoReal interp S g pts stA0.spqr
  hstA0_g : gamma interp S g stA0.spqr = stA0SpqrBytes
  hstA1_g : gamma interp S g (stA1Clean cls₀).spqr = stA1SpqrBytes
  out0 : SendStepOutReal interp S g pts stA0 0
  t_dhsB1 : TermAtReal interp S g pts dhsB1Clean 115
  t_pk5 : TermAtReal interp S g pts (dhPk dhsB1Clean) 116
  t_stB2_rk : TermAtReal interp S g pts (stB2Clean cls₀).rk 119
  t_stB2_cks : TermAtReal interp S g pts (stB2Clean cls₀).cks 121
  t_stB2_sid : TermAtReal interp S g pts (stB2Clean cls₀).sid 88
  t_cB_ck : TermAtReal interp S g pts cBClean.chainKey 95
  t_cB'_ck : TermAtReal interp S g pts cB'Clean.chainKey 99
  spqr_stB2 : SafeMemoReal interp S g pts (stB2Clean cls₀).spqr
  hstB2_g : gamma interp S g (stB2Clean cls₀).spqr = stB2SpqrBytes
  hstB3_g : gamma interp S g (stB3Clean cls₀).spqr = stB3SpqrBytes
  out1 : SendStepOutReal interp S g pts (stB2Clean cls₀) 1
  t_aliceNew_ck : TermAtReal interp S g pts (createChain stA0.rk (dhPk dhsB1Clean) dhsA).2 121
  t_aliceNew_nck : TermAtReal interp S g pts (kdfCk (createChain stA0.rk (dhPk dhsB1Clean) dhsA).2).1 125
  t_aliceNew_seed : TermAtReal interp S g pts (kdfCk (createChain stA0.rk (dhPk dhsB1Clean) dhsA).2).2 124
  t_selfB_ck : TermAtReal interp S g pts (createChain (stB2Clean cls₀).rk (dhPk dhsB1Clean) dhsB1Clean).2 145
  t_selfB_seed : TermAtReal interp S g pts (kdfCk (createChain (stB2Clean cls₀).rk (dhPk dhsB1Clean) dhsB1Clean).2).2 146
  t_selfB_nck : TermAtReal interp S g pts (kdfCk (createChain (stB2Clean cls₀).rk (dhPk dhsB1Clean) dhsB1Clean).2).1 147

theorem walk_calls_0_to_3_real {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g₀ : Ghost} {pts : List Bytes}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r) (hSpqr : RealSpqrSemantics S)
    (hCompat : GhostAndSemMatchSetup interp r S g₀)
    (hpt0 : randTerm (sendPtTs 0) 32 ∈ pts) (hpt1 : randTerm (sendPtTs 1) 32 ∈ pts) :
    Calls0to3AtReal interp S (gClean r cls₀) pts := by
  set g := gClean r cls₀; have hReal : RealPrimsMatch interp := hfit.1.2.2
  have hh := handshake_termAtReal pts hfit hCompat
  obtain ⟨hspqr0, hspqr1, hstA0_g, hstA1_g, tkey0, tpqm0⟩ := spqr_send0_real hSpqr hh
  have out0 := send_step_at_real hReal (by decide) hpt0 rfl hspqr1 tkey0 tpqm0 hh.pk4 hh.ik0s hh.ik1s hh.stA0_cks rfl rfl
  have t_dhsB1 : TermAtReal interp S g pts dhsB1Clean 115 :=
    termAtReal_rand_b (by rw [gClean_sigma_38, ev2Coins_eq]; decide +kernel) (by decide +kernel)
  have t_pk5 := termAtReal_dhPk_b hReal (id := 116) (by decide +kernel) t_dhsB1
  have hcc1 : createChain keys1.rk (dhPk dhsA) spkB = (stA0.rk, stA0.cks) := createChain_comm keys1.rk dhsA spkB
  obtain ⟨_, _, t_rkB0, t_cksB0⟩ := termAtReal_createChain_dhPk hReal (rk_id := 93) (s1 := 67) (pk1 := 69) (ts1 := 24)
    (s2 := 115) (pk2 := 116) (ts2 := 38) (dh_id := 117) (prk_id := 118) (rk2_id := 119) (c2_id := 120) (cks_id := 121)
    (by decide +kernel) hh.stA0_rk hh.t_dhsA hh.pk4 t_dhsB1 t_pk5
  have hrkB_eq : (stB2Clean cls₀).rk = (createChain stA0.rk (dhPk dhsA) dhsB1Clean).1 := by
    show (createChain (createChain keys1.rk (dhPk dhsA) spkB).1 (dhPk dhsA) dhsB1Clean).1 = _; rw [hcc1]
  have hcksB_eq : (stB2Clean cls₀).cks = (createChain stA0.rk (dhPk dhsA) dhsB1Clean).2 := by
    show (createChain (createChain keys1.rk (dhPk dhsA) spkB).1 (dhPk dhsA) dhsB1Clean).2 = _; rw [hcc1]
  have t_stB2_rk : TermAtReal interp S g pts (stB2Clean cls₀).rk 119 := hrkB_eq ▸ t_rkB0
  have t_stB2_cks : TermAtReal interp S g pts (stB2Clean cls₀).cks 121 := hcksB_eq ▸ t_cksB0
  have hsidB_eq : (stB2Clean cls₀).sid = stA0.sid := by
    show DY.Concat.concat (DY.X25519.normalizeX25519Key (dhPk dhsA)) keys1.rk = _; rw [norm_dhPk dhsA]; rfl
  have hcB_eq : cBClean.chainKey = stA0.cks := by show (createChain keys1.rk (dhPk dhsA) spkB).2 = _; rw [hcc1]
  have hcB'_eq : cB'Clean.chainKey = (stA1Clean cls₀).cks := by show (kdfCk cBClean.chainKey).1 = (kdfCk stA0.cks).1; rw [hcB_eq]
  obtain ⟨hspqr_b2, hspqr_b3, hstB2_g, hstB3_g, tkey1, tpqm1⟩ := spqr_send1_real hSpqr hh tpqm0
  have out1 := send_step_at_real hReal (by decide) hpt1 rfl hspqr_b3 tkey1 tpqm1 t_pk5 hh.ik1s hh.ik0s t_stB2_cks rfl rfl
  have haliceNew_eq : (createChain stA0.rk (dhPk dhsB1Clean) dhsA).2 = (stB2Clean cls₀).cks := by
    rw [hcksB_eq, createChain_comm stA0.rk dhsB1Clean dhsA]
  obtain ⟨_, _, _, t_selfB_ck⟩ := termAtReal_createChain_dhPk hReal (rk_id := 119) (s1 := 115) (pk1 := 116) (ts1 := 38)
    (s2 := 115) (pk2 := 116) (ts2 := 38) (dh_id := 141) (prk_id := 142) (rk2_id := 143) (c2_id := 144) (cks_id := 145)
    (by decide +kernel) t_stB2_rk t_dhsB1 t_pk5 t_dhsB1 t_pk5
  have tb01 : TermAtReal interp S g pts (litByte 1) 2 := termAtReal_lit_b (by decide +kernel)
  have tb02 : TermAtReal interp S g pts (litByte 2) 3 := termAtReal_lit_b (by decide +kernel)
  exact ⟨hh, hspqr0, hstA0_g, hstA1_g, out0, t_dhsB1, t_pk5, t_stB2_rk, t_stB2_cks, hsidB_eq ▸ hh.stA0_sid,
    hcB_eq ▸ hh.stA0_cks, hcB'_eq ▸ out0.cks_next, hspqr_b2, hstB2_g, hstB3_g, out1,
    haliceNew_eq ▸ t_stB2_cks, haliceNew_eq ▸ out1.cks_next, haliceNew_eq ▸ out1.seed, t_selfB_ck,
    termAtReal_kdf_b hReal (id := 146) (by decide +kernel) t_selfB_ck tb01,
    termAtReal_kdf_b hReal (id := 147) (by decide +kernel) t_selfB_ck tb02⟩

/-! ## 5. Concrete Exit Bytes for Calls 1 and 3 on `gClean r cls₀` -/

theorem ikA_pub_eq_real {interp : ExternInterpretation} {W : CliHooks} {r : ProtocolSetup}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r) :
    pubBytes interp (secretBytes r 0) = rcprPubOfIdx ⟨0, by decide⟩ :=
  real_pub_of_secretIdx hfit.1.2.2 (by rw [hfit.1.1.2.2.2.2.2.2.1]; decide +kernel)

theorem ev1_exit_real {interp : ExternInterpretation} {W : CliHooks} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g₀ : Ghost}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r) (hSpqr : RealSpqrSemantics S) (hCompat : GhostAndSemMatchSetup interp r S g₀) :
    (ev 1).exit = some (0, preKeyWire none 7#32 9#32 r.regIdA (ecKey (pubBytes interp (secretBytes r 0)))
      (gamma interp S (gClean r cls₀) o1.ek) (gamma interp S (gClean r cls₀) o1.ct) (gamma interp S (gClean r cls₀) (m0Clean cls₀))) := by
  have w := walk_calls_0_to_3_real (pts := [randTerm (sendPtTs 0) 32, randTerm (sendPtTs 1) 32])
    hfit hSpqr hCompat List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  have hregA : r.regIdA = rcprSetup.regIdA := hfit.1.1.2.2.1
  have hm0_g : gamma interp S (gClean r cls₀) (m0Clean cls₀) = realDagBytes 114 := w.out0.wmac.gamma_eq
  rw [ev1_to_ev2, ev2In_eq, hregA, ikA_pub_eq_real hfit, w.hh.ek.gamma_eq, w.hh.ct.gamma_eq, hm0_g]
  exact congrArg (fun x => some (0, x)) ev2InFast_eq_preKeyWire

theorem ev3_exit_real {interp : ExternInterpretation} {W : CliHooks} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g₀ : Ghost}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r) (hSpqr : RealSpqrSemantics S) (hCompat : GhostAndSemMatchSetup interp r S g₀) :
    (ev 3).exit = some (0, wireWhisperTag :: gamma interp S (gClean r cls₀) (m1Clean cls₀)) := by
  have w := walk_calls_0_to_3_real (pts := [randTerm (sendPtTs 0) 32, randTerm (sendPtTs 1) 32])
    hfit hSpqr hCompat List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  have hm1_g : gamma interp S (gClean r cls₀) (m1Clean cls₀) = realDagBytes 140 := w.out1.wmac.gamma_eq
  rw [ev3_to_ev4, ev4In_eq, hm1_g]; exact congrArg (fun x => some (0, x)) ev4InFast_eq_whisper

end Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealWalk
