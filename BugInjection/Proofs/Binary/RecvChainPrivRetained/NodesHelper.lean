/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Mutants.Synthetic.Bug03.Witness
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RealRecvNoCollision -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.TraceSummary
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.Common.RealPrimsMemoInjGt
import BugInjection.Proofs.Spec.Common443.CompRPreMemoSound
import BugInjection.Proofs.Spec.RealPrims.SpqrEval
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.PtCoins
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.PtTrunc8
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.Parse
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.Schedule
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.Gamma
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RealPtSymKem
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.CleanStepView
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.DagData
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.DagDefs
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.FastHex
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.HandshakeWalk
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.RealDag
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.RealWalk
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.SendTrials
import BugInjection.Proofs.Spec.SyntheticRecvCommon.PrefixPins7003
import Symbolic.Proofs.Swarm.CREF.Sem
import Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux
import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionBase
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase
import Symbolic.Proofs.Tests.Shared.Composed.HonestSession
import Symbolic.Proofs.Tests.Shared.Composed.Runs

/-!
`+Δ` shift helpers (`no_pqxdh_post_trClean{2,4}`, `ShiftMemoTermOk`, `MacLenOk`,
`ExtraLeavesDisjoint` for Call 2 and Call 4 via `SafeMemo2Real` + `realDagBytes`, and single-ghost
`.send` refutation for Call 3) for `RecvChainPrivRetained.Nodes`.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 400000

namespace Symbolic.BugInjection.Disproofs.Impl.RecvChainPrivRetained.NodesHelper

attribute [local instance]
  DY.Libsignal.Composed.instBytesFunctor_symbolic
  DY.Libsignal.Composed.instHasExecBytes

open scoped DY.Libsignal.Composed
open scoped LibsignalBinary.Proofs.Common.RflKernel
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.PQXDH (PQXDHState serializedIk)
open DY.Libsignal.PQXDH.Refinement (kyberEncapsSymbol)
open DY.Libsignal.Refinement (aesCbcEncryptSymbol sha256CompressFunction)
open DY.Libsignal.TripleRatchet
  (RecvChain TRSignalMsg TRState computeMac createChain kdfCk parseTrSignalMsg)
open DY.Libsignal.Composed.Refinement
  (BytesMatchEntry Explains Ghost GhostAndSemMatchSetup MemoCollisionOn OpaqueSymbolSemantics
   PreKeyFields ProtocolSetup ProtocolSetupWF Step TrialCtx VisEntry assumedInjective bobTrials
   concretizeDh concretizeDhPk concretizeKdf concretizeKemEncap concretizeKemSS concretizeSym gDh
   gDhPk gKdf0 gKemEncap gKemSS gSym0 gamma gamma' honestSaltsOf node opaqueNode plaintextTerms
   prefixTerms principalTerms randTerm runTrace setupRandomsAt setupTrace storedSecrets
   storedStates trialTerms whisperTrials)
open DY.Libsignal.Composed.Refinement.Cli
  (ExternContractsHoldCli RealPrimsMatch realCliHooks)
open Symbolic.BugInjection.Synthetic.Witnesses.RecvChainPrivRetainedCli (keygenSetup)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.Common443.CompRPreMemoSound
  (ms_pack_dh ms_pack_dhPk ms_pack_kdf ms_pack_kemEncap ms_pack_kemSS ms_pack_sym)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (RealSpqrSemantics)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.PtCoins
  (matchesEvents_coinDrawn_infix)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.PtTrunc8
  (Trunc8RowOK prefixTerms_trunc8OK)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.DefsI0
  (CliSetupMatchesRealPinned rcprSetup rcprTrace)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained
  (cA0Clean cBClean cB'Clean coins0Clean coins1Clean dhsB1Clean encTrGen ev ev1_party_cmd ev2_full_fields
   ev3_party_cmd gClean gClean_sigma_31 gClean_sigma_47 key0Clean key1Clean m0Clean m1Clean
   pqm0Clean pqm1Clean pt0Clean pt1Clean ssClean stA1Clean stB20Clean stB20'Clean stB2Clean
   stB3Clean trClean2 trClean3 trClean4)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RealPtSymKem
  (SymKemRowOK prefixTerms_symKemOK)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RealRecvNoCollision
  (pk29_pk69_ne_pk116_real safeMemo2Real_alice_state safeMemo2Real_bob_state visClean_2_terms_real
   visClean_4_terms_real whisperTrials_trClean4_cases_real)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision
  (bobCtx2 bobTrials_at_2 summary_at_2 summary_at_4 visClean)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.DagData
  (dagOp dagSize sendPtBytes sendPtTs)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.DagDefs
  (dagShape)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.FastHex
  (ev1In_eq ev3In_eq)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.HandshakeWalk (r0)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealDag
  (SafeMemo2Real SafeMemoReal TermAtReal not_memoCollisionOn_of_safeMemo2_real realDagBytes
   realDag_no_ai_0100_sfx realDag_no_collision safeMemo2Real_recvTail safeMemoReal_plaintext
   safeMemoReal_toSafeMemo2Real termAtReal_lit_b)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealWalk
  (SendStepOutReal bobTrials_eq_r0_real cls₀ handshake_termAtReal honestSaltsOf_eq_r0_real
   pqSecrets_safeMemoReal runTrace_eq_r0_real safeMemoReal_of_seedTrialOk send_step_at_real
   spqr_send0_real walk_calls_0_to_3_real)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.SendTrials
  (sendPtBytes_len_lt8)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003 (at?_append_other_eq)
open Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber (assumedInjective_eq_true_iff)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (x25519Key_dhPk_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux
  (RandAt gamma'_randTerm_32 gamma_randTerm_of_ne_zero memo_entry_inv pack_of_view_eq_some)
open Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionBase
  (prefixTerms_termRandAt randAt_of_le_of_lt randAt_setupTrace_mem_setupRandomsAt runSteps_le)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (recvTailTerm stateAnchorPair suffix_drop_eq trStateProxyRoots)
open Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase
  (le_length_aesCbcEncrypt length_hmacWith_32)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (dhsA ikA ikB keys1 o1 pqskB spkB stA0 t4 t4_length t5)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (aliceOutOpt aliceSt bobSt0 encMsg encSig encSt parse_encMsg ratchetState)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
  (transparent_dhPk transparent_randTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
  (MacLenOk macLenOk_computeMac)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
  (ExtraLeavesDisjoint shiftExtraLeavesKg shiftPqxdhSerNameBytes)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
  (DhFlipKeysOk DhKeysDisjoint ShiftTermOk dhFlipKeysOk_agree_dhPk dhFlipKeysOk_computeMac
   dhFlipKeysOk_concat dhFlipKeysOk_dhPk dhFlipKeysOk_hkdfBlock1 dhFlipKeysOk_hkdfBlock2
   dhFlipKeysOk_hmac dhFlipKeysOk_kdfCk dhFlipKeysOk_kemEncap dhFlipKeysOk_kemPk
   dhFlipKeysOk_kemSS dhFlipKeysOk_lit dhFlipKeysOk_mono dhFlipKeysOk_normalizeX25519Key
   dhFlipKeysOk_pqxdhIkm dhFlipKeysOk_pqxdhKdf dhFlipKeysOk_randTerm dhFlipKeysOk_serializedIk
   dhFlipKeysOk_spqrInit dhFlipKeysOk_spqrRecvSt dhFlipKeysOk_spqrSend dhFlipKeysOk_sym
   dhFlipKeysOk_trHonestWireMsg dhFlipKeysOk_trMsgKeys dhFlipKeysOk_trStateProxyRoots
   dhFlipKeysOk_trialTerms shiftTermOk_agree_of_transparent shiftTermOk_computeMac
   shiftTermOk_concat shiftTermOk_createChain_of_transparent shiftTermOk_dhPk shiftTermOk_kdfCk
   shiftTermOk_kemEncap shiftTermOk_kemPk_16 shiftTermOk_kemSS shiftTermOk_lit
   shiftTermOk_normalizeX25519Key shiftTermOk_pqxdhIkm shiftTermOk_pqxdhKdf
   shiftTermOk_randTerm_of_ge18 shiftTermOk_randTerm_of_ok shiftTermOk_serializedIk
   shiftTermOk_spqrInit shiftTermOk_spqrRecvSt shiftTermOk_spqrSend shiftTermOk_sym
   shiftTermOk_trHonestWireMsg shiftTermOk_trMsgKeys shiftTermOk_trStateProxyRoots
   shiftTermOk_trialTerms)

/-! ## 1. Post-Setup `PQXDHState` Absence on `trClean2` and `trClean4` -/

theorem no_pqxdh_post_trClean2 (cls : Nat → Nat) :
    ∀ i, 22 ≤ i → (trClean2 cls).getLocalStateAt PQXDHState i = none := by
  intro i hi
  unfold DY.ExecTrace.getLocalStateAt
  suffices h : ((trClean2 cls).at? i :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState PQXDHState))) = none by
    rw [h]; rfl
  unfold trClean2 encTrGen t5
    Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTr
    Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTrOpt
  repeat rw [at?_append_other_eq
    (E₂ := DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState)) rfl]
  exact Symbolic.Swarm.CREF.at?_ge_length t4 (by rw [t4_length]; omega)

theorem no_pqxdh_post_trClean4 (cls : Nat → Nat) :
    ∀ i, 22 ≤ i → (trClean4 cls).getLocalStateAt PQXDHState i = none := by
  intro i hi
  unfold DY.ExecTrace.getLocalStateAt
  suffices h : ((trClean4 cls).at? i :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState PQXDHState))) = none by
    rw [h]; rfl
  unfold trClean4 trClean3 trClean2 encTrGen t5
    Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTr
    Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTrOpt
  repeat rw [at?_append_other_eq
    (E₂ := DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState)) rfl]
  exact Symbolic.Swarm.CREF.at?_ge_length t4 (by rw [t4_length]; omega)

/-! ## 2. `MacLenOk`, `ShiftTermOk`, & `DhFlipKeysOk` on Call 2 and Call 4 -/

theorem macLenOk_m0Clean :
    MacLenOk (encSig stA0 (coins0Clean cls₀) (key0Clean cls₀) pt0Clean).mac :=
  macLenOk_computeMac _ _ _ _

theorem macLenOk_m1Clean :
    MacLenOk (encSig (stB2Clean cls₀) (coins1Clean cls₀) (key1Clean cls₀) pt1Clean).mac :=
  macLenOk_computeMac _ _ _ _

def rcprDhKeys2 : List DY.Bytes := [ikA, ikB, spkB, randTerm 22 32, dhsA]

def rcprDhKeys4 : List DY.Bytes := [ikA, ikB, spkB, randTerm 22 32, dhsA, dhsB1Clean]

private theorem dhFlipKeysOk_createChain_dhPk {P : DY.Bytes → Prop} {rk k sk : DY.Bytes}
    (hrk : DhFlipKeysOk P rk) (hk : DhFlipKeysOk P k) (hsk : DhFlipKeysOk P sk)
    (hk_in : P k) (hsk_in : P sk) :
    DhFlipKeysOk P (createChain rk (dhPk k) sk).1 ∧
    DhFlipKeysOk P (createChain rk (dhPk k) sk).2 :=
  let hprk := dhFlipKeysOk_hmac hrk (dhFlipKeysOk_agree_dhPk hk hsk hk_in hsk_in)
  ⟨dhFlipKeysOk_hkdfBlock1 hprk (dhFlipKeysOk_lit P _),
   dhFlipKeysOk_hkdfBlock2 hprk (dhFlipKeysOk_lit P _)⟩

private theorem rcpr_o1_eq :
    o1.ek = dhPk (randTerm 22 32) ∧
    o1.ct = (DY.PQKem.kemEncap (DY.PQKem.kemPk pqskB) (randTerm 23 32)).1 ∧
    keys1 = DY.Libsignal.PQXDH.pqxdhKdf
      (DY.Libsignal.PQXDH.pqxdhIkm
        (DY.X25519.agree (dhPk spkB) ikA)
        (DY.X25519.agree (dhPk ikB) (randTerm 22 32))
        (DY.X25519.agree (dhPk spkB) (randTerm 22 32)) none
        (DY.PQKem.kemEncap (DY.PQKem.kemPk pqskB) (randTerm 23 32)).2) := by
  unfold keys1
  unfold o1 Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOut
    Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut
    Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt
    DY.Libsignal.PQXDH.aliceAgreement
  dsimp only
  rw [t4_length]; exact ⟨rfl, rfl, rfl⟩

private theorem shiftTermOk_encSig {st : TRState} {coins salt pt : DY.Bytes}
    (hmy : ShiftTermOk st.myIk) (hpeer : ShiftTermOk st.peerIk)
    (hdhs : ShiftTermOk st.dhs) (hcks : ShiftTermOk st.cks)
    (hspqr : ShiftTermOk st.spqr) (hcoins : ShiftTermOk coins)
    (hsalt : ShiftTermOk salt) (hpt : ShiftTermOk pt) :
    ShiftTermOk (encSig st coins salt pt).wire ∧
    ShiftTermOk (encSig st coins salt pt).ciphertext ∧
    ShiftTermOk (encSig st coins salt pt).mac ∧
    ShiftTermOk (encMsg st coins salt pt) := by
  have hmk := shiftTermOk_trMsgKeys hsalt (shiftTermOk_kdfCk hcks).2
  have hct : ShiftTermOk (encSig st coins salt pt).ciphertext :=
    shiftTermOk_sym hmk.1 hmk.2.2 hpt
  have hpqm : ShiftTermOk (DY.Spqr.spqrSend st.spqr coins).2.2 :=
    (shiftTermOk_spqrSend hspqr hcoins).2.2
  have hw : ShiftTermOk (encSig st coins salt pt).wire :=
    shiftTermOk_trHonestWireMsg st.ns st.pn (shiftTermOk_dhPk hdhs) hct hpqm
  have hmac : ShiftTermOk (encSig st coins salt pt).mac :=
    shiftTermOk_computeMac hmk.2.1 hmy hpeer hw
  exact ⟨hw, hct, hmac, shiftTermOk_concat hw hmac⟩

private theorem dhFlipKeysOk_encSig {P : DY.Bytes → Prop} {st : TRState} {coins salt pt : DY.Bytes}
    (hmy : DhFlipKeysOk P st.myIk) (hpeer : DhFlipKeysOk P st.peerIk)
    (hdhs : DhFlipKeysOk P st.dhs) (hcks : DhFlipKeysOk P st.cks)
    (hspqr : DhFlipKeysOk P st.spqr) (hcoins : DhFlipKeysOk P coins)
    (hsalt : DhFlipKeysOk P salt) (hpt : DhFlipKeysOk P pt) :
    DhFlipKeysOk P (encSig st coins salt pt).wire ∧
    DhFlipKeysOk P (encSig st coins salt pt).ciphertext ∧
    DhFlipKeysOk P (encSig st coins salt pt).mac ∧
    DhFlipKeysOk P (encMsg st coins salt pt) := by
  have hmk := dhFlipKeysOk_trMsgKeys hsalt (dhFlipKeysOk_kdfCk hcks).2
  have hct : DhFlipKeysOk P (encSig st coins salt pt).ciphertext :=
    dhFlipKeysOk_sym.mpr ⟨hmk.1, hmk.2.2, hpt⟩
  have hpqm : DhFlipKeysOk P (DY.Spqr.spqrSend st.spqr coins).2.2 :=
    (dhFlipKeysOk_spqrSend hspqr hcoins).2.2
  have hw : DhFlipKeysOk P (encSig st coins salt pt).wire :=
    dhFlipKeysOk_trHonestWireMsg st.ns st.pn (dhFlipKeysOk_dhPk.mpr hdhs) hct hpqm
  have hmac : DhFlipKeysOk P (encSig st coins salt pt).mac :=
    dhFlipKeysOk_computeMac hmk.2.1 hmy hpeer hw
  exact ⟨hw, hct, hmac, dhFlipKeysOk_concat.mpr ⟨hw, hmac⟩⟩

theorem rcpr_shiftTermOk_all :
    ShiftTermOk o1.ek ∧
    ShiftTermOk o1.ct ∧
    ShiftTermOk (m0Clean cls₀) ∧
    ShiftTermOk (m1Clean cls₀) ∧
    ShiftTermOk (randTerm 31 32) ∧
    ShiftTermOk (randTerm 47 32) ∧
    (∀ (p : PreKeyFields), ∀ u ∈ trialTerms [DY.Spqr.zeroKey, key0Clean cls₀]
        (encSig stA0 (coins0Clean cls₀) (key0Clean cls₀) pt0Clean) (bobCtx2 cls₀ p),
      ShiftTermOk u) ∧
    (∀ ls ∈ ([⟨"alice", stA0⟩, ⟨"alice", stA1Clean cls₀⟩,
              ⟨"bob", stB2Clean cls₀⟩, ⟨"bob", stB3Clean cls₀⟩] :
        List (DY.PersistentLocalState.LocalState TRState)),
      ∀ r ∈ trStateProxyRoots ls, ShiftTermOk r) := by
  obtain ⟨hek_eq, hct_eq, hkeys_eq⟩ := rcpr_o1_eq
  have hikA : ShiftTermOk ikA := shiftTermOk_randTerm_of_ok (by decide)
  have hikB : ShiftTermOk ikB := shiftTermOk_randTerm_of_ok (by decide)
  have hspkB : ShiftTermOk spkB := shiftTermOk_randTerm_of_ok (by decide)
  have hr22 : ShiftTermOk (randTerm 22 32) := shiftTermOk_randTerm_of_ge18 (by decide)
  have hr23 : ShiftTermOk (randTerm 23 32) := shiftTermOk_randTerm_of_ge18 (by decide)
  have hdhsA : ShiftTermOk dhsA := shiftTermOk_randTerm_of_ge18 (by decide)
  have hpt0 : ShiftTermOk pt0Clean := shiftTermOk_randTerm_of_ge18 (by decide)
  have hc0 : ShiftTermOk (coins0Clean cls₀) := shiftTermOk_randTerm_of_ge18 (by decide)
  have hdhsB : ShiftTermOk dhsB1Clean := shiftTermOk_randTerm_of_ge18 (by decide)
  have hpt1 : ShiftTermOk pt1Clean := shiftTermOk_randTerm_of_ge18 (by decide)
  have hc1 : ShiftTermOk (coins1Clean cls₀) := shiftTermOk_randTerm_of_ge18 (by decide)
  have hpkA := shiftTermOk_dhPk hikA
  have hpkB := shiftTermOk_dhPk hikB
  have hpkSpk := shiftTermOk_dhPk hspkB
  have hpkDhsA := shiftTermOk_dhPk hdhsA
  have hserA := shiftTermOk_serializedIk hpkA
  have hserB := shiftTermOk_serializedIk hpkB
  have hek : ShiftTermOk o1.ek := hek_eq ▸ shiftTermOk_dhPk hr22
  have hct : ShiftTermOk o1.ct := hct_eq ▸ shiftTermOk_kemEncap shiftTermOk_kemPk_16 hr23
  have hss : ShiftTermOk (DY.PQKem.kemEncap (DY.PQKem.kemPk pqskB) (randTerm 23 32)).2 :=
    shiftTermOk_kemSS shiftTermOk_kemPk_16 hr23
  have hdh1 := shiftTermOk_agree_of_transparent hpkSpk hikA
    (transparent_dhPk.mpr ((transparent_randTerm _ _).mpr (by decide))) ((transparent_randTerm _ _).mpr (by decide))
  have hdh2 := shiftTermOk_agree_of_transparent hpkB hr22
    (transparent_dhPk.mpr ((transparent_randTerm _ _).mpr (by decide))) ((transparent_randTerm _ _).mpr (by decide))
  have hdh3 := shiftTermOk_agree_of_transparent hpkSpk hr22
    (transparent_dhPk.mpr ((transparent_randTerm _ _).mpr (by decide))) ((transparent_randTerm _ _).mpr (by decide))
  have hkeys := shiftTermOk_pqxdhKdf (shiftTermOk_pqxdhIkm (d4 := none) hdh1 hdh2 hdh3 (fun _ h => by cases h) hss)
  have hrk1 : ShiftTermOk keys1.rk := hkeys_eq ▸ hkeys.1
  have hck1 : ShiftTermOk keys1.ck := hkeys_eq ▸ hkeys.2.1
  have hpqr1 : ShiftTermOk keys1.pqr := hkeys_eq ▸ hkeys.2.2
  have hchA0 := shiftTermOk_createChain_of_transparent hrk1 hpkSpk hdhsA
    (transparent_dhPk.mpr ((transparent_randTerm _ _).mpr (by decide))) ((transparent_randTerm _ _).mpr (by decide))
  have hstA0_myIk : ShiftTermOk stA0.myIk := hserA
  have hstA0_peerIk : ShiftTermOk stA0.peerIk := hserB
  have hstA0_rk : ShiftTermOk stA0.rk := hchA0.1
  have hstA0_cks : ShiftTermOk stA0.cks := hchA0.2
  have hstA0_sid : ShiftTermOk stA0.sid := shiftTermOk_concat hpkDhsA hrk1
  have hstA0_spqr : ShiftTermOk stA0.spqr := shiftTermOk_spqrInit hpqr1 (shiftTermOk_lit _)
  have hspqrS0 := shiftTermOk_spqrSend hstA0_spqr hc0
  have hkey0 : ShiftTermOk (key0Clean cls₀) := hspqrS0.2.1
  have hpqm0 : ShiftTermOk (pqm0Clean cls₀) := hspqrS0.2.2
  have hstA1_cks : ShiftTermOk (stA1Clean cls₀).cks := (shiftTermOk_kdfCk hstA0_cks).1
  have hstA1_spqr : ShiftTermOk (stA1Clean cls₀).spqr := hspqrS0.1
  have henc0 := shiftTermOk_encSig hstA0_myIk hstA0_peerIk hdhsA hstA0_cks hstA0_spqr hc0 hkey0 hpt0
  have hchB1 := shiftTermOk_createChain_of_transparent hrk1 hpkDhsA hspkB
    (transparent_dhPk.mpr ((transparent_randTerm _ _).mpr (by decide))) ((transparent_randTerm _ _).mpr (by decide))
  have hchB2 := shiftTermOk_createChain_of_transparent hchB1.1 hpkDhsA hdhsB
    (transparent_dhPk.mpr ((transparent_randTerm _ _).mpr (by decide))) ((transparent_randTerm _ _).mpr (by decide))
  have hstB2_rk : ShiftTermOk (stB2Clean cls₀).rk := hchB2.1
  have hstB2_cks : ShiftTermOk (stB2Clean cls₀).cks := hchB2.2
  have hstB2_sid : ShiftTermOk (stB2Clean cls₀).sid :=
    shiftTermOk_concat (shiftTermOk_normalizeX25519Key hpkDhsA) hrk1
  have hstB2_spqr : ShiftTermOk (stB2Clean cls₀).spqr :=
    shiftTermOk_spqrRecvSt (shiftTermOk_spqrInit hpqr1 (shiftTermOk_lit _)) hpqm0
  have hcB'_ck : ShiftTermOk cB'Clean.chainKey := (shiftTermOk_kdfCk hchB1.2).1
  have hspqrS1 := shiftTermOk_spqrSend hstB2_spqr hc1
  have hkey1 : ShiftTermOk (key1Clean cls₀) := hspqrS1.2.1
  have hstB3_cks : ShiftTermOk (stB3Clean cls₀).cks := (shiftTermOk_kdfCk hstB2_cks).1
  have hstB3_spqr : ShiftTermOk (stB3Clean cls₀).spqr := hspqrS1.1
  have henc1 := shiftTermOk_encSig hserB hserA hdhsB hstB2_cks hstB2_spqr hc1 hkey1 hpt1
  refine ⟨hek, hct, henc0.2.2.2, henc1.2.2.2, hpt0, hpt1, fun p u hu => ?_, fun ls hls => ?_⟩
  · refine shiftTermOk_trialTerms ?_ henc0.1 henc0.2.1 hserA hserB ?_ ?_ u hu
    · intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact shiftTermOk_lit _
      · exact hkey0
    · intro e he; dsimp only [bobCtx2] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · exact hrk1
      · exact hck1
      · exact hpqr1
      · exact hstA0_cks
      · exact hstA1_cks
    · intro sd hsd; dsimp only [bobCtx2] at hsd; cases hsd; exact (shiftTermOk_kdfCk hstA0_cks).2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
    rcases hls with rfl | rfl | rfl | rfl
    · exact shiftTermOk_trStateProxyRoots _ hstA0_myIk hstA0_peerIk hstA0_rk hdhsA hstA0_cks
        hstA0_sid hstA0_spqr (fun c hc => by
          dsimp only [stA0, aliceSt] at hc; rw [List.mem_singleton] at hc; subst hc
          exact ⟨hpkSpk, hck1⟩)
    · exact shiftTermOk_trStateProxyRoots _ hstA0_myIk hstA0_peerIk hstA0_rk hdhsA hstA1_cks
        hstA0_sid hstA1_spqr (fun c hc => by
          dsimp only [stA1Clean, encSt, stA0, aliceSt] at hc; rw [List.mem_singleton] at hc; subst hc
          exact ⟨hpkSpk, hck1⟩)
    · exact shiftTermOk_trStateProxyRoots _ hserB hserA hstB2_rk hdhsB hstB2_cks
        hstB2_sid hstB2_spqr (fun c hc => by
          dsimp only [stB2Clean] at hc; rw [List.mem_singleton] at hc; subst hc
          exact ⟨hpkDhsA, hcB'_ck⟩)
    · exact shiftTermOk_trStateProxyRoots _ hserB hserA hstB2_rk hdhsB hstB3_cks
        hstB2_sid hstB3_spqr (fun c hc => by
          dsimp only [stB3Clean, encSt, stB2Clean] at hc; rw [List.mem_singleton] at hc; subst hc
          exact ⟨hpkDhsA, hcB'_ck⟩)

theorem rcpr_dhFlipKeysOk_call2 :
    DhFlipKeysOk (· ∈ rcprDhKeys2) o1.ek ∧
    DhFlipKeysOk (· ∈ rcprDhKeys2) o1.ct ∧
    DhFlipKeysOk (· ∈ rcprDhKeys2) (m0Clean cls₀) ∧
    DhFlipKeysOk (· ∈ rcprDhKeys2) (randTerm 31 32) ∧
    (∀ (p : PreKeyFields), ∀ u ∈ trialTerms [DY.Spqr.zeroKey, key0Clean cls₀]
        (encSig stA0 (coins0Clean cls₀) (key0Clean cls₀) pt0Clean) (bobCtx2 cls₀ p),
      DhFlipKeysOk (· ∈ rcprDhKeys2) u) ∧
    (∀ ls ∈ ([⟨"alice", stA0⟩, ⟨"alice", stA1Clean cls₀⟩] :
        List (DY.PersistentLocalState.LocalState TRState)),
      ∀ r ∈ trStateProxyRoots ls, DhFlipKeysOk (· ∈ rcprDhKeys2) r) := by
  let P : DY.Bytes → Prop := (· ∈ rcprDhKeys2)
  have hP0 : P ikA := by simp [P, rcprDhKeys2]
  have hP5 : P ikB := by simp [P, rcprDhKeys2]
  have hP10 : P spkB := by simp [P, rcprDhKeys2]
  have hP22 : P (randTerm 22 32) := by simp [P, rcprDhKeys2]
  have hP24 : P dhsA := by simp [P, rcprDhKeys2]
  obtain ⟨hek_eq, hct_eq, hkeys_eq⟩ := rcpr_o1_eq
  have hikA := dhFlipKeysOk_randTerm P 0 32
  have hikB := dhFlipKeysOk_randTerm P 5 32
  have hspkB := dhFlipKeysOk_randTerm P 10 32
  have hpqskB := dhFlipKeysOk_randTerm P 16 64
  have hr22 := dhFlipKeysOk_randTerm P 22 32
  have hr23 := dhFlipKeysOk_randTerm P 23 32
  have hdhsA := dhFlipKeysOk_randTerm P 24 32
  have hpt0 := dhFlipKeysOk_randTerm P 31 32
  have hc0 := dhFlipKeysOk_randTerm P 32 64
  have hpkA := dhFlipKeysOk_dhPk.mpr hikA
  have hpkB := dhFlipKeysOk_dhPk.mpr hikB
  have hpkSpk := dhFlipKeysOk_dhPk.mpr hspkB
  have hpkDhsA := dhFlipKeysOk_dhPk.mpr hdhsA
  have hserA := dhFlipKeysOk_serializedIk hpkA
  have hserB := dhFlipKeysOk_serializedIk hpkB
  have hek : DhFlipKeysOk P o1.ek := hek_eq ▸ dhFlipKeysOk_dhPk.mpr hr22
  have hct : DhFlipKeysOk P o1.ct :=
    hct_eq ▸ dhFlipKeysOk_kemEncap.mpr ⟨dhFlipKeysOk_kemPk.mpr hpqskB, hr23⟩
  have hss : DhFlipKeysOk P (DY.PQKem.kemEncap (DY.PQKem.kemPk pqskB) (randTerm 23 32)).2 :=
    dhFlipKeysOk_kemSS.mpr ⟨dhFlipKeysOk_kemPk.mpr hpqskB, hr23⟩
  have hdh1 := dhFlipKeysOk_agree_dhPk hspkB hikA hP10 hP0
  have hdh2 := dhFlipKeysOk_agree_dhPk hikB hr22 hP5 hP22
  have hdh3 := dhFlipKeysOk_agree_dhPk hspkB hr22 hP10 hP22
  have hkeys := dhFlipKeysOk_pqxdhKdf (dhFlipKeysOk_pqxdhIkm (d4 := none) hdh1 hdh2 hdh3 (fun _ h => by cases h) hss)
  have hrk1 : DhFlipKeysOk P keys1.rk := hkeys_eq ▸ hkeys.1
  have hck1 : DhFlipKeysOk P keys1.ck := hkeys_eq ▸ hkeys.2.1
  have hpqr1 : DhFlipKeysOk P keys1.pqr := hkeys_eq ▸ hkeys.2.2
  have hchA0 := dhFlipKeysOk_createChain_dhPk hrk1 hspkB hdhsA hP10 hP24
  have hstA0_rk : DhFlipKeysOk P stA0.rk := hchA0.1
  have hstA0_cks : DhFlipKeysOk P stA0.cks := hchA0.2
  have hstA0_sid : DhFlipKeysOk P stA0.sid := dhFlipKeysOk_concat.mpr ⟨hpkDhsA, hrk1⟩
  have hstA0_spqr : DhFlipKeysOk P stA0.spqr := dhFlipKeysOk_spqrInit.mpr ⟨hpqr1, dhFlipKeysOk_lit P _⟩
  have hspqrS0 := dhFlipKeysOk_spqrSend hstA0_spqr hc0
  have hkey0 : DhFlipKeysOk P (key0Clean cls₀) := hspqrS0.2.1
  have hstA1_cks : DhFlipKeysOk P (stA1Clean cls₀).cks := (dhFlipKeysOk_kdfCk hstA0_cks).1
  have hstA1_spqr : DhFlipKeysOk P (stA1Clean cls₀).spqr := hspqrS0.1
  have henc0 := dhFlipKeysOk_encSig hserA hserB hdhsA hstA0_cks hstA0_spqr hc0 hkey0 hpt0
  refine ⟨hek, hct, henc0.2.2.2, hpt0, fun p u hu => ?_, fun ls hls => ?_⟩
  · refine dhFlipKeysOk_trialTerms ?_ henc0.1 henc0.2.1 hserA hserB ?_ ?_ u hu
    · intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact dhFlipKeysOk_lit P _
      · exact hkey0
    · intro e he; dsimp only [bobCtx2] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · exact hrk1
      · exact hck1
      · exact hpqr1
      · exact hstA0_cks
      · exact hstA1_cks
    · intro sd hsd; dsimp only [bobCtx2] at hsd; cases hsd; exact (dhFlipKeysOk_kdfCk hstA0_cks).2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
    rcases hls with rfl | rfl
    · exact dhFlipKeysOk_trStateProxyRoots _ hserA hserB hstA0_rk hdhsA hstA0_cks
        hstA0_sid hstA0_spqr (fun c hc => by
          dsimp only [stA0, aliceSt] at hc; rw [List.mem_singleton] at hc; subst hc
          exact ⟨hpkSpk, hck1⟩)
    · exact dhFlipKeysOk_trStateProxyRoots _ hserA hserB hstA0_rk hdhsA hstA1_cks
        hstA0_sid hstA1_spqr (fun c hc => by
          dsimp only [stA1Clean, encSt, stA0, aliceSt] at hc; rw [List.mem_singleton] at hc; subst hc
          exact ⟨hpkSpk, hck1⟩)

theorem rcpr_dhFlipKeysOk_call4 :
    DhFlipKeysOk (· ∈ rcprDhKeys4) o1.ek ∧
    DhFlipKeysOk (· ∈ rcprDhKeys4) o1.ct ∧
    DhFlipKeysOk (· ∈ rcprDhKeys4) (m0Clean cls₀) ∧
    DhFlipKeysOk (· ∈ rcprDhKeys4) (m1Clean cls₀) ∧
    DhFlipKeysOk (· ∈ rcprDhKeys4) (randTerm 31 32) ∧
    DhFlipKeysOk (· ∈ rcprDhKeys4) (randTerm 47 32) ∧
    (∀ ls ∈ ([⟨"alice", stA0⟩, ⟨"alice", stA1Clean cls₀⟩,
              ⟨"bob", stB2Clean cls₀⟩, ⟨"bob", stB3Clean cls₀⟩] :
        List (DY.PersistentLocalState.LocalState TRState)),
      ∀ r ∈ trStateProxyRoots ls, DhFlipKeysOk (· ∈ rcprDhKeys4) r) := by
  let P : DY.Bytes → Prop := (· ∈ rcprDhKeys4)
  have hmono : ∀ x, x ∈ rcprDhKeys2 → P x := by
    intro x hx; simp only [rcprDhKeys2, P, rcprDhKeys4, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    tauto
  have h2 := rcpr_dhFlipKeysOk_call2
  have hP0 : P ikA := by simp [P, rcprDhKeys4]
  have hP5 : P ikB := by simp [P, rcprDhKeys4]
  have hP10 : P spkB := by simp [P, rcprDhKeys4]
  have hP22 : P (randTerm 22 32) := by simp [P, rcprDhKeys4]
  have hP24 : P dhsA := by simp [P, rcprDhKeys4]
  have hP38 : P dhsB1Clean := by simp [P, rcprDhKeys4]
  obtain ⟨_, _, hkeys_eq⟩ := rcpr_o1_eq
  have hikA := dhFlipKeysOk_randTerm P 0 32
  have hikB := dhFlipKeysOk_randTerm P 5 32
  have hspkB := dhFlipKeysOk_randTerm P 10 32
  have hpqskB := dhFlipKeysOk_randTerm P 16 64
  have hr22 := dhFlipKeysOk_randTerm P 22 32
  have hr23 := dhFlipKeysOk_randTerm P 23 32
  have hdhsA := dhFlipKeysOk_randTerm P 24 32
  have hc0 := dhFlipKeysOk_randTerm P 32 64
  have hdhsB := dhFlipKeysOk_randTerm P 38 32
  have hpt1 := dhFlipKeysOk_randTerm P 47 32
  have hc1 := dhFlipKeysOk_randTerm P 48 64
  have hserA := dhFlipKeysOk_serializedIk (dhFlipKeysOk_dhPk.mpr hikA)
  have hserB := dhFlipKeysOk_serializedIk (dhFlipKeysOk_dhPk.mpr hikB)
  have hpkDhsA := dhFlipKeysOk_dhPk.mpr hdhsA
  have hss : DhFlipKeysOk P (DY.PQKem.kemEncap (DY.PQKem.kemPk pqskB) (randTerm 23 32)).2 :=
    dhFlipKeysOk_kemSS.mpr ⟨dhFlipKeysOk_kemPk.mpr hpqskB, hr23⟩
  have hkeys := dhFlipKeysOk_pqxdhKdf (dhFlipKeysOk_pqxdhIkm (d4 := none)
    (dhFlipKeysOk_agree_dhPk hspkB hikA hP10 hP0)
    (dhFlipKeysOk_agree_dhPk hikB hr22 hP5 hP22)
    (dhFlipKeysOk_agree_dhPk hspkB hr22 hP10 hP22)
    (fun _ h => by cases h) hss)
  have hrk1 : DhFlipKeysOk P keys1.rk := hkeys_eq ▸ hkeys.1
  have hpqr1 : DhFlipKeysOk P keys1.pqr := hkeys_eq ▸ hkeys.2.2
  have hstA0_spqr : DhFlipKeysOk P stA0.spqr := dhFlipKeysOk_spqrInit.mpr ⟨hpqr1, dhFlipKeysOk_lit P _⟩
  have hpqm0 : DhFlipKeysOk P (pqm0Clean cls₀) := (dhFlipKeysOk_spqrSend hstA0_spqr hc0).2.2
  have hchB1 := dhFlipKeysOk_createChain_dhPk hrk1 hdhsA hspkB hP24 hP10
  have hchB2 := dhFlipKeysOk_createChain_dhPk hchB1.1 hdhsA hdhsB hP24 hP38
  have hstB2_rk : DhFlipKeysOk P (stB2Clean cls₀).rk := hchB2.1
  have hstB2_cks : DhFlipKeysOk P (stB2Clean cls₀).cks := hchB2.2
  have hstB2_sid : DhFlipKeysOk P (stB2Clean cls₀).sid :=
    dhFlipKeysOk_concat.mpr ⟨dhFlipKeysOk_normalizeX25519Key hpkDhsA, hrk1⟩
  have hstB2_spqr : DhFlipKeysOk P (stB2Clean cls₀).spqr :=
    dhFlipKeysOk_spqrRecvSt.mpr ⟨dhFlipKeysOk_spqrInit.mpr ⟨hpqr1, dhFlipKeysOk_lit P _⟩, hpqm0⟩
  have hcB'_ck : DhFlipKeysOk P cB'Clean.chainKey := (dhFlipKeysOk_kdfCk hchB1.2).1
  have hspqrS1 := dhFlipKeysOk_spqrSend hstB2_spqr hc1
  have hkey1 : DhFlipKeysOk P (key1Clean cls₀) := hspqrS1.2.1
  have hstB3_cks : DhFlipKeysOk P (stB3Clean cls₀).cks := (dhFlipKeysOk_kdfCk hstB2_cks).1
  have hstB3_spqr : DhFlipKeysOk P (stB3Clean cls₀).spqr := hspqrS1.1
  have henc1 := dhFlipKeysOk_encSig hserB hserA hdhsB hstB2_cks hstB2_spqr hc1 hkey1 hpt1
  refine ⟨dhFlipKeysOk_mono hmono h2.1, dhFlipKeysOk_mono hmono h2.2.1,
    dhFlipKeysOk_mono hmono h2.2.2.1, henc1.2.2.2,
    dhFlipKeysOk_mono hmono h2.2.2.2.1, hpt1, fun ls hls => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
  rcases hls with rfl | rfl | rfl | rfl
  · exact fun r hr => dhFlipKeysOk_mono hmono (h2.2.2.2.2.2 _ (by simp) r hr)
  · exact fun r hr => dhFlipKeysOk_mono hmono (h2.2.2.2.2.2 _ (by simp) r hr)
  · exact dhFlipKeysOk_trStateProxyRoots _ hserB hserA hstB2_rk hdhsB hstB2_cks
      hstB2_sid hstB2_spqr (fun c hc => by
        dsimp only [stB2Clean] at hc; rw [List.mem_singleton] at hc; subst hc
        exact ⟨hpkDhsA, hcB'_ck⟩)
  · exact dhFlipKeysOk_trStateProxyRoots _ hserB hserA hstB2_rk hdhsB hstB3_cks
      hstB2_sid hstB3_spqr (fun c hc => by
        dsimp only [stB3Clean, encSt, stB2Clean] at hc; rw [List.mem_singleton] at hc; subst hc
        exact ⟨hpkDhsA, hcB'_ck⟩)

theorem rcpr_shiftTermOk_whisperTrials4
    {interp' : ExternInterpretation} {S0 : OpaqueSymbolSemantics} {g0 : Ghost}
    (hne29 : gamma interp' S0 g0 (dhPk spkB) ≠ gamma interp' S0 g0 (dhPk dhsB1Clean))
    (hne69 : gamma interp' S0 g0 (dhPk dhsA) ≠ gamma interp' S0 g0 (dhPk dhsB1Clean)) :
    ∀ u ∈ (whisperTrials interp' r0 S0 g0 (trClean4 cls₀)
        (encSig (stB2Clean cls₀) (coins1Clean cls₀) (key1Clean cls₀) pt1Clean)).flatMap
        (trialTerms [DY.Spqr.zeroKey, key0Clean cls₀, key1Clean cls₀]
          (encSig (stB2Clean cls₀) (coins1Clean cls₀) (key1Clean cls₀) pt1Clean)),
      ShiftTermOk u ∧ DhFlipKeysOk (· ∈ rcprDhKeys4) u := by
  have hst := rcpr_shiftTermOk_all
  have hdk := rcpr_dhFlipKeysOk_call4
  have hstA0_rk : ShiftTermOk stA0.rk :=
    hst.2.2.2.2.2.2.2 ⟨"alice", stA0⟩ (by simp) stA0.rk (by simp [trStateProxyRoots])
  have hstA0_spqr : ShiftTermOk stA0.spqr :=
    hst.2.2.2.2.2.2.2 ⟨"alice", stA0⟩ (by simp) stA0.spqr (by simp [trStateProxyRoots])
  have hstB2_rk : ShiftTermOk (stB2Clean cls₀).rk :=
    hst.2.2.2.2.2.2.2 ⟨"bob", stB2Clean cls₀⟩ (by simp) (stB2Clean cls₀).rk (by simp [trStateProxyRoots])
  have hstB2_spqr : ShiftTermOk (stB2Clean cls₀).spqr :=
    hst.2.2.2.2.2.2.2 ⟨"bob", stB2Clean cls₀⟩ (by simp) (stB2Clean cls₀).spqr (by simp [trStateProxyRoots])
  have hstB2_cks : ShiftTermOk (stB2Clean cls₀).cks :=
    hst.2.2.2.2.2.2.2 ⟨"bob", stB2Clean cls₀⟩ (by simp) (stB2Clean cls₀).cks (by simp [trStateProxyRoots])
  have hserA : ShiftTermOk (serializedIk (dhPk ikA)) :=
    hst.2.2.2.2.2.2.2 ⟨"alice", stA0⟩ (by simp) stA0.myIk (by simp [trStateProxyRoots])
  have hserB : ShiftTermOk (serializedIk (dhPk ikB)) :=
    hst.2.2.2.2.2.2.2 ⟨"alice", stA0⟩ (by simp) stA0.peerIk (by simp [trStateProxyRoots])
  have hdhsA : ShiftTermOk dhsA := shiftTermOk_randTerm_of_ge18 (by decide)
  have hdhsB : ShiftTermOk dhsB1Clean := shiftTermOk_randTerm_of_ge18 (by decide)
  have hc1_st : ShiftTermOk (coins1Clean cls₀) := shiftTermOk_randTerm_of_ge18 (by decide)
  have hpt1_st : ShiftTermOk pt1Clean := shiftTermOk_randTerm_of_ge18 (by decide)
  have hkey0 : ShiftTermOk (key0Clean cls₀) :=
    (shiftTermOk_spqrSend hstA0_spqr (shiftTermOk_randTerm_of_ge18 (by decide))).2.1
  have hkey1 : ShiftTermOk (key1Clean cls₀) :=
    (shiftTermOk_spqrSend hstB2_spqr hc1_st).2.1
  have henc1 := shiftTermOk_encSig hserB hserA hdhsB hstB2_cks hstB2_spqr hc1_st hkey1 hpt1_st
  have hckA_st := (shiftTermOk_createChain_of_transparent hstA0_rk (shiftTermOk_dhPk hdhsB) hdhsA
    (transparent_dhPk.mpr ((transparent_randTerm _ _).mpr (by decide))) ((transparent_randTerm _ _).mpr (by decide))).2
  have hckB_st := (shiftTermOk_createChain_of_transparent hstB2_rk (shiftTermOk_dhPk hdhsB) hdhsB
    (transparent_dhPk.mpr ((transparent_randTerm _ _).mpr (by decide))) ((transparent_randTerm _ _).mpr (by decide))).2
  -- `DhFlipKeysOk (· ∈ rcprDhKeys4)` versions
  let P : DY.Bytes → Prop := (· ∈ rcprDhKeys4)
  have hstA0_rk_d : DhFlipKeysOk P stA0.rk :=
    hdk.2.2.2.2.2.2 ⟨"alice", stA0⟩ (by simp) stA0.rk (by simp [trStateProxyRoots])
  have hstA0_spqr_d : DhFlipKeysOk P stA0.spqr :=
    hdk.2.2.2.2.2.2 ⟨"alice", stA0⟩ (by simp) stA0.spqr (by simp [trStateProxyRoots])
  have hstB2_rk_d : DhFlipKeysOk P (stB2Clean cls₀).rk :=
    hdk.2.2.2.2.2.2 ⟨"bob", stB2Clean cls₀⟩ (by simp) (stB2Clean cls₀).rk (by simp [trStateProxyRoots])
  have hstB2_spqr_d : DhFlipKeysOk P (stB2Clean cls₀).spqr :=
    hdk.2.2.2.2.2.2 ⟨"bob", stB2Clean cls₀⟩ (by simp) (stB2Clean cls₀).spqr (by simp [trStateProxyRoots])
  have hstB2_cks_d : DhFlipKeysOk P (stB2Clean cls₀).cks :=
    hdk.2.2.2.2.2.2 ⟨"bob", stB2Clean cls₀⟩ (by simp) (stB2Clean cls₀).cks (by simp [trStateProxyRoots])
  have hserA_d : DhFlipKeysOk P (serializedIk (dhPk ikA)) :=
    hdk.2.2.2.2.2.2 ⟨"alice", stA0⟩ (by simp) stA0.myIk (by simp [trStateProxyRoots])
  have hserB_d : DhFlipKeysOk P (serializedIk (dhPk ikB)) :=
    hdk.2.2.2.2.2.2 ⟨"alice", stA0⟩ (by simp) stA0.peerIk (by simp [trStateProxyRoots])
  have hkey0_d : DhFlipKeysOk P (key0Clean cls₀) :=
    (dhFlipKeysOk_spqrSend hstA0_spqr_d (dhFlipKeysOk_randTerm P 32 64)).2.1
  have hkey1_d : DhFlipKeysOk P (key1Clean cls₀) :=
    (dhFlipKeysOk_spqrSend hstB2_spqr_d (dhFlipKeysOk_randTerm P 48 64)).2.1
  have hdhsA_d : DhFlipKeysOk P dhsA := dhFlipKeysOk_randTerm P 24 32
  have hdhsB_d : DhFlipKeysOk P dhsB1Clean := dhFlipKeysOk_randTerm P 38 32
  have henc1_d := dhFlipKeysOk_encSig hserB_d hserA_d hdhsB_d
    hstB2_cks_d hstB2_spqr_d (dhFlipKeysOk_randTerm P 48 64) hkey1_d (dhFlipKeysOk_randTerm P 47 32)
  have hckA_d := (dhFlipKeysOk_createChain_dhPk hstA0_rk_d hdhsB_d
    hdhsA_d (by simp [P, rcprDhKeys4]) (by simp [P, rcprDhKeys4])).2
  have hckB_d := (dhFlipKeysOk_createChain_dhPk hstB2_rk_d hdhsB_d
    hdhsB_d (by simp [P, rcprDhKeys4]) (by simp [P, rcprDhKeys4])).2
  intro u hu
  obtain ⟨ctx, hctx, htu⟩ := List.mem_flatMap.mp hu
  have hsalts_st : ∀ s ∈ [DY.Spqr.zeroKey, key0Clean cls₀, key1Clean cls₀], ShiftTermOk s := by
    intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact shiftTermOk_lit _
    · exact hkey0
    · exact hkey1
  have hsalts_d : ∀ s ∈ [DY.Spqr.zeroKey, key0Clean cls₀, key1Clean cls₀], DhFlipKeysOk P s := by
    intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact dhFlipKeysOk_lit P _
    · exact hkey0_d
    · exact hkey1_d
  rcases whisperTrials_trClean4_cases_real hne29 hne69 hctx with
    ⟨hp, hm, he, _, hs⟩ | ⟨hp, hm, he, _, hs⟩
  · refine ⟨shiftTermOk_trialTerms hsalts_st henc1.1 henc1.2.1 (hp ▸ hserB) (hm ▸ hserA) ?_ ?_ u htu,
      dhFlipKeysOk_trialTerms hsalts_d henc1_d.1 henc1_d.2.1 (hp ▸ hserB_d) (hm ▸ hserA_d) ?_ ?_ u htu⟩
    · intro e hme; rw [he] at hme; simp only [List.mem_cons, List.not_mem_nil, or_false] at hme
      rcases hme with rfl | rfl; exact hckA_st; exact (shiftTermOk_kdfCk hckA_st).1
    · intro sd hsd; rw [hs] at hsd; cases hsd; exact (shiftTermOk_kdfCk hckA_st).2
    · intro e hme; rw [he] at hme; simp only [List.mem_cons, List.not_mem_nil, or_false] at hme
      rcases hme with rfl | rfl; exact hckA_d; exact (dhFlipKeysOk_kdfCk hckA_d).1
    · intro sd hsd; rw [hs] at hsd; cases hsd; exact (dhFlipKeysOk_kdfCk hckA_d).2
  · refine ⟨shiftTermOk_trialTerms hsalts_st henc1.1 henc1.2.1 (hp ▸ hserA) (hm ▸ hserB) ?_ ?_ u htu,
      dhFlipKeysOk_trialTerms hsalts_d henc1_d.1 henc1_d.2.1 (hp ▸ hserA_d) (hm ▸ hserB_d) ?_ ?_ u htu⟩
    · intro e hme; rw [he] at hme; simp only [List.mem_cons, List.not_mem_nil, or_false] at hme
      rcases hme with rfl | rfl; exact hckB_st; exact (shiftTermOk_kdfCk hckB_st).1
    · intro sd hsd; rw [hs] at hsd; cases hsd; exact (shiftTermOk_kdfCk hckB_st).2
    · intro e hme; rw [he] at hme; simp only [List.mem_cons, List.not_mem_nil, or_false] at hme
      rcases hme with rfl | rfl; exact hckB_d; exact (dhFlipKeysOk_kdfCk hckB_d).1
    · intro sd hsd; rw [hs] at hsd; cases hsd; exact (dhFlipKeysOk_kdfCk hckB_d).2

/-! ## 3. Single Kernel Certificate for `ExtraLeavesDisjoint` (Call 2 & Call 4) -/

private def forceExtraLeaves :
    List (Nat × Nat × HwBytes) → (List (Nat × Nat × HwBytes) → Bool) → Bool
  | [], k => k []
  | (a, b, bs) :: rest, k =>
    forceListBV8 bs fun bs' =>
      forceExtraLeaves rest fun rest' => k ((a, b, bs') :: rest')

private theorem forceExtraLeaves_eq (xs : List (Nat × Nat × HwBytes))
    (k : List (Nat × Nat × HwBytes) → Bool) :
    forceExtraLeaves xs k = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨a, b, bs⟩
    unfold forceExtraLeaves
    rw [forceListBV8_eq, ih]

private def checkExtraRcprBool (extraLeaves : List (Nat × Nat × HwBytes)) : Bool :=
  -- (1) Every extra leaf has length ∈ {32, 64} and does NOT end with `[0x01, 0x00]`
  (extraLeaves.all fun e =>
    ((e.2.2.length == 32) || (e.2.2.length == 64)) &&
    (e.2.2.drop (e.2.2.length - 2) != [0x01#8, 0x00#8])) &&
  -- (2) Disjoint from all 198 `realDagBytes`
  (extraLeaves.all fun e =>
    (List.range dagSize).all fun i => e.2.2 != realDagBytes i) &&
  -- (3) Pairwise non-suffix among extra leaves
  (extraLeaves.all fun e₁ =>
    extraLeaves.all fun e₂ =>
      (decide (e₁.1 = e₂.1) && decide (e₁.2.1 = e₂.2.1) && (e₁.2.2 == e₂.2.2)) ||
        (!(decide (e₂.2.2.length ≤ e₁.2.2.length) &&
           (e₁.2.2.drop (e₁.2.2.length - e₂.2.2.length) == e₂.2.2)))) &&
  -- (4) Extra leaves length ≠ 1 and ∉ `shiftPqxdhSerNameBytes`
  (extraLeaves.all fun e =>
    (e.2.2.length != 1) && (shiftPqxdhSerNameBytes.all fun lb => e.2.2 != lb)) &&
  -- (5) Every `isAI` DAG node is disjoint from extra-leaf suffixes, len 1, and names
  ((List.range dagSize).all fun i =>
    !(dagOp i).isAI ||
    (let b := realDagBytes i
     (extraLeaves.all fun e =>
       !(decide (e.2.2.length ≤ b.length) &&
         (b.drop (b.length - e.2.2.length) == e.2.2))) &&
     (b.length != 1) &&
     (shiftPqxdhSerNameBytes.all fun lb => b != lb)))

private theorem cert_extraRcpr_forced :
    (forceListBV8 keygenSetup.coinsA fun cA =>
     forceListBV8 keygenSetup.coinsB fun cB =>
      forceExtraLeaves (shiftExtraLeavesKg
        ⟨keygenSetup.alice, keygenSetup.bob, keygenSetup.aliceAddr, keygenSetup.bobAddr,
          keygenSetup.nA, keygenSetup.nB, cA, cB⟩ false)
        checkExtraRcprBool) = true := by
  rfl_kernel

private theorem cert_extraRcpr :
    checkExtraRcprBool (shiftExtraLeavesKg keygenSetup false) = true := by
  have h := cert_extraRcpr_forced
  rw [forceListBV8_eq, forceListBV8_eq, forceExtraLeaves_eq] at h
  exact h

private theorem not_suffix_0100_of_drop_ne {b : HwBytes} (_hlen : 2 ≤ b.length)
    (hne : b.drop (b.length - 2) ≠ [0x01#8, 0x00#8]) :
    ¬ ([0x01#8, 0x00#8] <:+ b) := by
  intro hsub
  exact hne (suffix_drop_eq hsub).2

private theorem suffix_0100_of_stateAnchorPair {interp' : ExternInterpretation}
    {S0 : OpaqueSymbolSemantics} {g : Ghost} {ls : DY.PersistentLocalState.LocalState TRState}
    {cLast : RecvChain} (hlast : ls.state.recv.getLast? = some cLast) (hr : 1 ≤ cLast.rIdx) :
    [0x01#8, 0x00#8] <:+
      (gamma interp' S0 g (stateAnchorPair ls).1 ++ gamma interp' S0 g (stateAnchorPair ls).2) := by
  have hanch : stateAnchorPair ls = (cLast.chainKey, recvTailTerm cLast) := by
    unfold stateAnchorPair; rw [hlast]
  rw [hanch]
  obtain ⟨pre, hpre⟩ := (safeMemo2Real_recvTail (interp := interp') (S := S0) (g := g)
    (pts := ([] : List DY.Bytes)) hr).2
  exact ⟨gamma interp' S0 g cLast.chainKey ++ pre, by rw [List.append_assoc, hpre]⟩

private theorem ptBytes_safe_inj (j : Nat) (hj : j < 2) :
    (sendPtBytes j).length < 8 ∧
    (sendPtBytes j).length ≠ 1 ∧
    ¬ ([0x01#8, 0x00#8] <:+ sendPtBytes j) ∧
    (∀ lb ∈ shiftPqxdhSerNameBytes, sendPtBytes j ≠ lb) := by
  have hb : ∀ k ∈ [0, 1],
      decide ((sendPtBytes k).length < 8) &&
      ((sendPtBytes k).length != 1) &&
      ((sendPtBytes k).drop ((sendPtBytes k).length - 2) != [0x01#8, 0x00#8]) &&
      (shiftPqxdhSerNameBytes.all fun lb => sendPtBytes k != lb) = true := by
    decide +kernel
  have hmem : j ∈ ([0, 1] : List Nat) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have h1 := hb j hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, List.all_eq_true] at h1
  refine ⟨h1.1.1.1, h1.1.1.2, ?_, h1.2⟩
  intro hsub
  exact h1.1.2 (suffix_drop_eq hsub).2

private theorem eq_false_of_not_eq_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b with
  | false => rfl
  | true => cases h

private theorem cert_rcpr_dhPk_dag_props :
    ([27, 28, 29, 68, 69, 116].all fun id =>
      decide (id < dagSize) && (dagOp id).isAI && decide (8 ≤ (realDagBytes id).length)) = true := by
  rfl_kernel

private theorem rcpr_dhPk_dag_props {id : Nat} (hid : id ∈ [27, 28, 29, 68, 69, 116]) :
    id < dagSize ∧ (dagOp id).isAI = true ∧ 8 ≤ (realDagBytes id).length := by
  have h := List.all_eq_true.mp cert_rcpr_dhPk_dag_props id hid
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private theorem extraAndDhDisjoint_rcpr_of_safeMemo2Real
    {interp' : ExternInterpretation} {r0 : ProtocolSetup} {S0 : OpaqueSymbolSemantics}
    {vis0 : List VisEntry} {tr0 : ExecTrace} {newTerms0 dhKeys : List DY.Bytes}
    (hPtsSub : ∀ u ∈ plaintextTerms vis0, u = randTerm 31 32 ∨ u = randTerm 47 32)
    (hPref : ∀ t ∈ prefixTerms r0 tr0 vis0,
      SafeMemo2Real interp' S0 (gClean r0 cls₀) (plaintextTerms vis0) t)
    (hNew : ∀ t ∈ newTerms0,
      SafeMemo2Real interp' S0 (gClean r0 cls₀) (plaintextTerms vis0) t)
    (hStsAnchor : ∀ ls ∈ storedStates r0 tr0,
      ∃ cLast, ls.state.recv.getLast? = some cLast ∧ 1 ≤ cLast.rIdx)
    (hDhAt : ∀ s ∈ dhKeys,
      ∃ id ∈ [27, 28, 29, 68, 69, 116],
        TermAtReal interp' S0 (gClean r0 cls₀) (plaintextTerms vis0) (dhPk s) id) :
    ExtraLeavesDisjoint interp' r0 S0 (gClean r0 cls₀) tr0 vis0 newTerms0
      (shiftExtraLeavesKg keygenSetup false) ∧
    DhKeysDisjoint interp' r0 S0 (gClean r0 cls₀) tr0 vis0 newTerms0
      (shiftExtraLeavesKg keygenSetup false) dhKeys := by
  have hcert := cert_extraRcpr
  unfold checkExtraRcprBool at hcert
  simp only [Bool.and_eq_true, List.all_eq_true] at hcert
  obtain ⟨⟨⟨⟨hExLen, hExDag⟩, hExPair⟩, hExLit⟩, hAiEx⟩ := hcert
  have hExProps : ∀ e ∈ shiftExtraLeavesKg keygenSetup false,
      (e.2.2.length = 32 ∨ e.2.2.length = 64) ∧ ¬ ([0x01#8, 0x00#8] <:+ e.2.2) := by
    intro e he
    have h1 := hExLen e he
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h1
    refine ⟨h1.1, not_suffix_0100_of_drop_ne ?_ h1.2⟩
    rcases h1.1 with h | h <;> omega
  have hSafeDisj : ∀ {t : DY.Bytes}, SafeMemo2Real interp' S0 (gClean r0 cls₀) (plaintextTerms vis0) t →
      ∀ y ∈ (gamma' interp' S0 (gClean r0 cls₀) t).memo,
      ∀ e ∈ shiftExtraLeavesKg keygenSetup false, e.2.2 ≠ y.2.2 := by
    intro t ht y hy e he heq
    have hpe := hExProps e he
    rcases ht y hy with ⟨_, hlt⟩ | ⟨_, hlt | hsfx⟩ | ⟨id, hid, _, hby, _⟩
    · rw [← heq] at hlt; rcases hpe.1 with h | h <;> omega
    · rw [← heq] at hlt; rcases hpe.1 with h | h <;> omega
    · rw [← heq] at hsfx; exact hpe.2 hsfx
    · have hne := bne_iff_ne.mp (hExDag e he id (List.mem_range.mpr hid))
      exact hne (heq.trans hby)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro e he y hy
    rcases List.mem_append.mp hy with hy_pref | hy_new
    · obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy_pref
      exact hSafeDisj (hPref t ht) y hmy e he
    · obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy_new
      exact hSafeDisj (hNew t ht) y hmy e he
  · intro e he ls hls hsub
    obtain ⟨cLast, hlast, hr⟩ := hStsAnchor ls hls
    have h01 := suffix_0100_of_stateAnchorPair (interp' := interp') (S0 := S0)
      (g := gClean r0 cls₀) hlast hr
    exact (hExProps e he).2 (List.IsSuffix.trans h01 hsub)
  · intro e₁ he₁ e₂ he₂ hsub
    have h1 := hExPair e₁ he₁ e₂ he₂
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    rcases h1 with ⟨⟨h1a, h1b⟩, h1c⟩ | h
    · exact ⟨h1a, h1b, h1c⟩
    · obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
      have hf := eq_false_of_not_eq_true h
      rw [decide_eq_true hlen, Bool.true_and, beq_eq_false_iff_ne] at hf
      exact absurd hdrop hf
  · intro e he
    have h1 := hExLit e he
    exact ⟨bne_iff_ne.mp h1.1, fun lb hlb => bne_iff_ne.mp (h1.2 lb hlb)⟩
  · intro y hy hinj
    obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy
    rcases hNew t ht y hmy with ⟨hpt_mem, _⟩ | ⟨hnai, _⟩ | ⟨id, hid, _, hby, hai⟩
    · -- `y.1 ∈ plaintextTerms vis0`: `y.1 = randTerm 31 32` or `randTerm 47 32`
      obtain ⟨hgam_y, _⟩ := memo_entry_inv interp' S0 (gClean r0 cls₀) t y.1 y.2.1 y.2.2 hmy
      have hbytes_j : ∃ j < 2, y.2.2 = sendPtBytes j := by
        rcases hPtsSub y.1 hpt_mem with h31 | h47
        · refine ⟨0, by decide, ?_⟩
          rw [hgam_y, h31, (gamma'_randTerm_32 interp' S0 (gClean r0 cls₀) 31).2,
              gClean_sigma_31, ev1In_eq]
          decide +kernel
        · refine ⟨1, by decide, ?_⟩
          rw [hgam_y, h47, (gamma'_randTerm_32 interp' S0 (gClean r0 cls₀) 47).2,
              gClean_sigma_47, ev3In_eq]
          decide +kernel
      obtain ⟨j, hj, hby⟩ := hbytes_j
      obtain ⟨hlt8, hne1, hno01, hnames⟩ := ptBytes_safe_inj j hj
      rw [hby]
      refine ⟨fun e he hsub => ?_, fun ls hls hsub => ?_, hne1, hnames⟩
      · have hle := List.IsSuffix.length_le hsub
        rcases (hExProps e he).1 with h | h <;> omega
      · obtain ⟨cLast, hlast, hr⟩ := hStsAnchor ls hls
        have h01 := suffix_0100_of_stateAnchorPair (interp' := interp') (S0 := S0)
          (g := gClean r0 cls₀) hlast hr
        exact hno01 (List.IsSuffix.trans h01 hsub)
    · rw [hnai] at hinj; cases hinj
    · have hai' := hai hinj
      have h1 := hAiEx id (List.mem_range.mpr hid)
      simp only [hai', Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at h1
      rw [hby]
      refine ⟨fun e he hsub => ?_, fun ls hls hsub => ?_, bne_iff_ne.mp h1.1.2,
        fun lb hlb => bne_iff_ne.mp (h1.2 lb hlb)⟩
      · have h2 := eq_false_of_not_eq_true (h1.1.1 e he)
        obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
        rw [decide_eq_true hlen, Bool.true_and, beq_eq_false_iff_ne] at h2
        exact h2 hdrop
      · obtain ⟨cLast, hlast, hr⟩ := hStsAnchor ls hls
        have h01 := suffix_0100_of_stateAnchorPair (interp' := interp') (S0 := S0)
          (g := gClean r0 cls₀) hlast hr
        exact realDag_no_ai_0100_sfx hid hai' (List.IsSuffix.trans h01 hsub)
  · -- `DhKeysDisjoint` (1): `dhPk s` vs `allMemo0`
    intro s hs y hy hbytes
    obtain ⟨id, hid_mem, ht⟩ := hDhAt s hs
    obtain ⟨hid, hai, hlen8⟩ := rcpr_dhPk_dag_props hid_mem
    have hse : (y.1 ∈ plaintextTerms vis0 ∧ y.2.2.length < 8) ∨
        (assumedInjective y.1 = false ∧ (y.2.2.length < 8 ∨ [0x01#8, 0x00#8] <:+ y.2.2)) ∨
        ∃ id2 < dagSize, y.2.1 = dagShape dagOp dagSize id2 ∧ y.2.2 = realDagBytes id2 ∧
          (assumedInjective y.1 = true → (dagOp id2).isAI = true) := by
      rw [List.flatMap_append] at hy
      rcases List.mem_append.mp hy with hy_pref | hy_new
      · obtain ⟨t, ht_m, hmy⟩ := List.mem_flatMap.mp hy_pref
        exact hPref t ht_m y hmy
      · obtain ⟨t, ht_m, hmy⟩ := List.mem_flatMap.mp hy_new
        exact hNew t ht_m y hmy
    rcases hse with ⟨_, hlt8⟩ | ⟨_, hlt8 | hsfx⟩ | ⟨id2, hid2, hysh, hyby, _⟩
    · rw [← hbytes, ht.gamma_eq] at hlt8; omega
    · rw [← hbytes, ht.gamma_eq] at hlt8; omega
    · rw [← hbytes, ht.gamma_eq] at hsfx
      exact absurd hsfx (realDag_no_ai_0100_sfx hid hai)
    · have heq_id : id = id2 :=
        realDag_no_collision id hid id2 hid2 (Or.inl hai) (ht.gamma_eq.symm.trans (hbytes.trans hyby))
      subst heq_id
      exact ht.2.2.1.trans hysh.symm
  · -- `DhKeysDisjoint` (2): pairwise among `dhKeys`
    intro s₁ hs₁ s₂ hs₂ hbytes
    obtain ⟨id1, hid1_mem, ht1⟩ := hDhAt s₁ hs₁
    obtain ⟨id2, hid2_mem, ht2⟩ := hDhAt s₂ hs₂
    obtain ⟨hid1, hai1, _⟩ := rcpr_dhPk_dag_props hid1_mem
    obtain ⟨hid2, _, _⟩ := rcpr_dhPk_dag_props hid2_mem
    have heq_id : id1 = id2 :=
      realDag_no_collision id1 hid1 id2 hid2 (Or.inl hai1)
        (ht1.gamma_eq.symm.trans (hbytes.trans ht2.gamma_eq))
    subst heq_id
    exact ht1.2.2.1.trans ht2.2.2.1.symm
  · -- `DhKeysDisjoint` (3): extra leaves, anchors, len ≠ 1, names
    intro s hs
    obtain ⟨id, hid_mem, ht⟩ := hDhAt s hs
    obtain ⟨hid, hai, _⟩ := rcpr_dhPk_dag_props hid_mem
    have h1 := hAiEx id (List.mem_range.mpr hid)
    simp only [hai, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at h1
    rw [ht.gamma_eq]
    refine ⟨fun e he hsub => ?_, fun ls hls hsub => ?_, bne_iff_ne.mp h1.1.2,
      fun lb hlb => bne_iff_ne.mp (h1.2 lb hlb)⟩
    · have h2 := eq_false_of_not_eq_true (h1.1.1 e he)
      obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
      rw [decide_eq_true hlen, Bool.true_and, beq_eq_false_iff_ne] at h2
      exact h2 hdrop
    · obtain ⟨cLast, hlast, hr⟩ := hStsAnchor ls hls
      have h01 := suffix_0100_of_stateAnchorPair (interp' := interp') (S0 := S0)
        (g := gClean r0 cls₀) hlast hr
      exact realDag_no_ai_0100_sfx hid hai (List.IsSuffix.trans h01 hsub)

theorem extraAndDhDisjoint_rcpr_call2
    {interp' : ExternInterpretation} {r : ProtocolSetup} {S0 : OpaqueSymbolSemantics}
    {p0 : PreKeyFields}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp', realCliHooks) r)
    (hSpqr : RealSpqrSemantics S0)
    (hghost : GhostAndSemMatchSetup interp' r S0 (gClean r cls₀))
    (hpId : p0.preKeyId = none) :
    ExtraLeavesDisjoint interp' r S0 (gClean r cls₀)
      (runTrace r (ssClean cls₀ 2)) (visClean r cls₀ 2)
      ([o1.ek, o1.ct, m0Clean cls₀] ++
        (bobTrials r (runTrace r (ssClean cls₀ 2)) p0 ⟨o1.ek, o1.ct, m0Clean cls₀⟩
          (encSig stA0 (coins0Clean cls₀) (key0Clean cls₀) pt0Clean)).flatMap
          (trialTerms (honestSaltsOf r (ssClean cls₀ 2))
            (encSig stA0 (coins0Clean cls₀) (key0Clean cls₀) pt0Clean)))
      (shiftExtraLeavesKg keygenSetup false) ∧
    DhKeysDisjoint interp' r S0 (gClean r cls₀)
      (runTrace r (ssClean cls₀ 2)) (visClean r cls₀ 2)
      ([o1.ek, o1.ct, m0Clean cls₀] ++
        (bobTrials r (runTrace r (ssClean cls₀ 2)) p0 ⟨o1.ek, o1.ct, m0Clean cls₀⟩
          (encSig stA0 (coins0Clean cls₀) (key0Clean cls₀) pt0Clean)).flatMap
          (trialTerms (honestSaltsOf r (ssClean cls₀ 2))
            (encSig stA0 (coins0Clean cls₀) (key0Clean cls₀) pt0Clean)))
      (shiftExtraLeavesKg keygenSetup false) rcprDhKeys2 := by
  set g := gClean r cls₀
  set vis := visClean r cls₀ 2
  have hReal : RealPrimsMatch interp' := hfit.1.2.2
  obtain ⟨hpts_eq, hsends_eq⟩ := visClean_2_terms_real hfit
  set pts := plaintextTerms vis
  have hpt0_mem : randTerm (sendPtTs 0) 32 ∈ pts := by
    rw [hpts_eq]; exact List.mem_cons_self
  have hh := handshake_termAtReal pts hfit hghost
  obtain ⟨hspqr0, hspqr1, _, _, tkey0, tpqm0⟩ := spqr_send0_real hSpqr hh
  have hs0 : SendStepOutReal interp' S0 g pts stA0 0 :=
    send_step_at_real hReal (by decide) hpt0_mem rfl hspqr1 tkey0 tpqm0
      hh.pk4 hh.ik0s hh.ik1s hh.stA0_cks rfl rfl
  obtain ⟨htr2, hst2, hsec2, hsalts2⟩ := summary_at_2 cls₀
  have hrun_eq : runTrace r (ssClean cls₀ 2) = trClean2 cls₀ :=
    (runTrace_eq_r0_real hfit (ssClean cls₀ 2)).trans htr2
  have hsalts_eq : honestSaltsOf r (ssClean cls₀ 2) = [DY.Spqr.zeroKey, key0Clean cls₀] :=
    (honestSaltsOf_eq_r0_real hfit (ssClean cls₀ 2)).trans hsalts2
  have hst_r : storedStates r (trClean2 cls₀) = [⟨"alice", stA0⟩, ⟨"alice", stA1Clean cls₀⟩] := by
    have hsr0 : storedStates r (trClean2 cls₀) = storedStates r0 (trClean2 cls₀) := by
      unfold storedStates
      rw [Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.setupTrace_eq_t4_real hfit,
          ← Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.HandshakeWalk.setupTrace_r0_eq_t4]
    exact hsr0.trans hst2
  refine extraAndDhDisjoint_rcpr_of_safeMemo2Real ?_ ?_ ?_ ?_ ?_
  · intro u hu; change u ∈ pts at hu; rw [hpts_eq, List.mem_singleton] at hu; exact Or.inl hu
  · intro t ht
    rw [hrun_eq] at ht
    unfold prefixTerms principalTerms at ht
    simp only [List.mem_append] at ht
    rcases ht with ((hsend | hstate) | hsec) | hpt
    · rw [hsends_eq] at hsend
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hsend
      rcases hsend with rfl | rfl | rfl
      · exact safeMemoReal_toSafeMemo2Real hh.ek.safeMemo
      · exact safeMemoReal_toSafeMemo2Real hh.ct.safeMemo
      · exact safeMemoReal_toSafeMemo2Real hs0.wmac.safeMemo
    · rw [hst_r] at hstate
      simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hstate
      rcases hstate with rfl | rfl
      · exact safeMemo2Real_alice_state hh rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl
          hspqr0 hh.stA0_cks.safeMemo
      · exact safeMemo2Real_alice_state hh rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl
          hs0.spqr_sm hs0.cks_next.safeMemo
    · rw [hsec2] at hsec
      exact safeMemoReal_toSafeMemo2Real (pqSecrets_safeMemoReal hh t hsec)
    · have hpt' : t ∈ [randTerm 31 32] := hpts_eq ▸ hpt
      rw [List.mem_singleton] at hpt'; subst hpt'
      have hsig31 : g.σ 31 32 = sendPtBytes 0 := by rw [gClean_sigma_31, ev1In_eq]; decide +kernel
      exact safeMemoReal_toSafeMemo2Real (safeMemoReal_plaintext hpt0_mem
        (by change (g.σ 31 32).length < 8; rw [hsig31]; exact sendPtBytes_len_lt8 (by decide)))
  · intro t ht
    rw [bobTrials_eq_r0_real hfit, hrun_eq, hsalts_eq] at ht
    have hbt2 := bobTrials_at_2 cls₀ (trClean2 cls₀) p0 hpId
    have ht_full : t ∈ [o1.ek, o1.ct, m0Clean cls₀] ++
        ([bobCtx2 cls₀ p0]).flatMap (trialTerms [DY.Spqr.zeroKey, key0Clean cls₀]
          (encSig stA0 (coins0Clean cls₀) (key0Clean cls₀) pt0Clean)) := by
      rcases hbt2 with hbt | hbt <;> rw [hbt] at ht
      · simp only [List.flatMap_nil, List.append_nil] at ht
        exact List.mem_append_left _ ht
      · exact ht
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.flatMap_cons, List.flatMap_nil] at ht_full
    rcases ht_full with (rfl | rfl | rfl) | htrial
    · exact safeMemoReal_toSafeMemo2Real hh.ek.safeMemo
    · exact safeMemoReal_toSafeMemo2Real hh.ct.safeMemo
    · exact safeMemoReal_toSafeMemo2Real hs0.wmac.safeMemo
    · refine safeMemoReal_toSafeMemo2Real (safeMemoReal_of_seedTrialOk hReal
        (salts := [DY.Spqr.zeroKey, key0Clean cls₀]) (ctx := bobCtx2 cls₀ p0)
        (nSalts := 2) (seed_id := 98) (pIk_id := 30) (mIk_id := 31) (wire_id := 109)
        (by decide) ?_ ?_ hs0.ct.safeMemo hh.ik0s hh.ik1s hs0.wire ?_ t htrial)
      · intro salt hsalt
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsalt
        rcases hsalt with rfl | rfl
        · exact ⟨8, by decide, termAtReal_lit_b (by decide +kernel)⟩
        · exact ⟨100, by decide, hs0.pqKey⟩
      · intro u hu; dsimp only [bobCtx2] at hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl
        · exact hh.rk_init.safeMemo
        · exact hh.ck_init.safeMemo
        · exact hh.pqr.safeMemo
        · exact hh.stA0_cks.safeMemo
        · exact hs0.cks_next.safeMemo
      · intro seed hseed; dsimp only [bobCtx2] at hseed; cases hseed; exact hs0.seed
  · intro ls hls
    rw [hrun_eq, hst_r] at hls
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
    rcases hls with rfl | rfl <;> exact ⟨cA0Clean, rfl, by decide⟩
  · intro s hs
    simp only [rcprDhKeys2, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact ⟨27, by simp, hh.pk0⟩
    · exact ⟨28, by simp, hh.pk1⟩
    · exact ⟨29, by simp, hh.pk2⟩
    · exact ⟨68, by simp, rcpr_o1_eq.1 ▸ hh.ek⟩
    · exact ⟨69, by simp, hh.pk4⟩

theorem extraAndDhDisjoint_rcpr_call4
    {interp' : ExternInterpretation} {r : ProtocolSetup} {S0 : OpaqueSymbolSemantics}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp', realCliHooks) r)
    (hSpqr : RealSpqrSemantics S0)
    (hghost : GhostAndSemMatchSetup interp' r S0 (gClean r cls₀)) :
    ExtraLeavesDisjoint interp' r S0 (gClean r cls₀)
      (runTrace r (ssClean cls₀ 4)) (visClean r cls₀ 4)
      (m1Clean cls₀ ::
        (whisperTrials interp' r S0 (gClean r cls₀) (runTrace r (ssClean cls₀ 4))
          (encSig (stB2Clean cls₀) (coins1Clean cls₀) (key1Clean cls₀) pt1Clean)).flatMap
          (trialTerms (honestSaltsOf r (ssClean cls₀ 4))
            (encSig (stB2Clean cls₀) (coins1Clean cls₀) (key1Clean cls₀) pt1Clean)))
      (shiftExtraLeavesKg keygenSetup false) ∧
    DhKeysDisjoint interp' r S0 (gClean r cls₀)
      (runTrace r (ssClean cls₀ 4)) (visClean r cls₀ 4)
      (m1Clean cls₀ ::
        (whisperTrials interp' r S0 (gClean r cls₀) (runTrace r (ssClean cls₀ 4))
          (encSig (stB2Clean cls₀) (coins1Clean cls₀) (key1Clean cls₀) pt1Clean)).flatMap
          (trialTerms (honestSaltsOf r (ssClean cls₀ 4))
            (encSig (stB2Clean cls₀) (coins1Clean cls₀) (key1Clean cls₀) pt1Clean)))
      (shiftExtraLeavesKg keygenSetup false) rcprDhKeys4 := by
  set g := gClean r cls₀
  set vis := visClean r cls₀ 4
  have hReal : RealPrimsMatch interp' := hfit.1.2.2
  obtain ⟨hpts_eq, hsends_eq⟩ := visClean_4_terms_real hfit
  set pts := plaintextTerms vis
  have hpt0_mem : randTerm (sendPtTs 0) 32 ∈ pts := by
    rw [hpts_eq]; exact List.mem_cons_self
  have hpt1_mem : randTerm (sendPtTs 1) 32 ∈ pts := by
    rw [hpts_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have w := walk_calls_0_to_3_real (pts := pts) hfit hSpqr hghost hpt0_mem hpt1_mem
  have hne29 : gamma interp' S0 g (dhPk spkB) ≠ gamma interp' S0 g (dhPk dhsB1Clean) := by
    rw [w.hh.pk2.gamma_eq, w.t_pk5.gamma_eq]; exact pk29_pk69_ne_pk116_real.1
  have hne69 : gamma interp' S0 g (dhPk dhsA) ≠ gamma interp' S0 g (dhPk dhsB1Clean) := by
    rw [w.hh.pk4.gamma_eq, w.t_pk5.gamma_eq]; exact pk29_pk69_ne_pk116_real.2
  obtain ⟨htr4, hst4, hsec4, _, hsalts4⟩ := summary_at_4 cls₀
  have hrun_eq : runTrace r (ssClean cls₀ 4) = trClean4 cls₀ :=
    (runTrace_eq_r0_real hfit (ssClean cls₀ 4)).trans htr4
  have hsalts_eq : honestSaltsOf r (ssClean cls₀ 4) =
      [DY.Spqr.zeroKey, key0Clean cls₀, key1Clean cls₀] :=
    (honestSaltsOf_eq_r0_real hfit (ssClean cls₀ 4)).trans hsalts4
  have hst_r : storedStates r (trClean4 cls₀) =
      [⟨"alice", stA0⟩, ⟨"alice", stA1Clean cls₀⟩,
       ⟨"bob", stB2Clean cls₀⟩, ⟨"bob", stB3Clean cls₀⟩] := by
    have hsr0 : storedStates r (trClean4 cls₀) = storedStates r0 (trClean4 cls₀) := by
      unfold storedStates
      rw [Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.setupTrace_eq_t4_real hfit,
          ← Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.HandshakeWalk.setupTrace_r0_eq_t4]
    exact hsr0.trans hst4
  have hwt_r0 :
      whisperTrials interp' r S0 g (trClean4 cls₀)
        (encSig (stB2Clean cls₀) (coins1Clean cls₀) (key1Clean cls₀) pt1Clean) =
      whisperTrials interp' r0 S0 g (trClean4 cls₀)
        (encSig (stB2Clean cls₀) (coins1Clean cls₀) (key1Clean cls₀) pt1Clean) := by
    unfold whisperTrials DY.Libsignal.Composed.Refinement.ownKeys
      DY.Libsignal.Composed.Refinement.availableStates
    rw [show storedStates r (trClean4 cls₀) = storedStates r0 (trClean4 cls₀) from
      hst_r.trans hst4.symm]
  refine extraAndDhDisjoint_rcpr_of_safeMemo2Real ?_ ?_ ?_ ?_ ?_
  · intro u hu; change u ∈ pts at hu; rw [hpts_eq] at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; exact hu
  · intro t ht
    rw [hrun_eq] at ht
    unfold prefixTerms principalTerms at ht
    simp only [List.mem_append] at ht
    rcases ht with ((hsend | hstate) | hsec) | hpt
    · rw [hsends_eq] at hsend
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hsend
      rcases hsend with rfl | rfl | rfl | rfl
      · exact safeMemoReal_toSafeMemo2Real w.hh.ek.safeMemo
      · exact safeMemoReal_toSafeMemo2Real w.hh.ct.safeMemo
      · exact safeMemoReal_toSafeMemo2Real w.out0.wmac.safeMemo
      · exact safeMemoReal_toSafeMemo2Real w.out1.wmac.safeMemo
    · rw [hst_r] at hstate
      simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hstate
      rcases hstate with rfl | rfl | rfl | rfl
      · exact safeMemo2Real_alice_state w.hh rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl
          w.spqr_stA0 w.hh.stA0_cks.safeMemo
      · exact safeMemo2Real_alice_state w.hh rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl
          w.out0.spqr_sm w.out0.cks_next.safeMemo
      · exact safeMemo2Real_bob_state w.hh w.t_dhsB1.safeMemo w.t_stB2_rk.safeMemo
          w.t_stB2_sid.safeMemo w.t_cB'_ck.safeMemo rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl
          w.spqr_stB2 w.t_stB2_cks.safeMemo
      · exact safeMemo2Real_bob_state w.hh w.t_dhsB1.safeMemo w.t_stB2_rk.safeMemo
          w.t_stB2_sid.safeMemo w.t_cB'_ck.safeMemo rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl
          w.out1.spqr_sm w.out1.cks_next.safeMemo
    · rw [hsec4] at hsec
      exact safeMemoReal_toSafeMemo2Real (pqSecrets_safeMemoReal w.hh t hsec)
    · have hpt' : t ∈ [randTerm 31 32, randTerm 47 32] := hpts_eq ▸ hpt
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt'
      rcases hpt' with rfl | rfl
      · have hsig31 : g.σ 31 32 = sendPtBytes 0 := by rw [gClean_sigma_31, ev1In_eq]; decide +kernel
        exact safeMemoReal_toSafeMemo2Real (safeMemoReal_plaintext hpt0_mem
          (by change (g.σ 31 32).length < 8; rw [hsig31]; exact sendPtBytes_len_lt8 (by decide)))
      · have hsig47 : g.σ 47 32 = sendPtBytes 1 := by rw [gClean_sigma_47, ev3In_eq]; decide +kernel
        exact safeMemoReal_toSafeMemo2Real (safeMemoReal_plaintext hpt1_mem
          (by change (g.σ 47 32).length < 8; rw [hsig47]; exact sendPtBytes_len_lt8 (by decide)))
  · intro t ht
    rw [hrun_eq, hwt_r0, hsalts_eq] at ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl | hflat
    · exact safeMemoReal_toSafeMemo2Real w.out1.wmac.safeMemo
    · obtain ⟨ctx, hctx, htrial⟩ := List.mem_flatMap.mp hflat
      have hsalts_ok : ∀ salt ∈ [DY.Spqr.zeroKey, key0Clean cls₀, key1Clean cls₀],
          ∃ s_id ∈ [8, 100, 126], TermAtReal interp' S0 g pts salt s_id := by
        intro salt hsalt
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsalt
        rcases hsalt with rfl | rfl | rfl
        · exact ⟨8, by decide, termAtReal_lit_b (by decide +kernel)⟩
        · exact ⟨100, by decide, w.out0.pqKey⟩
        · exact ⟨126, by decide, w.out1.pqKey⟩
      rcases whisperTrials_trClean4_cases_real hne29 hne69 hctx with
        ⟨hpIk, hmIk, hextra, _, hseed⟩ | ⟨hpIk, hmIk, hextra, _, hseed⟩
      · refine safeMemoReal_toSafeMemo2Real (safeMemoReal_of_seedTrialOk hReal
          (salts := [DY.Spqr.zeroKey, key0Clean cls₀, key1Clean cls₀]) (ctx := ctx)
          (nSalts := 3) (seed_id := 124) (pIk_id := 31) (mIk_id := 30) (wire_id := 135)
          (by decide) hsalts_ok ?_ w.out1.ct.safeMemo
          (hpIk ▸ w.hh.ik1s) (hmIk ▸ w.hh.ik0s) w.out1.wire ?_ t htrial)
        · intro u hu; rw [hextra] at hu
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact w.t_aliceNew_ck.safeMemo
          · exact w.t_aliceNew_nck.safeMemo
        · intro seed hs; rw [hseed] at hs; cases hs; exact w.t_aliceNew_seed
      · refine safeMemoReal_toSafeMemo2Real (safeMemoReal_of_seedTrialOk hReal
          (salts := [DY.Spqr.zeroKey, key0Clean cls₀, key1Clean cls₀]) (ctx := ctx)
          (nSalts := 3) (seed_id := 146) (pIk_id := 30) (mIk_id := 31) (wire_id := 135)
          (by decide) hsalts_ok ?_ w.out1.ct.safeMemo
          (hpIk ▸ w.hh.ik0s) (hmIk ▸ w.hh.ik1s) w.out1.wire ?_ t htrial)
        · intro u hu; rw [hextra] at hu
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact w.t_selfB_ck.safeMemo
          · exact w.t_selfB_nck.safeMemo
        · intro seed hs; rw [hseed] at hs; cases hs; exact w.t_selfB_seed
  · intro ls hls
    rw [hrun_eq, hst_r] at hls
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
    rcases hls with rfl | rfl | rfl | rfl
    · exact ⟨cA0Clean, rfl, by decide⟩
    · exact ⟨cA0Clean, rfl, by decide⟩
    · exact ⟨cB'Clean, rfl, by decide⟩
    · exact ⟨cB'Clean, rfl, by decide⟩
  · intro s hs
    simp only [rcprDhKeys4, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨27, by simp, w.hh.pk0⟩
    · exact ⟨28, by simp, w.hh.pk1⟩
    · exact ⟨29, by simp, w.hh.pk2⟩
    · exact ⟨68, by simp, rcpr_o1_eq.1 ▸ w.hh.ek⟩
    · exact ⟨69, by simp, w.hh.pk4⟩
    · exact ⟨116, by simp, w.t_pk5⟩

/-! ## 4. Single-Ghost `.send` Refutation for Call 3 (`bob send "m1"`) -/

private def hasInfix (needle : HwBytes) : HwBytes → Bool
  | [] => needle.isEmpty
  | x :: xs => needle.isPrefixOf (x :: xs) || hasInfix needle xs

private theorem isPrefixOf_of_isPrefix :
    ∀ {a b : HwBytes}, a <+: b → a.isPrefixOf b = true
  | [], _, _ => rfl
  | _ :: _, _, ⟨t, rfl⟩ => by
    simp only [List.cons_append, List.isPrefixOf, beq_self_eq_true, Bool.true_and]
    exact isPrefixOf_of_isPrefix ⟨t, rfl⟩

private theorem hasInfix_append_left {a : HwBytes} :
    ∀ (s : HwBytes) {b : HwBytes}, hasInfix a b = true → hasInfix a (s ++ b) = true
  | [], _, h => h
  | _ :: xs, _, h => by
    simp only [List.cons_append, hasInfix, Bool.or_eq_true]
    exact Or.inr (hasInfix_append_left xs h)

private theorem hasInfix_of_isInfix {a c : HwBytes} (h : a <:+: c) : hasInfix a c = true := by
  obtain ⟨s, t, rfl⟩ := h
  rw [List.append_assoc]
  refine hasInfix_append_left s ?_
  cases h : a ++ t with
  | nil =>
    have ha : a = [] := (List.append_eq_nil_iff.mp h).1
    subst ha; rfl
  | cons x xs =>
    simp only [hasInfix, Bool.or_eq_true]
    exact Or.inl (isPrefixOf_of_isPrefix ⟨t, h⟩)

private theorem cert_ev3_no_coin_infix :
    decide (0 < Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.FastHex.ev3InFast.length ∧
      Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.FastHex.ev3InFast.length < 8) &&
    ([Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.ev0CoinsFast,
      Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.FastHex.ev1CoinsFast,
      Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.ev2CoinsFast].all fun c =>
        !hasInfix Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.FastHex.ev3InFast c) = true := by
  rfl_kernel

private theorem ev3_no_coin_infix :
    (0 < (ev 3).input.length ∧ (ev 3).input.length < 8) ∧
    ∀ rEv ∈ [ev 0, ev 1, ev 2], ¬ ((ev 3).input <:+: rEv.coins) := by
  have hb := cert_ev3_no_coin_infix
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hb
  rw [ev3In_eq]
  refine ⟨hb.1, fun rEv hrEv hinf => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrEv
  rcases hrEv with rfl | rfl | rfl
  · rw [Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.ev0Coins_eq] at hinf
    have h1 := hb.2 Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.ev0CoinsFast (by simp)
    rw [hasInfix_of_isInfix hinf] at h1; cases h1
  · rw [Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.FastHex.ev1Coins_eq] at hinf
    have h1 := hb.2 Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.FastHex.ev1CoinsFast (by simp)
    rw [hasInfix_of_isInfix hinf] at h1; cases h1
  · rw [Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.ev2Coins_eq] at hinf
    have h1 := hb.2 Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.ev2CoinsFast (by simp)
    rw [hasInfix_of_isInfix hinf] at h1; cases h1

private theorem setupRandomsAt_size_ge_32 {r : ProtocolSetup} {p : Nat × Nat}
    (hNe : r.alice ≠ r.bob) (hp : p ∈ setupRandomsAt r) : 32 ≤ p.2 := by
  rw [Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r hNe] at hp
  rcases List.mem_append.mp hp with hfixed | hopk
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hfixed
    rcases hfixed with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · split at hopk
    · simp only [List.mem_singleton] at hopk; rcases hopk with rfl; decide
    · cases hopk

private theorem nonRandom_assumedInjective_real_local
    (interp : ExternInterpretation)
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) (u sh : DY.Bytes)
    (hinj : assumedInjective u = true)
    (hnot_known : ¬ u.AttackerKnows tr)
    (hsymkem : SymKemRowOK interp S g tr (u, sh, gamma interp S g u))
    (hss32 : ∀ x : DY.PQKem.SharedSecret.SubF DY.Bytes,
      u = x.pack → (gamma interp S g x.entropy).length = 32)
    (htrunc8 : Trunc8RowOK tr (u, sh, gamma interp S g u))
    (hlen_pos : 0 < (gamma interp S g u).length)
    (hlen_lt8 : (gamma interp S g u).length < 8) :
    ∃ rnd : DY.Random.Random DY.Bytes, u.view? DY.Random.Random = some rnd ∧ rnd.size ≠ 0 := by
  rcases (assumedInjective_eq_true_iff u).mp hinj with
    hrnd | hdhPk | hdh | hkdf | hsym | htrunc | hencap | hss
  · exact hrnd
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hdhPk
    rcases pack_of_view_eq_some hx with rfl
    have hg : (gamma interp S g x.pack).length = 32 := by
      unfold gamma; rw [ms_pack_dhPk interp S g x]
      dsimp only [gDhPk, concretizeDhPk, node]; exact hc.1.x25519_public_key_length _
    omega
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hdh
    rcases pack_of_view_eq_some hx with rfl
    have hg : (gamma interp S g x.pack).length = 32 := by
      unfold gamma; rw [ms_pack_dh interp S g x]
      dsimp only [gDh, concretizeDh, node]; exact hc.1.x25519_agreement_length _ _
    omega
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hkdf
    rcases pack_of_view_eq_some hx with rfl
    have hg : (gamma interp S g x.pack).length = 32 := by
      unfold gamma; rw [ms_pack_kdf interp S g x]
      exact length_hmacWith_32 (sha256CompressFunction interp) _ _
    omega
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsym
    rcases pack_of_view_eq_some hx with rfl
    have ⟨hk32, hiv16_le⟩ :
        (gamma interp S g x.key).length = 32 ∧ 16 ≤ (gamma interp S g x.iv).length := by
      rcases hsymkem.1 x rfl with hak | hlen_kv
      · exact False.elim (hnot_known hak)
      · exact hlen_kv
    have hiv16 : ((gamma' interp S g x.iv).bytes.take 16).length = 16 := by
      change ((gamma interp S g x.iv).take 16).length = 16; simp [Nat.min_eq_left hiv16_le]
    have henc := hReal.2.1 (gamma' interp S g x.msg).bytes (gamma' interp S g x.key).bytes
      ((gamma' interp S g x.iv).bytes.take 16) hk32 hiv16
    have hg : 16 ≤ (gamma interp S g x.pack).length := by
      unfold gamma; rw [ms_pack_sym interp S g x]
      dsimp only [gSym0, concretizeSym, node]; rw [henc, Option.getD_some]
      exact le_length_aesCbcEncrypt _ _ _ _
    omega
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp htrunc
    rcases pack_of_view_eq_some hx with rfl
    rcases htrunc8 x rfl with hkn | hge8
    · exact absurd hkn hnot_known
    · dsimp only at hge8; omega
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hencap
    rcases pack_of_view_eq_some hx with rfl
    have hpk1568 : (gamma interp S g x.pk).length = 1568 := by
      rcases hsymkem.2.1 x rfl with hak | hpk
      · exact False.elim (hnot_known hak)
      · exact hpk
    unfold gamma at hlen_pos hlen_lt8
    rw [ms_pack_kemEncap interp S g x] at hlen_pos hlen_lt8
    dsimp only [gKemEncap, concretizeKemEncap] at hlen_pos hlen_lt8
    split at hlen_pos
    · rename_i h32
      let pkV : List.Vector (BitVec 8) 1568 := ⟨(gamma' interp S g x.pk).bytes, hpk1568⟩
      let eV : List.Vector (BitVec 8) 32 := ⟨(gamma' interp S g x.entropy).bytes, h32⟩
      have henc := hReal.2.2.2.2.2.1 pkV eV
      change interp kyberEncapsSymbol
        [(gamma' interp S g x.pk).bytes, (gamma' interp S g x.entropy).bytes] = some _ at henc
      simp only [h32, ↓reduceIte, node, henc, Option.getD_some,
        List.length_take, List.length_append, List.Vector.toList_length] at hlen_lt8
      omega
    · dsimp only [opaqueNode] at hlen_pos; cases hlen_pos
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hss
    rcases pack_of_view_eq_some hx with rfl
    have hpk1568 : (gamma interp S g x.pk).length = 1568 := by
      rcases hsymkem.2.2 x rfl with hak | hpk
      · exact False.elim (hnot_known hak)
      · exact hpk
    have he32 : (gamma' interp S g x.entropy).bytes.length = 32 := hss32 x rfl
    let pkV : List.Vector (BitVec 8) 1568 := ⟨(gamma' interp S g x.pk).bytes, hpk1568⟩
    let eV : List.Vector (BitVec 8) 32 := ⟨(gamma' interp S g x.entropy).bytes, he32⟩
    have henc := hReal.2.2.2.2.2.1 pkV eV
    change interp kyberEncapsSymbol
      [(gamma' interp S g x.pk).bytes, (gamma' interp S g x.entropy).bytes] = some _ at henc
    have hg : (gamma interp S g x.pack).length = 32 := by
      unfold gamma; rw [ms_pack_kemSS interp S g x]
      dsimp only [gKemSS, concretizeKemSS]
      simp only [he32, ↓reduceIte, node, henc, Option.getD_some,
        Symbolic.BugInjection.Proofs.Common.RealPrimsMemoInjGt.realCliHooks_encaps_drop_length]
    omega

theorem not_memoCollisionOn_ev3_rcpr
    {interp' : ExternInterpretation} {r0 : ProtocolSetup}
    {S0 : OpaqueSymbolSemantics} {g0 : Ghost} {ss0 : List Step} {vis0 : List VisEntry}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp', realCliHooks) r0)
    (hex : Explains interp' r0 S0 g0 ss0 vis0 [.run (ev 0), .run (ev 1), .run (ev 2)])
    (hσ : g0.σ (runTrace r0 ss0).length 32 = (ev 3).input) :
    ¬ MemoCollisionOn interp' r0 S0 g0 (fun u => u.AttackerKnows (runTrace r0 ss0))
        (runTrace r0 ss0) vis0 [randTerm (runTrace r0 ss0).length 32]
        [randTerm (runTrace r0 ss0).length 32] := by
  have hwf : ProtocolSetupWF r0 := hfit.1.1.1
  have hc : ExternContractsHoldCli interp' := hfit.1.2.1
  have hReal : RealPrimsMatch interp' := hfit.1.2.2
  have hsplit : rcprTrace = [.run (ev 0), .run (ev 1), .run (ev 2)] ++
      .run (ev 3) ::
      [.run (ev 4),
       .env (.leak "alice" Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.DefsI0.rcprLeakKey1),
       .env (.leak "alice" Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.DefsI0.rcprSpqrState1),
       .run Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.DefsI0.rcprStopEv] :=
    Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RealRecvNoCollision.rcprTrace_eq_list
  obtain ⟨⟨hlen_pos, hlen_lt8⟩, hno_infix⟩ := ev3_no_coin_infix
  intro hmcol
  let tr := runTrace r0 ss0
  unfold MemoCollisionOn at hmcol
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hmcol
  obtain ⟨x₁, hx₁_new, x₂, hx₂_terms, hsh_ne, _, hx₁_pts_imp, _, hbytes_eq⟩ := hmcol
  have ⟨hmemo_pt, _⟩ := gamma'_randTerm_32 interp' S0 g0 tr.length
  rw [hmemo_pt] at hx₁_new
  rcases List.mem_singleton.mp hx₁_new with rfl
  have hx₁_in_pts : randTerm tr.length 32 ∈ plaintextTerms vis0 ++ [randTerm tr.length 32] :=
    List.mem_append_right _ (List.mem_singleton.mpr rfl)
  obtain ⟨hx₂_not_pts, hx₂_inj, hx₂_not_known⟩ := hx₁_pts_imp hx₁_in_pts
  have hx₂_bytes : x₂.2.2 = (ev 3).input := hbytes_eq.symm.trans hσ
  have hx₂_in_pre :
      x₂ ∈ (prefixTerms r0 tr vis0).flatMap (fun t => (gamma' interp' S0 g0 t).memo) := by
    rcases List.mem_append.mp hx₂_terms with hpre | hnew
    · exact hpre
    · rw [hmemo_pt] at hnew
      rcases List.mem_singleton.mp hnew with rfl
      exact absurd rfl hsh_ne
  obtain ⟨t₀, ht₀, hx₂_memo⟩ := List.mem_flatMap.mp hx₂_in_pre
  rcases x₂ with ⟨u, sh, v⟩
  dsimp only at hx₂_not_pts hx₂_inj hx₂_not_known hx₂_bytes
  cases hx₂_bytes
  obtain ⟨hgam_u, hss32⟩ := memo_entry_inv interp' S0 g0 t₀ u sh (ev 3).input hx₂_memo
  have htrunc_row : Trunc8RowOK tr (u, sh, gamma interp' S0 g0 u) := by
    rw [← hgam_u]; exact prefixTerms_trunc8OK hex ht₀ (u, sh, (ev 3).input) hx₂_memo
  have hsymkem_row : SymKemRowOK interp' S0 g0 tr (u, sh, gamma interp' S0 g0 u) := by
    rw [← hgam_u]
    exact prefixTerms_symKemOK hfit hsplit ⟨_, ev3_party_cmd.2⟩ hex ht₀ (u, sh, (ev 3).input) hx₂_memo
  obtain ⟨rnd, hview, hsz_ne⟩ :=
    nonRandom_assumedInjective_real_local interp' hc hReal S0 g0 tr u sh
      hx₂_inj hx₂_not_known hsymkem_row hss32 htrunc_row (hgam_u ▸ hlen_pos) (hgam_u ▸ hlen_lt8)
  have hpack_u : u = rnd.pack := pack_of_view_eq_some hview
  obtain ⟨hgam_rnd, hrnd_eq⟩ := gamma_randTerm_of_ne_zero interp' S0 g0 rnd hsz_ne
  have hb_eq_σ : (ev 3).input = g0.σ rnd.timestamp rnd.size := by rw [hgam_u, hpack_u, hgam_rnd]
  have hu_eq_rand : u = randTerm rnd.timestamp rnd.size := hpack_u.trans hrnd_eq
  have hNe : r0.alice ≠ r0.bob := hwf.1
  have hrnd : RandAt tr rnd.timestamp rnd.size :=
    prefixTerms_termRandAt hex ht₀ u sh (ev 3).input rnd hx₂_memo hview
  by_cases hsetup : rnd.timestamp < (setupTrace r0).length
  · have hrnd_s : RandAt (setupTrace r0) rnd.timestamp rnd.size :=
      randAt_of_le_of_lt (runSteps_le ss0 _) hsetup hrnd
    have hsetup_mem := randAt_setupTrace_mem_setupRandomsAt hNe hrnd_s
    have hfresh_b : (ev 3).input = r0.fresh rnd.timestamp rnd.size :=
      hb_eq_σ.trans (hex.1.1 (rnd.timestamp, rnd.size) hsetup_mem)
    have hfresh_len : (r0.fresh rnd.timestamp rnd.size).length = rnd.size :=
      hwf.2.1 (rnd.timestamp, rnd.size) hsetup_mem
    have hge32 : 32 ≤ rnd.size := setupRandomsAt_size_ge_32 hNe hsetup_mem
    have hlen_eq : (ev 3).input.length = rnd.size := by rw [hfresh_b, hfresh_len]
    omega
  · rcases matchesEvents_coinDrawn_infix hsz_ne hex.2.2.2 (Nat.not_lt.mp hsetup) hrnd with
      hpt_mem | ⟨v_rng, hv_mem, hv_kind, hsz32, hv_term⟩ |
        ⟨rEv, hrEv_mem, p, hp_infix, v_rng, _, _, hv_lay, hv_terms, hbme⟩
    · exact hx₂_not_pts (List.mem_append_left _ (hu_eq_rand ▸ hpt_mem))
    · have hlen32 : (g0.σ rnd.timestamp rnd.size).length = rnd.size :=
        hex.2.1.1 v_rng hv_mem hv_kind rnd.timestamp rnd.size hsz_ne hv_term
      have hlen_eq : (ev 3).input.length = rnd.size := by rw [hb_eq_σ, hlen32]
      omega
    · unfold BytesMatchEntry at hbme
      rw [hv_lay, hv_terms] at hbme
      dsimp only [List.map] at hbme
      have hb_eq_p : (ev 3).input = p := by
        rw [hgam_u, hu_eq_rand]; exact List.head_eq_of_cons_eq hbme.2
      have hrEv_in : rEv ∈ [ev 0, ev 1, ev 2] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, DY.Libsignal.HwEvents.CliEvent.run.injEq] at hrEv_mem ⊢
        exact hrEv_mem
      exact hno_infix rEv hrEv_in (hb_eq_p ▸ hp_infix)

end Symbolic.BugInjection.Disproofs.Impl.RecvChainPrivRetained.NodesHelper
